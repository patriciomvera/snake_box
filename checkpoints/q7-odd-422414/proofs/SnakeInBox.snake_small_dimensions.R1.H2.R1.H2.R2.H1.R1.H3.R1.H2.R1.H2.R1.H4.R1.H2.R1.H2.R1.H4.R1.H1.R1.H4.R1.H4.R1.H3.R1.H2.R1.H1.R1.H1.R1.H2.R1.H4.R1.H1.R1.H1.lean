import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2082559 : Store4 := (node (node (node (node (node (lf 90119) (lf 62126769446953) (lf 136354006204616) (lf 3342697)) (node (lf 1187857) (lf 136902151184537) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 17044376608787) (lf 696393) (lf 132506990739664) (lf 13087752250)) (node (lf 56628540203047) (lf 1712209) (lf 68727329366109) (lf 16643981408))) (node (node (lf 11208302727) (lf 63225878470707) (lf 68725987057741) (lf 100065222246416)) (node (lf 3422773267) (lf 102816351084699) (lf 67627146371115) (lf 16107044894)) (node (lf 3394471143134332141580) (lf 109964519030918) (lf 134706483585203) (lf 12885729344)) (node (lf 3825606697) (lf 132505178546321) (lf 1007727) (lf 133057014022256))) (node (node (lf 2885902347) (lf 7852236853) (lf 53332488618016) (lf 10200793112)) (node (lf 116558434312338) (lf 139101174472891) (lf 139104396091627) (lf 16912449571)) (node (lf 18144022437905) (lf 15638143177) (lf 139104664576213) (lf 15704342595)) (node (lf 129204361715851) (lf 6241853525) (lf 3211559) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 35737953558581) (lf 61029808136231) (lf 138548666662936)) (node (lf 3246879176145877778452) (lf 106115557171361) (lf 7449960495) (lf 102266795671606)) (node (lf 106113677893785) (lf 6241755149) (lf 136905574121688) (lf 16241279054)) (node (lf 61026184060967) (lf 48384350666774) (lf 3211591) (lf 61026184060967)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 1810643) (lf 3309941)) (node (lf 88520417992841) (lf 136352328261784) (lf 132506789404873) (lf 11677319198)) (node (lf 32437673615371) (lf 1745091) (lf 1085497268139327664) (lf 12483076154)) (node (lf 88859811120682653817520134) (lf 53331750412361) (lf 563017031416119356) (lf 16241279077))) (node (node (lf 13355835527) (lf 133603213631667) (lf 12839492372788570325020) (lf 13087408144)) (node (lf 14161191059) (lf 102816283967642) (lf 130307900334251) (lf 11677319203)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 134156727763122) (lf 133053792796736)) (node (lf 1400875) (lf 131955422724240) (lf 3285391) (lf 138554706460786))) (node (node (lf 10403045515) (lf 30790016974870) (lf 106993846205060452603936802) (lf 105563317338136)) (node (lf 47830836387863) (lf 12953559197) (lf 16980484331) (lf 11677491246)) (node (lf 53328528793617) (lf 58829174317131) (lf 138554908754132) (lf 16241279043)) (node (lf 1548459) (lf 14564368595) (lf 3162419) (lf 1548459))) (node (node (lf 25840603766799) (lf 66524816023607) (lf 495452590436827174) (lf 100066027552796)) (node (lf 119307817394327) (lf 106115490054304) (lf 1974385) (lf 12214452278)) (node (lf 105563922071704) (lf 14832771277) (lf 8389615731) (lf 827478)) (node (lf 495421800352890894) (lf 66526426882133) (lf 3277139) (lf 495421800352890894)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 14832787611) (lf 3219847)) (node (lf 114910844690577) (lf 67623924949035) (lf 131957033582792) (lf 548894)) (node (lf 10537361547) (lf 116561924391106) (lf 64329148555315) (lf 133053390143546)) (node (lf 127005875298439) (lf 53331750412305) (lf 139104664527069) (lf 131956831289446))) (node (node (lf 9740205152083657170950) (lf 133053390700723) (lf 14832738461) (lf 9664503824)) (node (lf 12013756563) (lf 68723839311931) (lf 129758144512170) (lf 1597475)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 68727597867123) (lf 1597518)) (node (lf 12550791339) (lf 63227757748243) (lf 3326217) (lf 12550791339))) (node (node (lf 13624369291) (lf 101717107957911) (lf 133056343859394) (lf 10201251864)) (node (lf 30238650327047) (lf 1135012671898730652) (lf 16175177933) (lf 11677728814)) (node (lf 35736342732817) (lf 15772246155) (lf 66527500640313) (lf 16912449603)) (node (lf 1450125) (lf 14832836821) (lf 3350935) (lf 1450125))) (node (node (lf 25840603750407) (lf 66524816023605) (lf 127558852821158) (lf 13087506460)) (node (lf 119307280490633) (lf 581699) (lf 62129722499121) (lf 126456051843126)) (node (lf 352291) (lf 8707854109071898132620) (lf 8255332411) (lf 16241279062)) (node (lf 96768768655502) (lf 66526426882121) (lf 3293533) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 132504104607889) (lf 120960373571738) (lf 85771570872336)) (node (lf 7674638256168252850316) (lf 549472143847800858) (lf 61030211084387) (lf 786462)) (node (lf 837755303000948874) (lf 56630687948871) (lf 549502933931933746) (lf 13087801408)) (node (lf 3288670247) (lf 62128917192777) (lf 139104597409980) (lf 131957099724906))) (node (node (lf 109960827576454) (lf 7852171315) (lf 1135028616360984732) (lf 133050571571216)) (node (lf 29139004497941) (lf 68723839311901) (lf 1941613) (lf 15704342563)) (node (lf 18144022470681) (lf 15638012103) (lf 112434528969722038816768052) (lf 1597536)) (node (lf 15772115115) (lf 16309182611) (lf 3260709) (lf 15772115115))) (node (node (lf 9731940491) (lf 101167352135830) (lf 893029) (lf 128653061865496)) (node (lf 100615582834823) (lf 35738154893344) (lf 7584211023) (lf 131953073193006)) (node (lf 53328528744465) (lf 6241787981) (lf 66527433523256) (lf 827470)) (node (lf 1941645) (lf 16443416725) (lf 3260741) (lf 1941645))) (node (node (lf 79174434898054) (lf 94300641405253634983526424) (lf 66528037642343) (lf 10469810204)) (node (lf 7969822186296669536392) (lf 1630403) (lf 4169459615997977296944) (lf 136351656640566)) (node (lf 1315106070263562274) (lf 360331405865566222) (lf 68727732084829) (lf 15435874400)) (node (lf 35737416622097) (lf 66526963769369) (lf 3309923) (lf 35737416622097))))) (node (node (node (node (lf 155655) (lf 62126769446929) (lf 119311240331416) (lf 3309933)) (node (lf 44533509398541) (lf 105565532897432) (lf 108807751456828358694338600) (lf 136349911810076)) (node (lf 17044376608779) (lf 11953940565911115726914) (lf 132506990739632) (lf 12482887738)) (node (lf 56628003266567) (lf 53331750412365) (lf 68727329235005) (lf 16912449632))) (node (node (lf 13355786375) (lf 92487031301390908245950482) (lf 53332555702301) (lf 102264245534736)) (node (lf 5570453523) (lf 103366643826858) (lf 4501501009324950700074) (lf 16241279006)) (node (lf 121506840682651) (lf 126457193447558) (lf 133605898215603) (lf 126456722931776)) (node (lf 7046832169) (lf 131955422757064) (lf 999534) (lf 136355548954736))) (node (node (lf 10403029131) (lf 1499191) (lf 53332220182560) (lf 95667712540696)) (node (lf 116558702747794) (lf 12685107357) (lf 132507057873101) (lf 100067235512366)) (node (lf 35736342749209) (lf 15638012041) (lf 139104933028053) (lf 15705071722)) (node (lf 129205167022219) (lf 7852466261) (lf 3326247) (lf 129205167022219))) (node (node (lf 13758603405) (lf 66524279136309) (lf 495453140528414790) (lf 10469228572)) (node (lf 3246879176145877778440) (lf 106115557105825) (lf 7449927759) (lf 105565330604086)) (node (lf 106113677893777) (lf 14027432139) (lf 136905574121656) (lf 16643981390)) (node (lf 495422350444281894) (lf 47834259308566) (lf 3162443) (lf 495422350444281894)))) (node (node (node (lf 1597575) (lf 16174686383) (lf 1810635) (lf 3342709)) (node (lf 114908697059465) (lf 1531963) (lf 136904835915977) (lf 12214255646)) (node (lf 102814874558611) (lf 1679561) (lf 1990771) (lf 126456320278586)) (node (lf 100617059360903) (lf 62127843434569) (lf 563017031415988284) (lf 16643981413))) (node (node (lf 11208417415) (lf 133602945163411) (lf 16980353237) (lf 9664315408)) (node (lf 10403111059) (lf 1548349) (lf 130307900137643) (lf 12214255651)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 1099011914909499570) (lf 136352327729216)) (node (lf 32438747488267) (lf 1728595) (lf 3293443) (lf 138555109113976))) (node (node (lf 11476787339) (lf 30790016876566) (lf 106994141370980030466244642) (lf 10201096216)) (node (lf 47832447000599) (lf 16980123837) (lf 15906726093) (lf 13087653934)) (node (lf 53330676293663) (lf 58829174300683) (lf 138555110105300) (lf 16241942642)) (node (lf 1400973) (lf 14832804051) (lf 3277107) (lf 1400973))) (node (node (lf 43432789811215) (lf 66524279136297) (lf 128108608643239) (lf 102265050841116)) (node (lf 101715631349909) (lf 106115489988768) (lf 62129856946225) (lf 12214517814)) (node (lf 105563922071696) (lf 15906513101) (lf 8389615723) (lf 15435874390)) (node (lf 97318524477583) (lf 53332287348809) (lf 3342675) (lf 97318524477583)))) (node (node (node (lf 106662426919046) (lf 12953460881) (lf 1728715) (lf 3277179)) (node (lf 6493974569610265067656) (lf 270248416591036442) (lf 136355080093896) (lf 1597470)) (node (lf 12550643867) (lf 1630279) (lf 64329148424243) (lf 136351925076026)) (node (lf 100067236438150) (lf 62127843434513) (lf 139104664395965) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 133053122240658) (lf 16980353181) (lf 126453501706256)) (node (lf 14161240211) (lf 68723570860061) (lf 1062978719843958954) (lf 639011)) (node (lf 8117414157133615890572) (lf 5973286921) (lf 66528306159701) (lf 704579)) (node (lf 11745452171) (lf 12470512450370236071954) (lf 3178789) (lf 11745452171))) (node (node (lf 13624500363) (lf 101717107859607) (lf 133056612294850) (lf 10201333784)) (node (lf 47830836371463) (lf 1581121) (lf 16980484301) (lf 11677769774)) (node (lf 53328528777233) (lf 1053954476615417994) (lf 66528238960728) (lf 16913031292)) (node (lf 1941681) (lf 16443449557) (lf 3178821) (lf 1941681))) (node (node (lf 43433863667727) (lf 35737953443865) (lf 127558852591782) (lf 10469621788)) (node (lf 6789122479188201341064) (lf 614467) (lf 62129454063665) (lf 128655075131446)) (node (lf 417827) (lf 44535523139655) (lf 8255266875) (lf 16643981398)) (node (lf 96218677297294) (lf 66526426882073) (lf 3318163) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 1466419) (lf 1810525) (lf 9663922192)) (node (lf 7674638256168252850312) (lf 103916399648939) (lf 67627280851019) (lf 827422)) (node (lf 1286173) (lf 47834057990151) (lf 549502383035138098) (lf 12885540928)) (node (lf 3825541159) (lf 53331750363153) (lf 139104597278908) (lf 133056611369066))) (node (node (lf 109961364447366) (lf 4094107701) (lf 53332555800657) (lf 136349106503696)) (node (lf 46731190542357) (lf 11658900734477227950108) (lf 68727060930667) (lf 16107044899)) (node (lf 18144022470673) (lf 14564335817) (lf 112434676543674628493180980) (lf 1597541)) (node (lf 15771984011) (lf 1089987672217763986) (lf 3309861) (lf 15771984011))) (node (node (lf 10537246859) (lf 101167352037526) (lf 958565) (lf 131951596797976)) (node (lf 83573018345606) (lf 35738154827808) (lf 7584210991) (lf 133052584837166)) (node (lf 53330676293657) (lf 7315529805) (lf 136905641238745) (lf 15435874382)) (node (lf 1062952877965000844) (lf 48934106488855) (lf 3293509) (lf 1062952877965000844))) (node (node (lf 95667176464522) (lf 106115288719513) (lf 62129454243913) (lf 126454307012636)) (node (lf 7969822190145161576584) (lf 1663171) (lf 508967238280806448) (lf 138550679928886)) (node (lf 1368103) (lf 495439944778072078) (lf 68727732084797) (lf 15704342624)) (node (lf 62126769446959) (lf 103972048106303450790821912) (lf 3342691) (lf 62126769446959))))) (node (node (node (node (lf 9518817198302440800262) (lf 11216124826914795094032) (lf 136354006204568) (lf 3285391)) (node (lf 2951695242168969052172) (lf 136352328261814) (lf 108807751488355205353373736) (lf 138548935098396)) (node (lf 32437673631771) (lf 1646787) (lf 132506990543024) (lf 12482953274)) (node (lf 88858040197222780681601030) (lf 62127843434573) (lf 68726792364093) (lf 15704342629))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 68725987057693) (lf 105562780467216)) (node (lf 10403094675) (lf 103366643826842) (lf 4501501008774590709802) (lf 16643981342)) (node (lf 121506840682637) (lf 1646665) (lf 134156727894226) (lf 128655746220096)) (node (lf 3825541129) (lf 114912656949392) (lf 3162371) (lf 138554572243056))) (node (node (lf 11476770955) (lf 252231819058266134) (lf 1859683) (lf 100065759117336)) (node (lf 1237015) (lf 16980091067) (lf 16175177963) (lf 102266258800686)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 138555110105330) (lf 16107044931)) (node (lf 1053944579064422538) (lf 5973385237) (lf 3244331) (lf 1053944579064422538))) (node (node (lf 918820095555379338) (lf 35737953558569) (lf 495453140528414758) (lf 10469269532)) (node (lf 88520954929301) (lf 106115288670369) (lf 7449927727) (lf 12214362166)) (node (lf 106113677861009) (lf 14832738507) (lf 136905573990584) (lf 16912449614)) (node (lf 495422350444281870) (lf 1777753) (lf 3342667) (lf 495422350444281870)))) (node (node (node (lf 1204363) (lf 106114751783057) (lf 1810587) (lf 3252619)) (node (lf 114909770817679) (lf 67624059232307) (lf 136905372803273) (lf 12482723870)) (node (lf 10537361555) (lf 1745097) (lf 67627817787475) (lf 128655343566906)) (node (lf 127005875364007) (lf 44535523123217) (lf 563017030879117372) (lf 16912449637))) (node (node (lf 13355901063) (lf 133603213598867) (lf 14832803997) (lf 9664380944)) (node (lf 12013723795) (lf 35738222026805) (lf 129207851638955) (lf 12482723875)) (node (lf 8117414157133615939732) (lf 4899528713) (lf 133605831098546) (lf 138551351017536)) (node (lf 58827831894059) (lf 63227757764691) (lf 3326211) (lf 58827831894059))) (node (node (lf 13624270987) (lf 30239925518358) (lf 133606435250403) (lf 13087473688)) (node (lf 30238650327059) (lf 139101174472861) (lf 139104396091597) (lf 11677581358)) (node (lf 35736342732825) (lf 12175328511995280900106) (lf 2039929) (lf 16643981379)) (node (lf 1941675) (lf 16443416787) (lf 3211577) (lf 1941675))) (node (node (lf 43433863553039) (lf 66524279136281) (lf 128108608413863) (lf 105563585773596)) (node (lf 119307817394325) (lf 106115221553312) (lf 62129856716849) (lf 12214599734)) (node (lf 105563922038928) (lf 14027432077) (lf 8389615675) (lf 15704342614)) (node (lf 96768768688294) (lf 66526963769431) (lf 3211609) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 16174817457) (lf 1728667) (lf 3309947)) (node (lf 7674566190327676371080) (lf 549472143847866410) (lf 136355549880520) (lf 639006)) (node (lf 12550627475) (lf 47834058006599) (lf 67627683307571) (lf 138550948364346)) (node (lf 126455515504774) (lf 62128917192781) (lf 139104127525053) (lf 136354877866086))) (node (node (lf 110511187435657) (lf 133053390676114) (lf 139103053717661) (lf 128652524994576)) (node (lf 14161436819) (lf 35738221977629) (lf 129758144315562) (lf 704547)) (node (lf 18144022421519) (lf 14027399367) (lf 66528306159669) (lf 1597526)) (node (lf 15772016811) (lf 16309199059) (lf 3195173) (lf 15772016811))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 827491) (lf 10201374744)) (node (lf 47832447049751) (lf 35738222010417) (lf 7584211051) (lf 126455514972206)) (node (lf 53330676293661) (lf 1679437) (lf 66528238960696) (lf 704590)) (node (lf 1548429) (lf 14564368533) (lf 3195205) (lf 1548429))) (node (node (lf 96216999387275) (lf 66524816023593) (lf 127008761233574) (lf 10469687324)) (node (lf 7969714099905612644488) (lf 680003) (lf 508967238281003088) (lf 131953610063926)) (node (lf 811043) (lf 61028331806791) (lf 13946297033705831350330) (lf 16912449622)) (node (lf 1450033) (lf 66526963769429) (lf 3162467) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 32439284441139) (lf 68725987057749) (lf 9663963152)) (node (lf 7674638256168252833928) (lf 103916399648923) (lf 67627280850987) (lf 15435874334)) (node (lf 2213753419977885646860) (lf 98531217785703672605851654) (lf 134706483716307) (lf 12885606464)) (node (lf 2751782921) (lf 62128917192721) (lf 139104060407996) (lf 136355146301546))) (node (node (lf 1138699) (lf 3825639445) (lf 53332488683600) (lf 138548129792016)) (node (lf 86321931657363) (lf 12953559227) (lf 68727060930637) (lf 16241279011)) (node (lf 35736342749213) (lf 15638077641) (lf 139104933028083) (lf 15435874371)) (node (lf 102816082649227) (lf 1744981) (lf 3326245) (lf 102816082649227))) (node (node (lf 13758472331) (lf 100617260679318) (lf 1892455) (lf 133051108442136)) (node (lf 100065692762246) (lf 35737886392352) (lf 7449960551) (lf 136351119769646)) (node (lf 53330676293649) (lf 5436448781) (lf 136905641238713) (lf 15704342606)) (node (lf 1433647) (lf 48384350765126) (lf 3342661) (lf 1433647))) (node (node (lf 95667176464518) (lf 136902151184567) (lf 66528037642313) (lf 128653330300956)) (node (lf 7969822190145161560200) (lf 1728707) (lf 508967238012370992) (lf 105565599039546)) (node (lf 30239724216359) (lf 495439944778039310) (lf 68727732019293) (lf 16107044960)) (node (lf 62125695688721) (lf 136903762026649) (lf 3211625) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 12953460911) (lf 136354006106264) (lf 3277173)) (node (lf 2951695242168969052168) (lf 136351858475160) (lf 136905372803303) (lf 286750)) (node (lf 32437673615379) (lf 1679555) (lf 132506722107568) (lf 12483035194)) (node (lf 88859811084653856798556166) (lf 44535523155985) (lf 563017031416119388) (lf 16107044965))) (node (node (lf 11208351879) (lf 102816619585683) (lf 68725718556701) (lf 9664225296)) (node (lf 12013707411) (lf 103366643761306) (lf 130307900334283) (lf 16912449566)) (node (lf 121508719763613) (lf 5436416071) (lf 134156727894194) (lf 131954281152576)) (node (lf 7046897705) (lf 131955422757008) (lf 3187075) (lf 136355683172466))) (node (node (lf 13624254603) (lf 30790016974886) (lf 63229100089443) (lf 102264782405656)) (node (lf 30238650343447) (lf 139100906021021) (lf 139104127639757) (lf 105564793733166)) (node (lf 35736342749201) (lf 1663051) (lf 136355885498580) (lf 16107724912)) (node (lf 1450155) (lf 7852499029) (lf 3211569) (lf 1450155))) (node (node (lf 1171471) (lf 35737953558553) (lf 495453140528185382) (lf 95667980976156)) (node (lf 88520954929289) (lf 106115490054320) (lf 7449731119) (lf 13087719478)) (node (lf 88521156264080) (lf 15906480331) (lf 136904768684216) (lf 786518)) (node (lf 495422350444249102) (lf 53332287348821) (lf 3162451) (lf 495422350444249102)))) (node (node (node (lf 1597579) (lf 132504104607919) (lf 14832787659) (lf 3187075)) (node (lf 114909770817677) (lf 67624059232299) (lf 136355549880550) (lf 12885426206)) (node (lf 102814874558603) (lf 1745101) (lf 67627817787443) (lf 131953878499386)) (node (lf 127005338427527) (lf 62128917192783) (lf 563013732344234044) (lf 128658296356966))) (node (node (lf 13356032135) (lf 102266796662930) (lf 16980353229) (lf 9664462864)) (node (lf 14161207443) (lf 35738222026781) (lf 129758144512202) (lf 12885426211)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 2007157) (lf 639043)) (node (lf 10994736874783047434250) (lf 47834460741651) (lf 3350935) (lf 10994736874783047434250))) (node (node (lf 11476885643) (lf 101717107957927) (lf 128658297348290) (lf 10201186328)) (node (lf 47830836371475) (lf 16980091037) (lf 16980517101) (lf 11677646894)) (node (lf 53328528777241) (lf 15772262603) (lf 66528305946681) (lf 16644595832)) (node (lf 1548465) (lf 14295916693) (lf 3277117) (lf 1548465))) (node (node (lf 25840603750411) (lf 35737953542169) (lf 127558852821190) (lf 10469531676)) (node (lf 101715094446217) (lf 1597507) (lf 62129722695761) (lf 12214640694)) (node (lf 319523) (lf 15906611405) (lf 8255332459) (lf 16107044950)) (node (lf 96768768688270) (lf 53332287348761) (lf 3244381) (lf 96768768688270)))) (node (node (node (lf 4764803079) (lf 16174686353) (lf 1663131) (lf 83572547584016)) (node (lf 7674638247921714299016) (lf 549472143847866394) (lf 1925227) (lf 704542)) (node (lf 12550627467) (lf 47833655336967) (lf 549502933931933778) (lf 12885450816)) (node (lf 126456052375686) (lf 53331750395921) (lf 139104597410012) (lf 138553901154406))) (node (node (lf 83572548509830) (lf 3825639475) (lf 139103053652125) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 129207784521898) (lf 786467)) (node (lf 1318945) (lf 14564270279) (lf 68727597867093) (lf 786499)) (node (lf 12550758539) (lf 14295916691) (lf 3227941) (lf 12550758539))) (node (node (lf 86321394720907) (lf 101167352135846) (lf 860261) (lf 126454038577176)) (node (lf 100615582834835) (lf 35738154893360) (lf 7584211047) (lf 128654538260526)) (node (lf 35736342700049) (lf 6241755211) (lf 66528238829624) (lf 786510)) (node (lf 1941693) (lf 16443482325) (lf 3227973) (lf 1941693))) (node (node (lf 96216999387271) (lf 66524816023577) (lf 1908841) (lf 10469769244)) (node (lf 7969822190145161576596) (lf 811075) (lf 508967238281003056) (lf 133053121708086)) (node (lf 434217) (lf 495439944778072134) (lf 2072701) (lf 827488)) (node (lf 35737416622121) (lf 66526963769417) (lf 3260771) (lf 35737416622121)))) (node (node (node (lf 10134560903) (lf 32439284424723) (lf 53332555767837) (lf 95667175669776)) (node (lf 5570224147) (lf 103916399583387) (lf 59930564976683) (lf 15704342558)) (node (lf 3394471143134332141588) (lf 127007083520135) (lf 134706483716275) (lf 12885688384)) (node (lf 7046766631) (lf 132505178579089) (lf 1139544861982818492) (lf 138554169589866))) (node (node (lf 5033287691) (lf 7852204085) (lf 53332488683552) (lf 85772107743256)) (node (lf 117108525703317) (lf 106115557187741) (lf 13429734148749317144652) (lf 16643981347)) (node (lf 53328528793629) (lf 14027399305) (lf 136905641320661) (lf 15436636262)) (node (lf 129205167055019) (lf 6241820755) (lf 3162407) (lf 129205167055019))) (node (node (lf 10537279629) (lf 1515577) (lf 57731273252903) (lf 136349643374616)) (node (lf 1253401) (lf 106115557171377) (lf 7449960527) (lf 138550143057966)) (node (lf 88521223381137) (lf 7315628109) (lf 136905641107641) (lf 16107044942)) (node (lf 61026184060971) (lf 48384350765078) (lf 3162439) (lf 61026184060971))) (node (node (lf 95667109314694) (lf 136901614297241) (lf 66528037642281) (lf 131951865233436)) (node (lf 1269787) (lf 1859779) (lf 132506789224625) (lf 12482797626)) (node (lf 30239724199943) (lf 495439394686681102) (lf 68727731888189) (lf 16241279072)) (node (lf 35737416572945) (lf 136903761928345) (lf 3309929) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb631781fd0da1 0x1ebe0fe82030d8d 0x1ebc30f81fb0c49 0xe3c26c83768f5f) (w 0x135c26c875a8f63 0x1ed619d83108f67 0x1ede3c884db0da9 0x1edc26b84e50db1)) (q (w 0x1ee60fc82dc8f6f 0x1e023ddc18108d1 0x11ba3dec77908f2 0x11e42a947bf889a) (w 0x1f0e13485568f83 0x168a3e2c14b0885 0x9a412347c789ae 0xbec17f84ae8f93))) (q (q (w 0x1f3612f82588f97 0xc423e7c3630f69 0x1f0c37a47d186e2 0x1f4e0df81f28f87) (w 0x96a3eac1a9054d 0x110a3ebc0d90316 0x8a415147d98702 0x1f760fd82dc8fb7)) (q (w 0x155a3efc2af0cfd 0x6fc34647e187da 0x97c2ab47e38d12 0x1f9e06b82588fcb) (w 0x110a3f4c4770aa5 0x13743c847eb82b2 0x6b40f247ed89aa 0x52c0a3862e8fdf)))) (q (q (q (w 0x1fce1f684428fe3 0xb74221855109f9 0x1fde11680128feb 0x88c2d9860f0b91) (w 0xac416b422382f2 0x1fe623c84668b93 0x12d23fdc4790ab1 0x13143fec1ef009a)) (q (w 0x16623ffc1b50416 0x1402400c1c9039a 0x14f429448038982 0x201e26084ae900b) (w 0x4a404c48d0ac1 0x444009480b8e6a 0x44c380880d821a 0x20463a98012901f))) (q (q (w 0x4a409c7190025 0x1c0400948158e72 0x20662d785dc902f 0xbaa40dc5bd0606) (w 0xb2c2ce881d83a6 0x20860c681ec903f 0x208e00780110231 0xbaa412c6e70025)) (q (w 0x20a61658827840e 0x1c7437582690ee5 0x20b60c6825c9057 0x1be2417c42f0621) (w 0x20c637686eb07da 0x1bb438f82690f01 0x173430885b49067 0x9fc12c45cd82f2))))) (q (q (q (q (w 0x20de10386de906b 0x172a41cc5690b15 0x16a62dc82250b52 0x1a5241dc5d30605) (w 0x1c6a41ec6a109b2 0x16bc2de483f89b2 0x1240f945af82f2 0x210629e85648b7b)) (q (w 0xa8a421c117054d 0x211615e82e7038e 0x211e152804f0545 0x212636881bd1029) (w 0x12d2425c1bf03d9 0x83c173484d837e 0x214629e8526909f 0x12c2429c4fd0cb5))) (q (q (w 0x121c3d24855889a 0x14f42b048578f2e 0x1dbc243876a90b3 0x1b5424386d890b7) (w 0xb2c10a82ea90bb 0x21861f086ce90bf 0x218e39f84d70e8d 0x219635084d50d3d)) (q (w 0x7ca433c18d08e5 0x138c34a4869831a 0x137c34f486b8d3a 0x8a4346486d8d2a) (w 0x1a9c2b4856d0d46 0xac4157868490df 0x21ce2b485a290e3 0x21d634082af0e21)))) (q (q (q (w 0x21de36384e70e35 0x21e617c82ff08e9 0x21ee43584871079 0x1e2c13cc5cd04f1) (w 0x6f42de82a68b9b 0x21f636580128b7b 0x21fe3aa84e30ed5 0x1a7a440c7310025)) (q (w 0x10c40954883888e 0x140c19e8492910b 0x135c3cc48878a0a 0x89c12c488989ba) (w 0xd04283488b81ae 0x138436c488d8676 0x135436b488f8f32 0x1b72447c88f09b6))) (q (q (w 0x1dea448c6cf07da 0x12d2449c6d109c2 0x155a44ac1c903ae 0x32c12548978a62) (w 0x226e15c82d89133 0x227615981ad0531 0xa5a44fc3f30aad 0x12c04948a18442)) (q (w 0x12ec2514045808a 0x22961fc85569147 0xa8a453c2210a31 0x1632454c1a90436) (w 0x6a40f448ab8566 0xa940e482a8915b 0x22c630785a4915f 0x22ce0bc80050b66)))))) (q (q (q (q (q (w 0x1a9245ac4770aa9 0xaac15248b78a62 0x22ee0fa85049173 0x1a9a45ec1f503cd) (w 0x7e40f248b7916e 0x169c2d28004917f 0x169e10d824c8b4b 0x1622452c26d1149)) (q (w 0x7d416d48c18a5e 0x231610d82489187 0xa94463c2ab05b1 0x232e0bd824a9193) (w 0x197a466c1f505b9 0x1b72467c26704d2 0x1b1a468c713035a 0x1f52469c6c304d2))) (q (q (w 0x9b42ab47d58556 0x884154870691ab 0x14425b48d78436 0xcf41d24051809e) (w 0x12da46cc5030a0a 0xb7246dc04b009a 0x130425848dd84d2 0x238615782d891bf)) (q (w 0x238e29782ab0b35 0x1a3a472c4c10b2d 0x9a43a748e784d2 0x10ac41748e98e32) (w 0x23ae0c081e6905f 0x9b4476c0c70491 0x7240e781ee91df 0x23ce1e683ba91e3)))) (q (q (q (w 0x140247ac4b90b39 0xaac16d48f78912 0x23ee1eb859c91f3 0x174c2f3c60f0bcd) (w 0x23fe297855691fb 0x1d922f1c60f0bc5 0x11dc2ac49018a62 0x2416160859a9207)) (q (w 0x241e36c81f90c6d 0x241a484c1dd03f6 0x9b439549078f5e 0x243625d84fa9217) (w 0x1402487c2b30cd9 0x86c12e49118926 0x24562a485609227 0x119248bc06d03c9))) (q (q (w 0x13da48cc4770302 0x12442b0491b88f2 0x247e25d84f4923b 0x174a490c64d0025) (w 0x174e18180051162 0x22ca458c5290ec1 0x152a10fc21d043e 0xa1c17445938b26)) (q (w 0x248e114825c9167 0x18b4492c1fd03cd 0x24a611482a8924f 0x5e2495c2bd054d) (w 0x14bc2c5481b9036 0x24be155859c925b 0x165a498c3d30b2d 0x60412649338a7a))))) (q (q (q (q (w 0x24de0c0876a926b 0x110a49cc3370641 0xf5c292493b873a 0x24fe15782da927b) (w 0x18824a0c3ef087d 0x5e24a1c6c300d2 0x16a611c850f0b52 0x166c4a2c1d70b2d)) (q (w 0x252620d843e928f 0xa5a4a5c2290a59 0xcd4239494d8562 0x1134292494f867a) (w 0x13641c7837a92a3 0x2556243850692a7 0x141a4abc16105d1 0x15640fa895988ee))) (q (q (w 0xc424adc27705ba 0x2576446850309a2 0x15624afc3910885 0xf824b0c47907f2) (w 0x168a4b1c0c907de 0x131c257496589ce 0x25a6114852692cf 0x11ee23d839909e9)) (q (w 0x25ae29f84c50929 0x12da4b6c38f09e9 0x25c6226896f86a2 0xf824b9c89505d1) (w 0x231429449758196 0x25e61c8837a92ef 0x24724bdc2ab054d 0x3541f0497d898a)))) (q (q (q (w 0x260623c896c92ff 0x24a24c1c97f0d11 0x6ec4b849858386 0x261e1c4844292e3) (w 0x10624c4c47708c5 0x10624c5c97d07a2 0x1b44448898d9292 0x264609f8666931f)) (q (w 0x1b4420c8689085a 0x258c344498f931e 0xff436886431327 0x1b5418c853f12fa) (w 0xecc1ee499592e2 0x142d685d10bd6 0x1aa436480d3019e 0xc6401e868907c2))) (q (q (w 0x1b4444886cf0d9a 0x25c436a83bd0a16 0xf636786cd132a 0x262a2f5c31907c1) (w 0x1494294844d0162 0x1b2c01e80130a7e 0x25c6212843e8d53 0x20343338689027e)) (q (w 0x1b7c36886cb1122 0x263c05885290a82 0x1aa4365803d0026 0x262e27185a28d53) (w 0x1b342b6898f8daa 0x1b7c29687f70d8a 0x1b2c25385250a82 0x11ba01ec03d0d52))))))) (q (q (q (q (q (q (w 0x149401e832112d6 0xf636586a9094e 0x1b3418c89930da1 0x25f41fe86430d9e) (w 0x25ca354c6d50a7e 0x52c32186c704f6 0x255a4b9c137028a 0x2254151497d857e)) (q (w 0x252c11484a91327 0x17762ee8302932b 0x15b42d149978706 0x266e2a086df1333) (w 0x57c44a81d90265 0x257c321861f017e 0x263408c840d12c6 0x25cc3448009000e))) (q (q (w 0xc643618689132a 0x10fa08cc6cd0d9e 0xb344ab49739322 0x22444c18118931b) (w 0x1b4436686cf0632 0x46636a803d0d52 0x14944a5899b0d89 0x260e4bf86c28d53)) (q (w 0xc6444884e30d52 0x1b3c36886cd0d12 0x46425385250a7e 0xbc23841198daa) (w 0x14944b5846f0d53 0xf601e8119089a 0x118a08cc445096d 0x1b643db896b88f2)))) (q (q (q (w 0x56c16c49958daa 0x26761c084409337 0x26524c0c4e31301 0x4f416c4995888a) (w 0x26860ad843e933f 0x15924d1c3810879 0xfcc46a49a584fe 0x269e1f2856691ab)) (q (w 0x13ea4d4c52f0b0d 0xf9421f49ab871e 0x9640158194935b 0x3241f049af84ae) (w 0xc424d9c6431363 0x1b2c01e89b58996 0x26de18c83dc807b 0x199a4dcc13f0881))) (q (q (w 0x26ee09b813f0256 0x4dc0a582eb0d8d 0x26fe1da8310937b 0xf601e86cb0996) (w 0x9724e0c38f0879 0xc0a4e1c475005a 0xbc19045d78bae 0x11ba4e2c46f08e2)) (q (w 0x121c2b049c7892a 0x272e09f84429393 0x24ca4e6c13f087d 0x12442b349cf905e) (w 0x15b40dc86c493a3 0xc441a784b50b46 0x274e01e87b70d96 0xf9436889c10d99))))) (q (q (q (q (w 0x14f4499891d0836 0x1b6401e89d30dbe 0x176e2ed830293a7 0x170a4eac54b0a49) (w 0x118a40cc3031032 0x1b3422289d78632 0x11e4367834f095e 0x1b643db89d30dba)) (q (w 0x1b2c18886d5007a 0x27661cf850493a7 0x118c234819f0909 0x2776035837a93b7) (w 0xdf24efc9890a01 0xe7c30f89e180d6 0xc6427189df0702 0x111436786cd0d12))) (q (q (w 0xc0a4efc34f095e 0x277c4e948fd91fa 0x1b5401e86cb0622 0x1b1c10c861e93a7) (w 0x9224efc14b0292 0x26242b049e381aa 0x279e18c87b093cb 0x275a4f4c99d0a09)) (q (w 0xff44d949eb89c6 0x138c18c89e507ca 0x111436786cd0d12 0x274c36a853f0a4a) (w 0x279625e84f49367 0x1f024f6c42b0b2d 0x16064e089810b02 0x1b5418c89950a49)))) (q (q (q (w 0x1b544c48502932b 0x24441d289ef842e 0x1b342718319132a 0x1b3c36e86d5061e) (w 0x274c4d98525088a 0x72c4dd4995807a 0x12c425784170886 0x11144f749f18d12)) (q (w 0x24441c083a513e2 0x138c18c85810db2 0x1b4444886d50d9a 0xf641eb85410dbe) (w 0xc3c36e86cf132a 0x16064d9803d13a6 0x1102488c9b90ccd 0xaac17349958836))) (q (q (w 0x26e618c897e9367 0xa924e9c34706ed 0x11dc28149ef857e 0x27ce1a7831093e3) (w 0x1b2c4e288910fd1 0x14bc368853f0dba 0x27cc2c0844d0a4a 0xf422684af0d96)) (q (w 0x121c28045818b02 0x27de13b82d893eb 0x95a4fcc26705b9 0x15924fdc2590056) (w 0xbfc22849fd84fa 0x27fe05380c288a3 0xc82191c2f90645 0xbf41dd432185f2)))))) (q (q (q (q (q (w 0xd4e17d83528777 0x241a3e7c2fb0f9d 0xbf4479490785a6 0x24e617c893891e7) (w 0x6ba2c9c3d70b25 0x115c24041af82e2 0x14ee22d853a8903 0x120a1a6c2f30699)) (q (w 0x115c242448388ae 0x14e622d8538890b 0x612112c1730449 0x116425f418582de) (w 0xece17a83b2897f 0x61a0c4c16f0311 0xbc418e416f82de 0xc760ba8448830f))) (q (q (w 0x88a0bac1750895 0x1afc2e6422382e6 0x112e2b6889c8893 0x25322d4c45b0b51) (w 0xfbc4ba45cd8ada 0x16ae2d58004913b 0x5e2002c5ad0009 0x16d40bc45ad8b66)) (q (w 0x16d62db81788b67 0x5e22dbc5b902f1 0x175418141798b76 0xc0e2ec83028b73) (w 0x15d22ddc6130ae9 0x183c2fa45758c2a 0x176630785de8bab 0x16ca2dfc60f0b7d)))) (q (q (q (w 0x18442dc45b38c22 0x16d630685b48b73 0x17da2ebc60d0bad 0x18142db45df8c0a) (w 0xc0e30283028b6f 0x16aa2f8c5f30be1 0x17cc2ed45ab8be6 0x16c62e885b08bb7)) (q (w 0x122e1c5d10b85 0xbdc18e40058ba2 0x5d617b8174863b 0x5d218ec4550639) (w 0xbfc227417588aa 0x174617f801288ab 0x4a2f9c6b10025 0x1cec00942ef85de))) (q (q (w 0x17de34980128beb 0x4a302c73f0025 0x1d1c009460d8e96 0x184633880128c1f) (w 0x4a309c74f0025 0x18a400946158e86 0x16a60b985a88ce3 0x176a39dc14912bd)) (q (w 0x8ba1f4c3f107d2 0xdbc282494d8322 0xcbe197881a9403 0xf7a501c2b105b5) (w 0x32c1ef4a0581aa 0xfa61f48178940f 0x14b21e5c3cb1279 0x168a49ec527079a))))) (q (q (q (q (w 0x137c2d14a09911e 0x14040e985069417 0x283e0eb859a941b 0x2722508c56b0b45) (w 0xb241754a138a7e 0x285e1c989dc942b 0x96a50cc54b0a51 0xae416d4a1b8322)) (q (w 0x287e4668504943b 0x288623b817b08e5 0x1f32511c46b04ad 0x230c28347cd8436) (w 0x64443e4a25890e 0x289e114811704ae 0x1672514c34706f5 0x97c4d94a2b8582))) (q (q (w 0x28b62b985a29367 0x1412517c0c907bd 0x12e427a4a31898a 0x28d61f98a2e9467) (w 0x12da51bc4b9095d 0x9c0094a39839a 0x28f626c85a29477 0x180251fc5db0bfd)) (q (w 0x26dc36a4a41800a 0xb6447185569487 0x12fc2ed860291c7 0x16cc2fe8480897f) (w 0x29161d583dc8c07 0x1b62523c56f0b45 0x97c16e4a49947a 0x29362b885a29497)))) (q (q (q (w 0xba225ec4bd1035 0xbaa527c2ed039e 0x294e10a8a51857a 0x159252ac25f1135) (w 0x150c4a34a4b9496 0x29662a1859694af 0x140a52dc4871389 0x86c1524a5d898a)) (q (w 0x4bc05280c094bf 0x1fa42804a618266 0x298e2a385968fd3 0x190c166827b05d1) (w 0x29960a581450d8e 0x1202533c155087d 0x10dc1884a69834e 0xb342ce8435886a))) (q (q (w 0x4fc0a586670d8e 0x24c2535c4430d96 0x14c42c3493187a2 0x29be16682ea94db) (w 0xbaa538c48908dd 0x29943334a738432 0x1402532c137027e 0x140a53ac339066a)) (q (w 0x141a53bc505067a 0x11344ea4a798432 0x29f622684ae94f7 0x154c2ac823f0a75) (w 0xd641ab8376847f 0x140c10b83a494ff 0xc341878a818a02 0x14bc2a9847714c6)))))))) (q (q (q (q (q (q (q (w 0x12541c6dd0b2e 0xdf41bb803f0032 0xf8404f83b2800b 0x4d4344401987ba) (w 0xf424487be813f 0x2a161b38352826b 0x1674543c1c910a9 0x29144ea4a898982)) (q (w 0xf409a830d0626 0x2a2422688910d9e 0x62545c4df0dae 0xdd41c488fd91fa) (w 0x16041928302951b 0xf7400c83ab0bd2 0xc9636d86c90da6 0x1b2c18883b50b01))) (q (q (w 0x2a4618f887c951f 0x12244ea87bf0772 0x14c1a78a8f061a 0x2a24545885514fa) (w 0x137c36b841b089a 0x1b7c2608a829517 0x2a4e448841b1507 0x29a62a98a690aad)) (q (w 0x1b4c54ac5b90bfa 0x1b5a54bc4e90d92 0x2a662d184df098a 0x1fa629883810fd1) (w 0x12d40e389bd0d11 0xf8404f8378937b 0xde62988a96813f 0x26f254bc8910885)))) (q (q (q (w 0x27a4dec4b50392 0xc5454b89bd068e 0x224436787e906f2 0x2a4c36e86db0842) (w 0x168c26f86d71516 0x27e54c898b0daa 0x1b7c2608a8914c5 0x1b5c04f83bd083a)) (q (w 0x262c36a85a309be 0x17bc214409f8836 0x27c52443798bae 0x175e2988a94813f) (w 0x17be261834f095d 0xdf41bb803f0699 0x175c1d683dc8fd3 0x138c1ba83890706))) (q (q (w 0x1b5c54185d7887a 0x1b7436486d309be 0x1b3c2d1850b0db2 0x200a531c09f147a) (w 0x1b7c41784891346 0x137c2eb86d50dae 0x1b2436986cb09c6 0x28f436c86cf0dba)) (q (w 0x175e2d18a63013e 0xe0c1c484e31529 0xef45228a7a9347 0x2a324d1c3751346) (w 0x1b4c1c189a30a6e 0x1b7c36786dd0d92 0x1b6426f86d71512 0x1b542eb86db147a))))) (q (q (q (q (w 0xd3c547453789c6 0x4d42448a7d1347 0x14dc21e41358f7e 0xc4c522409f813e) (w 0x16042608a748a6f 0x27c1e5853714f6 0x1b5436b844d026a 0x1b6436784e309be)) (q (w 0x168c2eb86db147a 0xf2e0a582d8813f 0x175e53d830d0b01 0x187a04fc891013d) (w 0xe041c88505042e 0x15a4549461f8982 0x27c36d856f0dae 0x1b7c448861f087a))) (q (q (w 0x1b6c2b786d70ad2 0x207c3634a63813e 0x2a0e22187c5026e 0x2a2e08b83510831) (w 0x15a436f841b1505 0x1b6c448843d071e 0x1b641c78689013e 0x5142214a6394c6)) (q (w 0x14341ef4a8d871e 0xf40e18a909527 0x2a5e2268a7d096e 0xd3c1a88a91151d) (w 0x15b41dc86c5152e 0x4d454486df0bae 0x2a4651c8a7c9513 0x175c2098a97889a)))) (q (q (q (w 0xc7c23a4a9994c6 0x2a0c3444a9b8322 0x2a2436c8a99071e 0x2a0e5318891013e) (w 0x175e2eb840f152d 0x2a2623a833908e1 0x14942c8840b14f9 0x25b436c4a99889a)) (q (w 0x1efc09a84b908ee 0x2a64207853714fa 0x27c2d08a830bae 0x4d653188910d9e) (w 0x1672207c38f0885 0xd4c1b38537858a 0x4543f28a268baf 0x14a429785d70832))) (q (q (w 0xa742cd4a278452 0xefc54a852f0a52 0x110c21f83890706 0x44c333813f07be) (w 0x1b0c06a85d70832 0x117436486d3144e 0x15cc362856b0dbe 0x298c09a86890dae)) (q (w 0x1b7404f86cf1122 0xb1415345d789d2 0x175c08b841900a6 0x15cc362856b0dbe) (w 0x175e04f81350dae 0xd4c185836714d5 0x1b641c786891122 0x44c4c88442944f)))))) (q (q (q (q (q (w 0x15ac36f8a270832 0x1a2436b85730d8a 0xe3c04f8891026a 0xb622ebc5d70db2) (w 0x30c36388d31376 0x8a415582c70582 0x251c15482a70a82 0x45c20c8053008e)) (q (w 0x1b7434485d7001a 0x1b142b586df14c6 0x27c09a86d70ae6 0x175e16082a6808f) (w 0x234e11482c50549 0x1a244698a050d85 0x1b3c02383ab082a 0x15ac36f8a631122))) (q (q (w 0x4d436b85730d8a 0x27343444047813e 0x10cc333841b1122 0x1b5c2b586df008e) (w 0xb62023c09f026a 0x73c53b413584be 0x1b64260859d11a7 0x29944c14991871e)) (q (w 0x160434489910886 0x15b42b986df0dae 0x26ee36a83190d8a 0x152c53289910885) (w 0x14a42278581061a 0x26ec36582291296 0x1b3c4488a63008e 0x1a244c18689013e)))) (q (q (q (w 0x11c36a83191122 0x44c15249918d9e 0x14a421c85931377 0x1604114830b061a) (w 0x15ac2b686d70d8a 0x224436789830dbe 0x260c21989729307 0x27c4c8841b0d12)) (q (w 0x1b5418c8a631122 0xc6452286cf008e 0x224436780470daa 0x27e11982a8808f) (w 0x224619d83411005 0xa9a4b9c3470f61 0x26460e18983821e 0x162a05bc0bd016d))) (q (q (w 0x1efc36a454f8a9e 0x298e0dc84b6944f 0xaf4532c1b9054d 0x27961c289e494d7) (w 0x95a506c4891419 0x12244014a838452 0x11e02386d0952b 0xc4254cc4250881)) (q (w 0xbb254ec431085a 0x28e42574a9f8432 0x28964ce8a249473 0x6be2da85c5035d) (w 0x20ea2dac38f0881 0x200a2e2c7e90bc6 0xe041c786d9091a 0x1fa651f84828bc7))))) (q (q (q (q (w 0x141251fc27d05cd 0xbc0c94aa18432 0x972551c47108de 0xf942214aa5846a) (w 0x2aa61f28564954f 0xec61d880cf07c5 0x1f12555c48d0621 0x13145404aad87ca)) (q (w 0x121c48a830d061e 0x2712540c0471492 0x1f62557c46f066e 0x129c281850113be) (w 0xc424efc3e50da2 0x190c558c3ff07fa 0x140426188610192 0x1b3c365838106ea))) (q (q (w 0x26f2430c48707ca 0x26f61f28443098a 0x277c4de88610b45 0x1b443658487155e) (w 0x1a245408a49008e 0x26f614082ec90c3 0x1ed2430c861131d 0x24523dac3d106d2)) (q (w 0x140a4efc30d091a 0x121c2ce8a81839e 0x22542ce4ab38982 0x292255bc4c9156b) (w 0x159a524c0471566 0x29244c74ab38502 0x178c488498f90c2 0x244620d882f0866)))) (q (q (q (w 0x11c3658861131e 0x1b5a430c6890da2 0x276a430c8611416 0x259a4c7c5db0bfe) (w 0x132429b4967869e 0x1b7c36286d71493 0xa9c05882329573 0x2ae255ec2a31577)) (q (w 0x1b6c2b485710ade 0x1a2436886cb1222 0x15a436f856f0dae 0x218602386db10c2) (w 0x2446186833d1229 0x255251bc347146d 0xb0c5324ab98702 0x2b06167859c957f))) (q (q (w 0x11dc4014ac38992 0x138c26c885c958b 0x247e1c7891e90bb 0x2aba563c4d30b39) (w 0x1412564c6cb089a 0x6e41514acb8702 0x268c54b4acd8452 0x6ec25b49a38916)) (q (w 0x14b41dc841310fa 0x14b243ec567049e 0xf44e74acf8772 0x85c2844ad18d96) (w 0x5543634ad389a2 0x199e16786670596 0x11043338a330b31 0xe3c5194ad5871e))))))) (q (q (q (q (q (q (w 0x121c41786d91266 0x28ce36584770682 0x24ca50dc0d91435 0x2b5e29e8a0f941e) (w 0x283a56cc2290549 0x282a56dc48b105e 0x290a56ec6d70ad6 0x2a3c1d5834f14fa)) (q (w 0x1b5a521c581007a 0xd0442e8a431422 0x1b3c43083e5008e 0x190c4d886889487) (w 0x29141f2858107fe 0x2b2436a831907ca 0x1b3c43080471486 0x24ca2c0c6df15ba))) (q (q (w 0x178c21e841b0992 0x11c1f286d115a2 0x14022f1c8610b02 0xe041c786d9099e) (w 0xf943688a33087a 0x137c02388610b02 0x283a519c5e30dae 0x14f45198a0f8836)) (q (w 0x28ce02388610b02 0x113c18c8a450a49 0x178c3678a330daa 0x1b2c1f285810a7a) (w 0x289a2c0c04710c2 0x21f22f1c3130632 0x27142388aa3063e 0x1b5436b87bf089a)))) (q (q (q (w 0x1b2c27184df10ba 0x21842c085a310fb 0x27942e24a27808e 0xc644e083eb07ce) (w 0x1b4c1c789a30daa 0x11dc43e86df0d92 0x12d24d1c6d70d9e 0x2a3c01e834f0372)) (q (w 0x15f427a403d891a 0xf436c838f1346 0x15ac36b887d08ee 0xf636f856d0d8a) (w 0x1a224d1c05f0125 0x1b1c1c784410296 0x27041f786431566 0x1b44513803d0d9e))) (q (q (w 0x279602388610b02 0xa8a519c4c50a01 0x12c4281851f039e 0x1b642b084c50372) (w 0x1b142b586d713ca 0x289c01e86df0ada 0x11c43086d10b02 0x11ec54b86d493cb)) (q (w 0x1b4c3d885c5068e 0x21f41c786d70d92 0x178c210841d0afa 0x15ac36b89e50d9e) (w 0x1604513803d0dbe 0x11ee43080470da2 0xe0419283eb0b89 0x178c23d86d91466))))) (q (q (q (q (w 0x279420e84210d9e 0x289c2b586d7007a 0x1b2436986df10fa 0x1b4402388610a16) (w 0x2b54368403d8b02 0x14f42b0885d08ee 0x11c01e88610b02 0x11ee2678598864b)) (q (w 0x133449945c58cce 0x178e1da882f0622 0x110430f844f0a4a 0x1b64243848d0b8a) (w 0x158436886cb064a 0x21842c0803d0a7a 0xf429e8a0f008e 0xb9a01ec04710c2))) (q (q (w 0x8a44d74047857a 0x113e2668ab0864b 0x160618685431239 0x16622e2c4870329) (w 0x85c282461f8992 0x281a369c4c50ccf 0x9fc55146d787de 0x295c188485d8ace)) (q (w 0x20bc52c831090c3 0x24760a9844090fb 0x20e24f2c56914d9 0x8042d748398a62) (w 0x283e16082a2940f 0x88a513c3811005 0x182429c4223846e 0x45c4c24a338bb6)))) (q (q (q (w 0x291629f85249487 0xc4252bc3b50a49 0x24c626088911262 0x85428281d705d5) (w 0x29b611682a894b3 0x8fa547c48710b9 0x95a11fc5db0c12 0x16442b04ac98436)) (q (w 0xf601e86cc95a3 0x2b562cb87b50ac1 0x13342cb855b0a01 0x2b7e0e9859895bb) (w 0x1522570c1f505cd 0x11142324ae387a6 0x2b9e1ce844095cb 0x271a574c137087d))) (q (q (w 0x2bc00949c7889a 0x137c37440af8056 0x6f41534aeb8de6 0x2bbe0d481e495db) (w 0x110a578c9710cd1 0x15b451e4af387de 0x2bde13b86f895eb 0xaa257cc38f0fe9)) (q (w 0x113425b4afb837e 0x11f423f84bc95fb 0x2bfe26a890c88ff 0x1bca580c56d0dc1) (w 0x230c0f74b038ad6 0x2c1e0fd82da960b 0x2c2613882b705b1 0xb62585c1f70b59)))))) (q (q (q (q (q (w 0x5e2586c2ad04de 0x257c3744b0f83ee 0x2c4e13a85ae9623 0x149258ac113054d) (w 0x7c258bc3d30792 0x121c52e4b1980ee 0x2c7610881ee9637 0x280a58fc1bf054d)) (q (w 0x113458b4b2183f2 0x2c9610581ee9647 0x2c9e0f881c703e5 0x24e2594c21103e1) (w 0xc3420349398052 0x84c50a4405880a 0x2cae11682a4880f 0x2cb6163810b0259))) (q (q (w 0x29609780a50265 0x2c8c55783410621 0x1fdc5674b2f889a 0xa8a598c6e7104a) (w 0x1412599c2a70162 0x8a43bf4b35839e 0x2cde2b685690e0e 0x198a59cc1530cc5)) (q (w 0x6b42514b3b8566 0x2cf60bd81e68947 0x221a59fc8cb08e9 0xd8c1d24b418416) (w 0x2d1605680129687 0x11a25a3c22f0a59 0x80c5014b49888e 0x2d360c6825a9697)))) (q (q (q (w 0xaac15882a50e09 0x2d460bd824c969f 0x11d25a9c1cd0a05 0x54449f4b558326) (w 0x884154870296af 0x10cc3394b598436 0x2d7641582dc96b7 0x18125afc4330ce9)) (q (w 0x7f40f14b618302 0x159c23b84f696c7 0x2d9e0fd89f896cb 0xa525b4c215008d) (w 0xa423a4b6b835a 0x5ec5644b6d804e 0x2dbe0fc82da9593 0x25a2489c17b1225))) (q (q (w 0x123428049698a7a 0xa6c204859a96e3 0x2d41178413096e 0x2dce29e85270a4a) (w 0xd9e2588367096d 0x186a5bac39313c1 0x18aa5bbc06d00e6 0x2dde5bb869500d2)) (q (w 0x13f25bcc38f0c55 0xd042484b7b8726 0x2dfe15c867696fb 0x1c7c34781490c49) (w 0x2e0e2098a629703 0x149c29280b5045e 0x1a540828672970b 0x13644b64b878e06))))) (q (q (q (q (w 0x1a84082867e92db 0x25c43394b898e1e 0x13142584b8b8eca 0x1e4418c837e971b) (w 0x7ec38d4b8f8ebe 0x2e4627a84f7071e 0x2e4e25881d7054d 0x2e5638d80730d1d)) (q (w 0x1ca24b9c973096d 0x17da5cbc639041a 0x7b401380491666 0x2e660d882a703de) (w 0x7bc0f680491475 0x2e6e1538b331477 0xf5c2a34b9d8362 0x2e862ce8b9f8b32))) (q (q (w 0x9725d1c20b1475 0x152a5d2c18b01b2 0x28ea5d3c527127a 0xe442204ba9822a) (w 0xc825d6c4251757 0x113423a4baf9512 0x1c8c18c871c9763 0x2ed622684709767)) (q (w 0xb142648b9f1491 0x2ede1898474973f 0xa8a5dcc3910fe5 0xb1455e4bbb8466) (w 0x23ee47d8546977b 0x12c25dfc4cf1681 0x2f0e0da8bc18992 0x2f160d888f1054d)))) (q (q (q (w 0x1d7a2a2c8fb0a89 0x110a1cec391073a 0xdf247dc93b16f2 0x13042814b798726) (w 0x2f260db82a6978f 0xa9a480c9010ec1 0x14f42cc4bcb8096 0x2f3e036837c979b)) (q (w 0x12da5e8c3190de1 0x10943314bd3837e 0x2db40c781f097ab 0x9401581f097af) (w 0x95c5edcb4517b3 0x20bc2ce4bdd84b6 0x2f860e481cd17bf 0x15b434f81b90d19))) (q (q (w 0x74c5cc4be38ad6 0x6d45c64b9983ae 0x158c5be856497cb 0xf4c18689d097cf) (w 0xcba4e8cbe70a92 0x13d40d0823b06b2 0xcbe27b85890b0e 0xea25f3c4db09f9)) (q (w 0xe921d3c3a70616 0x2f840f643a9861e 0x7340e981ec97c3 0x13940fd891a97d3) (w 0x2fae28f84509237 0xb9a58ac2c71629 0x5c0184bed8582 0x21c221837d0666))))))))) (q (q (q (q (q (q (q (q (w 0x121c28140178722 0x2cd62678b348063 0x1a6430d891d0cc5 0x133c2ce841b0866) (w 0x133c46983a10702 0x1a7c4368a2c91a7 0xe945a18369156e 0x234c5ef82c50d1a)) (q (w 0x1a5a5f7c693099e 0x21f4352844307da 0x2fbc1cf869902aa 0xb3c16586630d1e) (w 0x1a4c1c088d317be 0x123441748d3899e 0x2fc6260859897df 0xc425f9c15b1281))) (q (q (w 0xcdc3df4bf58742 0xce419043378682 0x2411581b51546 0x4c459d4339889a) (w 0x6d44b286889677 0x14942a0822f10de 0xc7c1a78311076a 0x113434983390bee)) (q (w 0xce60dc80530d2a 0x27cc18f83b90bed 0x14c19c852d127a 0x17da19cc44d0d26) (w 0x1a625fbc3b906a2 0x275426086a112e6 0xc4c186831f17ee 0x113419c84b10d2a)))) (q (q (q (w 0x27145c6849492e7 0x1134349833912e6 0x25ce0e68a7c8673 0xce622683391521) (w 0x113418f8bf71521 0x27cc4b983669523 0x11343498a910622 0x17da4b9c3390a7e)) (q (w 0x11c4551802f0456 0xb412d822e805f 0x11b42ae83210012 0xd9c0dc81b5005e) (w 0xce429f86930622 0x2cea236c44d0a5a 0x75c2c385890836 0x6d425884b903b2))) (q (q (w 0x1a342b6844d005e 0x17dc3fb80b1014e 0x14b4236848b063e 0x1134349852f12e6) (w 0x28e2017c6a70672 0xbc22685250826 0x13244008854805f 0x6ec4b7431f8a7a)) (q (w 0x113419c831f005e 0x2a241278566805f 0x25342fb431f8916 0x27ca236c0b50673) (w 0x149c49e854b0916 0x29f40dd869308da 0x11d42bb81b9039a 0x11b601787bf089a))))) (q (q (q (q (w 0xce4004822b16a9 0x6d4567833988ea 0xbc22681b90376 0x25ce4698504929b) (w 0x2db404b8b630c35 0x136c19e83430bee 0x25cc3508495129a 0x14b423686a70a7a)) (q (w 0x6e434483390a4e 0x7340e381cb036a 0x11d40bd81a90376 0x11b601787bf089a) (w 0x8ba4a6c44d1782 0x2492548c18d1732 0x236c04b861b16ee 0xbc23a817b0672))) (q (q (w 0xce634484db089a 0x25c30d81fd09ed 0xce41148b5516da 0x149c548868909b6) (w 0xc3419e83430a96 0x1efc23a8477092a 0x74c35084b9005e 0x11b4258894d03b2)) (q (w 0x14fc52b4339889a 0x1a4c19c848b0622 0x11b41b3802f0f7e 0x11342368b8d089a) (w 0x11342368b8c8673 0xc3429f89c6929b 0x27542458310938f 0x2d429284c9138e)))) (q (q (q (w 0x12c401787bf0d26 0xce4226846d06ce 0x13242a54339929a 0x149c49e83110916) (w 0x11b425883670672 0x1a4c226802f0f7e 0x1a342b686a6805f 0x11b613e80468673)) (q (w 0x167e21a82cf0b3d 0x253638983f30c8d 0x194a4e3c33d0929 0x1e02548c3ed07e6) (w 0x2cee548865f07de 0x2d8e3b383f90ca1 0x2e6629080b50469 0x1dca5fbc31908cd))) (q (q (w 0x1d5259dcb3b16c6 0x25a5fcc64f07de 0xfbc32c4bfb8686 0xfbc3bf4bfd8ef6) (w 0xb2c1734bff8cba 0x7b2601c2071803 0x2b411a4c058096 0xba2603c25b04ae)) (q (w 0x302e13d8c098592 0x7c23fec1c10ff9 0xbc3514c05980a 0x13ea607c69d181b) (w 0x159c59d4c118406 0x6f45a24c1387ca 0x1fa260ac2a5054e 0x1fa622b82f1062a)))))) (q (q (q (q (q (w 0x1fc430d815d0d31 0x106c47a84fa8fe3 0x305e082829691eb 0x13842d14c198566) (w 0x1fbe27087ee9837 0xabc60ec15505b5 0x30861878402983f 0x2ba229c2ff08a5)) (q (w 0x1fc45c040af85fa 0x2a465488b628fe3 0x2b4a4f6c54113d9 0x6d45924ad3873e) (w 0x2dee26c8b7a96c7 0x28ca251c5730945 0xbf42f14a3388b6 0x2e060aa89708bc7))) (q (q (w 0x12f23f4c3190fd1 0x115c23f44bd88b2 0x2d2626e8b4888ff 0x1ee03d800700f9) (w 0x247a03ec4e10945 0x136450b44a389be 0x285e0ad89f6923f 0x2f3a5c8c4db1721)) (q (w 0x11a5e7c3190722 0x4fc3424c23850e 0x62c5524c258f06 0x309e15c858a954b) (w 0xc821d7c3af0bb5 0x1aa63df844d0d52 0x612614c28705cd 0xe4431e401b8036)))) (q (q (q (w 0xe4433941858eca 0x7340f64c2b8c32 0x186c1c88694985b 0x3c0088812985f) (w 0x308661083a49863 0x8d611a80090329 0x30ce3b283190f2d 0x96a61ac18d110d)) (q (w 0x2cc2964c37804a 0x8ac0d980128167 0x228c3964c319862 0x23ec1ce86369873) (w 0x13c51d48fb8886 0x11c454484949877 0x30fe0e38854987b 0x166205dc0bb1035))) (q (q (w 0x121c2b14c4191fe 0x18bc1c987569887 0x2ebe5d78474988b 0x12d2623c4510961) (w 0x14c43ba4c4986a2 0x240c4334c4b8ee2 0x313e005860e989b 0x166a628c1b11665)) (q (w 0x155c2978c538866 0x25ce267897298ab 0x205a62bc1b503d9 0x8542364c598022) (w 0x316e446840288db 0x167262ec0ab0549 0x151423d4c5f899e 0x7341514c61899e))))) (q (q (q (q (w 0x2bfe1c98afe98c7 0x1d82632c207008d 0x173a633c6390726 0xc3c1a945cf8b6e) (w 0x31a60d882a686a7 0x2e6a635c5310df1 0xbec5314c6d837e 0x10942da4a6385fe)) (q (w 0x31c615e82e898df 0x2a2a623c18d188d 0x45c1544c7387ae 0x31de16182a698eb) (w 0x31da605c1611815 0x31ee0de8c79821e 0xbaa63ec07703e5 0xac12c4c7f82c6))) (q (q (w 0x10fa640c2291506 0x10342ce4c839676 0x321e20b84b4990b 0x2e7a644c47716f5) (w 0x322e15e81b90fb6 0x86c646c2ab0545 0x324606c80f8991f 0x59a649c40d054d)) (q (w 0x9c61b4c958426 0xcf419d8566986f 0x325e1018b7a867b 0x23c264cc2290a91) (w 0x7ca64dc2a90092 0x82c0f64c9d8316 0x326e64d82a2993f 0xaa2650c1cf1809)))) (q (q (q (w 0x89c12c8ca38156 0x329e0e98ba0994b 0x225a654c1d30961 0x63412b4cab87e6) (w 0x32be2128698995b 0x1a52658c4d70d39 0xfb421f4cb38632 0x1a8c017869e996b)) (q (w 0x159a65bc5690ad6 0x2b8c2b34cb9935a 0xfc42a94cbb8ac6 0x226265ec4bd08fe) (w 0x69440d489984da 0x21c16e844106c2 0x1cec1f583e7010a 0x206a65fc06b0722))) (q (q (w 0xd840d2833307ce 0x21c16e87c50882 0x13341d24085810a 0x1ba2043c5030a0e) (w 0x1920d2c75b0302 0x16740ed8125011e 0x28e426781c50a0a 0x19600782fb060e)) (q (w 0x19418884cd17bd 0x19629e854308a2 0x23e27284e10f1d 0x49612d80d902cd) (w 0xb9a0e2c4871545 0xd861658333842a 0x158a660c06903cd 0x15c44504cc38a7a))))))) (q (q (q (q (q (q (w 0x33161cf83109143 0x1662663c31912c5 0x6a40f64cc98582 0x157423d4ccb82f6) (w 0xb2c10a83610a06 0x15742814ccd899e 0x15c42b7870c999f 0x354063865099a3)) (q (w 0x3356110824899a7 0x191c34680c90e09 0x191406486ea99af 0x5143174cd399a6) (w 0x6043ca41418282 0x203c4114cd98df2 0x25943624cdb8016 0x18bc3f88b6e8d8b))) (q (q (w 0x1cc1bf4cdd8e3e 0x3386272831919bf 0x2f02671c0d50495 0x6a40f14bc18372) (w 0x339e0c0889899cb 0x33a6133814305b1 0x33ae273807303cd 0x1d5a676c4e50b45)) (q (w 0x3543b34cef92ca 0x314c33a4cf18d32 0x14bc5544cf38eea 0x33de2c5843f19eb) (w 0x1c9a67ccc170d2d 0x1d723d7c9090f5e 0x1f2484c4e709c2 0x834175407d8976)))) (q (q (q (w 0xa8c12781ec99f7 0xbf418489d499fb 0x8a42944cff85fe 0x340e10982ea9a03) (w 0x341618c84e306f9 0x2a82486c3931219 0x334c66a4aa18982 0x13543b74d078dd6)) (q (w 0x6345f44d098eda 0x343620d812e9a17 0x1a5a687cb3b0885 0x226c33a4d1180d2) (w 0x345620e85da9a27 0x155268bc87f0b45 0xadc2d74d198af6 0x34760df8b149a37))) (q (q (w 0x347e13882ad05b1 0x182a690c1d71735 0xfd4120853b140e 0x348e16c85590aaa) (w 0x3496210841d0bb9 0x34524c3c3f7130d 0x142c6034d158842 0x34a641582d89a4f)) (q (w 0x202a695c18d1879 0xab45894d2d822e 0x2c4e0fd82db0fba 0x98e13582630b5d) (w 0x326a697c4d50b45 0xe3c3aa4c9b837a 0x34ce0e188429a63 0x119269ac0d901ed))))) (q (q (q (q (w 0x16fc23c896b0036 0x215200dc2710b5a 0x7040f7496b836a 0x6c23c8d229a6f) (w 0x2eba00dc20103f6 0x28dc4a9420196da 0x11dc5f34a3792da 0x34e621286749a47)) (q (w 0x10fa69dc39b097d 0x261c2d78d250a9e 0x280a2a7cb0905b2 0x34c42214d3d83ea) (w 0x52c1588d289a7f 0xac416c4d418e3a 0x35162b68d169a87 0xc26a3c1b50ed9))) (q (q (w 0x352e3b78d49839a 0x228e2b684d51145 0x34bc3b7820b1a95 0x1d9c2b68d411a8a) (w 0x35063828d470d2e 0x1a5c6a3c3cb0ecd 0x1c744158d4b8562 0x351e1588d469a9b)) (q (w 0x130c6a7c34f0969 0x1cd46a9cab11aa3 0x12d41b185049aab 0x123418884c50416) (w 0x35542b285670a7e 0x352c12f82670ca2 0x52c69f4d558e6a 0x118a69fc3e50ece)))) (q (q (q (w 0x34943e281750652 0x162c50384f10bf6 0x1d9c0a58a030b12 0x15b435a87690e66) (w 0x159c29784770562 0x97c1308d3f0aca 0x21fc6aa876f1a96 0x142c3b686970ed6)) (q (w 0x12e44608b849a7f 0x353469f8855089a 0x1c74158856d0dd6 0x13ac25f4d3f8eda) (w 0x16241e0833106be 0x17242ab85551072 0x1ccc3b9882b1896 0xac42b685770ed2))) (q (q (w 0x1d521e0c7710e3a 0x35363b785c989b2 0x1cd42438d530acd 0x1f1467a85889aa7) (w 0x1dbc16d84ed09d6 0xac42b6814b1aa6 0x97c13386510ece 0x1c7443f83c11a8e)) (q (w 0x1a5c4cc86eb0eda 0x51c5a543c19a7e 0x1f6426889f489d7 0x121c2b383e51562) (w 0x1d5267ac14b0e6a 0x23042b1847712da 0x1d9c67a876f0976 0x194412f82b10ada)))))) (q (q (q (q (q (w 0x35146a5882b04ce 0xf0434b871d0dd6 0x230626f87548783 0xf063828d410781) (w 0x12da67ac2691a85 0xee4209880b0382 0x1134107852d17ae 0x137c26c876d0ede)) (q (w 0x34fe1e0875510fe 0x28526a0c1611429 0x34fc4cc4d4b82c6 0x83c6a64d3f8e0a) (w 0x354e60b86749a9b 0x9326aac56d1a82 0x355466982951996 0x353437582210ada))) (q (q (w 0x341a665c7710e0a 0x1dc41738d4104be 0xacc33a8d4d0e0a 0x332e3828ccb0556) (w 0x2662683c2071a81 0x34fc38286971996 0x341c3284ccb8782 0x34fe09f81450cea)) (q (w 0x1f226a0c14b0ecd 0x3442d247c982f6 0x2ac4509831081a3 0x16964aa839f0742) (w 0xb9a6aac56d1831 0x3534124825f0592 0x19d46838cd30dd6 0x83463f4d4d9aaa)))) (q (q (q (w 0x35366a6869698ff 0x10646abc0b5045d 0x110407f83470836 0x1ac1c8829706f6) (w 0x1a5c69f8d4d0eaa 0x15b4665821b0782 0x8346a54d4d8e0a 0x2c9c0bd82449a97)) (q (w 0x8bc004800d00f2 0xaac10382e704be 0x1bac6a5862d1a9a 0x355433a8d0719a6) (w 0xf043828ccb0436 0x1dba122c7670d2e 0x14f42b28bcd089e 0xb6c12f882b0406))) (q (q (w 0xb3c38e873505b2 0x1db21e0c15f0c5a 0x2f345ae444f9182 0x230638e81f503a6) (w 0x133c2ce8a770869 0x1dac264896a9997 0x1dbc26a84d70eda 0xaac46087351996)) (q (w 0xf0612287750782 0x2ac226bc1f511f1 0x15945e6859b06de 0xb7412f882b0a7a) (w 0x1cd40fa84d71183 0x135e38e82450eea 0x25ae12282cf0ee9 0x13046a5ca2d0ed9))))) (q (q (q (q (w 0x9143ba87050b3a 0x25ac12287750866 0x80c46043c18782 0x18b44b583c10ede) (w 0x1dd438e873502be 0xcfc28343c1848a 0x29451d48c18686 0x1cd40e681d9025e)) (q (w 0x29612287750b3a 0x2926a6c3f50bb9 0xf0426b896b0866 0x1dd2052c2450eea) (w 0xf2a1e0c245128a 0x1dd44a2c53d1056 0x1c1433a82af048a 0x11024b5c7670e3a))) (q (q (w 0x2aa421f4d599a62 0xf0420d8d589ab7 0x20ba1e0c76712d6 0x25142cd496b94ee) (w 0x14a24a2c71d0ece 0xabc4a28d5d8812 0x34a24a2c71d0cea 0x19d415789450a7a)) (q (w 0x9c0cb49458e3a 0x23941b48504832f 0x159422a8ab10982 0x330c29e8851090e) (w 0xb6439a825f1056 0x19d415782450eea 0x1dba6afc71d0e0a 0x1a5c0528d5f0782)))) (q (q (q (w 0x1c14052894509ae 0x29634b82450eea 0x1dca1e0c8c70e39 0x1bac297853d114a) (w 0xf0462987670ca2 0x194413382450eea 0x9221e0c6eb0e3a 0xf0226bc5a3051a)) (q (w 0xabc67443c1814a 0x29432883c10cea 0x1a5c38e86eb0e0a 0xf061f2893a814b) (w 0x1dd41058ac31a11 0x22963b885710b46 0x166a4a2ca4d0ee1 0xb3c6654c53859e))) (q (q (w 0x1db2684c7351997 0x1daa6afc4d51586 0x34243b74d6189ba 0x342612287751abe) (w 0x22d26afc4c10061 0x251438248b59056 0x1c144528d091ac7 0xa5a452c0a5048a)) (q (w 0x15c467c4d658ae2 0xabc37587710442 0xabc60b4cf98e3a 0x1c744528675182f) (w 0x1dc411085710d2e 0x229638286eb014a 0x1c726b3c8c30e39 0x34246a94d299a52)))))))) (q (q (q (q (q (q (q (w 0x1a5c38285a11ace 0x314a684c8a50436 0x1dd46b18d290a7a 0x34a2629c2451a12) (w 0x314c33a8cf915ae 0x314e38282450eea 0x29c67cc1d90261 0x147c5cc8b470162)) (q (w 0x19d4118859b0b3a 0x229462982ab055e 0x1c7412287750e0a 0x8840528770914b) (w 0x29637587050436 0x15941f2843f0ecd 0x1dc25ccc41b0a7a 0x97c4158b991aca))) (q (q (w 0x19d4082871d05b2 0x2d7a5ccc6970866 0x229438e8b99055e 0x9143ba8705014a) (w 0x29638e86971a82 0x2392452c0bd0259 0x15cc3b64b998a5e 0x342629e859a98a7)) (q (w 0x12344468ad114ed 0x35062b98d2e9a53 0x133c3b784c90eda 0x1c1412287750b3a) (w 0x1d9c20d8c829aa7 0x106c26789e89ac7 0x27a4573876e93d3 0x1dc24f4c1650c5a)))) (q (q (q (w 0xb2c6a94ae78ae2 0x354e1228775014a 0x358c16589e905d5 0x354c103841b1a7e) (w 0x1d9c1228775014a 0x34fc6ac49e98d2e 0x27a4666876f0ece 0x354c34b841b014a)) (q (w 0x2f32052c2450eea 0x1db43b882458992 0x280a4f4c5730ae2 0x139c3aa4d3f83f6) (w 0x34f669e87749aa7 0x310c2b383d312b9 0x1dac39a876f10b6 0x35966a986ce9ac7))) (q (q (w 0x1194234832b0909 0x35a624585669acf 0x1414446836f0621 0x229e29788a69ad7) (w 0x91a6b2c0a51ac9 0x1dd26b6c26b02fa 0x35be6b287051332 0x2a8a6b8c0730ea9)) (q (w 0x14fc1b383110916 0x4144504d73970a 0xa626bbc2b31aeb 0x3340684d798ada) (w 0x3460ba8464819b 0x6ac0bf817d043d 0x35ee0ba84688357 0x1d9c41583cb0d2d))))) (q (q (q (q (w 0x12344e74d7d8e3a 0x7ec3b784c1178e 0x273a6bfc73503ea 0x36061ff8ab1098e) (w 0x97c13388410ca2 0x1db43b88d7f05ae 0x35f467685730ae2 0x1b3c37587050e6a)) (q (w 0xb5e38e8d6f014a 0x1a5a6b2cd650b45 0x150452b4d7f8296 0x295e0bd8a890622) (w 0x2dca6c1cd530b45 0x1db43b88d85889a 0x35f46b285730ae2 0x35bc38282d70ed6))) (q (q (w 0x35f61e3853a85af 0x1dac22687c91511 0x131c3b783111236 0x16742a084b90982) (w 0x1db43b884330b36 0x35942b98571051a 0x1b3c37587350ee6 0x19d41558d6f014a)) (q (w 0x1c7438282d7055e 0x361e2198d088f93 0x15c4679853d0ee1 0xaac15787c91b06) (w 0x1b3c382871d05ae 0xb5e6b78577014a 0x14623e4c94f11ed 0x17e40bc831d0a6a)))) (q (q (q (w 0x17e64f68cc48a6b 0x13042828cf394ee 0x362e03786969b13 0xfd42ef86070a75) (w 0x11942aa855902ea 0x1dbc10a8bc69b1b 0x36326c7c47708f2 0x8740c087730aee)) (q (w 0x87c0388696843b 0x1da439981e91b16 0x6043b9826b0d6a 0x1db46c78291043a) (w 0xb5c2d085730ae2 0x2943678d6f0ece 0x87637587730e0a 0x1b3c3758181048d))) (q (q (w 0x8766b2821d014a 0x1da413185fb01a1 0x363c10e81810d6a 0x35bc05286cf0dd6) (w 0x1db42d0877305ae 0x1c146b285710ae6 0x8766b886ce81a3 0xd1c3b789530ea9)) (q (w 0x7a40d48afd11be 0x1db422685a10ece 0x1b3c2b887710ae6 0x1dac34b821d1ade) (w 0x2946b2870501a2 0x1dac226896714ae 0x15c43b6877101a2 0x1c1439a8d650ae6)))))) (q (q (q (q (q (w 0x1bc2d540a59ade 0xb2c4f4406f80e2 0x35bc38280a51aca 0x355c292407185ae) (w 0x3462608504814b 0x35aa10eccd30d2d 0xaac14b421f87a2 0x1dd46a3870484d7)) (q (w 0x11345d742918d2e 0xac42b6854e85af 0x1a5c0a587550a9f 0x1d9c35a87690e66) (w 0xa4413a87050eea 0x6d425a42918ee6 0x16e42f683fa94af 0x71c0e984b487f7))) (q (q (w 0x351e0a58a028bdb 0x141428384d11555 0x2fd61cf8bf49557 0x2841114d659556) (w 0x1c12050c299052a 0x117468b42239a7a 0x88c16c825f1ac6 0x1c143ba82b10ada)) (q (w 0x2662111c4e90522 0x1dbc38287750b92 0x30145ed42238446 0xa460c68b4d04ae) (w 0x1c746bf82230e39 0x30d45f042238ece 0x1cd4267820b14ee 0x30145ee4bdb80e2)))) (q (q (q (w 0x2f6e5ed876e97bb 0x88a5f0ca7717bd 0x238433a4bdb97b6 0x140c53b855d0b3e) (w 0x1cd412f820b099e 0x17bc43e4c358e0a 0xf9442084511a2f 0x34453b83810886)) (q (w 0x1cd4260820b0522 0x1dba69ecc3500e2 0x22342f14d638416 0x362e29e88410a4a) (w 0x5ec23284cf13e1 0x362c3b88c07088e 0xa443b584dd08aa 0x358c3b6873500e2))) (q (q (w 0x2f6c3b78c351a7a 0x1196111871d0ece 0x1fd25edc18d18ad 0x347c5034c359a62) (w 0x15c400d81750bf6 0x1da43b58c350b46 0x1c412187050d6a 0x251200dc4970ee6)) (q (w 0x172400d8d2b089a 0x1c436787670e0a 0x1c1200dc57709d2 0x30d63b684d51a96) (w 0x1194111871d0036 0x102c499401b8d9e 0x347e26481b5096a 0x634695c8cd03d9))))) (q (q (q (q (w 0x6d42588d1f08a2 0x34c6038825f0992 0x330a2e4c5c90b45 0x17225bec84116fa) (w 0x1c145be87710ae2 0xd0421a45c989d2 0x2df64208cc31a12 0x172269ec1b503dd)) (q (w 0x347c60345c99a62 0x1c469885c9031a 0x1b3c232801b186a 0x1c7200dc2230e3a) (w 0x307c5af446591f2 0x1c1423285c98b3a 0x88c260871d0ece 0x88c260888703ea))) (q (q (w 0x2d7e1d088f688cb 0x307e53b81c917bd 0x130439a8c3f10aa 0x1dc42b88d82986b) (w 0x6c3828465186a 0x106c2cd44658446 0x7ec47c4c358556 0x34c600d871d1a3f)) (q (w 0x246a2e4c5c90ecd 0x7ec69885c90972 0x1dbc3b9876b0e0a 0x119400d871d0446) (w 0x21540bd8ce48b93 0x136c22684c9187a 0x10fa698c76f03f6 0x14cc1fa8517077e)))) (q (q (q (w 0xe642fd85dd063a 0x15c43fa8b13072a 0x172422e8d310ee2 0x11943b784db03f6) (w 0x1ad43b48733092e 0x88c38e87670e0a 0x14ea18ec7730036 0xfd62aa85590786)) (q (w 0x1c14232c5731835 0xe8428345178eda 0x25242ce45338912 0x6c18e85168b93) (w 0x130447c8bcc863b 0x21f22fdc705128a 0x34453b862d073e 0x13042fd81f503f2))) (q (q (w 0x145c3b584e50e6a 0x17ee4ca859c8a2f 0x200c5e38381039e 0x1fd628b84870982) (w 0xb6c0fa84cf0061 0x133c53a89c4928b 0x19d46c3845308de 0x1fd44a282ab055e)) (q (w 0x1c1439a8517090e 0x347c3b745178ece 0x6c38e831d0a2e 0x27a42d147f58446) (w 0x145c3b784db0e0a 0x1c74111831d0fea 0x11e45f3401b8036 0x122c1ff85668447))))))) (q (q (q (q (q (q (w 0x35fc00d431d84fe 0x2be200dc71d0ece 0xf94420451783f6 0x25161588d788feb) (w 0x6a4f4c22b159d 0x7e448b4acf880e 0x2be63968765122f 0x1fb63f688890f1d)) (q (w 0x1bec444c26905b1 0x137c3b04b138e5a 0x2eac3b14d1f8f36 0x1c6a698c43f07da) (w 0x257c3b14d4b92be 0x361e0d881ee9b07 0x240a6c5c17b0b4d 0x1c6c374850704d2))) (q (q (w 0x110c1c08391073a 0x363e1c887629b1b 0x5e26c6cd8d1b05 0x364616c826104ca) (w 0xadc2d781ff0109 0x11046928d151b22 0x1a946c7cd8f056f 0x1e2c35f872b0f56)) (q (w 0xfb41f588310e9a 0x4dc6c380671b1a 0x364e0fc88dc9b1b 0x1f5616d87d503c9) (w 0x360c5888d931a95 0x984132881a9b2b 0x365e15b82dd072e 0x1eac35281f900d2)))) (q (q (q (w 0x1d343c586bf0e56 0xfb41f583e71062 0x4dc6c6803d1b2a 0x2c4446e8d4a9b1b) (w 0x1d8a588cd8303ea 0x1a946cb8d9580d6 0x1e2c35f872b0f56 0xfac1f388310e9a)) (q (w 0x36340fa8b1107da 0x6c463b4d8d826e 0x154c2c182da9b2f 0x22026ccc50708ee) (w 0x2f740c58c77037a 0x222c22183910e62 0x36641ce4d9b8226 0x7e421f84430702))) (q (q (w 0x360c6a58d9b007a 0x2c0c58bdc9b33 0x36760c284429b37 0x6f44c14d999b32) (w 0x367e0e38c769307 0x36666cc8da18226 0x184a6d1c5690e51 0xb6a63dcd9b18f6)) (q (w 0x139c22085a30afe 0xf40fc87630722 0x368463dc3ed18f6 0x36641f6872b0f56) (w 0x4dc0b58d8d1116 0xb642c1843e9b1b 0x369613485838aae 0x189431e81370c42))))) (q (q (q (q (w 0x73463b4da787da 0xe3c31b8da98a0a 0x44c31584430702 0xfb409b816b1b42) (w 0x363a6c6cd8d0c76 0x363e35f878b0e9a 0x31da6d0cda70c75 0x36ae0d88da78226)) (q (w 0x36b663b81cb0261 0x5ac0898daf8586 0x2bc26c6cd8d01d6 0x20926d2c3ed1b4a) (w 0x141c3d24db180ea 0xb7423b84f303ea 0x36ce22183810ab2 0xfb46d286fb04d2))) (q (q (w 0x36de5c087aa9b6b 0x184c5a280a701f1 0x2f1403b80750112 0x36dc1f2874f115e) (w 0x57c6dccdb50d06 0x206a6ddc1371b1a 0x36ec07f812106ba 0x1d3413282610882)) (q (w 0x109437c86bf0f16 0xf9c1f587ab0572 0x57c6da86831b6e 0x1a0c44d81371b1a) (w 0x57c09b8db50f56 0xfb44b84db79b1a 0x1cb4395866d1b77 0x163c2b485389b7b)))) (q (q (q (w 0x176c305835b0b1a 0x9941308b0f0b5e 0xb6c220889b0c17 0xae45c083eb07ce) (w 0x1eac34186f9084a 0x36d43a6878b0d7e 0x4dc6de8db7007a 0x7ba6dbcd8d02be)) (q (w 0x6f403a8dbf8412 0x222c5c086111b83 0x37044084dc38fae 0x1f5c44583ed1b86) (w 0x6f403a8b049b87 0x1eac34186130572 0x2c1644587d71b86 0x95c154817b1159))) (q (q (w 0x370e4398680915b 0x1cc27388ad0452 0x370a6e2c03d0ce6 0x19cc30884e71902) (w 0x222c3318dc5022e 0xfb45c08b05007a 0x371e0e682a69b8b 0x6444438dc983ae)) (q (w 0x22526e5c0d904b6 0x37360e182a706a2 0x373440882171b95 0x15bc1c7879f0f4a) (w 0x8a43d485a30886 0x1d9403984e7115a 0xfb4582803d1116 0x1e7a6e5cdc50d4e)))))) (q (q (q (q (q (w 0x168c228856f096e 0x96412d82a10322 0x139c64080d90f52 0x45c20b87651022) (w 0xf44458dc51b96 0x13845084dc5960a 0x4c4c2879d1b97 0x1eac3a7803d1902)) (q (w 0x1e742708872930b 0x1e5427288729b9f 0x374606c825b0322 0x37443098dcd1b9d) (w 0xf444589850f4e 0x57c6e287ab160a 0x45c0094985826e 0x373e3a78c81160b))) (q (q (w 0x12402188c3012d 0x36422086130702 0x1e72021c13701ce 0x1d8c25b83191692) (w 0x64420b879508a2 0x45c0bd87a70c26 0x10c12c825b0542 0x109415c89851b9e)) (q (w 0x4dc6e287ab0d06 0x10e6de888b02be 0x36340af81371b6e 0xfb412f858281cf) (w 0x36cc39649859b7a 0x261612f83ed130a 0x36ce3d5889b0d05 0x36de12f89850e56)))) (q (q (q (w 0x4dc6c6815f01ce 0x35446288c881cf 0x1bb441981130d32 0xb0c15248c58e3e) (w 0x36360758dae9193 0x2c242c4835f07d1 0x1f5c0c68bae87d3 0x139c271803d0ef2)) (q (w 0x168c28c84450eae 0x2cdc3bf85311b1a 0x1e04464821b0452 0x36ac3dc86d09b1b) (w 0x23140898d8c9b9f 0x36360738783026e 0x5aa6e8c8331135 0x374433b4d8d9b1a))) (q (q (w 0x1dea6e8c7830e3e 0x154a6e9c8931422 0x32f41f4877d13e2 0x9d40fa84270972) (w 0x2c2416d858b0b12 0x2cdc3bf85311136 0x1ddc45783e98452 0x19dc15c87370d6e)) (q (w 0x2052213c7830e3e 0x9644f8c0d9022e 0x1adc3bb83e91116 0x1e0c33b82b90e6e) (w 0x19dc6e8842714aa 0x1e043c18d8d02be 0x39e09b80e70e3e 0xfa631083910dd1))))) (q (q (q (q (w 0x2c2617882f507c5 0x250e01e8943117d 0x1104278835b097d 0x2dbc31a44f18b1e) (w 0xa9c0d881b9007a 0x1d7265ec56b0586 0xf40df863500d6 0x22fc31a4d8d96ee)) (q (w 0x36340d881b9007a 0x32f415582a70352 0x23a65ec5a10ad6 0x168c0e2c88f038a) (w 0x15942a4851f1b1b 0xf409880ed017e 0xa9c0d881b90396 0x57c65e88c90586))) (q (q (w 0x177265ec0e7026e 0x11041f583e7072e 0x32f60898cbc9bab 0x2194350802f1961) (w 0xf4270869e90cb 0x2b8a658c1b10372 0x21ac2b18567005e 0x39c2d1886d10f6)) (q (w 0x274c20c4dd7997a 0xe441f285650a42 0x2ddc45f49d38d2a 0x274c15481a90fc6) (w 0x1a541c883190886 0x1a7c351869d0226 0x16842b58569196e 0xa2c65e861b1bae)))) (q (q (q (w 0x274e0af80e7026e 0x6e401e84e10de5 0x231c6d64cbd8362 0x3ac09b81131b5b) (w 0xaea4e9c9d304be 0x325c42b42bb8b9e 0x110c1f2856708ee 0x1d940c2806b1a0a)) (q (w 0x57c31e80e7026e 0x36b22e7c9d30d4e 0x44c2e7825f01d6 0x64404745cf826e) (w 0x96c63b803d0372 0x36ba4e9c0d90fae 0x3b613f856501da 0x3b464c80bf1b5d))) (q (q (w 0x39c08988c901db 0x14fc4ff45cf8b9e 0xd9a64bc56501f2 0x1394484875b089a) (w 0x132c25a436789ce 0x36b45c0867c9b5b 0x2ac41b385a30ad6 0x24d43c7436787ca)) (q (w 0x7142d1856b0de6 0x31401684b708ea 0xd9c2b28c970a3e 0x2c10d8c7d007a) (w 0x8245d44dd78066 0x325c1b3803d1bb3 0x105c1508dd70056 0xcc00580b10466)))))))))) (q (q (q (w 0x375e1308b0e8057 0x12dc67b856b0e85 0x1fdc2e884250572 0xa84119802b0c22) (w 0x33da015c4170162 0x45c0154ddb8572 0x39c2e7816b026e 0xe0454c867c9bbb)) (q (w 0x942d180970ad6 0xf4447836701f2 0x28ec01985a50186 0xbfc2e884550a7e) (w 0xf21b3c52d0a52 0x282c3a14d8d9b1a 0x73c6c68ba90e62 0x1e6a6efc417112a))) (q (q (w 0x377c6f0c56b0ad2 0x45444a836708a6 0x73c08b8417082a 0x28221b3c2a303aa) (w 0x6c40e381b91aca 0x16d43cc4de385fe 0x6e46b2875d1bcb 0x11642784de7838e)) (q (w 0x15ac6f344598b1e 0x379e18c87ba8b1f 0x6fc226803d0cf6 0x109433486730cfa) (w 0x378c2d0856b0b1e 0x14a429f844505fe 0x58f8a5a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8295777898883607280199393268129810),(11,43866755166142871166941022098531950606),(12,12470512452569527910470),(13,12886425686),(21,186341004092344769736384495135824537019857722526933024),(23,133606435250206),(24,1121528814205984944),(30,1425454),(33,23021416341734270991076300684054210911232787669024),(34,6494024117452704669832),(35,106115422945456),(40,129207784136843),(50,344407132515145640045688213124936304541857),(55,122406174417886809864421391),(56,12483739734),(61,11678122127),(62,4612194984015730008111),(66,9135466937891829281239810894720436752733215793166),(67,9335137996364001443984),(71,128658296397871),(79,8929066404872709161106),(80,2474736252199820223822533891538984),(82,9003105606937009897651),(87,116009685147786),(89,1094498966211616915),(91,63475173277808086433841299),(93,16616891588724640790009755555990806549),(102,117570471175457090184601610),(104,1139543212648169648),(115,623996741318079951933791215703),(118,41875732731966300582354353966151843993),(140,129206173646947),(146,55617339958289979032076423),(154,101709188136992),(160,79167052046361),(183,10847144907794660253702),(186,194621209395299),(188,1819509228529057826),(194,1134986279256858705),(195,12027736546106405347334),(196,10847144912192706764806),(203,126456052375695),(210,1035927975088218151),(213,2028404386284037923464322595741730),(215,262473513392659556898819031050),(226,75264266365150745217327151),(256,127008760971407),(270,100065759379479),(271,8892326058356624605360),(273,4464621029225822289967),(274,11289920815357093109778),(282,8929260061856313491623),(287,20605488388510002600252167781001789506),(290,1139547611231772860),(305,15089981642828732096546),(309,851247403742150682),(316,297135834677153679077911314456),(328,8523269561548874842287),(347,93545240256115678594438766042168089456201226023739406),(349,307039355139028688265290203164),(363,1094503917570801798),(375,80273610948675),(385,14794739153262386675778),(398,1121523314298642585),(399,75264155684704996470218931),(400,13423403142),(401,15436669062),(402,8966153550553824026798),(407,11419342045014585244566313304051625199407806750754),(409,132504104698040),(411,1094503917571219657),(412,138550948356126),(414,136903225057464),(422,1486246156249423882),(425,128657156300938),(432,139104395731128),(435,186341004092344769570514951873646012952815342639915040),(444,307039356319737415769300418588),(462,131947905556497),(467,16107839632),(468,117112015749264),(471,1002761658176755697778466242579),(472,517961790601289747),(473,1522279351851835410),(477,133055135768722),(480,977343248056188945),(485,436884902009831455),(500,819734303528853558),(506,112434676561689027270869044),(509,2434136767347830231678982132613144),(514,16644776088),(515,106113610784913),(519,508960090113040416),(531,41874576552913639922248684234984841248),(538,1139532215182966941),(548,74957828291419568188227608),(549,4612167936026263920666),(551,15704383574),(552,16242229475),(553,16242262243),(554,15705358563),(556,170160459416583719174936066066312541380640),(562,7181131823),(566,1121528811319943351),(573,139104597450940),(575,2535600816102142132265419658395682),(576,13282160193960348811304),(577,13282196222757367775272),(578,13282196226605859799080),(593,4612194984016132972623),(606,2535581007851665260734022372622370),(607,277331515939669829996165791810),(619,4058558448232722522134),(629,4612194960923368349713),(632,1393954483540714687091705895468418854151397408),(651,299615645720186728614801563680),(665,1085494517279621265),(666,67128488540726147120979090990529052706),(667,139104060407995),(668,13724918087124272185396),(669,13724936101522781667380),(674,1117027414004564156),(679,170161290062386623195773580338796322635808),(698,14905527725538728034362),(704,9335174029561080512725),(705,37783396411920546150154272),(711,22747329057372060745085629722605516305368154300448),(713,136355885326525),(719,9335151509361906958493),(722,616567590700032047328494035089),(723,98409981984790),(724,4538425995178212130834),(725,14942159955973048975366),(726,1747451634491129890),(727,1842027226665910306),(728,3350793),(729,1769969632627982370),(730,508960090381475872),(731,1805998429646946338),(732,14499591248083033849922),(733,14757953772949051621434),(734,846779546028261515),(735,3186983),(737,3350823),(738,9187564044322335940742),(740,9335115454169695846432),(742,562985691509047322),(743,41875144472763151672174941264417579073),(744,124804368777350),(745,2028448957264014187361744988487686),(746,3187043),(747,1139516821147566234),(748,3187015),(749,14942313105852063088706),(750,15052993570294320398402),(751,3285347),(753,9335174031211086110920),(755,3187027),(757,463919145969901590),(758,15772238001),(759,132506923581645),(760,3318109),(761,80273610948643),(762,80273610948709),(763,80273610948638),(764,626471111014337615773772038289),(765,9335115454169695780896),(769,277330306866276256178634031138),(770,1035908187906162790),(773,766337574228953221800078774798382720026802545102183325730),(774,1089951383434608754),(775,1080944184179867760),(776,702641815480746012),(777,1116972981198831736),(778,1053922586415644778),(783,139104597401788),(819,132506990542993),(824,657604719695413264),(852,1094503917638443208),(866,837765196390457402),(873,132506923434129),(875,436896998114123801),(925,436897547668414481),(982,783705507583754289),(983,8855301942176215605295),(984,508960089509019718),(985,15435964527),(986,121510599205058),(987,131956831797359),(988,292764765259038737),(989,4058747620858488348719),(990,1117019159009239136),(991,1094503917638443206),(992,544999334170386520),(993,72542264336719914862313537),(994,436897547735801887),(995,8188207207),(996,1085497268072161446),(997,15839617219),(998,100615380738099),(999,119311240405195),(1000,584374197285134641396436189324),(1001,1058448728514674830),(1002,463036122395363842618812530702),(1003,828762948495417479),(1004,114905475383328),(1005,1094478076094898346),(1006,508942495779250208),(1007,8855139778499468304443),(1008,544999333096513592),(1009,1058439924568932382),(1010,101712946692184),(1011,828762948696744083),(1012,297137346941367964621597106216),(1013,436897547735474193),(1014,131957100691567),(1015,481917598943272974),(1016,12886081569),(1017,544988887064903712),(1018,1139547611231354969),(1019,8965991420966902775942),(1020,4464621033075656671270),(1021,544997684231733304),(1022,1062978716488294539),(1023,132506923163787),(1024,16980541611),(1025,1139543212648366288),(1026,1139547611231568050),(1027,1139543212648317130),(1028,1121530463808848073),(1029,80273610948694),(1030,106663165255814),(1031,86322065752122),(1032,1134987379708313724),(1033,864771402066083904),(1034,80273610948704),(1035,837749804301860922),(1036,10884029409635961733186),(1037,247613398103517356856889901090),(1038,130305081442464),(1039,139102986444960),(1040,1040432131049119914),(1041,107214867234971),(1042,819735405792378934),(1043,106115489980576),(1044,139101174358176),(1045,1116998272918667321),(1046,1040432131183337622),(1047,139103053611202),(1048,136351656386614),(1049,1116998272918749241),(1050,1121496924475826326),(1051,1135013220848730158),(1052,563016481593065532),(1053,14315123807345938333762),(1054,16107036702),(1055,105560700477504),(1056,1139547611231617208),(1057,103366643761291),(1058,106115422945458),(1059,103366643826827),(1060,6899852479376994861102),(1061,1058448728581857446),(1062,1062978718233223343),(1063,1085473625686343855),(1064,1139547611231699122),(1065,72541157482529297170563096),(1066,1094504467595583658),(1067,9298280537558256320614),(1068,1139547611231748312),(1069,1121524407836917846),(1070,75264192600716640590872729),(1071,139104395731104),(1072,9335174018564219273410),(1073,131956831969391),(1074,133606769811486),(1075,1044962120432017583),(1076,1040432130981970062),(1077,15435948062),(1078,15704383518),(1079,1135007723424800798),(1080,1134992872366907451),(1081,8389550190),(1082,8929061886975671803965),(1083,105564794118208),(1084,15503745190),(1085,136904834932766),(1086,9335174027360312295618),(1087,15435948118),(1088,80273610948686),(1089,1053905541636317214),(1090,7563885732483294199948),(1091,1117025214578606256),(1092,544971293066715168),(1093,842274297670213779),(1094,132505715417264),(1095,131957100232815),(1096,1139543212648243401),(1097,128654538301536),(1098,15772238013),(1099,563016481593032760),(1100,544983387358937113),(1101,562985691307573277),(1102,436896997308817433),(1103,544999332425170969),(1104,517946946456313882),(1105,4612194984015730008106),(1106,66497856775238581778325651),(1107,9039454098500715241527),(1108,103366642786347),(1109,4612235516961729503261),(1110,463045192032744552135454482446),(1111,12550815898),(1112,1098993769745629262),(1113,9150454358654328242328),(1114,74961997863636549617221718),(1115,1135043453391888414),(1116,102816283836477),(1117,132506990542897),(1118,797197610338533390),(1119,4058576456033222402062),(1120,132504641470601),(1121,97311141625888),(1122,614076294824792143568011190304),(1123,103908211359776),(1124,102816283861146),(1125,91812979466262),(1126,97311141593120),(1127,1116976274834137143),(1128,9150422825756194070571),(1129,139104395862046),(1130,544999332425162777),(1131,6272586602632224104499),(1132,1085497266260017296),(1133,129207784038539),(1134,544971292731113504),(1135,1139543212648317098),(1136,292766415130460189),(1137,76472675203001665288863776),(1138,1139544862318485724),(1139,864757652734271518),(1140,1116999922856960055),(1141,4058747597217511890958),(1142,252231819058208793),(1143,544965794837291033),(1144,12685009038),(1145,134706416476306),(1146,76471494575364247365746736),(1147,1085497268072218825),(1148,103908211294240),(1149,1080943081916399648),(1150,2312442309423725647719788750356546),(1151,134698295296056),(1152,1135040155125456974),(1153,128101225529400),(1154,1139544860908855483),(1155,1080959577744744497),(1156,15704383535),(1157,9150449786876590481433),(1158,37783101322572608253067281),(1159,7084252354570109820987),(1160,9298280542512233455817),(1161,100615380688935),(1162,9298280542513307254996),(1163,4058639516323945988113),(1164,8596678190939087757359),(1165,4464621031976145002543),(1166,436899746758762513),(1167,508950193568473105),(1168,684627416971264024),(1169,1094477526070509718),(1170,4169459582458442948622),(1171,43525498965730549813264398),(1172,1094477526070542490),(1173,106115422830746),(1174,1103450636370542652),(1175,139104060407869),(1176,9335137998014409965762),(1177,1139547611231781084),(1178,463901001544753174),(1179,1035875196986581031),(1180,14564253839),(1181,508960090112655377),(1182,133605831123122),(1183,292766414593589277),(1184,436899747228549145),(1185,3691829394523663412080596431921169),(1186,562985691508981786),(1187,16980541660),(1188,121502545149984),(1189,1094498968359362743),(1190,9150422813659485626426),(1191,127007620407462),(1192,1099011915513651410),(1193,508960089509019662),(1194,1121528813870252208),(1195,869298094524833945),(1196,132505111232617),(1197,72845455022300008735309849),(1198,8892375597952794116272),(1199,436897547668422673),(1200,4464621029226963206169),(1201,436896997308620825),(1202,8187928623),(1203,139103993348301),(1204,9335174031210079281335),(1205,9335137998564434133168),(1206,508966138500882511),(1207,129207784259723),(1208,563003285641101341),(1209,139104395591710),(1210,396364600662482969),(1211,9003105598132191682582),(1212,4058720588815631785998),(1213,102815746965565),(1214,869297544769020057),(1215,396364600662482975),(1216,4464621031976145264719),(1217,846779546028187787),(1218,5111781296414971834888599043235872),(1219,544988886527975456),(1220,1049399193229869126),(1221,8188125263),(1222,1139516820946133145),(1223,163354147545311553561178430385250940534850),(1224,1058449279075721355),(1225,1058456975657287850),(1226,121502545084448),(1227,1010189298781407367250928271426),(1228,8389509179),(1229,436884902009831449),(1230,114905475416096),(1231,292766964886265885),(1232,436899747295928345),(1233,6493974576207536177288),(1234,1121530462130856089),(1235,136904768421977),(1236,1103450636370673756),(1237,4169459615997507526704),(1238,119303521927200),(1239,1035929081647349934),(1240,396364600662286361),(1241,106114683740217),(1242,1067482318531788994),(1243,463919145969926223),(1244,3800425643785434095647),(1245,103366643826845),(1246,1121502421899804825),(1247,1094490721619607746),(1248,508960090381549647),(1249,8523413676186859257991),(1250,1044962122311205058),(1251,136355549880529),(1252,1121530463808970968),(1253,436897547735523357),(1254,436899747295649821),(1255,9335174031210750476482),(1256,9298280542513844240568),(1257,463045192032649976546166104175),(1258,9298276039463033012434),(1259,4058752127208774099023),(1260,1085497266327126161),(1261,7301964596778011540718563023716422),(1262,4058644027621966602257),(1263,9298280542513911234761),(1264,4058644027621698166801),(1265,391843957598208031),(1266,563016481593196636),(1267,4169428084752130891850),(1268,133605830877331),(1269,468430992672743503),(1270,139104530301141),(1271,869297544366366874),(1272,56524034273456956629991520),(1273,1058462474289348802),(1274,1121528814205984976),(1275,544971293066526745),(1276,292764215570333721),(1277,101167352135815),(1278,1121530462130938039),(1279,116560246309013),(1280,1085489020191482032),(1281,562985691509030944),(1282,396364601467789343),(1283,123616834470152191827386402),(1284,131957100232826),(1285,8188158031),(1286,132506654998729),(1287,1139516821147631786),(1288,8389509227),(1289,9187573055923462799573),(1290,106114684551325),(1291,544988885588344857),(1292,9298276039462093471922),(1293,1040432681274515591),(1294,562985690770702365),(1295,8892393607393635139616),(1296,127006881423399),(1297,8597223194669492920498),(1298,616566985867583820107105140768),(1299,1139543212648366161),(1300,914291202865094670),(1301,1139540462862344379),(1302,7382851643),(1303,396364601467592729),(1304,132506923434160),(1305,297140974714950986839901093940),(1306,544983389170819097),(1307,71032730339644719739035662),(1308,15772434634),(1309,7158129430352400441490),(1310,8188207183),(1311,1121502422705299632),(1312,13318846477486608433158),(1313,1094503914618151051),(1314,1121529913046376658),(1315,7718420587),(1316,139103993299131),(1317,9187577545768053375008),(1318,7718420539),(1319,12953518240),(1320,106115422879904),(1321,132504104689824),(1322,833234654902616093),(1323,129758144315567),(1324,132505111371936),(1325,9187564043226314244290),(1326,132506923630768),(1327,103366643630131),(1328,66498742345056558871937164),(1329,15772180667),(1330,129205234262170),(1331,436899747295928349),(1332,108807788399861599707005000),(1333,129205569806490),(1334,1094477525197996179),(1335,1139516820409286813),(1336,1085494518957547718),(1337,1085473625686147217),(1338,132506990485703),(1339,132506990485680),(1340,1085495067505336465),(1341,76171477315286115515269330),(1342,1094504467595583690),(1343,495447091603677254),(1344,132506990739645),(1345,1094477526137757862),(1346,130307833028746),(1347,1094504467595583677),(1348,127008761258150),(1349,1058466872805515403),(1350,4169401058206027079705),(1351,75264524642109967362801817),(1352,10201538649),(1353,4538426026516776935446),(1354,9335137998015349522633),(1355,133606435250378),(1356,563003285104230429),(1357,1040455772226904199),(1358,121509458231453),(1359,1085473625417711761),(1360,9335137998013805895825),(1361,1044962122311057582),(1362,73146875099735434166681735),(1363,119303521828896),(1364,136905573728345),(1365,9187564032779745771696),(1366,977334450822586399),(1367,1044962122311344322),(1368,1121515617918664857),(1369,1121523865061171353),(1370,1139540463869198538),(1371,139103993299146),(1372,1121528813869989969),(1373,8929070911221921112234),(1374,1089974476467519658),(1375,129205166907546),(1376,139104060407965),(1377,139103993299101),(1378,1139543212648169577),(1379,139102986543292),(1380,101167351095335),(1381,132506990280785),(1382,1094503914685292727),(1383,837757502158413910),(1384,9335174027911947329752),(1385,132506722082961),(1386,76473745668182069678317762),(1387,139104933011676),(1388,1094478076094898330),(1389,76473745668185918036304066),(1390,76473745654662473696542925),(1391,139104597016753),(1392,106115490054193),(1393,138554908754137),(1394,1022377595532795942),(1395,133049162055739),(1396,88517196349528),(1397,128655075172406),(1398,846779546028163211),(1399,770176012641493006),(1400,55011880739619910470516768),(1401,436896997979717657),(1402,68727060684859),(1403,9150404751430072582169),(1404,76169410743952772562239505),(1405,1058448728716075162),(1406,1094503917571096746),(1407,4612194984014454849553),(1408,837769594638655542),(1409,1053942376752439350),(1410,873801142450143366),(1411,508942496047685664),(1412,5839020054),(1413,117269494144196338226946082),(1414,292766414929133593),(1415,122105197422654854925770786),(1416,614076294640302151846892666897),(1417,76169411005169252497326112),(1418,139100771664029),(1419,133605831155925),(1420,792729752825897095),(1421,1121528814138876080),(1422,1085463728873414798),(1423,1058449279075868826),(1424,4611978784841914384401),(1425,1094503917571219669),(1426,132502896590990),(1427,11745411214),(1428,1085463728604979342),(1429,1094478076094660755),(1430,76472675500278829288685715),(1431,8966176092743431454914),(1432,73450582312183234219262006),(1433,103366643761299),(1434,139104395854013),(1435,824257146489102432),(1436,702614870398582801),(1437,16644243545),(1438,752161614132011022),(1439,8523413684425008275478),(1440,1117025214578606255),(1441,114912589840528),(1442,873796744135131270),(1443,8966135548799832473746),(1444,517972787932479526),(1445,4612194960923368357905),(1446,1040432681274695830),(1447,6567734513308464062525),(1448,91812912316438),(1449,132506721845419),(1450,8523413684433464967302),(1451,292766414593564689),(1452,6272586602631016144947),(1453,139103052611612),(1454,74960485185533728843497504),(1455,1085497268072161425),(1456,69518621698681120282239015),(1457,132506923163790),(1458,75263602093174969877758000),(1459,4169256924873861890073),(1460,132504104689848),(1461,4501487472134567903279),(1462,127008760782983),(1463,292766964282294289),(1464,1121528814205796553),(1465,9335174031210683580598),(1466,4169459600052776591377),(1467,9664061455),(1468,4169459600052776476686),(1469,508963937799503889),(1470,76473745663655377353769117),(1471,702630267789516861),(1472,563003285641371677),(1473,129207784595643),(1474,1099011915513610422),(1475,102265051004955),(1476,1080966175620202523),(1477,9297861628023703978016),(1478,132506923581610),(1479,72544035183615294120214542),(1480,7084058690442968703023),(1481,1058470169796755610),(1482,105557411618831),(1483,8929021365024385925136),(1484,1139543212648267893),(1485,7158183480145401471146),(1486,873801694353686703),(1487,1139547061408850107),(1488,1139547061408858300),(1489,8892204438074390962322),(1490,824256600088977543),(1491,1135043461848514738),(1492,7158178970498392998043),(1493,436899746691678225),(1494,4612122911024099860497),(1495,127008760971398),(1496,1094503917571063974),(1497,1035933472713662528),(1498,1094503917638443174),(1499,127008760971335),(1500,4464548962835624099857),(1501,8929070911221921038482),(1502,1139543759182545066),(1503,1139547061341700271),(1504,139103993348283),(1505,139103993348271),(1506,102816082509966),(1507,1139543212648366256),(1508,103366643630219),(1509,846779544618786955),(1510,1139547611231781052),(1511,33249260505578484384784401),(1512,8486321976872633163830),(1513,1058470170803527855),(1514,702630267856855070),(1515,1040455770549117063),(1516,96768768532615),(1517,1058472918307438767),(1518,7158165463547868733606),(1519,1139540461520175292),(1520,9335137998562622144688),(1521,94016633790494),(1522,132506923581615),(1523,508963937866612783),(1524,15906234534),(1525,134705611301043),(1526,1139516821147680944),(1527,9335174030111037694146),(1528,1139544862318485692),(1529,436899747228819481),(1530,1085484072456175761),(1531,4058752127208035835942),(1532,83569393999950),(1533,70427603743407104456769676),(1534,1053925882802675799),(1535,1089954680358510679),(1536,139101174431920),(1537,139101174431919),(1538,96768768655499),(1539,1089973376754573478),(1540,106115221422237),(1541,106115154288793),(1542,129208119345182),(1543,129200267509790),(1544,4169459615996366561297),(1545,127555698098265),(1546,58639839069350577686372486),(1547,4501298320399858393117),(1548,4612235490020875821085),(1549,8188157999),(1550,436884902009765917),(1551,9335137998562622046379),(1552,977396031527518352),(1553,9150454358104572559512),(1554,1134992876326101023),(1555,4612235521359776063517),(1556,9150454358654328373400),(1557,702640713217220636),(1558,130303940485286),(1559,79171347423262),(1560,601696894284350887331099623488),(1561,1135033558256771143),(1562,139104596238397),(1563,101167351849095),(1564,5111642625971713490721906235015210),(1565,7158129430351393734795),(1566,1117024664487215270),(1567,1094504467595583665),(1568,9335115454171306459192),(1569,1121530463808970936),(1570,79172421288017),(1571,73148720008334385469538471),(1572,129758144053387),(1573,1135040155125456982),(1574,69822771817652971018846264),(1575,1080971122751651952),(1576,103366643802259),(1577,128651115544635),(1578,9334899264346762444856),(1579,129204428857510),(1580,878304191180750906),(1581,1085486821436424344),(1582,846779546229465235),(1583,139104395952316),(1584,1139547061408899260),(1585,130304745889970),(1586,106115422945455),(1587,1089950282312196177),(1588,103366643802266),(1589,9150404784419448447030),(1590,8670843516337842946223),(1591,4612194978516896579613),(1592,106115422945440),(1593,9039963059142195110027),(1594,102816283967627),(1595,102815746990234),(1596,102815746990219),(1597,185592715254032708073291653954202893961444208649961489),(1598,788223404419457159),(1599,869298093920854161),(1600,1094477526137757831),(1601,1116976276981907488),(1602,139104060145819),(1603,129758144053403),(1604,1049400840886288401),(1605,9335169523210190807223),(1606,102816283967549),(1607,102815746203699),(1608,65288783485251954930679943),(1609,121508652867754),(1610,869292045667369112),(1611,5050921695457142097615672568889480),(1612,9298262511619103187123),(1613,102816284008587),(1614,824254950485901447),(1615,132502896591014),(1616,103915594236043),(1617,842270998262898835),(1618,842274297670353043),(1619,1139547061408465073),(1620,129207784317098),(1621,4612231017210057261081),(1622,1040432681274720431),(1623,68725718106141),(1624,102815813722142),(1625,56630687883294),(1626,544988887400505376),(1627,127001982623774),(1628,9187523484982486728736),(1629,1135044011537268920),(1630,842273197352935478),(1631,1115169303941853409147990451689004367291342865),(1632,4058499894839288782865),(1633,1139547611231748280),(1634,8892285521561394888849),(1635,3800466176182080233497),(1636,1139544861982597307),(1637,1139543209896444061),(1638,139104932995265),(1639,9187582063123052830896),(1640,128655343706227),(1641,100065758928919),(1642,517946396499173398),(1643,102264782405655),(1644,9150620988537844391975),(1645,107214867226682),(1646,864770299735277615),(1647,4058639521273291857951),(1648,3800421135787424604191),(1649,391843957598109727),(1650,770176012641493030),(1651,4464575984431777832985),(1652,292766964819157017),(1653,355810761995763743),(1654,8188125231),(1655,8188067887),(1656,6442901527),(1657,626471111014337615773369237649),(1658,4612230989720387510304),(1659,616549754764057160756215906336),(1660,8744747586220979339412),(1661,869298093920878737),(1662,56826413437437686773571754),(1663,138555110088899),(1664,1099011913835569335),(1665,106115489857681),(1666,463918595744325646),(1667,106114617417881),(1668,1139547611231649980),(1669,130307631538351),(1670,6936696433977169379421),(1671,1116976276981809184),(1672,47282154250255),(1673,5755947148234163945504),(1674,122408351372412926619615298),(1675,626472924403067052012930138306),(1676,4612240027708987777080),(1677,123617277192009961460531234),(1678,1139539910891790493),(1679,133056611369071),(1680,8744630492082187133098),(1681,1049400840953397295),(1682,123315045737123898500644930),(1683,837770698042949747),(1684,9335174030110232223920),(1685,6457126128998823690272),(1686,842258352268427350),(1687,8188207211),(1688,9150021960307166150673),(1689,129205234262155),(1690,65288783485255803557019783),(1691,1058442681200525451),(1692,702630267856855126),(1693,18611402986109135305767190305970864145),(1694,129204428857486),(1695,4612194960923368480800),(1696,7584178235),(1697,562985691509096480),(1698,126452226506811),(1699,4612122903329330561055),(1700,1121528813869990059),(1701,7083986621851129610257),(1702,1010195645752699359689353789506),(1703,129758144340138),(1704,132506923409578),(1705,7449788463),(1706,562982392370028573),(1707,116010960470195),(1708,508960090381533216),(1709,9187577528178015174688),(1710,134156727853234),(1711,9335174030111171993776),(1712,126451287154774),(1713,97318524026966),(1714,9187564032778806100113),(1715,891353100192628361903986769958),(1716,1121523315305423032),(1717,72845935070059668730036400),(1718,544965794837422121),(1719,138550948839510),(1720,47282154364943),(1721,5050921701201273946418165000290474),(1722,4243021385370123362333),(1723,4612203964823819771933),(1724,562982942729912346),(1725,106994141388997727779078182),(1726,13724936101522781741108),(1727,53332085841953),(1728,76473745663677919288377497),(1729,9150125545847441850385),(1730,9335174031210683621558),(1731,102816149790862),(1732,76473524293741833975365777),(1733,98417498316822),(1734,9187532515277190578298),(1735,2765462565741645284710782957434017812033183758),(1736,122105197422659253374828576),(1737,4464404830053214715921),(1738,1116958680366063631),(1739,102816082534554),(1740,23021416341734270991076299475017670273375825821713),(1741,828762948562706567),(1742,9297807599672186568736),(1743,102816216752282),(1744,5111781296414861176954799306498064),(1745,1089976671329542208),(1746,450657327019074397915547443232),(1747,12550750365),(1748,8892267495066646585498),(1749,12550791325),(1750,129206375235754),(1751,990894732896059540),(1752,55012581810496695578968118),(1753,76171476923409714874089504),(1754,623976791680553264061052624928),(1755,623996740285030741561938993184),(1756,1544941097908070000571991554992644873814908124442254647328),(1757,4612231007314452414493),(1758,623996740284900104736480952352),(1759,96218677125262),(1760,102816082436235),(1761,1089956880120135708),(1762,23021416334928125171809851287303687135701028577312),(1763,130304745889946),(1764,15906332826),(1765,8389484591),(1766,129205166882955),(1767,56523074777004360830550033),(1768,76171477085573392427122720),(1769,128654538416224),(1770,8275470735617584336457978414891025),(1771,1000285777286411092848720338978),(1772,7158178969948301516945),(1773,5050775591027156260914921040248861),(1774,188588885043621818878769960913063835990339319979761729),(1775,616562450846639136507631460474),(1776,133056611459195),(1778,72544182730539139542409248),(1779,33249260510082084012220463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c40dc84531b19 0x15a40dc879a9b1b 0x10542c78d8d0ad6 0x12fc4d4436786ce) (w 0x136426f83830aca 0x19cc1f283eb07ce 0xae4584843f0cf2 0x3542d1844119ee)) (q (w 0x4dc6ee8366897f 0x163e2e7816b01ce 0x16d41f288570acd 0xb464b49a9887e) (w 0x147c23884750ab6 0xf9420788569bbb 0x1e5c6ee85650ac6 0x5ec63e803d0302))) (q (q (w 0xcc10d82a1049a 0x138c18c898e9bbb 0x26a41c4838307ce 0x1534220843f0b6a) (w 0x1e924c7c78d0ea2 0x28ec6b2803d03f6 0xa8c15582db039e 0x1e5c226879e9bc7)) (q (w 0xf26f4c4e309be 0x13f46f5c1b103f6 0x125c22a845d10ae 0xfac21d85db0aea) (w 0x11dc3c687510516 0xe3c18c88569bdb 0x159c6f6844307c2 0xe3c56987a49bdb)))) (q (q (q (w 0xf942ad8ab10886 0x378c6f485a31bda 0x14fc4c7841f0846 0x37742968529088a) (w 0x1d9406a86850a16 0x15bc6ef498f8016 0xa8c44a879f08a6 0x1e7a569c7a9082e)) (q (w 0x2b4c6c6856f0372 0x6fc36f4ddd8f52 0x377e26f84e70f3e 0x20444c782331bb9) (w 0x45c20a81151bbb 0x39c09b858f0df6 0x19a22c7c5cf02d6 0x37ac33f4de39136))) (q (q (w 0x7d41558d650546 0xb7416c82ff0a7e 0x86c29685291136 0x37a620a8de313c6) (w 0xaac2b48d8d0545 0x8cc44d82d90d02 0x1e5a6c6cde9022a 0x7ec0c087a50062)) (q (w 0xa8c0d881cd007a 0xb7416c81f50556 0x1bec4f1821b19c6 0x4dc2c7825f1b1a) (w 0x163e2e7816b01ce 0x37a6436802f10d5 0x2ac44e084c30d41 0x12d428f856507ca))))) (q (q (q (q (w 0x1a7c34982a1096e 0x264c3dd87e29383 0xc644e0852d088a 0x15ac65b869f0d3a) (w 0x32bc1458de90b46 0x270634a86a70cc6 0x24b42b1887b0b45 0x10544e086a30ad2)) (q (w 0x198c15c8caf082e 0x1a2c52a887b8d4e 0x4dc2c786a70cc6 0x18422c7c5cf01ce) (w 0x2f1401e492d837a 0x7924e0c06700e6 0x37ae039824905aa 0xa9c0d481bf007a))) (q (q (w 0x28cc2784ded8556 0xe241c183e709e3 0x37be16d8441087e 0x37b416c8df184c2) (w 0x19bc33c86730cfa 0x1684457821b01aa 0x28cc22c4df38ad6 0x10fc1ae83eb07ce)) (q (w 0x11040908b0905b6 0x1162519c2b901aa 0xfac1f385650a5e 0x2c2416d843f07ca) (w 0x37cc6fac2b908b3 0x142c25f856b1be7 0x1a026fbc0d50a9a 0x12fc2b585691bea)))) (q (q (q (w 0x16926fbc0d51bee 0x19fc01e88790422 0x1364273817b0cf6 0x86c2d1824d09c6) (w 0xc26fcc0d5115e 0xf45d78211094e 0x5ec33d867f0cfa 0x138c26c84df09ce)) (q (w 0x106433985a3049a 0x8cc10d8009016a 0x19cc6fc80d5115e 0x31f60df8c7c9bf3) (w 0x7ec33d85a50cfd 0x7d463e803d0302 0x2c12682db02f6 0x373410d822d0c22))) (q (q (w 0x19f434080d5115e 0x37e42b585690afe 0x163c09b8df7084a 0x31f607385cf02d6) (w 0x376e33484251bb5 0x106429085231709 0x31464b8ab1069e 0x2094005803308b2)) (q (w 0x10944578dcd045a 0x15ac37986690572 0x37e66ed85690dee 0x163c073813718fa) (w 0x278a63ec5cf02d6 0x22bc6f18dfb8436 0x4dc63e825f1bfb 0x1d7a63ec58f0b9e)))))) (q (q (q (q (q (w 0x139426d875b144a 0x1a7451286a09bff 0x21aa700c4e509b6 0xae42d1883d144a) (w 0x37fa512c1370cc6 0x2ac42b24dff89ce 0x2254258834f0a3e 0x380e45782a703ae)) (q (w 0x15ac34f869317c6 0x39c51285690d46 0x381663e858f0b9e 0x97c703c89b0cc5) (w 0x31f42e781371c0a 0x31f62e78c7d17aa 0x38160eb81cf0061 0x136415387970f4a))) (q (q (w 0x1d942d18ddf09c6 0x37ae06a8dea9c13 0x6a46f581b10dbd 0x86c2d082ab054e) (w 0x16d40c082048dbf 0xb6c2e3824d1352 0x354360878d0b66 0x1b7c16c826504c2)) (q (w 0x20604088af0436 0x8161558a5f1bd9 0xf82040c0810ec9 0x36422e3c31507d6) (w 0x1b043c688af0dbe 0x26a61a78ab08dbf 0x1d942e385db0dbd 0x1d44040841f0846)))) (q (q (q (w 0x1b7e06a86850f1a 0x1b7c12f8dfb115d 0x1bec704813702d6 0x39c2e7858f18fa) (w 0x27422c7cc7d0d4e 0xf263ec18d163a 0x18443eb8d9192ca 0x33da6f6c88b0ce6)) (q (w 0x37b415c842504fe 0x37b609b827f022e 0x24b644587d71259 0x3242705c229115d) (w 0xc241ec80130066 0x9fc44585651932 0x19cc4968d909923 0x24b615582b9054e))) (q (q (w 0x184426f8dcd0cf9 0x31f40f94e0d8ce6 0x181263ec075037a 0x324427180e9169a) (w 0xf43eb8c7d1102 0x9fc44581371bfe 0x1f5c01e4e0f8b46 0x19cc44584e71c1a)) (q (w 0x5ac70784250b46 0x22bc705827f125a 0x3204308492d9bda 0x2c4da4ded8d02) (w 0x183425a83ff07fa 0x8a41508c910f36 0x11624dac27f1116 0x26d412c80c5084a))))) (q (q (q (q (w 0x45c20b8ded0572 0x9fc445813702d6 0x26d649685690ad6 0xa9c00589a91129) (w 0x37340dc860d1922 0x382c457879b02d6 0x24b42b58569136a 0x3242496c27f1116)) (q (w 0x85c6b249a9935a 0x158c0c88491136b 0xffc1fe8ae304b6 0x2044648800b01b2) (w 0x9fc4458229022e 0x36408b88109bdb 0x24b413f888b04b2 0x37b6496816b1bda))) (q (q (w 0x173c2c7892d1c12 0x6e46d64e0d81ce 0x2c5588e0f869e 0x37340b588111922) (w 0x1ea4706856f0f3e 0x24b46f68e0b115e 0x173c2c7827f1116 0x97c4f1458f81ce)) (q (w 0x269a496c6e30b9f 0x1c8c3938443090e 0xe442d184e309b2 0x189410d892d0e36) (w 0x6fc392492d8d1e 0x1c6c2d184df10ee 0x24b6089892d0552 0xdec3918347152d)))) (q (q (q (w 0x1c6c1c8806b1a0a 0x15ac2b487250e52 0x1a3c312892d0b42 0x24b6396813702be) (w 0x21dc2d149a782d6 0x1c9c10889549bdb 0x13641c087231c1b 0x37b42d1844109c6)) (q (w 0x19b421281370e36 0x2aa41f04e118e5a 0x12dc12f8bb30a3e 0xa8420b89e315fa) (w 0x2aa610d871b01aa 0x173c709c1b91c05 0x2aa46e688130016 0x2aa6347821b045a))) (q (q (w 0x1c8c5d987bb0079 0x264c222844d037e 0x1c6c20b84150a5a 0x1c943948aa9115e) (w 0x38442d0856b0ad2 0x39c371892d134e 0x36ba3ddc58f0e5a 0x39406c8813021e)) (q (w 0x39613f888b04b2 0x5ac072811301d9 0x3962c787bb01ce 0x8a44d48c7d1bd9) (w 0x19b4212827f026e 0x33da076c72d02be 0x364409804f191a 0x4dc0768259115e))))))) (q (q (q (q (q (q (w 0x19b4212827f1116 0x204a076c72d02be 0x1ca46408e0b022e 0x222c07280ed0ad2) (w 0x163c39687bb04fe 0x24e40f940e581ce 0x6fc0bd856708e6 0x1df43bd824d090e)) (q (w 0x136426f803d0ef2 0x168c12f84e709c6 0x35410d87570492 0x2322076c6ed0d32) (w 0x5ac076858f8226 0x7b2076c0e501ce 0xf40df82a91b16 0x81416d8b6f03ea))) (q (q (w 0x1a640b587570226 0x16842b5877b19e2 0x1c7c09b862f01da 0x3b607286ed0f06) (w 0x6fc283808d1639 0x1df43bd84870422 0x138c26c84df0ef2 0x33bc01e87570b46)) (q (w 0xc642ea8d7a840b 0x9843bc8b0b0302 0x7ec3be889b0b4a 0x1adc3bb82db03ea) (w 0x1eee3bf82b90e72 0xb6412f8dd91c05 0x1c7c33b82b90e72 0x1dec0df85690efe)))) (q (q (q (w 0x1eec01e87830ad6 0x16842b585690eae 0x57c102c677040a 0x39c09b86ed01da) (w 0x3b607287830e3e 0x96408780d91029 0x31e2496c88b1192 0xf43eb88151092)) (q (w 0x9fc44580e519de 0x24e60b580ed01ce 0x24e459b892d02d5 0x3b413f80e50f06) (w 0x31f440a492d81ce 0x8a4677803d0fae 0x22ba49cc27f1116 0x222c49c825913e2))) (q (q (w 0x320440a493984fe 0x2cdc457877f022e 0x1e0c49689390ad2 0x39c13f888b01ca) (w 0x26b455940e581da 0x1d6c3af8425090e 0x139c27284db0ce6 0x19a41f48a9881cf)) (q (w 0x39e07385a281db 0xf407389650ec9 0x39c1408c6481cf 0x11c2073c161026e) (w 0x7b2496cc430a3e 0x215c23949a98536 0x2a66418843e93e3 0x1d9431584251a61))))) (q (q (q (q (w 0x18ea554c9650ce6 0x31e6698843f07da 0x31f626f84d50ebd 0x32363418c2b0fe5) (w 0x10943d581850fe5 0x4dc698cc79191a 0x39c0b281611af7 0x362e0c2844081cf)) (q (w 0x18da6d7caa90079 0xe761ce862b071e 0x121c3ad83910c65 0x10fc1f28ab3073a) (w 0x11345db4dd98882 0x19f4340867b06fa 0x37642128c2b0ce6 0x354126817b0302))) (q (q (w 0x3b610d8b7701da 0x3b46eccc650079 0xa042d0856b0ad2 0x5bc0fe885681db) (w 0xc4c18d801708e6 0xdf40bd819b0f2e 0x16c42e1824d1a0a 0x278c20f84230bba)) (q (w 0x3540358bab0b8e 0x1bec31e8765030a 0x3b43a8878d0d0a 0x21142d080df0436) (w 0x39c0b28161026e 0x2eac34a40178502 0x5c3538bd50c36 0x35ec0b28161026e)))) (q (q (q (w 0x24aa00bc16502c2 0xe72073c047038e 0x59409b844108da 0x11b451e867e81db) (w 0x3b42128673084a 0x20dc41040ed82c2 0x139c6ef8797007a 0x3b43b285a309c6)) (q (w 0x2eb431c40ed802e 0x8a42b487610d02 0x4940c889d08b63 0x11b44798a8b1022) (w 0x1e7c22183e513fa 0x16c40c287a90ade 0x5940b081370452 0x3b400b827b1116))) (q (q (w 0x5c13d884501ca 0x13943ad40ed81ca 0x3b4698446d89ce 0x3940b28161026e) (w 0x16c6243892c81db 0x1dec2e1c2071095 0x168c4b284df007a 0x11c43d68c889043)) (q (w 0x1de42d8844d0efa 0x5ec31786d10302 0x20842b5877b0b86 0x25946ec45c382f6) (w 0x170c3bf8569106f 0x83c4d4884e8b87 0x1d5c2e1824c9097 0x1a6437680d50f06)))))) (q (q (q (q (q (w 0xf6429245c38436 0xf941d580f914f6 0xb401183e107c6 0x11345d784750626) (w 0x212e425877c8047 0x604682803d188a 0x1dea496c17b0eae 0x208401189a98ad6)) (q (w 0xf2011c7570f06 0x168c4b284d91096 0x1de4011877f0ad2 0x1ac126817b125a) (w 0x18bc3c185c30eae 0x86c34c86ed01aa 0x1bb434c821b0b9e 0xd1c0d481188047))) (q (q (w 0xc6467081e908d2 0x8c42241198302 0x170e072816501da 0x173e0d881b91ba5) (w 0x8c2e182e10546 0x394076878302ca 0x85451e877c85c3 0x20dc3ab45c3808e)) (q (w 0x20863c18b3704f6 0x3b4170827b108a 0x147c62140e581ca 0x114c0e2888f011e) (w 0x7e40f280ed838a 0x6c40dc803d00d2 0x3b450841c58352 0x6c40dc803d0c6a)))) (q (q (q (w 0x4dc4d38d8b038a 0x49c09182a70836 0x1d8a076c0e502d6 0x19c6c38b1107da) (w 0x4dc072841b1756 0x360c1f58d8e838b 0x4dc0e289e304d2 0x360c68d8dd4838b)) (q (w 0x9943a6878b0d7e 0xf45b789e304d2 0x4dc5d5871b038a 0x4dc54c80e50836) (w 0x3b4072821b0836 0x3541348248838b 0x1cb437d87ab05c3 0x86c07681c5106f))) (q (q (w 0x3842076c0ed1b42 0x7160af8137097e 0x4dc0e28ddb0dc5 0x106c6f941c582be) (w 0x15a42b5854d081a 0x2c70944bf81aa 0x1c941168dcd1026 0x15ac20684bf0e52)) (q (w 0x35ac37a44bf8ad2 0xf443da81f503f6 0x31401e8c9703ca 0x380c22c81a9037e) (w 0x209400580331382 0x1ba415c822d1b9a 0x1b8c33486f70de6 0x16842b58569097e))))) (q (q (q (q (w 0x103420d8137038a 0x71607280ed02be 0x1cb437d80811c11 0x103420d8137038a) (w 0x36e2040c0e501da 0x3b40af8dbd081a 0x71609b80e50102 0xf46d289650ec5)) (q (w 0x3b40af8dbd038a 0x4dc10d8081106e 0x12fe6da8dbc838b 0xb642b585691be1) (w 0x1be43b182b9038a 0x12fc3a6878b0d06 0x57c0408dbd106e 0x39420d813701da))) (q (q (w 0x139c34a40818436 0x32c45f185a281db 0x7160938123054e 0x2e0225fc6a702d6) (w 0x31464b883787ca 0x1f8c0198181049a 0x8b47018dcd0bee 0x32dc34f86a30d3a)) (q (w 0x198c512856b0ad2 0xa2c25f815f10f6 0x1a9c10d80e50836 0x20434586930d1e) (w 0x12fc65a86a4897f 0x39420d81370102 0x12fe20688ae8103 0x1bea040c0e50102)))) (q (q (q (w 0x6c44a147e38ad6 0x6a46fd8621197a 0x269c0938123054e 0x20412f80e502d6) (w 0x37ec6f186e29097 0x21ec4f186fa90f7 0x4dc10d884b02be 0x39425f808104be)) (q (w 0x4dc4f18a989097 0x86c12f80e50836 0x1a9a425c0811096 0x1a9c3478e07038a) (w 0x20412f84bf1096 0x3262040c0e5026e 0x9fc6ad41c587ae 0x2040e2841b026e))) (q (q (w 0x31ec31d484b81ca 0x21ee0e3843f07da 0x31e2496c3ed1b31 0x4dc072815f0836) (w 0x18f449687aa9287 0x250e4258942925b 0x5ac04081370085 0x4dc6db884b1286)) (q (w 0x39425f884b1286 0x9ec20680e68087 0x5e0728043002e 0x49c09185cf054d) (w 0x10e07280170f06 0x1e0c09b820502d5 0x10e02180170e3e 0xa9c01e818b1091)))))))) (q (q (q (q (q (q (q (w 0x49c0918cef04b6 0x24e42b2816b01d2 0x89c59b81c504fe 0x5c3c180430dda) (w 0x23146e8404381ca 0x1dea040c017026e 0x274c24c88151322 0x14c42c385a30a32)) (q (w 0x97c6e741c58f02 0x57c091862f038a 0x1c7c20d8137024e 0x49c2068426824f) (w 0x8a41138b370efe 0x86c02187810102 0x39400b8783026e 0x8a021c0e5097e))) (q (q (w 0xaf415240239042 0x10c0b2840d0046 0x159200bc0e5002e 0x304119853f07aa) (w 0x8e0e58131014e 0x158c1e883410805 0x5c0b640438aca 0x3960d88dbe8103)) (q (w 0xb6a093c33d17f5 0x190432d81fb1bd6 0x250432786490c8a 0xf40dc89090352) (w 0xfbc3268d650836 0x10b420d81c7087e 0x44c153821b0046 0x7165b387a08047)))) (q (q (q (w 0x8a102c40f0de9 0x8e0408017026e 0x20627384db0ebd 0x4a011c2c30045) (w 0xf464c180e500ee 0xf4224cc07503dd 0x36ac01143d18586 0x1912011c0170506)) (q (w 0x192225fc8cf15ee 0x19022c3c8cf1216 0x924065ccd30196 0x9dc2c145cf8b0e) (w 0x191437186fb0df2 0x4dc0118b3b0b9e 0x5c0b4821b002e 0x160e0dc8b8c8047))) (q (q (w 0x168a1e8c3d11b21 0x208601e85cf9212 0x193411383d102d9 0x2fe41148bff0ad2) (w 0x5c01183ef0cc2 0x212e24385669093 0x1974327856907a1 0x8c11382290c9a)) (q (w 0x32621e8c01702da 0x121c621856707a6 0x44c55f8908918b 0x242e01e85a3119f) (w 0xb6449cc26f161d 0x10fc2bf8d1505b6 0x1af43c487610b8e 0x32448585690e92))))) (q (q (q (q (w 0x36a24a1c03d0452 0xe041c786a1042e 0x242a4d3c6950886 0x8a44d389431b46) (w 0x44c1e88d970226 0x5c011813702da 0xeb41ef43d19092 0x10fc221835906f2)) (q (w 0x4dc35380c90b8e 0x19843b2878d0ea2 0x8c11487a9002e 0x5a408d884907a2) (w 0x267404b4023802e 0x21260e6859c87a3 0x1412485c3bf06f1 0x13944754943899e))) (q (q (w 0x1a946c9861a934f 0x1e8c260879c9383 0x1a84260869e944b 0x24ea53dc4db09c2) (w 0xb146314a8b87da 0x2afe0fd877c9533 0x212257bcaef0545 0x2c4658a8433058e)) (q (w 0x2445e34bfb82d6 0x1d6c24384c10a02 0x139c48484e50102 0x73464989468123) (w 0x14f463cc2c518c7 0x2aee0e68aba98f7 0xc645a44c93858a 0x5c63d8c92992f)))) (q (q (q (w 0x32c617f8ab09927 0xb145e64cbd8a4a 0x72c01a83d099df 0xa9c20d882f038e) (w 0x1d821e8c2c50b3a 0xe3c6adc75d0ade 0xf426b5c5a30886 0x44006811500fe)) (q (w 0x324c67782330012 0xf4600b8bfb026e 0x2fee3cc8a470f41 0x324e1e88a99002d) (w 0x16746bdc40d0549 0x14f46ae89329b07 0x362e1628d829b0f 0xf4600b83d11926))) (q (q (w 0x1dea649c2c514c9 0x31ec3bf856f0992 0x15bc649877a98f7 0x33bc119877f022a) (w 0x5c54c8c7b98f6 0x1d5c4b28c7b1b16 0xf4600b803d07a2 0x362a63dc1fb1355)) (q (w 0xb146e34d8b9532 0x136c260875e9b1f 0x11026cbc4e71212 0x15bc4b24da1873a) (w 0x245e0d489169b47 0xa9c6d2c1c717c1 0x317a6d4c2c51b1e 0x36a42068dab858a)))))) (q (q (q (q (q (w 0x18ec13486209b53 0x36e63dc862e9b6f 0xeac28a852f1161 0x168c10d8a050aae) (w 0x35413483ed0492 0x22c634a86e90ec6 0x1f0a6e3cc7b0f45 0x8123e1c3ed081e)) (q (w 0x166c6e7c2ab1112 0xfb420687c30a5e 0x374e4f186a08f87 0x1bd26eac2690fba) (w 0xa9410d8dd50a2e 0x145e1f687c31b9e 0x1f126e3c4b91b8e 0x133c6e34dcf8702))) (q (q (w 0x375601e8d971162 0x16d416d841b125d 0x22c428b87a303f6 0x2d7c66c45178102) (w 0x167410d882f049a 0x24be37c874f1b06 0x24ba5afcd050f29 0x1be435280d5058a)) (q (w 0x37661558888925f 0x31061f682691882 0x17226efcdcf0a09 0x145c49783ed058a) (w 0x378e01e81371baa 0x14ec11f81770901 0x181c2fe8a690a1a 0xe3c1c183030b72)))) (q (q (q (w 0x110c21f83bf0632 0xfb44b28a0507c2 0x1cac37180d5130e 0x1c8438b868f0e36) (w 0xf42bb81371bc6 0x14ee54c8d8282ef 0x92410d82d90556 0x1c7c376883301aa)) (q (w 0x2c440b581770d32 0x5de00b813707a2 0x106402984ab1509 0x166c684859d11e6) (w 0x2c5421982c70226 0xf4625c8b6480a7 0x7ec1e884d31561 0x1d7a1e8c73104fe))) (q (q (w 0x24439883d11b52 0x15bc3d043d1807a 0x12ae2d18b910f32 0xf94558840f189d) (w 0x1f6c25584770ace 0x13240e684d3022e 0x12e413f888b1b1e 0x24409b83d1099e)) (q (w 0x2d121e8c2c5007a 0xd407c80d9036e 0x12ae13f8ab10622 0x12bc3068da30c29) (w 0xbfc005800f0e62 0xf5c15380c30956 0x360c205840d085e 0x14c2ce8599179a))))) (q (q (q (q (w 0xb14542c27f1116 0xf4601e83d11723 0x1f6c627ca470e51 0x368e26481cd0e4a) (w 0x368a6f1c96d0e4d 0x2441e88b91058a 0x30dc09343d1807a 0x2ac443088150ace)) (q (w 0x134c0e9840d022e 0x9fc4458d8f03b2 0x30c25548618e72 0x103421783d7054e) (w 0x21842ce85991b06 0xf5e39c827f1116 0x14c0b583d1058a 0x5c0bb827f1116))) (q (q (w 0x8a46c78ba087a3 0x218616284ab854a 0x4c0198c37012d 0x151c18683090746) (w 0x76426981d30fb6 0x166c44581cd1b56 0x15bc30a4b918b3a 0x103408b8b909b07)) (q (w 0x360c3064b918956 0x252c25b8d838b46 0x27ec44085d109ce 0x45c20b829f053a) (w 0x1cc4564d8f882a 0x181464b86149b47 0xfb42f54c978c1a 0x5c1628b909be3)))) (q (q (q (w 0x5c1e88b1102d6 0x1f843954df382ee 0x1de2701cbfb0fba 0x1c7c3c0877d1236) (w 0x93c2298c3d1c06 0x365c0e68a990fb6 0x36ac524852f0972 0x12ac206859b0b3a)) (q (w 0x380e162891b84be 0xf40bb83d11be6 0x5aa0bbc017026e 0xe2427843d18226) (w 0x10fc1e2823d06ba 0x48416d82d90882 0x33dc2b4856b023e 0x1dd433a82b9084a))) (q (q (w 0x1da43b3871d0eaa 0x3fc1e8815f0e66 0x4862a68177026e 0x242438e88bf0c59) (w 0x2ddc15381a90372 0x48401e81770586 0xf644ff423d82d6 0xf4609b899c86bb)) (q (w 0x16d41e886670edd 0x35943b743d1826e 0x10941e844f183f6 0x1d9c3aa87750cea) (w 0x48411e815f1b92 0xef4555412182ee 0xe0c68d800b0bba 0x18f433883810712))))))) (q (q (q (q (q (q (w 0x7dc313861d0c62 0x1ee416c844103ea 0x2eac312423d85ba 0x43c0858da1047a) (w 0xda41d2423d807a 0x36841e8ca770a0a 0xa9c0e381cb0262 0x8f6161823d1b92)) (q (w 0x8f40e5841b0261 0xb0c0898755054e 0x8f46dc871e847b 0x97c01e8177026e) (w 0x3ae0b5812101d6 0x8f638e8d130ee9 0x199e33f82b90f49 0x3ac0af81370479))) (q (q (w 0x3ae0bb812104be 0xfea090c2ab16dd 0x15a43b843298652 0x346e2ed8b0e917f) (w 0x1c74316882b0f71 0x20ac6894db9826e 0x346a689c71d0eea 0x344a68dc6790cca)) (q (w 0x4dc0758db902be 0x36a2075c03d02ee 0x23d42da4db98e6a 0x23e447ac1fb071e) (w 0x36e66dc876f03f6 0x354e38e87551aa6 0x2043ad82170061 0x354a6f9c4e51b2e)))) (q (q (q (w 0x36aa703c767026e 0x3826267821712d6 0x1dba6a6c3831a99 0x1cd447a8e119c12) (w 0x1772709c03d09ce 0x10fa70ac423083e 0x384a6a6c4411a9a 0x1c743aa882b118e)) (q (w 0x381c0754e138ece 0x1dc2075c177007a 0x32046964e0790e6 0x1dd47038e0b1a5b) (w 0xf4273827f1116 0x1c743aa84e71b72 0x5dc01e81370ece 0x245c1534db981d6))) (q (q (w 0x4dc08988f909ce 0x1c740b581f90eaa 0x245e0bb803d0c5a 0x97c4458d2d1b45) (w 0x20e43b882291136 0x1dcc3ba82b9084a 0x3532696c03d09ce 0xb7413a85af130e)) (q (w 0x38426a6c2db056a 0x4dc6a68e1183f6 0x1cd435a87690e66 0x385e01e815f0cea) (w 0x9d42d789871c29 0x386616d82b505ba 0xad458789870bb5 0x386270dc41f0846))))) (q (q (q (q (w 0x1a5c6968e171c22 0x1dcc48b815f0cea 0x1cd43b3871d0eaa 0x4dc39987690d6a) (w 0x36e40bb803d01d6 0x18bc590870681d7 0x98404241778f06 0x36e614781e4922f)) (q (w 0x234c4fa4e1196de 0x139453d86a10d3a 0x77c16d48d389b6 0x246270bc5a10532) (w 0x38042d14919888a 0x18ac59087649c03 0x171c15b4e1d8e06 0x1c5415bc0d50722))) (q (q (w 0x1ab437f87090c46 0xa3c5b74e1f8dc2 0x25942b6863d15f2 0x2ddc70e8e1f09ce) (w 0x25920bbc01b02ee 0x26643534af98ada 0x1a34710c0ed1c3f 0x1ee2711c13702ee)) (q (w 0x188c1c881f9122e 0x1c0c35686ff0e12 0x245e5bb86e10e0e 0x365c31581210b39) (w 0x7e4708412189ce 0x4646c286329c23 0x384431586350c72 0x2ddc2d185730ae2)))) (q (q (q (w 0xaac58386f49c4b 0x1bdc29e8d0911ca 0x168c2b985710de6 0x389e21981211c4a) (w 0x4dc0b58e29922e 0x1a7a715ce230036 0x10cc2d185731586 0x38ac34688d302d6)) (q (w 0x388e075803d1c46 0x168c2b58a5508b1 0x35427384250572 0x1c0c34687150cd6) (w 0x10946ff4e2b8dc2 0x37fe27387650ce6 0x1aa2716c9990ec9 0x46442b87970a66))) (q (q (w 0x7ec3cf87a90f4a 0x15b42b9857103ea 0x38be039896505b6 0x21c46ff8e2d1c3e) (w 0x15b452a8dda9c3f 0x38ac70f86fb0cd2 0x38542438cb89c3f 0x60412f85af0e16)) (q (w 0x1ab40f382dd02fa 0x1c2a65cc7090dfe 0x38540c084411572 0x7dc16a85af19c6) (w 0x23d43878cb903ea 0x1bfc35682ab056a 0x1cc06a85c70e12 0x11041f3899691eb)))))) (q (q (q (q (q (w 0x9842d78e15087e 0x23d416d82d903ee 0x1c2433580d50b8e 0x1c0c34686ad0dfe) (w 0x24643ad48f58dc2 0x36145b9825f0ac6 0x1d743b082d90a7a 0xabc2d185730ae2)) (q (w 0xa346f549198ce6 0x1fd43cd428d851e 0x1cc18c811912fe 0x1e6c2d2878e8feb) (w 0x32c24cbc7430f32 0x3445b98841073e 0x1e8255cc7910f26 0x2ae655c8d851abe))) (q (q (w 0x7ec12f87f5132e 0xa3416d82d903ea 0x24644b285730ae2 0x7ec4b986a08feb) (w 0xabc16d891983ea 0x34123fac7f50cc6 0x1bcc55c80d10702 0x168c37a85730ae2)) (q (w 0xb640fa81fb04be 0x1cc15782db132f 0x1fd4374868b0cd2 0x4dc70f809111ea) (w 0x38ba048c15f007a 0x19dc27387f5055e 0x1d5c37686990e0e 0x57c01e81370122)))) (q (q (q (w 0x246075801b1c46 0x2ae616e81e119c5 0x18ac31d828d1111 0x32c65bb85a31c22) (w 0x32e631088310e75 0x48465886ed0dd2 0x5dc48b816b0866 0x2702090c01b026e)) (q (w 0xf4090868b026e 0x2222090c09101d6 0x1a94345868d055e 0x28c2d449178cc6) (w 0x278c0fb8557140a 0x25941f6826905ba 0x385a2d4c7030e26 0x1eaa4e0c8b1170e))) (q (q (w 0x27044b2856d1626 0x2702708c5a910e2 0x3424e0c673055e 0x1e7451287a719e6) (w 0x9a44748cf38f46 0xb6c0fa81fb05b2 0x25942b8828d0ae6 0x16a470889c109ce)) (q (w 0x135e26b82d89383 0x1d5c419870709ce 0x38524e0c0d51382 0x10fc13a82710b5e) (w 0x19a4157898705b2 0x1ba437086f91062 0x1bbc35586e50dda 0x245c4e0c01b1382))))) (q (q (q (q (w 0x4dc048812102be 0x1c8a048c0eb007a 0x1ca43928d850232 0x15b42b885730e5a) (w 0x1a3c37185a30233 0x48638d887700da 0x48439583ed1a95 0x189437e803d026e)) (q (w 0x3ac048871f0036 0x2e5408c8dec8243 0x1a3c371871b10ee 0x1c9c5cc87248233) (w 0xc641c7857314d2 0x176c2ff871b1bda 0xd64193841b083e 0xfb44bf8443087e))) (q (q (w 0x1c8408c872b1b7a 0x1a3c371866d0e2e 0x1c7c37e812102be 0x6c01e81370122) (w 0x15fc2da409181d6 0xbec1884119960e 0x131428f85ef095e 0x1c3c243848d135e)) (q (w 0x159c2b2853f0232 0x1c342b48711007a 0x2b0c38641198ad6 0x14f421987110ade) (w 0x2ab42b281190e2a 0x9fc09b85a302d6 0x244381839109ce 0x1a34075803d0c46)))) (q (q (q (w 0x20dc08c412181d6 0x139c13f81370b46 0x66c13c4119807a 0xb6c16e81e7056a) (w 0x1c2c0bd8bf6906f 0x210423b8487180e 0x1c2a48bc27f0ace 0x310c23b852515ca)) (q (w 0x178e29e8cc30bc6 0x2f1c46f848708a1 0x178c388856f0e1a 0x96c0bd81e90352) (w 0x1c3c48b80e907fe 0x1b1441b81f503f6 0x4dc06f81190e2a 0x1ab413f854d0486))) (q (q (w 0x139c0af866b0e12 0x1c0c01e868d00e6 0x244075801b0242 0x121c167806481d3) (w 0x9fc2b38565091a 0x4662b68cf680cb 0x10bc266834f1569 0x1aa41fe8ab10a92)) (q (w 0xc742438c430ace 0x139404087310eb6 0x48613f84e71212 0x1b043b28cbf0c79) (w 0xac415687510f1a 0x18f2266c13705b6 0x13340fc85e39332 0x1b1643882da899b))))))))) (q (q (q (q (q (q (q (q (w 0x245e68283811461 0x1e5c42b831d0d51 0x1e943d4879f122e 0x168c2b685710ae6) (w 0x7d40fd8e2d00e6 0x4dc266815f0d8a 0x32fa266c03d0242 0x18e435e87490f12)) (q (w 0xaac1568d090ec2 0x251a48bc2db149a 0x1941ff80870ab6 0x10cc48b81f5120e) (w 0xf4090813702d6 0x6c04880e9099a 0x10bc65e406581d6 0x3424420853d0812))) (q (q (w 0xb6c52682ab10ea 0xffc4e7408784fe 0x1d843ae88410982 0x168c2b8857310eb) (w 0x7ec03987310ebe 0x10fc20d8946922f 0x2ab6420853d07ca 0x9fc09b8ab58f42)) (q (w 0x21d639888749733 0x2ab613f81371559 0xc41c08d050f25 0x2ab43cd84c101a2) (w 0x15c42b98b9910ea 0x7d40fd89170b46 0x1334032815f010e 0x6c01e81370242)))) (q (q (q (w 0x3a4048827f01d6 0x4861e0884080cb 0x168a1e0c2cf18bd 0xf403284cd81da) (w 0x48447286a090eb 0x1a8c34f84330a7a 0x15cc09b816b0c36 0x9fc71088750ae2)) (q (w 0xf404880e900ca 0x21d610b89728243 0x198c1578b070d42 0x194710812102be) (w 0x19601e813701d2 0xa5c16c823704f1 0x18bc0af8677020a 0xac416d81f903ee))) (q (q (w 0x90c09b80df0ada 0x1dfa074c6b70eee 0xb6c52682ab16fa 0x4dc317816b03f2) (w 0xe7c55841218e72 0x1dfc3bd884101a2 0x1df42d185710ae6 0xabc16d81f503f6)) (q (w 0x1e0c090815f0cee 0x4dc3ab84e701d2 0x24413f854d007a 0x3ac03287070e72) (w 0x1f12032c0650d32 0x10fa074c6230722 0x9d4090c5af1c2a 0x9e616d82dd056a))))) (q (q (q (q (w 0x245e1f68e1b087d 0x48616c82710241 0x19ac13c81f7122e 0xfb44c380e902be) (w 0x1ab437f87090e06 0x3a600d81370e26 0x1d94556c4331585 0x4dc0b5862b1642)) (q (w 0xf4273890901d2 0x385a590c0eb00ca 0x19cc5c38b99855e 0x139c590815f17ef) (w 0xf403280e9026e 0x36e42d14b2181d6 0x4dc16d8b7718bf 0x1f663ec80d0997b))) (q (q (w 0x18f44b285730c6a 0x18ec31583ed0a9e 0x241c313861d0c62 0x32f40fa81f903ee) (w 0x194074801b026e 0x32f659080eb007a 0xabc339807318bd 0x33de5018764997f)) (q (w 0x2f1a65fccbf05b5 0x168c2b9867d1206 0xb54341867f07da 0x7ec0fa8871055e) (w 0x29dc4f689f29a97 0x1e9c512879d096a 0x1eac2b885730352 0x8dc6aa82970526)))) (q (q (q (w 0x1e8c08282d90892 0x4824f9c74f0d06 0x1d943428121930e 0xfb43a8878d0d82) (w 0x1d7c068875c9b73 0x19fc068867c9b7b 0x176c17880189c23 0x386e5858b0f0bce)) (q (w 0x116e22d84570aa5 0x5c40b981050525 0x384420f845b1c36 0xe041ac8dbd130e) (w 0xb6421f87c504e2 0x36e41f681fb03ea 0x168c2b685710ae6 0x7ec0fb8d4b13e6))) (q (q (w 0x32f40af8cbf03ea 0x4dc06f80e91642 0x90c075801b007a 0x317a074c0650122) (w 0x4dc16d807309ce 0x1dfc6c4877a82e7 0x15b42b885730f06 0x7e43be862f0b46)) (q (w 0x139c0b981f503f6 0x3a439c87070eae 0x186a074c0eb007a 0x4dc0b9c6a51772) (w 0x6c03280e90d2a 0x24fc331429381d6 0x1a3409b829302be 0x17e2149c0eb01d2)))))) (q (q (q (q (q (w 0x4822fcc4c10742 0x1a4434d82af07da 0x57c33186a50d0e 0xa4c0fc81f70c36) (w 0xf409b86950d1a 0x3a403280eb0036 0x2102032c0e90d32 0x1ca439280e99b02)) (q (w 0x15b42b885730e5a 0x24413f88770b46 0x3ac03286fd0e32 0x4861f6873a8123) (w 0x8fc149cac50e4d 0x108c20f8381071e 0x1cb4392843f0886 0x168c2b685710ae6))) (q (q (w 0x484312815f0cda 0xfb438d8877130e 0x6c09b80910e56 0x1bf438f87170e42) (w 0x19434780eb00ca 0x24610b80d080cb 0x12d40688a771685 0x97c12d40eb8982)) (q (w 0x1a1e0f382dd02f6 0x93416d821b1171 0x264450d860e9173 0x24fe44587b7111e) (w 0x274c3c789910c09 0x136c49f82a5118a 0x222c01e84e109ca 0x52c47c48c584fe)))) (q (q (q (w 0x1a1e06c8686927f 0x7e44e9c14b05b5 0x2424254847093e7 0xe740f289f5090e) (w 0x1d8c3ad81a90702 0x5ec0c082a7010a 0x22e4155823b04d2 0x1ba406a8b6f0f72)) (q (w 0x1d64359872f0296 0x22e631581f916ee 0x231608982c31189 0x22b411488730ec1) (w 0x222c0298765118a 0x22b601e811304fe 0xe042ac8d9f12b1 0x24ec3e2825f0ebe))) (q (q (w 0x1d8c58883ed1b32 0x18ac08988b9115a 0x52c01e875516ee 0x176c1f3843e915b) (w 0x5e41cb839b1c2a 0xad413280850b5e 0x1ba40fc8b6f0f72 0x1d645bb862b0ce6)) (q (w 0x52c3aa872f0d66 0x2316456803d1173 0xfb43e2839b04f1 0x2b8c51387c484f3) (w 0x310c2b386a907ca 0x2043ad831d090e 0x20dc13f890909ca 0x1acc12180df0a9a))))) (q (q (q (q (w 0x52c01e81f90eb2 0x256413c876292b3 0x2ddc315867303f2 0x1d5439786b30eb2) (w 0x52c01e88ad118a 0x22b655d8a9884f3 0x231617f82f908dd 0x2af24acc14b1571)) (q (w 0x2ae66c28a278372 0xf9421d8d230acd 0x167468488ac9577 0x2c862548452958b) (w 0x71c00980330125 0x17c1538b2b036e 0x15fc16c4cbd8586 0x7860f0824a9a47))) (q (q (w 0x159c1ff86a915c5 0x1d92354c4871886 0x36063398dff0572 0x2562467c8cf1be6) (w 0x233c4acc76304d2 0x1d826ccc7550296 0x44c2d18569197a 0x367e03387650e62)) (q (w 0x5d43ad81811acd 0x16bc2ea86a90c02 0x97c13082651616 0x1d742a687590d66) (w 0x1d6a2eac1fb0ebe 0x17542d28ce30302 0x1f540fa81fb0ebe 0x168c2b4856b0ec2)))) (q (q (q (w 0x1d540a587651b3e 0x169639881131b32 0x175621988a500a5 0x169608985a5058e) (w 0x98451980ff1bed 0x10942a6814b04be 0xb64354c56b0ad2 0x52c3b282b90b46)) (q (w 0x2a62452c6730dd2 0x28ce684859d0466 0x103408a82db0556 0x10345244b0b8296) (w 0x33bc6ad4d679926 0x7ec5858c931b92 0x1cc42d18e090ebe 0x1ba46cc85a5114a))) (q (q (w 0x9e43aa8065007a 0x1d543748d991162 0x2f222d2c279007a 0x17c09748a5858a) (w 0xb643ee86669163 0x37240dc84b09617 0x1db46e2879c99df 0x3cc1ea89fe9b33)) (q (w 0x3644fd8d9f81f6 0x71c0494db98066 0xcc61b8c7700be 0x37fe0db8c769bef) (w 0x222c0898df71102 0x72c4a4812e9c23 0x1d8c63b83ed0392 0x44c3aa8e1104fe))))))) (q (q (q (q (q (q (w 0x1d8c70189849c23 0x22026dccdb904fe 0x1d72701c117022a 0x22943b28dcd1422) (w 0x222c4408e03119e 0x16943aa8e111b72 0x19401e814b04f2 0x1d8c4528dc4919f)) (q (w 0x380c4458881119e 0x16943aa8e111b72 0x19401e814b04f2 0x21844b88764919f) (w 0x233c13f876307da 0x38443398db91c06 0x19413c85a50eaa 0x2aaa13cc14b007a))) (q (q (w 0x10b454e8da1067a 0x72c0e3812f0836 0x44c00582c3054e 0x202c15b88108b4b) (w 0x209417785f30bea 0x1f1215bc14b0ce2 0x4a2194c37d0652 0x233e16182a70396)) (q (w 0x106c54e8a771b41 0xa9c0e581c7025e 0x36e608982c31b92 0x380e0a58b6f0c75) (w 0x38460a5800b1b71 0x52c15b80111b71 0x37fc588803d00e6 0x9e403281131c22)))) (q (q (q (w 0x2a7419e809c856f 0x17c153812f038e 0x44c00580330586 0x204450886149c23) (w 0x37fc15380bd0372 0x386e27382c3119e 0x792708c1131c22 0xf2711c07309ce)) (q (w 0x278c37a4e119c22 0x86c0e381fb1aca 0xa9415382dd017e 0x2c0a582c3119e) (w 0x71c2784e1b9c36 0x233c15382dd017e 0x97c70d87350586 0x44c01e814b1c22))) (q (q (w 0x14c05e8b2c89e3 0x272278c4f10866 0xcc0138455129e 0x1fdc65e89d50622) (w 0x71c204843119fe 0x2fc05e82330372 0x37fc15282a7025e 0x44c161805f119e)) (q (w 0xb542bd8556929f 0x2c3c68a843e93ab 0x9c416c4b2d8296 0x37ba596cb2d197b) (w 0x2c3c2b4856b1a2a 0x9843c586bf0f56 0xb6c58482d904d2 0x52c06a89650b8e))))) (q (q (q (q (w 0xa944c887f69bdf 0x13c4588894e9323 0xade13c8065056e 0x37fc40888730c19) (w 0x222c089814b0b4a 0x9fc6d1822904fe 0x13c601e811309ce 0x13c22d2c7351b71)) (q (w 0x13c613f888b00a6 0x324403f80f10125 0x17c4678dff038e 0x13c413f8df718ee) (w 0x9fc4458da300a6 0x3c6089803d09ce 0x24b40e58d0d10f5 0xa9c588814b00ca))) (q (q (w 0x13c608982a5044e 0x7e431e88730c71 0x8a4278825f05ba 0x44c0a5803d054a) (w 0xf427382c31622 0xadc078814b0b4a 0x2592278c27900ca 0x6e46fb86150ad6)) (q (w 0x20422d2c88b1bfe 0x21ee4458df71bfe 0x169643d85a518ed 0x221c2d185690f41) (w 0x114c049807f16da 0x233c6ff81b901de 0xf4273805f1b92 0x4bc43c8a9c81df)))) (q (q (q (w 0x17c6e48a77110e 0x7d40fd80ef0f4a 0xa9c16e8229049e 0x169412f814b054a) (w 0xb0c01e81131622 0x1696523879e81df 0xadc07880ef09e1 0x1862077c27900ca)) (q (w 0xb6c15c857f1756 0x10946fa40f18296 0x52c310861901aa 0xadc0fc80f0856f) (w 0x3c627385a30ad6 0x1ee4042823b05b5 0x1d44360878d03f2 0x1cc0a5863d030a))) (q (q (w 0x2141628ac4810b 0x141215bc40d01e2 0x34a41d284f19b92 0x241c31e8ac5085e) (w 0x6a471181f503f2 0x18f243dc03d054e 0x21ec49f81f9058a 0x3c601e80f1056e)) (q (w 0x186456282b90109 0x103416c87b90556 0x52c6fe42b78296 0x7e44f1862090f7) (w 0x52c15282dd0436 0x3c412f82b7118e 0xca2078c03d0296 0xe445d58423083e)))))) (q (q (q (q (q (w 0x1ccc3b4862d0cea 0x139c0a580df01e2 0x3bc13c803d00e6 0xac1b340f18a9a) (w 0x377437d402b8296 0x45c20a840d158a 0x2b4a15bc14b022a 0x52c37d8811131e)) (q (w 0xa7408a8117082a 0xac15b82c5053e 0xae07880ef022e 0x25942b586a90cf9) (w 0x2c0c6ed42b79bf6 0x6e415b83298296 0x346a15bc2a7054a 0x1094210841d04c2))) (q (q (w 0x15ac22c8b0905b2 0x3544b285c705b6 0x102c44a43678296 0xd9c194814b1bf2) (w 0x359215bc2b70556 0x2f341198bfb0022 0xa9c1528dc90372 0x7ec36f8ac50856)) (q (w 0x37ac4b282db03ea 0xa9410d84e70296 0x1bda194c2a70352 0x6e45e686f3148e) (w 0x1bec15384e71b92 0x168a194c32906cf 0xb140a586fb0dbe 0x139c01582b70652)))) (q (q (q (w 0x3c40778279007a 0xa8c6a487968057 0x278c671821b0302 0x2b146c686670df6) (w 0xb743ee82ab03ea 0xade0a5840d05b2 0xa9410d89e306cd 0xca40a588c68653)) (q (w 0xac12f82b710f6 0x3c40778279007a 0xf141c4860a8057 0x47c16d843f0882) (w 0x3c621282b90296 0x16ac10d817f0499 0x40408188af019a 0x5e42d680f101fe))) (q (q (w 0x1dd411e826504c2 0x1ad437586751aa6 0x153401587330ed2 0x3bc01e82790296) (w 0x16746d58dc68057 0x380a066c03d09ce 0x332078c14b1112 0x34c420680f10556)) (q (w 0x33665c814b007a 0x37bc34182b90f55 0x24ba080c14b1b6a 0x4046ea85171882) (w 0x22ea080c14b007a 0x1f0c70c83811baa 0x1be421f87c51b6a 0x1aac37286691062))))) (q (q (q (q (w 0x52c06681010dde 0x33601580ef04f2 0x187431889170c75 0x1f540788c8d03f2) (w 0x139c0a580d51612 0x10fa078c03d00e6 0x20c437c81f91c32 0x1aac37286690c42)) (q (w 0x52c01e80f10dde 0x145c0fa8dde81e3 0x1be46da8dd50faa 0x33407881011062) (w 0xf403984e70296 0x33601580ef04f2 0x18b40fc8e191755 0x344c3b986751c26))) (q (q (w 0x33439987690d6a 0xf413c814b0056 0x7e441b402b81de 0x19c42f985f5019b) (w 0x846cf40f18c22 0x40606c89fb04b6 0x40e0a5811701e1 0x19c408fc2b913e5)) (q (w 0x40c5e4417f8c22 0x139c03982430a9a 0x5fc408423d807a 0x29dc5a1850482ff) (w 0x7544838055056f 0xa6c4e981d7039e 0x1ec0bf823d0556 0x90c2a681031b46)))) (q (q (q (w 0x1ee01e84e700e6 0x222c4528c931b05 0x40c6d1822900f6 0xf403984e701be) (w 0x222c2a6824304f2 0x3bc015827f0202 0x201c30a407b80ca 0x168c2b4856f1022)) (q (w 0x252c0fd860d0c1e 0x17cc2fa85d1106e 0x105408b84170c22 0x222c121814b01be) (w 0xc1c21c84188207 0x5fe17e830905f6 0x1ea211ecde10b45 0x4c6e6823d0b4a))) (q (q (w 0x368c114888b02fe 0x1cc2a681010206 0x2a1211ec27f09ce 0x8f4162803d1b92) (w 0x9fc080807b0206 0x1cc27380650a9a 0xac0778279007a 0x3714080810280f7)) (q (w 0x26146d941038296 0x52c698810304be 0xfb439d86708207 0x4046c786131722) (w 0x8f608a8117007a 0x97c16c82ab1235 0x52c0328103047a 0x40e01e807309ce)))))))) (q (q (q (q (q (w 0x1eaa11ec14b1a61 0x8f46e28d991422 0x222c08080131b9a 0xf4273814b00ca) (w 0xac03d810302fe 0xf2a11ec27901de 0x261434187ab0572 0x1ec0a5823d04be)) (q (w 0x1ec081886101de 0x1ee01580ef04f2 0x139c081ce070ee9 0x45c6d18229114a) (w 0x9fc44581011016 0x38646a6423d89ce 0xf9407d43078296 0x1dbc704862c8613))) (q (q (w 0x34b418381fb03f2 0x1cd433a823d0ee6 0x1ec39987690d6a 0x19413c80ef0056) (w 0xf2015c14b007a 0x76a03dc14b1c3a 0x15b438740ef8556 0x85c52e423d8f4a)) (q (w 0x24243ad848704f3 0xf4272807b0102 0x38b438143078056 0x389a183c02b060e) (w 0x52c01e87031be6 0xca6183802b0036 0x3ec04a802501b9 0xf162b8876086cf)))) (q (q (q (w 0x10542d1822f100a 0x22c21e5c703021a 0x389c1e58421859e 0xc1c19487030866) (w 0x6c0a5803d00ca 0xdc455843078056 0x27401281d301f6 0x1e92194c033012a)) (q (w 0xb6c55d857f09fe 0x3ec012809303ea 0x1f142d183e50ace 0x52c19483810882) (w 0x1e921e5c03309ce 0x11046b285a30afe 0x2740998381017e 0xb7416c81f50556))) (q (q (w 0xcc1e5825f0fba 0x17c273814b0026 0x20941588e2e8797 0x52c0058cdb1022) (w 0x12342b3445989ce 0xf2a28bcab10622 0x116420b840d00ca 0x52c0bb8111021a)) (q (w 0xf4015801b060e 0x9418487c48797 0xcc04e80930702 0xd402687d08613) (w 0x3ea22cc09d0132 0xd8c1f280550116 0xe0419e83a30f8a 0xc2406e801308b2))))) (q (q (q (w 0x75c0e781c9017e 0x22e02f812f0256 0x2ac401a833d06cd 0x359206ec431153a) (w 0x4ac04581cf017e 0x22e02f80dd025e 0x73c54e81270acd 0x2214094812b1562)) (q (w 0x2400680bd00fe 0x4ba045c05f0116 0x97c02f814b118e 0x1e944cc870e81bb) (w 0x10b42da89b5024f 0x52c04580dd0836 0x325a045c03d09ce 0x2d1c5aa882516c2))) (q (q (w 0x3c00882fb1472 0xbfc00582fd05f2 0xf2c04540dd807a 0xf40a5806502ee) (w 0xac00d830701ba 0xc260a58e288117 0x12e42678c7b17f5 0x139c1678ac30b3a)) (w 0x43420a822f100a 0xc242108433007a 0x194183808b0866 0x22e015801b007a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8295777898883607280199393268129810),(11,1135009921240342615),(12,12470512452569527910470),(13,12886425686),(17,76169411027717489888600151),(21,58035339207496222070284319),(23,133606435250206),(24,1121528814205984944),(30,1425454),(33,1121530462466408600),(34,6494024117452704669832),(35,106115422945456),(40,129207784136843),(41,1139547607473037458),(50,105564794527897),(55,122406174417886809864421391),(56,12483739734),(61,623978001270559248134596730911),(62,4612194984015730008111),(64,16107036719),(66,5111523784331814604614284993749023),(67,344407131318339850018820545839292509192224),(69,5050795415296896488140965853798431),(71,128658296397871),(72,1139543212648169617),(79,8929066404872709161106),(80,2474736252199820223822533891538984),(82,9003105606937009897651),(87,116009685147786),(89,1094498966211616915),(91,63475173277808086433841299),(93,16616891588724640790009755555990806549),(101,819738700904062999),(102,1338194452769951039063483126785586219972698126),(104,1139543212648169648),(110,7195067958344651825231),(114,102816082436238),(115,106115422945434),(116,76473745663677917744791705),(117,9335137998011658223760),(118,7449468958),(119,1062946280492335165),(120,14251269114401371435503129726739714751536161816590),(128,6789226065828324253831),(129,138554706346070),(140,616549754763944568014605082656),(143,37782510824067277745528849),(144,4464548962835624091665),(146,55617339958289979032076423),(147,1135039059975864430),(154,101709188136992),(160,79167052046361),(183,10847144907794660253702),(185,74958713915297235095257118),(186,194621209395299),(187,5111642645317072408337439112036383),(188,1819509228529057826),(191,138551552606362),(194,1134986279256858705),(195,12027736546106405347334),(196,10847144912192706764806),(203,126456052375695),(210,1035927975088218151),(213,2028404386284037923464322595741730),(215,262473513392659556898819031050),(226,599235518769451343822939488281),(240,4095429416182511689750),(256,127008760971407),(258,72542264228618128427761696),(270,100065759379479),(271,8892326058356624605360),(273,4464621029225822289967),(274,11289920815357093109778),(282,8929260061856313491623),(286,1135039059975954544),(287,20605488388510002600252167781001789506),(290,1139547611231772860),(305,15089981642828732096546),(309,851247403742150682),(316,132506923630737),(326,20439111715674928748587706106895523871),(328,8523269561548874842287),(329,76473228997194221915807808),(347,1085497266192908432),(349,307039355139028688265290203164),(363,1094503917570801798),(368,4464503914743112024095),(375,80273610948675),(385,14794739153262386675778),(398,1121523314298642585),(399,75264155684704996470218931),(400,13423403142),(401,15436669062),(402,8966153550553824026798),(404,338957795442380178771136079296989200744583),(407,11419342045014585244566313304051625199407806750754),(409,132504104698040),(411,1094503917571219657),(412,138550948356126),(414,136903225057464),(422,1486246156249423882),(425,128657156300938),(430,134702188167317),(432,139104395731128),(444,307039356319737415769300418588),(462,131951059804241),(467,16107839632),(468,117112015749264),(471,1002761658176755697778466242579),(472,517961790601289747),(473,1522279351851835410),(477,133055135768722),(480,139104395952285),(482,133049161990203),(488,1085497267400867984),(491,5132066180689850165051196907331680),(500,819734303528853558),(506,112434676561689027270869044),(509,2434136767347830231678982132613144),(514,16644776088),(515,106113610784913),(519,508960090113040416),(531,41874576552913639922248684234984841248),(538,1139532215182966941),(548,74957828291419568188227608),(549,4612167936026263920666),(551,15704383574),(552,16242229475),(553,16242262243),(554,15705358563),(557,8121000024),(562,7181131823),(566,15435948079),(573,139104597450940),(575,2535600816102142132265419658395682),(576,13282160193960348811304),(577,13282196222757367775272),(578,13282196226605859799080),(588,792729753094332555),(593,4612194984016132972623),(597,9335169497371264868506),(606,2535581007851665260734022372622370),(607,1116992773347090489),(614,8187666462),(619,33247858381875052577816598),(629,4612194960923368349713),(632,1085481871956377754),(651,75264524556529478338543769),(665,1085494517279621265),(666,67128488540726147120979090990529052706),(667,139104060407995),(668,13724918087124272185396),(669,139100838912178),(674,1117027414004564156),(679,170161290062386623195773580338796322635808),(698,14905527725538728034362),(704,9335174029561080512725),(705,132506923581627),(707,1116998270905163831),(711,12550815901),(713,136355885326525),(719,9335151509361906958493),(723,98409981984790),(724,41209840637705335426995233172763181087),(725,14942159955973048975366),(726,1747451634491129890),(727,1842027226665910306),(728,75264598474125005106340006),(729,1769969632627982370),(730,508960090381475872),(731,1805998429646946338),(732,14499591248083033849922),(733,14757953772949051621434),(734,846779546028261515),(735,3186983),(737,7121285486745463029839),(738,9187564044322335940742),(739,436896997912944662),(740,9335115454169695846432),(742,562985691509047322),(743,15704473647),(744,124804368777350),(745,2028448957264014187361744988487686),(746,626472922447491462581659582617),(747,1139516821147566234),(748,3187015),(749,14942313105852063088706),(750,15052993570294320398402),(751,3285347),(753,1134986278317023248),(755,3187027),(757,463919145969901590),(758,15772238001),(759,132506923581645),(760,3318109),(763,80273610948638),(764,76473524293741834982146193),(765,9335115454169695780896),(769,277330306866276256178634031138),(770,1035908187906162790),(774,1089951383434608754),(775,1080944184179867760),(776,702641815480746012),(777,1116972981198831736),(778,1053922586415644778),(783,139104597401788),(819,9298239962829606625341),(824,657604719695413264),(835,3712059807925582002396784077570062),(866,9297861610429571530784),(873,132506923434129),(875,436896998114123801),(925,436897547668414481),(982,783705507583754289),(983,8855301942176215605295),(984,508960089509019718),(985,15435964527),(986,121510599205058),(987,131956831797359),(988,292764765259038737),(989,1526480060140939796609168254127114092736808554253156352029),(990,1117019159009239136),(991,1094503917638443206),(992,544999334170386520),(994,436897547735801887),(995,8188207207),(996,1085497268072161446),(997,15839617219),(998,100615380738099),(999,119311240405195),(1001,1058448728514674830),(1002,463036122395363842618812530702),(1003,828762948495417479),(1004,76473450479711499269636128),(1005,1094478076094898346),(1006,508942495779250208),(1007,8855139778499468304443),(1008,544999333096513592),(1009,1135007169910759478),(1010,101712946692184),(1011,828762948696744083),(1012,297137346941367964621597106216),(1013,436897547735474193),(1014,131957100691567),(1015,481917598943272974),(1016,12886081569),(1017,544988887064903712),(1018,23112771330823605624605600093877909198512675217440),(1019,8965991420966902775942),(1020,4464621033075656671270),(1021,544997684231733304),(1022,1062978716488294539),(1023,132506923163787),(1024,16980541611),(1025,1139543212648366288),(1026,1139547611231568050),(1028,1121530463808848073),(1029,80273610948694),(1030,106663165255814),(1031,86322065752122),(1032,1134987379708313724),(1033,864771402066083904),(1034,80273610948704),(1035,837749804301860922),(1036,10884029409635961733186),(1037,247613398103517356856889901090),(1038,130305081442464),(1039,139102986444960),(1040,15704899706),(1041,107214867234971),(1043,106115489980576),(1044,139101174358176),(1045,1116998272918667321),(1046,1040432131183337622),(1047,139103053611202),(1048,136351656386614),(1049,1116998272918749241),(1050,1121496924475826326),(1051,1338194452769951039063785837864844642572501006),(1052,563016481593065532),(1053,14315123807345938333762),(1054,16107036702),(1055,105560700477504),(1056,1139547611231617208),(1057,103366643761291),(1058,106115422945458),(1059,103366643826827),(1060,139102986404011),(1061,1121528813870317752),(1062,1062978718233223343),(1063,1085473625686343855),(1064,1139547611231699122),(1065,72541157482529297170563096),(1066,1094504467595583658),(1067,9298280537558256320614),(1068,1139547611231748312),(1069,1121524407836917846),(1070,75264192600716640590872729),(1071,139104395731104),(1072,1139547057717436570),(1073,131956831969391),(1074,133606769811486),(1075,1044962120432017583),(1076,1040432130981970062),(1077,15435948062),(1078,15704383518),(1079,1135007723424800798),(1080,1134992872366907451),(1081,8389550190),(1082,139104395337758),(1083,105564794118208),(1084,15503745190),(1086,9335174027360312295618),(1087,15435948118),(1088,80273610948686),(1089,1053905541636317214),(1091,1117025214578606256),(1092,544971293066715168),(1093,842274297670213779),(1094,132505715417264),(1095,131957100232815),(1096,1139543212648243401),(1097,128654538301536),(1098,15772238013),(1099,563016481593032760),(1100,544983387358937113),(1101,562985691307573277),(1102,436896997308817433),(1103,544999332425170969),(1104,517946946456313882),(1105,4612194984015730008106),(1106,139100771532939),(1107,9039454098500715241527),(1108,103366642786347),(1109,4612235516961729503261),(1110,9335142502711602667702),(1111,12550815898),(1113,9150454358654328242328),(1114,74961997863636549617221718),(1115,1135043453391888414),(1116,450657327719942575878616506399),(1118,797197610338533390),(1119,133049296576598),(1120,132504641470601),(1121,97311141625888),(1122,15571148995),(1123,103908211359776),(1124,102816283861146),(1125,91812979466262),(1126,97311141593120),(1128,9150422825756194070571),(1129,1139547602371862558),(1130,544999332425162777),(1131,6272586602632224104499),(1132,1085497266260017296),(1133,129207784038539),(1134,544971292731113504),(1135,1139543212648317098),(1136,292766415130460189),(1137,76472675203001665288863776),(1138,1139544862318485724),(1139,864757652734271518),(1140,1116999922856960055),(1141,4058747597217511890958),(1142,252231819058208793),(1143,544965794837291033),(1144,12685009038),(1145,134706416476306),(1146,2821383219759819768931577827767939598983225376),(1147,1085497268072218825),(1148,103908211294240),(1149,1080943081916399648),(1150,2312442309423725647719788750356546),(1151,134698295296056),(1152,1135040155125456974),(1153,128101225529400),(1154,1139544860908855483),(1155,1080959577744744497),(1156,15704383535),(1157,307039356319732912169673048092),(1158,37783101322572608253067281),(1159,7084252354570109820987),(1160,9298280542512233455817),(1161,100615380688935),(1162,9298280542513307254996),(1163,11053721301618895172324514538200625244588640305181),(1164,1139446443141357598),(1166,436899746758762513),(1167,508950193568473105),(1168,684627416971264024),(1169,1094477526070509718),(1170,4169459582458442948622),(1171,43525498965730549813264398),(1172,1094477526070542490),(1173,106115422830746),(1176,9335137998014409965762),(1177,1139547611231781084),(1178,463901001544753174),(1179,1035875196986581031),(1180,1000285777286411089550051131417),(1181,508960090112655377),(1182,133605831123122),(1184,436899747228549145),(1185,139104395854000),(1186,562985691508981786),(1187,16980541660),(1188,121502545149984),(1189,1094498968359362743),(1190,9150422813659485626426),(1192,1099011915513651410),(1193,508960089509019662),(1194,1121528813870252208),(1195,869298094524833945),(1196,5030312433713996830000037627289631),(1197,72845455022300008735309849),(1198,8892375597952794116272),(1199,436897547668422673),(1200,4464621029226963206169),(1201,436896997308620825),(1202,8187928623),(1203,139103993348301),(1204,9335174031210079281335),(1205,9335137998564434133168),(1206,508966138500882511),(1207,129207784259723),(1208,563003285641101341),(1209,139104395591710),(1210,396364600662482969),(1211,9003105598132191682582),(1212,4058720588815631785998),(1213,102815746965565),(1214,869297544769020057),(1215,396364600662482975),(1216,4464621031976145264719),(1217,846779546028187787),(1219,544988886527975456),(1220,1049399193229869126),(1221,8188125263),(1222,1139516820946133145),(1224,601709890642780653209114591366),(1225,1058456975657287850),(1226,121502545084448),(1227,12706380414183890090710162587131164877438248783101772559548430),(1228,8389509179),(1229,436884902009831449),(1230,114905475416096),(1231,292766964886265885),(1232,436899747295928345),(1233,6493974576207536177288),(1234,1121530462130856089),(1235,463901001410535438),(1236,128651250065504),(1237,4169459615997507526704),(1238,119303521927200),(1239,1035929081647349934),(1240,396364600662286361),(1241,106114683740217),(1242,1121528812595069073),(1243,463919145969926223),(1244,3800425643785434095647),(1245,103366643826845),(1246,1121502421899804825),(1247,1094490721619607746),(1248,41209962552544999675730553311492046879),(1249,8523413676186859257991),(1250,1044962122311205058),(1251,136355549880529),(1252,1121530463808970968),(1253,436897547735523357),(1254,436899747295649821),(1255,9335174031210750476482),(1256,9298280542513844240568),(1257,436884902009765919),(1258,37783470306983232045293617),(1259,4058752127208774099023),(1260,1085497266327126161),(1261,7301964596778011540718563023716422),(1262,4058644027621966602257),(1263,9298280542513911234761),(1264,4058644027621698166801),(1265,391843957598208031),(1266,563016481593196636),(1267,4169428084752130891850),(1268,133605830877331),(1269,468430992672743503),(1270,139104530301141),(1271,869297544366366874),(1272,623997043955390235263103795302),(1273,3578961117263935299601),(1274,1121528814205984976),(1275,544971293066526745),(1276,292764215570333721),(1277,101167352135815),(1278,1121530462130938039),(1279,116560246309013),(1280,1085489020191482032),(1281,562985691509030944),(1282,396364601467789343),(1283,123616834470152191827386402),(1284,131957100232826),(1285,8188158031),(1286,132506654998729),(1287,1139516821147631786),(1288,8389509227),(1289,9187573055923462799573),(1290,106114684551325),(1291,544988885588344857),(1292,9298276039462093471922),(1293,1040432681274515591),(1294,562985690770702365),(1295,8892393607393635139616),(1296,127006881423399),(1297,8597223194669492920498),(1298,9335169524304802873450),(1299,1090000315057922230),(1300,914291202865094670),(1301,1139540462862344379),(1302,7382851643),(1303,396364601467592729),(1304,132506923434160),(1305,76473745560069287322239122),(1306,544983389170819097),(1307,71032730339644719739035662),(1308,15772434634),(1309,7158129430352400441490),(1310,8188207183),(1311,1121502422705299632),(1312,13318846477486608433158),(1313,1094503914618151051),(1314,1121529913046376658),(1315,7718420587),(1316,139103993299131),(1317,9187577545768053375008),(1318,7718420539),(1319,12953518240),(1320,106115422879904),(1321,132504104689824),(1322,833234654902616093),(1323,129758144315567),(1324,132505111371936),(1325,9187564043226314244290),(1326,132506923630768),(1327,103366643630131),(1328,66498742345056558871937164),(1329,15772180667),(1330,129205234262170),(1331,436899747295928349),(1332,108807788399861599707005000),(1333,129205569806490),(1334,1094477525197996179),(1335,1139516820409286813),(1336,1085494518957547718),(1337,1085473625686147217),(1338,132506990485703),(1339,132506990485680),(1340,1085495067505336465),(1341,1139541005302095902),(1342,1094504467595583690),(1343,495447091603677254),(1344,132506990739645),(1345,1094477526137757862),(1347,1094504467595583677),(1348,127008761258150),(1349,4464621025927757037585),(1350,4169401058206027079705),(1351,75264524642109967362801817),(1352,10201538649),(1353,4538426026516776935446),(1354,9335137998015349522633),(1355,133606435250378),(1356,139104127246514),(1357,1040455772226904199),(1358,121509458231453),(1359,1085473625417711761),(1360,9335137998013805895825),(1361,1044962122311057582),(1362,73146875099735434166681735),(1363,119303521828896),(1364,5111781285533126672207310146101280),(1365,9187564032779745771696),(1366,16980467869),(1367,1044962122311344322),(1368,1121515617918664857),(1369,1121523865061171353),(1370,626472924365939310156783034400),(1371,139103993299146),(1372,76473745627646921299943606),(1373,616549754321222710797277724719),(1374,1089974476467519658),(1375,1080916691489529903),(1376,139104060407965),(1377,139103993299101),(1379,139102986543292),(1380,101167351095335),(1381,132506990280785),(1382,1094503914685292727),(1383,837757502158413910),(1384,9335174027911947329752),(1386,76473745668182069678317762),(1387,139104933011676),(1388,1094478076094898330),(1389,76473745668185918036304066),(1390,76473745654662473696542925),(1391,139104597016753),(1392,106115490054193),(1393,138554908754137),(1394,1022377595532795942),(1395,133049162055739),(1396,88517196349528),(1397,128655075172406),(1398,846779546028163211),(1399,770176012641493006),(1400,55011880739619910470516768),(1401,436896997979717657),(1402,68727060684859),(1403,56826413405872348616581134),(1404,68724778819631),(1405,1058448728716075162),(1406,1094503917571096746),(1407,4612194984014454849553),(1408,837769594638655542),(1410,873801142450143366),(1411,508942496047685664),(1412,5839020054),(1413,76171181775474298347446304),(1414,292766414929133593),(1415,122105197422654854925770786),(1416,16980074653),(1417,76169411005169252497326112),(1418,139100771664029),(1419,133605831155925),(1420,792729752825897095),(1421,1121528814138876080),(1422,1085463728873414798),(1423,1058449279075868826),(1424,133056813621419),(1425,1094503917571219669),(1426,132502896590990),(1427,11745411214),(1428,1085463728604979342),(1429,1094478076094660755),(1430,93547158510479405826219676414269199409744375747706911),(1431,8966176092743431454914),(1432,73450582312183234219262006),(1433,103366643761299),(1434,139104395854013),(1435,824257146489102432),(1436,702614870398582801),(1437,16644243545),(1438,752161614132011022),(1439,8523413684425008275478),(1440,1117025214578606255),(1441,114912589840528),(1442,873796744135131270),(1443,8966135548799832473746),(1444,517972787932479526),(1445,4612194960923368357905),(1446,1040432681274695830),(1447,6567734513308464062525),(1448,91812912316438),(1449,132506721845419),(1450,8523413684433464967302),(1451,292766414593564689),(1452,6272586602631016144947),(1453,139103052611612),(1454,74960485185533728843497504),(1455,74961886858860704635150350),(1457,132506923163790),(1458,75263602093174969877758000),(1459,4169256924873861890073),(1460,132504104689848),(1461,4501487472134567903279),(1462,127008760782983),(1463,292766964282294289),(1464,1121528814205796553),(1465,9335174031210683580598),(1466,4169459600052776591377),(1467,9664061455),(1468,4169459600052776476686),(1469,508963937799503889),(1470,76473745663655377353769117),(1471,702630267789516861),(1472,563003285641371677),(1473,129207784595643),(1474,1099011915513610422),(1475,102265051004955),(1476,1080966175620202523),(1477,9297861628023703978016),(1478,132506923581610),(1479,72544035183615294120214542),(1481,1058470169796755610),(1482,105557411618831),(1483,8929021365024385925136),(1484,33550089836773760525639706),(1485,7158183480145401471146),(1486,873801694353686703),(1487,1139547061408850107),(1488,1139547061408858300),(1489,8892204438074390962322),(1490,824256600088977543),(1491,1135043461848514738),(1492,7158178970498392998043),(1493,436899746691678225),(1494,4612122911024099860497),(1495,127008760971398),(1496,1094503917571063974),(1497,1035933472713662528),(1498,1094503917638443174),(1499,127008760971335),(1500,4464548962835624099857),(1501,8929070911221921038482),(1502,1139543759182545066),(1503,1139547061341700271),(1504,139103993348283),(1505,139103993348271),(1506,102816082509966),(1507,1139543212648366256),(1509,846779544618786955),(1510,1139547611231781052),(1511,33249260505578484384784401),(1512,8486321976872633163830),(1513,1058470170803527855),(1514,702630267856855070),(1515,1040455770549117063),(1516,96768768532615),(1517,1058472918307438767),(1518,7158165463547868733606),(1519,1139540461520175292),(1520,9335137998562622144688),(1521,94016633790494),(1522,132506923581615),(1523,508963937866612783),(1524,15906234534),(1525,134705611301043),(1526,1139516821147680944),(1527,9335174030111037694146),(1528,1139544862318485692),(1529,436899747228819481),(1530,1085484072456175761),(1531,460560846816654933672830820384),(1532,83569393999950),(1533,1090003066923384942),(1534,1053925882802675799),(1535,1089954680358510679),(1536,139101174431920),(1537,139101174431919),(1538,96768768655499),(1539,1089973376754573478),(1540,106115221422237),(1541,106115154288793),(1542,129208119345182),(1543,129200267509790),(1544,4169459615996366561297),(1545,127555698098265),(1546,58639839069350577686372486),(1547,4501298320399858393117),(1548,4612235490020875821085),(1549,8188157999),(1550,436884902009765917),(1551,9335137998562622046379),(1552,977396031527518352),(1553,9150454358104572559512),(1554,1134992876326101023),(1555,4612235521359776063517),(1556,9150454358654328373400),(1557,702640713217220636),(1558,130303940485286),(1559,79171347423262),(1560,601696894284350887331099623488),(1561,1135033558256771143),(1562,139104596238397),(1563,101167351849095),(1564,5111642625971713490721906235015210),(1565,7158129430351393734795),(1566,1117024664487215270),(1567,1094504467595583665),(1569,1121530463808970936),(1570,79172421288017),(1571,73148720008334385469538471),(1572,129758144053387),(1573,1135040155125456982),(1574,69822771817652971018846264),(1575,1089976670322778176),(1576,103366643802259),(1577,128651115544635),(1578,9334899264346762444856),(1579,129204428857510),(1580,878304191180750906),(1581,1085486821436424344),(1582,846779546229465235),(1583,4058558448232185585678),(1584,1139547061408899260),(1585,1139544862049665211),(1586,106115422945455),(1587,1089950282312196177),(1588,103366643802266),(1589,9150404784419448447030),(1590,8670843516337842946223),(1591,4612194978516896579613),(1592,106115422945440),(1593,9039963059142195110027),(1594,102816283967627),(1596,139104597418171),(1597,34156213174251581658898479),(1598,16107036779),(1599,869298093920854161),(1600,1094477526137757831),(1601,1116976276981907488),(1602,139104060145819),(1603,129758144053403),(1604,1049400840886288401),(1605,9335169523210190807223),(1606,74959156848829684705919004),(1607,102815746203699),(1609,139103993028762),(1610,869292045667369112),(1612,9298262511619103187123),(1613,102816284008587),(1614,824254950485901447),(1615,132502896591014),(1616,103915594236043),(1617,842270998262898835),(1618,842274297670353043),(1619,1139547061408465073),(1620,129207784317098),(1621,4612231017210057261081),(1622,1040432681274720431),(1623,68725718106141),(1624,41208988808688423078261818135213768735),(1625,56630687883294),(1626,544988887400505376),(1627,127001982623774),(1629,1135044011537268920),(1630,544971293066698784),(1631,386270540115420516422521192479),(1632,4058499894839288782865),(1633,1139547611231748280),(1634,8892285521561394888849),(1635,3800466176182080233497),(1636,1139544861982597307),(1637,1139543209896444061),(1638,139104932995265),(1639,9187582063123052830896),(1640,128655343706227),(1641,100065758928919),(1642,517946396499173398),(1643,102264782405655),(1644,9150620988537844391975),(1646,864770299735277615),(1647,4058639521273291857951),(1648,3800421135787424604191),(1649,391843957598109727),(1650,770176012641493030),(1651,4464575984431777832985),(1652,292766964819157017),(1653,355810761995763743),(1654,8188125231),(1655,129207784399002),(1656,6442901527),(1657,5132063706622754324186389594112106),(1658,4612230989720387510304),(1659,9297510329658636632096),(1660,8744747586220979339412),(1661,869298093920878737),(1662,56826413437437686773571754),(1663,138555110088899),(1664,1099011913835569335),(1665,106115489857681),(1666,463918595744325646),(1667,106114617417881),(1668,1139547611231649980),(1669,130307631538351),(1671,1116976276981809184),(1672,47282154250255),(1674,122408351372412926619615298),(1675,626472924403067052012930138306),(1676,4612240027708987777080),(1678,1139539910891790493),(1679,133056611369071),(1680,8744630492082187133098),(1681,4612240012313207701536),(1682,123315045737123898500644930),(1683,837770698042949747),(1685,6457126128998823690272),(1687,8188207211),(1688,76171476923422911161360416),(1689,129205234262155),(1690,65288783485255803557019783),(1691,1058442681200525451),(1692,702630267856855126),(1693,18611402986109135305767190305970864145),(1694,129204428857486),(1695,4612194960923368480800),(1696,7584178235),(1697,562985691509096480),(1698,126452226506811),(1699,4612122903329330561055),(1700,1121528813869990059),(1701,41209232197606690024539706215490789423),(1703,129758144340138),(1704,132506923409578),(1706,562982392370028573),(1707,116010960470195),(1708,508960090381533216),(1709,133056611442766),(1710,134156727853234),(1711,9335174030111171993776),(1712,126451287154774),(1713,97318524026966),(1714,9187564032778806100113),(1715,16980467899),(1716,1121523315305423032),(1717,73148645671878798682554400),(1718,544965794837422121),(1719,138550948839510),(1720,47282154364943),(1721,5050921701201273946418165000290474),(1722,4243021385370123362333),(1723,4612203964823819771933),(1724,562982942729912346),(1725,121508652867762),(1726,13724936101522781741108),(1727,53332085841953),(1728,5111783761411987645258557592821792),(1730,9335174031210683621558),(1731,1139547611231781042),(1732,76473524293741833975365777),(1733,16980074674),(1736,11677941839),(1737,4464404830053214715921),(1738,1116958680366063631),(1739,139104126623791),(1741,828762948562706567),(1742,9297807599672186568736),(1744,1080943081916432416),(1745,3793266213132243371093645267951647),(1746,9335137998562622144683),(1747,12550750365),(1748,139104395739323),(1749,139104395952315),(1750,129206375235754),(1751,5111781290973735681423846830432288),(1752,55012581810496695578968118),(1755,9150404794861318774800),(1757,4612231007314452414493),(1758,9334989346784066486350),(1759,96218677125262),(1760,102816082436235),(1761,1089956880120135708),(1764,15906332826),(1765,8389484591),(1767,941305654340493343),(1768,76171477085573392427122720),(1769,8854941606371364626482),(1771,1000285777286411092848720338978),(1772,851246854389030944),(1776,133056611459195),(1777,72542633213047995821056064),(1778,72544182730539139542409248),(1779,33249260510082084012220463),(1780,16308363294),(1781,18278649707292284450163554110883053599),(1782,105564794208320),(1784,4464575989931483717654),(1785,9335173977326291107887),(1789,806192165813674015),(1791,102814874550411),(1792,5050622077998697187681225282945054),(1794,136905372786877),(1796,1139543209896534161),(1797,133603213631642),(1798,616563962704912443743230885952),(1799,15772262587),(1802,123314123386407213708361757),(1803,33550089841283958229434394),(1807,343046001850653620284593270209136160006176),(1808,138542424907806),(1810,2821383219094434925576745009404429659546058783),(1814,138545847713851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3405f803901f9 0x1f9a07ecab10a2e 0x2fc69a43078162 0x9fc558851701fa) (w 0x3ec1c08aa681fb 0x220406c80330652 0x444086840d082e 0xc2602f873104fe)) (q (w 0x52c01e8d3f0ebd 0x2fc09543298e06 0x145c1944367885a 0xca21e5c73104fe) (w 0x10c409781cf1aca 0x17c18483670796 0x1d9403d87310296 0x1ee045802b00ca))) (q (q (w 0xd0c4d7825501f5 0x15942a18311063a 0xc2613f8ab10ace 0xca61678437158d) (w 0xca41848b7d180d 0x1cc41e5c27f059e 0x22c015806500f6 0x434343801280f7)) (q (w 0x3ea210c14b0222 0xc44009834301b2 0x4b409780bf00b6 0x368420d812d017a) (w 0x1ebc4e982ab0842 0x52c55880fd0ace 0xf403984e704fe 0x2144cc862281f7)))) (q (q (q (w 0x1cc273842103f2 0x27cc2f18622810b 0x3f601e84e70556 0x2142188063025d) (w 0x18e07e803d01f6 0x205c40882b113e5 0x2c00780110ce2 0x24a031c03d00c6)) (q (w 0x4c0fa8033186e 0x17c088810d0842 0x1c3c3f78798810b 0x12d4097841b0b6a) (w 0x73c61b807f009a 0x2540fa81d3038e 0xc4401a833d013a 0x1cc13f814b0a2e))) (q (q (w 0x49a07dc05f007a 0xaac0e78b071aca 0xd9c07d8431025e 0x139c13f814b010a) (w 0x21602f803d00e6 0x4440b89991021 0xf4273800b001e 0x3ec042806281f7)) (q (w 0x205c516861480c7 0x3c00882fb1472 0x18c1e582ff0016 0x194045807b09ce) (w 0x18e015801b007a 0x52c01e8e1f02ed 0x2e643fa407b8036 0x2e1c37488b90ce6))))) (q (q (q (q (w 0x2dba042c14b0e06 0x38943348621055e 0x20da045c4e70296 0x1aac33482af132e) (w 0x23d404587f50dde 0x1ec04284e700e6 0x6c0a5803d01be 0x1ee031854d0056)) (q (w 0x1c54311811f0cd5 0x22e2128118810b 0x21c44f986190c7a 0x2160a5803d010a) (w 0x52c3818d811c59 0x171429f8c0681fb 0x35941fe85670aca 0x1c3c0fa811984fe))) (q (q (w 0x19ac15c8b0713a6 0x3ec01e814b0e2a 0x15b408c87a4823f 0x1b142d18b0703ea) (w 0x139c07d811f10e2 0x52c01e808501fa 0x2fdc381408584fe 0x19aa07dc14b09ce)) (q (w 0x1ab43848623019a 0x2ddc07d82430296 0x273c0ca8c0681fb 0x9fc2678a770062) (w 0x3c00880f08233 0x21c0fa89070232 0x37c5bb80fb01fa 0x90c2a6814b007a)))) (q (q (q (w 0x3f62738df281e3 0x1c3c08c800f18b1 0x1cc41b81f503f6 0x1ab438487030cd6) (w 0x90c2a6814b01be 0x47e01e80f101fa 0x49e0fd814b1569 0xbfc17d8a390e85)) (q (w 0x15cc093811902ef 0x21c0fa85a30ae2 0x21407880fd023e 0x18c03d827f0202) (w 0xac0a5803d00ca 0x52c2d486e080c7 0x139c4ac86e880f7 0x1eac46e86fa810b))) (q (q (w 0x2c4a043c14b1406 0x15b43d58765051a 0x216042814b0b46 0x1be437d854f0dd1) (w 0x21437786ab0dca 0xf403d808703ee 0x2422042c01b0296 0x23743b140879586)) (q (w 0x3f60a5896501e3 0x3c40a5828d05b5 0x33ca078c14b01fa 0x9a426b40fd8e9e) (w 0x168c2b8857301fa 0x35407881f503f6 0x1672078c14b1962 0x1bcc37a84c111f2)))))) (q (q (q (q (q (w 0x52c2d18573081e 0x362437941199062 0x25942b885730dee 0x7ec0fc86f50c42) (w 0x1ba406e811903ea 0x1ec219808701e2 0x216042801b007a 0x32fc65881f90c41)) (q (w 0x270403d88b909ce 0x6c0a5803d010a 0x284289829480f7 0x15642a983df05aa) (w 0x2161f685a108b6 0x1e72043c14b1c2d 0xebc03740a191a2 0x110c62f83950732))) (q (q (w 0xf8206ec14b07be 0x34c0428481062e 0x2c3c2d985ab0bfa 0x7dc1f684e509b6) (w 0x4240838cbd03be 0x52c1588d47010e 0x2d6c2ce40858486 0x3ea043c2ab055e)) (q (w 0x274c0fa8be1059e 0x2143b28d97010e 0x1acc3ac87310ec6 0x139c04087030e5e) (w 0x10fa042c01b007a 0x52c4e989650afe 0xfb44ea896481a7 0x261c1f680d3165a)))) (q (q (q (w 0x133c38740d38296 0x1f1420d838f0b3a 0x1c540a582ab087e 0x1c2406983ed13a6) (w 0x155a078c6ad0dfe 0x245c16a82bb0482 0x1c2437f86ad0296 0x154a07dc1f707da)) (q (w 0x141c2ed8477078e 0x10fc3e283810706 0x261c1f68271161e 0x41e16c81f50296) (w 0x3c40fd870f01f6 0x1c24381871301a6 0x34e0a586ad0dfe 0xb740cd82ad0891))) (q (q (w 0x37c0a58ceb05b6 0x3c601e87630486 0x25942b8857301f9 0x7ec0fa8af90f56) (w 0x3c401e81f90c76 0x3c601e80d30ec6 0x15cc3af84c10eb9 0x1bc06785a301ba)) (q (w 0x317c3ac86b30e5e 0x21c16e827502f2 0x1acc1f6814b055a 0x1efc3ad406f8eb2) (w 0x33dc03782da810f 0xb6a037c14b007a 0xf4037807318be 0x17e46de406f8296))))) (q (q (q (q (w 0x15c42b987610eba 0x18ac4cc87650b46 0x7ec0fa87310ebe 0x35f421f40dd83f2) (w 0x181c2d185710aae 0xfb4360878d0b6e 0xab415882d518aa 0xfb40a582ab1a96)) (q (w 0x41c3d240fb83ee 0x52c360878d0ea2 0xc6453440fd83f6 0x10a41df83c707ba) (w 0x1f1421f83831c2a 0x16cc2d785f10bfa 0x7ec1f68271161e 0xb640a5898703ee))) (q (q (w 0x362435e41078296 0x1ac430e86b90d76 0x1d143ec87408213 0x1e1c3ec87848233) (w 0x3f40848119020e 0x25942b885730ada 0x7ec0fc80dd01f6 0x3c41f6806f03ea)) (q (w 0x18c03d808501a6 0x52c01e802b0036 0x91c45481e88057 0x1be6eb82d880c7) (w 0x1ee0158d910ead 0x354124821b15ed 0x211c4fd8012810b 0xc42d88b2081a7)))) (q (q (q (w 0x6043bc848708e2 0x7ec126877d02f6 0x1e0416d825f03ea 0x3541708deb13c6) (w 0x3760d4821b0b42 0x3c659b8b110f05 0xa9415380dd0dda 0x44c3ab8767007a)) (q (w 0x376015807b0586 0x4540d48d091775 0x3ee3ea81e5081a 0x1df407ec4cf17c1) (w 0x1ce407d81f503f6 0x18bc704877c81f7 0x1e044198d930fba 0x1bb439c803d01f6))) (q (q (w 0x1eec66e40fb8056 0x1e0c2b4856b0572 0x168437680fb1ba2 0xac33b803d00e6) (w 0xf5c066862e81f7 0x1adc3bb80df0a9a 0x19dc15c87830486 0x37e08b88a4819b)) (q (w 0x97c4458101102a 0x41e3be81fb05ba 0x2e842b784c10ef5 0x41c29d82290efe) (w 0x168415c8783019a 0x70c3bd40cd8cee 0x45c3bf82a70ade 0x40406988150452))))))) (q (q (q (q (q (q (w 0x33409a87391116 0x1cc015806501f6 0x15ac3dd40cd807a 0x1e0a07dc5a10ad2) (w 0x20cc07d8107858a 0x1bb45b7862f05b2 0x2cdc08340fb8556 0x40440a81171b46)) (q (w 0x168401e827f1116 0x15ac4c9877a820f 0x1e0c20b829d053e 0x41c3c082c5084e) (w 0x37433b80cd01f6 0x1d9c01e80650eae 0x1dea066c07b0056 0x1e0a06ec56b0372))) (q (q (w 0x44c15380dd0baa 0x374419824881bb 0x44c03282a50436 0x1bb406a82c30dda) (w 0x33409e86770ece 0x232206ec02b00f6 0x19dc08980dd01e2 0xac03d80cd027a)) (q (w 0xa5456481e8819b 0x7942608abe81bb 0xabc33b84330b3a 0x1dec2d082ab051e) (w 0x1cc2b687830ae6 0x362431740f18eae 0x7d40fd81f90efa 0x3c416d40fb8e72)))) (q (q (q (w 0x1dfc2b6878301f6 0x3c62b9877b0ae2 0x3c409e8aad0ced 0x15cc2b6877b0f06) (w 0xf4066870700f6 0x32642b2402b8056 0x3360aa8a1c80f7 0xa9a078caaf151d)) (q (w 0x334331811319ca 0x604353869509ce 0x1a9c2668cb70d3a 0xac344868d0d16) (w 0x103408a8a3281f7 0x14f463c8bcc820f 0x198c0aa82dc8213 0x4663528b1104d2))) (q (q (w 0x42408fc56f0d45 0x324c08c869f099a 0xac3448119020e 0x1862083c02b0d16) (w 0x1a32084c15502ba 0x3ee01580fb020e 0x1332083cdcb0d3d 0x222c34980d310de)) (q (w 0x41c35340d384fe 0x41c0898a64820f 0x1a941f68b810cc6 0x34e06986970d4e) (w 0x1a8a08cc2290a75 0x1a7c2708119148e 0x40469985f68233 0x14e13f888b00a6))))) (q (q (q (q (w 0x13043508c7b0d29 0x2b345d084b914f6 0x1a24069811900a6 0x1742029c0650056) (w 0x1a32069c4550322 0x14e01580fb00a6 0x1a840fa8973020d 0x3b434440fb83f6)) (q (w 0x11dc13c41018056 0x1a740c0831908ce 0xa9a08cc695005e 0x49e5f184c5190e) (w 0x168a0efc4c313b1 0xac3538101024e 0x9062bc8556824f 0x7ec350812701f5))) (q (q (w 0x2f7a093c02b0d12 0x49c06884c10742 0x1a4c350861b01f6 0x7e40fd81f50d1a) (w 0x14e015868900a6 0x3ee3d2856b0f31 0x9a4093c3ed0ab1 0xa3626d8a10848f)) (q (w 0x334156c2c30cc5 0xe4468240cd8d4e 0xc5e30d8b7705c3 0x1a8a066c02b0199) (w 0x4042d185690232 0x186c34b868b0d4e 0x7ec350810703f2 0x1a34066802b0d12)))) (q (q (q (w 0x1d7a066c0530056 0x1d8a080c75d0976 0x198a083c6e904d2 0xac16382ab183a) (w 0x1a3401586891232 0x33606680530056 0x38044378cb7135d 0xb0c3318bd502aa)) (q (w 0x33413f86a70556 0x336015868900a6 0xfb43538b810559 0xac06686970d4a) (w 0x1a3402982c500a6 0x91435140538056 0x28b42d1869f0ae2 0x9a462a40cd91a6))) (q (q (w 0x2f8208cc68b07da 0x46400d42458982 0x238208cc6a50516 0x9a408c866302aa) (w 0x1a2c71080cd0d4a 0x336029802b0d12 0x14c0158e210d11 0xab634983ca8233)) (q (w 0x2c1c5e684c10d41 0x28b42b8869f0d46 0x198c0aa82af0b46 0x88a156c28b055a) (w 0x299c3314223871e 0x13042ce841b0866 0x1a541f682230d42 0x1a7c351802f0d3a)))))) (q (q (q (q (q (w 0x7ec12286a08687 0x15c434f834303ea 0xab435285a30ae6 0xac344869301da) (w 0x14c145801b00ca 0x4aa066c119019a 0x11146f3424583aa 0xbc5b9869d055b)) (q (w 0x15c434f86950d46 0x3b434585a30ae6 0x464029828b0036 0x1a8a1a1c02b0d12) (w 0x15cc2b8869f01d2 0x1a4c1a1827f0b46 0x1a24029811901da 0x73c4b940e98056))) (q (q (w 0x1a7434a82230d42 0xbe34f86a3005e 0x7e43508d890c35 0x1a8c01781f503f6) (w 0x168c2b985710d3e 0x1a4c07680e90d4a 0x334029802b0d12 0x724258402f8232)) (q (w 0x14946ab852680a7 0xbfc17d8a38819b 0x3b624380f081d3 0x1a62078c1d70961) (w 0x11ea015c02b005e 0x2ae2017c53d1c0a 0x33b43634119858a 0xd0e2d388508447)))) (q (q (q (w 0xd0c39583ed07c1 0x1c7438d80d51766 0x15ac2b7872d0e52 0x1a3c39284550446) (w 0x88e36387230302 0x1bf21a1cced0e45 0x2dcc39485711782 0xf841f6872b055a)) (q (w 0x139438f871b1766 0x1b8c34780d50e46 0x24d21d0c71d0686 0xab429643af81aa) (w 0xf8c1d583af0436 0x1c7438d80d51766 0xe8439685690e52 0x1a3c38f82230686))) (q (q (w 0x1b8c39186c709ca 0x85c31242238056 0xab61c083910a0a 0x25b21d0c7191b51) (w 0x126c18981e91442 0xe3c4a9837d0942 0x15cc37e83a10e4e 0x1384111871f1bda)) (q (w 0x1b1c5ca871b0e4a 0x22f404d43a18056 0x11d45b6802102f6 0xe041c8862516aa) (w 0x306c36340218626 0x12040518d6c875f 0x8fc2f485fd0766 0xeba1e3c3030b72))))) (q (q (q (q (w 0xdea1e5c56b0056 0x86363837f0042 0xf5e1a3841b0831 0x1cb2210c37b087a) (w 0xac39283a10796 0xf2e2d382a28743 0x1cb2213caaf10b9 0x15c42b486fd1782)) (q (w 0xc4470786fc8853 0x2e14396853f0ada 0x37b421487291b0a 0x88c38c84270916) (w 0x37b2214c02b0742 0x464396442d8056 0x10b42b885690dfa 0x88c214844d0e52))) (q (q (w 0x154a08cc02b0742 0x14341c0838f0526 0xfb409f83df0886 0x2c4438e866d01aa) (w 0xa4e39585710dfa 0x13040298c3f17c1 0xd5c1bc4429889a 0x10f418a813f077e)) (q (w 0xf7c1f080210886 0x1c842148727071e 0x15dc43b87190e2e 0x1c741f680d5089a) (w 0x1b1c5ca82930e52 0x37b4371868f0e36 0x1082149c71f0e56 0xdcc29684b70542)))) (q (q (q (w 0xf8401083ab068e 0x8638e844d07be 0x8218ac17b176d 0x1bf438e80d507da) (w 0x1cb42b4856d0e52 0x4643958ded0526 0x19438d8877172a 0x1a3c37186c70e3e)) (q (w 0x861d082230056 0x60c0cf8a410909 0x2d24231834b0712 0xc646708d050762) (w 0x13a438e84e5088e 0x153438f87170d5e 0x1b1c38d8b950d1e 0x341438e41198056))) (q (q (w 0x464393838f033f 0x1c6c363871f172a 0xd0c36341198056 0x1bf44b4872c8447) (w 0x1ca411185730ad6 0x1c9439180210232 0x174a08cc02b08aa 0xd241c48183075a)) (q (w 0xec45a483dd0696 0xc641f68ce11a0a 0x1c843478b950e3a 0x1c6c36387170d5e) (w 0x252c20a88608307 0x15cc2b586fd0e5a 0x1c7c0c1872919da 0x464395802108aa)))))))) (q (q (q (q (q (q (q (w 0xac39186c70e4a 0xe3c36987268233 0x2f3c68286250702 0x60e39186c709ca) (w 0x14c111c40b0b39 0x60c38f4293895e 0x1b1c08c8b950e36 0x466015871d0056)) (q (w 0x313a0c1c13f0cd9 0x378a1a1c72510ee 0x273c01784770972 0xbe38c871f1986) (w 0x25741a4c1f519d5 0x159c239853f02f6 0x1c6436384871886 0x1c6c010827f0232))) (q (q (w 0x128a1a5c02b0d1e 0x1c6c38c842708ee 0x45c0db82a886e7 0x1bf4114888b1026) (w 0x1c9c1b9844500fa 0xd0c017872d0696 0xc74363871f0642 0x8408c827f1436)) (q (w 0xbe01587250e36 0x95c5a28351156d 0x20bc13f8a1b04b6 0x2ada03ec719063a) (w 0x20bc03e8309069e 0x28da03ec31d0e32 0x3b4213872708ee 0x1ca2076c71b0e32)))) (q (q (q (w 0xc26396887710e6 0x3b21a1cb831295 0x2e5403e8309089a 0xac01786c70e3e) (w 0xbe010811900ca 0x19639284e1189d 0x15cc37e82291b15 0x138401080650b46)) (q (w 0x19601586c70e4a 0xe3c39384cf0559 0x1cb42b583ae80fb 0x196015872500ca) (w 0x15a437e8b9f0e59 0x1ca4032842d0ae2 0x1bf2017c02b005e 0x8ac00940ed8ae2))) (q (q (w 0x11342648292855b 0x15b41a186fc8613 0xac21683090e5a 0x464017844d0042) (w 0x43c409402180ca 0x1c442b9879a8057 0x71c55e402f99a2 0x208401782c117da)) (q (w 0xc5c34e40658042 0x15bc3b641198d2e 0xbc2d143098ee2 0x2e821a5c9090687) (w 0x31821b9c2c1115a 0xdcc1a543798596 0xf401080650502 0xd2e2b7879e80cb))))) (q (q (q (q (w 0xdce03288210ad2 0xdcc3cd8a110f51 0x196032803d1212 0xdce3bd8a470efd) (w 0xba21d0c53d0199 0x2f3c31a43af8596 0x2f3c31143b18f1e 0xec61d885730e16)) (q (w 0x108638185730eb9 0xec62d180710762 0x109e484885f02ca 0x10a60b08433103d) (w 0x19f41c783ed1395 0x10b63cc879d0d3e 0x1a3421bc0d51be1 0x15cc370870b0e26))) (q (q (w 0x1c42148421085a 0xe8401e84271042 0xe86010806508aa 0x109e38985730f39) (w 0xfb421382811081 0x15cc346442d87ca 0x52430c44498d3e 0xe742218459827e)) (q (w 0xb2c68144678892 0x10a442f846708e3 0xc9c1e34485885a 0x3545028b0907c2) (w 0x32341f48359083e 0x109c22d8443087e 0x59423384e9199a 0x10b42248485026e)))) (q (q (q (w 0x84410842900e2 0x15dc032850b007a 0x24aa1d0c3a108ba 0xbac40f81c7081a) (w 0xf446d543c78582 0x28aa1e8c215099e 0xfa607381d3081a 0x841d0842997da)) (q (w 0x278c49b8062885b 0x18c08c869480c7 0x14ec10d84431062 0xe745bb82c11212) (w 0x4664ca8a2a80c7 0x116e1608c631991 0x12e427a85550f45 0x147c55184770232))) (q (q (w 0x18c29d845b0a5e 0xe74216825f0502 0xf1c09b816507a2 0xb04032803d1212) (w 0xbaa031c0210742 0x8541e8811982ca 0x8544de43a18582 0x10b6527802087a3)) (q (w 0x1c42e78127084d 0xbac0eb850308ee 0xf44216825f042a 0x1c32093c03d0042) (w 0x24241d843d18ada 0xa0410a82e71c0a 0xf4010812702ca 0x116e69880708763)))))) (q (q (q (q (q (w 0x4dc0b081650762 0x49e0318021024e 0xec62b9856b0e29 0xa0417481cf1379) (w 0x8224dc021090b 0x103409944a39812 0x102409744af8252 0x2f41178a19082a)) (q (w 0xb7c0e884af017e 0x128e0108a150946 0x1bca257cc250d4d 0x25da261c6e10ae6) (w 0x130c06a83df0756 0x2084213844907da 0x11545a344cd84be 0xc8403f8473001a))) (q (q (w 0x26404e801d0326 0xc3418784950746 0x1c4266854b079a 0x109c1f684668327) (w 0x7540c943cd9042 0x1c41e682eb05da 0x1c425183cd0426 0x49c24d80650042)) (q (w 0x15f431e406580c6 0x2f9c27a844103fa 0x168c1ce890901f6 0x23ec1f28ab308ee) (w 0x5840b2845b1212 0x840938065026e 0x1db2032c063007a 0x64e3ba81279422)))) (q (q (q (w 0xa0463843cd802e 0x1164698819288cf 0x1a7c2b586a68327 0x44c2d18193092b) (w 0xaf410981c7054e 0x24240108a5108ce 0xf340318065007a 0xf4484806300ca)) (q (w 0x1c1c2b985ce80c7 0x196031877b007a 0x7d4109890d0c5d 0x294c3be82bd05d6) (w 0x242401083c70f06 0x18c3bd8757007a 0x12842e1419380ca 0x21412f81e506f6))) (q (q (w 0x1df462287ad0ece 0x1d5c48482c10742 0x1a6403286ed0ef6 0x64c0b28b7700c6) (w 0x1d9a042c03d0042 0x64c04283a1802e 0xeba031c06300ca 0x4843b6406584f6)) (q (w 0x1d743ce869f0c6a 0x18c13d8c00810b 0x48601082150042 0x17ea0c9c2cb0041) (w 0xe740c982e703a6 0x19409b81650242 0x196031802104f6 0x212090c165153d))))) (q (q (q (q (w 0x1c343cf867d0116 0x22e1d885ce810b 0x64e22c8b390c35 0x1e7c33e82b30109) (w 0x59452740858e1a 0xf1e010806304f6 0x3721e6c161149d 0x22c04240dd835a)) (q (w 0x18c13d8c0b0326 0xf403283c70042 0x85413d8046810b 0x22e042802100c6) (w 0x6b613d816518e1 0x1dd433a8c6f0ea9 0x2121e3c0170ede 0xba222cc021057a))) (q (q (w 0x6b40c98459078e 0x2144be808b00ca 0x196010806304f6 0x3741558ae10fdd) (w 0x18bc03680858ae6 0x6b61d082ec8117 0x5941558b7701b9 0x15cc13d82ed05ce)) (q (w 0x24243bd87070426 0x8413d87070116 0x242403187570ef6 0x6b2045c065007a) (w 0x293a06ec02117da 0x5a0d6c02104f6 0x3743b381ad07d2 0x18c13d80650116)))) (q (q (q (w 0x2eb438a40638042 0x1a8a032c6230cd6 0x724173408b8ae2 0x225206ec21501d6) (w 0x1c0a0d6c4c5056e 0x6b4173406580ca 0x5940318215056f 0x303a1d0c021085a)) (q (w 0x1a5434683170ae2 0xf1e6008020862f 0x110420d84c90b39 0xb8c0b2839d026e) (w 0xe841e3802100c6 0xd1c48f42e3885a 0x15b43b287a5112a 0x1c418b80650bc6))) (q (q (w 0x1fa427e43c78b46 0x110c4f0817d07da 0x2eac20f842319d6 0x1bec3b287a50d0a) (w 0x1941ce856d0bc6 0x7d42d18071062e 0xe8417183c705ce 0x5940b0813700c6)) (q (w 0x5f6010803d085a 0xb2c3b088a70b31 0x13041498445089a 0xd6c69d42e38e06) (w 0x1634220843f0786 0x1d9415984250b16 0x19cc315875b05c6 0x1c0c39787590dd2))))))) (q (q (q (q (q (q (w 0x139c26d84e50102 0x18c24b817d0b42 0x10b40b28161026e 0xada0bec021007a) (w 0xa5c0d581e703ea 0x1e0c2b682b30532 0x1cdc35b877701ba 0x139c33b87070dda)) (q (w 0x11dc27c40dd8eae 0x12d43bc84b908e6 0x6a40bd81810626 0x7940f389e1068e) (w 0x1df43d68c45123e 0x1a64273810501ba 0x1bb438386770c5e 0x5945bb817d0eae))) (q (q (w 0xf4031842d02c2 0x307c07540dd8042 0x130442f816505ca 0x32bc41c40e981d2) (w 0x1a9c33186a50d46 0x2e1c450876081d7 0x1cc1bd417d8dd2 0x6ac0be87028357)) (q (w 0xe041a3844d01d6 0x72444a8b8d110e 0xa0450a84c50da6 0x59410c82eb0556) (w 0x15c42b687a881d7 0x1c542b4871082fb 0x6b417541ab82fa 0x4dc6d78d6e83cf)))) (q (q (q (w 0xa0407581e702c2 0x18c06e80e9007a 0x5f403242b78042 0x29dc4438b4314fa) (w 0x58415b84c50a0a 0xa0407581e7026e 0x18c01e80dd01d2 0x3ae01082150042)) (q (w 0x21543398d770ec1 0x35ba0bec1c90592 0x4dc0b081651552 0x854262817d05d6) (w 0x1ba434a87650eb6 0x168427384e50e06 0xa04074803d01d6 0x3ae010806301ba))) (q (q (w 0xd1c2988a7d0efd 0xe0423b837b0aaa 0x13142828503110e 0x1e042738073042a) (w 0x3ac3c187570d32 0x97c01e806301d2 0x3a601080dd0502 0x24c1b180350745)) (q (w 0xc3450c40eb8132 0x11cc1d184510826 0x8bc04e89c706c6 0x24013801d0052) (w 0x14c075804d00fe 0xb2c0eb81d5112a 0x3a4031816505d6 0x3ae01080dd0502))))) (q (q (q (q (w 0x1eb462287bd17cd 0x15142268da10efa 0xa4c2ce85990836 0xb2c17581370992) (w 0xa04074803d00c6 0x5f6075802101ba 0x1e9431e891f0d4d 0x1940f3c56d0eca)) (q (w 0x19604081930b46 0x1c1c3be8af50f05 0xd1c03282938eae 0xade01e82c9112a) (w 0x4dc0b0845b0525 0x3ac0be82b705d6 0x37414080e900c6 0x2042d140eb8042))) (q (q (w 0x4ba149c03d02fb 0xb7c172840b082e 0x8406e85ed03a2 0x207a15bc06301d6) (w 0x15b414942df8816 0xb7c03287070f06 0x84c2f68347056e 0x37407480eb05ca)) (q (w 0x196010803d00c6 0x37615f816105d5 0x105c55e8afd110d 0xaf453581b9098a) (w 0x18c10a80470502 0x17b2074c0650042 0xaf41738a6b082e 0x194010806301d7)))) (q (q (q (w 0x1d9c4c0876a8527 0x5c3b787550ee6 0x2bf425a82eb0972 0x103420b8a490bda) (w 0xaf453581b9157a 0x8403182930502 0x1dd200bc0e900ca 0x1963b7867518de)) (q (w 0x9ec09081cf0359 0x3a60108063002e 0x4a09dc13b0ced 0x6b612c89fb01ae) (w 0x49612d81251689 0xdec38181e7052d 0x2e1a0f3cb770102 0x6b410d81e706f6))) (q (q (w 0x2254624834705f6 0xaac1ce81d70392 0x2ddc0b080e90102 0xf40e782ed02ca) (w 0x18c00b827b0596 0x26643c141e78042 0x20416581e70e0e 0x3a601e802101d2)) (q (w 0x8400b827b0666 0x6b459e812483cf 0x74c2f68c4905f6 0x2ddc0f38081038e) (w 0x255c173816503ea 0x18c01e80e905d2 0x3ac010801704f6 0x8400b827b00c6)))))) (q (q (q (q (q (w 0x8615e8d02802f 0x1922031c0430b35 0x1902074c14b028a 0x340a075c14b02b6) (w 0x84c30b412582c6 0x18fa0f3c149028a 0x198a149c145027e 0xa4e1498641029e)) (q (w 0x21a15bca2d0e05 0x107c11f847708f2 0x15c418987611282 0x168c4b18399072a) (w 0x19cc3b1875d0886 0x103c38187590e5e 0x196c207864e810f 0xb7e10982e6847f))) (q (q (w 0xb2c1748c9505cd 0xb960ee82e3802e 0x21a18bc3190f21 0x2542043c75f056e) (w 0x1e843cc87910a5e 0x15cc1d58319113e 0x168c51789630ae2 0x21c20787a30e1e)) (q (w 0x15dc0ee8017047e 0x133c3808be0810f 0x2f8211fc573042a 0x8fc10a84cf02ee) (w 0x2fea043c0870b46 0x8a46d58a491ad6 0x21c255853b081a 0x77400b8b3b04be)))) (q (q (q (w 0x21e172827d0596 0xe3c2ce84cf0edd 0x1d5421f84430836 0x9f459d82cb010e) (w 0x21e0ee801705ca 0x5de32783f90ec5 0x1cc4165821517c1 0x8fe0408d9709ce)) (q (w 0x8a408fc11f0d3d 0xb2c13e853b1916 0x112426485c8856f 0xfe416585a3056e) (w 0xb8c320827d0d4a 0x77400b823f010e 0x21e0ee80170526 0x2cec47d8163103d))) (q (q (w 0x167426781dd002e 0x236211fc2cd0866 0xca409284cf042a 0x9f411f42b7859a) (w 0x48c2ce423f810e 0x74c1ce85fa85c7 0x185a15bc2cd056e 0x5dc1c8863b07f2)) (q (w 0xada0bbc43f0882 0xb3417382e902c6 0xbaa11fc087047e 0x8fc15bc13703ce) (w 0x21c16681dd002e 0xbac109861a85cb 0x8fc199c13702b2 0x21c16682e50c82))))) (q (q (q (q (w 0x1c72043c1dd002e 0x192403e844307de 0x1c6c0ee801701d2 0x18ea03ec0870d1e) (w 0x9040c24087824a 0xe440438965024a 0x9f421f844304be 0x8545188908810f)) (q (w 0x4942b6839d0b46 0xe0404387650e06 0x34e43ba40878886 0x1a0a120c43f047f) (w 0x1b4c3d242e5884a 0x15b433543958f3e 0x168c1d88395084a 0xe861c084e7071e))) (q (q (w 0xe8e33984250ec9 0x10fc69883a18742 0x21c120c2410886 0x9f40ee80171676) (w 0x79c1998640810f 0x21c0f3c13705d6 0x18b2043c1dd002e 0x188a199c7550722)) (q (w 0xeca1e1c39115f2 0x61c29883c78006 0x168c2f484e514d2 0x15b41f085ff0bc2) (w 0x34542dc80c90606 0x1cbc3818a350736 0x18ac3b187590c9e 0x77400b8b3b0786)))) (q (q (q (w 0x10741ce84e906b2 0x30bc17481630666 0x2cec0bb8443030a 0x58c09b81dd002e) (w 0x8543b7417785d2 0xccc22184411576 0x8541ce43c383ea 0xe7442943e98886)) (q (w 0x304c10a84e708ee 0x5c1f483ef17f2 0x5dc1e181f503ba 0xb9c174813702c6) (w 0x109433f4177810e 0xe8c20783c38f4a 0x5dc64a43e9887e 0x5c04382e905ce))) (q (q (w 0x44c073408783ba 0xb7c0ee801702ce 0x1dd20bbc2e9010e 0x13c216fc66107de) (w 0xccc6988113042a 0x110c1c0827d11f6 0xb9617287aa85d3 0x11dc2bc8a790f49)) (q (w 0x168c17285590aae 0x4941d184e7071e 0x110c21f838105d2 0x21c0ee80171676) (w 0x79c0bb827d04be 0x2e2a043c1dd002e 0x2b2c1f4412597f2 0x31bc32d41778886))))))))) (q (q (q (q (q (q (q (q (w 0xfbc03241e78c7e 0x5fa032c2df03ce 0x14fc6e1417f9046 0x5fc2208311084a) (w 0x141453b8381073e 0x49427382df00ca 0xf944fe81dd002e 0x5c176816702ee)) (q (w 0x75c0e782c903ba 0xe8421f4065810e 0x77400b8b3b0886 0xb240e782ed02ce) (w 0x21c0ee801700ca 0x902032c087057a 0xb240ee80171676 0x21c032827d057a))) (q (q (w 0x194164829280cb 0x19604381dd002e 0x21e0a481590c81 0x21c30d81450c2d) (w 0x4961f78656810f 0x19ca080c1010ec9 0x19fa0acc64f029e 0x25520a7c65b029e)) (q (w 0x15b46f6417783a6 0x1940ee872d0dfa 0x250438e417f80fa 0x5c34780e90c92) (w 0x72c09741e783ba 0x1c7415282a70046 0x109433682c30226 0x1940f3872d0836)))) (q (q (q (w 0xf42011c17f00fa 0x15cc38740658762 0xc644d8407d8f32 0x79e012892282ff) (w 0x9066f0834b0f51 0x1961d880650f3d 0xba638585730f1d 0x4c2199c163159d)) (q (w 0x101a02dc2c900b6 0xe4431c434b82c6 0x314c382439f8ec2 0xf46165861e8743) (w 0xfa616584c90a8a 0x8d64d78235180d 0x8a203cae70e09 0x109461542d385a6))) (q (q (w 0xfbc3b7442d830a 0x2ff43b644598cb6 0x191c1f7870488b7 0x18fc1f7867488cf) (w 0x53c51e81588937 0xcfc01d414f887e 0x1d8a01dc0930132 0x32a036c63b00da)) (q (w 0x43c6ff40cb8486 0xcce199801a82b3 0x317219fcccd06f1 0x15cc5b54379815a) (w 0x128e2b688aa8943 0x212255c1470f71 0xcec488408589c2 0xea618683a88677))))) (q (q (q (q (w 0x13363308c331361 0x44c4f744d78d4e 0x13e6659869c89e3 0x143638583190e05) (w 0x18e428bc5710c45 0x153e2b886468a8b 0x15cc32345798cba 0xbf4292457d8cb2)) (q (w 0x16964a687048b1b 0x16a635381390d09 0x1cca2d5c3931a09 0xfcc32c45b19612) (w 0x89c00945c38eda 0x1c141f687068b8b 0x1e44271875e8b93 0x298c5cd45cf8f66))) (q (q (w 0x21e414845d3837e 0x35843b645d5831a 0x1de427187568bc7 0x17ce27187648be3) (w 0x1dd201cc8c10071 0x4ec34c44d789ae 0x1dd209dc1930c5e 0x209a2fac78307da)) (q (w 0x15a43d245f98592 0x1eaa305c7a10bf7 0x19da30fc7a70ad2 0x15a44b246718272) (w 0x1a2610382e68d0f 0x12f419746a98592 0x197409c8680865f 0x1ab613d82ec897b)))) (q (q (q (w 0x1e5a357c4df0eb5 0x6a414a45f38be6 0x22c34646b18556 0x1ae62b8870a8117) (w 0x1b1638385710efd 0x1e84369c5710e1d 0x1dbc1f6877c8dbf 0x15c438947058f46)) (q (w 0x1722390c7a70e2f 0x1b1439083ed15ce 0x17262e487128e43 0x169421385730b85) (w 0x170e2b9877a8b4b 0x244c23447af8e0e 0x1eee03a8d3688d3 0x1f0e07480eb0d1d))) (q (q (w 0x1f4637e815b0c8d 0xaa3eac27712c1 0x1a3c09f866d0216 0x1f662e282a48057) (w 0x1c0a3f3c1150c1d 0x103c3ad43c5878a 0x60e0c1868e8fd3 0x1fbe2da8a071c29)) (q (w 0xb723fac1c112dd 0x1ca2276c44309da 0xba403c7250ade 0x1c0a40bc45513d2) (w 0x13b42d148218ae2 0x5540a5866289db 0x52c34a41838306 0x52c34e48238e36)))))) (q (q (q (q (q (w 0x52c2fb48258e46 0x60c015810b104f 0x209e41388128057 0x185241bc0751639) (w 0x2d0241cc60509ba 0x2bb43ec4847898a 0x16562ca896a90a7 0x1e3a42ecbb30e35)) (q (w 0x22fc3ba46af8d5e 0x19642b7865c90c3 0x1e4c2b7878e90f7 0x30cc2b6850c910b) (w 0x1cb4212866c914f 0x1374271875c9153 0x137434f46af8d5e 0xbd448548ab8d3a))) (q (q (w 0x2ce05880b2915b 0xaa458c56d0ec9 0x1892015c183021e 0x426084866d02a6) (w 0xd9c04c80351989 0x20dc02b8075008a 0xa5a01ac211001e 0x7ca022c2d90f9a)) (q (w 0x32c10e40578362 0x1e8a065c24b0133 0x54e31d87131696 0x2d1a10ec4bf05b9) (w 0x1f3617f82fd0022 0x1b8a45cccd50e05 0x13643cc48bb8b0e 0x1ac30c48bd98fa)))) (q (q (q (w 0x2306035863c917f 0x21c32981410d31 0x5064118756810f 0x208e3bd814b0e49) (w 0x1d5c38d815d0c55 0x2326411869e82bb 0x19b432481390d1d 0x23460a1863e919f)) (q (w 0x1c92469c26d167d 0x280247ac71b09be 0x138c391436986d2 0x17b41b449078e36) (w 0x86c476436586ca 0x31f445e875c86d3 0x24360a285b49217 0x1a62468c13d11a1))) (q (q (w 0x60c38f8677027a 0x1d5c26f877a9223 0x245e09a8b4c9227 0x29da299c2110a65) (w 0xe3c35049198982 0x33ec043491b8d2a 0x1f7c393492d826e 0x19040a686628fbf)) (q (w 0x2c62331c8cf11a2 0x42c00948cf831e 0xaac5cd410b821e 0x1c3a087c2d903ea) (w 0x5245d548d18b6a 0x43e08782dc925f 0x24d6376814b0d15 0x1f6a49bc2dd0e35))))) (q (q (q (q (w 0x1d8a027cad9009e 0x137c3ce49019202 0x137c3cf493f8ec6 0x940f9494d8eca) (w 0x253e11382550026 0x16f24abc0251939 0xbfc2c645bd9942 0x25664d8868e8b1b)) (q (w 0x26666980990d15 0x257617382bd045d 0x1a524acc85d12b1 0x25a63aa86e913c6) (w 0x1dac34e89e30de1 0x25be4f1869292d7 0x65e0f6819703dd 0x23ae37588eb0ed5))) (q (q (w 0x34124bbcd110c59 0x1e4c633898180d6 0x18e43b887a10ec2 0xc4c1be49858d46) (w 0x264e10182da931f 0x120c27b849f0699 0xdf41bf838b070a 0x16fc0c480010636)) (q (w 0x16bc2d685e50c02 0xb740cd823b03ca 0x7ec0398ceb05b6 0x2ebc0da84528003) (w 0x62610488cf03da 0xe160fa817b19d5 0x1ee21c5c7dd0db5 0x2334602415782ae)))) (q (q (q (w 0x16b62078760893f 0x25e04b805f02d1 0x255a2dfc38f0f89 0x43d04601838e) (w 0x9bc139817892af 0x9ce0fa894284df 0x1ea24cac0170cb9 0x25c04d49978b3a)) (q (w 0x26e2a189c8812f 0x27d24e0c425184d 0x16144cb417782ee 0x161620d82ab0972) (w 0x1dfa4cbc00d1875 0xae458349c7881e 0x345413782d89397 0x3242e389410afe))) (q (q (w 0xb4c011865d0f86 0x1d243c486db002e 0x9be3bf86a30d7a 0x274e4b88da70d01) (w 0x27560df877f17fe 0x15dc0d581bf13a5 0x31cc2a449d39bc2 0x1f5c44588f30c1a)) (q (w 0xfb43d3827f0aca 0x27544e9877107ca 0x15dc6f081ab0ee2 0x274e13f8b9e91e7) (w 0xa4415588c30e51 0x45c22882a70bae 0x1f5c445860d0fea 0x175e0df874b13a6))))))) (q (q (q (q (q (q (w 0x2504211841f0bb5 0x175c32e80c90b8e 0x15d43b886a30d02 0x1ea43a48789162a) (w 0x6fc24b828b11e6 0x175e2068c928aeb 0x2e6c15381d31909 0x5fa479c74b058a)) (q (w 0x2ffc4d849d397fe 0x23ce0d888f293ab 0x1a043948b9701b9 0x4fc0a581490cba) (w 0x1a8c3bf8575028a 0x37647982410ec2 0x52c3408a6f0e51 0x7b22bac137027e))) (q (q (w 0xbc0da84c9188e 0x88a479c0dd0356 0x88e26485ed039e 0x37401781ab11e6) (w 0x23ce10588fa81bb 0x326a4ecc2271945 0x31d24f0c5bd049e 0xfbc20749ef8452)) (q (w 0x27ee011871e93e7 0x270a085c10b1321 0xc541f149918322 0x5c20149c3849a) (w 0xc64239877893fb 0x8844f14a018626 0x1a3c42e8962942b 0x287618989b09433)))) (q (q (q (w 0x28861058b531649 0x2312516cd6908a1 0x12fc45d4a33890e 0x28de3e587429177) (w 0x290624388c51389 0x345a529cad10a11 0x1ee43664a638982 0xc4315815d0416)) (q (w 0x26c38d84cf136a 0x212c12f8487118a 0x1c1c47086768137 0xb64403415d8e3e) (w 0x1f2c5ef4a6584be 0x2fbc2cb4a678982 0x231c23d45978ac2 0x167c3278673029a))) (q (q (w 0x1594246825f04fe 0x53626787310ac2 0x1abc2368be50d99 0x1b340ab862a8b3f) (w 0x231e3988be5136a 0x26ba537c20b1739 0x1464529821b0aba 0x55c315821717ea)) (q (w 0x1674463875d088e 0xb1453786cd099e 0x1d842cf8a4d0e06 0x14bc2a1853d08a2) (w 0x55e398875b029a 0x356c463c1b911bd 0x1d84526870302ae 0x53429e84510b3e))))) (q (q (q (q (w 0x1cc45318d5a82af 0x159c24685a314a7 0x167c0ab825f14f3 0x1c6c0a6853d08a2) (w 0x9fc53c41578136 0x11442cf81570c9e 0x26c38d814d0a7a 0x55e162822e829b)) (q (w 0x149429380b508f6 0x165a05ac14d0a7a 0x1cc42cbc4510a7a 0x26c2d186af0982) (w 0x29e604d85a30b3e 0x6fc36681a503c5 0x24642b881f50e06 0x237c52987610352))) (q (q (w 0x13042cb85a116e6 0x29e404d814d0e62 0x115405a8d5a829b 0x26e04d8a79029a) (w 0x273a05ac14313f1 0x12a455e414d98f2 0x78e0df810e834b 0xcd64e2833508dd)) (q (w 0x1ba2083c1070e35 0x11342e7446f8442 0x6d46df44a99216 0x1b3610381f08b2f) (w 0x24da3d9c7b30b45 0x193c0f6814303ea 0x9f413f818d0e36 0x3c249bc25f0d2a)))) (q (q (q (w 0xafc63f40f1836a 0x294e25c884c938b 0x1ee63dc81e30079 0x13fe27f846b03d9) (w 0x82c0f6846b14b9 0x35fc3b34a5d837e 0x4fc3b34a798e3a 0x8419986970cea)) (q (w 0x1a5a53cca79026e 0x29e431687670292 0x1dbc10b809c94f3 0x29ee5ae871c813b) (w 0x1c2542c7dd0e39 0x13cc2214a8f8226 0x4aa279c55905ba 0x3940384a9f817a))) (q (q (w 0x17c0944aa7802e 0x4a603882c302be 0x11041c0838f0139 0x27653c80330eaa) (w 0x106c04e8bcb1015 0x4a405e805f025e 0x1d9c1618aa7151e 0xb6a04ec07102be)) (q (w 0x29e4525406f80de 0xaf41038b9a8253 0x2a3e39a8a4b8362 0x159a553c40f0ecd) (w 0x6c40874aa98506 0x2ad67028a6e9567 0x13541628a110ee9 0x13545084ab98eda)))))) (q (q (q (q (q (w 0x2ae40eb8a869577 0x2bfc3aa4a8780e2 0x2afe14686ce9573 0x86c37580990491) (w 0xb9c151825f0502 0x1dd429e8adf1002 0x2a1c038876d157e 0x32a42ae895c957f)) (q (w 0x2e1455182a31666 0x1c455f844d0372 0x6e46b94abf950e 0x2ac40214ac3889a) (w 0x14f439a8ac59082 0x4a45588282958f 0x34245e6836f158e 0x1db414687750a7a))) (q (q (w 0x2afc38e81fb1586 0x2a1c39a80710d9e 0x1db455c87748253 0x18b442a828d979a) (w 0x28ec0fa820903a6 0x4a46348c510362 0x4a60388735150e 0x2a1e3ba8abb0ed9)) (q (w 0x308a55cca8f00e1 0x23b410d8a0f038e 0x1dcc375865104da 0x2ae434b801700e2) (w 0xf2543ca870252 0x2ae653c87dd0362 0x2afe53c8735021d 0x2ae455f87dd0d9d)))) (q (q (q (w 0x263c2394ab994f2 0x1c7455c8070931f 0x2a1e0948a871056 0x194255cc44d1781) (w 0x86c4768abf802e 0x2ae655c844d174e 0x1a5a561c4150a59 0x2a1c09486eb1572)) (q (w 0x9b455f4ab980e2 0x4a43b986eb1572 0x75c0e985d28253 0x2afe0df88551573) (w 0x4a60388a870252 0x6c453c882b021d 0x1c439a8a4b0e3a 0x18b4258828c950f))) (q (q (w 0x7d40e7820903a6 0x1c40d88a87032e 0x105c634428d8252 0x1c422a81cf0bda) (w 0x6fc0cb8129051a 0x4a4038828d08aa 0x1b3c6b88696851b 0x2b1e5588840950f)) (q (w 0x269a564c3090b45 0x1b3c375871d03f6 0x109448687549597 0x23ac0fa8bed0eea) (w 0x59434b86750ca2 0x2b2c638876702c6 0x1b3c22e84db00e2 0x6045438927150e))))) (q (q (q (q (w 0x23ae36784db0dd6 0x4a43b884db10e5 0x243636788eb0ed6 0x1dd41608aef1579) (w 0x18b44bb81fd121a 0x1c409486cf09b6 0x2fb2486c8eb0ed6 0x243408189278426)) (q (w 0x1b3c26d80710252 0x1f72475c8eb0ed6 0x27e4328490d94f2 0x7ec00b86eb14f2) (w 0x23ae36788eb0e3a 0x23ac12f890d0d9d 0x27e60b28020921b 0x249631689771249))) (q (q (w 0x60406584db13f2 0x1b3c37581290ed6 0x243438e88eb04be 0x6e456449f980e2) (w 0x27e455e86cf09b6 0x1c4486871d0582 0x74c5e68abc921b 0x136c2d149f9838e)) (q (w 0x5944924a878d9e 0x25dc4d3492589b6 0xbac01081f512ef 0x2af2010c6cf124a) (w 0x1bac010876b0252 0x15ac3b6402180e2 0x1c401081b9150e 0x40a010c90d0eea)))) (q (q (q (w 0x40e0c0876b0252 0x1b3c26d86eb0042 0x40c3754021921a 0x32c48686cf09b6) (w 0x23ac12f86eb0042 0x97c5428071057a 0x8653c86cf11d6 0x32e53c83e5154d)) (q (w 0x40e010828d0ee1 0x4a62588a2d10f9 0x65c258846b0acd 0x2af40e781d703da) (w 0x97c0388021037e 0xb545b2428d9056 0x12ec2b2852f0b12 0x97c146876d09aa))) (q (q (w 0x21843ba871d1056 0x1d52146c1030a16 0x14da065c28d0196 0xfec198896d0972) (w 0x108c3aa838f0886 0x1da4038841b083e 0x32c1348a790e66 0x356438e86eb04ce)) (q (w 0xa3633a8a790ece 0x18b410182bb05b5 0x15dc146811b013a 0x99413086510196) (w 0x29e435a876904ce 0x1c74038828b0dd6 0x1db41848d2e8197 0x32c53c873503c6)))))))) (q (q (q (q (q (q (w 0x8438e81030a16 0x1c40108a8f00e2 0x32e0df88de8043 0x1d52081c1a30c05) (w 0xc243b681a39416 0x1c4010876f0196 0xa360d881968197 0x121c39a8aaf1391)) (q (w 0x277c52d42bb8ee6 0xfee3b987350abe 0xfec29bcae31095 0x1dbc3b980cb0576) (w 0x348428142bb8042 0x83c46e871c87f7 0x1dbc3758a7903ea 0xaf445a455f8042))) (q (q (w 0x1cd42af8b9b07f6 0x1534010876f00e2 0x1c74415889a8abf 0x157a301c54d14f2) (w 0x1c415d8c4b0362 0x178c2d142bb8196 0x1c46b18197037e 0xaec06588610042)) (q (w 0x1dbc52e84508197 0x1c406584530042 0x6e45de80708197 0x114a15dc45300e2) (w 0x1c415e8071144e 0x178e26284528abf 0x1dca29bc5371885 0x29e415588891c0a)))) (q (q (q (w 0x18b235ac71d08a2 0x27604e87699b26 0x1b3c53c85571522 0x1c7437582690196) (w 0x19d415d8c4b0abe 0x21843ba87671382 0xaec625855f0e3a 0x1cd43dc862c916b)) (q (w 0x157c38e845314f2 0x694018462d80e2 0x114c228862d042e 0x843b7855f0d6a) (w 0x22d43b980710dd6 0x22d43b9853704be 0xaec22880210ede 0x1dbc4638860834b))) (q (q (w 0x168c03881a50042 0x32c367875509ce 0x1b3c3aa84e71592 0x5c14340cb8196) (w 0xb0439a8a6f06c2 0x843b78ccd00e2 0x287c5fa8768834b 0x1dcc4158a790e6a)) (q (w 0x29bc5e685410d9e 0x1cd416284cf08f6 0x32c010876f0dd6 0x6960d2871d00e2) (w 0x1c743ba8a791135 0x1d9a15dc2c30cea 0x20ac2b283e512e2 0xb0c33a82bb04be))))) (q (q (q (q (w 0x1c40d2877514f2 0x19d215dc071057a 0x1dcc15e82c30c06 0x1dd4010807110b6) (w 0xc34249455f834a 0x117415d81a50a96 0xd8c55544938abe 0x14fc18881cf112a)) (q (w 0x1cd43b68493091a 0xaec06580210ede 0xaec2728a108577 0xaee2af81a50eea) (w 0xaec01e820b0519 0x117403880210ede 0x29bc00b428d8abe 0xa34010876f0e6a))) (q (q (w 0x2cec2ac42bb80e2 0x11dc173825f0576 0x1dd215dc773051a 0x19d21b1c1a50c06) (w 0x1bac53c8363013a 0x7842d1409d8e3a 0x334c16c821d1a32 0x6943ba86eb14f2)) (q (w 0x20ac38e877308ee 0x11342c141e18d2e 0x1394270876b0eda 0x1dcc04e81e0843b) (w 0x1db42b581a2813b 0x27401e8b9b037e 0x6943ba87350576 0x2e120d1c28d00e2)))) (q (q (q (w 0xdb40ed41e195ca 0xc440dc84c51556 0x32c0f087350a7e 0x1234146847700e2) (w 0x1bac0c084e50ede 0x49c01081a310b6 0x216c0d2877509ca 0xf20d1c0210346)) (q (w 0x1dbc39a81a314de 0x68e14680710042 0x7860c084e515c9 0x71c0f08b8d024d) (w 0x216c10586cf09ca 0x11dc0d287750dd6 0x786010876f0346 0x843b782150139))) (q (q (w 0x29ea04ec1e10346 0x78404e803d041e 0x1dbc53c81a303ea 0x846b1409d8042) (w 0x68c6e586ce8347 0x7863b681a50eea 0x32c3b5844d1545 0x7860f081a3013a)) (q (w 0x1b3c0f0821712ed 0x1dbc37581f50346 0x131409341a38042 0x1c40d28775043a) (w 0x843b785030196 0xfea065c1a3013a 0x68c39a809d0362 0x32c36780210ede)))))) (q (q (q (q (q (w 0xfac2ee402180e2 0x71c175407187ce 0xe5c1cd883a813b 0x1c9c4e280168197) (w 0x52c31b867f0cb6 0x1df40a4813f028a 0x68e09e88e0824f 0x2ccc0d2c1170c1d)) (q (w 0x7860c5874710a6 0x214c0f081bd0fcd 0x786162818b0e8e 0x96210ec7ed0b45) (w 0xa74350813d14aa 0xaf439381e10f4a 0x872146c2c30cfe 0x24a422884b10c16))) (q (q (w 0x6340eb81c9051a 0x173c2d1421d83c2 0x1f6c305828d831a 0x7860d881e1043a) (w 0x73c0f6421d84b6 0xd8e0f085bc8577 0xb6a1b6c7471495 0x97c69543fb828e)) (q (w 0x1dc31b86a1028e 0x183c10e81e100ae 0xdb43938363044e 0x1e644858a46843b) (w 0x248c3d0821d037e 0x7860f0825d03c2 0x9440d882bb0545 0x87612b81e104a6)))) (q (q (q (w 0xaa410e818b0349 0x1a820d2c1e113b2 0x81c31b872707f6 0x7b44a7807503ea) (w 0xaac0d2825503e6 0x253a0d2c1e10e8e 0x87612a81f30092 0x1d1c0d282a3054e)) (q (w 0x1bf20d2c1b103c2 0x1a0a0f0c71304d2 0x1c7a09ec72b027a 0x278c34c425381d2) (w 0xd8e26788868577 0x81c0d882bd19f9 0xfcc4ba436d98ca 0x157e06a83e28927))) (q (q (w 0xb6a301c5a103c9 0x180e0398603051e 0x1c3a316cbff138d 0x11dc12346b5881e) (w 0x1bae1a38a52848f 0x23b23b4c91914cd 0x22407b476d84ce 0x143c46a408981f2)) (q (w 0x3e63fe806481ef 0x264a10fc7b5043d 0x73c60a4147828e 0x12400780250522) (w 0xc341a0807a8a1f 0x1ee1148cbb0922 0x9442878c9f04a2 0x28da248c1bd04aa))))) (q (q (q (w 0x218c41c84dd0982 0x2f4c36544dd8c0a 0x1852287c83909ca 0x174403f8bd3148e) (w 0x21e4302850f0c1a 0xbec2e882550452 0x36a287c2270026 0x1b2e113860d802e)) (q (w 0x1b2a3dcc1c703e1 0x143e2878255164e 0x94428786011b35 0x1d9c0bf86528c03) (w 0x5a23f3c7790d32 0xa9c2ce80950246 0x25c0e381d303a2 0x59a04ac927058a))) (q (q (w 0x2fb452781d305c6 0x356a04bc2c501ce 0x168c44283090bd6 0x11445e0803d011e) (w 0xf941a084731976 0xb412a80c50452 0x39e28782510c02 0x1e645fe840f0ef5)) (q (w 0x168c1848d5b0ade 0x2f0404a8087130a 0x123424587b708a2 0x39c2b285671932) (w 0x180400f8c370452 0x3641868251067a 0x958a1e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10962522421826679997350700425404833991127870996511),(2,8295777898883607280199393268129810),(11,1425561),(12,12470512452569527910470),(13,12886425686),(16,1491030),(17,100611824025647),(21,7084391982655930638369),(23,133056611958907),(24,1121528814205984944),(26,596739995343826685928989139083),(28,1085464276884332678),(29,53198639705774138227523718),(30,1425454),(33,1121530462466408600),(34,453131393597983050157349142554),(35,106115422945456),(39,1094478076094898315),(40,129207784136843),(41,129758144512189),(43,102816082608270),(45,8117436673482283974795),(49,9335174031757284933784),(50,138554170097787),(54,1116971880478531599),(55,1000285777286424603647468126240),(56,123314123386405015691821122),(61,623997044287575755326850785459),(62,1080992565912625264),(64,16107036719),(66,58337460022442542435262478),(67,10201727009),(68,65288783350142316842197135),(69,133053390217246),(71,128658296397871),(72,1139543212648169617),(74,75263048704402045011157130),(75,9334921798841802096784),(76,12215058455),(77,9335174030109896605774),(78,106115489947808),(79,8929066404872709161106),(80,9150639005139001606187),(82,9003105606937009897651),(87,116009685147786),(89,133605830647955),(90,292764215570325529),(91,63475173277808086433841299),(93,16616891588724640790009755555990806549),(101,117269494288329120636485649),(102,1099011914909302966),(104,1139543212648169648),(105,8634098644228005576842),(110,1089971726882660466),(111,16980074635),(114,102816082436238),(116,864774697848676383),(117,83569393803297),(118,864793391291850816),(119,1062946280492335165),(120,129207784415407),(123,37178933583177474428526617),(124,76171034336690728374198395),(125,1135039063197180016),(126,1139543209896542384),(128,1135039063197065294),(129,277330306866276256178634104866),(131,1116998272918601785),(132,864776900026572833),(133,73450914385105060206190726),(135,58639802121816479986286624),(140,869298093987930257),(143,133056611442718),(144,1085473625417654417),(146,8486186877131357364311),(147,1080966722422579231),(148,42041886285923588054942381645627850922),(154,101709188136992),(157,10470162465),(158,9150449837458353037343),(160,12885540897),(163,508942496047554577),(166,76473745668185915821408443),(167,72541305245642967942398040),(169,614090801897562876594272870432),(171,1139514621788840082),(172,12550643851),(174,7084387479603508609056),(183,10847144907794660253702),(185,74958713915297235095257118),(186,194621209395299),(187,136905372786896),(188,1819509228529057826),(190,16107126831),(191,3800425643785433899033),(193,105563586043937),(194,1134986279256858705),(195,12027736546106405347334),(196,1089998115162079377),(201,85771571437601),(203,1035927981665935530),(207,7084013639051854217230),(209,292766415130451997),(210,1080966727188471920),(213,138554706968699),(214,7158165463548002771082),(215,262473513392659556898819031050),(226,599235518769451343822939488281),(239,1085496716571312273),(240,9150449853946866901047),(241,71031550081329405268262944),(243,8965959893569615552647),(256,127008760971407),(258,72542264228618128427761696),(270,480377259277109102104450130071),(271,1085489020795371696),(273,16980467889),(274,11289920815357093109778),(282,8929260061856649109678),(286,1135039059975954544),(287,1134992874514653270),(288,138554707361915),(290,8117418660733243310228),(291,8596727727235715833911),(297,864774695634083871),(305,15089981642828732096546),(309,851247403742150682),(311,599218293790401377567880437839),(313,139104395853873),(316,132506923630737),(326,1080964527628279930),(328,8523269561548874842287),(329,85772108308513),(342,8965991418767879520390),(347,7121289972751226118175),(349,432393396741922866),(361,106115153797167),(363,1094503917570801798),(367,1134990677303369817),(368,3800466176182080118798),(370,9298275991627162722397),(372,1053968769125146726),(375,80273610948675),(385,14794739153262386675778),(387,828762947153240211),(388,133056611442774),(394,127008760193063),(395,8855473044873370263623),(398,1121523314298642585),(399,75264155684704996470218931),(400,13423403142),(401,15436669062),(402,8966153550553824026798),(404,16980222109),(407,766339072268365679193342763348224099478623042353416699938),(409,102265118662742),(410,1044962122311278786),(411,1094503917571219657),(412,138550948356126),(413,1135044011537080521),(414,136903225057464),(415,139104463233217),(417,133056611958894),(420,797180567908302879),(421,12953297041),(422,1486246156249423882),(425,128657156300938),(430,134702188167317),(432,139104395731128),(433,1139547061341700272),(434,132506923540685),(435,7859033637662647066764),(436,806175123316138009),(438,106115422937263),(441,133056611336288),(444,103366643605651),(450,797228948567482399),(453,73146432067095200283426848),(458,9298095841595022508138),(462,131951059804241),(463,1089950282312065105),(464,128655343706198),(465,1134992874514653262),(467,16107839632),(468,14295900304),(471,139101174431904),(472,138550948356203),(473,1522279351851835410),(477,133055135768722),(480,139104395952285),(481,9298239962829606887517),(482,133053390217294),(483,1522279351851835399),(485,6936818038307289350166),(486,106115221397657),(488,139104597401793),(491,115459056443467),(500,1139547061408850113),(506,112434676561689027270869044),(509,292766964349394961),(514,16644776088),(515,133053390217302),(519,508960090113040416),(528,128655343706190),(531,1117021362931589240),(532,139101174456504),(534,9297861653862831333457),(538,1139532215182966941),(539,36573806509518714615291935),(548,128655343706142),(549,4612167936026263920666),(551,15704383574),(552,16242229475),(553,16242262243),(554,15705358563),(556,1080947480969617497),(557,128653061865561),(562,7181131823),(563,837753100084912186),(564,55313890766043988045119539),(566,15435948079),(567,819718359335002163),(568,139101174235281),(573,139104597450940),(575,2535600816102142132265419658395682),(576,13282160193960348811304),(577,13282196222757367775272),(578,136902150979737),(584,5111783770783819447767049402704011),(585,544983388365709337),(586,138554169581598),(588,792729753094332555),(589,702645111263797276),(591,6457108099756907233312),(592,481918149437308975),(593,563009333223710749),(596,133606770761839),(597,292764765259030545),(599,138548935098401),(606,8928926776787827171359),(607,1116992773347090489),(609,1053944579600900150),(614,76170812822610863387762719),(619,1135033560136122456),(622,76473044471181402642104431),(629,4612194960923368349713),(630,36876406899304394916298784),(632,106115422896285),(633,36574175444400737622622240),(636,126449676247070),(639,72846377854976078946623658),(646,1035930174715650106),(647,6899906540715606360198),(651,837748703783444496),(665,1085494517279613073),(666,67128488540726147120979090990529052706),(667,9298280542513911357624),(668,13724918087124272185396),(669,139100838912178),(674,1089973374069727248),(679,837753101829955608),(687,391858252256043039),(698,76473487107453183812968479),(700,1089973374606598168),(702,1053944577587634200),(704,9335174029561080512725),(705,132506923581627),(706,1089933789302071357),(707,1116998270905163831),(710,16376553667),(711,12550815901),(713,136355885326525),(714,9335137990316284944560),(715,129204361502862),(719,1085493969200996430),(722,9150639005137525235801),(723,98409981984790),(724,1134992876326101017),(725,4169428079254035374094),(726,8928737604161860468768),(727,1842027226665910306),(728,548886),(729,1769969632627982370),(730,508960090381475872),(731,1805998429646946338),(732,14499591248083033849922),(733,14757953772949051621434),(734,102816082608267),(735,4169401058206027358239),(737,128651115626555),(738,7158178974346951868550),(739,436896997912944662),(740,136351924822074),(742,562985691509047322),(743,16108011631),(744,124804368777350),(745,1058449279075877039),(746,1040432681274704047),(747,139103993307323),(748,3187015),(749,14942313105852063088706),(750,15052993570294320398402),(751,3285347),(753,133057082138851),(755,3187027),(757,463919145969901590),(758,15772238001),(759,132506923581645),(760,15435948128),(761,138553901154415),(762,138546787590233),(763,80273610948638),(764,106114617442461),(765,1135039055748030576),(768,6899906540717217079434),(769,304557128347483404903075020831),(770,1035908187906162790),(773,1135040163111460976),(774,95667646251142),(775,1080944184179867760),(776,702641815480746012),(777,1116972981198831736),(778,1053922586415644778),(783,1135043461780562040),(790,73145620410355958539739168),(817,105563586494497),(819,9298239962829606625341),(824,702614320642777113),(835,68727194902575),(836,106115490054319),(852,106115221545117),(854,869295345208918169),(855,15705358447),(856,851274346004963378),(858,72542411802570718104207392),(860,1035930177131929702),(866,133053390217312),(869,6899906540717149970566),(870,106114617491598),(873,1080966173405634672),(875,436896998114123801),(879,1090003063702249584),(885,1058448728514207819),(898,136355548889177),(907,1116994970424639603),(912,1117025760978100313),(925,436897547668414481),(948,1139543212648005808),(950,292764215704543257),(982,783705507583754289),(983,128655343706208),(984,508960089509019718),(985,15436038257),(986,121510599205058),(988,96218744406158),(989,1058442681200550027),(990,1117019159009239136),(991,1094503917638443206),(992,544999334170386520),(993,105563317608481),(994,436897547735801887),(995,8188207207),(996,1085497268072161446),(997,15839617219),(998,133603750527158),(999,119311240405195),(1000,7084387477404552478753),(1001,1058448728514674830),(1002,4464621029226963279897),(1003,828762948495417479),(1004,58639839069354975732777094),(1005,1094478076094898346),(1006,508942495779250208),(1007,8855301932278463569979),(1008,544999333096513592),(1009,1135007169910759478),(1010,101712946692184),(1011,1035911483622096975),(1012,8486011236745889906720),(1013,436897547735474193),(1014,131957100691567),(1015,1260128232782240520416262204599102241161609245),(1016,12886081569),(1017,544988887064903712),(1018,129207784300683),(1019,8965991420966902775942),(1020,4464621033075656671270),(1021,544997684231733304),(1022,1062978716488294539),(1023,132506923163787),(1024,16980541611),(1025,1139543212648366288),(1026,1139547611231568050),(1027,1089999765570019392),(1028,1121530463808848073),(1029,80273610948694),(1030,106663165255814),(1031,86322065752122),(1032,1134987379708313724),(1033,864771402066083904),(1034,80273610948704),(1035,8634112156677228879995),(1036,10884029409635961733186),(1037,247613398103517356856889901090),(1038,130305081442464),(1039,139102986444960),(1040,102262836715598),(1041,1053947873034772511),(1042,1035933474257379361),(1043,7084207325725359611937),(1044,139101174358176),(1046,1040432131183337622),(1047,139103053611202),(1048,136351656386614),(1049,1116998272918749241),(1050,1121496924475826326),(1051,1085463728873414795),(1053,14315123807345938333762),(1054,16107036702),(1055,105560700477504),(1056,1139547611231617208),(1057,103366643761291),(1058,106115422945458),(1059,1117025214511497391),(1060,139102986404011),(1061,1121528813870317752),(1062,1062978718233223343),(1063,1085473625686343855),(1064,1139547611231699122),(1065,58639839069354977142194310),(1066,1094504467595583658),(1067,9298280537558256320614),(1068,1139547611231748312),(1070,126456722677824),(1071,139104395731104),(1072,138554706452566),(1074,133606769811486),(1075,1044962120432017583),(1076,1040432130981970062),(1077,15435948062),(1078,15704383518),(1079,1135007723424800798),(1080,1134992872366907451),(1081,8389550190),(1082,139104395337758),(1083,105564794118208),(1084,15503745190),(1085,1089999762885664792),(1086,9335174027360312295618),(1087,15435948118),(1088,80273610948686),(1089,1053905541636317214),(1090,1089999768120156262),(1091,1117025214578606256),(1092,544971293066715168),(1093,842274297670213779),(1094,132505715417264),(1095,131957100232815),(1096,1139543212648243401),(1097,128654538301536),(1098,15772238013),(1099,563016481593032760),(1100,544983387358937113),(1101,562985691307573277),(1102,436896997308817433),(1103,544999332425170969),(1104,517946946456313882),(1105,4612194984015730008106),(1106,139100771532939),(1107,9298194943326745714759),(1108,9298023790046486437952),(1109,128658296397854),(1110,37480390175748646505087004),(1111,12550815898),(1112,138546720129083),(1113,9150454358654328242328),(1115,1135043453391888414),(1116,6862706752261812838422),(1117,1116998272919207993),(1118,131957099716687),(1119,5756032712776511356943),(1120,9297807599670978142223),(1121,97311141625888),(1122,15571148995),(1124,128655746220065),(1125,91812979466262),(1126,97311141593120),(1127,1040428282691068039),(1128,72542411802572917127462944),(1129,69823804902845401920643094),(1131,6272586602632224104499),(1132,1085497266260017296),(1133,129207784038539),(1135,1139543212648317098),(1136,292766415130460189),(1137,76472675203001665288863776),(1138,1139544862318485724),(1139,864757652734271518),(1140,1116999922856960055),(1143,544965794837291033),(1144,12685009038),(1145,6530935611199318589472),(1146,128655746261056),(1147,1085497268072218825),(1148,103908211294240),(1149,1080943081916399648),(1150,2312442309423725647719788750356546),(1151,134698295296056),(1152,1135043461780512846),(1153,128101225529400),(1154,1139544860908855483),(1155,126456723005504),(1156,15704383535),(1157,16108044399),(1159,7084252354570109820987),(1160,12886179873),(1161,15704383584),(1162,9298280542513307254996),(1163,69822218379288215059660832),(1165,131947905556510),(1166,436899746758762513),(1167,508950193568473105),(1168,684627416971264024),(1169,1094477526070509718),(1172,1094477526070542490),(1173,106115422830746),(1174,869298093920813089),(1175,436899746691670033),(1176,9335137998014409965762),(1177,1139547611231781084),(1178,100059920646177),(1179,75264155500039268061233230),(1180,1000285777286411089550051131417),(1181,508960090112655377),(1182,133605831123122),(1183,136355146301551),(1184,436899747228549145),(1185,139104395854000),(1186,562985691508981786),(1187,16980541660),(1188,121502545149984),(1189,1094498968359362743),(1190,138554169589871),(1192,1099011915513651410),(1193,508960089509019662),(1194,1121528813870252208),(1195,1483635283841909208440748053736014659864365106573231783967),(1196,8486367013419199496217),(1197,72845455022300008735309849),(1198,7121271974850895151250),(1199,436897547668422673),(1200,4464621029226963206169),(1201,436896997308620825),(1202,8187928623),(1203,139103993348301),(1204,100060793077810),(1205,1035927976698904626),(1207,878249759851601970),(1208,563003285641101341),(1209,139104395591710),(1212,4058720588815631785998),(1213,102815746965565),(1214,869297544769020057),(1215,396364600662482975),(1216,3800421136337515831313),(1217,846779546028187787),(1219,544988886527975456),(1220,1049399193229869126),(1221,8188125263),(1222,1139516820946133145),(1223,70126220681068562598191118),(1224,1040455771018903687),(1226,133052584837144),(1227,873795096478441611),(1228,8389509179),(1229,436884902009831449),(1230,114905475416096),(1231,292766964886265885),(1232,436899747295928345),(1233,6493974576207536177288),(1234,1121530462130856089),(1236,128651250065504),(1237,4169459615997507526704),(1238,119303521927200),(1239,1035929081647349934),(1240,396364600662286361),(1241,106114683740217),(1242,1121528812595069073),(1243,463919145969926223),(1244,3800425643785434095647),(1245,103366643826845),(1246,1121502421899804825),(1247,1094490721619607746),(1249,69823804402924402805981206),(1252,1121530463808970968),(1253,4612194960922563051549),(1254,436899747295649821),(1255,9335174031210750476482),(1256,9298280542513844240568),(1257,599208922401590976361269551129),(1258,73145620410341663747334169),(1259,4058752127208774099023),(1260,842273747041968275),(1261,7301964596778011540718563023716422),(1262,4058644027621966602257),(1263,9298280542513911234761),(1264,842274847426207883),(1265,391843957598208031),(1266,563016481593196636),(1267,4169428084752130891850),(1268,133605830877331),(1269,468430992672743503),(1270,139104530301141),(1271,1094477526070542475),(1272,623997043955390235263103795302),(1273,4169401057656271274009),(1274,1121528814205984976),(1275,544971293066526745),(1276,9335174000970892230833),(1277,105565397712943),(1278,119311240331438),(1279,116560246309013),(1280,8560036900521772703815),(1281,562985691509030944),(1282,396364601467789343),(1283,123616834470152191827386402),(1284,131957100232826),(1285,8188158031),(1286,132506654998729),(1287,1139516821147631786),(1288,8389509227),(1289,9187573055923462799573),(1290,4243142982560129671199),(1291,544988885588344857),(1292,8486367018367001821209),(1293,1040432681274515591),(1294,896264710197075993),(1295,8892393607393635139616),(1296,132506721837198),(1297,8597223194669492920498),(1298,9335169524304802873450),(1300,914291202865094670),(1301,1139540462862344379),(1303,396364601467592729),(1304,132506923434160),(1305,136905372786883),(1306,544983389170819097),(1307,15839289450),(1308,15772434634),(1309,7158129430352400441490),(1310,8188207183),(1311,1121502422705299632),(1312,1121528813870399688),(1313,1094503914618151051),(1314,1121529913046376658),(1315,7718420587),(1316,139103993299131),(1317,106665581437103),(1318,7718420539),(1319,12953518240),(1320,106115422879904),(1323,129758144315567),(1324,132505111371936),(1327,103366643630131),(1328,66498742345056558871937164),(1329,76473745654670720637665474),(1330,73148646027704402675466272),(1332,108807788399861599707005000),(1333,129205569806490),(1334,1094477525197996179),(1335,1085474175442182319),(1336,1085494518957547718),(1337,1085473625686147217),(1338,132506990485703),(1339,132506990485680),(1340,704545),(1342,1094504467595583690),(1343,495447091603677254),(1344,132506990739645),(1345,1094477526137757862),(1348,127008761258150),(1349,4464621025927757037585),(1350,4169401058206027079705),(1352,10201538649),(1353,4538426026516776935446),(1354,9335137998015349522633),(1355,133606435250378),(1356,139104127246514),(1357,1040455772226904199),(1358,121509458231453),(1359,66496823744058005826723980),(1360,9335137998013805895825),(1361,1044962122311057582),(1362,73146875099735434166681735),(1364,9187523502581048852632),(1366,16980467869),(1368,1121515617918664857),(1369,7158178969941254275104),(1370,9187564043224166654127),(1371,139103993299146),(1372,130307900006575),(1373,8389533803),(1374,1089974476467519658),(1375,1094503917570973871),(1376,139104060407965),(1377,133605830836379),(1378,626472924513779033954521202872),(1379,76473745663660875314561177),(1382,1094503914685292727),(1386,76473745668182069678317762),(1387,139104933011676),(1388,1094478076094898330),(1389,76473745668185918036304066),(1390,76473745654662473696542925),(1391,139104597016753),(1396,88517196349528),(1397,128655075172406),(1399,770176012641493006),(1400,55011880739619910470516768),(1401,436896997979717657),(1405,1058448728716075162),(1406,1094503917571096746),(1408,837769594638655542),(1410,873801142450143366),(1413,76171181775474298347446304),(1414,292766414929133593),(1419,133605831155925),(1421,1121528814138876080),(1423,1058449279075868826),(1425,1094503917571219669),(1426,132502896590990),(1427,11745411214),(1428,1085463728604979342),(1429,1094478076094660755),(1431,8966176092743431454914),(1432,73450582312183234219262006),(1434,139104395854013),(1437,16644243545),(1439,8523413684425008275478),(1440,1117025214578606255),(1441,114912589840528),(1443,8966135548799832473746),(1446,1040432681274695830),(1447,6567734513308464062525),(1448,91812912316438),(1450,8523413684433464967302),(1451,292766414593564689),(1452,6272586602631016144947),(1455,74961886858860704635150350),(1457,132506923163790),(1459,4169256924873861890073),(1460,132504104689848),(1462,127008760782983),(1464,1121528814205796553),(1466,4169459600052776591377),(1468,4169459600052776476686),(1469,508963937799503889),(1471,702630267789516861),(1472,563003285641371677),(1474,1099011915513610422),(1475,102265051004955),(1476,1080966175620202523),(1478,132506923581610),(1479,72544035183615294120214542),(1481,1058470169796755610),(1482,105557411618831),(1483,8929021365024385925136),(1486,873801694353686703),(1487,1139547061408850107),(1488,1139547061408858300),(1489,8892204438074390962322),(1490,824256600088977543),(1491,1135043461848514738),(1492,7158178970498392998043),(1493,436899746691678225),(1495,127008760971398),(1496,1094503917571063974),(1498,1094503917638443174),(1500,4464548962835624099857),(1502,1139543759182545066),(1503,1139547061341700271),(1504,139103993348283),(1505,139103993348271),(1506,102816082509966),(1507,1139543212648366256),(1510,1139547611231781052),(1512,8486321976872633163830),(1513,1058470170803527855),(1514,702630267856855070),(1515,1040455770549117063),(1516,96768768532615),(1517,1058472918307438767),(1518,7158165463547868733606),(1522,132506923581615),(1524,15906234534),(1525,134705611301043),(1526,1139516821147680944),(1527,9335174030111037694146),(1528,1139544862318485692),(1529,436899747228819481),(1530,1085484072456175761),(1532,83569393999950),(1534,1053925882802675799),(1535,1089954680358510679),(1537,139101174431919),(1538,96768768655499),(1542,129208119345182),(1544,4169459615996366561297),(1547,4501298320399858393117),(1548,4612235490020875821085),(1549,8188157999),(1552,977396031527518352),(1554,1134992876326101023),(1556,9150454358654328373400),(1557,702640713217220636),(1558,130303940485286),(1560,601696894284350887331099623488),(1561,1135033558256771143),(1562,139104596238397),(1564,5111642625971713490721906235015210),(1566,1117024664487215270),(1569,1121530463808970936),(1570,79172421288017),(1572,129758144053387),(1574,69822771817652971018846264),(1576,103366643802259),(1579,129204428857510),(1581,1085486821436424344),(1584,1139547061408899260),(1586,106115422945455),(1588,103366643802266),(1589,9150404784419448447030),(1590,8670843516337842946223),(1596,139104597418171),(1599,869298093920854161),(1600,1094477526137757831),(1601,1116976276981907488),(1604,1049400840886288401),(1607,102815746203699),(1612,9298262511619103187123),(1613,102816284008587),(1615,132502896591014),(1618,842274297670353043),(1619,1139547061408465073),(1620,129207784317098),(1621,4612231017210057261081),(1622,1040432681274720431),(1626,544988887400505376),(1629,1135044011537268920),(1632,4058499894839288782865),(1633,1139547611231748280),(1635,3800466176182080233497),(1637,1139543209896444061),(1638,139104932995265),(1639,9187582063123052830896),(1642,517946396499173398),(1643,102264782405655),(1644,9150620988537844391975),(1647,4058639521273291857951),(1649,391843957598109727),(1651,4464575984431777832985),(1652,292766964819157017),(1653,355810761995763743),(1655,129207784399002),(1656,6442901527),(1658,4612230989720387510304),(1660,8744747586220979339412),(1661,869298093920878737),(1663,138555110088899),(1664,1099011913835569335),(1665,106115489857681),(1666,463918595744325646),(1667,106114617417881),(1668,1139547611231649980),(1669,130307631538351),(1671,1116976276981809184),(1674,122408351372412926619615298),(1678,1139539910891790493),(1679,133056611369071),(1681,4612240012313207701536),(1682,123315045737123898500644930),(1683,837770698042949747),(1687,8188207211),(1688,76171476923422911161360416),(1694,129204428857486),(1696,7584178235),(1697,562985691509096480),(1698,126452226506811),(1700,1121528813869990059),(1703,129758144340138),(1704,132506923409578),(1706,562982392370028573),(1709,133056611442766),(1710,134156727853234),(1711,9335174030111171993776),(1715,16980467899),(1722,4243021385370123362333),(1724,562982942729912346),(1725,121508652867762),(1730,9335174031210683621558),(1731,1139547611231781042),(1736,11677941839),(1738,1116958680366063631),(1741,828762948562706567),(1742,9297807599672186568736),(1746,9335137998562622144683),(1747,12550750365),(1749,139104395952315),(1750,129206375235754),(1752,55012581810496695578968118),(1755,9150404794861318774800),(1757,4612231007314452414493),(1760,102816082436235),(1764,15906332826),(1767,941305654340493343),(1769,8854941606371364626482),(1772,851246854389030944),(1778,72544182730539139542409248),(1780,16308363294),(1784,4464575989931483717654),(1789,806192165813674015),(1794,136905372786877),(1796,1139543209896534161),(1797,133603213631642),(1798,616563962704912443743230885952),(1802,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c32e89d30ee1 0x84c17640e78f26 0x1a640a182528247 0x48c171c7c30ca6) (w 0x17aa091c137010e 0x1b4432186cf07de 0x36430089650daa 0x16021a0c0c50a1e)) (q (w 0x259c3f3831107ca 0x5fc3b746cf8f06 0x103c350865b0f22 0x259c188858107ca) (w 0x1e9416f840e8b03 0x1dd22c0c6cf0b02 0x1e0c35382df099a 0x13345318580899b))) (q (q (w 0x21ec5fe817e8b03 0x160408f88850612 0x39c1a085690ade 0x36409180950016) (w 0x8a4287845104a2 0x23e04785a281cf 0xd0611480e71ab6 0x11b44398bc10ec9)) (q (w 0x39c11484510ec2 0x39e300803d0682 0x25e5f68213012d 0x1e0a1a0c82f1491) (w 0x16063bf87570d0e 0x1d943c686c10001 0x15a413787608003 0x182c43788610002)))) (q (q (q (w 0x255c3b840018486 0x1af43c487610d46 0x53c4b283a284df 0x1464297856507ca) (w 0x8c000854d04de 0xd046d380810b02 0x114c24381b9007a 0x117423a8473088a)) (q (w 0x180404a812301ce 0x8a410d854d0486 0x364005825504a2 0x185a000c50f005a) (w 0x15a432e402387de 0x37c000402d8cc2 0x37e0de8c9e812b 0x2e34120808f0079))) (q (q (w 0x25429b81b708a2 0x412880df0452 0x11643be409584aa 0x1c08b885281cf) (w 0x48e01e8001001e 0x944248886900f5 0x1ee00081bd012a 0x4091829d1149)) (q (w 0x1b2a03dc03d00f6 0x1ec0ee8001000e 0x1ee0db81da8003 0x13dc393866705b5) (w 0x1d944e5871a812b 0x1cb2091c75f0ce6 0x1c7a0a7c7a503f6 0x31143be41db96fe))))) (q (q (q (q (w 0x1445c94251873a 0x16401d40518386 0x14dc0ca403b800e 0xb644fd405984b6) (w 0x9fc12f81590cc6 0x1c02c827d007a 0xa9c15582290002 0x27ea025c04b0092)) (q (w 0x73c42141c385ba 0xa7403d4255836e 0x2d0c268805d00aa 0x9540b4803b074a) (w 0x5640db804b0676 0x1c02c827f04fa 0x372201dc2290002 0x70a025c505022e))) (q (q (w 0x198c01d804b03ea 0x9fc13e803d02b2 0x1c000805904be 0x3cc201403b8452) (w 0xea464c89ff0aca 0x1234282800102d6 0x82c65d8dc90072 0x5641278b691746)) (q (w 0xec0de883701be 0x3c00382270452 0x27840c689d08073 0x168a01dc2290b7a) (w 0x8a4120804b9216 0x65465d846b00a2 0xec0038229049e 0x1a1c39640078072)))) (q (q (q (w 0x198c0918b0b0e52 0x97c13f827d007a 0xec0ac800704b6 0x1e00082290072) (w 0x160201cc46b1975 0xdb4114803d05a6 0x1b644b086d48077 0x5c36e86d10c86)) (q (w 0x144169837280a3 0x2e7c229888f187a 0xdb412f824f04fa 0x5c04b8229067e) (w 0x12c201dc03b06da 0xaf429d4051837e 0x28443c140598076 0xb4c449877b00b2))) (q (q (w 0xdb415e82a30372 0xee1b6803d0076 0x9ec59d892d087d 0x1662ce841b1806) (w 0x16202ec4090a49 0x1fb41a140598596 0x1644060805a80f7 0x265c03d8527127a)) (q (w 0x1154267800f001a 0x20a410381670992 0x81c0e681ef00f2 0x1fb440b85a280f7) (w 0x24844b0860e812f 0x1ec03a80970c0a 0x9ec127818b03de 0x342c26481cd04be)))))) (q (q (q (q (q (w 0x300c1038be9099e 0x343a02cc03b00b2 0x133c3d18763071e 0x300c13d8829026e) (w 0x2ba4414405980b2 0x1642ce8b3b0836 0x166601827b0596 0x1a9409f8b3b12e1)) (q (w 0x1ec0b286ac80f7 0x4fc5d5863b041a 0x1ee3b186a5084a 0x58431d8b3b12bd) (w 0x1a0c2fc813702c6 0x1643d5876300f6 0xbb4106819280f7 0x25e149813704f6))) (q (q (w 0xd1c3d289e70f2d 0x15b444a87750eca 0x3062e785a300ca 0x37e38185c90d69) (w 0x25c0eb88870182 0xec02c86a905ce 0x51421f40c1840e 0x48e346864701e7)) (q (w 0x25e09b85f9012d 0x1dd20acc07b196a 0x56602c81591a8a 0x1724091827b0181) (w 0x320a060c03b02b2 0x63443c8bdd04f6 0x30604b82070182 0x2ac2a583530831)))) (q (q (q (w 0xee4115825d0a52 0x97c0148c4c8247 0x5660c6887917ba 0x4c03c81230311) (w 0x21e4602841b02b2 0x1b3410381ed036a 0x2f7413d8b3b031a 0x48e0c68879040e)) (q (w 0xd1426589bf0831 0xdc4cb87fd009a 0x2e3a01bc079074e 0xb9a0acc5cf081e) (w 0x5641a388950fca 0x8ac1dc85290a5e 0x1d411f83a30026 0x2cec20280370696))) (q (q (w 0xbfc033841b012e 0xc8c423848f08a2 0x11540da81ed0316 0x1ec0608123040e) (w 0x1ff403c403780b2 0xbb4173816503ae 0x7b40c5803704f6 0x48c1038455036a)) (q (w 0xde02c807b0182 0xbb411f81651a61 0x25c103827b0d52 0x6de44388fa832b) (w 0x2e9c02d83cf0775 0xb9c175824f02ce 0x13420c81b703ae 0x3c0068c05132e))))) (q (q (q (q (w 0x65420d8097040e 0x2fa40db405b80b2 0x81c02d80790316 0xdc0ca8b3b012e) (w 0x16403d80c10246 0x12dc1a3815880b7 0x8fc1d1803707da 0x16403d80970182)) (q (w 0x634423834b00ce 0xde10381b503da 0x1df43fc83190ecd 0xdc3c087570ef2) (w 0x5ec0c688470b9e 0xde10381b503da 0x1940acc6af0b45 0x7bc01b805a832b))) (q (q (w 0x48c1038195036a 0x1ec01d80590182 0x2d0c44a8194806f 0x75c53b8505011a) (w 0xe8c4a98b8e80b3 0x2fe202dc5cf047e 0x110403dc0e7071e 0xd1c0b2805b087e)) (q (w 0x19407c889500f2 0xbb43548059051a 0x300c04b81d71b36 0x23c4033803b04fa) (w 0x28fc0e481ed031a 0x1d9a01bc037040e 0x19c1c087571a0a 0x14143e3877c80b3)))) (q (q (q (w 0x1e0c3bc856d00b2 0x300c14881d711e2 0x1ce4103827d147e 0x16601d80370e0e) (w 0x1e0c3bc856d0f8d 0x1ce41038c030522 0xdc3be803b0e0e 0x1ef4548855880b7)) (q (w 0x35043bd408d8f02 0x2340c681ed036a 0x1df402d825f04f6 0xec01b8707040e) (w 0x2f6c489405980b2 0xb2c07e405b8be2 0x81c02d85a2811b 0x2343c1405b806e))) (q (q (w 0x1c1c02c805b0ada 0xec10380370e72 0x1c2c2b68796806f 0x28fc51485ec80b3) (w 0x293c0b38c450592 0x1cc3be84db04fa 0x5c34c803d0eae 0x35543c1405b806e)) (q (w 0xd2c17386770596 0x9f434c805b0426 0x12843bd803b0e0e 0xec01b803d0e0e) (w 0x16c042877a811b 0x84c317869900d2 0x9f401e82ab147e 0x16e01b803b0e0e))))))) (q (q (q (q (q (q (w 0x136c31787ad1981 0x14c42a803880d3 0x4143c1844b0ef6 0x19dc16581c903ae) (w 0x1a4109834b05ce 0x1df401d8707007a 0x95c0bd8037135e 0x9f402d808d0436)) (q (w 0x306434c40398d32 0x15b433b89af0436 0xb9c3c182c91c0a 0x1c1c01c821506c2) (w 0xb4c13e80370076 0x2a5a01cc037007a 0xb2c264859d0816 0x15b42b987830ef6))) (q (q (w 0x2cec3f385a30d8a 0x139c00b87570e0e 0xdc01e80390eae 0xdc01e82d30076) (w 0xe666f803c806f 0x284c62183fd0505 0x2c9a029c9b50a7e 0x16e0c68baf16da)) (q (w 0x316a034ca330e8d 0x216621884b07a6 0xa5a046c53d15bd 0x412d40979712) (w 0x30601381e68003 0x3f64ec81c906f1 0x4c2e882fd1295 0x19220dbc3790247)))) (q (q (q (w 0x70e16c872b113e 0xc6408f89d510f5 0x2dc20f3cd5b002e 0x20bc20d899d099e) (w 0x10cc34081550e96 0x90466688070efe 0x556120802f1b56 0x93e1208dab005d)) (q (w 0xc2408f83ed1399 0x1dfc20d81550f4e 0x90412784330d02 0x26c418a8cea82ab) (w 0x2ffc43d81e7110a 0x356c00b8309023e 0x2ef20f3c03d08a6 0x63c544424f839a))) (q (q (w 0xbc3a58a4a84ab 0x21ec5ff8a8c84bb 0x5543d0825d002e 0x1dfc08f83091ab6) (w 0xf40fd81e684bb 0x97440381550f42 0x1c41af84f483cf 0x9842b38a0708ee)) (q (w 0x2acc1f285a104be 0x1d2435e802f0882 0x1e9c0a5874b0f12 0x37437b87c507da) (w 0xe3c12e880703ce 0x356c08f81550f42 0x29920f3c77f0612 0x11dc3d385670b0a))))) (q (q (q (q (w 0x13f427d83e507da 0x52c0f384410886 0x1dfc1c7825d100e 0x1e846ad8309023e) (w 0x37920aac5a102aa 0x79e2cd847b0836 0x123428482170c69 0x11043cc83810722)) (q (w 0x106c41785910b6a 0x26ac3cc425d8e86 0x9742ce84b9099e 0x1684162877b03ce) (w 0x5542b7802f0482 0x1dec20d8cb483cf 0x5542b782410b36 0x9be108850684bb))) (q (q (w 0x1e6431a8659002e 0xe3c1c8827708ee 0x110c2ab85530702 0x5542b7879d07da) (w 0x1e7412e877b0a5e 0x79c47c81550ade 0xbc0d88abc84bb 0x116c08c863484fb)) (q (w 0x7ec20781fd0e4a 0x7d43cc827d007a 0x5542b7877b03ce 0x15bc3a18b9c8233) (w 0x7ec01e802f02aa 0x7d408c8a3f100e 0x5542b781e70f32 0x600082568233)))) (q (q (q (w 0x79e01782c50481 0x4620fec5a11821 0x2e8433e8ccd027e 0xbc1208a2b0866) (w 0x1dec08f8d5b03ce 0x90213ec1550ade 0x9f4127c02f049e 0xa9c6d2811884fb)) (q (w 0xa362ce840d1742 0x90413e8823049e 0x356c0f38743005e 0x93e0aa856f023e) (w 0x79c3a1828d0481 0x93c01d88231ab6 0x47c0aa856f005e 0x7ec5ce803c84fb))) (q (q (w 0x1e6408c825d194e 0x356c0f387430482 0xec41188070612 0x5542b7802f049e) (w 0x9f412084cf023e 0x46614f88ae805f 0x1dea08fc5930831 0xaf4392415585a6)) (q (w 0x1a7c640825f133e 0x45c08a867d0c2a 0x46449482ab0226 0x6c43ed4119805e) (w 0x19f20f3c02f0232 0x2f343cf81131136 0xbc39282890286 0x3640aa865904be)))))) (q (q (q (q (q (w 0x13c56c81b70d3e 0x1cc3ae4143805e 0x5ec0d485a103d2 0x1f6c0e681431246) (w 0xbc08c81e7007a 0x6dc12c41438d3e 0x46402781431902 0x13c0db4119805e)) (q (w 0x252c07e85d0809f 0x183207ec02f015e 0x2a0c07e81bd001a 0x27bc0178c8104b2) (w 0x3204541825901fa 0x267c40940fd805e 0x20442fb86110582 0xaac145880f022e))) (q (q (w 0xb6415e872c8287 0x125434286610272 0x97c08c856b058a 0x36408982ab01fa) (w 0x1f6c49489d90286 0x97c08c856b005e 0x5a4049413981fa 0x6c401e84ab0c7a)) (q (w 0x1cb416e81f50396 0x125401780c104be 0x44c01d86610b52 0x4e407e81190ad6) (w 0xa2200fc01f01b2 0xee06c80fd0076 0x7c01d81cd1799 0x22bc09c802f053e)))) (q (q (q (w 0xee1dc80da803f 0x4e400f81c9009d 0x10544a5401f805e 0x454009819108aa) (w 0x4642b58753022e 0xbc00f8e0b1246 0xb1442487da8127 0x454069894b0822)) (q (w 0x7c4918e0b022e 0x1c9200fc093005e 0x1722049c6fd0ae6 0x153400d83ed0b86) (w 0x14f42ab842681a7 0x28bc1d585290a5e 0x7c2248065005e 0x7c2be801b01b7))) (q (q (w 0x122c41740fd84be 0x216417f8455128e 0xf942d288510a7a 0x194017803701fa) (w 0x288c22a40fd803e 0xbc08cccc310a2 0x3f607e801f00ca 0xe842d2827701b5)) (q (w 0xdc04984270afa 0x46206dc01f01fa 0x7c032802f04fe 0x32b400b40fd81b6) (w 0x4e622a80db0233 0x208c0a585730e0d 0x15cc31a41438126 0x127c00941558c46))))) (q (q (q (q (w 0x6344168ba501ae 0x9ec0498143002e 0xbfc22a813904be 0x4e600f80db0892) (w 0x31418c882d05d1 0x34c21083df07ba 0x109c06d8017006e 0xe8429683ab01fa)) (q (w 0x7e00f802f0272 0x36e33585730cf9 0x55400b82cd19f5 0x4fc0a4857d01b6) (w 0x1ebc2248143028a 0x26ea07ec065026e 0x340c4884139858e 0x244416081370276))) (q (q (w 0xa8a09cc0fd0272 0x5a609b8143813a 0x3f40b482bd01f9 0x6460a5878282d3) (w 0x5a409c872d092a 0x4e44118494836f 0x4e60b481b70ad6 0x5a630a856b1021)) (q (w 0x208c2b581910e59 0x6de29e85248323 0x265a04dcccd0135 0x139c66f41bd801e) (w 0x79e00584dc8397 0x173a120c4d916f1 0x2ae4028424f8b3e 0x9765198ab480a3)))) (q (q (q (w 0x6ba13dc8c50669 0x115c081417182e2 0x6be150821c8207 0x14a10ec1cf13f1) (w 0xe4c0fe40539466 0xd60af803483fb 0x79a13ec1bf03dd 0x44401a41e7801e)) (q (w 0x4464b8877a806b 0x233c31a428d87ca 0x3ec0fd8203007a 0x2b0a148c1f51096) (w 0xa34148829f88aa 0xb6412f82690f3a 0x19f437982b905b6 0x7c01787250f3e))) (q (q (w 0x4540b481130272 0xba146c065022e 0xa44f84291853e 0x233c31e81f10406) (w 0xa7e22e81f5031e 0x7e40a780530c79 0x7c148829f007a 0x19408b811502d2)) (q (w 0xbc146856b0e5a 0x7940398764829f 0x15ac2d08095093a 0xcac198801883f3) (w 0x1e0a148c4830602 0x8940518a0500e2 0x7e41ad816f049a 0x3ec14884fd012a)))))))) (q (q (q (q (q (q (q (w 0x142c2d0845d1096 0x5a400a828b005e 0x15343a88117022a 0x172c2d7825f01aa) (w 0x17f42e085b70bd2 0x1a1416d82b50b66 0x1b043c680650226 0x15ac39682dd04ca)) (q (w 0xeac61983e280e3 0x35401784550a5a 0x385204ac01f0df6 0x1e0c21f8443064e) (w 0x25403883e507c2 0xb7415a82650b5e 0x8406a814f05b6 0x1a143a8872d0272))) (q (q (w 0x1bec3c686c10226 0x19400f828d0ad6 0x40c0fd816e80e3 0x28141f183f108be) (w 0x170411283f50146 0x16dc2d985cb0c0e 0x35467189e30332 0xb7416c82b50042)) (q (w 0x1e3403887ab04d2 0x1cb434286fb0d82 0x142c00f828d0ad6 0x44c1458139005e) (w 0x45c08a8169002a 0x17d43d5407180ca 0x12042078186812b 0xecc051824d08be)))) (q (q (q (w 0x20ec2ff85e90bb2 0x108c1df85db0606 0x1e0c051c32b087e 0x14bc2a98557034e) (w 0xf7c1f083ab0a52 0xbc28587ab012a 0x5a42d880150272 0x1a1406a8117022a)) (q (w 0x563c680650226 0x67419680b91035 0x38c0708423077e 0xb7c44e86d71282) (w 0x1b042d882810cc2 0x4e467188450f1a 0x194089868501aa 0x563c18071002a))) (q (q (w 0x1c400a825f1089 0x2114032401580ca 0x116c4b840b980e2 0x4e405c82810ef6) (w 0x542b5867d00e2 0x1dea038c0650226 0x1c4088879d07da 0x4e400a856b0cfa)) (q (w 0x1bca00ac0650226 0x22bc03240718fc6 0x8400f8071002a 0x26a43c14015803e) (w 0x1e742b587aa8173 0x5600a849481c3 0x38e3c285730e11 0x1bfa081c3ed07bd))))) (q (q (q (q (w 0xba088c7410ae6 0x23fa0a7c01515ae 0xbc213852904da 0xeac1f7801f0986) (w 0x1f342178ac68333 0x7c0178281029e 0x20742cc419d802a 0x7e62ab82cb0a5e)) (q (w 0x7c26181991409 0x520ccc54d0892 0xbaa0fcc25f03f2 0x23601782cb011a) (w 0x23421383ed03f1 0x10a046c7af002a 0xbc29e814f033a 0x2341d74043802a))) (q (q (w 0x274507408d802a 0x23600a808d0582 0x67600a82c11af5 0x283c0ce81cd1455) (w 0x14bc6ae419d802a 0x1ebc01784270fc2 0x35720fcc25f033a 0x5401781f90a7a)) (q (w 0x10c65a842683f3 0x4e420d87af03f2 0xf1c0514043833a 0x32c2f38557034e) (w 0xf8421f8443083e 0x55406d8553140a 0xbc285816502c2 0xfb406a811101c6)))) (q (q (q (w 0x109c1f681988147 0x32e0ce8043029e 0xeac294852f0145 0xfb4065857d140a) (w 0x130c0468139005e 0x53c2138449003e 0x6743d7819d0086 0xeac08187ae8087)) (q (w 0x7c261844901aa 0x155c02180d2811b 0x9a404685290a5e 0x130c0218093005e) (w 0x2b6c42c4043803e 0x11541d58a0507ca 0x214429e87cd0a52 0x130c2248043084e))) (q (q (w 0x10e00a801f005e 0xc442cd836f1799 0x23629e848b058a 0x14ec00a82c50085) (w 0x1a2a00ac0150086 0x103c376404391ce 0xb142cd40a38dea 0x36e207807c8197)) (q (w 0x7e00f80150041 0x19c0398d3d0079 0x40e46086a681c7 0x4463c1856d0e0d) (w 0x23a09cc4a10e85 0x7245f58b8d00ca 0x53e70289af007a 0x1de20cccb1713f9)))))) (q (q (q (q (q (w 0x275c3ab419d8886 0x676236819d0886 0x67409b84170255 0x1f3c5a183d50666) (w 0x6642228455096a 0x1ed41f2803d0702 0x141423b81d50392 0x8d416881d7039e)) (q (w 0x53c2b280371c0a 0x12cc09c412b891a 0x4ac17f82fb0e02 0x86c0e482ab007a) (w 0x4ae0eb8e05135e 0xc9401e802f011d 0xc9422885831c0a 0x1d0a047ce050256))) (q (q (w 0x2a02095c70108ca 0x2fba047c08f03ae 0x14f466189330b1a 0x381404782c5046a) (w 0x163410f408f83ae 0x4e629e88411266 0x38143e784b50329 0x75c0e785050392)) (q (w 0x14a403a82ac829f 0x16340a783c90752 0x73c281855b0a0a 0x3414440414f83ae) (w 0x62c0a741958c0a 0x4e40e48b2503da 0x53e0e781d7011e 0x6660088bf500f1)))) (q (q (q (w 0x66400981950e69 0x159429f838100ce 0x3e40ac41958316 0x38140a781950ffe) (w 0x14140e48b2503da 0x73c0eb808f0272 0x1744057894a81f3 0x8a465282591936)) (q (w 0x7240f6818b01f2 0x168a047c08f039e 0x1abc04780af805e 0x23c22884b11c0a) (w 0x23e0eb81c91c0a 0x194a07cc7d10e0d 0x7ba09cc2930ce2 0x914096414f9952))) (q (q (w 0xb1454c859c825b 0x6660da8196832b 0x676004800d00f1 0x21a093c1270d41) (w 0x10c3524087802e 0x7860f086e08087 0x1bd439382690f45 0x87e20787a283f3)) (q (w 0x2772112c7630f02 0x50a11ac62f188a 0x1dc0724143857a 0xac3e187f1002e) (w 0xae45781370286 0x21a0a1c3d30a95 0x21e09b834b0bf2 0x9161bd89531889))))) (q (q (q (q (w 0x1d7a146c2090f75 0x572148c6a100e6 0xae438a429f9066 0x1e52150c8710cd6) (w 0x402156c76309c6 0x40627e84f7071e 0x1bda15ac3170ebd 0x2ada163c6e10ae2)) (q (w 0x6ac164c34f085e 0x2a342bc42d1805e 0x1b141688ab105a7 0xba63a583e50116) (w 0xc3c6a881b513f9 0x6ac3a589311122 0xba43d04301805e 0xb4c38742e98602))) (q (q (w 0x6ac01789311562 0x15c4346870107ca 0xbc16486c505d2 0x1d2a164c3c50356) (w 0xba169c7010ae2 0x24436f42e9836a 0x110c1c083910a8a 0xfbc0a28301881e)) (q (w 0x6ac01780170af2 0x1b14203808b078a 0x6ac180802e8613 0x4a2180c6c5078a) (w 0xc3e13f81298992 0x5240a58b970ae9 0x19ac140898c862f 0x15e418b85710dfa)))) (q (q (q (w 0x6ac0a58145027e 0xba18bc6c50116 0xb4416481ab0252 0x232c0f6412985a6) (w 0x354094825f0446 0xfbc2bc830f058e 0xb4c168802f0602 0xc5c36284070116)) (q (w 0xba40d582c90612 0x14541ef41298612 0xb463f782da8593 0x1ebc2be8bf30741) (w 0x216449883ff0126 0xc1420d8129199a 0x1bea169c48d0616 0x15b439642e99602))) (q (q (w 0xc3418289b48603 0x14fc1b28310860b 0x82184c0650252 0x20ba00dc01b006e) (w 0x292187c53d0b1a 0x296094801f08aa 0x19dc38f81510c5d 0x15b432341098212)) (q (w 0x118c02c41518cc2 0x1942d08445089a 0x1c9c1c7871a862f 0xc96453801a8647) (w 0x19409483130f7e 0xcae4588702864f 0xcb63a9856d0e01 0x542198c5a116e9))))))) (q (q (q (q (q (q (w 0x52c22043339282 0x1c3c1c7834b0dfa 0x10e44978623060a 0xce4088830b061a) (w 0x26b2182c41b0656 0x2a74335813f0836 0xce40888701060a 0x11dc18b8a388617)) (q (w 0x19409483178ace 0x65a185c30b0816 0x5c13f81b50bda 0xccc00d433580ca) (w 0xccc54b83348667 0x194094841b0616 0xc1454e866b027e 0x102c19c81110e02))) (q (q (w 0xc2e54b88a6860b 0x6c032840b060a 0x234421043058252 0x3f4187870705a6) (w 0x14f402e841b089a 0x2f32199c129060a 0x14321a0c4c9112a 0x292199c01b0666)) (q (w 0x216413f848b0682 0x258c32383ff158e 0x10bc18787070d1a 0x14f4380801b0666) (w 0x2962058129060a 0xc16094840b0681 0x3f42108de50ef5 0x106c18782d3060a)))) (q (q (q (w 0xb4e05285730252 0xce4182c96302a1 0x1944a888a70222 0xb4c094801b0812) (w 0x10c4257843e861f 0x106c1f2830f1562 0x444052856d065a 0xb7c079430f85a6)) (q (w 0x159419a80f382a2 0x4a420d8951061e 0x102403280a50ada 0xb4c08883390816) (w 0x15b420d80f2861f 0xb4c0888339014a 0x229c19a831681e7 0x102c032801b152e))) (q (q (w 0xc5e079812905a6 0xc2425785b50479 0xc5c55883ff0862 0xcac088830f01e6) (w 0x2942b682d3065a 0x6d46d640a58836 0xd3c1fe83ff13fa 0x3ce032832d1562)) (q (w 0xb4e02c817f0671 0x5441f284031646 0x4a403280f30656 0xc2419b82d28613) (w 0x54409480650656 0x18f2079c3e501e6 0x6a169c6230ada 0x122c19340f381e6))))) (q (q (q (q (w 0xe2184c01b114e 0x6a01cc3390b42 0xc160888339060a 0xb4c11e806b12a5) (w 0x44419c82090416 0xc3c071837e861f 0xcac1a385a10072 0xe603283090672)) (q (w 0x158402c83251311 0x291429f8445089a 0xd3c20980390622 0x19419680f30b42) (w 0xc2c18240398252 0xe409480650036 0x28ec183819681c7 0x147420c81b50bda))) (q (q (w 0x28e422683350aca 0x3cc01c80e3002e 0x2940948065065a 0xe6052812915ae) (w 0x10fc22183891a49 0xa540208170814b 0xafc1494041852e 0xb8a071c69905c6)) (q (w 0x38e071813705d6 0x38e071820d05c5 0x4dc488820d14a1 0x1dc01989a281e7) (w 0x82462885f70067 0x38c07982c31306 0x9b44f140e3826e 0x4a610d801e81e7)))) (q (q (q (w 0xabc38d417193c6 0xfcc4ad42958ce6 0x33544d988a0852f 0xdc16688b2860b) (w 0xc1e01c85a2859b 0x286a184c10712d1 0xdd43e2430b84fe 0x13fc258430f87c2)) (q (w 0x12da18bc5030a0a 0xc960df82ff05f6 0x142c4ef432783c6 0x27604e82a6865b) (w 0x1be68a857f00dd 0xcce018836b12a9 0x1c1a19ac9710f49 0xcde33b871f16ae))) (q (q (w 0x1bb2059c44d0165 0x65c00b42bb8576 0xd061c889808673 0x1caa1a1c8f50b45) (w 0x10fc65a83e51082 0x19221a2c9e304be 0x189403b8963002e 0x1a3c033819f0722)) (q (w 0x217438d87230e3a 0x1c7c01380291762 0xd2e3fb8afa8053 0x168c37e80d10601) (w 0xe0419181150422 0x67c409807f00f2 0x1c6c38f80670092 0x1fe22e8029120e)))))) (q (q (q (q (q (w 0x15b410880d10e59 0xc8c2d180170c4a 0x67c32483810722 0x241c38d871f12c6) (w 0xc8a0cfc45d10ba 0x341423b83811006 0x16ec2ef817508c6 0x241c38d84970e5a)) (q (w 0xd2a0bac45d10ba 0x1924312801700ea 0x19c68289410722 0x109438f80290e32) (w 0x67c37e85a302ea 0x19c336891100fe 0x1c6c38f868f0a16 0x42a03fc45d120e))) (q (q (w 0xa438c86fd0586 0x15b4556872c8217 0x241c2d1807f0216 0x3545a8407f88ba) (w 0x14b43718baf0436 0x236c40983b913d2 0xa403f8723089a 0x2b12014c71d0d1e)) (q (w 0xe443f5407f8a7a 0x5d656b872a8217 0x1de20cfc3ed07b9 0xc063b587950fe6) (w 0x3ba1a5c0091549 0x3be16e82d903ea 0x30f21a9c3131139 0x1544197435b831e)))) (q (q (q (w 0xd2a138c27104ea 0x13bc4f2427581b2 0x8ec2d7432f887a 0x8dc29a423b8b12) (w 0x345411d84bb08fe 0x154c0d3847d1a4a 0x19bc33286790f82 0x69e2b4841d0a62)) (q (w 0x19b401b82630cd1 0x69c1fb8d2504e2 0x15a433786650cf2 0x19ca0d3c41d0a62) (w 0x1a0a0d3c1a709b2 0xfb411f4237912e 0x1a0c2bb81a7046e 0xfb433a41a78cee))) (q (q (w 0x154a11bc6770d06 0x19dc0d38237065e 0x1de20d3c6830a62 0x7ac4c74125824a) (w 0x9b41b441eb80ce 0x8ee51e87a0846f 0x8fe36d89650ec1 0x2c411f8a6b005d)) (q (w 0x1dc2131c0370466 0x5c3d087610c5a 0x1a8c27884bc84e3 0x5c1318271065f) (w 0xd2e5ff877084e3 0x10fc212833f0f51 0xcbc138877f0696 0x13c43408263002e))))) (q (q (q (q (w 0x2a841cf426384c6 0x103c22187a10702 0x6ac01c87a707f2 0x139c0a285a3005e) (w 0x1b6c13186a3132a 0xe2a131c7610efe 0x98c394827702b6 0x15ec5f887a884e3)) (q (w 0x155c50b852f0556 0x1d8427385a3005e 0x9dc1fc82710f42 0x98c394865d0db6) (w 0x98c4d0872884e3 0x1ca2197c65d0696 0xd2e36d82630fba 0x40bd8ceb0d45))) (q (q (w 0x1b6c0fd834b04be 0xe4131872902b6 0xd244aa41fb8ec2 0x110c239838102f6) (w 0x26c43c98313090e 0x1dc435183ef02fe 0x1b6c3b081fb0f42 0x7ee131872902b6)) (q (w 0x1ea40fa8d5f0f25 0x171c03780b50302 0x1d843b880990496 0x1e243a486bd0d46) (w 0x99c017815b0db6 0x1ca432e81fb0dee 0x1e9c197823f04c6 0x7ec37b81c504e2)))) (q (q (q (w 0x1b6c13887a7047e 0x98c394865d02b6 0x7d4577406f8efe 0x1ba05ac0d111be) (w 0x2cd4630406f802e 0x83c16d872882b7 0x165447241c583ea 0x1cec1f7877083f7)) (q (w 0xbac0b086a30cba 0x1bc63f86390ec2 0x584107823a82c3 0x35e415582b30d02) (w 0x1bc3b089450e52 0x1ba0b0c77f0ada 0x1da468f41c5838a 0x82c037423b8556))) (q (q (w 0x1ea414c823b047f 0x13fa11dc5a302c2 0x1da44438bc30392 0x13040378bc701a2) (w 0x82c131c039005e 0x1ea4145806f0476 0x1354057416182c2 0x1c842d6423b8f36)) (q (w 0x1e843bf85a30072 0x2ba0b0c71102c2 0x1bc0d48161037e 0xc5c4a987a084e3) (w 0x75c1a380670533 0x114444a88f1039e 0x1d840378051157a 0x1bc05785a301ba))))))))) (q (q (q (q (q (q (q (q (w 0x1e9a138c2710efe 0xcbe20783ed060e 0x6ac14781c504c5 0x1e820e2c7110b46) (w 0x1dc43b081c5065e 0x5863bf827102c2 0x19743948d070d01 0x1bc0a2814b027e)) (q (w 0xbc58f81aa838b 0xd1c14c87608357 0xbc06e8895032e 0x75c0e481cf0efe) (w 0x168c03788f100ce 0xbc55681aa81bb 0x1c4408286810b46 0x3fc037874b173a))) (q (q (w 0x3743bf81c502c2 0x1ea4111823a8357 0x1ca415387111406 0x82c10381c70f42) (w 0x3fc06e81ab03ea 0x1bc3bf81c502c2 0x1e8426c876081bb 0x6ae262831682c3)) (q (w 0x138c0da87a10f26 0x1bc3b08d1f09b2 0x372037c23f01ba 0x9ea037c06f02c2) (w 0x1a8a06ec177090e 0xf6467c406f80de 0x2dec23b81ea82c3 0x1c6c0fa84d90726)))) (q (q (q (w 0x1c9c43482090c4a 0xdc363820b038e 0x1b1c0c68c57038b 0x35c14441eb806e) (w 0xd0a11dc0370026 0x8fe01b81eb005e 0x9403c820b1809 0x248c04985a284c7)) (q (w 0x8fc0f588f504c6 0x98e01b86c7031a 0x1cb2138c20b0ba9 0x147c0e488a30b32) (w 0x20b422286fd185a 0x204c5ec8bd70182 0x6340f68c050352 0x8fc0f587250d8e))) (q (q (w 0x1c9a060c0370e4e 0x902147c6251912 0x7d414788670626 0x1c6c13187270d8e) (w 0x67406080370c4a 0x1ee443440c184c6 0xdc363818d0182 0x1a3c035871a8183)) (q (w 0xdc0608625006e 0x2f3461c87268183 0x8ec0e681c90062 0x23d40d485d50e4a) (w 0x111441681eb003e 0x8fc409822b175e 0x63438c81ed180a 0x1b1c06081c5119e))))) (q (q (q (q (w 0xb8c4f940c1806e 0x1ba0e2c6490e3e 0x194a11fc3131762 0x1ac37440eb81d6) (w 0x365431d42418c42 0x1044290890484c7 0xa8c10d896e851f 0xdc373825f0362)) (q (w 0xdc01082e71496 0x282214cc2070582 0x6e419f8299005e 0x30a2197c037177a) (w 0xdc40081c70a7a 0x87445943438582 0x876160803705d6 0x1a9431d81490f01))) (q (q (w 0xd2e14c80168693 0x10ac04689ad0ac1 0xf4422a858d0836 0x342414781b70a7a) (w 0x4dc214892b050e 0xd2c1a182a3043a 0xaec01b82c1065e 0xa8c10d842904be)) (q (w 0x84197834b0686 0xf2a046c2c1006e 0x60427281e90352 0x1d8c0368b5e8303) (w 0x6de6aa87a480db 0x1ba0f4cba700dd 0x142c19f421d8a5a 0xaee402806e851f)))) (q (q (q (w 0x1ba160c0cd00dd 0x51c3d1432f8a4e 0x81c105863b0e56 0xaac0f981ed00ea) (w 0x1dca0a3c6a5054e 0x86c19fc24d01aa 0x5ec37c86a50552 0x7b20a3c1471252)) (q (w 0xb14070434383ea 0xb6a013c02704fa 0xa9c15580270686 0xa9c15585a31186) (w 0x9c161813c804f 0xaf435282a70e56 0xaa40a387f7054e 0x2ba013c2ad0e9e))) (q (q (w 0x18ea09ec18b0fa6 0x1a9409e807707f6 0xdc0c5872b0686 0x9c15682ab0466) (w 0x168a09ec2a70012 0x2ef430f4147855a 0x184c1138027028e 0xbc505413d827a)) (q (w 0x1d8c09e87f50f3a 0x9e154802708a2 0x63437c833f0d49 0x9c0e781ed02f6) (w 0x6fc154821b054e 0xa741058c6c804f 0x7f209ec74f004e 0x1cac51e891f0dd6)))))) (q (q (q (q (q (w 0x1d8c09e87a3040e 0x1d3c013829d18da 0x184c03b863b0d4a 0x4f601380490162) (w 0x7d410383fb0e55 0x1d3c352819d1476 0x4f415182ab004e 0x184a09ec63b037e)) (q (w 0x12409e8077022a 0x1fdc017413d804e 0x51e0068009003e 0x4f40a3893f0b45) (w 0x1d430941fd8e9e 0x384505422780ee 0x4f43b1879d011a 0x4f449f80ae8467))) (q (q (w 0x110429183d6815f 0x1e540bd820112f2 0x1be406a8341049a 0x282c00f821b0452) (w 0x1dcc49f879d00ce 0x9f63b187810722 0x9400e835d01e9 0x5ac2cd83e51676)) (q (w 0xa7420684430c26 0x7c07080490226 0x1e041c88a0b04fa 0x18ec3b186a50f3a) (w 0x89c11980af0692 0x1ba00ec13d03fa 0xd14371402594da 0x7c396821b0452)))) (q (q (q (w 0x1a3c2d180930ad6 0xfb40ba40498e4a 0x1c9c7048624815f 0x1c6c38c840f0e76) (w 0x22a42d18093015e 0x1a3c48880490836 0x12638f88f50e3a 0x11345f2883f0e4d)) (q (w 0xe4404886248127 0x110c39388a90702 0x2be38d84d9087e 0x192400b8093120d) (w 0x1c7c38e80af07de 0x2d8c19184428127 0x2afc01c40af8052 0x1c741a085a30e46))) (q (q (w 0x3d42cb862481eb 0x192400b80290e36 0x1c7c1f683ef0e56 0x1c7448880490126) (w 0xe0405a40f58d1e 0x10fc221844d1152 0x1924393817f0e46 0xf400b8b95081e)) (q (w 0x24c07a871b015e 0x1a3c488871f0092 0x53424a40498e3a 0x17456b40938072) (w 0x15ac33040af8a7a 0xeac4e140b58cb2 0x125406a821b0a4a 0x8a405780710042))))) (q (q (q (q (w 0x1c6a07ac01f0072 0x84c4ae413d838a 0x103c49d813d0c56 0x2d40a283ef16ce) (w 0xf400b8aa30aba 0x7c03884950172 0x3545a88200827b 0x63c08b8168829b)) (q (w 0x5340d881f3178a 0x86c06e80fb027a 0x1c424a8021045a 0x7c01c8229015e) (w 0x278c03840f581ea 0x7c10d8495027b 0xa0a0b4c25f0042 0x31e42cc416b802e))) (q (q (w 0x8a42b18169058a 0x7c07a851f0072 0xbfc41780ca82d3 0x7b40fa810082eb) (w 0x3ec05c85a10362 0x1d942b5875c8203 0x2d40a2840f038b 0x2e407d8101002e)) (q (w 0x121c245809302ea 0xf940b4847708d6 0x3d428f82ff0072 0x5d409e4101803e) (w 0x158412f848b0126 0x8410d81010aca 0x147c17f80390452 0x1fa049c01f01ea)))) (q (q (q (w 0x74c2698b9d02d6 0xbfc16280cb0b32 0x15ac3c7407f811a 0x32e0e283191866) (w 0x18f413082b905a1 0x186430e86310c4e 0x44c4f183310092 0x8241058c6901f6)) (q (w 0x6c40cb8207039e 0x86c1f780b5002e 0x71405c85c70196 0x8a4010807101aa) (w 0x7c01c80af092a 0x3541f0809308aa 0x2bc065849500e2 0x8a4010809308aa))) (q (q (w 0x2d2065c01f0072 0x4dc0c88145090a 0x2bc24a80b90196 0x4e2049c09308aa) (w 0x2be09b82530bf2 0x1fda065c20714a1 0x1c646e082090066 0x2bc06587f10306)) (q (w 0xada057c14b026e 0x5c1298139057e 0x1a7a057c14b015e 0xf405780931836) (w 0x3ee075864881eb 0x3d406580e30fe1 0xae0158137015e 0xa4a057c01705c5))))))) (q (q (q (q (q (q (w 0x5c05780cb810e 0x38e06582e2815f 0x15207ac2090ba9 0x6cc03a81bd0826) (w 0x266202ac52d035a 0x1a3407a81019156 0x9fc057802b0d4e 0x126441340f581c6)) (q (w 0x15401b822b1862 0x60c13f87d700be 0x30422a80370e32 0x3d40a5820903ba) (w 0xdc3f880e3015e 0x1fc4043819280ab 0x4f610689bc81eb 0x5a604988650b45))) (q (q (w 0x1a340b480530201 0x4f401580550d4e 0x4dc05780e301ea 0x33429f89b48203) (w 0x3363e6805308aa 0x1cb40668abb0e4d 0xac080814b1046 0x38c07a813d00aa)) (q (w 0xc2015c137015e 0x13f202aca410bc6 0x73c53040af89b2 0x98402040cd83a2) (w 0xc3a020c1a10442 0x20d2071c0c907de 0x13145a084510456 0x38c32b80d717ca)))) (q (q (q (w 0x1e3c2e7887f0be2 0x4c01b872309be 0x1cfc273803d0316 0x82c62b40f589c6) (w 0x1e3c2e780f50203 0x139c01e84e309be 0x173c273803d0ffe 0x3d627184df0f1e)) (q (w 0x155a0b4c85500dd 0x1494037416b9202 0x60e294806e82eb 0x1ba0c8c52b00dd) (w 0x142c2a34193889a 0x6ce28585488343 0x114a0dec7f700dd 0x147c03741c58a16))) (q (q (w 0x84e291806e83fb 0x1ba113c51d00dd 0x150403742338a7a 0x9f61da806e84a7) (w 0x1ba14ec3b900dd 0x142c11842298452 0xaa629f806e8463 0x1ba116c22d00dd)) (q (w 0x142c228422b8456 0xae62858914856f 0x1ba168c94b00dd 0x27b403743238f7e) (w 0xcfe53e806e8663 0x1ba19dc50b0675 0x2cc40374343970a 0xd26595806e868b))))) (q (q (q (q (w 0x31821a5c50b173d 0x3204037435f8a16 0xd963ed806e86c3 0x1ba1b4cbcd00dd) (w 0x3404037436b99fe 0xdbe5a3806e86db 0x1ba1b9c9cf00dd 0x36140374379959a)) (q (w 0xe4e57e806e8717 0x1ba1cfcde900dd 0x142c55e43a19b0e 0xe9e54b806e874b) (w 0x1ba1d7c50b07d1 0x2b5c03743b592a2 0xeee28586c48773 0x22a1dfc9e900dd))) (q (q (w 0x142c390408b8a16 0xf1e3e6806e878b 0x1ba1e4c92900dd 0x216403743cb8b1a) (w 0x6262858188879f 0x1ba1e8cbb500dd 0x14c03743d395b2 0x17602e806e80a7)) (q (w 0x1ba091c12300dd 0x13c03743d59c16 0x27e285809e809f 0xb2017c50b005d) (w 0xec037402d8a16 0xf5e522806e8077 0x1ba163c50b058d 0x2cbc03740b38166)))) (q (q (q (w 0xa6014806e87c7 0x9d20adc50b02b5 0x290c03742758a16 0xb5e16b806e87d3) (w 0x1ba024c04900dd 0x24c037407f80fe 0xae015806e8127 0x1ba02ac50b00a9)) (q (w 0x142c0b5406f8952 0xfc66db862482d7 0x1c321f9c7df0e1d 0x2ba1fac70309be) (w 0x138401e40af871e 0x1c1c207870287ef 0x4fc34f43f98e1e 0x1cec31043fb8cfa))) (q (q (w 0x100e04686fa87fb 0x1bb2202cbd112c5 0x101e334868b027e 0x191434581450dd9) (w 0xba617485a28813 0x101e20381370bf1 0x5c20389350dc5 0xeac0ba44078812)) (q (w 0x10260c9805082eb 0x2760b182bf0139 0x110c083839107e1 0x287a0b1c3ed0fc2) (w 0x58e0b1871f1066 0x18ec3b1839100d9 0x58e47b81630f02 0x139c0c980150b45)))))) (q (q (q (q (q (w 0x161a00ac76300da 0xafe3f0806d802e 0xfc638f883301dd 0x58c1c08015057e) (w 0x166429781fd0042 0x73c0e88109007a 0x85c10a820b038e 0x10cc267824314ee)) (q (w 0x90c1f84015905e 0x1f2466c4163996a 0xfdc3528cc102f6 0x237c0b1863b0f3a) (w 0x71c0e88109007a 0x7d410b82150416 0x10cc20d84cf0486 0x133c121802114ee))) (q (q (w 0x64200ac015105e 0xbf417f847b02ae 0x23a43f041578022 0x55c29783c7011a) (w 0x543a787390042 0x73c1b140158486 0x133c00a859d02af 0x1ebc069844282c7)) (q (w 0x1fcc49f4191884e 0x840c885a31226 0x2cd41c08bf50212 0x7241e3816302d2) (w 0x16741e08dab0596 0x133c1988243002a 0x123456a8508802b 0x10bc1e581cf10fa)))) (q (q (q (w 0x541dc823306d2 0x79c5234015899e 0x13a40088069146e 0xbc2c180388213) (w 0x58e00a82b70b46 0x1ed410580171551 0x90c0b189f50062 0x133c084882f091a)) (q (w 0x26a018c015051e 0x82c3da803d09ce 0x12340188a770a02 0x542678109105e) (w 0xadc46f81588063 0x36ac70281c90072 0x5426780310b3a 0xc40ab835e8063))) (q (q (w 0xbc2d14109802a 0x820b1c01502af 0x90c4b988f1029a 0xc41af8109039e) (w 0x64600a8221038a 0x251c0f3c52f0aa9 0x4ac3ce859504d2 0x58c0c8803d07ee)) (q (w 0x133c2818477058a 0x54018835f039e 0x19b46ba89728257 0xb3c155828f0256) (w 0x54018835f039e 0x58e48882d88257 0x90c09586fd03c2 0xb3c16282ab051e))))) (q (q (q (q (w 0x4ae00a803106be 0x42426781c9062d 0xc41af81cf0256 0x5c0e14109802a) (w 0x1f2c0fd852f0556 0xd7c0e7812b099e 0x5414781090062 0x1b448882430042)) (q (w 0xc41af82cf0212 0x29c2018c015051e 0x2854389406d94ea 0x156449f41098d4a) (w 0xe04579412b8b46 0x3c41387388323 0x122c1e7400b8016 0x70e2198138801f))) (q (q (w 0x10cc0f0c2930d31 0x2a410e41c38386 0x2a61ec835d0186 0x17941a683570b69) (w 0x1ec41be8005007e 0x125c20386e50d56 0x1bea002c38f09b2 0xef420e8311152a)) (q (w 0x110c1ac838111fa 0x1b943778cb5130e 0x17bc01086e7080e 0x1b4188403f8326) (w 0x64c2f784c10662 0x1be4418803e80db 0xba201fc19301ba 0xfc061c6f109c6)))) (q (q (q (w 0x8406780050dea 0x8cc448880883f7 0x1b0a149c4c106e6 0x86410886e30c06) (w 0xe44068862103ea 0x20c44c584430702 0xfc37881fb0526 0x1b9c20380050dea)) (q (w 0x1bb401080cf0dc2 0xf6c20380a2800b 0x2d5201fc0050042 0x9f41b7800917ca) (w 0xfc2f784890622 0xc6437881930646 0x8437380050626 0xfe0b58762800b))) (q (q (w 0x1e0c31e81851239 0x101c05186e8819f 0x25540e2827a8147 0x712068c4870ed2) (w 0x7c40f68201036a 0x34670280d082d7 0x5aa0fdc8310145 0x103c32d4219831a)) (q (w 0x215c13787a484fb 0x24fa137c381030a 0xc4215fc91307da 0xb2e2008a330666) (w 0xbf6383846707f1 0xc8e31f8c2b15e5 0x302199cbf90ead 0x8c317434d93f6)))))))) (q (q (q (q (q (q (w 0x6fc0e282008047 0x9420f8c1ed03e2 0xb2a100c38112aa 0xb2e44689550752) (w 0xbf21abc39115e5 0x85c04240f981f2 0xc3424582b885fb 0xa84487872c8573)) (q (w 0x4a60948248861b 0x1c9a1aec25f1199 0xa8437e435f8296 0x12e427d42a1861a) (w 0x1a340a28646861b 0x8be117801e86c7 0x1bb21b4cd750e0d 0x1d5a1b7c0370062))) (q (q (w 0x2e41b9c77b1416 0x2aec3be40b986de 0xdbe05c87830ef6 0xdba11ac2350ead) (w 0x34bc3be42998532 0xa643d7836f8ef6 0x14bc0c140b98172 0xdf63498a4a8533)) (q (w 0x1aa21deca0b0e5d 0x157c39943cb850e 0x1b221e7c2f505e2 0x83c58d41cb8396) (w 0x7d4155876887b3 0xf6e13482dd1112 0x1a421f8c2bd0ba5 0xbc40cf43cf879e)))) (q (q (q (w 0x11dc0f3419f85ea 0xbcc17887b083cf 0xfde3a287370e5e 0x72a200c4c514ad) (w 0x104639782f305e2 0x20d43eb822b05dd 0xfbc062864b04fe 0x10041a883dd0b62)) (q (w 0x1b9420882f505e2 0x1a441fb8737079e 0xef43a042ef8e66 0x1cca177c2ef0126) (w 0x1d321dec737033e 0x146a177c3bd05de 0xef617782f505ee 0x212c36484db0e89))) (q (q (w 0x1d34325827f169a 0x67c06283e507de 0xbc439985b107ba 0x67e1e786e505ea) (w 0xbd639e84e30e5d 0x15c401780510dfd 0x11a41de43dd85de 0xbc42d880c507ba)) (q (w 0xadc1e786e505ee 0x104417a82ef0e7a 0x67c39b42ef8d22 0x2ca4313419f85de) (w 0x168a033c0670e8a 0xe44033419f833e 0xbc41bb837f0f62 0x168439b818d05e6))))) (q (q (q (q (w 0x1b940cf82ef0e5e 0x1a4439781cb079e 0x22a033c2f305e2 0x1bf41dd83c50b7e) (w 0x208401c8571006e 0x67e22e82b700a2 0x72e3c1808d0e3d 0x58e15081630091)) (q (w 0x1bcc177c19317c9 0x138c26f86f50de2 0x168c01b86e909b2 0xdc37489650d86) (w 0xbac0b2807885e3 0x7bc0eb8351031e 0x65c0b4839303da 0xa1c00b8207036a))) (q (q (w 0x2fd42824197806e 0x6960d2870e850f 0x96c16d81af12f5 0x7d416e825f04ae) (w 0x77406081bf03da 0x6920d7c18d10f2 0x1ae42b8802f033e 0xbc0c68100833f)) (q (w 0x96e2e4840e84af 0x27a16ec1450f05 0x1db2179c02f037e 0x353a17acce9191e) (w 0x7b217bc02f098e 0x97c0bd82e70d62 0x8842d08cd5049a 0xd4601b84d90dea)))) (q (q (q (w 0x136437a80d50035 0x169c10e4377806e 0x28e416b841302f6 0xddc1a8806f17ae) (w 0xa2c01b84d90dea 0x53216bc83d0b9e 0xd4610e81ef0436 0x28e40108413036a)) (q (w 0xdde37485cf00de 0x8840b5cb5102d5 0x173c16b86e906ee 0x24c2d142d7806e) (w 0x2e008800a86ef 0x1c1a1bfc5cf060d 0x18bc3c1877d09d6 0x7a21dec71f0d32))) (q (q (w 0xb7435341e98326 0xf3e0a3806485bb 0x64c1e881e7065d 0x92c10d817b003e) (w 0x1bc2d141e78492 0x105c58f83068497 0xddc0cc85ed039e 0x33e40b1432f802e)) (q (w 0x3c412f80a70962 0x159c0de8013036a 0xc4410e848b04aa 0x102c20984170552) (w 0xd0c3fa82fb069e 0x58e1c58193074e 0x60a092c1250ed5 0xadc11583110552)))))) (q (q (q (q (q (w 0x62c009888714ee 0x82c1a78413031a 0x1ffc2008be50202 0x159a0c5c4c50f96) (w 0x5740fa825f0596 0x1df41ec8487066e 0x168c51e85f11226 0x1d5c31780170072)) (q (w 0xc140c980f084ab 0x1bb414f80d5109e 0x1c1c082801b0baa 0x13643be86990cee) (w 0xa7e48985f10eae 0x7ac3768a15032d 0x6c12f88e102ba 0x19dc383869903ba))) (q (q (w 0x7ae48985f1002e 0xa7c0fa820f066d 0x5c26c877d03d6 0x88c08841eb8eae) (w 0x18bc0f585a30f5e 0x221a14fc13b04aa 0xe9a1a1c4c100da 0x8d42d58301068e)) (q (w 0xa7c1a1877d04a2 0x168c08887af0776 0x18bc12a806b03d6 0x6c3ab87390d32) (w 0x6d40a741eb8276 0x64c1ad87f500f2 0x34143f98794829f 0x8d43f98262846b)))) (q (q (q (w 0xa7e3f9876284ab 0x94409d801b04aa 0x9543f986a484ab 0x53c128813b0036) (w 0x28f20a7c1eb002e 0x9442218705078a 0x2a2c3af42558276 0x6c12a862b0ec6)) (q (w 0x1fca12ac1eb0276 0x6c09d81eb04a2 0x1e8c2138a3c8603 0x9540a7829f0602) (w 0x7ac09d801b04a2 0x6841d48b34829f 0x2894472806d0b3a 0x1d3c27484df057e))) (q (q (w 0x1c5c260833e8343 0xdec2d18347084e 0x106c17282350342 0x98c1c8892f0e76) (w 0x4ec00d86a50c76 0x245a11ac14f03d6 0x30606080c5055e 0x7ac1f6813b0885)) (q (w 0x188212ac01b046a 0x18cc4bf83e10182 0x3060ee84e306ea 0x145c169806d02a9) (w 0xb4a131c6290b46 0x30413185a3177e 0x30ac1c886230c36 0x6c11a83ed04aa))))) (w 0x53c0f580170276 0x183 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121499123901980838),(2,581888040229869106081342677015),(3,9298280512273448853643),(5,13087801377),(7,9335174024612338540658),(10,139104395083831),(11,1425561),(12,12470512452569527910470),(13,1523798),(14,1116995523670302840),(15,15704932475),(16,1491030),(17,684626314170916880),(18,842266599142613106),(19,9150643509288452178040),(20,1058451475145834560),(21,9298280538107340922913),(22,1134990677236408344),(23,15704481907),(24,16980516919),(25,53199193144131744341041287),(26,8892118859784725340299),(27,1581239),(28,16711630971),(29,950343094393421938),(30,1425454),(31,9298275969085026713656),(32,166076904860040403977992385416869901115438),(33,1116998272918429726),(34,453131393597983050157349142554),(35,106115422945456),(36,105563586183232),(37,16108044410),(39,6936818045460558168178),(40,129207784399023),(41,75264524642091273383190642),(42,9187564043224569217139),(43,102816082608270),(44,1135033562417815654),(45,127008761110703),(46,134155587002482),(49,9335174031757284933784),(50,138554170097787),(51,67),(52,136904701403248),(54,9335137998015349407858),(55,131956629979247),(56,1135035761172635702),(61,1080947479962918993),(62,1080992565912625264),(63,76473745668177118855872626),(64,16107036719),(66,9187564043223495475352),(67,12953296929),(68,65288783350142316842197135),(69,102262836715550),(70,16980123835),(71,1121528811051483319),(72,1139543212648169617),(73,136904902140018),(74,138555109113945),(75,594267439663528263936800940082),(76,12215058455),(77,1139547611097399374),(78,869297542957056145),(79,6899902032168378056819),(80,9150639005139001606187),(81,131953609867318),(82,1010196854678518973768973959200),(84,1103506163989913714),(87,508963939007717424),(89,1058472916428152946),(90,1135035759159369752),(91,63475173277808086433841299),(92,128655813894240),(93,16616891588724640790009755555990806549),(96,9150422815862804316239),(97,9298194943330705072182),(101,106113073422369),(102,8117522252870723018904),(103,1134986279256817693),(104,9335174030110903107699),(105,8633941019887362056281),(109,594281947880172779264639885344),(110,136905372786914),(111,9150666026731597938720),(112,1135043461243691128),(113,33551270554512861903970329),(114,102816082436238),(115,131951596798041),(116,864774697848676383),(117,83567246057496),(118,864793391291850816),(119,8707628891697737826336),(120,129207784415407),(121,4464503909245218185241),(122,1035928527058886687),(123,37178933583177474428526617),(124,1080969476168679482),(125,105563317084184),(126,128655343706145),(128,132506923163814),(129,1134986279256711183),(131,1116998272918601785),(132,74960263545397611826970679),(133,436897547668365329),(135,58639802121816479986286624),(136,138550948356192),(140,1040432681274720409),(143,9150688557930921828506),(144,1085473625417654417),(145,6899906522572792053874),(146,126454038577241),(147,131953945608225),(148,1053909936528351254),(149,9150638969949931634744),(150,990879889489084564),(154,101709188136992),(156,85772107784223),(157,10470162465),(158,9187347839653445312657),(160,12885540897),(161,138555110105305),(163,1053948977983152251),(166,69823804655128730717798431),(167,9150666026735558140048),(168,1135009370880303128),(169,614090801897562876594272870432),(170,1053944577050763280),(171,15704416366),(172,15705358458),(173,1139547061341519987),(174,7084387479603508609056),(176,74055451198996003905839258),(177,616565172479390381502434238578),(180,1062978720179241074),(181,69821960124851941001281558),(183,10847144907794660253702),(184,8633630217082751082527),(185,74958713915297235095257118),(186,134155586125907),(187,136905372786896),(188,1819509228529057826),(190,16107126831),(191,3800425643785433899033),(192,56826413068072139926716430),(193,134154512908402),(194,1134986279256858705),(195,12027736546106405347334),(196,1040427732331274355),(197,132506923229359),(200,941305654273114137),(201,129208120270962),(202,139102986395826),(203,1117021913157673074),(204,1058472368484516015),(206,9866182799),(207,72544035516921804626026611),(208,344406966280491766691430820188926188904527),(209,292766415130451997),(210,1080964527627829306),(211,9150287690829002579996),(213,8892389116445841547434),(214,7158165463548002771082),(215,8671010148974031396896),(217,138554908508275),(219,76171181577312615805476893),(222,7158178972145177116786),(225,139103053217825),(226,15705333875),(229,102812659482688),(237,864776898751496253),(239,1085496716571312273),(240,85772107784222),(241,71031550081329405268262944),(243,69820004526785198222139414),(244,9298276035065321767026),(245,837755302866714720),(248,8523238031952899784819),(252,9150666030035837517881),(253,136355549462582),(254,134705409581170),(256,1121523312620601425),(258,72542264228618128427761696),(265,124808731189362),(268,1040432131049119859),(270,124258908258418),(271,74962255793747676921192480),(273,16980467889),(274,1117024657037000736),(275,134705409843314),(276,102816619585650),(277,100617327632498),(278,102816350888050),(279,1053944579601088635),(280,102266796662899),(281,139104933027954),(283,806210857444040729),(285,74960558986074154649862278),(286,1135039059975954544),(287,1058472917166080071),(288,819734300642762767),(290,5313171260464685465614),(291,8596727727235715833911),(293,131956630044786),(295,126459004706894),(296,16107307089),(297,139104664330354),(299,8892371075658985463923),(301,74960263513862518293872672),(302,1121528813870080175),(309,851247403742150682),(311,623997041889021602946918129745),(312,1085494516138827951),(313,139104395853873),(314,6863013050369298194547),(316,132506923630737),(317,127558852821201),(318,72541157423973705854484504),(323,8892393609601316421777),(326,129204361502859),(327,139104395731059),(328,131948911910927),(329,9335174030111171690610),(330,864776895597092923),(331,72845455022299458979495961),(332,115460667252850),(334,14161174642),(336,1135012671697158205),(340,136905641074802),(342,136354877866095),(346,1080990361923018823),(347,15436898419),(348,9298280536464919437427),(349,1139547609016713330),(351,1117021357898145879),(352,1099002566376079474),(355,837769594504372278),(356,4538417004474047815702),(357,9187564043225710067856),(358,9335169500118231785624),(360,1017928977057505394),(363,4868360195032029868987307983626262),(366,138546786869273),(367,1134990677303369817),(368,3800466176182080118798),(369,12886147105),(370,9298275991627162722397),(372,1135009372893462582),(375,1085496718316134514),(376,106111060295734),(377,56523997470041351178379379),(378,6899847931241844432921),(379,1139523417076097139),(382,9187564043223495278737),(385,14794739153262386675778),(386,58337164568266199873568790),(387,16711630958),(388,1116998272918601778),(389,1121523313090437255),(390,1067415241476407344),(391,274852008419498889360626147350),(394,127008760193063),(395,72846488553457116522078378),(398,1121523314298642585),(399,75264155684704996470218931),(400,13423403142),(401,47153715423740624011264028),(402,129205704024239),(403,8670811983985437507616),(404,16980222109),(405,138550948356174),(406,9298280541962477576307),(407,9187514476687478636654),(408,139104060350578),(409,10201276494),(410,76171181577333509076549661),(411,7084387479603508543505),(412,1035927981665894553),(413,1135044009322422387),(414,136903225057464),(416,3800466176182080233489),(418,68311208710241123220471862),(420,846779544618819698),(421,1139547060938694771),(422,127006479409216),(424,38386042722847886800662100498702589983),(425,896269657999597593),(427,3579060206900091232273),(429,9150666051479267565703),(430,101716704370720),(431,8855301908088200896543),(432,842274297670066290),(433,837753100084658209),(434,846779546565165170),(435,7859033637662647066764),(436,56219293795595763088351261),(437,138555109695602),(438,1098993770350174322),(439,131957099806816),(441,15704473696),(443,136904902066286),(444,1058449279075934322),(446,106115422871582),(447,136905305669818),(450,797228948567482399),(457,1058472919582457970),(458,9298095841595022508138),(462,131951059804241),(463,7651319838),(464,1139547610761543794),(465,1134992874514653262),(466,846779546498056307),(467,129208120066162),(468,14295900304),(471,1139547060938743923),(472,138550948356203),(473,1522279351851835410),(474,1099007517198532722),(476,139104932823154),(477,102262836715616),(478,9298239982625782628448),(479,124257096065138),(480,139104395952285),(481,9298239962829606887517),(482,1116994970424598617),(483,107214867447922),(484,842273747041992818),(485,9150454355355323572376),(486,106115221397657),(487,1135035761978138747),(489,846779546565034098),(490,102816619380850),(491,1121520566325100658),(492,9187564045425672986799),(493,76473450479681260552118304),(497,8671010165468115255410),(500,1058448729051324530),(504,1058452027854946479),(505,8855301948774091194429),(506,128655343607866),(508,1080966171056357408),(509,1053928081825996833),(510,55011437891656403468599327),(512,132506923385007),(513,869297544634531894),(514,569507427775127598982613950489),(515,12214255649),(516,1058472918575865970),(519,508960090113040416),(528,128655343706190),(531,1117021362931589240),(534,9297861653862831333457),(538,1139532215182966941),(539,36573806509518714615291935),(548,128655343706142),(551,15704383574),(554,15705358563),(556,1080947480969617497),(557,128653061865561),(566,15435948079),(567,819718359335002163),(568,139101174235281),(585,544983388365709337),(589,702645111263797276),(593,563009333223710749),(597,292764765259030545),(599,138548935098401),(607,1116992773347090489),(609,1053944579600900150),(614,138553901383804),(619,1135033560136122456),(630,36876406899304394916298784),(632,106115422896285),(633,36574175444400737622622240),(636,126449676247070),(665,1085494517279613073),(668,13724918087124272185396),(679,837753101829955608),(702,1053944577587634200),(705,132506923581627),(711,12550815901),(713,136355885326525),(715,129204361502862),(727,1842027226665910306),(730,508960090381475872),(732,14499591248083033849922),(738,7158178974346951868550),(739,436896997912944662),(740,136351924822074),(742,562985691509047322),(743,16108011631),(744,124804368777350),(746,1040432681274704047),(747,139103993307323),(749,14942313105852063088706),(750,15052993570294320398402),(755,3187027),(757,463919145969901590),(758,15772238001),(760,15435948128),(761,138553901154415),(762,138546787590233),(763,80273610948638),(765,1135039055748030576),(836,106115490054319),(855,15705358447),(873,1080966173405634672),(898,136355548889177),(907,1116994970424639603),(950,292764215704543257),(983,128655343706208),(985,15436038257),(986,121510599205058),(994,436897547735801887),(996,1085497268072161446),(1001,1058448728514674830),(1002,4464621029226963279897),(1003,828762948495417479),(1004,58639839069354975732777094),(1008,544999333096513592),(1012,8486011236745889906720),(1016,12886081569),(1017,544988887064903712),(1018,129207784300683),(1021,544997684231733304),(1029,80273610948694),(1030,106663165255814),(1032,1134987379708313724),(1033,864771402066083904),(1034,80273610948704),(1036,10884029409635961733186),(1039,139102986444960),(1040,102262836715598),(1042,1035933474257379361),(1043,7084207325725359611937),(1044,139101174358176),(1046,1040432131183337622),(1047,139103053611202),(1048,136351656386614),(1049,1116998272918749241),(1053,14315123807345938333762),(1054,16107036702),(1059,1117025214511497391),(1061,1121528813870317752),(1062,1062978718233223343),(1067,9298280537558256320614),(1070,126456722677824),(1071,139104395731104),(1075,1044962120432017583),(1076,1040432130981970062),(1077,15435948062),(1078,15704383518),(1081,8389550190),(1082,139104395337758),(1083,105564794118208),(1084,15503745190),(1087,15435948118),(1089,1053905541636317214),(1091,1117025214578606256),(1093,842274297670213779),(1098,15772238013),(1100,544983387358937113),(1101,562985691307573277),(1102,436896997308817433),(1103,544999332425170969),(1107,9298194943326745714759),(1110,37480390175748646505087004),(1111,12550815898),(1115,1135043453391888414),(1116,6862706752261812838422),(1117,1116998272919207993),(1118,131957099716687),(1119,5756032712776511356943),(1121,97311141625888),(1124,128655746220065),(1127,1040428282691068039),(1129,69823804902845401920643094),(1131,6272586602632224104499),(1132,1085497266260017296),(1137,76472675203001665288863776),(1138,1139544862318485724),(1140,1116999922856960055),(1143,544965794837291033),(1145,6530935611199318589472),(1146,128655746261056),(1151,134698295296056),(1153,128101225529400),(1155,126456723005504),(1156,15704383535),(1157,16108044399),(1160,12886179873),(1161,15704383584),(1165,131947905556510),(1168,684627416971264024),(1173,106115422830746),(1175,436899746691670033),(1179,75264155500039268061233230),(1180,1000285777286411089550051131417),(1183,136355146301551),(1185,139104395854000),(1187,16980541660),(1188,121502545149984),(1190,138554169589871),(1194,1121528813870252208),(1196,8486367013419199496217),(1197,72845455022300008735309849),(1199,436897547668422673),(1200,4464621029226963206169),(1201,436896997308620825),(1202,8187928623),(1203,139103993348301),(1205,1035927976698904626),(1208,563003285641101341),(1214,869297544769020057),(1215,396364600662482975),(1221,8188125263),(1224,1040455771018903687),(1228,8389509179),(1229,436884902009831449),(1234,1121530462130856089),(1240,396364600662286361),(1242,1121528812595069073),(1243,463919145969926223),(1244,3800425643785434095647),(1252,1121530463808970968),(1261,7301964596778011540718563023716422),(1265,391843957598208031),(1269,468430992672743503),(1274,1121528814205984976),(1275,544971293066526745),(1277,105565397712943),(1280,8560036900521772703815),(1281,562985691509030944),(1282,396364601467789343),(1283,123616834470152191827386402),(1285,8188158031),(1286,132506654998729),(1290,4243142982560129671199),(1291,544988885588344857),(1292,8486367018367001821209),(1294,896264710197075993),(1295,8892393607393635139616),(1296,132506721837198),(1304,132506923434160),(1305,136905372786883),(1306,544983389170819097),(1307,15839289450),(1308,15772434634),(1309,7158129430352400441490),(1310,8188207183),(1312,1121528813870399688),(1316,139103993299131),(1317,106665581437103),(1318,7718420539),(1320,106115422879904),(1324,132505111371936),(1327,103366643630131),(1332,108807788399861599707005000),(1333,129205569806490),(1335,1085474175442182319),(1337,1085473625686147217),(1340,704545),(1343,495447091603677254),(1353,4538426026516776935446),(1357,1040455772226904199),(1358,121509458231453),(1359,66496823744058005826723980),(1366,16980467869),(1368,1121515617918664857),(1376,139104060407965),(1390,76473745654662473696542925),(1397,128655075172406),(1400,55011880739619910470516768),(1401,436896997979717657),(1405,1058448728716075162),(1410,873801142450143366),(1414,292766414929133593),(1421,1121528814138876080),(1427,11745411214),(1437,16644243545),(1439,8523413684425008275478),(1440,1117025214578606255),(1441,114912589840528),(1446,1040432681274695830),(1447,6567734513308464062525),(1448,91812912316438),(1451,292766414593564689),(1452,6272586602631016144947),(1472,563003285641371677),(1475,102265051004955),(1490,824256600088977543),(1492,7158178970498392998043),(1493,436899746691678225),(1495,127008760971398),(1500,4464548962835624099857),(1503,1139547061341700271),(1505,139103993348271),(1506,102816082509966),(1513,1058470170803527855),(1514,702630267856855070),(1518,7158165463547868733606),(1522,132506923581615),(1524,15906234534),(1530,1085484072456175761),(1532,83569393999950),(1538,96768768655499),(1542,129208119345182),(1547,4501298320399858393117),(1552,977396031527518352),(1554,1134992876326101023),(1557,702640713217220636),(1562,139104596238397),(1566,1117024664487215270),(1572,129758144053387),(1576,103366643802259),(1586,106115422945455),(1588,103366643802266),(1589,9150404784419448447030),(1590,8670843516337842946223),(1596,139104597418171),(1613,102816284008587),(1615,132502896591014),(1618,842274297670353043),(1621,4612231017210057261081),(1626,544988887400505376),(1635,3800466176182080233497),(1637,1139543209896444061),(1638,139104932995265),(1639,9187582063123052830896),(1642,517946396499173398),(1643,102264782405655),(1649,391843957598109727),(1651,4464575984431777832985),(1652,292766964819157017),(1655,129207784399002),(1656,6442901527),(1658,4612230989720387510304),(1661,869298093920878737),(1666,463918595744325646),(1667,106114617417881),(1669,130307631538351),(1674,122408351372412926619615298),(1678,1139539910891790493),(1681,4612240012313207701536),(1683,837770698042949747),(1688,76171476923422911161360416),(1697,562985691509096480),(1700,1121528813869990059),(1706,562982392370028573),(1715,16980467899),(1736,11677941839),(1742,9297807599672186568736),(1752,55012581810496695578968118),(1755,9150404794861318774800),(1757,4612231007314452414493),(1760,102816082436235),(1767,941305654340493343),(1769,8854941606371364626482),(1772,851246854389030944),(1784,4464575989931483717654),(1789,806192165813674015),(1798,616563962704912443743230885952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082559 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa54022818b0841 0x35437480370e36 0x1a5400b801b018a 0x9aa022cb870e06) (w 0xecc2cd85710a26 0x61c53480030a5e 0x17a42f08bbf08ba 0x176c18185b90bfe)) (q (w 0x34c465a841b083e 0xe6c02283e107be 0x13a400b813b072e 0x19cc3818759029e) (w 0x1d8c1f6862b170e 0x19c00d81eb0182 0x3043b183ed0886 0xe0f5813b0036))) (q (q (w 0x11041f2809b0745 0x11bc29c40458886 0x35542978239134a 0x33c30482b30b16) (w 0xf9c21d809b0bb6 0xe5c3ac854d07ca 0x306033862b0736 0x106c04d8add1561)) (q (w 0x3044b8843f0eca 0x1cc433980450702 0x63c0ce8012808b 0x88c62481ed03de) (w 0x242c060c1b50992 0x11043d983a30b46 0x1cc402282510ebe 0x4ec00d86950e06)))) (q (q (q (w 0xc01c81eb002e 0x136403480c0808b 0x5c2d185cf117a 0x109445f8bd48183) (w 0x28f41e1414f8206 0x4ec12884410182 0x61e1058b1a8183 0x19f211ac94d0be6)) (q (w 0x8d4212867b030e 0x10b468285a309be 0x82c068414f829e 0xadc5f2878e81a3) (w 0x138c00b83b901a2 0x168c022800309be 0x30400b841b029e 0x7ac0018039008a))) (q (q (w 0x82c4a140d18036 0x11dc28889ea829f 0x27d428085390c66 0x355425c858b0472) (w 0x53c06784a30566 0x186c31885db0c12 0x30ac1c883830c46 0x11041f583e70702)) (q (w 0x6c06080d1087e 0x15340f580170276 0x19c02280030072 0x1a541ab8640808b) (w 0xf643be40c18d32 0x259451e8913007a 0x2143be40cf8b46 0x5740fa820304be))))) (q (q (q (q (w 0x1de4067871f066e 0x1ac01c8d0515e6 0x2ec08e40d18036 0x2d5c586808303fe) (w 0x168a041c067055e 0x1c7c06780bb8be2 0x1ddc38381050106 0xe441c683870d6e)) (q (w 0x1162067c03901a2 0x49401e8659030e 0x341427384df09b2 0x194c1c885a30886) (w 0x30401c806b019e 0x1ae00d813b008a 0x1d940418ccd0e35 0xe744b883970736))) (q (q (w 0x1acc3818b8715e6 0x1d5c5fc864f0eb2 0x11409d801b00d6 0x1ac191867680d7) (w 0x1ae022813b0036 0x33e38f827702b9 0x86c1108299113d 0xdc37688ef04da)) (q (w 0x1e041ef83ab019e 0x1ac59d8af30e0e 0x4ec02280c10192 0xeec03640cf8036) (w 0x1de42d181110f5e 0x1ce41f085eb06ea 0x94400d80c90eae 0x20c42f871a81a3)))) (q (q (q (w 0x1d643598703170e 0x34c461583970736 0x33c12880d10722 0x59c09d801b0182) (w 0x20e022806b1676 0x20c329895f0c9d 0x11409d806b1676 0x14bc472815480d7)) (q (w 0x37c41ba8a690b46 0xe3c00d863b07c2 0x802041c4430712 0x189431982af1186) (w 0x20c01c8ccd1316 0x10b420f85db0bfe 0xe241c1843f0836 0x1864064844304a2))) (q (q (w 0x185c311861b0c62 0x1ac317862b0046 0x19c00d813b008a 0x22741ba85a280d7) (w 0x246c43a86a68107 0x33e0b2813c8183 0x202a068c0f50b45 0xe4a07ac345077e)) (q (w 0x6e401c4105882e 0xbcc0ce8bc4823b 0xb0c0dc83a4827b 0x5561068726829f) (w 0xf20aec2b512c5 0xfcc6744167905a 0x83403541eb8e4e 0x1a8406381eb060a)))))) (q (q (q (q (q (w 0x33c02240c78e1e 0x10340b2881e83d7 0x3fc063865b00d6 0x88433f86a1036e) (w 0x31e08a810d0e1e 0x1a840638c170e4d 0x884369810d0cfe 0x31e37a81150e1e)) (q (w 0x1c9c12c825f0345 0x1a8405880ab006e 0x43433f81150e1e 0x1d7c6f8877c8347) (w 0xe43d1876f01aa 0x1e4435081150b46 0x1df20d1c1a30dea 0x6de33f86a1027e))) (q (q (w 0x31a0d1c5cf0345 0x68c05880ab105a 0x31c040803c818f 0x31c059890a818f) (w 0x2cc00f40c78346 0x31c2d180b10da6 0x22ba058c1150346 0x12943cc40b3837a)) (q (w 0x106c20c8347095a 0x31e0d484450b16 0x1e94063811d079d 0x87403780250576) (w 0x14bc05883490556 0x2400681bd0306 0x1292063c29d0022 0xd1c2568799028e)))) (q (q (q (w 0x6a406385930832 0xd240c1844500de 0x240de821d004a 0xa74058800d0022) (w 0xa74125821c804b 0x4c40ec84b0818f 0x47607881b50816 0x92c0d1cb51175d)) (q (w 0x1bd406a898b0f22 0x24063821b0456 0x31e350876f0ebe 0x9b432d8bc3002d) (w 0x1bd44f186f50f46 0x1dbc10d822b03fa 0x8f401c807d0d42 0x1e8a0ffc025018e))) (q (q (w 0x6b432d4201886e 0x34008825f04ee 0x1bd43f080370e4e 0x8740c987910402) (w 0x1d7c14e852f03fe 0x1f4350877d0ede 0x9406380390f46 0x1e4410086f483ff)) (q (w 0x7fc0c183b50456 0x94063803900fa 0x1d7c3b7877d0d42 0xcd433f4025853a) (w 0x1df4093897d011a 0x7e4136865b0462 0x1e8c121802504be 0x1a8410d89e30e0a))))) (q (q (q (q (w 0x374c3b740c78ede 0xd6440c816e8307 0x66c18d8319075a 0xf84502843f0886) (w 0x86c3c385c7049a 0x5be03381dd01aa 0x49e01281270461 0x2594369808d0bf5)) (q (w 0x5be3b7816f007a 0x51c2fd81bf05ed 0x11ac0a641478022 0x1e4412880e50312) (w 0x1dbc0a3898b0886 0x1c9c133865b002e 0x1d7c3be86a102de 0x8c410d8183004a))) (q (q (w 0x1c9c133865b1562 0x158c1f2812702de 0x31c0c1825f0aca 0x86c01280110486) (w 0x31e350877d0ebe 0x1dbc32d80e30b45 0x67459341278efa 0x51e10c818d0412)) (q (w 0x1b4c093801701a2 0x1bd401b85c50e4e 0x943af86a1018e 0x31e004800d0022) (w 0xdc38783f3012d 0x5be05888ae812f 0x1c9a0cdc2310049 0x97c3b681f505ce)))) (q (q (q (w 0xa440c1865b03ca 0x1f6437a80170d42 0x86c0048011001a 0xf415381a90102) (w 0x2c41528c510162 0x7e616285fa8353 0x2f1428c84450299 0x5f401e85a30b9e)) (q (w 0x1bd40fc876f0d42 0x86c06385c50a5e 0x4400481a902de 0x2601280b1001a) (w 0x111c3cc811d1471 0x51c3c882b70a32 0x2c40938017012e 0x1a8401286d30ebe))) (q (q (w 0x31c29780a70436 0x240cd80370e4e 0x173c0408166801b 0x1bd40418442812f) (w 0x39c0a28727006e 0x1a843af865b024e 0xc3a053c77d0ede 0xdd41f040c781aa)) (q (w 0x49e06a8443023b 0x31c09380870e4d 0x1df43b786a10ebe 0x5e468a8baa818f) (w 0x2a74096815f0c6e 0x1e1c35d87a50572 0x19c3be87270296 0x9941308aad025b))))))) (q (q (q (q (q (q (w 0x60c12f83cd0e4e 0x31c1f2870507d6 0x1d7c0588011017a 0x173c36980a70efa) (w 0x2438782211216 0x46350876f004a 0x49c39381eb0e09 0x4433f81b7182e)) (q (w 0x1a84387875f0442 0x29c00b877d0ede 0x4601280090da6 0x4437a80d7012d) (w 0x2436980a7001a 0x2436985a3004a 0x19c41d400d804a 0x9603385dc8023))) (q (q (w 0x29204bc0671a29 0xaac1e9406780ce 0x2c608983c8814b 0x242a063c1e70b45) (w 0x6a0a3c5cf0812 0xdc4fd414d8516 0x5be01b834c82cf 0x2bca09cc13903c1)) (q (w 0x8bc2d14179828a 0xe041c7839482fb 0xc2d183b10886 0x26da001c28b0f06) (w 0x1fcc1c48383115a 0x1984001811b087e 0x1e342a682770bea 0x1e0c3b280370e5a)))) (q (q (q (w 0xc1a001c28b0036 0x256c3d5411b8516 0x5dc3cb41838702 0x1e940c180391316) (w 0x52c3b28381071e 0x198416f80370e5a 0x1cb414582df0f8a 0x71c2ea419b806e)) (q (w 0x6a600b827f10d2 0x326a08dc5f30235 0x1f5c4458013000e 0x215a0dbc01704fe) (w 0x7d44338477015e 0x117418e85d50642 0x1f5c0db87150236 0x1e0c3b2875304fe))) (q (q (w 0x8d43d240af802e 0x1d94183811b89b2 0x1984067872c836f 0x5240a2814b0c7a) (w 0xe40db8d908293 0xe1423941b78eca 0xc643d2885712aa 0x103c26683810626)) (q (w 0xb7c0a281791362 0x1e0c01e80170cc2 0x2bca0e3c7750d4e 0x103c22e814904de) (w 0xb7c26b81490eca 0x78635387750cc2 0x55a0f5c02f0125 0x17cc19782b700a2))))) (q (q (q (q (w 0x46e08d876482af 0x97c2b3846b0311 0x1d4c067872d03c6 0x21340fa830c83f3) (w 0x4f41a381151476 0x6fc0fc8103048a 0x168c3a980510812 0x71c0a481e10236)) (q (w 0x1e0c3d2838f0d4e 0x168c0f5825d0eca 0x40e3b281c70236 0x110a08dc40f0f49) (w 0x40c1f2840f04de 0x5240f0815708ba 0x1d9435381b7038e 0x5dc26641038f06))) (q (q (w 0x5e420783810f4a 0x2bc074866105be 0x1a9c3ba8103006e 0x1e92057c7830eca) (w 0x19840bc840f0306 0x52c04a8775002e 0x52c57940e98f06 0x692081c0370e5a)) (q (w 0x66c081838f0306 0x52c3b287750cc2 0x1d92081c0370e5a 0x52c0578095081e) (w 0x1e0c35380370e5a 0x2d040eb8a6e827b 0x1eac3a980030e2a 0x1e5c09e87a50296)))) (q (q (q (w 0x1cb407487830be6 0x1a9c3b280af006e 0x84428384770ab2 0x1eac2218381030a) (w 0xdc39680e90296 0x1e0c05780950eca 0xe09e87a50d4e 0x864080822900c9)) (q (w 0x5260c6882d0416 0x204460282111b39 0x1cb40a580d701b2 0x4044a640d9806e) (w 0x63406c81490b46 0x40c09e87a50006 0x1a9c01b872d01d2 0x2bc04a87830eca))) (q (q (w 0x36618785a28007 0x61410882470a0d 0x1bec3c187750702 0x110c05787ab0006) (w 0x2bc04a87830296 0x75c53940e98d4e 0xe040c2850502ca 0x1e0c6838c250886)) (q (w 0x240c2834101841e 0x51413684430702 0x1cb410781010cc2 0x1eac3c186a701d2) (w 0xc37d80af012a 0x278c28a81e681d3 0x9b40bc808307be 0x3543c180170cc2)))))) (q (q (q (q (q (w 0x12bc043872c8107 0x4063c186a70296 0x1dd404180e90235 0x1eac3c187650d4e) (w 0xc37d80af012a 0x37c43cb40838202 0xc37d80d50106 0x1d943c180af0f56)) (q (w 0x168a001c7750d4e 0x13c12c408383d6 0x922027c22906c2 0x25613485570a26) (w 0x552057c52f02e9 0xd7c35040e98422 0x1bf40a5868c8207 0x17c16781328237))) (q (q (w 0x196c15a84928267 0x5160e08c48827b 0x5261c081771235 0x256a0aac3db10d9) (w 0x81c3f841578702 0x5d609b82eb0412 0x2720c1c0bf0621 0x69c33f409d8226)) (q (w 0x2f409941858d0a 0x4ce1fd877a817b 0x66e09f8a0b0ce5 0x4cc0cd83690ced) (w 0x168a099c037080e 0x20943bc419b8f5e 0x46e08d8706834f 0x6de1d683e707bd)))) (q (q (q (w 0x22620e0c25f0491 0xdd44d841c782f6 0x44c52f41e195e6 0x2e04381867313c6) (w 0x3243ab826719aa 0x1ec32941f58eaa 0x1104329407b89d2 0x106c0e1844083f3)) (q (w 0xe203dc07b0ca6 0x168c0ffc1eb1492 0xb7c03d864f09b2 0x7e203dcb3b0ca6) (w 0x8cc14780fb0836 0x150c4da80230722 0x2cec04d86510c9a 0x23a011c65307ca))) (q (q (w 0x8c2ce81cf199e 0x39c01884cf0c8a 0x194c16f8b3b00f6 0x1ee2da80e68047) (w 0x70c417864f091a 0x251c20d85610c9a 0x2cec32982df0046 0xc1c59d402387ca)) (q (w 0x1fc0e68364811f 0x17602e82c50b32 0x3ea003c0070b89 0xb42d1407f8196) (w 0x15204dc0230aee 0xf4092832d0416 0x136427384e301ce 0x8c2bb8b3b07ca))))) (q (q (q (q (w 0x1fc32941c38c9e 0x26e0e1809a80ff 0x168c049889506f1 0x70e11488af082e) (w 0x7e6047809b1676 0x24bc30b89b500f5 0x190432786530c9a 0x259203dcb3b00fe)) (q (w 0xa9c01e81b903d6 0x80608982c318d2 0xa0c2b282a900f5 0xf94100849b084a) (w 0x193c04d808f03f2 0x1ee32980231676 0x6042c181930249 0x16d4039809301ce))) (q (q (w 0x292c15e803d12ca 0x80424d842500f6 0x193c01186530c9a 0x191404c807f0c82) (w 0x2cec04d808f03f2 0x4940c3845a8047 0x138c26f80e7007a 0x8c03dc4d909ce)) (q (w 0x20a011cb3b0c9e 0x454582407f9ace 0x23a003c007115e 0xa041cb3b00fe) (w 0x20e041809b90e6 0xb8c043c0870271 0xee4119805c81cf 0x840e1801a80bb)))) (q (q (q (w 0x20c0118b3b07de 0x80e6a1800283f3 0x44c12f81db05b1 0x1c38f88af06c2) (w 0xc39c80370452 0x76e133889a800f 0x41403981810249 0x292c49582bd007a)) (q (w 0x24c0dc81db0e3e 0x1bb410086770b46 0x1ce402e8003000e 0x8c34c80c90eae) (w 0x20c04781f90ece 0xcca003c0e71676 0x1e0038b3b00f6 0x8e13b894911c5))) (q (q (w 0x1d9c38e88730eea 0x1e8a02ec0370ee6 0x2bcc207838102b6 0xc00387810ec6) (w 0x2a4c44f407b8ad2 0x1ec047c2770107 0x1e5203dc00702de 0x23c092c7630bd6)) (q (w 0x286438f408f800e 0x1ee01b807b011e 0xc03d834b19ad 0x168c01785690ae2) (w 0x92202ec00700ba 0x1be404688bb0592 0x15c404c80210e26 0x22c07b80f280f7)))))))) (q (q (q (q (q (q (q (w 0x22ec041408f858e 0xc03d808f011a 0x8404c85a30ad2 0xeea02ec00700ba) (w 0x15c416e808d06c6 0x17417185a30ad2 0x6340df8c9e80bb 0x113c43f84e7007a)) (q (w 0x9dc276876f0eaa 0x1dcc00d87670e3a 0x287a03dc0370b42 0x20e57984c10702) (w 0x1cac3b180e30d49 0x23c0c88296811f 0x9dc27680a7006e 0x1c03d808f0b42))) (q (q (w 0x241a079c05d006e 0x280207bc03702de 0x6341f0855908ee 0x32413b84e7007a) (w 0x1a643c087570be2 0x1c03d80f701e6 0x7843b1407b80ba 0x78434540f38d4a)) (q (w 0x84079826d0dd2 0x56e003805d00f6 0x8407188b90dd1 0x78438141818132) (w 0xc63585568323 0x335405186e3051e 0x3cc04c81810322 0x1c02e807b0042)))) (q (q (q (w 0x234c357418182b6 0x6461ed81c506a6 0xc16c82ab03e9 0x38c05386e90322) (w 0x3cc04c85a109da 0x1c02e807b0042 0x23401f419182b6 0x6040c881e10e36)) (q (w 0x1ec010805d000e 0x83c636403f82b6 0x1a340f1868f057a 0x21b4273803d19aa) (w 0x1a2c3498695107a 0x26402e815b007e 0xc9c0e5403f80f6 0xf466a87071956))) (q (q (w 0x244c3ab826d09ce 0x26401f87810dda 0x39c02e807b0042 0x13240dd8168807f) (w 0x1ee0ab8af280bb 0x227c29783ab06d9 0x87a0adc277146a 0x1d8c3a7816980da)) (q (w 0x64666387948303 0x1dcc35287630302 0xdc14482708377 0x72e213898b0f2a) (w 0x5e40f2838104e5 0x72c01e80a100e6 0x1c35287630376 0xfc00382250ee6))))) (q (q (q (q (w 0x2c342d7806680e7 0x19e15882db03ee 0x6340c9818b1879 0x2840e5821e8143) (w 0x262c3ca8067007a 0x1c4c03980030ada 0x1afc3c5803f000e 0x19e3b180370e56)) (q (w 0x1ce00e818d00ad 0x6ee16d89391335 0x8a421f841b0329 0xf415581ba832b) (w 0x2c408981bf07a6 0x10fc1c482e5012e 0x1cac35f878b15e6 0xc3b98763006e))) (q (q (w 0x44c05281ba8163 0xe2421f82e5012e 0x1e54039803d02f2 0xc05880e11316) (w 0x1d8c3528067032a 0x1dcc3c586bf0e56 0x19e01b803f000e 0x90c0c9899101e9)) (q (w 0x1ce00d83e90452 0x19d40898b4f13ed 0x1c01180031702 0x1c7401f801b0452) (w 0xed2011c067006e 0x9dc51a83ab11fe 0x296003816f181a 0x1ac297843311c9)))) (q (q (q (w 0xcc450f8bf50aae 0x2c624b84c1146e 0x2c405284f302b9 0xfc033802304ee) (w 0x1f5434e40f5800e 0x9dc05880f50d42 0x19c01180a5000e 0xdc0038959007e)) (q (w 0xfc0338023014a 0x285c2bd87e08163 0x262a07ac5a304ee 0x1c6c391815d8ada) (w 0x2c400180f50dfa 0x19c01b803f014a 0x20c35040a58046 0xc606869d12c2))) (q (q (w 0x20e13b80f502b6 0xa401e81131789 0x29404181670092 0x8c0338037007e) (w 0x2960ab81788107 0x8a400380db000e 0x8a42248421003e 0x2562058c5a3003e)) (q (w 0x8c04180b102de 0xdc01f800700ce 0x19e04787728047 0x1ce227807310fd) (w 0x1cc071807b0ebd 0xe7c033827709da 0x1c01185a101ee 0xc42011c037007e)))))) (q (q (q (q (q (w 0x259c12988151536 0x64c02e83b5077e 0xf843b3405d8e72 0xc6402e877880cf) (w 0x28d41d580670f5e 0x3240ad85a30222 0xfc00387570d32 0x8c38f87810ece)) (q (w 0x62c01e405d806e 0x1d5c26c84e70efa 0xb8c011805d1226 0x64c59f4023806e) (w 0x19e230889880bb 0x172039c4030dc5 0x1b4102408386a6 0x331c37886e9078e))) (q (q (w 0xba4374868b007e 0x23e00380230042 0x8c04784c30b45 0xc0b48762811f) (w 0x1a940c885a30ada 0x20a058c7130ec6 0x217444e408384da 0x3de15a889c8193)) (q (w 0xc407b84790fd1 0xc613680830ab2 0x227207bc26d03cd 0x168c01880f7114e) (w 0x26401080070162 0x23c011803f078e 0x2c621385a28063 0x9b42d181710891)))) (q (q (q (w 0x8404780310162 0x160c10240318046 0xfc20286e90326 0x8434586e90062) (w 0x82047c0070046 0x1bd42bb8073014a 0x23403988bb09e6 0x168c04780710aee)) (q (w 0x8c00386f90d16 0x20c0c040718062 0x1cc6fd81e880e7 0xf6c279813c8107) (w 0x20c09280f50006 0x8401f8007097e 0x20e03880230132 0x8401f800700e5))) (q (q (w 0x1ce03880230132 0x93444e817b047d 0xfc03981e90436 0x1c401180990042) (w 0x23e04680c880e7 0x7b2052c17f0e45 0x2c60df820f038e 0x86c2788dbb0cf5)) (q (w 0x2940108cc712d6 0x84047800304da 0x296673875a811f 0xf405887fb0ebd) (w 0x23c38d875b014a 0x20c039812504da 0x8c04c8021000e 0x2272039c0710062))))) (q (q (q (q (w 0xfc0398c0d09f2 0x1ce03880230042 0x86c041c8bb13c5 0x168c070801f011a) (w 0x8dc00f408f8042 0xc4011808f0b46 0x168a018c07300e2 0xc4352826d0252)) (q (w 0x8c04c807100e6 0xf417786f08063 0x1ba405184e709c6 0x19c3ad407195d6) (w 0x19e136831300ba 0x23d400a83cb0745 0x242401e890b00f6 0x78444e8067087e))) (q (q (w 0xc403880f3073e 0xfc01180210132 0x117c3bc4015800e 0x79c2ac88990926) (w 0xc63c085a304da 0x244c2f88a1d00b9 0x1bb434c826d0062 0x1c04c80150f02)) (q (w 0x39c0118021007e 0x8e5a68d90802b 0x194c328800701b1 0x17ac32b4031802a) (w 0xc41a5854e807f 0x17600a864f0c82 0xb2033c09507bd 0x193c320803100ba)))) (q (q (q (w 0x1b413e405d802a 0x1c6f8865700db 0x193c32f86510c9a 0x47a038c0150ca6) (w 0xdb40558ca5095a 0x96401d892105a2 0x8a400a8361009e 0x348c21f403b87d2)) (q (w 0xc0a8803b04be 0x1904003803100e2 0x5407586530c9e 0x79c32b403180ba) (w 0x22ec18785a31be2 0x1c02e80310c8a 0x193c32086510cbe 0xc600a86490ca6))) (q (q (w 0xe3c30b80910cb5 0x1c22183810722 0x192407586530c9e 0x97c011403b802a) (w 0xb4298855701a2 0x8e00a865f000e 0xb606880a11b21 0xb40a8811307a9)) (q (w 0xc0118b810c7e 0xc406280990076 0x1c320864f0ca6 0x1b2011c0150c92) (w 0x2646f88657075e 0x194432f864d000e 0x540118653006e 0x4e2016c0150c9e))))))) (q (q (q (q (q (q (w 0x8c0168137059a 0xc609385a2805b 0xee32080370c8a 0x18fc1c8809d0c2d) (w 0xec0a88dbb0886 0x194c04386610cbe 0xb40118651000e 0x8e00a864f002a)) (q (w 0xbc016ca0b0cb1 0x5432780150046 0x54011802c8077 0x8a40418644805b) (w 0xb42be801f0436 0xec01186510c82 0xb600a864f002a 0x168c05a808d0af9))) (q (q (w 0xb600a8023005a 0x196401684df0c9d 0x19d200ac0150046 0xc1c00a40239702) (w 0x7ac2eb81fe805b 0xb403f80148077 0x31e41d0404f8136 0x6c11480150466)) (q (w 0x44c011405d8042 0x1d9c02e8003115e 0x8400d8229000e 0xc42011c04f0e3a) (w 0x1ed4066405d863e 0x212c035816d0752 0x5417e8177010a 0x212c19e8c2080db)))) (q (q (q (w 0x1c600a817705fa 0x13c00a81c30059 0x8cc1628062805b 0x8045784063802a) (w 0x1ce00a80070dd2 0x6e410082f50091 0x86c2c7407b8126 0x99c5c089e30ce6)) (q (w 0xc039807b0e36 0xc1c2d1828300c6 0x540038023005a 0x1ec3764023809e) (w 0xc1c2d180230eae 0x8e00a804f005a 0x1364110876d0e35 0x168405380a301f2))) (q (q (w 0x349c1ae8218805b 0x1b2031c16f031a 0x18c0168a330506 0xb60118015000e) (w 0x9e412f84ab0c55 0x20400a848700e2 0xf443b84e71212 0xb6011802d00c7)) (q (w 0x1b60c689370001 0x1b43748267021d 0x13640df83250e36 0x5412e80a71216) (w 0x18c011802d0b42 0xadc127402d8046 0x241c43f85f101c6 0x58a016c023005a))))) (q (q (q (q (w 0xf8c1eb821d00ba 0x28e417d834f0826 0x352449b405d8326 0x38c038820b0506) (w 0x17447a89131216 0x5402e844f002a 0x2040c980dc80c7 0x54031803d1212)) (q (w 0x1aba031c02d0046 0x11b401e85cf0316 0x1b467486e880db 0x1cc414980030562) (w 0x5443f85f101c6 0x78a038c6af0b9e 0x1c0c03686e904ce 0x38c01e873100e2))) (q (q (w 0x17c4357890708da 0x8c016806310fe 0x15a401d80028047 0x1c0a48442805b) (w 0xf201dc699002a 0x8c01d4063830e 0x17fc44189da8077 0x30410b80971462)) (q (w 0x186c1c0891b0712 0x42c21f8443081e 0x1a5400a854d000e 0x1a7427c869b0d32) (w 0x21ac01d80230d2e 0xee2038c03b0046 0x1ee00a80071292 0xe2400c85e70021)))) (q (q (q (w 0x10fc2218a7f083a 0x13e403d86a70023 0x1a5434c86970d36 0xec0388023000e) (w 0x66011803b10d6 0x62011c20b0331 0x234183401985c6 0x1c604d803b802a)) (q (w 0x414677407f8032 0x24c01c81930372 0x5403f85a30107 0x86c0e0804680ff) (w 0x6e420b82a30bda 0x24c5358073057a 0x1c42d180150072 0xec00180370132))) (q (q (w 0x26e43ab403b8032 0xec37686990ef2 0xdc010800700fe 0xcec02a403b8032) (w 0x11e6668177042a 0x1cc416b8a4b0e05 0x29c01e84d9040e 0x11c485883d0102)) (q (w 0x26401d85a1002a 0x244a023c019006e 0x3741c0819315e6 0xd4202ac02102ee) (w 0xf420981b5040e 0x1bc04080a3074e 0x11c1cf80551216 0xdc0108015000e)))))) (q (q (q (q (q (w 0x662023c03b0032 0x173c236803d041e 0x6401b80470d5e 0x21c00c403b8076) (w 0xb401c40198076 0x139c0318658805b 0x193c00a804f09be 0x1c327827d0032)) (q (w 0xee00c80fb0ca6 0x195c327802d1315 0xee00c80150076 0x194c0038dcf02ed) (w 0x5400c86410c92 0x3ec329800704fa 0x5201ec0190c9e 0x4433040158106))) (q (q (w 0x194c32a800700f6 0xc64271803b01f6 0x193c328803d0cae 0x49c027403b8032) (w 0xdc32786510c8a 0x194c01d86410196 0xc201ec019000e 0x19443228007002a)) (q (w 0x32c01b86410c9e 0x64329803d0076 0xdc3278099007e 0x6432880070076) (w 0xbc0d78020800f 0x1c00b85a3078a 0x1c0d78016802b 0x63c0094019805e)))) (q (q (q (w 0x9c3e98115022e 0xc9a018c325003a 0x1c00b80191066 0xfb438f83c5005e) (w 0xbc1e280150062 0x5600380170b46 0xee01080190035 0x6941dd840f1041)) (q (w 0x1c00b82570032 0x19c07640198ae2 0xbc1a582c70e2e 0xb1a01ec5690006) (w 0xbc01e80d50696 0x1c1a01ec5690006 0xfe38f8833064e 0xec00a80190079))) (q (q (w 0xd2c04540158b46 0x662b48003005e 0x6201dc043064d 0x255200ac5a3002a) (w 0x66243820b04f6 0x168a01ec2d50081 0x62200ac015005a 0xb60038017031a)) (q (w 0x15c40018d1d0235 0x24442d1802f0ad2 0x560038017002a 0x1c0c207818b0e1d) (w 0x1c00b83f50b92 0x136410587048083 0x11e00380170eaa 0xc615f83ed0061))))) (q (q (q (q (w 0x11e0038017008e 0x23cc0c6820903e1 0x63402081f1008e 0x1e2020c007002e) (w 0x2c9c6858209028a 0x9d45d781c50432 0x11e0c680070516 0x13640df8c9f0ef9)) (q (w 0x1043ab89130e0e 0x1c00b818d008e 0x6d40d54041802a 0x20c457580a30416) (w 0x10400a8007002e 0x1c0c18786fc809f 0x1d8a02ac0d50b92 0x8406a830f00ce))) (q (q (w 0x1c6c08e87f280c7 0xc403180678e56 0x35400a8007002e 0x18e0208021009e) (w 0x68401e8a030005 0x18ec124892f0836 0x88406a85a103ba 0x1d8c26c87a30f16)) (q (w 0x8440b5403d87da 0x1d8c26c87a3007a 0xafc1f684970e56 0x88406a8007002e) (w 0x104010806300aa 0xc2201ec04f002a 0x88401080d5061e 0x18c02a803d00ce)))) (q (q (q (w 0x8402780d5002a 0x3354383403d8082 0x1c7c4198913064e 0x8402780d5007a) (w 0x5400380170082 0x6340008d26807b 0x1c3a000c00704fe 0xfd438184d9030e)) (q (w 0x2bac0c386f48083 0x73c51d809e809f 0x6fc0c383a5001a 0x6445e400d80d2) (w 0x13640068055838a 0x2ea45ac816a801b 0x1cc40df83a5039e 0x242a031c00d0dd2))) (q (q (w 0x242a031c06304ba 0x1ba2033c1c51482 0x354031400d801a 0x40108041001a) (w 0x1c02380168003 0x17b420b812c801b 0x15940d9816b017e 0x335412f826104ca)) (q (w 0x1c9c60b867f155a 0x136403485a1030e 0x8840a680d5000e 0xfac02780550002) (w 0x1364000814d07ca 0xe4470686248083 0x35418784430702 0x53426c8041009e))))))))) (q (q (q (q (q (q (q (w 0x60c09840418002 0x105c1a7840b0572 0x73c0e885ed0446 0x53406a873102d6) (w 0x242a023c0070442 0x6602381c50032 0x88460b867307ca 0x6433940478b42)) (q (w 0x662d08221182e 0x2ac41a78401002d 0x280a027c0070e62 0x6dc1308025140e) (w 0xdc4263800319aa 0xe04128839900c2 0xd3c027875f0886 0x2a7402386b30eb2))) (q (q (w 0x88460b867307fe 0xd542d0814d01aa 0x1cc400b80191562 0x641ff8067000e) (w 0x34020871b0dd2 0x5400380170002 0x61c3be4001807a 0x1d5c48984d9001b)) (q (w 0x1c00b803d0002 0x62c01d4001802a 0x55441e40198d1e 0x62c021868b0406) (w 0x1a3c35280190d1a 0x20f40c3883d10da 0x1c00b800110da 0xb40a74001802a)))) (q (q (q (w 0x6600087f11222 0x9625384ad062d 0x4341db84190346 0x77c54e88130622) (w 0x3a42998035119e 0x1c00b814b0206 0x35400a814109b2 0xb4203822114f2)) (q (w 0x46c00587f11222 0x2cfa00cc0010032 0x4341db8419004a 0xc8454e88150622) (w 0x14cc01a88cf03be 0x64419877d0422 0xb426c840701aa 0x5400380170282))) (q (q (w 0x2c3f8891114f2 0x137c0a040198002 0x5400c80259192 0x3a458d40198002) (w 0x1364006814b0206 0x1fc400380170282 0x9400c8001002a 0xd9a006c001002a)) (q (w 0x17dc188810d00be 0x14cc01a88cf03be 0x4dc00a883d0422 0x400587f11222) (w 0x21b40038017001a 0x211c000c015001a 0x262a006c007002e 0x1443858703033e))))) (q (q (q (q (w 0x5615b8007002e 0x86c004840f0611 0x9c57d809f07da 0x37c0df8bd3082e) (w 0x8415b8007002e 0xfc000800d002a 0x40038017002a 0x342e78a4d001a)) (q (w 0x90417040098002 0x2f9400b400d8c42 0xdfc00082b7000e 0x5c02880010012) (w 0x2600082b7000e 0x24017800102b1 0x46c68e89108013 0xbc2b485710006))) (q (q (w 0x168c0048007002e 0x20942718140802b 0x260048001002a 0x400485f10029) (w 0x75c0da83168003 0x83c003816514e6 0x241f880448013 0x40038d07041e)) (q (w 0x28542e483f8802b 0x33c176825f03f6 0x1c022820d02ca 0x6600080370042) (w 0x292a012cd07000d 0x540128019064a 0x2409d40158002 0x4ea004c0071a0e)))) (q (q (q (w 0x3552013c0071a0e 0x105c09f870711ae 0x6d444a8101030a 0x33ec5288d0708e2) (w 0x24013820d019e 0x1c00a8137080e 0xe92004c001006e 0x401b82bd0362)) (q (w 0x1fcc0848830802b 0x97c52c83810886 0x1140908165019e 0x2e401b8021000e) (w 0x12c00a8001004a 0x4ca00ac009005e 0x8341558a51004a 0x5409b802702ea))) (q (q (w 0x5c004802f0002 0xa043444009800e 0xce40e681c9110e 0x1c00b820f006e) (w 0x6200ac0090002 0x1c00b80011a0e 0x72419c4019802a 0x4dc013820d19f6)) (q (w 0x960038017006e 0xc00a85cf10e5 0x240128019011a 0x97c3f040098002) (w 0xbb441486a5116e 0x1141068165019e 0xdc01086991a0e 0x1c00b80090002)))))) (q (q (q (q (q (w 0x4003801706fa 0x342c56040018012 0x10d4558800e8013 0x400383b90652) (w 0x561088286801f 0x3194525828106d5 0x660468001000e 0x4c10e80ad0111)) (q (w 0xa145e180a90286 0xd6c17d84130b2e 0x16c5f282c10fea 0x5c00081931472) (w 0x20b2012c007008a 0x233c009823b0456 0x21e41048c0517ba 0x52013c001031a))) (q (q (w 0x5c00084cf0662 0xc3c1d14015800e 0xafc575843f01aa 0x244403285a3073e) (w 0xb600d80010092 0x108403e80d3081d 0x5448585a3084e 0x9401383c7005a)) (q (w 0x24440038045002e 0x9fc2ea40158002 0xb40008052805b 0xb600380170412) (w 0xe402e802f8096 0x1c0228017002a 0x1ebc1b940158002 0x9600a80250077)))) (q (q (q (w 0xe402e802d06dd 0x40228015004a 0xfd200ac007002e 0x23d449f8aeb19ea) (w 0x9603280030b46 0x105c20581610a95 0xb040788bc30962 0x64c51c81b500b6)) (q (w 0xb600380170002 0x3fc3f985cd0e25 0x2e9410d82130832 0xe045a1800300f2) (w 0x1f246658c050862 0x410588d90a0a 0x342c02d816f0036 0x5c0c68b2710f2))) (q (q (w 0x10cc004403d800e 0x54a004c007002e 0x94400480030fe6 0x5bc01387f1007a) (w 0x5400d8007002e 0x242c0ce817c8013 0x2f451d812e804f 0x16740e6800702be)) (q (w 0x74c0ec81ef004e 0xb3c1e0859d039a 0xf1c00380170866 0xe0450640278002) (w 0xf620d8a9d0882 0x209c54e810d153d 0xcc02f80350a66 0x82c01281370fe2))))) (q (q (q (q (w 0xf1c00a8007002e 0x19402540258002 0xb40048027004a 0x54016803b002a) (w 0x203402684188013 0x2a7411580130426 0x16c0d4811910f2 0x9fc185818d063a)) (q (w 0x9600380170002 0x1e4026803d0831 0x272451d818f044e 0xb2c6a4819d17d2) (w 0x121c1058a210a06 0xac003801701ba 0xe4025800f0002 0xf1c003801700ba))) (q (q (w 0x2400a8001004a 0x5c02e8039005e 0xdcc0048001000e 0x4004803900ba) (w 0x3ba004c007002e 0x16740d681d504be 0x1dc2e8840b0456 0x165c14682ff096a)) (q (w 0x1240da8bc30992 0x5c00080451222 0x18ea007caad000e 0x4d40d640158682) (w 0xa3403b80130456 0x244402482a10b2e 0xdac0038017008a 0x2ea012c001001e)))) (q (q (q (w 0x15b412d40278222 0xef42d1823d0656 0x5c3f888470b9e 0x3c0018009000e) (w 0x35c08680b68057 0xcc009829d0456 0xac0af8209051a 0xdac0038017004a)) (q (w 0x1ba2007c001001e 0x662002c0d5000a 0x3c00380170446 0x33d43b140138012) (w 0x30c37440258e06 0x1c4c15689988057 0x168c6f88058805b 0x6c01683ed061e))) (q (q (w 0x9600180250006 0x217439583ed12fd 0x4002802b004a 0x4c00780090036) (w 0x1a541f68010800b 0xe7c34d86a509f2 0x2400d8001000a 0x69a002c0130006)) (q (w 0x1408d814102ba 0x9c00980030012 0x168a002c0090026 0x14004803900da) (w 0x1c0118016801f 0x14007837f0023 0x240ac80058012 0xfb45df80da801f))))))) (q (q (q (q (q (w 0x3c213842100ca 0x1400d8007002e 0x14357819b0012 0x3f42d1400f8012) (w 0x2400286af001e 0x1401c8158801f 0x48a002c00f0012 0x4541ea40098002)) (q (w 0x8a464d8ba50012 0x2600380170002 0x5c000840911e9 0x1022007c005000e) (w 0x4e00380170002 0x11dc1c0820b0a0d 0x24fc134812b0886 0xc40a3800f15d6))) (q (q (w 0x1c00b80010b46 0x1400980090042 0x166c14d81f2801f 0x24bc126841b02f6) (w 0x5ec02b401b8436 0x20c41f6801d049a 0x240108007002e 0x8e009801f0436)) (q (w 0x9637c8bb90c41 0x9340fe831507c1 0x74070863b0036 0x6e00f821b0002) (w 0x36dc16c8c35087d 0x400f81fd0c4a 0xf841898b3e804f 0x36dc2b58003004e)))) (q (q (q (w 0x6c5dc86350c4a 0x840038017004a 0x3c01180130012 0x1dc6d84003800a) (w 0x74072401b81ca 0x1dc03a81bc803b 0x2cfa011c00101ca 0x8c17f82f911d2)) (q (w 0x1c00b80030036 0x3c00f822d0012 0xe00280010026 0xc37481070491) (w 0x3c00f821b0012 0xff2001c0050026 0x35437488310036 0x3c00f822d0006))) (q (q (w 0x8400380170002 0xe00280130012 0x4007c39f0b45 0x7c01181728037) (w 0x1a4c34a801b004b 0x8400380170006 0xe00280130012 0x1bb44198cf1018d)) (q (w 0x4c00187811226 0xe00280090002 0x5c2d1825d028d 0x40098093000e) (w 0x2ca001c003000a 0x39410480771752 0x5c00081b11b82 0x37c40104013800e))))) (q (q (q (q (w 0x4c00640278012 0x2401086f10dce 0x1e52006c003000a 0x9c3194015802a) (w 0x2401080151772 0xa8c6ec8028804f 0x9c01180e5003a 0x5c0008325037e)) (q (w 0x3406a8003000e 0x9e00280090042 0x545dc8df10c65 0x1cfa00ac02101aa) (w 0x5400e80231be2 0x9c35785a3003e 0x1c00b800d01aa 0x1400480030042))) (q (q (w 0xf7c0578556801b 0xfb406a832708aa 0x1c6c3b186e9020e 0x1c00b8001001a) (w 0x1400480030042 0x1c1938016801b 0x10c34a801b004a 0x5c00686930d1e)) (q (w 0x140048021000e 0x168c1938128801b 0x1bb441985f119e2 0x1c00b800d0e3e) (w 0x3600280090006 0x173a00ac6af06ed 0x4003832f0022 0x3400180050012)))) (q (q (w 0x340018001002a 0x1fc400580128007 0x3a001c0050006 0x7b4178817b19c6) (w 0x65c41481c900ca 0x59417582ed04be 0x5c0008045041a 0xc01b8021000e)) (q (w 0x1c68380168003 0x1aa000c0010006 0x5c00080cf1a0e 0xa000c003000e) (w 0x400380170032 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h59 h64 h86 h95 h109 h111 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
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
  have u176 := (R Z3764 u216 216)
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
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1200,(R (R Z2270 u107 107) u112 112),Z3800⟩,⟨Z353,Z1439,Z2670,Z3958⟩,⟨Z619,(R u34 Z1720 34),(R (R Z2906 u119 119) u128 128),Z4052⟩,⟨Z935,Z2011,Z3194,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1248,Z2343,Z3901⟩,⟨(R u1 Z423 1),Z1490,Z2720,(R Z3977 u79 79)⟩,⟨(R Z695 u142 142),(R (R Z1794 u103 103) u107 107),Z2948,Z4071⟩,⟨(R u18 Z981 18),Z2056,(R u63 Z3238 63),Z4162⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3919 u79 79)⟩,⟨(R (R Z509 u66 66) u90 90),Z1530,Z2781,Z4015⟩,⟨Z782,(R u98 Z1839 98),Z2997,Z4093⟩,⟨Z1065,(R u34 Z2128 34),Z3500,Z1065⟩⟩,⟨⟨Z288,Z1395,Z2613,Z3939⟩,⟨(R Z588 u140 140),Z1644,(R u63 Z2821 63),Z4034⟩,⟨Z815,(R u34 Z1923 34),(R (R Z3118 u123 123) u128 128),(R Z4111 u103 103)⟩,⟨Z1136,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3644,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u86 Z1211 86),(R u111 (R u109 Z2303 109) 111),Z3848⟩,⟨Z384,(R (R Z1446 u84 84) u90 90),Z2679,(R Z3963 u79 79)⟩,⟨Z632,(R u98 Z1732 98),(R Z2911 u128 128),Z4057⟩,⟨Z941,Z2016,(R (R Z3199 u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u65 Z127 65),Z1274,(R Z2354 u45 45),Z3905⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),Z2733,Z3981⟩,⟨Z718,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z4076⟩,⟨Z1023,(R (R Z2062 u103 103) u112 112),Z3324,Z4166⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2511,Z3925⟩,⟨Z519,(R u86 Z1540 86),(R u86 Z2788 86),Z4020⟩,⟨Z786,Z1855,(R (R Z3016 u90 90) u114 114),Z4097⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2145 98),Z3553,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z308,Z1401,(R (R Z2620 u59 59) u179 179),Z3944⟩,⟨Z598,(R (R Z1655 u95 95) u128 128),Z2859,(R Z4038 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1942 98),(R u63 Z3125 63),(R Z4116 u107 107)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2226,Z3703,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,(R u109 Z2309 109),Z3868⟩,⟨Z399,Z1465,(R (R Z2696 u84 84) u114 114),(R Z3967 u79 79)⟩,⟨(R u109 Z653 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2921,Z4062⟩,⟨Z963,Z2020,Z3220,Z4154⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1283 u81 81) u90 90),(R u109 Z2364 109),Z3910⟩,⟨(R u65 Z449 65),Z1504,(R (R Z2748 u119 119) u125 125),Z3990⟩,⟨Z722,(R u34 Z1813 34),Z2966,(R Z4080 u103 103)⟩,⟨(R u86 Z1051 86),Z2080,Z3359,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R (R Z2538 u81 81) u114 114),(R Z3929 u107 107)⟩,⟨Z529,(R Z1549 u90 90),(R u86 Z2795 86),(R Z4025 u112 112)⟩,⟨Z791,(R u109 Z1898 109),Z3091,Z4101⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2154 98),Z3613,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z317,Z1407,(R (R Z2642 u119 119) u123 123),Z3948⟩,⟨Z606,(R u34 (R u1 Z1663 1) 34),Z2875,Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,(R u63 Z3137 63),(R Z4121 u107 107)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2231,Z3747,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1228,(R (R u109 Z2327 109) u125 125),Z3896⟩,⟨Z403,(R (R Z1471 u31 31) u157 157),Z2701,(R (R Z3972 u79 79) u112 112)⟩,⟨(R Z665 u79 79),Z1763,(R (R Z2934 u59 59) u185 185),Z4066⟩,⟨(R u18 Z971 18),Z2028,(R (R Z3225 u125 125) u128 128),Z4158⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1297 18),(R Z2381 u112 112),Z3915⟩,⟨Z471,Z1516,Z2753,Z4007⟩,⟨Z778,(R u98 Z1828 98),Z2989,(R Z4086 u112 112)⟩,⟨(R u86 Z1058 86),(R u109 Z2109 109),Z3493,(R u86 Z1058 86)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z546,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u63 Z2814 63),Z4030⟩,⟨Z795,(R u34 Z1916 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4106 u103 103)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2163 98),Z3637,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1418,Z2652,Z3953⟩,⟨Z615,(R u98 (R u65 Z1689 65) 98),(R Z2882 u184 184),Z4048⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z1980 u47 47) u167 167),Z3183,(R Z4135 u112 112)⟩,⟨Z1190,Z2242,Z3773,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1202,(R (R Z2271 u107 107) u112 112),Z3816⟩,⟨Z369,(R (R Z1441 u84 84) u90 90),Z2671,Z3959⟩,⟨Z620,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),(R Z4053 u103 103)⟩,⟨Z936,Z2013,Z3196,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1259,Z2344,Z3902⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R Z2722 u181 181),(R Z3978 u79 79)⟩,⟨Z701,(R (R Z1798 u103 103) u107 107),Z2958,Z4073⟩,⟨(R u18 Z983 18),(R (R Z2058 u103 103) u112 112),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64) u191 191),Z4163⟩⟩,⟨⟨(R u65 Z225 65),Z1341,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3922⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1534 86),Z2782,Z4017⟩,⟨Z783,(R u98 Z1841 98),Z3003,Z4094⟩,⟨Z1069,(R u34 Z2131 34),Z3506,Z1069⟩⟩,⟨⟨(R u86 Z293 86),Z1398,(R (R Z2615 u59 59) u179 179),(R Z3940 u79 79)⟩,⟨(R Z590 u140 140),Z1646,(R u63 Z2823 63),Z4035⟩,⟨Z817,(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),(R Z4112 u103 103)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3661,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u86 Z1212 86),(R u111 (R u109 Z2304 109) 111),Z3849⟩,⟨Z386,Z1447,Z2681,(R Z3964 u79 79)⟩,⟨Z650,(R u98 Z1735 98),Z2912,Z4059⟩,⟨Z960,Z2017,(R (R Z3200 u64 64) u190 190),Z4149⟩⟩,⟨⟨(R u65 Z128 65),Z1277,(R u109 Z2361 109),(R Z3906 u103 103)⟩,⟨(R u65 Z443 65),Z1500,Z2736,Z3983⟩,⟨Z719,(R u34 Z1802 34),(R Z2963 u125 125),Z4077⟩,⟨Z1037,Z2064,Z3325,Z4167⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2513,Z3926⟩,⟨Z522,(R u86 Z1541 86),(R u86 Z2789 86),Z4021⟩,⟨Z787,Z1868,(R (R Z3017 u90 90) u114 114),Z4098⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2148 98),Z3559,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z309,Z1403,Z2624,Z3945⟩,⟨Z603,(R (R Z1656 u95 95) u128 128),Z2863,(R Z4039 u107 107)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1943 98),(R u63 Z3126 63),(R Z4118 u107 107)⟩,⟨Z1161,Z2228,Z3706,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u86 Z1222 86),(R u111 (R u109 Z2313 109) 111),Z3870⟩,⟨Z400,(R (R Z1468 u31 31) u157 157),(R (R Z2697 u84 84) u114 114),(R Z3968 u79 79)⟩,⟨(R u109 Z654 109),Z1746,Z2922,Z4063⟩,⟨(R (R Z964 u81 81) u84 84),Z2021,Z3222,Z4155⟩⟩,⟨⟨Z172,(R (R Z1285 u81 81) u90 90),(R u109 Z2365 109),Z3912⟩,⟨(R u65 Z450 65),Z1510,(R Z2749 u119 119),(R Z3993 u103 103)⟩,⟨Z723,(R u34 Z1814 34),Z2968,(R Z4081 u107 107)⟩,⟨(R u86 Z1052 86),(R Z2089 u45 45),Z3488,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1375,(R (R Z2539 u81 81) u114 114),(R Z3931 u112 112)⟩,⟨Z530,Z1606,(R u86 Z2799 86),Z4026⟩,⟨Z792,(R Z1901 u103 103),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4102⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2157 98),Z3632,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z320,Z1411,(R (R Z2645 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z2878,Z4045⟩,⟨(R u18 (R u1 Z838 1) 18),Z1959,(R u63 Z3139 63),(R Z4122 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2233,Z3756,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1235,Z2329,(R Z3897 u79 79)⟩,⟨Z404,Z1478,Z2708,(R Z3973 u79 79)⟩,⟨Z671,Z1764,(R (R Z2938 u59 59) u185 185),(R Z4067 u103 103)⟩,⟨(R u18 Z972 18),Z2029,(R (R Z3226 u125 125) u128 128),Z4159⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1299 18),Z2446,Z3916⟩,⟨Z472,(R Z1525 u22 22),Z2755,Z4009⟩,⟨Z779,(R u98 Z1836 98),Z2990,Z4089⟩,⟨(R u86 Z1059 86),(R Z2114 u107 107),Z3495,(R u86 Z1059 86)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u63 Z2815 63),Z4031⟩,⟨Z796,(R u34 Z1917 34),Z3111,(R Z4108 u103 103)⟩,⟨(R u86 Z1126 86),Z2179,Z3639,(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1426,Z2653,Z3955⟩,⟨Z616,(R u98 (R u65 Z1692 65) 98),(R (R Z2883 u64 64) u184 184),Z4049⟩,⟨Z917,(R (R Z1982 u47 47) u167 167),Z3184,(R Z4136 u112 112)⟩,⟨Z1191,Z2247,Z3774,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1205 u22 22),(R (R Z2272 u107 107) u112 112),Z3823⟩,⟨(R Z377 u136 136),(R (R Z1442 u84 84) u90 90),Z2673,Z3960⟩,⟨Z621,(R u98 Z1730 98),(R (R Z2909 u119 119) u128 128),(R Z4054 u107 107)⟩,⟨Z938,Z2014,Z3197,Z4143⟩⟩,⟨⟨(R u65 Z125 65),Z1260,Z2345,Z3903⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R Z2726 u181 181),(R Z3979 u79 79)⟩,⟨Z712,Z1799,(R (R Z2959 u123 123) u125 125),Z4074⟩,⟨(R u18 Z984 18),(R (R Z2059 u103 103) u112 112),Z3317,Z4164⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1362 u31 31) u155 155),Z2488,Z3923⟩,⟨Z512,(R u86 Z1535 86),(R u86 Z2783 86),Z4018⟩,⟨Z784,Z1850,(R (R Z3013 u90 90) u114 114),Z4095⟩,⟨(R Z1075 u81 81),(R u34 Z2132 34),Z3521,(R Z1075 u81 81)⟩⟩,⟨⟨(R Z295 u66 66),Z1399,(R (R Z2616 u59 59) u179 179),Z3941⟩,⟨Z592,Z1649,(R u63 Z2824 63),Z4036⟩,⟨Z820,(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),(R Z4113 u103 103)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2223,Z3670,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1216,(R u111 (R u109 Z2306 109) 111),Z3854⟩,⟨Z388,Z1454,Z2690,(R Z3965 u79 79)⟩,⟨(R u109 Z651 109),(R u98 Z1736 98),Z2918,Z4060⟩,⟨Z961,Z2018,(R (R Z3201 u64 64) u190 190),Z4151⟩⟩,⟨⟨(R u65 Z129 65),Z1280,(R u109 Z2362 109),(R Z3907 u107 107)⟩,⟨(R u65 Z446 65),Z1501,Z2745,Z3985⟩,⟨Z720,(R u34 Z1803 34),(R (R Z2964 u123 123) u125 125),Z4078⟩,⟨Z1038,Z2067,Z3327,Z1038⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2525,Z3927⟩,⟨Z524,Z1542,Z2793,(R Z4022 u103 103)⟩,⟨Z789,(R Z1877 u45 45),Z3071,Z4099⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2151 98),Z3582,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z310,Z1404,Z2630,Z3946⟩,⟨Z604,(R (R Z1657 u95 95) u128 128),Z2869,(R Z4041 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1944 98),(R u63 Z3128 63),(R Z4119 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2229,Z3726,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1223 86),(R u111 (R u109 Z2315 109) 111),Z3871⟩,⟨Z401,(R (R Z1469 u31 31) u157 157),(R (R Z2699 u84 84) u114 114),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u109 Z663 109),Z1751,Z2931,Z4064⟩,⟨(R (R Z966 u81 81) u84 84),Z2025,Z3223,Z4156⟩⟩,⟨⟨Z185,(R (R Z1286 u81 81) u90 90),Z2374,Z3913⟩,⟨(R u65 Z452 65),Z1512,(R (R Z2750 u119 119) u125 125),(R Z3995 u107 107)⟩,⟨Z729,(R u98 Z1826 98),Z2969,(R Z4082 u107 107)⟩,⟨(R u86 Z1053 86),(R u109 Z2096 109),Z3489,(R u86 Z1053 86)⟩⟩,⟨⟨Z244,Z1381,(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨Z531,Z1617,(R u63 Z2808 63),Z4028⟩,⟨Z793,Z1905,(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z4103 u103 103) u107 107)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2158 98),Z3633,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z329,Z1412,(R (R Z2646 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),(R (R Z2880 u64 64) u184 184),Z4046⟩,⟨(R u18 (R u1 Z840 1) 18),Z1964,(R Z3149 u45 45),(R Z4123 u107 107)⟩,⟨Z1182,Z2235,Z3765,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1236,Z2341,Z3898⟩,⟨Z405,Z1479,Z2709,(R Z3975 u79 79)⟩,⟨(R Z692 u142 142),Z1769,Z2946,(R Z4068 u107 107)⟩,⟨(R u18 Z973 18),Z2031,(R (R Z3227 u125 125) u128 128),Z4160⟩⟩,⟨⟨Z194,(R u18 Z1302 18),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3917⟩,⟨Z486,(R u86 Z1528 86),Z2767,Z4011⟩,⟨Z780,(R u98 Z1837 98),Z2992,Z4091⟩,⟨Z1063,Z2117,Z3496,Z1063⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1393 u95 95) u123 123),Z2594,Z3937⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u63 Z2817 63),Z4032⟩,⟨Z797,(R u34 Z1918 34),Z3112,(R Z4109 u103 103)⟩,⟨Z1129,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3641,Z1129⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1427,Z2664,Z3956⟩,⟨Z617,(R u98 (R u65 Z1694 65) 98),(R (R Z2884 u64 64) u184 184),Z4050⟩,⟨Z922,(R (R Z1983 u47 47) u167 167),Z3185,(R Z4137 u112 112)⟩,⟨Z1192,Z2265,Z3794,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u86 Z1210 86),(R (R Z2274 u107 107) u112 112),Z3847⟩,⟨(R Z378 u136 136),(R (R Z1444 u84 84) u90 90),Z2678,(R Z3961 u79 79)⟩,⟨Z630,(R u98 Z1731 98),(R (R Z2910 u119 119) u128 128),(R Z4056 u112 112)⟩,⟨Z940,Z2015,(R (R Z3198 u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u65 Z126 65),Z1273,Z2348,Z3904⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),Z2732,(R Z3980 u79 79)⟩,⟨Z713,(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),Z4075⟩,⟨(R u18 Z985 18),(R (R Z2061 u103 103) u112 112),Z3318,Z4165⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2499,Z3924⟩,⟨Z518,Z1536,Z2787,Z4019⟩,⟨Z785,Z1852,(R (R Z3015 u90 90) u114 114),Z4096⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 Z2134 34),Z3546,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z300,Z1400,(R (R Z2619 u59 59) u179 179),Z3943⟩,⟨Z596,(R (R Z1654 u95 95) u128 128),(R u63 Z2826 63),Z4037⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2224,Z3697,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1217,(R u109 Z2307 109),Z3866⟩,⟨Z394,Z1456,(R (R Z2695 u84 84) u114 114),(R Z3966 u79 79)⟩,⟨Z652,(R u98 Z1739 98),Z2919,Z4061⟩,⟨Z962,Z2019,(R (R Z3203 u64 64) u190 190),Z4153⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1282 u81 81) u90 90),(R u109 Z2363 109),(R Z3909 u112 112)⟩,⟨(R u65 Z447 65),Z1503,(R (R Z2747 u119 119) u125 125),Z3987⟩,⟨Z721,(R u34 Z1810 34),Z2965,(R Z4079 u103 103)⟩,⟨(R Z1046 u22 22),Z2068,Z3328,(R Z1046 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z1369,(R (R Z2537 u81 81) u114 114),(R Z3928 u103 103)⟩,⟨Z525,(R u86 Z1546 86),(R u86 Z2794 86),(R Z4023 u107 107)⟩,⟨Z790,(R u109 Z1886 109),Z3087,Z4100⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2152 98),Z3602,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z314,Z1406,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨Z605,Z1659,Z2871,Z4042⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R u63 Z3135 63),(R Z4120 u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2230,Z3745,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u86 Z1224 86),(R u111 (R u109 Z2317 109) 111),Z3895⟩,⟨Z402,(R (R Z1470 u31 31) u157 157),Z2700,(R (R Z3970 u79 79) u107 107)⟩,⟨(R u109 Z664 109),Z1755,(R (R Z2933 u59 59) u185 185),Z4065⟩,⟨(R (R Z967 u81 81) u84 84),Z2026,(R (R Z3224 u125 125) u128 128),Z4157⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u18 Z1290 18),Z2375,Z3914⟩,⟨Z455,Z1513,(R (R Z2752 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z777,(R u98 Z1827 98),Z2977,(R Z4085 u112 112)⟩,⟨(R u86 Z1057 86),(R u109 Z2097 109),Z3491,(R u86 Z1057 86)⟩⟩,⟨⟨Z275,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z541,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u63 Z2811 63),Z4029⟩,⟨Z794,(R u34 Z1910 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2160 98),Z3635,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z332,Z1413,Z2647,(R Z3952 u112 112)⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),(R (R Z2881 u64 64) u184 184),Z4047⟩,⟨(R u18 Z891 18),(R (R Z1979 u47 47) u167 167),Z3177,(R Z4133 u112 112)⟩,⟨Z1187,Z2240,Z3771,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1247,Z2342,Z3900⟩,⟨(R u1 Z421 1),Z1481,Z2710,(R Z3976 u79 79)⟩,⟨(R Z694 u142 142),Z1782,Z2947,(R Z4070 u112 112)⟩,⟨(R u18 Z974 18),Z2053,(R Z3229 u128 128),Z4161⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3918⟩,⟨Z498,Z1529,(R Z2776 u22 22),Z4013⟩,⟨Z781,(R u98 Z1838 98),Z2994,Z4092⟩,⟨Z1064,(R u34 Z2122 34),Z3498,Z1064⟩⟩,⟨⟨(R u86 Z287 86),Z1394,Z2604,Z3938⟩,⟨Z565,Z1643,(R u63 Z2820 63),Z4033⟩,⟨Z814,(R u34 Z1922 34),Z3113,(R Z4110 u103 103)⟩,⟨Z1133,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3642,Z1133⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1430,Z2665,Z3957⟩,⟨Z618,(R u98 (R u65 Z1695 65) 98),Z2904,Z4051⟩,⟨Z934,(R (R Z1984 u47 47) u167 167),Z3187,(R Z4138 u112 112)⟩,⟨Z1199,Z2269,Z3799,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
