import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s184757 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1908937) (lf 141838208024582) (lf 141838208024582)) (node (lf 1417385) (lf 3522847) (lf 1417385) (lf 1417385)) (node (lf 106115490054304) (lf 1294366) (lf 106115490054304) (lf 106115490054304)) (lf 5973270551)) (node (node (lf 14161207443) (lf 15839592656) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 3162451) (lf 12684992683) (lf 12684992683)) (lf 14027399367) (lf 1794139)) (node (node (lf 102814874558603) (lf 136905641320629) (lf 102814874558603) (lf 102814874558603)) (node (lf 101717107957927) (lf 3309923) (lf 101717107957927) (lf 101717107957927)) (lf 14832771277) (lf 68725987057693)) (node (node (lf 53328528777241) (lf 136905573990584) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648939) (lf 3408249) (lf 103916399648939) (lf 103916399648939)) (lf 7718264915) (lf 1585320401323098144))) (node (node (node (lf 9799024774) (lf 15906660555) (lf 9799024774) (lf 9799024774)) (node (lf 11342766215) (lf 3359035) (lf 11342766215) (lf 11342766215)) (node (lf 178126521466952) (lf 1785946) (lf 178126521466952) (lf 178126521466952)) (lf 188021991850006)) (node (node (lf 2080579607) (lf 1990771) (lf 2080579607) (lf 2080579607)) (node (lf 11289668611578937106450) (lf 3490135) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 14564335817) (lf 121510733439179)) (node (node (lf 18144022421519) (lf 139104933028053) (lf 18144022421519) (lf 18144022421519)) (node (lf 66524816023577) (lf 3342697) (lf 66524816023577) (lf 66524816023577)) (lf 663567) (lf 139103053766861)) (node (node (lf 123705863954589) (lf 1711436585663037500) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 3506553) (lf 1548349) (lf 1548349)) (lf 133605361344659) (lf 15101206689))) (node (node (node (lf 11476770955) (lf 15168258218) (lf 11476770955) (lf 11476770955)) (node (lf 15637749927) (lf 3178821) (lf 15637749927) (lf 15637749927)) (node (lf 14228750536) (lf 2064508) (lf 14228750536) (lf 14228750536)) (lf 6510288921)) (node (node (lf 7969714099905612644488) (lf 1666395090623021106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 133603213598867) (lf 3440987) (lf 133603213598867) (lf 133603213598867)) (lf 6107537483) (lf 1810525)) (node (node (lf 1288046537603203086) (lf 1117027414004367540) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 136901614297241) (lf 3359091) (lf 136901614297241) (lf 136901614297241)) (lf 6510223437) (lf 123709890863261)) (node (node (lf 123705863938201) (lf 139104060407996) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021021) (lf 3375485) (lf 139100906021021) (lf 139100906021021)) (lf 14564368595) (lf 1990883))) (node (node (node (lf 2080514063) (lf 1941709) (lf 2080514063) (lf 2080514063)) (node (lf 12550758539) (lf 3342661) (lf 12550758539) (lf 12550758539)) (lf 13490512007) (lf 123709622493337)) (node (node (lf 50029859659787) (lf 2007157) (lf 50029859659787) (lf 50029859659787)) (node (lf 16443154611) (lf 3408225) (lf 16443154611) (lf 16443154611)) (lf 119860459298954) (lf 68725718605901)) (node (node (lf 18144022437905) (lf 1693419988130136120) (lf 18144022437905) (lf 18144022437905)) (node (lf 136902151184553) (lf 3506547) (lf 136902151184553) (lf 136902151184553)) (lf 15101206729) (lf 1843359)) (node (node (lf 123705863905425) (lf 3547567) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100905906333) (lf 3383707) (lf 139100905906333) (lf 139100905906333)) (lf 16443449557) (lf 15168225446)))) (node (node (node (node (lf 1138823) (lf 1908905) (lf 1138823) (lf 1138823)) (node (lf 1482925) (lf 3195173) (lf 1482925) (lf 1482925)) (node (lf 12953551008) (lf 1490998) (lf 12953551008) (lf 12953551008)) (lf 188022394601542)) (node (node (lf 14161436819) (lf 1933544) (lf 14161436819) (lf 14161436819)) (node (lf 15906218155) (lf 3359063) (lf 15906218155) (lf 15906218155)) (lf 14564270279) (lf 1558296054712647754)) (node (node (lf 120409073885339) (lf 139104664576213) (lf 120409073885339) (lf 120409073885339)) (node (lf 101167352135830) (lf 3211625) (lf 101167352135830) (lf 101167352135830)) (lf 15906611405) (lf 105181121517887267174711324)) (node (node (lf 53330676293661) (lf 136904768684216) (lf 53330676293661) (lf 53330676293661)) (node (lf 103366643826858) (lf 3424633) (lf 103366643826858) (lf 103366643826858)) (lf 7718199315) (lf 1585320401054597152))) (node (node (node (lf 13356032135) (lf 15839543498) (lf 13356032135) (lf 13356032135)) (node (lf 100066833784966) (lf 3350935) (lf 100066833784966) (lf 100066833784966)) (node (lf 1679561) (lf 1835104) (lf 1679561) (lf 1679561)) (lf 1777753)) (node (node (lf 2080563219) (lf 1666395641519816786) (lf 2080563219) (lf 2080563219)) (node (lf 133602945179827) (lf 3539287) (lf 133602945179827) (lf 133602945179827)) (lf 15638077641) (lf 14698569931)) (node (node (lf 1288047087694594070) (lf 136905641074869) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 136901614297269) (lf 3244397) (lf 136901614297269) (lf 136901614297269)) (lf 614471) (lf 139103322218709)) (node (node (lf 123705863954585) (lf 1711436585662906428) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 3539321) (lf 68723839311931) (lf 68723839311931)) (lf 119860996235410) (lf 1013430876934635680))) (node (node (node (lf 11476787339) (lf 1941613) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 3195205) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 8120901705)) (node (node (lf 1269787) (lf 134156727894226) (lf 1269787) (lf 1269787)) (node (lf 837769598330101906) (lf 3244381) (lf 837769598330101906) (lf 837769598330101906)) (lf 6107521035) (lf 68725987057755)) (node (node (lf 1318945) (lf 1135041812513849524) (lf 1318945) (lf 1318945)) (node (lf 106115288703129) (lf 3391859) (lf 106115288703129) (lf 106115288703129)) (lf 6510223433) (lf 139103053717661)) (node (node (lf 106113677893777) (lf 3162371) (lf 106113677893777) (lf 106113677893777)) (node (lf 139101174472885) (lf 3391869) (lf 139101174472885) (lf 139101174472885)) (lf 14832804051) (lf 15571108038))) (node (node (node (lf 7674566190327676371080) (lf 1941677) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102266125508746) (lf 3457353) (lf 102266125508746) (lf 102266125508746)) (lf 13423403142) (lf 136903762026649)) (node (node (lf 50031738740763) (lf 68727597867123) (lf 50031738740763) (lf 50031738740763)) (node (lf 16443187381) (lf 3440993) (lf 16443187381) (lf 16443187381)) (lf 1679437) (lf 68725718605853)) (node (node (lf 53328528793625) (lf 136905641238713) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 3539315) (lf 136902151184537) (lf 136902151184537)) (lf 15101206673) (lf 1794207)) (node (node (lf 123708011454617) (lf 3359007) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010401) (lf 1179664) (lf 35738222010401) (lf 35738222010401)) (lf 16443482325) (lf 1908841)))) (node (node (node (node (lf 1204359) (lf 16712016041) (lf 1204359) (lf 1204359)) (node (lf 12081004712) (lf 3326245) (lf 12081004712) (lf 12081004712)) (node (lf 12953518240) (lf 1523770) (lf 12953518240) (lf 12953518240)) (lf 188022394601494)) (node (node (lf 117108525703317) (lf 1933520) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 3408215) (lf 1466419) (lf 1466419)) (lf 15638012103) (lf 1558296054712647706)) (node (node (lf 8117414157133615939732) (lf 139104664576181) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 3228009) (lf 1515577) (lf 1515577)) (lf 663627) (lf 123709890978005)) (node (node (lf 53330676293657) (lf 2072701) (lf 53330676293657) (lf 53330676293657)) (node (lf 103366643826842) (lf 3449251) (lf 103366643826842) (lf 103366643826842)) (lf 12470512453668838203410) (lf 15101304993))) (node (node (node (lf 1122313) (lf 15839543466) (lf 1122313) (lf 1122313)) (node (lf 7046897705) (lf 3408193) (lf 7046897705) (lf 7046897705)) (node (lf 1745097) (lf 1982578) (lf 1745097) (lf 1745097)) (lf 8120901717)) (node (node (lf 2080563207) (lf 1666395641519816754) (lf 2080563207) (lf 2080563207)) (node (lf 133603213615283) (lf 3359067) (lf 133603213615283) (lf 133603213615283)) (lf 15638143177) (lf 14698569883)) (node (node (lf 1288047087694594062) (lf 139104664330421) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 136902151184567) (lf 3342701) (lf 136902151184567) (lf 136902151184567)) (lf 1504246260973486094) (lf 123709890928797)) (node (node (lf 123708011454623) (lf 139104597410012) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311901) (lf 3187075) (lf 68723839311901) (lf 68723839311901)) (lf 133055538421906) (lf 1859683))) (node (node (node (lf 13624500363) (lf 200118431744044) (lf 13624500363) (lf 13624500363)) (node (lf 12550774955) (lf 3227973) (lf 12550774955) (lf 12550774955)) (lf 598087) (lf 8120901657)) (node (node (lf 50029859676187) (lf 134156727894194) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074931) (lf 3318163) (lf 4094074931) (lf 4094074931)) (lf 14698520779) (lf 53332555816989)) (node (node (lf 18144022470673) (lf 1135043461982617780) (lf 18144022470673) (lf 18144022470673)) (node (lf 136902151184565) (lf 3424627) (lf 136902151184565) (lf 136902151184565)) (lf 6510223377) (lf 139103053652125)) (node (node (lf 123705863938193) (lf 3326211) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472877) (lf 3416479) (lf 139101174472877) (lf 139101174472877)) (lf 16443416787) (lf 15571108006))) (node (node (node (lf 3422740499) (lf 16980484301) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 3440975) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 136904298930377)) (node (node (lf 120407194837147) (lf 68727597867093) (lf 120407194837147) (lf 120407194837147)) (node (lf 16443220149) (lf 3490145) (lf 16443220149) (lf 16443220149)) (lf 6241787981) (lf 68725987057749)) (node (node (lf 35736342749201) (lf 136905574121688) (lf 35736342749201) (lf 35736342749201)) (node (lf 136901614182553) (lf 3252619) (lf 136901614182553) (lf 136901614182553)) (lf 1728595) (lf 53332555735073)) (node (node (lf 123708011454609) (lf 3408159) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187618913452064) (lf 1245208) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 16443416725) (lf 197919140020264)))) (node (node (node (node (lf 1204363) (lf 16712016073) (lf 1204363) (lf 1204363)) (node (lf 12282306727) (lf 3309875) (lf 12282306727) (lf 12282306727)) (node (lf 630857) (lf 1572928) (lf 630857) (lf 630857)) (lf 188022394503190)) (node (node (lf 1237015) (lf 1900752) (lf 1237015) (lf 1237015)) (node (lf 63225878470707) (lf 3424599) (lf 63225878470707) (lf 63225878470707)) (lf 13490512009) (lf 1558295504352788506)) (node (node (lf 8117414157133615890572) (lf 134706483601589) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 66524816023593) (lf 3309929) (lf 66524816023593) (lf 66524816023593)) (lf 663623) (lf 139103053766869)) (node (node (lf 106113677910173) (lf 1711436585663037532) (lf 106113677910173) (lf 106113677910173)) (node (lf 103366643761306) (lf 3473785) (lf 103366643761306) (lf 103366643761306)) (lf 133605361361107) (lf 15101272273))) (node (node (node (lf 1138699) (lf 15839346858) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 3522881) (lf 12416524455) (lf 12416524455)) (node (lf 1745101) (lf 2031736) (lf 1745101) (lf 1745101)) (lf 8120967257)) (node (node (lf 3691241495) (lf 1666395641519685682) (lf 3691241495) (lf 3691241495)) (node (lf 133603213631667) (lf 3391835) (lf 133603213631667) (lf 133603213631667)) (lf 1663051) (lf 990912328639266970)) (node (node (lf 1288047087694561294) (lf 1135043461982863540) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 136901614297257) (lf 3482023) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 139103322218701)) (node (node (lf 106113677893785) (lf 139104597278908) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187757) (lf 3219847) (lf 106115557187757) (lf 106115557187757)) (lf 1744981) (lf 2900067))) (node (node (node (lf 918828891648401546) (lf 2072813) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234443) (lf 3293509) (lf 11611234443) (lf 11611234443)) (lf 581639) (lf 136904298930389)) (node (node (lf 50029859659795) (lf 133605831098546) (lf 50029859659795) (lf 50029859659795)) (node (lf 4094107701) (lf 3375457) (lf 4094107701) (lf 4094107701)) (lf 13758980235) (lf 68725718605909)) (node (node (lf 53328528793629) (lf 1693419988130267224) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288604825) (lf 3473779) (lf 106115288604825) (lf 106115288604825)) (lf 15101206733) (lf 1843419)) (node (node (lf 123708011454621) (lf 3350935) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 3441021) (lf 139101174472861) (lf 139101174472861)) (lf 14832836821) (lf 15570878630))) (node (node (node (lf 5570224147) (lf 15906709713) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 3457359) (lf 7315365933) (lf 7315365933)) (lf 99135754527527676485877768) (lf 123709622395033)) (node (node (lf 102814874558611) (lf 136905641320661) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772796951) (lf 3514795) (lf 31339772796951) (lf 31339772796951)) (lf 14832738507) (lf 68725987057741)) (node (node (lf 53330676293663) (lf 136905574121656) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414163272303001642) (lf 3375481) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 7718215763) (lf 1585320401323098192)) (node (node (lf 160532187676712) (lf 3440927) (lf 160532187676712) (lf 160532187676712)) (node (lf 12953551032) (lf 1277980) (lf 12953551032) (lf 12953551032)) (lf 9003002018649834406036) (lf 2040041)))))
set_option maxRecDepth 65536 in
private def p184757 : Prog := (q (q (q (q (q (q (q (q (w 0x9ea094c1290221 0x9e4147427b85f2 0xc4e17282e2851f 0x78a18ac1f103e5) (w 0x9ec15b431780be 0xa2617c828884f7 0x2213cc2790501 0x2ec12a40b18162)) (q (w 0xc6610b82208503 0xaf2069c0d30109 0xb3c14f42bd857e 0xbcc17a828c853f) (w 0xc6e17c82ac851b 0xc760e781cb0221 0xa9a069c0d701a5 0xc7e13f82a785ca))) (q (q (w 0xbe41514321830e 0x442191c2df0547 0xa8c15b41c98392 0xbce17a82f2864b) (w 0x9de03f82770509 0xaba142c1f10419 0x3b4188432785ea 0x63c187432985fe)) (q (w 0xb5617282d4831f 0x3f2168c2f905a1 0xbb4139428d851a 0xb4e17a82d284e7) (w 0x9ba144c28905e1 0x9b2195c23901d2 0x71c0e4432d842e 0xa4417682a0838f)))) (q (q (q (w 0x6760ce81108393 0x97413180bb04a5 0x413982908543 0x56408842738212) (w 0xbb60bd82328523 0x9ca197c0290095 0x3f2098c1310266 0x7fc11340ed81da)) (q (w 0x1be03781008267 0xa420cec1970339 0x9ec0f1429182ae 0xa40c8832084f7) (w 0x4841134321865e 0x212198c11b024a 0xcd612383338436 0xcd411a80ab0665))) (q (q (w 0x22c10080910222 0x7c40f981f90122 0x84410681370662 0x91c059413783e2) (w 0x4dc11982370132 0xc12003c00703e2 0xc7c027409981ca 0x9ec02540b3830a)) (q (w 0x9ee10181f48097 0x25c1238085010e 0x1c0f881370466 0x2c4051809a800f) (w 0x1c0f882370422 0x7e40488334800f 0x824119811b03e6 0x3c417f4007800e))))) (q (q (q (q (w 0x28e14c8108810f 0x226042808904f5 0x91c04480810669 0x1e00381f10466) (w 0x412040c2bf0551 0x3ac183408981a6 0x1c10c81108163 0x34e02282fe800f)) (q (w 0x17c078c103060d 0x22417e413780a6 0x14c02f805b060e 0x91e15381848113) (w 0x8140fa808f04c5 0xa6604d821084f7 0x46a14ac2950211 0xaa60f981f50016))) (q (q (w 0x7fc12e42bf83f6 0xa6609c829884bb 0xc08d808b03f1 0x21405580ad0532) (w 0x8d40f882a90406 0x864088816702ea 0xe0f880070436 0x1e074803301a5)) (q (w 0x952055c2970211 0x2b611982370172 0xec01a80870609 0x34e0e48108810f) (w 0x4e207ac0f5060d 0x726106820b002a 0x6c40d9826d0621 0x9560fd8222841b)))) (q (q (q (w 0x26e07080a10135 0x43c00a81d70271 0x2b40ff82a881c3 0x384088813f04e2) (w 0x8dc10580150136 0x386001828503e2 0xaa40c781fb04ad 0x53c0f14297861e)) (q (w 0xb9415d8137044a 0x63c14b830105c6 0x5404d813903b6 0x8e4185810f047e) (w 0x82c14282370466 0x8fe070800303e2 0x3ac06f828904d5 0x25407f8305060e))) (q (q (w 0x24c102825b010a 0xaa405c80a50472 0x9c418880ad0366 0x8dc00a809b0466) (w 0x4fc070830b050a 0x8fc08881350612 0x24e00181f10416 0x64183807d05f5)) (q (w 0x9f4135804d0652 0xabc17c82f505e2 0xbfc01a81a5055a 0x13203ec0530622) (w 0x9d4000409b8032 0x1fe141807e8003 0x47a06fc2930211 0x1fa070c2cf0536)))))) (q (q (q (q (q (w 0xbbc06f407f85de 0x3fe16e82c481bf 0x2aa084c2dd0529 0xa2c00040ab856a) (w 0x47e02d83208003 0x2ec13880a10109 0x22c061825b0502 0x46c11a81f90122)) (q (w 0x5ac00280210046 0xaa409c810f027e 0xa14105801503ae 0x16001809303e2) (w 0xbb2010c101060d 0xac000402382e6 0xafa048c04f005a 0xd419740bb83da))) (q (q (w 0x1ec03b82fd05fe 0x654123407780a6 0x10c182411b84fe 0x3b407e82ff01d6) (w 0x5ae11c82328273 0x99c0f682130391 0xc6c16a82f10456 0x58401a81a50562)) (q (w 0xc3c11d81d90602 0xbfc0e583110362 0x4440e28309039a 0x2120b9c005061a) (w 0x97206ac0d501b2 0x5cc088817b02ee 0xbfc0be804481b3 0xcc043803504de)))) (q (q (q (w 0x1dc014811a810f 0xbf4036830102c2 0x6e4139406d80f6 0x9ac01c8037022e) (w 0x20417b80510312 0xb6c16c82d504f2 0x87c154403782c2 0x4c40a640518392)) (q (w 0xa7c01681810056 0x7b411582d7006e 0x4440b7823b00a2 0xc340b0814f0342) (w 0x56c17d8019000a 0x8e411540378326 0x85c028826d03da 0x1de026827d05a6))) (q (q (w 0x21c07b82ff00aa 0x640b081a10222 0x6e405582c680ab 0x9ac08a808d03fa) (w 0xbdc0c1825904ae 0xb4c16a808105c2 0x1440f6822b05b2 0x154188823b006e)) (q (w 0x76418081a101d2 0x7ac0b0815b05f6 0x5bc002830d01b2 0x16405940558222) (w 0x40a03dc1950052 0x20c127405580aa 0x1040b6801702fe 0xc140228047007e))))) (q (q (q (q (w 0x3a419480eb004a 0xbf40d08265006e 0x58400c811100f6 0xc040f5815b05f6) (w 0x1418680d903b2 0x5e1878055060e 0x684088808700ed 0x4164402582c2)) (q (w 0xe408a80c703fa 0x96412b802d0056 0xb84027804d0306 0xb6416982790102) (w 0x1440f6822b05b6 0x94188823b002e 0x6402a830700ba 0x56c18082fb02c2))) (q (q (w 0xc3c06c81eb03b2 0x6002830d0342 0x5e11580bb04ad 0x5c11d832d0621) (w 0xa9415182d305be 0x7641808029030a 0x1418681610316 0x40cc817905fa)) (q (w 0x618780d90222 0x4c200bc2170391 0x52c0c4802d0056 0x9fc19382a7034e) (w 0x6401a804d04fa 0x1c417d830105fe 0x64c17e807900d6 0x60a012c053032a)))) (q (q (q (w 0xc9c15381a70296 0xd4026827d04fe 0xbec18082ff0032 0x14c03c806b00e2) (w 0xa40c2402b804a 0xb7c0ec82a30602 0xde064823b04b2 0xb7c07e832b04b1)) (q (w 0xe615582a3051e 0x61401481d90601 0x32401b83110072 0xc1c012802b05fa) (w 0x5bc029816100da 0x444002830d01b2 0x1fc16181fc804b 0xc3c01280008057))) (q (q (w 0x6600c807a8003 0xc22012c1ed0415 0xcba000c00103ae 0x3bc081403780b2) (w 0xe406a81048073 0xbf413c80368073 0x7b411580db05b6 0x7fc028823904c6)) (q (w 0xbec184816104ba 0xe4182803b02b6 0x75c184830103d6 0x3640ec8005061a) (w 0xde0888001032e 0x3b407e80070135 0x8ac16d828f04f2 0x5f413181ed018a))))))) (q (q (q (q (q (q (w 0x9740ff80510472 0xc1c0ad82fb00ba 0x58418081eb006e 0x1418681d70612) (w 0x40cb80d903b2 0x92419640078222 0x406c80070622 0x7a409940078222)) (q (w 0x8aa000c0070002 0x69415882d5004a 0xbfc18880350476 0x50c09f81d1063a) (w 0xc340b080010362 0x55c0f54007800a 0x40ec8301000e 0x6417e4007861e))) (q (q (w 0x6603a807105f6 0x99411d81bb00f9 0x2f4128402585fe 0x87401ac271065a) (w 0x58400c80250622 0x43c0f281d90602 0x14186830f0002 0x882003c309000e)) (q (w 0xac4189825703f6 0xb040db80aa806f 0x52c08a81ef0346 0xa8c16881830456) (w 0x8840fd825705be 0x8ec09d8219006e 0x62c00081e702c2 0xde1878005061a)))) (q (q (q (w 0x43c01a821d0001 0xc4400081cf000a 0x1e0038309006e 0x3e404282030445) (w 0x8341388245006f 0x6d417f81b1043a 0x60c0a381de8073 0xac419382a70572)) (q (w 0x77c19281828077 0xec0d181450296 0xde12680368077 0x89201fc08d03f9) (w 0x1160ef8041829e 0xea023c25504ad 0x754088404d82c2 0xc1c07b827103a6))) (q (q (w 0x13e02b805f05fe 0x3cc08280d70109 0x9ac04f821480a3 0x224180405584ce) (w 0xbfc07b810280af 0x14c0328061060e 0x1760c7804c80b3 0xb340fe810700a9)) (q (w 0x23405b82770592 0x9ac12b8259013e 0xaec179831304ce 0x9c2030c1df0572) (w 0x85c01a826d006e 0x6cc0da831105fe 0xde114805d0362 0x17609281210441))))) (q (q (q (q (w 0x1ae112812b0445 0x434036c1f10159 0xdc18682170006 0x1c60c7803b02ba) (w 0x24c08581f10391 0xec0ae830d0342 0xee0c7803700e2 0x5a038c1f10415)) (q (w 0xc340d0803903e2 0xec0d98311006e 0xbf40148300802f 0xde080806f00ce) (w 0xc3c1368239008d 0x61c00f81648073 0x144081401f8306 0xbf40298063060e))) (q (q (w 0x76c180403b80b2 0xc52024c04900a3 0x82033c0030402 0x17418a402181f6) (w 0x4d404281110406 0x1c405080bd0486 0x85c138826d050a 0x78c0a4809080df)) (q (w 0xaec0ed83010112 0xaac153800f04f2 0x5740b481830012 0x44c08c80ad0146) (w 0x86c033810d023a 0x1bc0f8818f0006 0x54c069801e801f 0x59c049401f828e)))) (q (q (q (w 0x46400440758222 0x804056831502d2 0x5409a8075021a 0x6fc007828500e2) (w 0x6c40f8806f0622 0x18c07a803a801f 0xacc0e1804103c6 0x38200ac3110212)) (q (w 0x9c018800d04aa 0x16417e8115030e 0x360a981e300a6 0x4f40f1804f00a1) (w 0xa8c15e800d002a 0x43416f82e705d2 0xd401c817902fa 0xc4410b827104da))) (q (q (w 0x36184818f0362 0x5612b803f04b1 0x2fc01b80b10151 0xc605a80e9018a) (w 0x3a407581390131 0xc1c03981028077 0x3a405280310076 0xbec0c1818702c6)) (q (w 0xbfc0a3815503ba 0x76c02b40318382 0xc401fc1e30077 0xbcc15e822d04d2) (w 0xba414782a305a2 0x5417582df05c2 0xb0c160828703de 0x8ec0df80df0156)))))) (q (q (q (q (q (w 0x6ba018c21b0426 0xc1414b80430412 0x31401b830701d6 0xc4c134825901d2) (w 0xc3c15c82bb05e6 0x63c01f8213031e 0x60c0c3815d0436 0x3140104037831e)) (q (w 0x78c12c80e900a6 0xbcc15d82df04d2 0xdc15282a70546 0xc408e8153022a) (w 0x8ec0c781b10426 0x70417f830f061a 0x5c184800f001a 0x76c09b83008043))) (q (q (w 0x61c024814c8063 0xc1401e80e4806f 0x3a402f80eb0602 0x85413480e901e2) (w 0x294029803b013a 0xbcc15e822d03c6 0xb7c17082e905a2 0xb2c160801503de)) (q (w 0x37c08480ab0586 0x11a01ec2ff0476 0x78c15d803f8626 0x10e187823b031e) (w 0x83c01d80a10061 0xdc01f829c8063 0x4540218031025e 0x6fc0c78041007a)))) (q (q (q (w 0x704187830d0476 0x5c184800f001a 0xb0c00a40378042 0xb7c023403d81be) (w 0x8ec01080370546 0xc3c007830d001a 0x3600b8309031e 0xc4410b806f0069)) (q (w 0xc24006816f037a 0x152006c1b1002e 0xf416582e105e6 0xb2a007c23b0212) (w 0xb7c02a801501fe 0x60c15282a305e6 0x54c0a8800f02be 0x8ec030823b028e))) (q (q (w 0xba415e8044801f 0x3c18882170072 0x71a010c00d061e 0x3c188821700d6) (w 0x3400b8309061e 0xc8c00f400f8042 0x860a88153007a 0x2dc04682770591)) (q (w 0x95c12c8015013e 0xbcc16f826704d6 0x5740c182a50546 0x51c010816f00da) (w 0x86c038401582a6 0x5c18481ab0076 0x7c15382bb03c2 0x5411c823d0466))))) (q (q (q (q (w 0xc440f8830f02a2 0x3c186800d00de 0xaa00ac0170612 0x27c05b808d023a) (w 0x9ac12b8259052e 0x1d200fc30f04ce 0x19c1008071026a 0x5740b54021862a)) (q (w 0xbcc1898183003e 0xadc15c82bb0546 0x1bc00a831103be 0xc34010811303e2) (w 0x5c184800d001e 0x4c00d82fa802b 0x240aa80530022 0x48408c81df03c2))) (q (q (w 0xa9c00182bb024e 0x6a40c180710422 0x44c0f8815d02d2 0x24c10b805c8007) (w 0x54011800300da 0xc3400681f10042 0x63c00b8309001e 0x1a400c83008007)) (q (w 0x3e1008226801b 0x7ca003c1d7000d 0xa94169822b03da 0x4b417e8029030a) (w 0x460c5819f0246 0xc2c187800d0049 0x4c2006c1610006 0x6240c6801d005a)))) (q (q (q (w 0x68c117814b0306 0xbc4151831b05a2 0x804110821304ce 0x4400681eb0362) (w 0x584003811d02b2 0x7640eb83010612 0xc44187830d0476 0x3a006c0030616)) (q (w 0xc2c006800502b2 0x254073400d8006 0x80418c400f81de 0xc2c006800702b2) (w 0x14418440038006 0x7cc005808a800f 0x44c08f400b83ea 0x23c01982fd03ee))) (q (q (w 0x82404281af01ba 0x5d415482230436 0xa84131824b021a 0x3618581ff04ba) (w 0xc0c00780a70609 0x1a007c0cd01aa 0x361848003001a 0x460f981230551)) (q (w 0x4ca009c2090445 0xa40254015829e 0x6bc17e803300b6 0x5e0c581710336) (w 0x97c06180b904a5 0xbc17e830301a2 0xc200cc0270052 0xcc02580890436)))))))) (q (q (q (q (w 0x3c12f401b835e 0x8c418b8239060e 0xa9c16982bb0456 0x5740d68185054a) (w 0xc3400b80190036 0x4c00a81ff0316 0xc2c0ff801103da 0x1c184800d0006)) (q (w 0x9740bd82a0800f 0x504094400d83fe 0x7fc006822702ee 0x81c150400d8006) (w 0x864110400f821a 0x1e00680068027 0x3610b81ff0445 0x75c00380158006))) (q (q (w 0x37419940078612 0xa84131824b0446 0xbf400181ff04ba 0xc440d9804d0322) (w 0x5e185830d000e 0x5a00cc0cb04c1 0x7fc1504017802a 0x5c0078001021e)) (q (w 0x43c000400f8006 0x7fc0014001821a 0x6c14883188037 0x3e00b8001001e) (w 0x1c0d9818b0099 0xc42003c00f061a 0x1e1858007002a 0x67400082910025)))) (q (q (q (w 0x6c0078003000e 0x3e0f88010800f 0x9aa008c2410031 0x2540714013851a) (w 0x3a40758305015e 0x21417e80650026 0x33406780d1060e 0x9ec0054013818a)) (q (w 0x2404b8210802b 0x21411b81690356 0x2613180110182 0x3e00d800f000d) (w 0x5411c82410025 0x6c0f8825d04c6 0xc2c00180070366 0x22008c311001e))) (q (w 0x9ec0fa800b0232 0x7fc18a81f10552 0xc00380110612 0x26001800d001e) (w 0x41488207044d 0xc0048007000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok184757 : (runProg 5 (evenMask 217) (s184757,get4 s184757 0) p184757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  intro h39 h55 h59 h87 h88 h95 h107 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u43 := (R (R (R Z4023 u23 23) u87 87) u107 107)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u115 := (R (R (R Z4028 u23 23) u51 51) u87 87)
  have u117 := (R (R (R Z4029 u23 23) u53 53) u87 87)
  have good : Claims4 f s184757 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u120 (R u115 Z2679 115) 120),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z906 82),Z3467,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3963 u23 23) u87 87),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u43 Z2179 43)⟩,⟨⟨(R u65 Z447 65),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1107 82),Z3697,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u98 Z1826 98),Z2276⟩,⟨⟨Z652,Z2995,Z652,Z652⟩,⟨Z1369,Z3773,Z1369,Z1369⟩,(R u98 Z1942 98),Z2345⟩,⟨⟨Z790,(R (R Z3120 u123 123) u128 128),Z790,Z790⟩,⟨Z1478,Z3859,Z1478,Z1478⟩,(R u43 Z2076 43),(R (R Z2458 u47 47) u64 64)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u117 Z2732 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u115 Z953 115),Z3589,(R u115 Z953 115),(R u115 Z953 115)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z4024 u23 23) u87 87),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R (R u43 Z2196 43) u47 47) u59 59)⟩,⟨⟨(R u43 Z519 43),Z2912,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1256 u17 17),Z3722,(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R u98 Z1836 98),Z2307⟩,⟨⟨Z729,Z3003,Z729,Z729⟩,⟨Z1413,Z3800,Z1413,Z1413⟩,(R u55 (R u39 Z1968 39) 55),Z2363⟩,⟨⟨Z807,(R (R Z3199 u61 61) u64 64),Z807,Z807⟩,⟨Z1500,Z3863,Z1500,Z1500⟩,Z2109,(R u111 Z2470 111)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1000 82),Z3632,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4033 u23 23) u87 87),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u43 Z2230 43)⟩,⟨⟨Z613,(R (R Z2938 u59 59) u61 61),Z613,Z613⟩,⟨Z1280,Z3737,Z1280,Z1280⟩,(R u39 Z1854 39),Z2329⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z3015 u114 114),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1430,Z3833,Z1430,Z1430⟩,(R u39 Z2013 39),Z2370⟩,⟨⟨Z816,(R (R Z3227 u125 125) u128 128),Z816,Z816⟩,⟨Z1536,Z3873,Z1536,Z1536⟩,(R u98 Z2145 98),(R u117 (R u115 Z2525 115) 117)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R u120 (R u117 Z2782 117) 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u117 Z1069 117),Z3641,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u115 Z1782 115),Z2262⟩,⟨⟨Z633,Z2965,Z633,Z633⟩,⟨(R u82 Z1323 82),Z3759,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R Z1900 u97 97) u103 103),Z2337⟩,⟨⟨Z782,(R (R Z3094 u59 59) u64 64),Z782,Z782⟩,⟨Z1438,Z3840,Z1438,Z1438⟩,(R u120 Z2054 120),(R u127 (R u111 Z2418 111) 127)⟩,⟨⟨Z821,Z3339,Z821,Z821⟩,⟨Z1546,Z3881,Z1546,Z1546⟩,(R u98 Z2157 98),(R (R (R u115 Z2646 115) u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 (R u115 Z2680 115) 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z910 82),Z3489,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z4017 u23 23) u87 87),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩,(R (R (R u43 Z2191 43) u47 47) u59 59)⟩,⟨⟨(R u65 Z452 65),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1109 82),Z3716,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u98 Z1827 98),(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z654,Z2997,Z654,Z654⟩,⟨(R (R Z1390 u95 95) u123 123),Z3794,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z1948 98),Z2354⟩,⟨⟨Z793,(R (R Z3122 u123 123) u128 128),Z793,Z793⟩,⟨(R (R Z1495 u95 95) u125 125),Z3860,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u43 Z2080 43),(R (R Z2460 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z964 u81 81) u87 87),Z3613,(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨(R u98 Z1735 98),(R (R Z4025 u23 23) u87 87),(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2223⟩,⟨⟨(R u43 Z525 43),(R (R Z2933 u59 59) u61 61),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1265,Z3724,Z1265,Z1265⟩,(R u98 Z1837 98),(R u111 Z2313 111)⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3007,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1424,Z3813,Z1424,Z1424⟩,(R u55 (R u39 Z1970 39) 55),Z2367⟩,⟨⟨Z810,(R (R Z3200 u61 61) u64 64),Z810,Z810⟩,⟨Z1504,Z3864,Z1504,Z1504⟩,(R (R Z2112 u97 97) u107 107),(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2753,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z3633,Z1023,Z1023⟩,Z1746,(R u43 Z2231 43)⟩,⟨⟨Z618,(R (R Z2959 u123 123) u125 125),Z618,Z618⟩,⟨(R Z1282 u81 81),Z3745,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u39 Z1867 39),Z2332⟩,⟨⟨Z777,(R Z3016 u114 114),Z777,Z777⟩,⟨Z1432,Z3835,Z1432,Z1432⟩,(R u39 Z2016 39),Z2374⟩,⟨⟨Z817,Z3317,Z817,Z817⟩,⟨Z1539,Z3874,Z1539,Z1539⟩,(R u98 Z2148 98),(R (R (R u115 Z2641 115) u119 119) u123 123)⟩⟩,⟨⟨⟨Z401,(R u120 (R u117 Z2783 117) 120),Z401,Z401⟩,⟨(R (R Z1070 u81 81) u87 87),Z3656,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2265⟩,⟨⟨Z634,Z2966,Z634,Z634⟩,⟨(R u82 Z1329 82),Z3760,(R u82 Z1329 82),(R u82 Z1329 82)⟩,Z1905,Z2339⟩,⟨⟨Z784,Z3112,Z784,Z784⟩,⟨Z1439,Z3841,Z1439,Z1439⟩,(R u120 Z2057 120),(R u127 (R u111 Z2424 111) 127)⟩,⟨⟨Z822,Z3460,Z822,Z822⟩,⟨Z1618,(R (R Z3900 u23 23) u87 87),Z1618,Z1618⟩,(R u98 Z2160 98),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u115 Z2682 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3496,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z4018 u23 23) u87 87),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩,(R (R (R u43 Z2193 43) u47 47) u59 59)⟩,⟨⟨Z498,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z498,Z498⟩,⟨Z1235,Z3718,Z1235,Z1235⟩,(R u98 Z1828 98),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z720,Z2998,Z720,Z720⟩,⟨Z1394,Z3795,Z1394,Z1394⟩,(R u55 (R u39 Z1961 39) 55),Z2356⟩,⟨⟨Z796,Z3177,Z796,Z796⟩,⟨(R (R Z1496 u95 95) u125 125),Z3861,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R Z2089 u33 33),(R u111 Z2465 111)⟩⟩,⟨⟨⟨Z141,(R (R (R u117 Z2748 117) u119 119) u125 125),Z141,Z141⟩,⟨(R u18 Z985 18),Z3615,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u98 Z1736 98),(R (R Z4031 u23 23) u87 87),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u43 Z2226 43)⟩,⟨⟨(R u43 Z530 43),(R (R Z2934 u59 59) u61 61),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1268,Z3733,Z1268,Z1268⟩,(R u98 Z1839 98),(R u111 Z2315 111)⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z3010,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1427,Z3817,Z1427,Z1427⟩,(R (R u39 Z1980 39) u47 47),Z2368⟩,⟨⟨Z813,(R (R Z3224 u125 125) u128 128),Z813,Z813⟩,⟨Z1516,Z3866,Z1516,Z1516⟩,(R (R Z2116 u97 97) u107 107),Z2488⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u117 Z1058 117),Z3635,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u43 (R u39 Z1751 39) 43),(R u43 Z2233 43)⟩,⟨⟨Z622,(R (R Z2960 u123 123) u125 125),Z622,Z622⟩,⟨(R u18 Z1293 18),Z3756,(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u117 Z1886 117),Z2333⟩,⟨⟨Z779,(R Z3017 u114 114),Z779,Z779⟩,⟨Z1433,Z3837,Z1433,Z1433⟩,(R u39 Z2020 39),Z2375⟩,⟨⟨Z818,Z3327,Z818,Z818⟩,⟨Z1541,Z3875,Z1541,Z1541⟩,(R u98 Z2151 98),(R (R (R u115 Z2642 115) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R u120 Z2793 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1076,Z3683,Z1076,Z1076⟩,Z1799,Z2266⟩,⟨⟨Z648,Z2977,Z648,Z648⟩,⟨(R u82 Z1332 82),Z3762,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u34 Z1916 34),Z2341⟩,⟨⟨Z785,(R (R Z3118 u123 123) u128 128),Z785,Z785⟩,⟨Z1440,Z3854,Z1440,Z1440⟩,Z2064,Z2450⟩,⟨⟨Z823,Z3462,Z823,Z823⟩,⟨(R (R Z1629 u31 31) u64 64),(R (R Z3922 u23 23) u87 87),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,(R u98 Z2163 98),(R (R (R Z2670 u50 50) u51 51) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z2690 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u115 Z952 115),Z3560,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u34 Z1719 34),(R (R Z4019 u23 23) u87 87),(R u34 Z1719 34),(R u34 Z1719 34)⟩,(R (R (R u43 Z2195 43) u47 47) u59 59)⟩,⟨⟨Z512,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z512,Z512⟩,⟨Z1248,Z3719,Z1248,Z1248⟩,(R u98 Z1829 98),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z723,Z3001,Z723,Z723⟩,⟨Z1412,Z3799,Z1412,Z1412⟩,(R u55 (R u39 Z1964 39) 55),Z2361⟩,⟨⟨Z806,(R (R Z3198 u61 61) u64 64),Z806,Z806⟩,⟨(R (R Z1497 u95 95) u125 125),Z3862,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2096,(R u111 Z2466 111)⟩⟩,⟨⟨⟨Z194,(R (R (R u117 Z2750 117) u119 119) u125 125),Z194,Z194⟩,⟨(R u82 Z998 82),Z3619,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u98 Z1739 98),(R (R Z4032 u23 23) u87 87),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u43 Z2229 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z2935 u59 59) u61 61),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1274,Z3735,Z1274,Z1274⟩,Z1852,(R Z2327 u125 125)⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z3013 u114 114),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1429,Z3830,Z1429,Z1429⟩,Z2011,Z2369⟩,⟨⟨Z815,(R (R Z3226 u125 125) u128 128),Z815,Z815⟩,⟨Z1528,Z3868,Z1528,Z1528⟩,Z2117,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R u120 (R u117 Z2781 117) 120),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u117 Z1059 117),Z3639,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u43 (R u39 Z1764 39) 43),Z2261⟩,⟨⟨Z631,(R (R Z2964 u123 123) u125 125),Z631,Z631⟩,⟨(R u18 Z1299 18),Z3758,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u117 Z1888 117),Z2335⟩,⟨⟨Z781,(R (R Z3092 u59 59) u64 64),Z781,Z781⟩,⟨Z1437,Z3839,Z1437,Z1437⟩,(R u120 Z2051 120),(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨Z819,Z3328,Z819,Z819⟩,⟨Z1542,Z3876,Z1542,Z1542⟩,(R u98 Z2154 98),(R (R (R u115 Z2645 115) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u1 Z421 1),(R u120 Z2897 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u18 Z1094 18),Z3684,(R u18 Z1094 18),(R u18 Z1094 18)⟩,Z1824,Z2267⟩,⟨⟨Z650,Z2994,Z650,Z650⟩,⟨Z1344,Z3763,Z1344,Z1344⟩,(R u98 Z1936 98),Z2343⟩,⟨⟨Z787,(R (R Z3119 u123 123) u128 128),Z787,Z787⟩,⟨(R (R Z1469 u31 31) u61 61),Z3858,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u43 Z2067 43),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3463,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z3943 u23 23) u87 87),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩,Z2166,(R u120 (R u115 Z2678 115) 120)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p184757 ok184757)
