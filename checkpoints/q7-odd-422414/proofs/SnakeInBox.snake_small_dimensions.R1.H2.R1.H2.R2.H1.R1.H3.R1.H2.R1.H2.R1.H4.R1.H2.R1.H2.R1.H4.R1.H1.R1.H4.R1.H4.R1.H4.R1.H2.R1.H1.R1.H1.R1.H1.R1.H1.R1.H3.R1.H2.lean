import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573786 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (lf 11879653513) (lf 58829979623499) (lf 1117020816129196200)) (node (node (lf 96216999387275) (lf 119856431841296) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688749) (lf 63227757748243) (lf 16443662515)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 31339772796951) (lf 123709622509769) (lf 14020102025498824769596)) (node (lf 121506840682637) (lf 103916399665309) (lf 9298154428528259072156) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (lf 129204361732267) (lf 1053955576194228362) (lf 129207784521898)) (node (node (lf 2214731791) (lf 123155503644696) (lf 2214731791) (lf 2214731791)) (lf 11879686289) (lf 6241853525) (lf 13724918087124272185396)) (node (node (lf 48932092846101) (lf 123159127523406) (lf 48932092846101) (lf 48932092846101)) (lf 66524279136297) (lf 51133398278171) (lf 8658067577)) (node (lf 10805813393) (lf 12685090977) (lf 123709823844512) (lf 3506487))) (node (node (node (lf 756688309946753158) (lf 3342709) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 1695823) (lf 139104396091597)) (node (node (lf 3422773267) (lf 133051376877596) (lf 3422773267) (lf 3422773267)) (lf 11289920815357093109778) (lf 52232775720983) (lf 2040039)) (node (node (lf 32437539397643) (lf 126458467762266) (lf 32437539397643) (lf 32437539397643)) (lf 33539064487963) (lf 1810525) (lf 3416479)) (node (lf 56628003282983) (lf 56630687948871) (lf 1612345848116297798) (lf 3342661))) (node (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (lf 34637770743847) (lf 6510206993) (lf 16175169768)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (lf 4094107701) (lf 1777753) (lf 13872528070710125199416)) (node (node (lf 981870491076804746) (lf 138553901154406) (lf 981870491076804746) (lf 981870491076804746)) (lf 846779546229620890) (lf 123709890977997) (lf 3490073)) (node (lf 819750800968704134) (lf 1035941177416278150) (lf 62129454243881) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 58829174300683) (lf 59930564976683)) (node (node (lf 113811198713999) (lf 131951059927056) (lf 113811198713999) (lf 113811198713999)) (lf 62125695672337) (lf 133605361361107) (lf 16309313715)) (node (node (lf 819738705199775878) (lf 113262180548666) (lf 819738705199775878) (lf 819738705199775878)) (lf 11437260579666835947558) (lf 136904298930389) (lf 139104664395965)) (node (lf 8117414157133615939724) (lf 12685058205) (lf 6510338127) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 7315497035) (lf 62129722712109)) (node (node (lf 3288604689) (lf 133051108442136) (lf 3288604689) (lf 3288604689)) (lf 16174686353) (lf 14564368595) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 133054732320846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639157) (lf 12765570287955625000986) (lf 8658034785)) (node (lf 123705863905425) (lf 12617973936) (lf 1859683) (lf 3440955))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (lf 11879686315) (lf 113813078204559) (lf 1135039063399416012)) (node (node (lf 10134659219) (lf 1490998) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 12617996333166656897094) (lf 1990871)) (node (node (lf 50031738707979) (lf 136354072559706) (lf 50031738707979) (lf 50031738707979)) (lf 11584834534455804051482) (lf 53332555816989) (lf 3547567)) (node (lf 56628540203047) (lf 12027664488512367419398) (lf 15638257891) (lf 3162443))) (node (node (node (lf 774704907479523466) (lf 3408255) (lf 774704907479523466) (lf 774704907479523466)) (lf 11142112670088899641358) (lf 7583932433) (lf 132506990739632)) (node (node (lf 117108525703317) (lf 128654538260526) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 53332287348761) (lf 16712114361)) (node (node (lf 33537319477275) (lf 138554169589866) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860085) (lf 121510733455517) (lf 3293467)) (node (lf 1384489) (lf 5973286983) (lf 66528037642281) (lf 3473755)))) (node (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 129206509478091) (lf 1630361895557480490)) (node (node (lf 927820697673220230) (lf 85772107743256) (lf 927820697673220230) (lf 927820697673220230)) (lf 97318524526737) (lf 1089990970954121427) (lf 2007157)) (node (node (lf 963870385950048390) (lf 126456320278586) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107957927) (lf 123709622395033) (lf 139104597278908)) (node (lf 18143888220177) (lf 16980091037) (lf 12913153249393756520526) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (lf 1053937981860438154) (lf 630797) (lf 68727060930605)) (node (node (lf 97317584773263) (lf 102265050841116) (lf 97317584773263) (lf 97317584773263)) (lf 63225610018867) (lf 16443449557) (lf 139104933028021)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622745) (lf 121510733439131) (lf 3195139)) (node (lf 368681) (lf 630857) (lf 194621209395299) (lf 3178813))) (node (node (node (lf 5033385995) (lf 3539321) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 13893189774) (lf 1135039063399170220)) (node (node (lf 10403111059) (lf 1785946) (lf 10403111059) (lf 10403111059)) (lf 1089973376620331187) (lf 119311441748167) (lf 1761463)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 68725987057749) (lf 3211535)) (node (lf 100617059377319) (lf 127008023060679) (lf 15504007367) (lf 3457359))) (node (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 7584096273) (lf 64329148424243)) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 53332287332377) (lf 1121530463204868280)) (node (node (lf 85835946946058649289785356) (lf 136355683172466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570810909) (lf 139103322218709) (lf 3244321)) (node (lf 7046832169) (lf 14564270279) (lf 136905372803303) (lf 3318163)))) (node (node (node (node (lf 4764852231) (lf 3457387) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 120410416439435) (lf 129758144512202)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 1744981) (lf 68727329415253)) (node (node (lf 31338296188951) (lf 136351925076026) (lf 31338296188951) (lf 31338296188951)) (lf 1515577) (lf 9150562459341049888920) (lf 1056863)) (node (lf 1297054836503805968) (lf 4228341815) (lf 6510288929) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (lf 3288703019) (lf 15906611405) (lf 132507057873101)) (node (node (lf 792721505079361672) (lf 123155772080156) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 1761367) (lf 1117027414004367540)) (node (node (lf 7969822190145161560200) (lf 133055269191766) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622825) (lf 120960977617050) (lf 3285391)) (node (lf 1482925) (lf 1745101) (lf 16242262243) (lf 3178821))) (node (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 7583948877) (lf 7584194609)) (node (node (lf 14161240211) (lf 1966192) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 14430134471) (lf 66528306077753)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 68725987057693) (lf 3522835)) (node (lf 127005875314855) (lf 118211393151111) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 43433863536651) (lf 100065222246416) (lf 43433863536651) (lf 43433863536651)) (lf 96768768688270) (lf 63228026200147) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 66526963769369) (lf 68727329235005)) (node (lf 85837127663781805736230924) (lf 12685107381) (lf 139103322218653) (lf 3227941)) (node (lf 12416524455) (lf 14564270217) (lf 136905372803241) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (lf 15637815465) (lf 58829040082955) (lf 1117024664621220008)) (node (node (lf 113809185431691) (lf 123154966773776) (lf 113809185431691) (lf 113809185431691)) (lf 26941189333009) (lf 63228026183699) (lf 134706483716275)) (node (node (lf 118207768879251) (lf 133053121708086) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930775) (lf 136904298930391) (lf 14020102025498287898684)) (node (lf 121508719730837) (lf 139100906021045) (lf 9298167940976408625308) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 1053962173263995018) (lf 1941613)) (node (node (lf 3288473615) (lf 126454038577176) (lf 3288473615) (lf 3288473615)) (lf 16174686381) (lf 7852466261) (lf 13724936101522781667380)) (node (node (lf 48932092911641) (lf 126457662455886) (lf 48932092911641) (lf 48932092911641)) (lf 66524279136281) (lf 51133398212635) (lf 8658067569)) (node (lf 123705863938193) (lf 12685025441) (lf 15101296800) (lf 3522871))) (node (node (node (lf 900812294115631238) (lf 3252619) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 5302181903) (lf 139104396091565)) (node (node (lf 5570256915) (lf 136349911810076) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 52232641470535) (lf 2040023)) (node (node (lf 50029725442059) (lf 128657491050586) (lf 50029725442059) (lf 50029725442059)) (lf 33539064422427) (lf 53332555817045) (lf 3449251)) (node (lf 30239321546759) (lf 47834057990151) (lf 1612345848116297766) (lf 3162439))) (node (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (lf 25841409253391) (lf 7583948817) (lf 132506990739632)) (node (node (lf 46731190542357) (lf 117659421818926) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 48934106603545) (lf 13872528070710125068344)) (node (node (lf 981886983818403986) (lf 131957099724906) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816283967642) (lf 139103322218715) (lf 3522841)) (node (lf 1035927981531660455) (lf 1035945575462789254) (lf 66527500755017) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 12175256455500821782538) (lf 1630362445917470794)) (node (node (lf 113811198697611) (lf 133050571571216) (lf 113811198697611) (lf 113811198697611)) (lf 62125695639569) (lf 133605361377491) (lf 16309182643)) (node (node (lf 963853893275631750) (lf 117660227125306) (lf 963853893275631750) (lf 963853893275631750)) (lf 11437260579666835947542) (lf 123709622493337) (lf 139104127525053)) (node (lf 8117414155484147122316) (lf 16980091061) (lf 6376087639) (lf 3408175))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 5167996941) (lf 68726792478797)) (node (node (lf 82208726765350394861289480) (lf 136349643374616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8855234388183685070992) (lf 14832804051) (lf 139104664576181)) (node (node (lf 84628054252200188107210760) (lf 136353267253326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639145) (lf 12765570287955624935450) (lf 8657969249)) (node (lf 15100813465) (lf 12617973920) (lf 63229100089443) (lf 3473723))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (lf 12684992683) (lf 13893189830) (lf 1135039063399415980)) (node (node (lf 10403094675) (lf 1523770) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 12617996333166656897046) (lf 1990839)) (node (node (lf 10404224881745549475850) (lf 138553095848026) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 11584834534455803985946) (lf 68725718605909) (lf 3383707)) (node (lf 56628003266567) (lf 118211393167559) (lf 15638257863) (lf 3293515))) (node (node (node (lf 918820095555379338) (lf 3441023) (lf 918820095555379338) (lf 918820095555379338)) (lf 11142112669538808283150) (lf 7584096329) (lf 1990771)) (node (node (lf 954848893111279762) (lf 131953073193006) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058227) (lf 66526426882121) (lf 16712016089)) (node (node (lf 15944730714125) (lf 133057014022256) (lf 15944730714125) (lf 15944730714125)) (lf 33539064438813) (lf 139103053766861) (lf 3490077)) (node (lf 3288670247) (lf 7047028807) (lf 62129453998121) (lf 3490139)))) (node (node (node (node (lf 4764803079) (lf 3359083) (lf 4764803079) (lf 4764803079)) (lf 58827831877675) (lf 129207314784459) (lf 130307900334283)) (node (node (lf 927837190414786698) (lf 1245208) (lf 927837190414786698) (lf 927837190414786698)) (lf 132503030849709) (lf 981902380739747986) (lf 68727597867123)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 12416639155) (lf 136904298930329) (lf 139104060407996)) (node (lf 53328528777241) (lf 139100905971869) (lf 1843297) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944578930204810) (lf 14832738507) (lf 13429734148749316948012)) (node (node (lf 97317584773257) (lf 113260167282716) (lf 97317584773257) (lf 97317584773257)) (lf 63225878454323) (lf 14564368533) (lf 139104664330421)) (node (node (lf 7969822190145161576596) (lf 126458199326806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622837) (lf 121510733373595) (lf 3219847)) (node (lf 160532187676712) (lf 178126521466952) (lf 133606435250403) (lf 3244349))) (node (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 13893157006) (lf 1974385)) (node (node (lf 12013723795) (lf 1835104) (lf 12013723795) (lf 12013723795)) (lf 1089971177462849682) (lf 14564384979) (lf 1117025763931635894)) (node (node (lf 120407060603027) (lf 133055940280416) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 53332555767837) (lf 3244303)) (node (lf 96218610196615) (lf 118210990497927) (lf 15504007335) (lf 3490127))) (node (node (node (lf 25839664226315) (lf 83572547584016) (lf 25839664226315) (lf 25839664226315)) (lf 96218744414351) (lf 1728595) (lf 63228563054643)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 12416622741) (lf 66526426865689) (lf 2072701)) (node (node (lf 85837127537679366701088780) (lf 138554706460786) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570745373) (lf 123709890928797) (lf 3293473)) (node (lf 7046897705) (lf 15638012103) (lf 132506789404873) (lf 3375457)))) (node (node (node (node (lf 4764917767) (lf 3506539) (lf 4764917767) (lf 4764917767)) (lf 10994520702001000833034) (lf 129206509461643) (lf 129758144512170)) (node (node (lf 1140973581) (lf 113259898847256) (lf 1140973581) (lf 1140973581)) (lf 11879702673) (lf 5973385299) (lf 68727329415221)) (node (node (lf 31337759301641) (lf 138550948364346) (lf 31337759301641) (lf 31337759301641)) (lf 31339772813337) (lf 9150593986187843141784) (lf 1056831)) (node (lf 88521223381137) (lf 4228341807) (lf 106390194929471084095537184) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3473779) (lf 40133852274697) (lf 40133852274697)) (lf 4094009387) (lf 14832738445) (lf 132507057873069)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 52232775721043) (lf 1135041812513849524)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 120960977551514) (lf 3293443)) (node (lf 12081004712) (lf 14228750536) (lf 1892455) (lf 3195205))) (node (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 6510207049) (lf 7584161841)) (node (node (lf 14161436819) (lf 1982578) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 14430134423) (lf 66528305946681)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (lf 103366643826858) (lf 68725718556701) (lf 3277079)) (node (lf 100617059360903) (lf 127007486173319) (lf 1908841) (lf 3424599))) (node (node (node (lf 43433863536647) (lf 102264245534736) (lf 43433863536647) (lf 43433863536647)) (lf 96768768655502) (lf 63227623530515) (lf 1666395090623021106)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 9002857885867424759956) (lf 66526426767385) (lf 68726792364093)) (node (lf 103914654638235) (lf 12685107373) (lf 139103053717661) (lf 3309861)) (node (lf 11342766217) (lf 15638012041) (lf 132506789159081) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (lf 12416524425) (lf 58829979639883) (lf 1925227)) (node (node (lf 96216999387271) (lf 126453501706256) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 12470512451469814947858) (lf 134706483585203)) (node (node (lf 100615582834823) (lf 136351656640566) (lf 100615582834823) (lf 100615582834823)) (lf 34638307680295) (lf 123709622509721) (lf 139104664527069)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 6510338139) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 1679437) (lf 68727060930667)) (node (node (lf 1140957193) (lf 128653061865496) (lf 1140957193) (lf 1140957193)) (lf 11879653521) (lf 7852499029) (lf 13724936103172250435636)) (node (node (lf 84626873552489231146975240) (lf 128656685744206) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279119897) (lf 50033349713947) (lf 8658067553)) (node (lf 15100813469) (lf 12416589985) (lf 15101264032) (lf 3359035))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315365933) (lf 43435743043599) (lf 132507057627309)) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (lf 100617462112403) (lf 52232641470487) (lf 2039991)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 32439015923739) (lf 53332555817037) (lf 3482023)) (node (lf 56628540153895) (lf 56630151012359) (lf 1612345848116068390) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (lf 11142112670088899674150) (lf 7584096333) (lf 16175169712)) (node (node (lf 86321931657363) (lf 123156980039726) (lf 86321931657363) (lf 86321931657363)) (lf 7852236853) (lf 53332287348809) (lf 13872528070709319761976)) (node (node (lf 981886983818403978) (lf 133056611369066) (lf 981886983818403978) (lf 981886983818403978)) (lf 1548349) (lf 123709890977949) (lf 3244315)) (node (lf 1035923583082487942) (lf 1646665) (lf 66527500754985) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 12175328513094859710474) (lf 1630362445917470762)) (node (node (lf 113811198697607) (lf 136349106503696) (lf 113811198697607) (lf 113811198697607)) (lf 11216124826914660876304) (lf 120410953375891) (lf 133605898215603)) (node (node (lf 963870386017198226) (lf 119859250413626) (lf 963870386017198226) (lf 963870386017198226)) (lf 11437260579666835849238) (lf 136903762026649) (lf 139104597410012)) (node (lf 8117414157133615890572) (lf 12684992669) (lf 6376087631) (lf 3440943))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (lf 837765199746654346) (lf 761933) (lf 68726792478765)) (node (node (lf 88520417992845) (lf 138548666662936) (lf 88520417992845) (lf 88520417992845)) (lf 1466419) (lf 16443416787) (lf 134706483601589)) (node (node (lf 84628054252200188107194376) (lf 138552290541646) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416639129) (lf 12765570287405265141786) (lf 3162371)) (node (lf 15100813457) (lf 12617908384) (lf 194620672491619) (lf 3506491))) (node (node (node (lf 1812062219) (lf 3473785) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 113813011087502) (lf 1080994218401956012)) (node (node (lf 12013707411) (lf 1687630) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 12617996333166656798742) (lf 1892567)) (node (node (lf 10404368996933625331722) (lf 126458870415456) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 11584825526706189451290) (lf 68725718605901) (lf 3408135)) (node (lf 56628540137479) (lf 127007486189767) (lf 15638257831) (lf 3342667))) (node (node (node (lf 918828891648401546) (lf 3473791) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 6510157841) (lf 64329148555347)) (node (node (lf 954862087519248530) (lf 133052584837166) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 66526426882073) (lf 16712016057)) (node (node (lf 51131384602653) (lf 136355548954736) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860077) (lf 121510733389981) (lf 3522845)) (node (lf 3825541159) (lf 729161) (lf 13282160193960348811304) (lf 3539291)))) (node (node (node (node (lf 1543626759) (lf 3391851) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 120410282221707) (lf 130307900334251)) (node (node (lf 927837190414786694) (lf 95667712540696) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 1089988771796639890) (lf 66528306159701)) (node (node (lf 31337759301653) (lf 131953878499386) (lf 31337759301653) (lf 31337759301653)) (lf 12416639143) (lf 136903761928345) (lf 1139544861982818492)) (node (lf 53328528777233) (lf 139100905906333) (lf 6510338141) (lf 3309873))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (lf 1053944579064422538) (lf 15906480331) (lf 13429788193594314162220)) (node (node (lf 792713258540826760) (lf 117658213859356) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225475784723) (lf 16443482325) (lf 1135043461982863572)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 120410684874907) (lf 3227907)) (node (lf 1417385) (lf 1679561) (lf 15705358563) (lf 3350935))) (node (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 113813011087502) (lf 7584194665)) (node (node (lf 14161207443) (lf 1884262) (lf 14161207443) (lf 14161207443)) (lf 1089973376486105234) (lf 14564384967) (lf 2039929)) (node (node (lf 102814874558603) (lf 136354475212896) (lf 102814874558603) (lf 102814874558603)) (lf 103916399583387) (lf 68725987057741) (lf 3375377)) (node (lf 127005338443943) (lf 127007083520135) (lf 127008828350631) (lf 3162451))) (node (node (node (lf 25839664226311) (lf 85771570872336) (lf 25839664226311) (lf 25839664226311)) (lf 792729753094504590) (lf 50033618231379) (lf 1666395641519816786)) (node (node (lf 30238247673863) (lf 113261912113206) (lf 30238247673863) (lf 30238247673863)) (lf 16443187381) (lf 66526963769417) (lf 68727329366109)) (node (node (lf 85837127663781805736280084) (lf 138555109113976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11658617006051033448476) (lf 139103322218701) (lf 3178789)) (node (lf 7046766601) (lf 13490512009) (lf 132506789404841) (lf 3408225)))) (node (node (node (node (lf 4765048839) (lf 3539307) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 129207314768011) (lf 129758144315562)) (node (node (lf 1140973577) (lf 117657945423896) (lf 1140973577) (lf 1140973577)) (lf 16174686383) (lf 7852433491) (lf 68727597867093)) (node (node (lf 48932092846103) (lf 117661569302606) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136309) (lf 1794139) (lf 778303)) (node (lf 10805813401) (lf 4228309039) (lf 123709890961569) (lf 3424567))) (node (node (node (lf 92919001391241) (lf 3506547) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 15906480269) (lf 139104127639757)) (node (node (lf 1812127763) (lf 128653330300956) (lf 1812127763) (lf 1812127763)) (lf 63225878437907) (lf 48934106587159) (lf 1135043461982617780)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 9150418326558640242840) (lf 990912328639266970) (lf 3326211)) (node (lf 1368103) (lf 1630279) (lf 57731273482279) (lf 3227973))) (node (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (lf 26941189349415) (lf 7583948873) (lf 13577380161132188991536)) (node (node (lf 7748434236364146507923) (lf 2031736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 14430036119) (lf 70926621024313)) (node (node (lf 120409073868939) (lf 133056342933606) (lf 120409073868939) (lf 120409073868939)) (lf 103366643826842) (lf 68725718491165) (lf 3293463)) (node (lf 127005875364007) (lf 1035945575865450695) (lf 66528037642343) (lf 3473751))) (node (node (node (lf 9961593089371192508422) (lf 113259361976336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 96218677297294) (lf 63228026216531) (lf 16443662563)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 123709622509781) (lf 14020102025498824900700)) (node (lf 121506840682651) (lf 12685107357) (lf 139103053652125) (lf 3326245)) (node (lf 15637749927) (lf 1044953874296258696) (lf 1117024664621465768) (lf 3162467))))) (node (node (node (node (node (lf 141838208024582) (lf 3424615) (lf 141838208024582) (lf 141838208024582)) (lf 15637881001) (lf 50033081278475) (lf 59930565173291)) (node (node (lf 113809185431687) (lf 128652524994576) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 120410953392339) (lf 16309313747)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 119311441666201) (lf 139104664527037)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 6510338135) (lf 3522861))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 630859) (lf 62129722712141)) (node (node (lf 3288473609) (lf 131951596797976) (lf 3288473609) (lf 3288473609)) (lf 16174686377) (lf 7852433429) (lf 139104933028083)) (node (node (lf 84628054144109948558278664) (lf 131955220676686) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279021593) (lf 12765570287955625001034) (lf 8658034801)) (node (lf 10805780625) (lf 103366442483872) (lf 123709823844512) (lf 3391803))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (lf 90673421238059478307651596) (lf 12322848423038629232654) (lf 139104127393965)) (node (node (lf 82814444134824463330082835) (lf 1425454) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816485367955) (lf 47834326425623) (lf 1990887)) (node (node (lf 50031738707987) (lf 133055537627226) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 68725987057755) (lf 3514795)) (node (lf 30239724199943) (lf 56630687883271) (lf 1612345298024710182) (lf 3260743))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (lf 11142112670088899674126) (lf 6510190609) (lf 16175136944)) (node (node (lf 99516339658901) (lf 126455514972206) (lf 99516339658901) (lf 99516339658901)) (lf 7852171285) (lf 66526963769431) (lf 16712114393)) (node (node (lf 1286173) (lf 136355146301546) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 139103053766869) (lf 3277083)) (node (lf 1035927981128999046) (lf 598087) (lf 66528037642313) (lf 3440987)))) (node (node (node (node (lf 9799024774) (lf 3178857) (lf 9799024774) (lf 9799024774)) (lf 32438747504683) (lf 120410416455883) (lf 1630362445917274154)) (node (node (lf 783705509597364358) (lf 138548129792016) (lf 783705509597364358) (lf 783705509597364358)) (lf 11879702701) (lf 133605361344659) (lf 1099011914909499570)) (node (node (lf 963870386017198214) (lf 123157785346106) (lf 963870386017198214) (lf 963870386017198214)) (lf 11437260579116744491030) (lf 136904298930377) (lf 139104597409980)) (node (lf 1318945) (lf 16980091053) (lf 6376054863) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430763) (lf 893005) (lf 68727060930637)) (node (node (lf 97316511015049) (lf 1277980) (lf 97316511015049) (lf 97316511015049)) (lf 32439284441139) (lf 14832836821) (lf 139104933028053)) (node (node (lf 6789122479188201341064) (lf 119861129461846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622839) (lf 121510733439179) (lf 3187075)) (node (lf 1008894837687255184) (lf 12349472928) (lf 194621209362531) (lf 3522875))) (node (node (node (lf 5033287691) (lf 3506553) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 113813011087502) (lf 1135037413930401964)) (node (node (lf 14161191059) (lf 1753174) (lf 14161191059) (lf 14161191059)) (lf 133603213598867) (lf 12617996332616565440534) (lf 1892535)) (node (node (lf 10404369013426299748362) (lf 128657893703776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 11584834533905444192282) (lf 68725718605853) (lf 3522823)) (node (lf 10847144912192706764806) (lf 113812943986823) (lf 128108608413863) (lf 3440975))) (node (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510351) (lf 7583899665) (lf 64329148555315)) (node (node (lf 954862087519273109) (lf 136351119769646) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443154611) (lf 66526963769429) (lf 16711884985)) (node (node (lf 51131384569877) (lf 138554572243056) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860061) (lf 139103053766813) (lf 3178785)) (node (lf 3825606697) (lf 860233) (lf 13282196226605859799080) (lf 3293535)))) (node (node (node (node (lf 2617368583) (lf 3441003) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 927837190347636870) (lf 100065759117336) (lf 927837190347636870) (lf 927837190347636870)) (lf 97318524493969) (lf 1089990970819895442) (lf 66528306159669)) (node (node (lf 48929945346069) (lf 133053390143546) (lf 48929945346069) (lf 48929945346069)) (lf 828762948696850582) (lf 9150593986187843240088) (lf 1139544861982818492)) (node (lf 53328528744465) (lf 9298010295745849426076) (lf 6510321697) (lf 3309875))) (node (node (node (lf 13745036271623) (lf 3391859) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 13758980237) (lf 139104396091627)) (node (node (lf 792721505079378056) (lf 119857237147676) (lf 792721505079378056) (lf 792721505079378056)) (lf 32439284424723) (lf 14832803989) (lf 1135043461982863540)) (node (node (lf 7969822190145161576584) (lf 131955757547606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 120960977617098) (lf 3260675)) (node (lf 1482921) (lf 1745097) (lf 16242229475) (lf 3547567))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 6510207053) (lf 62129722695729)) (node (node (lf 12013756563) (lf 1917034) (lf 12013756563) (lf 12013756563)) (lf 1089973376620322962) (lf 14564384919) (lf 66528306077785)) (node (node (lf 120407060603019) (lf 138553498501216) (lf 120407060603019) (lf 120407060603019)) (lf 102816351084699) (lf 53332555702301) (lf 3490065)) (node (lf 100616656707719) (lf 127008023109831) (lf 15503777959) (lf 3359063))) (node (node (node (lf 43433863553039) (lf 1179664) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 63227757764691) (lf 1666395641519816754)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 12685058197) (lf 53332287234073) (lf 68727329366077)) (node (lf 85837127663781805736280076) (lf 11658900734476825231388) (lf 123709890863261) (lf 3195173)) (node (lf 11879653543) (lf 15638143177) (lf 136905372803273) (lf 3440993)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3178861) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96218878664843) (lf 981897982156300426) (lf 1062978719843958954)) (node (node (lf 26940249612303) (lf 119856968712216) (lf 26940249612303) (lf 26940249612303)) (lf 132503030849681) (lf 5704933397) (lf 68727597867061)) (node (node (lf 48929945329673) (lf 119860592590926) (lf 48929945329673) (lf 48929945329673)) (lf 31339772715033) (lf 51133398278219) (lf 210015311609918)) (node (lf 123705863938201) (lf 12685090993) (lf 15101296856) (lf 3473719))) (node (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 1062970472097464460) (lf 139104127639725)) (node (node (lf 5570224147) (lf 131951865233436) (lf 5570224147) (lf 5570224147)) (lf 11289668611578937106450) (lf 52232775721031) (lf 2040051)) (node (node (lf 50029725442067) (lf 123159932829786) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 120410617757850) (lf 3350935)) (node (lf 30239724216359) (lf 56630687899719) (lf 57731273252903) (lf 3293509))) (node (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (lf 26941189316623) (lf 7584096335) (lf 132507057856689)) (node (node (lf 15944596496403) (lf 2064508) (lf 15944596496403) (lf 15944596496403)) (lf 7852171315) (lf 972895731106496662) (lf 13872528070710125199448)) (node (node (lf 837755303000948874) (lf 136354877866086) (lf 837755303000948874) (lf 837755303000948874)) (lf 103366643761306) (lf 123709890978005) (lf 3375385)) (node (lf 127005338427527) (lf 963883583378350214) (lf 62129454243913) (lf 3490135))) (node (node (node (lf 9961593105863866925062) (lf 117657408552976) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1450033) (lf 50033618214931) (lf 16443662547)) (node (node (lf 10256777027746147745798) (lf 128655075131446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 31339772796967) (lf 119311441764505) (lf 14020102025498824900668)) (node (lf 103914386186389) (lf 16980091067) (lf 8265136760400524181660) (lf 3162407)) (node (lf 12416589993) (lf 1663051) (lf 1080992019110232232) (lf 3309923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e324bbc8671005 0x25ee40389799096 0x25524bec05908a1 0x228a4bfc94d0bba) (w 0x13e4453498189f2 0x23a4c1c96d12a2 0x224228498580b2 0x257c4c0894c930f)) (q (w 0x262642588489303 0x262e424884b1059 0x1fda283c5070775 0x263e424898d9096) (w 0x1c7a4c8c5dd0dbd 0x21124c9c74b10ca 0x219c432499590ce 0x266638f87f3132f))) (q (q (w 0x17044cdc9771089 0x1e924cec5dd1322 0x11c4442499f90ce 0x11c443b49a192b6) (w 0x1dea4d2c8d91347 0xecc0d987bf0fe2 0x20263a28808934f 0x265c42249a98b8e)) (q (w 0x26444d5c71f132f 0x26564ca8798935b 0xd6a4d7c4170a6d 0xef422549b1844e) (w 0x26d61eb844a9367 0x3a4dbc3d90895 0x20a24dcc02700b6 0x219643289bb90ce)))) (q (q (q (w 0x11424dec05b08a5 0x106429d89bf80ae 0x270e20884509383 0x9f23abc7fb0ead) (w 0x72413249c5844e 0x2726106835e938f 0x25b44aa84711119 0x273623889449397)) (q (w 0x22fa4e7c2cd06b5 0x1c7a4e8c9450a92 0xef4229486f90de 0x231c11388ca93a7) (w 0x275e03889d293ab 0x2766469858511a1 0x232c4edc21704cd 0xb3c00749dd918e))) (q (q (w 0xfcc2e7860093bf 0x1a7c1b486fe93c3 0x262c32e49e38e42 0x18942ee89e58dca) (w 0x16c30e49e78e42 0x93438749e984f2 0x18dc33049eb8496 0x27be1c8818893db)) (q (w 0x18624f8c1ab0b45 0xcc40dd49f38c6e 0x27de28885a493eb 0x27e642c885b0fe9) (w 0x215a4fdc5130b49 0xe4446f49fd8e96 0x1fe63fd87f893ff 0xeba3e8c8310fa1))))) (q (q (q (q (w 0x1fec3e94a01854e 0x280e3a1879c8fa7 0x232a502c58b11a1 0x55c0074a078732) (w 0x5540074a0982a6 0x219c3f14a0b82a2 0x1eb2506c7f30fc7 0x216c3d347478e8e)) (q (w 0x1d1e3a387ea941f 0x1c7a508c7e310ad 0x15d42d1486b90d6 0x284e288850b0776) (w 0x15c41dd4a158b4a 0x94c1d64a178aea 0x27d250cc38f0e26 0x103c29d49f5866e))) (q (q (w 0x13fc2834a1b8ad6 0x141e15c88c889ff 0x1e3a50ec5630b45 0x340b14a1f8e8a) (w 0x163c467416382ca 0x219c3cc4165919a 0x288e42587da9443 0x21143ebc8670fad)) (q (w 0x289e0688110944b 0x1c7c3c7883110d9 0x1e42514c2690f1f 0x28ae13487918e92) (w 0x9e23e7ca230f9d 0xa3c1d6421f843e 0xeea517c38f145b 0x216c42c4a318ad6)))) (q (q (q (w 0x28d614a81ba9467 0xeca51bc28f0375 0xcdc0dd4a398f72 0x28f61ce88c89477) (w 0x1cfc3be4a3f918e 0x106429d473f8366 0x29062c388d28efb 0xd6a521c295146d)) (q (w 0x29161bd83a90492 0x3a523c37f06b9 0x23964728a49844a 0x1872525c22704ed) (w 0xa741d44a4d844e 0xd24507879a949f 0x10640074a51861e 0x29562d9861a94a7))) (q (q (w 0x1f6452bc85b0fc9 0x296639088de8fb3 0x114a52dca170b3d 0x1c844aa4a5d8796) (w 0x1ca446e4a5f8e4a 0x1cac4aa4a6191a6 0x19043324a638e4e 0x299e23e88d094cb)) (q (w 0x29a647d87291209 0x13342e288090fb9 0x25e64bc879c94d7 0xe3c536c2a30759) (w 0x12dc0c180ec94df 0x16c047418385ee 0xeea538c4530896 0x29ce2d1844b0866)))))) (q (q (q (q (q (w 0x232a064c0c90305 0x233a0c1c8c70736 0x106429b4a75940a 0x29e60ee827c94ef) (w 0x29ee332824d04ed 0x233a53ec5dd0b89 0x16ac46b4a419482 0x3b2540c8db14ff)) (q (w 0x1ca44af4a8385da 0x89413c4a85929a 0x7f43334a878116 0x2a2e14a827a9513) (w 0x1ca44b64a8d83a2 0xd6a531ca6312a2 0x2a461bc8a8f8586 0x20ba549c3f70ccd))) (q (q (w 0x153c49f47458e8a 0x1872417c8b912ae 0x204a54ac24b04aa 0x2a664228a9790ce) (w 0x199a54dc3db08a5 0x85c1a54a9d8bb6 0x6e419e4a9f86de 0xe943334aa1836a)) (q (w 0x2a9623984de9547 0x35c1694aa7877a 0x20e2554c35b06be 0x2ab63d48aab9096) (w 0x19744ddc9bb1025 0x20d2558c60d155f 0x188c332486790ce 0x2ad610386669567)))) (q (q (q (w 0x183255bc3d908a5 0x136422a49bb9376 0x16244ec88cd0a7e 0x112427f84de9573) (w 0x1234081853f081e 0x162455b88cc9577 0x2afe54b8856957b 0x29741dd4ac18c16)) (q (w 0x123429c856914bb 0x2ae420c840f001e 0x23344ec8abd1412 0x232a561ca410b12) (w 0x83415682b906c6 0x204c41a86110cee 0x13e437188450e96 0x10640078abb1126))) (q (q (w 0x1624466871907fe 0x1b2446d86d11192 0x22c26c8a70958b 0x14fc246800f0106) (w 0x16244668a09158a 0x2b1e36488db0d26 0x2362564c8671051 0x9fc14386230cca)) (q (w 0x1e2440982690c16 0x121c1dd48138e3a 0x13842ed84df07fa 0x1d2c42286e30dc2) (w 0x1c641ff840f1026 0x216c3cd481380e2 0x724409844a9597 0x8401388c710ee))))) (q (q (q (q (w 0x2b1c1ec808d010e 0x162446689d91586 0x1b3446a86d11192 0x290436488db0d26) (w 0x15c4db808e9587 0x136429f4ac79482 0x27f441a4acd8896 0xdbc33b870113fb)) (q (w 0x2b1a567c7190572 0x15c007808d010e 0x22bc56788cb02b6 0x1b4446486c911b6) (w 0x2b1e4ec88df1482 0x57400783d908a9 0x2764566815b158e 0x1a4c4578acf1196))) (q (q (w 0x1b4446486c911b6 0x2332563c8df1482 0x2b46469858908a6 0x2b4e311866111b1) (w 0x1b8437e85db0bba 0x20d43a5884510ae 0x137406e82ad0cee 0x14e42c184b715a2)) (q (w 0x2af4007848d02b6 0x1a4c56788cb0e32 0x106436888c911b6 0x22bc2ac8ac7081e) (w 0x1b2454088df1586 0x235c52086cd11aa 0x1624466831911ba 0x2b1226ec9d911a6)))) (q (q (q (w 0x204a562c00b02b6 0x231c43b88138392 0x26e404680870042 0x13742248ac5001e) (w 0x2b3c4658ac70832 0x1a4c56188af0ab2 0x232446a8a8111b6 0x233436886cd0d92)) (q (w 0x29044ec88df11ae 0x234c2c4831911ba 0x26e6118835a89bb 0x1b92568c2f1072d) (w 0x11c449b4ad5908a 0x1c043a1885c95af 0xbc22948499092 0xba4178835c95b3))) (q (q (w 0x2b76519884695b7 0x2b7e13589790611 0x2b7a570c97904d5 0x2b7e38e82b9042e) (w 0xd8c571c24b0461 0x1b0c5204ae586ba 0x2b8a26ec4dd15cf 0x2b8e1ae836300b2)) (q (w 0x1dd4574c8530e59 0x864575c1b3000e 0x1a543714aed8422 0x6cc31485ee95df) (w 0x4b40c9837495e3 0x1a643808675093e 0x7d42f086350aa2 0x13c45778af10362))))))) (q (q (q (q (q (q (w 0x183430884030766 0x1d6c00380ff0432 0x1ee4407881f0e62 0x1ccc39c87750f62) (w 0x1f0c3e287c70e5e 0x171c1f5801b0792 0x1e74403830d0b86 0x211442b8815106e)) (q (w 0x1d2c3a087430ebe 0x1c643c4878b0f1a 0x16ac2c385890e3a 0x56c043800e8037) (w 0x15c4ec88cd10ee 0x6c62c488cb06c6 0x96c047801115d9 0x834156836300ae))) (q (q (w 0x6c404c82831196 0x6c1358269041a 0x1c7456f82bb0562 0x234c46d82ad00e2) (w 0x13e4371401b91ae 0x7d63648a408363 0x1a4c46e401b8036 0x236c36186770433)) (q (w 0x7d452088df1502 0xc243cd8741106e 0x232a00dc71d0036 0x15645678ac7158a) (w 0x2b0c349800f115e 0x237446d808d0116 0x233446f88d7118e 0x1b2436189d90b12)))) (q (q (q (w 0x216c41b41f59482 0x2a040fa88d28507 0x6c0faca410d92 0xdd643388448037) (w 0x7240fa44038cee 0x1304185401b8036 0x1d04422879b0dc6 0x1c6441a88370e96)) (q (w 0x265437141f58e3a 0x19e426284bb0616 0x7d638e871903ea 0x2904260c6cd11a9) (w 0x232200dc01b098b 0x6e00d86998da2 0x2902399c21704d5 0x216c402401b8036))) (q (q (w 0x2aec0074739906e 0x232a3adc08b1126 0x56c3cec559159e 0x1d6c504800f115e) (w 0x2334046808b13b2 0x2bc097475b8b12 0x69c08180cb075e 0x15c449808f001e)) (q (w 0xeac0bf812e815f 0x12cc076417f833a 0xeac097813706f2 0x176c40185c28f63) (w 0x6ec42b820b0e96 0xdec1bc83a30e02 0x26e23e1c71906ca 0x20dc33b82ad148a))))) (q (q (q (q (w 0x9fc134878b0e82 0x15643d887c30752 0x7240bf815f115e 0xa401388c71126) (w 0x1c74057800b0042 0x1b4c3ad807109ba 0x19ac17e86d50b76 0x15c469801b0646)) (q (w 0x5fe1fc8042815f 0x224c5668abb14a5 0x1e723d8c9d9119a 0x67454188af15c6) (w 0x137c09b8135090e 0x224c566840f09fe 0x1d6c2c489d9119a 0xbf436a85bb0da6))) (q (q (w 0x8401385ab0cd6 0x2bc3d8800b0056 0xc8c469858909ba 0x16ec36985ab0036) (w 0x237c33582fd0daa 0x1b3449d401b898a 0x1b0c49940af92be 0x2372057c0af0d82)) (q (w 0x6c52084c58d86 0x86610c88de8037 0x86226ec5f90ccd 0x6e46b801b15ce) (w 0x1d6e35f86c31271 0x1d6c4b886c91275 0x1e7636488da8eb7 0x24e200dc01b1482)))) (q (q (q (w 0x240a3d8c8f70d96 0x1ec63d886d10d92 0x6e00d86991481 0x1a66397872d000d) (w 0xea2396c41908a1 0x8d4118837b0492 0x1cbe14e8666846b 0x19e23e1c03108a5)) (q (w 0x265437247c78d26 0x9241194803861a 0x23de42d878a901f 0x203c13d49958f4e) (w 0xe5c1d4480f84fa 0x6d40db89b9854e 0x246410b88ee94a7 0x1c0455f86109507))) (q (q (w 0xd741b18365041a 0xd944e44ac38e32 0x215c40b87010c22 0x20d441c874b0e86) (w 0xffc56182ad0cee 0x1c6429c853f0a82 0x2b0e26c84529393 0x114a562c40f08a9)) (q (w 0x2b1e2c488cd09aa 0x22bc1b285590e01 0x232c4e4815906b6 0x2b9e38c82ad0572) (w 0x724577c27d118d 0xef426f4af1837a 0x201418785c701e2 0x20dc3a08af10f36)))))) (q (q (q (q (q (w 0x232438e8ae70cee 0x1b0c46e86930da2 0x232a573c6c911b6 0x1c04457815b06de) (w 0x1742a08a09001e 0x115455c853707b2 0x2b9c106861107fe 0x276438c881710ba)) (q (w 0x162446686cd11aa 0x236c36188dd0d26 0x224a55ccac70d92 0x2af40074ac78646) (w 0x232c4e4815b02ba 0x1d0c41c86770572 0x1b4446489d91572 0x236c36188dd0d26))) (q (q (w 0x237c46b8ac30d92 0x2a044698589119a 0x290436686c911aa 0x165437e401b8036) (w 0x2374349871910ae 0x188c46d88df0d86 0x23344ec84170c32 0x1b3436485b70b12)) (q (w 0xd3a2cac01b1482 0x9aa3a1c71d0572 0x1d0c4ea88398392 0x16543a587890f4a) (w 0x1b44464871d00e2 0x4ec10688db11aa 0x1b242db8621159a 0x233400d84170d9a)))) (q (q (q (w 0x165652089d90b12 0x1d0c3a4c7490f5d 0x56c37e88cb10c6 0xf6429b800f0a82) (w 0x165402e845509b2 0x188c1068acd0276 0x236c30c86210d26 0x105c2db88c911ba)) (q (w 0x1b4436186cd0d92 0x29044ec88cd11be 0x6e2c4801b0e32 0x6c22cac6930e01) (w 0x7242e341b18646 0x1e964cf88568f13 0x18823d7c5590df9 0x1bfa4cfc05d00be))) (q (q (w 0x105c22a49c98c46 0x6e00d88d29573 0x2af615c869303e9 0x2b52566c471124d) (w 0x17743724ae78bba 0x2bd631b861a95e7 0x162646985891199 0x1c3257bc9d9082e)) (q (w 0xc413d4af98d22 0x1a441b2871095f7 0x1e9c0d8834915fb 0x1e6c3a58741108a) (w 0x1e9e38e87190f32 0x236257fc6370e19 0x2b5c43f4b0188e2 0x1b0435f85b690ff))))) (q (q (q (q (w 0x1b2c36785b695af 0x28c62b38a309607 0x123429f4b058a6e 0x1c7441c4b0782b6) (w 0x14dc2b383ba9073 0x186426c83cb0c7a 0x1b3436485b708aa 0x2bdc00d8a410b12)) (q (w 0x26dc2c44b0993b2 0x112a4dbcaf71482 0x2c361dd8b0b8796 0x3c24685370ace) (w 0x186402c863d136e 0x1b3436485b70c42 0x27645848a410b12 0x27aa4dbc01b15ee))) (q (q (w 0x8cc57bc1b90d72 0x14fc29b815b0ace 0x2c3e25886b89613 0x8cc26f81b913d6) (w 0x1b24361815b01a2 0x19343874b11891a 0x137c06e8a9306a2 0x2c561bf801a9627)) (q (w 0x33416386b91625 0x9bc58a835d01a6 0xeec57b82330462 0x112458885390ace) (w 0x26dc00d8b09081e 0x123436486c30b12 0xd7a584ca4113b2 0x3c0ad8b09162a)))) (q (q (q (w 0x26944694b1193b2 0x15bc50485389627 0x13fc08184de9413 0xd42ed83fc962b) (w 0x1d7c422812b0dca 0xae418587990e96 0x232c19184f9032a 0x237446d88af10ee)) (q (w 0x159c1dd88d31192 0x137c07880d10a72 0x1b4400d871d0e32 0x2c5444986c90d86) (w 0xd652089d9091a 0x2054305847115a5 0x23623a0c79b0e82 0x9dc238875f853a))) (q (q (w 0xfdc3a08309037a 0x1c7429c85670776 0x1b4446482b907fe 0x1c4a3a0c6c911b6) (w 0xa741c587998c9a 0x6f450c82771486 0x4ec29987a70612 0x232c19182b90e82)) (q (w 0x232446e88db10ee 0x1b0c368871d11ae 0x26dc36688d51502 0x103c00d8a410d92) (w 0x6bc2c4808913b2 0x224c46985890112 0x1d0600d89d91412 0xd23d3c1c915bd)))))))) (q (q (q (q (q (q (q (w 0x1e9c46380890e82 0x237446d88cb0646 0x2c5444988d71192 0x26dc20784491622) (w 0x1b2436186d10b12 0x2c2403886cd11aa 0x3c520848d1412 0x2c3201ac01b13b2)) (q (w 0xd429b85670ad6 0x290400d800f091a 0x1e9a01ac58913b2 0x236c46588c70646) (w 0x1d0646b88c911ba 0x6e4175823106bd 0x14cc3a08ae505a6 0x1b0c36889d9136e))) (q (q (w 0x290436688d50d92 0x2aa417787108e83 0x93411847a786b6 0x26dc1bf87130f4e) (w 0x224c3a086c90da2 0xf64225840f09fe 0x2c2c4808d0036 0x27645208071006a)) (q (w 0x231c19188129413 0x235c46488dd10ee 0x1b0c36887110d22 0x26dc36688d51502) (w 0x8401380870d92 0x103c27f88930e82 0x23400d83d90896 0x1c401a800b0b12)))) (q (q (q (w 0x57c1c889d91482 0x224c3a085391412 0x134c225840f09fe 0x2c03889d90036) (w 0xd40468a4107b2 0x23dc41b44ff8b12 0xae410b867b1072 0x232446d88cb118e)) (q (w 0x2be23a0ca8111ae 0x8c2409c6750c46 0x14c41af483795ee 0x1d041bf88370f4e) (w 0x13fc26f8473090e 0xd41ec808d004e 0x16244ec89b70036 0x235436486c30da2))) (q (q (w 0xd60388a410d9a 0xd7c27fc38305a5 0x14fc239874115c6 0x15c02c808b00b6) (w 0x6c0388035001a 0x1b442c489d9136e 0x290436688d50d92 0x20dc27f87a6806b)) (q (w 0x106429a852f15ca 0x1364246848708aa 0x13fe36486c30da2 0x14e43a0c56714b9) (w 0x2adc00747a79436 0x13fc3d3c7a702b6 0x29044ec8589006a 0x1c4241bc01b136e))))) (q (q (q (q (w 0x28662a08a098d22 0x6a569c15b0a71 0x16244ec8a410f4e 0x106429f47a7806a) (w 0x6c27f883702ba 0x16244ec8a41136e 0x28c453b44ff806a 0x106422a84d90796)) (q (w 0x14dc1e58a30906f 0x103c3a04adf88aa 0x6c520803515be 0x2062571c58913b2) (w 0x18443d588199062 0x236c46582170e86 0xffc57185390276 0x16244ec801b15be))) (q (q (w 0x1b2436688d51502 0x290436888c9006a 0x13fc46389b711ae 0x29042c480351586) (w 0x1c4c17c870c89ff 0x93412982788e87 0x92c12782789063 0x20c6418871315c7)) (q (w 0x79c57bc1f704f1 0x1e9c1ec880f0466 0x1b34368883108a6 0xd427f8ac3106e) (w 0x26dc52089d90b12 0xd420787410036 0x6c52089d90b12 0x115426c8ade89ff)))) (q (q (q (w 0x27642c4803509fe 0xd2200dc01b1482 0x85c30740358572 0x1626311870c89ff) (w 0x1e6c3a0c85b1029 0x20c6348870e8f4f 0xea241bc4ad0929 0x16ac3ad49b78656)) (q (w 0x1d241a340af815e 0x27662f986608eb7 0x99c40ac8f71029 0x199a47bc71d0c22) (w 0x12d43894a4184fe 0x1ee442987d49587 0x2b7e34886e28fab 0x24b23e4c8530f91))) (q (q (w 0x158c2cf4b098d26 0x2c4620b853e961b 0x82a58bc37f0e21 0x862105c3f507e6) (w 0x13b43724b198ac6 0x2bce38c8af29637 0x167a58ec6250e05 0x12ac2cf4b1f8952)) (q (w 0x122c29f4b218952 0x201e42588069647 0x14da425c5610775 0x12bc1dd4b258ac2) (w 0x19941018600964f 0x14041dd4b298cc2 0xeea596c4fd1657 0xfc41dd4b2f8a1e)))))) (q (q (q (q (q (w 0x1f9656587e49663 0x19d2565cb2d0b3d 0x1d2e2d5874b106a 0x214241ac55f1095) (w 0x13b43714b339456 0x182a59bc693166b 0x8a413e48139026 0x1c6456087029673)) (q (w 0x2cee40c860e9583 0x2ccc5794b3d90be 0xeba599c71d0392 0x140c2d24b3f84fe) (w 0xebc17883ac9683 0x6dc0dc82ab1687 0x1c57487b8968b 0xec01b87b98766))) (q (q (w 0x4a409580e301be 0xadc5754ae98322 0xbe435e4b47855e 0xdf42c04b498e12) (w 0x7fc19e4b4b86fe 0x25125a6c3ad0756 0x16925a7c88108c6 0x2d461da83b90a32)) (q (w 0xeaa5a9c37b06bd 0x1c325aac3af049e 0x80c1554b578962 0x2d6e1fb85a496b3) (w 0xf7a105c20b07c5 0x105c2254b5d87e2 0x2d862b1871096bf 0x2d8e29f84330a71)))) (q (q (q (w 0xd4e06b835302bd 0x168a5b2c5d50b6d 0x265c3714b67835a 0x2da634989978e3e) (w 0x21a24ccc9990b35 0x1c7c2938b6b94ae 0x1614392854716db 0xe4193812a96df)) (q (w 0x1b2436685b696e3 0x14a43f2830a96e7 0x1f961cc847d0572 0x14e429b805f0841) (w 0xbbc34286b896eb 0x2dde21c864e8d0b 0x182a5bcc2a70cc5 0x17c43334b7b8c4a))) (q (q (w 0x2dfe0ce83aa96fb 0x11d623f84750f71 0x2e06288850b0775 0x2dda597c509165d) (w 0x2e0e333866104a6 0x2e1617782f906b5 0x9f25c3c5470a55 0x17c4df4af795ee)) (q (w 0x14a4506859a937f 0x1cf43da87cc941b 0x166a5c4c007081a 0x113a3edc7db131a) (w 0x13e42cd444f80e2 0x2e2e15283ae931b 0xeaa5c6c1f703c9 0x13842d34b8f8722))))) (q (q (q (q (w 0x2e46434871e8b4f 0x2e425c9c5591331 0x1bf45cac85910b6 0x2e662a38998972f) (w 0x21a25cdc37d16fd 0xeca42cc85910b6 0x8141d747c18f82 0xe445bf4869816e)) (q (w 0x28560d58a14973b 0x1c0a3efc7fb0fbd 0x169242cc71f10b2 0x1d244384b9f8352) (w 0x2e8e38f834f1743 0x21c43d1c7b70f45 0xc8c5d2c71f0616 0x12c42cf4ba781f2))) (q (q (w 0x1144015844a9753 0x2eb61b783489757 0x2ebe1538ab50751 0xeba5d8c319075d) (w 0x2ece1538667040e 0x2eca5dac1ab0755 0x13842cf4bb38356 0x112c5d583e2976f)) (q (w 0x2eee281859e9773 0x1c7a5dec4390b3d 0xdfc0c1486590ca 0x2f062ee85c0977f) (w 0x2ee23dec7bd0765 0x2f161dd8bc38822 0xeca592c4131649 0x21b438f47bf8f7e)))) (q (q (q (w 0x2f1e124866490db 0x19823eac7d50765 0x1fec3f54bc98bb6 0x2f2e0ae853e8fd7) (w 0x18725d0cba10e3d 0x18420f4bc7978e 0xd225e6c61b0c32 0x105c5dc4ba19742)) (q (w 0x1aa42b8870c979f 0x2f4e1b283a897a3 0x14a25eac4e10b49 0x16925b5c71f16d6) (w 0xd725ebc5a3095e 0x17c43304bd986fa 0x2f7651284c897b7 0x12d45a44bdf8dca))) (q (q (w 0x264639389909693 0x2e1a0d8c7290361 0x1c9c4ce4b878b0a 0x27760c189dc933b) (w 0x2e62528c39914a1 0x16145064b998b0a 0x1cee39d8006941b 0x1a39ec73d000d)) (q (w 0x1cd400347318e62 0x1e39b80068e6b 0x7a39bc74d003d 0x1d64063401f8e9e) (w 0x1d363ba81b2818f 0x6ca3a7c7770365 0x1dec0d947598ef2 0x1dd63c282468367))))))) (q (q (q (q (q (q (w 0xeca123c787048d 0x1fbc2c843b38f76 0x1c7e438871e8b23 0x1d823bac85b0ee9) (w 0x1fec3b547618ff6 0x1d8e3db87628ed7 0x7a3b6c7b70ed9 0x1edc063401f8f6e)) (q (w 0x91e3db8246818f 0x1dfa3bbc8530ff9 0x214c3c0477990a6 0x1cc642a87308ef7) (w 0xeca3a7c8550e9d 0x210c39a43b390aa 0x1d6642187588e6b 0x1a3bfc8430f79))) (q (q (w 0x1fc43ae4007904e 0x1da63f887688ebb 0x1f2a3b9c7f10ee5 0x1fc439d47818fe2) (w 0x1e163f887be8e77 0x1e0a2c8c7f10b21 0x1ed439e47838f6a 0x1e1e0fe89e08e7b)) (q (w 0x2a7a342c4ad0d09 0x1c945cc439b8736 0x1ede2c587e48f6b 0x199a3ddcbdd1321) (w 0x193c12981b50c02 0x2eb23dfcb290f7b 0x188c59447cb828a 0x1fbe2a085a28fcb)))) (q (q (q (w 0x2db23f8ca571721 0x10e433247fb880a 0x209e1f689a68ffb 0x210e2f185e5134d) (w 0x582429c05d0461 0x2b9242ac35d00ba 0x1e5a42dc00d01b2 0x289426547978e76)) (q (w 0x2ee24f0c6e310e3 0x1e8c1854a25881e 0x1f3e3e78446953f 0x14b2572c6411651) (w 0x16c2114b6d8fb2 0x2eb6229844b1733 0x198433382530c9d 0x1c4412a864c97bb))) (q (q (w 0x2f8e1ff845097c3 0x5143818a110a55 0xeb25f2c36f0a9e 0x179c4d34be7871a) (w 0x1cf44004be98bd2 0x15dc0d185a297d7 0x2fbe02c823097db 0xcc45f8c2a30375)) (q (w 0x2fce1d583ad066e 0x1c4a5fac5f11705 0x28cc3804bf786fe 0x2fee519880497f3) (w 0x2782508ca110a51 0xc641d549e181f2 0x149c3f5880a97fb 0x2ffe20283c10b82))))) (q (q (q (q (w 0x300619983390375 0xdbc0a28a110e01 0x2fe65fc8b909807 0x16c00483e308a5) (w 0x14a2603c423180b 0x302638087cb0ce2 0x1c42605c63b0cc9 0x17a44d34c0d895a)) (q (w 0x30461268650981f 0xea2609c6190c42 0x132a60ac27f0632 0xa40074c1781f2) (w 0x278619189e09833 0x1b8a60dcbd70775 0x1e1441148499092 0x2fac2d64c1d8c66))) (q (q (w 0x182c40c87dc97d7 0x10141e085ab0992 0x2a645bd4c1f88fa 0x2a6634985ab1322) (w 0x26fc610cbab001d 0x10a45c44c238a6a 0x300e2a78c029713 0x3096318862f134d)) (q (w 0x19da613c3650755 0xdec1d64c29855a 0x2f843864c2b8546 0x30b609d853897c3) (w 0x304a617c3ff0a6d 0x5146044c13882e 0xbe43894c098a9e 0x30ce17c86b89863)))) (q (q (q (w 0x30d609d82ad06b9 0x2dfa61bcaab0fcd 0x9fc1d64c39865a 0x1c3461987129877) (w 0x30f619683aa9867 0x121261fc4330c31 0x7cc2f644858faa 0x15ec2be83ba8bdb)) (q (w 0x209639f88248fab 0x30cc5abc4af16ad 0x310e31286fc9883 0x1bf438082450c65) (w 0x18ce4108632988b 0xeb2623c6cd1651 0x16b433b4c498552 0x31361f986609897))) (q (q (w 0x111a627c2a90ccd 0xf0e1e184cd002a 0x1a8a2d9c5b30c31 0x1a8e36f86e505c6) (w 0x1b8a628c4350841 0xeb22f6c6df0bda 0xe240dd4c538342 0x315e15281ba98ab)) (q (w 0xaa41d74c598716 0x204262ec1a118b7 0x27e42cd4c5f8e7e 0x208c6224c618e02) (w 0x1a4c62148238f0a 0x3116299835c9887 0x1c3a631c37f06bd 0xbac1694c658716)))))) (q (q (q (q (q (w 0x31a61b1835f18cf 0xd7a635c3f713d9 0x36424a4c6d82aa 0x104c5928c6f8a76) (w 0x14da638c3b90ac2 0x6942d14c73892a 0x31de1fb8bdc98eb 0x216a63cc3c10991)) (q (w 0x924429485b81b6 0x32409c4c7b86ba 0xd7a064c3ab026e 0x167a63ec37b0446) (w 0x17cc5ee4c7f8a02 0x19046194c81876a 0x3216210853a9907 0x2dd424a800d01b2))) (q (q (w 0x2f342f985b6990f 0xeea644c63713da 0x3042645c56d0ad2 0x304630c86210872) (w 0x1c0a646c7c91471 0xaa43324c8f93f2 0x324e320870c9923 0x14ec23983ff1025)) (q (w 0x18e433048138a72 0x325e31c8618992b 0xeea64cc5f70775 0xeba286c5150a1a) (w 0x31bc29b45158676 0x326e1c8871298df 0x327631f83850e25 0x327e35883830e21)))) (q (q (q (w 0x1dee3a6877b0435 0x32864358aab0ce9 0x1aea651c5db0b89 0x176c4f646bb85f2) (w 0x329e35881ba994b 0x167a654c3ff0c31 0x10cc5dd4cab8a82 0x12602487b8995b)) (q (w 0x1c4263cc47d18f1 0x188c3874caf84aa 0x10e421a85369963 0x32d61c68c549967) (w 0xea265bc6430e1d 0x1ddc3a64cb986f6 0xffc4d94cbb8b62 0x30261b78c08997b))) (q (q (w 0x149a65fc3ff0895 0x1f5c3f184c9197a 0x30441dc8c6e9983 0x12a46374cc39826) (w 0x28941dd4cc5935e 0x112c1f88bb8998f 0x332e25489ae9993 0x8b2666c40f18dd)) (q (w 0x20c0074ccf849a 0x1f242064cd1810e 0x18fc38747c99472 0x335620c844a99a7) (w 0x333260bc4e9182d 0x105c6614cd78772 0x2fce65a8bf29987 0x19da66ccc8b0a75))))) (q (q (q (q (w 0x30ca34dc69b0562 0x208a66dc3bb0c7a 0x1882411c6fd085e 0x337620d897d92fa) (w 0x112a665c4af1995 0x105c4da4cdf879a 0x325e2088c9699c3 0x26bc29d80d91845)) (q (w 0x263c2cd4c23882e 0xece1d987c4931f 0x3162671c38b0375 0x31661d783ab0542) (w 0x15fa672c38f19c5 0x69c62c4ce7876e 0x17940e285c298b3 0x33ae1bf835a99d3))) (q (q (w 0x1c42676c6710615 0x11f46604cef8722 0x33c60d083aa9983 0x1a863c2883f0d41) (w 0x1a82679c433164d 0x112a67ac2e50946 0x106c2284cf787e6 0x1c0c67a86fc99f3)) (q (w 0x123c0ad853e99eb 0x33f621a866099f7 0x33fe1dd85f717b9 0x2f0a680c2a70375) (w 0x2d5c1dd4bc3876a 0x114a681c63718d6 0x2e661eb89b51732 0x1ef2682c3cb1759)))) (q (q (q (w 0x33f45ee47bd886a 0x1ef63de8b289a0f 0x17d45bc4d099772 0x343616783629a17) (w 0x1b92687c6370cc9 0x1e1441f49ab9356 0x2b7e18c8ade907f 0x20f2688c5411845)) (q (w 0xee4641483d8fbe 0x344e0fb81e09907 0x114a68ac3b90c99 0x11f42654d17879e) (w 0x346e23e84c89a33 0x2b9a68ec9df06b9 0x1f642674ae79326 0x125c26f4d1f8a4e))) (q (q (w 0x3486538800b004e 0x31ba691c7470695 0x349659785030ac2 0x2eb266dca1719b5) (w 0x31ac5d64d2787e2 0xea2694c3b507e2 0x143c50b4d2b8e0e 0x1c42696c5a50b46)) (q (w 0x16d43474d2f8d56 0x1aac3874d318d8e 0x34d61518d009a67 0xc3269bc7490695) (w 0x10e43304d398f46 0x3e43db4d3b8776 0x34fe06d84949a7b 0x1c3a6a0c2f50755))))))))) (q (q (q (q (q (q (q (q (w 0x9fc1d44d4384a6 0x1564647859a9a8b 0x351e1bc81ba991f 0x2122630c55918c1) (w 0x30926a4c71b0d26 0x312a6a5c69f0d3a 0x28e4612877705b6 0x15442aa85e70c4a)) (q (w 0x1b8c36f89910dfe 0x219c38d86930e02 0x26243fa8a330fe6 0xc9c3724c4b8fee) (w 0x14a26a6c71b0bd2 0x1a0c30f4d4f828a 0x9ec0ef85b48c3f 0x118447a4683844e))) (q (q (w 0x354e23888789aa3 0x21e26aac46310f1 0x89c1b14d519aa2 0x356627c87b49aaf) (w 0x1c0a558c6251561 0x17a46124d5b86de 0x354c4804d5d8bce 0xb240dd4d5391f6)) (q (w 0x358604584509abf 0xeea6b1c08904f1 0x167c2b9c5770ae6 0xd7c17583629acb) (w 0x35a62b887129acf 0x344a6b5c15906bd 0x2832689c02904e2 0x173413b4d6d8a92)))) (q (q (q (w 0x199c0fe82769adf 0x35ce042827a9ae3 0x9e26bac22706bd 0x12a42494d778526) (w 0x2bdc0f3827c9af3 0x35f617587109af7 0x2d926bfc03104f9 0x105c6624b658cd6)) (q (w 0x212e257884a9b03 0x360e29d80d90a6d 0x14e26c2cc95165d 0x1b4a6c3c4af0952) (w 0x1b926c4c5b50d1e 0x1f5c56a487190e2 0xf043e78c7895ab 0x11f45b68c788f9f))) (q (q (w 0x14b43ec84c896db 0x3636164835a9b17 0x188430d8435083d 0x145c1db851a9b1f) (w 0x146e41f86a28a2f 0xa94351c337075d 0x364619883aa907f 0xa845f34d938712)) (q (w 0x3656167835c97cf 0x114422984331661 0x365e5f68b809663 0x18026ccc08904f5) (w 0x172c1f98bb90d86 0x1b944cd85c49b37 0x93c12987129337 0x367e0fe81e69b3b))))) (q (q (q (q (w 0x351a6d0c1d504ed 0x35c1ad4d4786f6 0x1c944cc4da386be 0x35566aa89009b4b) (w 0x1ae26d3c3cd0775 0x1992256c67f095a 0x6544574da9853a 0x36b651885389b57)) (q (w 0x204e3a082831025 0x19da6d7cc770f79 0x1ce433a4db18572 0x36ce17782d28e73) (w 0x19d26dac2930cc9 0x18321bac99106ea 0x206432e85c304ba 0x36de38c87451012))) (q (q (w 0x3a6dcc79104cd 0x18b437f4dbb81a6 0x36fe4c486e09b7b 0x31a26e0c4631105) (w 0x17c46cf4dc3844a 0x371e0ed880e9b8b 0x253a6e4c9950695 0x19426e5c90f042e)) (q (w 0x26541a34dcd8872 0x18846678618932b 0x205640a860e999f 0x25e41874dcf84ce) (w 0x25e638e81c91072 0x18826e8c3bd0b8d 0x7045754dd3882e 0x16ac33a41c18396)))) (q (q (q (w 0x375615c86788397 0x19e21d9c3b30791 0x1e441324dd78506 0x376e15c83089bb3) (w 0x1b826eec2a31971 0x1a4c2ca8ddf95ba 0x1aee38486ba9bc3 0x9aa384c2550ca1)) (q (w 0x176c32e4995932a 0x1254255853a9bc7 0x94c3264de59796 0x2b7656e86fe9bcf) (w 0x25326f4c4ab0929 0x12246d64deb8392 0xfcc2294ded8776 0x30346d64def97ba))) (q (q (w 0xd1a2b3c3b70ace 0xe661cc82af06d2 0x285a606c6470e25 0x349c50b4df1879a) (w 0x2c6e38c8b1a9a4f 0x1bfa6f9c3f307c5 0xbac16a4df58c4a 0x37de1f883e285ab)) (q (w 0x37e6031806515d5 0x37ee09f80df02e9 0x19826fec5ab0ced 0x10d43104dff8bee) (w 0x1dc43b4e018c36 0x37044904e03919a 0x381e3c7826a9c0b 0x23ea514c1c91451)))))) (q (q (q (q (q (w 0x2e4c45f4deb9bd6 0x117c4694e0992de 0x166a706c8cd1c17 0x18ec30d4e0f8ab2) (w 0x384e70688d89c23 0x236470ac45f1199 0x186c384835e9c2f 0x1d6c38f47099c02)) (q (w 0x281e50388c88eb7 0x3a70cc4e71419 0x9dc01480571b46 0x87470dc35f04f2) (w 0x9dc02b8c189c3b 0xdec70e4c1984f2 0x387e19b83310376 0x281c70f832d147d))) (q (q (w 0xcc451b4e1f865a 0xcb451f8e1f066e 0x387e70e81ba946f 0x234710c4631199) (w 0x14c425584969c47 0x1c3c25a86b8892f 0x1b82713c7131c4b 0x2b7437044038806)) (q (w 0x118c43b4e298e36 0x38b610e81ba9c57 0x36fa717c2931831 0x38a26dfc85d0bba) (w 0x1992718c6250bba 0x1a4c6014e33849a 0x263c3714e3588fa 0x38e606d853e9c6f)))) (q (q (q (w 0xc4c30d825506b5 0x300a71dc2231606 0xbc41ad4c0388fa 0x7fc0fc82769c7b) (w 0x18fc7128c9c9c7f 0x25dc2e14c9d870a 0x1c6c23e8e189c4b 0x39061c28aa89c33)) (q (w 0x1ae2721c4ab0925 0x27ac1268ac39586 0x32be657870c9c8b 0x186a723c6431b69) (w 0xd7a724c2210c7e 0x38f2725c21d15c6 0x2b0c35b4e3d85d2 0x2b0e2308acc8d6f))) (q (q (w 0x2b362a385491189 0x245443d8471121d 0x2454238887a9c9b 0x22640c988b09c9f) (w 0x394e38d8d6c9ca3 0x395646184f91121 0x395e48785491161 0x16ba72cc6370cc5)) (q (w 0x2cb42d24e5b9002 0x397e22f88889cbb 0x398629f8b630841 0x398e56d82d306b9) (w 0x2b3445b85591295 0x2c265848928959b 0x222a732c69312c9 0x38da445c88f0d26))))) (q (q (q (q (w 0x1c3a733c71d0e36 0x1f6c68c4e698d4e 0x39ae2d588fc8fb7 0xeaa736c47110e5) (w 0x10e43264e6f86f2 0x1c4438782271ce3 0x39d617a8e3d1ce7 0x6ea73bca37075d)) (q (w 0xa541478e799cde 0x28fc4498a371cee 0xde416383589cef 0x9bc14782950376) (w 0x61c21d806c9cf7 0x89c6c74185830a 0xde471e83aa8877 0x39f611386209b1f))) (q (q (w 0x254273fc6c71b11 0x1b4a6e0c9211b82 0x397c43e4e818bb2 0x2b0e6e0887d9586) (w 0x37061da83b70b01 0x20ba72fc6231499 0x37042d1482f959a 0x64c10c8e669d07)) (q (w 0x237445788db09f2 0x3a1e19c83ae9d0b 0x1b3437184ed119d 0x1bfc46a885d1312) (w 0x199c46c86251c62 0x86471f822711ae 0xc8c46f871b11b6 0x3a2610388c911ba)))) (q (q (q (w 0x3a2e71886c711a9 0x233c07c84ed10e1 0x1a3c2ee86c908e6 0x1a4436385b511aa) (w 0x235c33388d91d16 0x1c7438d8e3f044e 0x232446e832311be 0x3a1c74489df040e)) (q (w 0xdec1bf83790376 0x28fc73b83ad06ca 0x21c61d7800d0016 0x89c744c6c70b69) (w 0x365406c8da30d1e 0x340a881849d17 0xffc72f88d6830b 0x153c2958c430dfa))) (q (q (w 0x1f8c09d815b11a2 0x2b6c4238a33108a 0x1b8c5ea88d29cbf 0x6144578e5f0362) (w 0x237474588db0432 0xc6419982f505e6 0xb1c1bc828f0536 0x189446b418591be)) (q (w 0x3a3623888d29cbf 0x1c7438d81850755 0xde414e88d91cee 0x232414782950376) (w 0x1c420c2ca3f10e2 0xbd4738c70f1ce2 0x368c1d582271cef 0xa540dd818506f2))))))) (q (q (q (q (q (q (w 0x28fc438828f053a 0x169e2a085a6830b 0x21c61bc8e750755 0x39d62318bab1199) (w 0x215c54b860f07fe 0x1b242988e429d1f 0x236c74485318d1e 0x235c38d85411886)) (q (w 0xbd41748adb0b46 0xccc46e847111a6 0x8940c2800f1d1e 0x21c446f8625041a) (w 0x6ec1bc83ab11ae 0xa7446c828f052a 0xd6c51f829b10ee 0x6ec1bc83ab05d2))) (q (q (w 0x390e51f828f052a 0xba472189d506b5 0xde412d833f0756 0x28fc14782950376) (w 0x35ce0e98d729c87 0x874112800f0376 0x214040800e9d13 0x3a2674482791d1f)) (q (w 0x8940078e2304f5 0x21da711c1f904ee 0x199c46c8e231d12 0xdec1bc81bb040e) (w 0x61472183ad075e 0x21413a4185947e 0x9ea711c29703a6 0x6ea721c027005a)))) (q (q (q (w 0x3872748c2990526 0x209a70ec25504a6 0x9040f782e1085a 0x1c8c32e86ff0dfa) (w 0x9ec02c8232904f 0x7fc0fc81b51c7e 0x3a562ee865c9d27 0x3a5e0d3803f0261)) (q (w 0x35aa74cc1ad0b49 0xdfc1d44e9b870e 0x18dc6188afe9d3b 0x3a7e2f886629863) (w 0x1c3a750c05f02bd 0xea2751c6b10706 0xe0c3338ea58dda 0x34a460f88cc9d4f))) (q (q (w 0x313c0d7856f11a2 0x12bc28683bb0756 0x235419986f109c2 0x1afc36088cf11b6) (w 0x164c00d86b10d86 0x143c19986f09d53 0x197c75488d3142e 0x188c31b88d71d4e)) (q (w 0x327c1c18ea30872 0x118443b4ea38d62 0x3aae15386669d4f 0xce474e4ead8bf2) (w 0x3ac614c86669d5f 0x6ea759c2a71d39 0x3a8e7518eb59d5a 0x2de415383391a55))))) (q (q (q (q (w 0xce43784b798bf2 0x299a5bcc5f916f2 0xa0c469867b16c2 0x235c540879b1d52) (w 0x188c31b86410616 0x1c4444980f90572 0x281c46788db0e1e 0xc6417883351192)) (q (w 0x1bc436286c30d7e 0x1ac436088d51196 0x299e31b870e866b 0xd2433d83651502) (w 0x1fb43f387491556 0x22bc23e81451a9e 0x150451887d511a2 0xe2c38847d591b6))) (q (q (w 0x1f562c387d51a57 0xae43ea8a5b11a5 0x232450388cf11b6 0x17dc36286c30d7e) (w 0x1ac436088d5066a 0x3a8c4658b790376 0x60c1c58a4e866b 0x2de637583348fab)) (q (w 0x234a751c70b0cc1 0x188c3208ea9165e 0x1ac44f688d70e1e 0x2de419a8eb51d46) (w 0x2de475581ba866b 0x2de43588d2a96f3 0x312443b4335866a 0x281c19487d496f3)))) (q (q (q (w 0x34ae3c887e08fab 0x8c2751ca4f118d 0xd7402e81611d16 0x8c2754c2c906b6) (w 0xd6c1ae805d0e5e 0x28fa755c70f0c6e 0x3ade16182e9149e 0x236a75cc40511a1)) (q (w 0x2a0446a4ebb8d1e 0x3afe202852a9d7b 0x167a755c3831d55 0x56429c4ec19b82) (w 0x1ce639c85c09d87 0x1832301c3f70c05 0x151c4684ec5842e 0x278627689e09d8f))) (q (q (w 0x3b2646486c511b9 0x1d8c096831f064e 0xe4145865d1066 0x5bc1b983710e7e) (w 0x224c0c7859f09c2 0x156c23787c10356 0x21dc21681a5115e 0x3b2e2a085a3035a)) (q (w 0x4b418d83251d91 0xa2c053873f01c2 0x1d8c3a2865d0512 0x3b2c37f886310be) (w 0x21dc2ad846f0f82 0x6ac0d688af1126 0x168c270818f034a 0x3b262a0842d0b3e)))))) (q (q (q (q (q (w 0xc643e0803b0259 0x9fc14583a90e7e 0xec01c89a69d97 0x4b40f98ec89d9b) (w 0x1bec37c87230ec6 0xe601c816f02da 0x23740b6c6c111a9 0x20cc32e85e90bc2)) (q (w 0x1bec46c87230072 0x178623787c08073 0x27c444980390e7e 0x15742ad837306e2) (w 0xe6270854111b2 0x25d2764c1ab0b49 0x297e52f89570e52 0x26a62d589a910d9))) (q (q (w 0x2262767c47d1a3d 0x238a768c91909da 0x1b1436888ef09da 0x237244ac8e1112a) (w 0x238e44988e189da 0x281c769c6d1119d 0x281a76ac33f11c6 0x3b5619f8ed50d8a)) (q (w 0x199276bc33f140d 0x13b44504ed984aa 0x13a44aa4edb89ce 0x227276ecedb1156) (w 0x224a76fc93109f2 0xcac1d74ee189f2 0x24ea772c2951dc7 0x2362773cedd1dbe)))) (q (q (q (w 0x2fec2e14ee99c42 0xa3c1c783a897f7 0x3bb614d89a29dd7 0x293c1d48eef91b2) (w 0x3bce02c82769de3 0x6ea77ac45f11b1 0x11844664ef783a2 0x237427388ce9df3)) (q (w 0x234c77dc6c50da2 0x281c76a84e11d92 0x69c4d14ed5867e 0x27a611489e89dfb) (w 0x1692779cef304f5 0x1b1c46d4eff9702 0x346441e867a9e03 0x7f413d483d88fa))) (q (q (w 0xed46f74f038406 0xed421184509bdf 0x3c1e19d8bb49e0b 0x6ea784c27306c5) (w 0xeaa785c5b503aa 0x3c3e19d8f0d86fa 0x3bfa788c5650b45 0x1acc1dd4f138aee)) (q (w 0x1aee25a86ba9e2b 0x364a24bc0d9092d 0x69c41f4d93833a 0x3b6e76d8ede907f) (w 0x165276fc19d1e1d 0x1c8c58e45958e42 0x34662c58d189e1f 0x327263cc58d18f1))))) (q (q (q (q (w 0x1b0c6234c9d8372 0x2cc62578b30988f 0x21c2424c71b1091 0x1c9c4d648718372) (w 0x2da63908b68935b 0x28921e1c58f0785 0x16345b64a25876a 0x362e2c58d8a96db)) (q (w 0x349268fc58b1a3d 0x163c5ff4d258a12 0x24c004809497ff 0x434005810e8127) (w 0x4362c38c16812b 0x3a2a087c58b1a35 0x1c9c62142cf859e 0x310e0068dc2982f))) (q (q (w 0x1fea68dc2eb1d6d 0xed464447fb8b1a 0x1f3e2c787ce9913 0x307a6e1c58b1d9d) (w 0x934326458f8b1e 0xafc0288796983f 0x149c05e80f705be 0x346433d86750a52)) (q (w 0xafe38e85ab08fa 0x6ec00781d31515 0x28fc1af8e4b044a 0xdfc1bc86bc85bf) (w 0x174c34485b69517 0x3ade5508cb89d17 0x3b3e02f85330845 0x3c5e004800b02bd)))) (q (q (q (w 0x309278cc417130d 0x11f47294f1b8ab6 0x3c762a085389ca7 0x114278fc5ab0b85) (w 0x189c4d34f21882e 0x2a841d446278c52 0xc42e78d9e9e47 0x199412a81ba8b9f)) (q (w 0xebc1d68b430656 0x1c6c6474f259dae 0xe2c1d44c8f8e3a 0x3ca60dd8f278652) (w 0x3cae4968461111d 0x3cb643a84611165 0x8ca797c36f191d 0x2b7436f4f31849a))) (q (q (w 0x215c4bb85c49e67 0x3cbe76a8f2e9e6b 0x3cc613b8ef31e61 0x74465a83150751) (w 0xcfc0c18ed71e62 0x188c46f8f2f115e 0x3ce619483a89e6f 0x3cf665a8f3b8376)) (q (w 0x9dc30b86d11771 0x3cf40e885f50bf6 0x3cdc230863b119a 0x3cbc45781a110ee) (w 0x199c792818f1dae 0xcfc0c186650c46 0x37cc2254f3791be 0x9c36786d10122)))))))) (q (q (q (q (q (q (q (w 0xea41cb82eb062e 0x3cfe19481ba9e7b 0x185c79e4f418656 0x3cf613d82771de6) (w 0x3cd2760cb5f1d81 0x150446787030782 0x3b5c38d859f0da2 0x199431186670bb6)) (q (w 0x18041fb8ec1119a 0x22bc1b786c50f0e 0xea41cb81b711be 0x3cf40ee88d5037a) (w 0x199c332863b1e82 0x1e1e19f81831dae 0x95479ac3b50c9d 0xc5436283a90c02))) (q (q (w 0x60c79881dd03a2 0x6943c38ed7067e 0x3c9479b88d3035a 0x3cc23c3c6650cce) (w 0x190c31b87d51dee 0xcfc0c186650f0e 0xf042e247879dae 0x3c9620287ce8fab)) (q (w 0x199270cc5471c31 0x1b2c16a4f379e62 0xb560058027062e 0x318279acf350c01) (w 0x3c3a630c71d0e36 0x183279ec7f51466 0x1842284f438c4a 0x3d1e19f81829e8b)))) (q (q (q (w 0x38aa7a4c6c51dad 0x29aa7a5c8d3035a 0x3ba443b4a6b8e3a 0x3d363678ed69dd3) (w 0x24ac7a7c4631119 0x3d4e230892a9ea3 0xc5a7aac7871601 0xd3468c82ad01e2)) (q (w 0x1fb43f387491446 0x14b21a6ced71daa 0x11f40a2834d197e 0x1c741058b5f11a2) (w 0x6944578365041a 0xb540488f5511a6 0x233c7a6887704f6 0x8cc36588db0da2))) (q (q (w 0x3bcc19f82770496 0xd361d78ed70752 0x8646618c0311a1 0xd340dd838b11be) (w 0x3d5446981a5115e 0x1c7438d88770122 0x9ec16a83af1606 0x9dc1d4824b0466)) (q (w 0x1b2c46d8ef3067e 0x3d2476b86d1119e 0x6b4706434d8f0e 0x23641a68c039b32) (w 0x237a1a6c787075e 0x21144f58a971e86 0x1b9454088d70d6e 0x1774110824b049a))))) (q (q (q (q (w 0x236446e88d50376 0x3d243c38ed50e36 0x11c44a64cbf841a 0xca465f4e0d910a) (w 0x1b2c1a683190656 0xd367a68ed704ee 0xf042ee8ad50999 0x21da56ac71d0e36)) (q (w 0x3d2a65fc8d3035a 0x3d2e4668f4388be 0xebc76b83150699 0x312c1718cba9e9b) (w 0x312e3fb89891322 0x32ee4b085dd12e9 0xea24cdc71b1335 0x338a7aaceeb19c6))) (q (q (w 0x3d2c7a64f579dd6 0x23427acc78711b2 0x15042a7813b0a72 0x13240bc817108e6) (w 0x4543b687df1bf2 0x203440580f301ee 0x3b5438e8a7d14d6 0x237419283270bba)) (q (w 0x1b2c46d411591be 0x29ae76b821902e3 0x28cc37f8f1b0e01 0xefc5358991108e) (w 0xd947ab88df022a 0xc6419383250752 0x7440de8ed50e36 0x23743c388d9031e)))) (q (q (q (w 0xd340ee88d51e92 0x21dc0d588931dae 0x3d340d288af035a 0x153c5af88d0822b) (w 0xdbc718884911ae 0x266c1de88df14d6 0x29ae46e85dd1daa 0x29ac0e883151ea9)) (q (w 0x6f40d288af022a 0x77446a8f491e9a 0x1e1c46c8ed7069a 0x22422941159eb2) (w 0xef4238887714d7 0x177476a899b1c63 0x25dc7188a7c9337 0x312c7124e31908a))) (q (q (w 0x166c31286310fe6 0x1c6c1b785591e5e 0x18c62ee8ed50e3a 0x3534625cefd1125) (w 0x63c76a8e310c62 0x6844d146319336 0x237c31888af1c63 0x234c4cd83191eaa)) (q (w 0x3d340e881bd022a 0x77446a8f4911ba 0x1e1c46c8ed7069a 0x1b4476b41159eb2) (w 0x1f0208ac115119e 0x184116434d8d2a 0x3d1a318c61b0c32 0x9241164115822a)))))) (q (q (q (q (q (w 0x16ce52a85b300c2 0x5e21cfc39f0e1d 0x3bb408a47879bf2 0x11f46c5499b9e8e) (w 0x264458c88d094ab 0x167c3ef8845021e 0x17141f8880b12ee 0x9c422983bd07c6)) (q (w 0x2c1628317037a 0xa3c0dd83291daa 0x21dc23188cd052a 0x234c7a381150536) (w 0x233c36588db1336 0x1b1446e85dd0da2 0xb1676b86cf11aa 0x106420b8dc7001d))) (q (q (w 0x22c0074b1988a2 0x1c426e3c08d1b17 0x864457838b0af2 0x29543dd81450d22) (w 0xef41ff88d108fa 0x371c22984511632 0x6ec76a833f0e3a 0x118c4668295051e)) (q (w 0x3d1c08a829b10ee 0x1b3c46a899b11a6 0x1b1446e86cb11b6 0x1eee76b86d1119e) (w 0x188c3488c650431 0x1d14422865d1322 0x3b5438d87dd0fae 0xa5414781bb04fe)))) (q (q (q (w 0x1b2c46d81151e8e 0x235436288dd0bba 0x237a52aced70d9e 0x235c1ff85631532) (w 0x23445af844b0a72 0x29542668d19077a 0xb1407880d101aa 0x236c46e88cf0f76)) (q (w 0x1b2c36286d111aa 0x3b5c76a871d0d9e 0xa6c43b8463119a 0x266c4698f47022a) (w 0x1eee0468ad8858b 0x25224cdc36f0b29 0x38043284a559986 0x17744b846518c36))) (q (q (w 0xca45214b1992ba 0x24e4349893c98cb 0x3b5e20286109dab 0x2eaa776c3b707c1) (w 0xb143af4f1b882e 0x387a08ac1151e8e 0xa7419483a10656 0xc5a162c1151196)) (q (w 0x6ec0e8827706a2 0xb145278cb906f2 0x1d7e08a88cb053a 0x2ee4797c4d50895) (w 0x19943df87bd177a 0x2c14e81ad0122 0x18343478a809e8f 0x215c09a8a97019e))))) (q (q (q (q (w 0x323c3818a8b09c2 0x19943df86230772 0xd4410683650e36 0x235c10485fb0bf2) (w 0x235413b82270b6a 0x32e40dd86670bea 0x3a7446f855906f2 0x293c1be88af053a)) (q (w 0x2240d781151196 0x3d1c469837d031e 0x199c2fc85fb0bea 0x293c1bc8cb90376) (w 0x9ec7798277044e 0xa7408a88cb1d3a 0x13e43118c8e9517 0x2440d388930cca))) (q (q (w 0x2c7a388d31516 0x22bc46f8365031e 0x89c779827b06fa 0x23742fa85fb04ee) (w 0x6ec74e86670bf2 0x232c52783791972 0x2f7a545c29d022a 0x11cc46783c109da)) (q (w 0x86446d868f0d92 0xc8c5598e290d22 0x118446981ab1126 0x3a246e38877119a) (w 0x16d446e88d51516 0xd442ed85f90bea 0x9dc13d8667044e 0x1d7c464871d0e36)))) (q (q (q (w 0x6ec74e88df06ca 0x232c52783791972 0x6ec544829d022a 0xa745278cb906f2) (w 0x386a544c1151196 0x20bc7424a8b844e 0x2b6c167815102b6 0x199c1038e1f05ea)) (q (w 0xc646d1821d1802 0x4544658a371126 0x89470d4bdf853a 0x232c14e8bdf001e) (w 0x371413b4bdf822a 0x3716333821d1542 0x2f7e46983a117bd 0x2c10e8e2f06bd))) (q (q (w 0x22bc0ac88d09c5f 0x1fe42cd85590a8e 0x387c3728adb109e 0x23742ed820709f2) (w 0x2f7c7178c010cce 0x63c38e871b11be 0xe8451b88930632 0x234c14e81151196)) (q (w 0x15044c786e497bf 0xbd475587110bb6 0x232c18c871d0e36 0x28dc44984f9022a) (w 0x3aae55a833c931f 0x2ad470f8d1b131d 0x63c14e8c0111ba 0x232c5ef88d30742))))))) (q (q (q (q (q (q (w 0x190c332498f822a 0xa745ef898f1e93 0x2f7e7178dc4931f 0x14dc63784d31779) (w 0x2a5c307840511a2 0x236c10c86e1108a 0xee431188dd0e36 0x366c2254dc5886a)) (q (w 0x18043638dc5119a 0x193c5bb83b5086a 0x6ec71e820d1b52 0xc6433385db040e) (w 0x2f7c6008a8b11ae 0x1d7c51b83a1131e 0x2a2414e81151196 0xfcc26f86d29b37))) (q (q (w 0x3aa424b83bb0be6 0x1c445b0859d0ae2 0x81c0dd82f515b6 0x190433381a50742) (w 0x263c5ef8c011516 0xa743af8a370742 0x4544658d9b1512 0x3d023afc29d0cca)) (q (w 0x614544c3af1856 0x3440b04bdf853a 0x38f456d82251b37 0x158c33382070376) (w 0x25414e84d70b3e 0x135e26b859e9b8b 0x371426b8b770cc9 0x2a2c51b875f012a)))) (q (q (q (w 0x263c0d2829d0742 0x4544658bdf058a 0xd7c068810889af 0xb1426b821d1c5e) (w 0x2f7c3af8a370742 0x3a12162c1151196 0xc8c46985590d92 0x17d42fd88dd1e8e)) (q (w 0x89c33384dd1e06 0x3a7446f800d1ae2 0xa7465c83790376 0xb14527837d115e) (w 0x1d7c04a88931192 0x135e08a88cb17be 0x263e43b8ef911a5 0x3c74481ab150e))) (q (q (w 0xb1452783790212 0x232c5ef875f1c86 0x3aea084c29d022a 0x139c63086910432) (w 0x13742fa88dd0b6a 0x89c46988cf0cce 0x135c6b881ab0206 0x63c08480d301aa)) (q (w 0x237c1b28bdf0ebe 0x32e41bc81bb1d3a 0x293c1be88af053a 0x42608a88cb058a) (w 0x234c46d821918c1 0x4047a386cb1dce 0x17e42fa85fb020e 0x3bcc3338227001e))))) (q (q (q (q (w 0x42454681d104ee 0x237c0dd88af1c86 0x3a741b2837906fa 0x1d7c1628a4f1972) (w 0x4544658bdf031e 0x10f40374107853a 0xb1602b80908213 0xd72188c31106b5)) (q (w 0x1b1451f44d781a2 0x214c1ae475f820e 0xde40dc8a9117bf 0x3440f283169ae3) (w 0x2ae44c74dc58016 0x41418b80290062 0xaa40d5819d02c2 0x3c6b883ab0752))) (q (q (w 0x6dc19486cf1b8a 0x346c1bc835d00ba 0x41c51f81831522 0x3a162b18bf69c5f) (w 0x157c5d44e898c6e 0x12cc2cf4ef98d6a 0x3be417d80eb0abe 0x1d7c0ac81af1d12)) (q (w 0x1b2c1d482a90756 0xde41ae8dc51ae2 0xca40c18d1b0d9e 0x38bc0838a3f036e) (w 0x234c70c88ce8967 0x236c46f88dd11a2 0x5840d2817d1862 0x4ec02e8dc50966)))) (q (q (q (w 0x1b44548835d1ae2 0xeac0c786cf0d96 0x6dc1bc83291a36 0x1d7c0838a3f0306) (w 0x346e31b8bf68967 0x34d24dbc2a7136d 0xcac0dd44b38966 0x28fc54481829c33)) (q (w 0x28fa544c4b3020e 0x167a717c1071e82 0x190c3894ef99526 0x224c0d588d29e8f) (w 0x3cca7a6c4ed09ce 0x199c33285db0c46 0x236c46782191e9a 0xd943af871b11ba))) (q (q (w 0x3a7446f8a890752 0x60c51f86d10966 0x17ec333475f820e 0x28fc365875e9e67) (w 0x1adc65b475f820e 0x9341ad4f558c86 0x3d663328f578626 0x12cc3af83a11c5e)) (q (w 0x2a240838183147e 0x13e42ac8e668307 0x1d7e189835a8967 0x1b8c37084fb181d) (w 0x15dc5964a898e36 0x15741b88be8981f 0x1bf437f865d0ab6 0x6b41d54be98e36)))))) (q (q (q (q (q (w 0x16ac5fd86fe9c5f 0x33025fdc71b0c4a 0x9d2660c8450a9e 0x11bc3c243118622) (w 0x3d76113861a9eb7 0x25aa7afc2c30375 0x25227b0c96f0d26 0x218a7b1c8c30a9e)) (q (w 0x19478781770eda 0x9b41d44f6586e6 0x19727b3c3791522 0x16ac2ee86771592) (w 0x8ec3bd4ac98e36 0x6840c189a48ef7 0x281c0c281a511a6 0xdcc7b5c8af1ed3))) (q (q (w 0x6cc27d87849edb 0x1d145f4828b1d96 0x211c42687631466 0x300446e8a8910a2) (w 0x60c46c818f0632 0x15741b88f6d06ca 0x1bec37c816f0ab6 0x6b443b81ab1126)) (q (w 0x6147b5855911a6 0xe42cf416f940e 0x5bc1d4803984fe 0xd940c18a3f043a) (w 0x234c0d688770a82 0x281c0c28f6b0ab2 0x386c2a0803882df 0x60c51f887702de)))) (q (q (q (w 0x15644698185035a 0xe67b58a0706ca 0x103c0b7cb2f0b3d 0x23457d845497d3) (w 0x3886710887695f7 0x2412765c1831dd1 0x236a7b7c9030d26 0x3d2c0c24f718432)) (q (w 0x3dce0c188d9140e 0x2fa454d8b2d0da5 0x167c7b9808d081e 0x3c2998a3f0592) (w 0xd6c6d1835f02ba 0x386a5f4ca0706ca 0x28fc5038be91486 0x1bcc7b84be986ca))) (q (q (w 0x300428c86c91eeb 0x6ac52183a91eef 0xee41da821d030a 0x89c21085610b3e) (w 0x3de65038a3f044a 0x3dde3488f7705f5 0x14e47ba8bbb0929 0x3de47bb83570592)) (q (w 0x3dac0b3836501d6 0x215c37e821d0356 0x8341ff860f152e 0x23640c288d70c4a) (w 0xed401c871b0306 0x10842b0859f0772 0x28fc5f48225044e 0x36c1ae4f77940e))))) (q (q (q (q (w 0x15847bb815b15a6 0x89c11283650842 0x3dde51f8a0717d2 0x3de619c82950751) (w 0xb1c7ba8f7b8376 0x1a4451f8a07059e 0x9fc6f186f09efb 0x3dd473183a9165e)) (q (w 0x60c46c8a070e36 0xb2416f4de38d22 0x3df4007808d1bc6 0x189410e822506ae) (w 0x2364503822711ae 0x3dd216fca3f0306 0x14d42998d3102de 0x3ddc20782df06ba))) (q (q (w 0x20a442b86fd0d22 0x235c312860f152e 0x1c6c5f4820d044e 0x60c46c8a07147e) (w 0xb7e1ff803906ca 0xbec11280cb02c1 0x233a5f4c35b06ba 0x19740a183ef08ea)) (q (w 0x1fac414852b0a4e 0x32b4307881b152e 0x108c46b8011084a 0x8341128227001e) (w 0x281c51f871d0e36 0x23441ff818311b2 0x17e02f816087df 0x3df41f7842586be)))) (q (w 0xccc1d4827f17d2 0x3dac0b38a070376 0x1bdc34882df0072 0xfbe51f83651ef2) (w 0x8745a98da300bd 0x17c1f78f7480bf 0xd947b5816705be 0x5f4ca07147e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289410566),(13,1835103),(15,130868802688602808906743815),(26,94904919870141509616984090),(28,819723857899806781),(36,25390246441280434306392070),(47,65893947393870762127761564),(73,113261375783055),(74,117659959230615),(87,65977879126102),(99,130869245464505973024653331),(100,8154433759264942268552),(131,16174669887),(132,1067447680156934282),(134,12618009843415447429145),(135,12618090910408166268998),(138,516155),(177,119859250954395),(178,14362984543),(182,2039910),(183,136904298954956),(184,1499250),(191,977373487780929670),(193,1974335),(194,102816552321087),(216,13872496542762679066649),(217,222104838832168),(224,31131758528153741401669642),(229,13651113095330943262802),(250,299616552599009877521965965362),(261,569517102945257209550647640198),(268,138555109056627),(271,792729753295634571),(282,1053943479552794762),(291,130870204740245898366631948),(321,3416435),(351,276898478962457506218146157910980581873302523649376281),(354,927826745054322822),(359,9003105586046356021395),(362,57128607994349596349423751),(367,68010157941557964164292669),(392,465521978879489530049099808910),(410,139104932995244),(422,15053088164031054315592),(425,851278746333962378),(442,299616552599090951114170499154),(460,11585118260682304167978),(461,94905289007684416478355482),(463,1139544861982531761),(473,25995004526041467670028294),(481,103375480398456633684475911),(503,5050877125686645091659694305959997),(513,316949224343263289145656016946),(530,65893947393870761792077970),(541,71032730812578761746538634),(551,113813011087375),(570,27506272503542194532073478),(578,34457559077345613054541842),(587,133055739748507),(598,136355885244596),(601,2535600817008393585952042715947033),(608,1761382),(610,1761400),(619,846779546229465235),(622,136905372336297),(639,13355929156954310008879),(643,100063276130355),(646,136903761952921),(650,136901010129049),(651,1117015867454570648),(653,62476312257366017395436919340032163912),(664,73753441132047226266411154),(691,1139531116543705242),(697,123709890822301),(708,139104597278829),(711,284758853980834210783664201807),(712,14942295097501807198286),(714,14020088512500852293692),(723,123705796304985),(729,73450951463264431780536494),(743,128106460790951),(752,1837530776011898897),(758,7627077366491404415415201427030088),(769,1117024664621359272),(783,74055672631994578025996458),(787,34156176276252687316975656),(792,8707921672960638042284),(793,14610325769466728251436),(808,9298240006267967209642),(833,68613440138143526198296711),(834,136355885244595),(844,213856219643910),(845,13651153627726985224245),(848,36272091640008665385730100),(849,96768365953177),(859,9150688575525389566132),(861,134706416558269),(900,76171182131347188388020378),(911,237503102304318),(918,120410415939723),(919,16175136943),(920,216055242899462),(921,91277847263391892178780174),(922,218254266155014),(923,125730867955240634914242567),(924,35063091988392191936053318),(925,222652312666118),(926,224851335921670),(927,224853617901608),(928,3416427),(929,139104060407989),(930,3481969),(931,2842939),(932,3547451),(933,15237533085669964701778),(934,213308745809960),(935,216057524879400),(939,3514641),(940,218256548134952),(941,38689094494810157191938090),(942,3318039),(943,846779546699489450),(944,3514649),(945,3547417),(948,3318043),(949,3514653),(950,3547421),(953,3318049),(954,126034501461787381667807244),(955,3187043),(956,3186983),(957,18438258805648117498970122),(958,990912328437547147),(959,218258695880776),(960,3318091),(961,3350827),(962,222656742391880),(963,386576056161210955100556771191501174743046),(964,13208332681418425950255),(967,166584602312766),(968,3547439),(971,168776242905094),(972,76473413581743948660441260),(974,1761394),(977,3547447),(978,3121467),(979,2974007),(983,114852675792886373586575389),(984,7651115062),(986,4612122917624927993888),(987,2332704912893443004169322554933270),(988,3099395317538511470598),(989,113811198763143),(990,76171477306278366437531848),(991,76171477306278366437540040),(992,224306009833544),(993,113810661818503),(995,13651153631026661179442),(996,32039633624114613744893962),(997,94905288935628472513347613),(999,284757342233196325944452268046),(1000,3481935),(1001,3514703),(1002,13208337187767973437478),(1003,3383639),(1004,2842967),(1005,21269980649851854681295169527417667606),(1007,3514711),(1009,3383643),(1010,1117025214175707245),(1013,3514715),(1015,15100805213),(1016,190773858123838),(1020,3514721),(1021,38689574245281106435366974),(1022,132505983885488),(1025,2596448042192239092483072089964566),(1027,3449191),(1028,3481959),(1031,8633913992245169733770),(1033,1032518465439651539981880352866),(1034,1364650067902414890),(1036,3481963),(1041,7707632599820903830494030546501704),(1042,200664362090536),(1043,63145794036037720617211347521329856569),(1047,1135030266030686301),(1048,139104060145781),(1050,123709890977992),(1051,1103514963975757970),(1052,91277699838055891182370830),(1054,284755831186615783449415794710),(1055,11342651537),(1057,36573880323514957748928556),(1060,309521584107447415906389950520),(1061,1013431426891849928),(1065,1053937981860438171),(1066,65893393987040003142942866),(1068,38690238400127003955544124),(1069,1053958323832209555),(1074,202868486029374),(1075,3383667),(1076,792726453888360590),(1077,230906032537662),(1078,233105055793214),(1079,235304079048766),(1080,9335133468024087371936),(1086,131955220938849),(1087,1080981567977562198),(1093,9298248963432396005392),(1098,783709904019308590),(1136,136345415245849),(1137,136349643120727),(1138,67706745750898610778406958),(1147,264948790594866604011866636302),(1211,3383655),(1212,255044362110371238002880069646),(1213,2941231),(1214,1058470171139195019),(1215,9150621011627119288416),(1216,9150621011629736509529),(1217,9150666047626010296409),(1218,783720353071489158),(1219,113813010899089),(1220,3449209),(1221,3088753),(1222,871548477747684348347361263641),(1223,15034073232),(1224,13872496542763753201752),(1225,227057741840446),(1226,153522700935622380045549748238),(1227,38690090862203211029659704),(1228,38689205319407381657403424),(1229,114852565094406981989916701),(1230,36574286196931022469922886),(1231,129207784136843),(1232,1080990364070625377),(1233,9664602209),(1234,16107307105),(1235,3099395317540793450536),(1236,316947410622438425180156444710),(1237,38690090808160015501213752),(1238,36574286196931022201487422),(1239,1058466873409683663),(1240,1058449279075893423),(1241,13893189703),(1242,127008023109834),(1243,132503769112745),(1244,623994624443480996675914637468),(1245,1661887643309064234),(1246,113813078196363),(1247,13892804747),(1248,120960977592459),(1249,129206509478030),(1250,1058448728514674830),(1251,91277699689437103546294314),(1252,14020592919508079771708),(1253,1117024664016781432),(1254,1080983763846643729),(1255,1094478076094898346),(1256,8855419025868775497821),(1257,13892698183),(1258,129204092354606),(1259,13892116495),(1260,132506990731465),(1261,91277847263391892245962766),(1262,11142671185715952746510),(1263,1094477525801844870),(1264,316949224343168704206558650393),(1265,14020088512500382261301),(1266,316949224232551299505336025136),(1267,309521583996834513706558095408),(1268,1062978716488294539),(1269,139104596893867),(1270,139104396075240),(1271,9335043381186522202252),(1272,15101296793),(1273,1139543212648317130),(1274,12416549017),(1275,123708548317337),(1276,3121505),(1277,136904298463385),(1278,3121523),(1279,12684861564),(1280,132503500562592),(1281,3449143),(1282,14630510679),(1283,12483739711),(1284,139102986403957),(1285,102814874558598),(1286,316941969902793790644325449754),(1287,3416379),(1288,14056842373115293614106),(1289,1139534415346794649),(1290,16980385945),(1291,139103322218696),(1292,139100838338653),(1293,1139531116141191322),(1294,139103322202272),(1295,3481903),(1296,3383607),(1297,3449175),(1298,1035948325181448397),(1299,963870386218524806),(1300,316943783365179566349508534286),(1301,15975159617400802164750),(1302,103365838479520),(1303,139099966382240),(1304,139103053766856),(1305,3416445),(1306,98967926202540),(1307,12416393279),(1308,213310893555784),(1309,101716906573977),(1310,12214329391),(1311,12215238719),(1312,16175136817),(1313,12081045679),(1314,102816686686381),(1315,139100771729562),(1316,842269349062525062),(1317,1058448728581857446),(1318,1062978718233223343),(1319,132503769120943),(1320,18136064257745605194104854),(1321,9298244482926741102748),(1322,41875712504042078845023637939719962714),(1323,3416411),(1324,16912490617),(1325,139103322177736),(1326,968390482010407054),(1327,138555109933185),(1328,16644833409),(1329,136355549806721),(1330,139104395829424),(1331,1139544862318485692),(1332,1117015865105063990),(1333,113812742463633),(1334,132503769030816),(1335,139104395567264),(1336,932353986194964614),(1337,8301989710103177642144),(1338,14631485535),(1339,990912328639307915),(1340,1040432130981970062),(1341,1085464278965002406),(1342,13208413754460270542886),(1343,128650578813027),(1344,133056611278947),(1345,9150422825756194070571),(1346,1117019166458519654),(1347,932347939015483531),(1348,511804786775567009764211745543157342109721),(1349,1058449279075877039),(1350,100617059377294),(1351,846779546565255338),(1352,102816619602090),(1353,132505715417264),(1354,129206173802669),(1355,3383659),(1356,309521584070648513799190675530),(1357,127007485706375),(1358,16174678121),(1359,15975159621799385645078),(1360,1116994424628682904),(1361,132506721919137),(1362,972895730300797011),(1363,972895727079022663),(1364,8929070911221921120426),(1365,3449203),(1366,3039547),(1367,13392912720395093475376),(1368,316950433158366410535554383914),(1369,16174678125),(1370,132503567728809),(1371,118211392684167),(1372,1058466322848465038),(1373,66196621656182437952249999),(1374,309521584070567438007828676663),(1375,3121515),(1376,309517654766519300482801418300),(1377,131956429406352),(1378,986402131606552718),(1379,83571004350519),(1380,20106926480521241346459497879342301232),(1381,123709823836364),(1382,1135026963334570077),(1383,2535588437305806314868764947439645),(1384,9298010295746184970396),(1385,990912328639144083),(1386,2454451367623817491130021256298518),(1387,2040035),(1388,113809588076679),(1389,102816753819802),(1390,13909421561056567590972),(1391,13873055027051705081944),(1392,11474154062865580212238),(1393,103915594293390),(1394,9335169526511208865992),(1395,316949224232528776009641082936),(1396,5679292589441038684265956960772106),(1397,1918659564040838266886),(1398,32340684347767820887670790),(1399,93469629595694),(1400,765690008891220007),(1401,113643491664804369251631160),(1402,1139543212648317098),(1403,96218677321870),(1404,139104060407925),(1405,932356185352691847),(1406,139102985822269),(1407,1139544862318485724),(1408,16106922001),(1409,1859767),(1410,1139531116342493384),(1411,986406529451647123),(1412,9298248997517256466510),(1413,118211393175753),(1414,139103322202328),(1415,1117027414004408500),(1416,1058466323049865370),(1417,16107962512),(1418,7933045819780329840787),(1419,139104597278907),(1420,9150675058121249792105),(1421,113643491624267574021652505),(1422,114852675792884724251983932),(1423,123709823819987),(1424,15101239507),(1425,1094495120404332698),(1426,1058469622188753101),(1427,121510599164104),(1428,1117025214578606280),(1429,1013429227600117964),(1430,123709622509772),(1431,136904298930380),(1432,121510599188622),(1433,20106865603576428544311360690059599886),(1434,113643749955257344492765209),(1435,930969599781064652067789275161),(1436,1058442130840731787),(1437,1914089222441615402),(1438,1715930838837313578),(1439,12349341745),(1440,136904298913952),(1441,12148146336),(1442,1080963428049485968),(1443,17833685210871661313736710),(1444,136355885326525),(1445,8154442781860312883387),(1446,9150431837357522288792),(1447,1080983767000760399),(1448,9150598488137598763160),(1449,102815948423322),(1450,12349448352),(1451,139104060383445),(1452,8855486591412219510928),(1453,128108205777056),(1454,977398780709625990),(1455,129207314800838),(1456,1139544861244612796),(1457,120410617782426),(1458,124807925784691),(1459,15101296785),(1460,37783396492988639521259576),(1461,38689094629935189986885658),(1462,284757342233196325944452268058),(1463,4612122917624525439038),(1464,693282995252667918627511648273),(1465,1859799),(1466,8634067138824709456076),(1467,1135037413930541228),(1468,132503768924176),(1469,13356005721448725102666),(1470,136905372786864),(1471,103366442328217),(1472,123709622419609),(1473,1135039612953886941),(1474,134702725243050),(1475,12765709902292852490266),(1476,32947139645564275264667654),(1477,101166412464273),(1478,1035925232752582790),(1479,139100570255517),(1480,228707009282110),(1481,316950432568012044583183843357),(1482,209465555796030),(1483,38690238436163497690366014),(1484,8634116677871190270156),(1485,102816686514329),(1486,139100570230937),(1487,123709554892945),(1488,38689094494810157191938074),(1489,38689094494809606832078874),(1490,38689094494807957900247062),(1491,316949223531480426020239458329),(1492,134705275699413),(1493,13893189767),(1494,1053962173465329862),(1495,16174776489),(1496,11812470841),(1497,132506252026009),(1498,123707676098713),(1499,15101296729),(1500,1035945575932575944),(1501,136904298954967),(1502,130307229155533),(1503,139100905914431),(1504,13208413754460270772294),(1505,1058472370632253645),(1506,8671005660219757420744),(1507,1085497268340605101),(1508,16175169641),(1509,986403780672577675),(1510,8707921672962785788108),(1511,8671005662968670707912),(1512,1139544312227045589),(1513,12349472829),(1514,15100805209),(1515,15101239456),(1516,102816283861146),(1517,136905372827879),(1518,1135039612953886924),(1519,70729097265498520043225259),(1520,9335151511563212128460),(1521,13892698187),(1522,316950432973840415854866948125),(1523,95118494507153),(1524,599230988581675193727841722429),(1525,3911169165215450349574),(1526,123708816728209),(1527,1053937981860438159),(1528,132503232192680),(1529,1085459879911727257),(1530,9298280541963685781725),(1531,139104060407995),(1532,38690238436155800974508092),(1533,20771540478413699246004402463181340710),(1534,12617777209),(1535,2170475350252355925755882562535503),(1536,16711622828),(1537,6494042135150822826097),(1538,8486466158039729242251),(1539,579425459663930110101102878920),(1540,517286693199637728055689100903967705489437),(1541,132506923172013),(1542,1139531665762648237),(1543,1013431426757615773),(1544,9298240006267967611082),(1545,76171182131347190535807180),(1546,12616933425),(1547,114852565094406983399596124),(1548,792729753094414482),(1549,123708749971616),(1550,33853944816845430664527916),(1551,1080994218401956011),(1552,113813010661514),(1553,129207382008015),(1554,37783101318056363772248104),(1555,12349341757),(1556,1666430276203339874),(1557,132503701921952),(1558,120960977616923),(1559,120960977616971),(1560,1139543212648267957),(1561,9335169527061367455956),(1562,103366642786331),(1563,3039579),(1564,103366375219353),(1565,12617777201),(1566,103366375243929),(1567,1062978719844114637),(1568,9335169527061367455961),(1569,8929066404873044705419),(1570,8154447280511064170674),(1571,132506990600392),(1572,132503768924305),(1573,88518270132248),(1574,132506990485703),(1575,16175136913),(1576,1067481768373346442),(1577,103365905457297),(1578,103915392925853),(1579,98967926177937),(1580,139100570198161),(1581,132503500488849),(1582,132503500464273),(1583,198465338834984),(1584,309520072249178594676352221213),(1585,139100771664026),(1586,101717107941551),(1587,1089975025887764626),(1588,8929066404872709161106),(1589,1139543212648243401),(1590,846779545692643467),(1591,8929215044004330766538),(1592,8929282601297611768013),(1593,73148129640483477639479442),(1594,15101296797),(1595,9298244509317235048649),(1596,103367400792108542938767439),(1597,70729097265498520244568235),(1598,129205167038618),(1599,123709823836361),(1600,1135039612953878729),(1601,9335169527061703000269),(1602,70730278001249820706291850),(1603,599233709292125307270466224332),(1604,76473487400253688167121097),(1605,121510733349021),(1606,181974812164168),(1607,309517654397539365418002808861),(1608,16175169681),(1609,1139544862318362829),(1610,132506923630797),(1611,1085496717980852429),(1612,1121528814004502732),(1613,139104060407965),(1614,9335169527061300076717),(1615,1139547609687875765),(1616,38689906390261073732845630),(1617,1612416766616059942),(1618,139104396075113),(1619,1139547611365474472),(1620,129758144512075),(1621,15101263965),(1623,139104597278893),(1624,139104597016685),(1625,130306826453197),(1626,12684951709),(1627,1139544862318100653),(1628,102816686669997),(1629,9298276032309361516649),(1630,13892149319),(1631,10805313552),(1632,7646980965536118934744435536879645),(1633,623994928667413969166757707983),(1634,599234011523580212577161568458),(1635,8486488679886760829128),(1636,1035947225669820618),(1637,1058466323519676623),(1638,73148129640483477639520461),(1639,8670987639222433071242),(1640,113809252556943),(1641,1139544861915447469),(1642,120410416398475),(1643,8929215044004330725581),(1644,986399382491603098),(1645,76473708765686172778922184),(1646,129207784562827),(1647,127007486197961),(1648,1058472920723677391),(1649,139100905898152),(1650,16980091048),(1651,8265136760399987286172),(1652,13208413748962376736809),(1653,139100771729578),(1654,767558189680284468151704805398),(1655,139104597278877),(1656,103366442328209),(1657,121510599155912),(1658,63140926257734053179022696360545189960),(1659,128106997825737),(1660,129206508961931),(1661,1094495119531794579),(1662,132506722083019),(1663,9298280541963685626060),(1664,132503232192684),(1665,1139543212648243404),(1666,8634058129426230116553),(1667,1135039612953886923),(1668,623996742093032377856999153864),(1669,132506990731433),(1670,1094477525197996179),(1671,139104396075184),(1672,129207314800733),(1673,100067437764751),(1674,1080994218402029740),(1675,113812943519879),(1676,12618090910408166268950),(1677,1139543212648267963),(1678,8965964399367460831366),(1679,27808651550416138681237526),(1680,40213568972642385775932990387867746447),(1681,12802319643320634392602),(1682,9187568543526937108682),(1683,626468390340880123453956022476),(1684,9335137988668561154249),(1685,2810159),(1686,139104932864160),(1687,1139544311153000629),(1689,1139544312226742453),(1690,16174710961),(1691,15975159623998677270554),(1692,15975159621799385546774),(1693,1085495068377907400),(1694,2332704912893443004169322554933273),(1695,1089988771796639923),(1696,134702792351904),(1697,1139544858761240749),(1698,12617973809),(1699,12685107368),(1700,309521584070553927758970847288),(1701,37783396502006285545832488),(1702,113643491664796120766554137),(1703,104575551798932480008347677),(1704,927841588460920886),(1705,1080987068086222902),(1706,1080963975791370294),(1707,1058448728716075162),(1708,37783396411922195216072729),(1709,114852675792881974466011165),(1710,37783396483989687744757812),(1711,1094477525802123432),(1712,113813010899083),(1713,932341891634380945),(1714,123709555277981),(1715,102816485294234),(1716,1139540463198052540),(1717,986391685037899933),(1718,316941969865886788396133883930),(1719,1049465718582927530),(1720,8633918500243850543278),(1721,792729753027223687),(1722,1058449279075868826),(1723,1085463729074946190),(1724,981904030141407378),(1725,8486322025257252274310),(1726,1139544860908757171),(1727,896312544523829383),(1728,73148683047312037668110543),(1729,120960977551507),(1730,9187564045425740357849),(1731,120411087610010),(1732,614092012594657280801826586802),(1733,932341339932188806),(1734,1094478076094881962),(1735,102816485294240),(1736,103366241026201),(1737,12147990681),(1738,1094478076094660755),(1739,1013429223707320465),(1740,932341891634348177),(1741,981870491076845706),(1742,139102986313901),(1743,1049465169229701254),(1744,1040428282691272873),(1745,103366643761299),(1746,37782510954696409776373792),(1747,1040448076048335047),(1748,16175169711),(1749,85768416796689),(1750,1139531116342476954),(1751,623996742093032377857200455883),(1752,13651113095330338922551),(1753,1103514961828012178),(1754,132506990272685),(1755,8620303888645783627377463232553007),(1756,15975159617400802197518),(1757,98416425255046),(1758,114852675792886373519163437),(1759,115154907229775632706363448),(1760,1135028616763613340),(1761,34760011924705551143452694),(1762,569508035411287266775788642451),(1763,113811198722191),(1764,11179006164834193850394),(1765,8634085135073625366571),(1766,1135039063399309484),(1767,267427389981714203185978359822),(1768,1612398074918617126),(1769,1058470171944542378),(1770,13651113095329265180727),(1771,1878064824006098994),(1772,15975159617400802197542),(1773,93695994050526330485137446),(1774,132503702012077),(1775,14056995511447220715576),(1776,316950433453550344511523618872),(1778,599229175598864247485581377675),(1779,1080994218401956017),(1780,1089992620221554834),(1781,8486511180284925698087),(1782,9335146996416699236506),(1783,9298244509316563935374),(1784,9335092956520846581959),(1785,1049465171377447046),(1786,114852675792886373922201660),(1787,1035947225669755014),(1788,15717511525130361974661126),(1789,703177750965524787600633831443),(1790,13651113095330943262770),(1791,136905372827849),(1792,129207784546474),(1793,113259361722383),(1794,1008919575893254240),(1795,38689094494803009225408526),(1796,41875550031805708413145556999003947040),(1797,15033311311),(1798,1035951069262127206),(1799,871548477895258300936769241117),(1800,1085496717980573866),(1801,16107962574),(1802,13825351777),(1803,16107815009),(1804,101717107966124),(1805,846779546095444138),(1806,130304678682797),(1807,6936818043812968784040),(1808,13825605745),(1809,788223404620783751),(1810,1860043827621675046),(1811,9335169527061367193780),(1812,309521584107519482296520900664),(1813,9664602191),(1814,842272098110234792),(1815,123707676098705),(1816,88521223053409),(1817,132502963724459),(1818,2596457950851484377201857268244509),(1819,2596448045819348736855267885908000),(1820,986399381082292371),(1821,1058448729185902765),(1822,102816753819818),(1823,101716571013289),(1824,76473487157030168680571050),(1825,96768768532615),(1826,76473708765660331235451051),(1827,139104395583661),(1828,1139539913509036205),(1829,842269349196808334),(1830,1080987068354658362),(1831,1080966174814773306),(1832,6862891440531216744481),(1833,2332717292293872877564855278870554),(1834,9150287705671201398812),(1835,8264979100320718872634),(1836,1139543212648366256),(1837,224308023312483),(1838,123709488201888),(1839,128651249983597),(1840,8634062630277010899082),(1842,8929278042715825545322),(1843,299616551934913580619765579808),(1844,1139547611231781052),(1845,8486321992267675230262),(1846,684626315781611544),(1847,102816686710944),(1848,9335151511563211866284),(1849,626471413208682846405227020459),(1850,111059735027729),(1851,76473413581726355199271084),(1852,842274296932139168),(1853,6899879516919020281999),(1854,1058470170803527855),(1855,614092012926716688527107997874),(1856,614091408057942482793086238886),(1857,9298172442926029996188),(1858,1139540463198101691),(1859,136901010202784),(1860,9335137998014946959547),(1861,15235178663),(1862,15033311249),(1863,96217066512527),(1864,132503232192687),(1865,1053944579802652841),(1866,111225898316026438285582384),(1867,7969898747490334834833),(1868,15101264017),(1869,1139531114798727325),(1870,139100771778736),(1871,1121528814205984944),(1872,914332989407846546),(1873,132503769120814),(1874,136904835563696),(1875,9664471119),(1876,4949509652880304352908220803940508),(1877,74962292980016535538368664),(1878,16712081577),(1879,1139547607473193129),(1880,132506721837225),(1881,1139543209426747561),(1882,136905372369068),(1883,9150427333757626589336),(1884,119853948723275),(1885,1099002567986659442),(1886,133056612319331),(1887,104576031423286146071388186),(1888,623992812493741742514926829724),(1889,990912328639144093),(1890,13355929156955920621615),(1891,119855156830301),(1892,15101264025),(1893,13825605695),(1894,25390246351217788077613065),(1895,1053963822531436699),(1896,9150422813659485626426),(1897,1499222),(1898,9298249001915302977622),(1899,13355924648408021327914),(1900,132503836164269),(1901,1008923974476701785),(1902,1117015863091470423),(1903,136901748301977),(1904,83571004678233),(1905,100617126486176),(1906,100617059377312),(1907,1117015867252736089),(1908,16107815056),(1909,139100570378413),(1910,1035945026109628550),(1911,131953275035745),(1912,103366442475617),(1913,96768768655499),(1914,16106922063),(1915,824257699600760999),(1916,1085491220020011184),(1917,12281716825),(1918,88520954617953),(1919,123708749643929),(1920,1892466),(1921,128104850071694),(1922,8634058125027780444298),(1923,136904298692761),(1924,6899884020519520125071),(1925,8634098642579275219111),(1926,102816686538909),(1927,14020088508102268911676),(1928,123709756276893),(1929,1013431422931935385),(1930,1139545409590984885),(1931,102265051635847),(1932,1058466322848276625),(1933,129207314800775),(1934,120410617364573),(1935,13208386729564038815782),(1936,129207314800782),(1937,9150431837357253959832),(1938,284758551601751309691831050254),(1939,139100503318704),(1940,1139511322851246248),(1941,1135020365459718241),(1942,927827294809759772),(1943,119311441715402),(1944,8744810635517526139046),(1945,132504641470633),(1946,623996741945458426917663637672),(1947,8892384588107202551974),(1948,103366375415984),(1949,846777347072164008),(1950,13023964328121953124412),(1951,101717107900584),(1952,12416639148),(1953,10805452879),(1954,113810930253963),(1955,1139543211641372845),(1956,139104395591853),(1957,13825745009),(1958,88518806937687),(1959,1116971880479072335),(1960,1117005966950203505),(1961,1117005965339402257),(1962,76473708765689468830515373),(1963,8744603470485026955437),(1964,72844717449827969993670829),(1965,1824019977129787409),(1966,1062978719843836079),(1967,842273747646120104),(1968,9298249016208954138736),(1969,9150566931049000927325),(1970,2535581007247497377216003957800977),(1971,6899911046516270555303),(1972,12215099455),(1973,12214329372),(1974,819723855886524461),(1975,9150675031733708955702),(1976,138555110080629),(1977,13825916991),(1978,136355683213429),(1980,136901815558313),(1981,1121499673389293740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573786,get4 s2573786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1462212cda30849 0x1bf41f78be90d92 0x183c2cf881910be 0xed41dc84330c4a) (w 0x894113842311ae 0xb7c02f8425041a 0x60c46c8a3f0e36 0xe47b5816706ca)) (q (w 0xffc50381850356 0x13cc2348a8880bf 0x232446e83230dc6 0x236438d889310ee) (w 0x6140d581ad0306 0x3d0c0c242df940e 0xfbe0c188d9140e 0x188c3128a4d11ad))) (q (q (w 0x6ec10e8aa89513 0x17fa5f4ca3f140e 0x9bc22845ff99ee 0x17fc66486f1170a) (w 0x1b045f483330752 0x3de47b986bf0d86 0xd940c18a07147e 0x33ec6e045ff80be)) (q (w 0x1b825f4c6d307c6 0x18340578cad8bba 0x215c42e8a971312 0x12e43648f750dfa) (w 0x33de0c188d90e36 0x33dc6648be90b3d 0x235c1d4831911aa 0x368c106822704de)))) (q (q (q (w 0x1144225808b001e 0x59c1b286f31756 0x17c54480391ed6 0x281c51f818311b2) (w 0x3db416f4be98bfe 0x21744c48f6b06e2 0x2a242ff8f750dfa 0x28fc0c188d900be)) (q (w 0x17e01c871b140e 0xb7e0ad8e3906b9 0x17e5f486c700bd 0xc8c07c84ed15a9) (w 0x224c46488dd119e 0x3b2a2ffc18311b2 0x281c0c281ad00be 0x234c0c18ef480bf))) (q (q (w 0x14d457d4a8980be 0xb24754835d0d1e 0x1a0c10e81d30376 0x371c007827904f6) (w 0x281c5458a87059e 0x8746b142cf947e 0xea451b8c01035e 0x14d651f8a07030a)) (q (w 0x14d434882cf1ee9 0x59c02f8a89119a 0x224a167c3651ed6 0x21744c48efd0362) (w 0x14d446e82cf0dfa 0x236450381850e36 0x3dac0b383650306 0x233402f88d30072))))) (q (q (q (q (w 0x6ba01cc8c91512 0x28fc01c829b1dfa 0x60c46c8a07030a 0x17c4698f6b02ce) (w 0x293420b84248073 0x188c31288d7044e 0x59c54488cd0072 0x28fc50383651ed6)) (q (w 0x16da01cc18311b2 0x234164827d03be 0x368c70d800f1486 0x17e51f8a0706b6) (w 0x129c1f585dd0d41 0x171c2e1870105ce 0x1db4404885702ea 0x14ac3f687e90fc6))) (q (q (w 0x3c3358d0d0276 0x153c0de88d50b6e 0x22bc13b8da103a6 0xde41be83a30376) (w 0x105c468805f06f6 0x63c38e871b0836 0xffc3178039030a 0x89c30d85a9149a)) (q (w 0x189446b8a070c46 0x3dcc51f818311b2 0xb9e2ea844c859f 0x106c04585b704fa) (w 0x6ec1ad805f0592 0xa3c14a83a30ca2 0x281c0c18a3f030a 0x127c2ef8c8c8837)))) (q (q (q (w 0x170c215804b081a 0x5dc0ba852b0a52 0x215c3b687e312ee 0x23442a7870310c6) (w 0x16dc686813b02b6 0x3c2d48da111aa 0x6f432881bb115e 0xdec1bc837d011a)) (q (w 0x2a1c70d827904ee 0x18147b984410836 0x28fc379871d0e36 0x23645038185031e) (w 0x106e16780390306 0xedc1dc83e31759 0x1afc34786c90d7a 0x277c686815b01b2))) (q (q (w 0x9e4046800f0de6 0x106c13b8f0b150e 0xdec1bc81bb1b42 0x1f02253ca3f140e) (w 0x86c2ef85358f06 0x127c306823d0b86 0x14ac294842b0096 0x25dc54b817702ea)) (q (w 0x218c42b876d0fc6 0x56c468854f1e1e 0x28f408a871d0276 0x23645038185031e) (w 0x12e16780390306 0x8f424f85350435 0x1c740bb81750a52 0x236a10dc053022a)))))) (q (q (q (q (q (w 0x100410d85250cf6 0x25dc43385c30bbe 0x218c42b876d0fc6 0x14fc468854f1e1e) (w 0x6140c78a3d07fe 0xe40c188d9140e 0x153c56988d08437 0x2dea11eca070a82)) (q (w 0x215c54b860d0436 0xab406d823d1e1e 0x129c540804b06c6 0xb3c01c818311b2) (w 0x9dc0de841b11ae 0x2a1c13c808d001e 0x368446a837d115e 0x281c1bd83790376))) (q (q (w 0x2340078da3147e 0x281c51f8a8704f2 0x9f43e1800e8097 0x368c1af8dc7137e) (w 0x12c1d18a3f140e 0x12e7b98a07030a 0x5d406f80e11bf1 0x1c3b3421b82ee)) (q (w 0xc8c714423d829e 0x23647ba88dd0bba 0x232416780390306 0x1b343648ebc8837) (w 0x6ac44980f9119e 0x89c0c2855911a6 0x232451f8a070096 0x127e0ac853a8857)))) (q (q (q (w 0x235436486c30835 0x224c07c88cf0d9a 0x22bc2ac88d30356 0x23640c28f0f1ed2) (w 0x89c46b80390306 0x232451f8a070096 0x45c6a680ae8837 0x3e407a81750436)) (q (w 0x6ac45788930856 0x11c430688d3034a 0x21743b68a971312 0x63c20d886310ae) (w 0xe40c188d9030a 0x89c46b820d059e 0x232451f8a070096 0x218c3b681748857))) (q (q (w 0x15646478f0f022e 0x69c46988af1126 0x10ac43b81ad0342 0x60c46c8185031e) (w 0x89c46b82cf0072 0x10ae51f8a070096 0x1db40bc84310091 0x13dc278811710c6)) (q (w 0x156464780f51e1e 0x69c46988af1126 0x6140c781ad0342 0xb3c01c818311b2) (w 0x281c025822711ae 0x10ac05e88c9147e 0x1f0427980ae8093 0x235c0c188d908de))))) (q (q (q (q (w 0x5e4052812c8863 0x4b407185e0825b 0x1cf411e84010862 0x63c08a80f901ea) (w 0xe40c188d9030a 0x232443b80bd0606 0x1834431876d0ec6 0x215c54b860f00a2)) (q (w 0xb3c10680490836 0x281c025822711ae 0x234a024c42b147e 0x281c0c281ab1dfa) (w 0x52a096c18311b2 0x8f43b385230092 0x4b444980f5000e 0x215c54b860f00a2))) (q (q (w 0x45421580bd0836 0x89c46b820d059e 0x232451f8a070096 0x2ba419180ae800f) (w 0x89c46b871d0996 0x1d840038a3f0096 0x281c46488770fbe 0xc7c09087868093)) (q (w 0xa2412340f58636 0x5e20a5c74d1bf2 0x1dac3b08125014a 0x2ac145814a814b) (w 0x2940b580e1023e 0x63c292804901ea 0x1dac3ab8007030a 0x1a6443b860d10c6)))) (q (q (q (w 0x183c202807f0802 0xe47878857152e 0xb3c106818311b2 0x281c025822711ae) (w 0x28f43988751147e 0x17ac32e40499192 0x86c071828b0f82 0x1c6c200804902ea)) (q (w 0x1d143b58185031e 0x215c54b860f10be 0x60c46c80391e1e 0x89c46b82cf041a) (w 0x21dc51f8a070096 0xfbc20540498e7a 0x8f40bb806700ff 0x45439e87cd0092))) (q (q (w 0x183c3b58185031e 0xe47878857152e 0xb3c106818311b2 0x281c025822711ae) (w 0x1fa024c877147e 0xc6c18f873f0f9a 0x5e4052806500ce 0x63c02480df1bf6)) (q (w 0x2a5c307876b000e 0x236401c8f0f10ae 0x235c167820d0306 0x21dc51f804b044e) (w 0x12650381851192 0x1fe028806302ed 0x1cfc1de81c30e6d 0x26c46687c10896))))))) (q (q (q (q (q (q (w 0x38c0708f4308de 0x5dc0ba8f6500ce 0xdc1ff8a33000e 0x2a5c307807f0092) (w 0x60c46c8f0f10ae 0x89c46b82cf041a 0xe43b58a3f0096 0x21dc5038185031e)) (q (w 0x138c3e0409b9192 0x60c46c846f0862 0x49c18d831f0e7e 0x5ac0328067014a) (w 0x281c0c2818f0ec2 0x10047ad4065806e 0x1d640d98765029e 0x236408a828b0512))) (q (q (w 0x114446640678306 0x2ac7a18071014b 0x5e407180e100ce 0xc01b809b00ca) (w 0x63c43b807f0092 0x1d5c00388c9030a 0x183c1ff860d0ed6 0xe47878857152e)) (q (w 0xb3c106818311b2 0x281c025822711ae 0x261c4664003947e 0x28fc0d688d308be) (w 0x60c46c8a07030a 0x22bc0d28e8c8093 0xffc02488770006 0x3c3c42b8a970c1e)))) (q (q (q (w 0xe40c188d9030a 0x89c46b820d059e 0xe51f8a070096 0x235437186c71ee9) (w 0xa243ba89e7108e 0x38401d87850366 0x2ba4094812b00c6 0x1c6c36a832316e2)) (q (w 0x60c46c8185031e 0x235c10682cf0072 0x28fc503804b044e 0x3dca003c0071192) (w 0x167c597843f081e 0x1a45db800711ba 0x234c46881ad10ee 0x15642ae854f0ab6))) (q (q (w 0x6143b080030a82 0x89c10e864b044a 0x60c51f8a070096 0xe7b488af0de6) (w 0x1e2cf86bf1a49 0x1b9436385dd11a9 0x1c46e8f750646 0x153c46988d1176e)) (q (w 0x1bfc1ff85410ab2 0x206c430860f1e1e 0x3da44578003109e 0xe40c188d90e36) (w 0x89c46b820d059e 0x232451f8a070096 0xc09688928007 0xdec1bc8c568007))))) (q (q (q (q (w 0x21dc003c3ab075e 0x3dc201cc18f032a 0x2f2a01dc6cb0d8a 0xa947af4049883a) (w 0x5441ac404b8542 0x2c0c30d406386fa 0x45446582271c3a 0x35c452281ba80cb)) (q (w 0x3a033c1151196 0x126c413406980ae 0x215c36f86e10cea 0x2a5c4c48aab1052) (w 0x2a042ee860d102e 0x236c46b86250e36 0x237c362803b11ba 0x93435b870f00ff))) (q (q (w 0x23640dd824b0446 0x235419581830652 0x45446586cf0d96 0x6e473b409b841a) (w 0x2ee42ff88cc81eb 0x1ae436386c911aa 0xee421a84390e22 0x28fc083864d076a)) (q (w 0x133208fc00311be 0x1f5c2ba84231366 0x371c42288d302b6 0x13b446686e51cce) (w 0x233c2ff85dd01f2 0x1a0436488d506ba 0x1a4435b85410d8e 0x3bcc08f870f17ee)))) (q (q (q (w 0x3abc0fc88dd04f6 0x2a2c07a8e1f036a 0x63c1d283a111be 0xc464810711b2) (w 0x1c7438d8a3f030a 0x224c18c81151196 0xdec0dd411f946e 0xd6c71e81258656)) (q (w 0x47c36283130136 0x100a04dc1151196 0x13b4769411f8e36 0x153c45741279126) (w 0x1c7438d898c825b 0x53e2ce85168297 0x19920b5c4590f81 0x13b468c41779d22))) (q (q (w 0x6561c281ba82f3 0x39c47138d150d71 0x21141828e248387 0x177454086e1023e) (w 0x1a4446c88c90e36 0xdfc73886ab11b6 0xa5477581bb020e 0x232c00188df1d3a)) (q (w 0x86e51f809b022a 0x158c5fb8cb30c99 0x2784239847d11a2 0x86c46a86cd119e) (w 0x1c6c191847111a6 0x21dc46c88c90e3a 0x236c34888dd0536 0x41c1bf8e710d56)))))) (q (q (q (q (q (w 0x3a7414a8eeb0376 0x89c04d800311be 0x86e51f81151196 0x86c44981ab1d19) (w 0x21dc08388d9030a 0xc46f8e9d0536 0x28fc04d81151196 0x8f629984248437)) (q (w 0x28fc7b98d6100bd 0x6140be823d0c42 0x2e14738835f0e22 0x3bac0dd837f020e) (w 0xc46f8e9d052a 0x28fc04d81151196 0x17a10dc21b00bf 0x86c3588e71044e))) (q (q (w 0x3a7477582950376 0xc08388df06fe 0x26c08a88cb147e 0x17e74882768007) (w 0x41e6e380811c41 0x9dc6e382971c41 0x1b14001421b84fa 0x153c5088594848f)) (q (w 0xe0c0ca428b8e3a 0x236c23e828b11be 0x234436588cf03a2 0x56c3688317115e) (w 0xd9409d80d102a2 0x237404d8da306c6 0x232c00182cb048e 0x2efc6d142cf822a)))) (q (q (q (w 0xc16165835a8607 0x236c145c47d0515 0x1b4446886cb119e 0xd941b1813b02b6) (w 0x22bc18188df060a 0x232c16582cf00c6 0x91c46e8003022a 0x4541be88ca80c7)) (q (w 0x60c1bd8650859f 0x3c0ed81d700ce 0x237c14588d102ba 0xd9412388dd0136) (w 0x1b2c46d8b030276 0x22bc00186d1119e 0x4544658363059e 0xe1477b406780c6))) (q (q (w 0x232c0338bbf0706 0xb12033c003022a 0x6ec14b8dc7004e 0xe0c1c28c1904fa) (w 0x18c08a88cb177e 0x1a6013806883af 0x1fc46b826117f5 0xdec46c86510bba)) (q (w 0x1a413e88c70306 0xc5c0eb88df0076 0x1b2c46a88db00ce 0xc04d86cf1606) (w 0xd94031824711ba 0x19e08a88cb06c6 0x74402f821b11b1 0xb0c03183851ebe))))) (q (q (q (q (w 0x45446580670006 0x41e031810683af 0x41c0078e231c55 0x19c161805f11b2) (w 0x233408a88cb0006 0x9da031c0631b8e 0x19c0318f5f049e 0x18e08a88cb0006)) (q (w 0x9fc46b86251591 0x29e413a89c511aa 0x237402f88d900c6 0x86446f82c3055a) (w 0x19c16688db03ae 0x91c08a88cb0006 0x17746da88d880bf 0x19dc41d88090b86))) (q (q (w 0x235403282551502 0x6f40e881dd1ebe 0x23740eb821900be 0xb3446d82ad048e) (w 0x454465800300ce 0x60c2db865080bf 0xa031c0030d9e 0x19dc54088d50d9e)) (q (w 0x189437f885710ce 0x86446c806311ae 0x2efc0c1837b11be 0xab416688db00be) (w 0x454465871b00ce 0x17e1b282470006 0x76446a85dd17f5 0xdec1bc88d90376)))) (q (q (q (w 0xc08a88cb0306 0x18e34981bd06ca 0xc08a8a8f1195 0x60c46c406580be) (w 0x91c46e85dd00cf 0x232c02f835a820f 0x128441341d7822a 0x389a10dc625182e)) (q (w 0x3a7413ac1c304a6 0x215c4c8821b11be 0x20ec4338745108a 0x235c5408677023e) (w 0x236c12388dd0136 0x232c001805f139e 0x75c1568065022a 0x75e083818311b2))) (q (q (w 0x26244c88f4d1da5 0xeac311865d105a 0x1c6c74e827f1c4e 0x273c12388dd0136) (w 0x454465800300be 0x41c0c188d900ca 0x1944129861a80cb 0x16dc04d83a9020f)) (q (w 0xc02f89cf0b76 0x75c0c181151196 0xa1c43b406580ca 0x86e04d83a883af) (w 0x194143c6cf11a9 0x1b3446740658006 0x8f458186208517 0xd7c348871102fa)))))))) (q (q (q (q (q (q (q (w 0x273c46d80650432 0x232c123800300be 0x3a7413a83ab022a 0x8641ad82c30136) (w 0x91c4e788db00ca 0x454465800300be 0x11f45ff405f8ca6 0x17e02f806680cb)) (q (w 0x83446c81c300fd 0x4544658227043a 0x1b3c46a86c500be 0x5e446840678006) (w 0x15044228ad30fae 0x237c01d88490dc6 0x199479a866680ff 0x232c38d807e859f))) (q (q (w 0x1b1446e84ed022a 0xffc29f407f8006 0xc1636580028607 0x5840188ab91e95) (w 0xd743678dc503ca 0x8c415580b10342 0xeac124826d03ee 0x26c08a88cb0752)) (q (w 0x60c46c805f0006 0x233466188d083cb 0x29f42ca83c10a9e 0x211442389771466) (w 0x233c1d78f4d1322 0x235c46a85b70da2 0x6ec03181f703b2 0xde445788df0432)))) (q (q (q (w 0xd94125837d06fe 0x6f412388dd03ca 0xc04d81151196 0x236c0c188d900be) (w 0x11dc6124063860a 0x132c37f83bf03b3 0x211c3eb8a33099a 0x1fc4c88325108a)) (q (w 0x3540808893024e 0x60c46c871d0e36 0x237436788d501e2 0x86446f86d1119e) (w 0x3c7203fc0030d8a 0x165446881e588e6 0x1f5c51981790996 0x49c4c88845108e))) (q (q (w 0x1fc00781051126 0x237c10c81bb03d2 0xd941aa837f06f2 0x60c46c805f0e3a) (w 0xc5c078830511b6 0x235408a88cb148a 0x233c36288dd0d9e 0xc04d80630da2)) (q (w 0x23642298f4a80ff 0x1a4007802f0306 0x1fc1ae83ab01a2 0x4544658063062e) (w 0x8d2031c0030136 0x26c7af821d18fa 0xc031805f06ae 0x19a034c1151196))))) (q (q (q (q (w 0xd4416182cd0306 0x232c001806300be 0xd4410d4067822a 0x17c08a88cb00c6) (w 0x2344660899080ff 0x389c20b88df0432 0x39d42318617119a 0x11c446981a5115e)) (q (w 0x235446e88cf1e9a 0x1b3c36286d10756 0x8c403f804b10ee 0x3c03481b500ce) (w 0xb0c165835111b6 0x232c38e8063059a 0x17c001809b022a 0x292001c18311b2))) (q (q (w 0x1840c188d908c6 0x18e02f800300b2 0x17c00180591e89 0x232c7a180068007) (w 0x60c46c809b022a 0x233202fc06310ee 0x1652001c05f0006 0x170a02fc721172a)) (q (w 0x1652031ca810bba 0x1992033c59b13f2 0x17d43334069854e 0x368204dc2a700ff) (w 0xcdc44940a5852a 0xdf445781930072 0xe61bd83790376 0x2332093c15b1831)))) (q (q (q (w 0x139c4cc421b8782 0x188c42c4247919e 0x6c1b280030cca 0xdfc46f85590e4a) (w 0x6ec153837d115e 0xb36469837b06f2 0xc378869117f1 0x1c940018998860b)) (q (w 0x233c2748c4a8627 0xc141018e870d86 0x1c9419c831309c2 0x236c3648246860b) (w 0xe418288dd00be 0xde40dd83650006 0x1564392801b06f6 0x22bc1bf88df11a6))) (q (q (w 0xe616688d906fa 0xebc2d082010191 0x13ac36f40c98356 0x91e3908c251aba) (w 0xb3619b81ab075d 0xc1635d859d0de1 0xc8c27680f91005 0xfbe15c830a8627)) (q (w 0x368a200c38306b9 0x72447a4403843a 0x16ac032441b9246 0x85c40a89da80cb) (w 0xa8c19a442b822a 0x10c67568ce50752 0x24444868f251215 0x250221fc913122e)))))) (q (q (q (q (q (w 0x101449f44598b56 0x190c0dd446f9242 0x128621883390666 0x1ba4250839f0cc5) (w 0xc221cfc4310dda 0x16ac0e48ec50f4e 0x1c3a218c2b9073a 0x85c47f44a186fe)) (q (w 0x13e44cc44a791e6 0x6c4a988a90e52 0x13ae08a8dda89c7 0x24014823304f1) (w 0x13de0a288ae89e3 0x79a28bc58d1199 0xe2c1d5452589e2 0x188c1ff860e8a6b))) (q (q (w 0x177e6ec871e8bab 0x178648281c912bd 0x17ae08a872310d9 0x2e822ffc319074d) (w 0x834132464b822a 0xade15b830e8d07 0x256235ec47d1ba9 0x9a44ed88ff0392)) (q (w 0x1d5e3128ec48e6f 0x14623b3c29b0759 0xa841d644b18962 0x1e0e31b8c908eeb) (w 0x9ea3c3cd230a55 0x15443c247a783a6 0x15542a887c09007 0x206e20e8620902b)))) (q (q (q (w 0x73a401c5551005 0x73e1328267002e 0x20b6190831d0e7d 0x1bfa41dc151001d) (w 0x73a424c65d0db2 0x2b4a0e7c74d0ef2 0x21c54d4779891e 0x21660388be2909f)) (q (w 0x360a42fc8190c19 0x26fc0074861882e 0x26ce4f181b2931b 0x264a4e7c87f1261) (w 0x1d6431949e3822a 0x27e630b84508c67 0x281e312885f0bd5 0x168a508cd370e3d))) (q (q (w 0x2afc37f4a37833e 0x367c3334a3d8c1a 0x29e613b82790052 0x2a1e0b2841714e9) (w 0x1692544c62317b5 0x18242954a8f9b2e 0xe340dd46098e06 0xebc1c68a3a9573)) (q (w 0x28ee0ce8d93075a 0x3bfa55fc56518e9 0x364c5214ac98356 0x15846664a3b9476) (w 0x1fbc7874ad58772 0x2bee773899895d3 0x314a5d0c5f30ccd 0xba40dd4bbf8536))))) (q (q (q (q (w 0xbac1748a4e9797 0x2fee2fa8e5897d3 0x19925ffc3fb0ccd 0x8c0bf4c4b8e16) (w 0xbc417b8133025e 0xbde0148d9e82ff 0xeea629cee7132d 0x15246a74c7d9e66)) (q (w 0x127624e86a4991b 0x29d2352c1bd0611 0x199a648c01b0ac6 0x6c6294cc18bee) (w 0xd608a803498a7 0x192a666c6a70e21 0xdac3a64cf78572 0x34561988bb486d7))) (q (q (w 0x3a4a691c2f50e21 0xea2692c2071cb2 0x1c9c6564d319a46 0x25f64be8cce9a6f) (w 0x10e41dd4d4d882e 0xc226b0c6651526 0x170a6b1c321037e 0x2cbc2d24d978b62)) (q (w 0x37662b08b809bab 0xccc1d54ddb8b46 0x1c026fdc1bb1bc7 0x85c3ad4e1d8a8e) (w 0x16c42e34e21822a 0x37522d8c8010032 0x3752711c5a30ac2 0x16b22bbc5a30aee)))) (q (q (q (w 0x19ea6eac74d0eee 0x21042d68677093a 0x12763a6873f0eee 0x1c42420c70b0751) (w 0x1aa43884e259462 0x38e634b873e9c53 0x14c272cc4af1ac1 0x2fc2298c68f01b2)) (q (w 0xeac68a83ad066e 0x15e42d14e638356 0x39de0d68d2c9ceb 0x6ea0e7c217039d) (w 0x191464c4e8d8bf2 0xd1a64cc6650cce 0x16ac5034ea9842e 0x3ab6178870e940f))) (q (q (w 0x3ab2692c2991a49 0x16ac33d4ead85ea 0x3bcc11982769d7b 0x1c4277ac1d11d97) (w 0x3c8277bc3650a82 0x209431a4f0b8162 0x3c763588e70904b 0x16ac5c887410c21)) (q (w 0x2f5c6b085a49e4b 0x17ec1dd4d618b46 0x13fe20284fe9e6b 0x167a7a6cc89142d) (w 0x3da65b08f65961e 0x1fba42cc8590c1d 0x6a42d14f6b8352 0x85c6e489da8353))))))) (q (q (q (q (q (q (w 0x6dc0bf83169b93 0x33943ba417f85d6 0x1a4c4624f6d8376 0x139c7a94f719182) (w 0x3dce23e87c69ea7 0x31b2160c7970581 0x11c44b74797844a 0x3d4e7a9859a98db)) (q (w 0x9ea7bac24d06bd 0x9ec4634f77811a 0x30606082c09efb 0x1e22160c4e10269) (w 0x93c74f4f7f8782 0x23413e4e9f84aa 0x3e0e6a38a4e9f03 0x22327c2cd351601))) (q (q (w 0x3d4e7a9859b09ce 0x3cae79685591e55 0xfec0214f2d9ea6 0x3e161618f849ea7) (w 0x2fe27c3c72312a1 0xa4413c4bf98a8e 0x3e2607c88928523 0x9ea708c2231c21)) (q (w 0x1c4a7c5c29703a2 0x8c46d14f8d8c82 0xd6a7c7c2d3001a 0xe147ba4bdf97be) (w 0x3d1e1c28f469eeb 0x14f403086170461 0xd7438986851eea 0x15bc1c381590e22)))) (q (q (q (w 0x185c6284e9b9d36 0x3d7c5ef4c5180c2 0x25bc2a389449eeb 0x223c2a388809f23) (w 0x3b1e76388de9f27 0x1f027cac05702c1 0x14aa2a9c5570aa6 0x15145c88a57084e)) (q (w 0x240058160884f 0x155e17781ba8a8b 0x3e5e0738393030d 0x365a541ca8312cd) (w 0xe547344d978eee 0x3d240dd43958c7e 0x2b86570830e9f33 0xd723eac1c90fa9))) (q (q (w 0x18944934f9b8592 0x11f433d4f9d924a 0x52439d4f9f8572 0x3641ae4fa1828e) (w 0x14f6239853c9f47 0x1c6c33d8aad069d 0x3e9612481ba955b 0x72478f4fa78406)) (q (w 0xdfc68081c29f53 0x249463c89589a03 0x3eae1c78f5498f3 0x25a44b1839f12cd) (w 0x258c65689669f5b 0xe2c7384faf92b2 0x75c46c4fb18372 0x1cac392896e83af))))) (q (q (q (q (w 0x24244ed89249f67 0x245410b89629f6b 0x3ee61c58d909f6f 0x3eee0db81b90555) (w 0x21da7dec1a718b5 0x85c4ca4dab9b56 0x3efe1bd8774932b 0x33aa7e0c2a71a1d)) (q (w 0x32d41d54fc3855a 0x3f1e15183a89f8b 0xeac15082a51e7d 0x38c446c4fc9875a) (w 0x224c0c988ae9c63 0x3f3631b8d0a9f97 0xeac1d482a9035d 0x3f461518f489f9f))) (q (q (w 0x226e44d84f91255 0x21ca7e9cf4311b1 0x226c230888d09f2 0x13e44ba48738b36) (w 0x1564461489b915a 0x22cc2ac892c9fab 0x25bc2ac88be9faf 0x3e4c2388f909fb3)) (q (w 0x3f567ea89749f23 0x251a7c2cf8510ed 0x356446e494796d2 0xa940d08e869ab3) (w 0x3f760d083ae9fb7 0x224a57dc82f15f5 0x3f7e43b8197832e 0x24a27f0c32b1401)))) (q (q (q (w 0x2474459891f1ca6 0x24ec76a8700923b 0x105c6674929927a 0x19841b689c89fc7) (w 0x272636f85db1086 0x3f963658b6911b5 0x6845aa4fe78006 0x3fa62388f9296ab)) (q (w 0x3e4a7f5c1a11891 0xe4467849cd939a 0x2624252851a99e3 0x17744d6846b085a) (w 0x3eaa252c99910d6 0x18dc318451b8372 0x1b3c28d85b71f57 0xeac78582aa9fdb))) (q (q (w 0x32740dd83291e72 0x70a64ec37f0d8a 0x3c2e1bf8f5f1ae2 0x30c41d5817d1f9d) (w 0xd740dd83291ae2 0xdfc1cf851b1ebe 0x14fc3468c109f9f 0x159c69f468d8a76)) (q (w 0x5642b78ec306ba 0xea415281ae9a7f 0x6d40db83970756 0x114a761c2a51fba) (w 0x6845f34fef8106 0x3fc620c89b497cf 0x24dc4998ed51359 0x25aa7f9c93b1dce)))))) (q (q (q (q (q (w 0x3f5a7fac96f16d2 0x32ea7ebc59b08be 0x265c3728f710ab2 0x22ea372c86b1312) (w 0x25a245dcf711322 0x3fd27b8c91b042e 0x1b962cd8fd50dca 0x259c5418a0712d9)) (q (w 0x24644ba897112be 0x3f545f3888c940f 0x3fde495899908c2 0x32e2161c2c31ae1) (w 0x25b2025cf5f0096 0x222c4c84cb99fea 0x268644689a11112 0x23042ac8f3d0b35))) (q (q (w 0x3f1a460c97312ca 0xa8c3344d71871e 0x3aca7e3c6431e7b 0x39c2759cfcf0656) (w 0xe3c6694d439a86 0xe3c31f86b719a7 0x395e72b890c8d6f 0x3174624832b1969)) (q (w 0xeac7618cb49f9f 0x199421a8bac9d87 0xc9410c89c89ff3 0x215c3658fe711b6) (w 0x264c2aa8551108a 0xc36788d51332 0x237427c88cb11be 0x3f3c43b45558d8a)))) (q (q (q (w 0x15540c78fcb032e 0xdb40d945558226 0x215c4018c250dfe 0xc9c192846b0aa2) (w 0x8645b489991326 0x272646e84f911be 0x3a5440182810365 0x1bd42358829064e)) (q (w 0x26644c989ab0d3e 0x1b1c46a85dd135a 0x237c00189c911b6 0x1a7e46c88dd09f2) (w 0x21dc7618be71e81 0x1a7c0c78fcb032e 0x44c2c986c50aaa 0x2e3c7e541979196))) (q (q (w 0x1d0c0dd4555831e 0x3b1431180691ae2 0x96c7f688d71502 0x3a5234fc8d51196) (w 0x1e140d982810b12 0x1a4434a8697064e 0x17744d6846b1356 0x1504216869f11b2)) (q (w 0x20a427c81971332 0x236c5c887411326 0x1b3c46a80030d96 0x44c2aa86c511ba) (w 0x32dc46c442d832e 0x6ec2ee8691071e 0xca419589ab132e 0x1b3c46a842d0632))))) (q (q (q (q (w 0x65c36288dd09f2 0x3c347e541978006 0x6847c2442d831e 0x5641d583a906ba) (w 0x23442ac88af0072 0x15562c987b51332 0x1552401c2191359 0x44c0018efb085a)) (q (w 0x3f92216c8df032e 0xc6419788dd09f2 0x10b600188df085a 0x327c43b825318ad) (w 0x26642a0847117ee 0xdfc1d5818f1d3a 0x164c3658eb311b2 0x58464e8e149393))) (q (q (w 0x33ac1ae822b1b8a 0xa84152804b1e16 0x2724238887719e2 0x23641bf8e9d0006) (w 0x65c21686cb1d66 0x1b3c12d85930226 0x2b9c46c404b9df6 0x1b3c46a86cb1d66)) (q (w 0xc6419788dd09f2 0x44c0cb842d0096 0x12e001859304b6 0xaaa089cd931571) (w 0x33e4701419784a6 0x834116805904ce 0xebc1c6827f020e 0x96c001819d16fe)))) (q (q (q (w 0x22243128e94885b 0x37f2443c88f110e 0x27264b589631ec2 0x37d255cc6251cc9) (w 0x25844ae89590d26 0xa944d2495d92b6 0x2dfc1d78cb51a6a 0x12c449819d1b26)) (q (w 0xdbc01d870098af 0x215c62b88af0ab2 0xc46588df1326 0x164c3688c5298af) (w 0x22a434983190006 0xcb445588ad0d96 0x315e62b832f0096 0x224a605c2a31815))) (q (q (w 0xe4461c8c9d8096 0x33e46674c3998ae 0x117c4914df5882e 0x39960d3888c9c2b) (w 0x3bec4cc85410d3d 0x1b145c88741065a 0x315c64e86cf0d96 0x21dc6d58b010006)) (q (w 0x30e464e832d18b2 0x3f5c704469f98ae 0x2e5a580c9930fe6 0x221c4424c398c4a) (w 0x26842388fd898af 0x32764c988451332 0x164c64e84e7139d 0x6741d349cf8daa))))))))) (q (q (q (q (q (q (q (q (w 0x14cc30c4c9d86fa 0xb0c61881610c6e 0xd740dd8dc500ba 0xdfc6ee8f5f19d6) (w 0x1b2c7ab8e269d67 0xc77d85549d87 0x1a7c0258893065a 0xcb45cd8dab11be)) (q (w 0x155634f804b1126 0x3bee19681a7000d 0x1b3c15385b71d65 0x2e6c4d28f0b9d3a) (w 0xcb43658efb0aaa 0x96c025869f1126 0x15560da89b88097 0x1a7e44d85591ca9))) (q (q (w 0x26e645384e9126d 0x21f2636cc6d111d 0x1a4c4d64e5588a6 0x22c434984b29df7) (w 0x226448d89171232 0xe3453644b3822a 0x45472884b294db 0x39462198ece8967)) (q (w 0xd22084c2570211 0x4541a54257822a 0xd2e08a834e8693 0x1f2a1a3c115068d) (w 0x4544ed434f822a 0x3d617880f48f97 0x146a4edc5851919 0x6e435b451b873e)))) (q (q (q (w 0xb5601482d48d6f 0x32226bc0d309ad 0x1c943d740c9866e 0x32363938e948f5f) (w 0x3d526e4c1151b91 0x35c6e24e958372 0x1e1e08a87869b8b 0x5fa0cdc19b151d)) (q (w 0xe74514417f85e2 0x2a3e08a8ba29453 0x2fe239bc1150e6d 0x4545084ba38e4a) (w 0x1f6e2c287da9423 0x34fa570c39d15c1 0x8f41af4387870e 0x2fe608a8c08847b))) (q (q (w 0xafa2c3c5871e59 0x4541f742bf822a 0x30261ce8d6287df 0x3afa69fc7251c39) (w 0x454754458d8b1a 0x38761948f669ac7 0x2e8a2c5c58b1079 0x2a440dd45858b0a)) (q (w 0x2e8e71d81ba907b 0x249c4918b091321 0x25b44e4895a9613 0x268623889a09393) (w 0x125425583b91909 0x3d8459a4c859cc2 0x2cd6453896d126e 0xb0c71382531a01))))) (q (q (q (q (w 0x152443a4d0186fe 0x26644e884711102 0x220612681ba90eb 0x251449b8e53117d) (w 0x5146b649d192d6 0x1f8c43382be9adb 0x395c0a587f30fae 0x245c48c8899121a)) (q (w 0x454489890b1222 0x3c520a5c5931dce 0xafe51887111906 0x3ce23f1c1bd062d) (w 0x8c2729c38b1f76 0xa947714e578492 0x14d619485349d53 0x1bfa75fc625129d))) (q (q (w 0x28cc2ad86df1aba 0x2e4402f83251312 0x4541b78b6910d6 0x11bc3e74d5d8d26) (w 0x210a237c921127e 0x18ac31684770566 0x16ac7628ca10cee 0x2aac43688190d26)) (q (w 0x12c46947cf90d6 0x23642ee82869087 0x264c10c88450dbe 0x3b3e46d88dd0006) (w 0x233c771c4ed1125 0x3b3e46e8ecf1e1b 0xb0c796cd350ccd 0x96c46b87cf1196)))) (q (q (q (w 0x3d5646f85db0006 0xf044688b5f1199 0x3d9e2668d19077a 0x2e5a055ca410155) (w 0x3c8431188d10a9e 0x2ac0388e030cc2 0x3cc07b811b1bf2 0x1b3c46a8f551ece)) (q (w 0x237c4578877064a 0x21ac51187551126 0x211436f81f30bb6 0x86400189971326) (w 0x233c77188db1d9e 0x6b40d588dd0157 0x46e0c78843034a 0x46a192c15917b1))) (q (q (w 0x86c46a411b8d96 0x1d5627688ac8437 0x34045b08adf1d39 0x19cc3084adf86fe) (w 0x2b7c4658217151e 0x14e429b813b07fe 0x132c46884730ac6 0x12c469825b1a32)) (q (w 0x1f7c4c9884511ba 0x235c436881910de 0x234256fc00311b6 0x19dc23e869116c2) (w 0x83467582ad0cf6 0xa1a680c37f0c1a 0x389c3118d011502 0x236c12d837f0586)))))) (q (q (q (q (q (w 0x19940eb4d0191ae 0xefc1a64ee384fe 0x102c23e810f1942 0x1dc039873d0f9a) (w 0x188c2148ee304ce 0x21dc5408f251d8a 0x1f7c467889309da 0x206438f879110de)) (q (w 0x85c00188db10da 0x3404465828711ae 0x2aac4368819035a 0x3dc079800310d6) (w 0x46c46e84ed15be 0x12c46981ab1126 0x26bc46640f3919e 0x23441e084730ac6))) (q (q (w 0x3de68c84cd0996 0x236471386231919 0x237412d8e5303ae 0xca45d1428786fe) (w 0xa1a1a6cf0b0656 0x1b3c46a834d10ca 0x6b40d2800304b6 0x18c2143c04b11a6)) (q (w 0x2c0c46a8c8d0c46 0x23644c988290d9e 0x1adc1438fed03ae 0x46c001825b01e6) (w 0x237402588d3035a 0x158c7b440f38d96 0xa1e161837f0237 0x16ac30682610b85)))) (q (q (q (w 0x3ce36280f284c3 0x158c56a8de717ed 0x2a5c1308992869b 0x1894646882912ee) (w 0x102e1948e6e84c3 0xd62130c5dd04c1 0x14623e6c13b055a 0x24d2432c5a517ae)) (q (w 0x24f4499893704c2 0x169e2d38b6884c3 0x4546a48ed11215 0x153c02f4adf80be) (w 0x340608a87f09747 0x32d445a81151745 0x24f449d890b125e 0x514462492f86ca))) (q (q (w 0x11f46808d4e9747 0x34064a48f631232 0x25d26a4c7ef00bd 0x2192680c8c31a02) (w 0x379e2d2866907ee 0x379a2d3c5a715bd 0x2da465d4adf84aa 0x20bc02f4cbb9356)) (q (w 0x379e4aa895312ae 0x23740018d4911bd 0xd941be8de711b6 0xc0798ecf187a) (w 0x2f545b44c3d8096 0x1f3c48a4de791be 0x13844c886df12c6 0x17c34985410b42))))) (q (q (q (q (w 0x169a3e7c95d11be 0x9822d3c8df0632 0xe5c2168a070f9e 0x96c3678fbb0b6e) (w 0x287c4c98857108a 0x93c469827f10da 0xcb41d58365075e 0xc61e8ecf01e6)) (q (w 0x15045b342618096 0x353a3e7c05f085b 0x246c46281a90a82 0x17a3e7c47d0f9e) (w 0xd943e7894b1ed6 0x23166c981ba8f9f 0xc5c88a570f9e 0x1f3c0cd8d008f9f))) (q (q (w 0x234c1308ea9125e 0xcb41d583af049e 0x12c61e8ecf01e6 0x376c064419b91b6) (w 0xde41bd81bb04c3 0x210c767832d0756 0x35aa3e7c19b01e6 0x1b3c4a6492f86fa)) (q (w 0x25447738693135a 0xc025895512ae 0xeac18c8de6940f 0xe5a61ec8dd0006) (w 0xebc1278fbb1e22 0x281c61e819b04b6 0xd942d380f30f9e 0x281c00188dd187a)))) (q (q (q (w 0x35222d3c0f30f9e 0x3f2446f83650006 0x237407985a7140e 0x98415545a791b6) (w 0xcb41d583af049e 0x6a42b08efe84c3 0x66c12d884304c2 0x18c20cdc0f30b4e)) (q (w 0x39e2130c1b51606 0x169e7f08c2b1e7e 0xeac1d682a31e7d 0x64405547cf9fc2) (w 0x224c43b8cb5115e 0xaa40cd80f31fc2 0x66c3e788dd0336 0x2b7c70c40ab81e6))) (q (q (w 0x1f3c0558b43075e 0x66c079804b11a6 0x237c6a488da8157 0xeac1b2804b11a6) (w 0x3cc00180ab065a 0x702055c6c511ba 0x177c15e82b300e6 0x85c71087cb0c52)) (q (w 0x32343118261129e 0x220c4a68829143e 0x3aa4367899310da 0x254448781bb022a) (w 0x12c12d895512a6 0xebc13f83ab06ca 0x19346938c408337 0xaf638585a28383))))))) (q (q (q (q (q (q (w 0x250a0e0c1c10b49 0x2f5421f87cb18f2 0x7040018e031f6a 0x287c46782bd04c2) (w 0x1b3c435886d1446 0x236c0018b5104b6 0xe3c0cd827f143a 0xdfc29a83af1d52)) (q (w 0x70605580f30756 0x66c0e08a130191 0x14d41d5837f071e 0xeac67280f30156) (w 0x33aa0cdc0f30156 0x9d431f88811ebe 0x17740e741c19c4e 0x253c34b8a1f0bd2))) (q (q (w 0x1adc629886d1356 0x6ec7738115046e 0x25544a98951121e 0x6ec35b8d42839f) (w 0x73c2d185710d72 0xcb41d6827f0382 0x12c0cd83190656 0x3cc055853505fa)) (q (w 0x2ac0cd832b19ca 0x3f8453781ba8097 0x3cc05585350096 0x1894646404b8d8a) (w 0x3b6c4bf89aa8157 0x66e12a865081e7 0x70649a84ed1149 0x2642025c6cb0095)))) (q (q (q (w 0x231a0e7cc8d1316 0x11bc4a64237852a 0x9864988953129e 0x3bcc13b80390465) (w 0xea40da88c703a2 0xaf6195804b046e 0x189421fcadd1321 0x23c447388950d26)) (q (w 0x23b447588ef11d2 0x18942d58a3c88df 0x24e449b89351266 0x224a34bced5127a) (w 0x288c46888db02f2 0x3c3a3e7c00310d6 0x25ac4b28625167a 0xc792484392e6))) (q (q (w 0xffc42188d511ae 0x1f3c569853f0a82 0x14e47b146978d2e 0x2a5c42b8f0f0a82) (w 0x257c31285ab0c1a 0x25c44ba896d12ce 0x390c08580d50d2e 0xd441aa831701e2)) (q (w 0x11bc0e88277041a 0xaf416681a5072e 0x1b3c11b83a906ca 0x6d40db804b05fa) (w 0x12c11b42bd8656 0x1a5e08a88ca88df 0x234c46f85470fb5 0x1d6a3e7c8db11a2))))) (q (q (q (q (w 0x3c44658317055a 0xd9434b8ff30f9e 0x6840488cc31dce 0x89c1cb82d5033a) (w 0x9ec13b8ef3041a 0x6dc0c788c703a2 0x16dc19583a9036a 0x1f3e0e88a4a8eb7)) (q (w 0x1d6c0d28397118e 0xaf40da81b70096 0x1b3c195846f0752 0x4540a5890e857b) (w 0x11be2288ac28297 0x25444a78857182d 0x273c4c9895712a6 0x63c41789cb0006))) (q (q (w 0xbc72a475b8536 0xc5c1ae80d10216 0x3d7c1ad826d04de 0x189434981ce805f) (w 0x25444a7894d112b 0xbc473c95712a6 0x2732017c27f1dce 0x4544cc8c6d0f6a)) (q (w 0x9fc473802f1c9e 0x1d6c0ce89cb1dce 0x63c14783a50536 0x247422f89d0805f) (w 0xd6409d82611332 0x204042800f0596 0x87418880710112 0x3fd2040c82f031e)))) (q (q (q (w 0x2040a584e31976 0x3b9c18c818f05fa 0x6bc0dd88dd105e 0x11c47b04081865a) (w 0x52e7c88e671116 0x1a4c23e85ab06e9 0x25444a7894d127e 0x9864ab893112a6)) (q (w 0x52c63687b5128d 0x2040d088dd04c2 0xea418c832d1dce 0xaf40c7802f1e72) (w 0xd72017c04b118e 0x45472781591ebe 0x21144d088d88103 0x239c0d780811326))) (q (q (w 0xa6c147827f1dce 0x52e082800e8103 0xd7418b822502b6 0x6ec7af8e1d1522) (w 0xa6c72783a9051e 0x139c43f42618752 0x2394082831686eb 0xd741ad8e1d02b6)) (q (w 0x9840dd890f1ebe 0x98646383a9051e 0x253c4a688290155 0x273c4c9895712a2) (w 0x2045bf8261022a 0x9fc01782bd031e 0x12c46383a90536 0x231c1d4829b1396)))))) (q (q (q (q (q (w 0x38b41af40818096 0x2ae08a8e4f02b2 0x264c7fa88451341 0x3b9c18c81af0156) (w 0x100c74783108157 0x12cc19481bb043a 0x1b92130c32d0632 0x68413089930fe6)) (q (w 0xca418c818f0156 0x2ae1968ee7074a 0x243c156821d06b5 0x25fc2d58115023e) (w 0x253c4a6869316d2 0x6ec4ab895312a2 0x3b9c19483190156 0x2140d740ab865a))) (q (q (w 0xd7c0ae8159001e 0x47e10e84030622 0x21147ea81a11341 0x246408a89e31332) (w 0x25544b681bb023e 0xe941968ee70156 0x63c01780810652 0x1b3c02588c7057a)) (q (w 0x206113883c805f 0x2512055c1151c99 0x31b442285471342 0x3b9c0c789931332) (w 0x254477d894c823f 0x2ac08f895712a6 0x38d445c42619dce 0x24c44a9893f121e)))) (q (q (q (w 0x2dfc188c9cf12ae 0x9860c780ab04c2 0x984201ccc31585 0xa6c04089cb0b6e) (w 0x393a130c3a9051e 0x243a271c1151516 0x12ca372c1bb1c76 0x138c0d081bb1c76)) (q (w 0xca418c81150dca 0x21f2271c32d074a 0x47e2db811f1986 0x1b964ab8b6912a5) (w 0x68457d8cc31601 0x63c27186e5023e 0xcb477383190b6e 0x231c01782bd04c2))) (q (q (w 0x1ed452a411f8096 0x25d40dd81151fee 0x2a2c08f891912aa 0xca41d2832d1dce) (w 0xaf40c785b704c2 0x1b3c017804b118e 0x5840688316805f 0xd741368225023f)) (q (w 0x26ec646426186b6 0x22b4271c5ab0c4a 0x24ca372c8a31152 0x13b449e893909c6) (w 0x13b445344e38dca 0x200c46c46e5926e 0x290a3adc8d511b6 0x9fc271820d1522))))) (q (q (q (q (w 0x138e3ad81c10dca 0x1b964d58cbb1631 0x1d6e49984ed1145 0x200e46f869311b5) (w 0x13b445486931159 0x1d6c2ee86e11daa 0xc6441ecb350dca 0x264c42284e30752)) (q (w 0xbc0d588c70006 0x2252271c8dd0096 0x245c48a891109da 0x244c44c890b1236) (w 0x323431288de90ff 0x25841b7895c912b 0x225455c89689147 0x22ec4518c8d135a))) (q (q (w 0x1d5449e4895822a 0x7043ad8c8d0c4a 0x211442b88d9112a 0x21fc08a89931052) (w 0x264c422883c8383 0x9fc1d483190d2e 0x69427188dd0382 0x2a2a0e0c02f0356)) (q (w 0x138e4638081051e 0x236446a88031359 0x266c4564755822a 0x24a23adc8911152) (w 0x13b449e88b506de 0x215c2cf85410eb6 0x1d6e27081151326 0x1d5646e88cb0eaa)))) (q (q (q (w 0xaf402581c109c6 0x1b3c01781ab034a 0x139c3128c8e805f 0x246c48a890f1162) (w 0x70608a89131216 0x26b410c88c112a5 0x138c704895089c7 0x264c42b895d1dce)) (q (w 0x209c37044e38382 0x18942ad89ad107b 0x253c4bf805f0d26 0x255c4a989511172) (w 0x257427181a7139e 0x264c414884510ae 0x351c65a818f0382 0x399476e41c186ca))) (q (q (w 0x215c4c98c8f08e2 0x63c7ea88c30e06 0x189465a897512aa 0x24ec4ba896d12ce) (w 0x31820e0c3650382 0x243c45884e70d26 0x351c485891b122e 0x1942271c365022a)) (q (w 0x228243fc37b044e 0x237c5c989531aba 0x23644c988451176 0x22460c78ee71196) (w 0x22440d384030621 0x32d42db818f09c6 0x117c661892a8623 0x25b449d89711a02)))))))) (q (q (q (q (q (q (w 0x21fc1888955196a 0x231c36785b70382 0x70601782bd0096 0x18947688693087d) (w 0x246c48b89151222 0x1d52188c9131216 0x6ac36784039a8e 0xaf401781c1034a)) (q (w 0x7067ab81ba805f 0xaf608a84b3121d 0x3ce40dd821d0ebd 0x10fe14e89b7149e) (w 0x82c04887bd0895 0x17ec1a883171c86 0x2a3433382771de6 0x351c36787cf03a2))) (q (q (w 0xa740d6843f0742 0x6ec18a8a7a887f 0x26dc5278f390967 0xbc02588c7053a) (w 0x112c6f9866689c7 0x215c40186fe8eab 0x60c46e88df1326 0x138c1b286650c46)) (q (w 0x12c01788c7053a 0x351c63283aa805f 0x4941d74183852a 0x231c0c18b43075a) (w 0x234a092c04b005e 0x234a0c1c0ab139e 0x60c4e544e39b56 0x60e14d86cf09c6)))) (q (q (q (w 0x25d44b38fd51639 0x32e442b86e512aa 0xd942db861b1326 0x3b9c15e824b04aa) (w 0xaf40ee8276857b 0xe5c18c832d0496 0x60c5a183ad075e 0x319462a83aa8307)) (q (w 0x77614782950306 0xeb41d7838d1c31 0x4940c181dd1686 0x60e017804b118e) (w 0x100a0eec04b118d 0x1b3c63283ab052a 0xbc0c1804b118e 0x1d6c7688928857b))) (q (q (w 0x2e5427085a10a82 0xeac65a82bc8807 0x12c463829518ca 0x15743dc42bd805e) (w 0x11dc24083c7077e 0x28cc26584cd0b2a 0x264442288470fae 0x22c40078693008e)) (q (w 0x242c48d8917122a 0x33242888cf2808f 0x118c58485a30b4a 0x26b44c9888b108a) (w 0x2354023811511b2 0x40408285a509c2 0xa6c1cb817f01e2 0xcb41d58365051e))))) (q (q (q (q (w 0x1b3c14a81830226 0xeac0258125118e 0x237401782bd065a 0x45430d8310808f) (w 0x1b9465c41058b6e 0x92c08284030227 0x4161cb836504aa 0x215c30d8ae912cd)) (q (w 0x25b448c81151326 0xe34125810512ea 0x60c2db8e1904aa 0xeb41b28b43024a) (w 0x11c1d7832d0632 0x6ea023c6cf005e 0x3f84463829d1686 0xa8c76c83ac820b))) (q (q (w 0xbc0238105024b 0x28b2017c6cb0096 0x3b641674047871a 0x12e14e8a4f14a6) (w 0xeca082c1fd1d95 0x235200ec5c3003a 0x1692031c8d900c6 0x694706417f834a)) (q (w 0x156c37e41838342 0x11a47ad42bd8d3a 0x309441343118366 0xefe2a7899a8767) (w 0x16942d182a91cb1 0x6dc19585548807 0xbe368802e88d3 0x3aca0eec6d103b9)))) (q (q (q (w 0xb0c1948d1b02fa 0x6ec7af85350802 0xdfc4db85b71d2a 0x249c2c7894488ef) (w 0x3d422aac93712c6 0x15544b5455b839e 0x60c4ad45558ab6 0x1c4c31187bb0aaa)) (q (w 0x3b9c0d7838702fa 0x1a4414d827f0216 0x52c068837f1a86 0xc5c0688a91044a) (w 0x9d420083a51c3a 0x77414a828f1ebe 0x1c4a0a5c02f06fe 0xd342b18c871966))) (q (q (w 0x20dc0a581a504c2 0x3874359831701a2 0x9d46a18f5f0802 0xdfc1d2828f052a) (w 0x389a0a5c02f03ba 0x3a7479c832b0382 0x52e017837f0296 0x1adc04082950f9d)) (q (w 0xeb420582748103 0x2041bf86d10296 0x3cea040c02f03ba 0x52e4db829d1c8e) (w 0x7740a586cb0101 0x235a040c02f06fe 0x25fc78f418393ba 0x25444a9894d129e)))))) (q (q (q (q (w 0x22bc0c888768383 0x32c464642619126 0xd1a1a6c27f0746 0x102e1b28387841a) (w 0x1a5a2aac2951de9 0x18a4188455b8102 0x323419386950623 0x22840798883135a)) (q (w 0x254c4a68955129e 0x3b9c43687451346 0xe441d4827f11b2 0x15540dd82d9035e) (w 0x7742ad802f1dd6 0xa6c1d440f38102 0x6ec079838b064f 0x7740178eeb0aaa))) (q (q (w 0x28943cc40f38102 0x166c43a887d0a82 0xc422c7c86f0ff2 0x2b9c646869503da) (w 0x25344368745135a 0x704441895112aa 0x9fc2c78953129e 0x6ec16c838b0752)) (q (w 0x3bac2aa886b100e 0x70604081dd005e 0xc46469837511b9 0x3cc0d3819d0382) (w 0x350a079c55b031e 0x26244c886910746 0x155467283a910d6 0x3c3446a88d91dd6)))) (q (q (w 0xbc07981ab11ba 0x3ce040855b03ba 0x236446e8ae711a9 0xcb446e8f0d0383) (w 0x3ce2ad80f30632 0xe2c0448f8b0375 0xa6c22f83a91212 0x4540558915121e)) (w 0x65b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,63),(3,102816686538897),(13,1835103),(14,59485062437019035034756677438475403335),(15,130868802688602808906743815),(23,1135043457821179998),(26,11585073225236054728730),(28,15033934011),(29,16912932981),(35,96218878574749),(36,1058466323049701515),(37,5111781311226121239389142361956508),(47,37783396492988639789695036),(49,108207790160633555424583718),(50,284758551638698843234070356047),(51,21270183533375360128731592733323919392),(52,16175169705),(63,132506654736553),(64,9150620991290851983454),(73,113261375783055),(74,117659959230615),(77,16175128745),(82,127005338452137),(85,1080987068354658367),(87,65977879126102),(96,34456525915544701768908806),(99,130869245464505973024653331),(100,123709555024025),(121,41210976806738425268156746704572383326),(122,1139542662825058485),(123,56829628851334702223952121972994531350),(130,70730757467960454830981289),(131,9298240006267967250602),(132,130302598029450),(134,12618009843415447429145),(135,12618090910408166268998),(137,343045836833112708383660386748562493915192),(138,516155),(141,76473708765680674817933492),(143,539797474468438135779357843594),(146,16174653600),(147,8080516174183870578843),(150,85770296336475),(165,1139543209493848239),(167,9150580475388960710808),(177,119859250954395),(178,14362984543),(181,1837530776011923528),(182,2039910),(183,136904298954956),(184,1499250),(187,132506990313647),(188,103367622207080622914215958),(191,15101264029),(193,11142887365099632590862),(194,102816552321087),(202,1139514622124392616),(203,8855504605810728960144),(205,76171182140359338062487722),(212,123709823328401),(216,13872496542762679066649),(217,222104838832168),(224,614090803520804280442097745976),(225,626472622208523650349258932396),(229,13651113095330943262802),(231,36574286196933771584536624),(235,131951059410991),(236,2535585960821670626636778223075368),(238,100616991932510),(242,120406858768467),(250,299616552599009877521965965362),(261,569517102945257209550647640198),(268,138555109056627),(269,126457662332999),(271,792729753295634571),(282,1053943479552794762),(283,11879653422),(286,8154375214670621786268),(291,62476251402708055010567876863376916520),(299,1414163272303001626),(304,85772108693537),(314,626472622208523650349258932401),(321,3416435),(323,5132063721132004342216890913317038),(325,1892438),(328,788225053955334286),(347,93694038682141518159069203),(350,114852675792889122365546525),(351,626472622208528145703354466485),(352,6789090952341407989849),(353,1053945129424298158),(354,927826745054322822),(358,123706870669465),(359,623996742093032377854448730280),(362,6973707030560253272199),(367,986399381686542483),(371,8523418192982236782734),(379,1049465169229701263),(385,120410617364555),(386,616567288136508743590943850657),(392,9150666047630171308121),(393,316949223900415307494430392345),(402,120409074057373),(403,103366442475665),(406,5132043908649438515768208387309631),(410,139104932995244),(419,1414163272303001642),(420,1414163272302936090),(421,1414162721943142426),(422,911200342474938841244168495207),(423,11585118278274758623261),(425,851278746333962378),(437,14314948153214964662301),(451,1414224295265525810),(458,9335174031210683146397),(460,11585118260682304167978),(461,94905289007684416478355482),(463,16980582641),(473,4237642504136466491769222900821201007961079848),(479,114852565094406981922807837),(481,103375480398456633684475911),(503,11437499272096421175318),(512,1139513522210095258),(513,132506251952273),(517,1414234198319259698),(525,8486430115490425069607),(530,8043694750228364476572),(531,38689205319406831163392026),(533,32644945066125572801159182),(534,15100682333),(536,284758853980834193189330411567),(541,71032730812578761746538634),(543,5111781311225789125938771240804513),(551,113813011087375),(556,8486484121854260568154),(564,9298244482926673993884),(567,1080987069428400270),(570,27506272503542194532073478),(571,626472622208528151749795963054),(578,34457559077345613054541842),(587,133055739748507),(590,61479310120983581885907971940762877992),(591,990912328102273181),(592,139104597409979),(594,174245177351909006016041866308099236151328),(595,8633913996085943459883),(598,136355885244596),(600,9150688561780017922200),(601,72844606751346379978039464),(608,1761382),(610,1761400),(619,103366643605651),(622,136905372336297),(625,123155772473377),(629,11437499272096421175334),(632,70729023428980979902242951),(635,85768014356507),(639,109411771653779054783848495),(643,100063276130355),(646,136903761952921),(650,136901010129049),(651,13825204315),(653,139104463233197),(658,4746653355894328173782950527434919),(664,9003105606939358675099),(666,139100503318688),(670,990912328102002771),(674,119857237680263),(681,1837521980522823709),(682,8633913996643820470441),(683,134702188298408),(691,1139531116543705242),(697,123709890822301),(699,136904298463389),(706,4612208489316584243260),(707,58491143595836943550005854831098126368),(708,139104597278829),(709,34760233285634986286137366),(710,12765628834750780792858),(712,14942295097501807198286),(714,14020088512500852293692),(723,132503702003872),(728,1010267275124060900622499700743),(729,73450951463264431780536494),(743,128106460790951),(746,1630433370859986986),(751,38689094494803559316799526),(752,9150620988537844391975),(757,1909594969065898043),(758,7627077366491404415415201427030088),(767,103365905481785),(769,1117024664621359272),(772,517286689427102108695301729244003095109658),(783,74055672631994578025996458),(787,34156176276252687316975656),(792,8707921672960638042284),(793,33853944816841031007174696),(805,4722789854223926706202),(808,9298240006267967209642),(833,11142603570144931602470),(834,136355885244595),(838,623995230898868868974619549850),(844,213856219643910),(845,13651153627726985224245),(847,76171476923427309207920729),(848,36272091640008665385730100),(849,96768365953177),(850,11437733460926311882802),(859,1139547061408850093),(861,134706416558269),(862,111829918476942290041921591),(900,76171182131347188388020378),(911,237503102304318),(918,120410415939723),(919,16175136943),(920,216055242899462),(921,91277847263391892178780174),(922,218254266155014),(923,747786514375139103323181146126),(924,35063091988392191936053318),(925,222652312666118),(926,224851335921670),(927,224853617901608),(928,3416427),(929,139104060407989),(930,3481969),(931,2842939),(932,3547451),(933,15237533085669964701778),(934,213308745809960),(935,216057524879400),(938,72846267097939447437983878),(939,109412398870107956040917039),(940,218256548134952),(942,3318039),(944,3514649),(945,3547417),(947,103365838373009),(948,3318043),(949,3514653),(950,3547421),(953,3318049),(954,103365704155281),(955,3187043),(956,1094495670428459155),(957,18438258805648117498970122),(958,990912328437547147),(959,218258695880776),(960,3318091),(961,139104396075153),(962,222656742391880),(963,232760536037143348928926007322),(964,13208332681418425950255),(967,166584602312766),(968,3547439),(971,846779546028187787),(974,1761394),(977,3547447),(978,3121467),(979,792729753027199111),(983,14020088509751603503133),(984,7651115062),(986,4612122917624927993888),(987,2332704912893443004169322554933270),(989,113811198763143),(990,76171477306278366437531848),(991,76171477306278366437540040),(992,224306009833544),(993,113810661818503),(995,13651153631026661179442),(996,32039633624114613744893962),(997,11142315338119512449038),(998,846779545691775003),(999,8670811988390934077609),(1000,3481935),(1001,3514703),(1002,108202698242195238399959087),(1003,3383639),(1004,2842967),(1005,2596433184796295188168745448374294),(1007,3514711),(1009,828762948696719399),(1010,1117025214175707245),(1013,3514715),(1015,15100805213),(1016,190773858123838),(1020,3514721),(1021,38689574245281106435366974),(1022,132505983885488),(1025,138554706436213),(1027,3449191),(1028,3481959),(1031,8633913992245169733770),(1033,1032518465439651539981880352866),(1034,1837537373954220104),(1036,3481963),(1037,1058470171944239243),(1041,7707632599820903830494030546501704),(1042,37480832969660159670714408),(1046,1842038771873669164),(1047,1135030266030686301),(1048,139104060145781),(1050,123709890977992),(1051,1103514963975757970),(1052,91277699838055891182370830),(1053,842259452384067718),(1054,4237653433547751752397817062144158583019479124),(1055,11342651537),(1056,1139541012685193392),(1057,5111766455643417837452945074389034),(1060,63145794043468081231188187460934246448),(1061,1013431426891849928),(1063,127007485730951),(1065,1053937981860438171),(1066,65893393987040003142942866),(1068,13356375013869389955087),(1069,1053958323832209555),(1071,1914089222441812010),(1072,1058466873409659027),(1074,9150598488137263218840),(1075,3383667),(1076,792726453888360590),(1077,230906032537662),(1078,233105055793214),(1079,235304079048766),(1080,9335133468024087371936),(1081,58491062362195244701993486051009331232),(1082,39881261825121890560614788444459614240),(1086,131955220938849),(1088,130304208887976),(1091,61149599567608196705190767746540240912),(1101,9298275989428407902297),(1122,94569275564185),(1136,136345415245849),(1137,136349643120727),(1147,264948790594866604011866636302),(1175,120409073991837),(1211,3383655),(1212,255044362110371238002880069646),(1213,2941231),(1214,8670987641972285980846),(1216,9150621011629736509529),(1217,9150666047626010296409),(1218,783720353071489158),(1219,113813010899089),(1220,3449209),(1222,113809856544902),(1223,15034073232),(1224,13872496542763753201752),(1225,227057741840446),(1226,264937908971150434294726705166),(1227,38690090862203211029659704),(1228,38689205319407381657403424),(1230,36574286196931022469922886),(1231,129207784136843),(1233,9664602209),(1234,16107307105),(1235,3099395317540793450536),(1236,316947410622438425180156444710),(1237,38690090808160015501213752),(1238,36574286196931022201487422),(1239,1058466873409683663),(1240,1058449279075893423),(1241,1000370404307681665249976877096),(1242,127008023109834),(1243,132503769112745),(1244,8855401009271242760281),(1246,113813078196363),(1247,13892804747),(1248,120960977592459),(1249,129206509478030),(1250,1058448728514674830),(1251,91277699689437103546294314),(1252,7505115550093248009750285254524978),(1257,13892698183),(1258,129204092354606),(1259,13892116495),(1260,132506990731465),(1261,12765583798204147130397),(1262,11142671185715952746510),(1263,1094477525801844870),(1264,316949224343168704206558650393),(1265,227057741840443),(1266,316949224232551299505336025136),(1267,309521583996834513706558095408),(1268,1062978716488294539),(1269,139104596893867),(1270,139104396075240),(1271,9335043381186522202252),(1272,15101296793),(1273,1139543212648317130),(1274,12416549017),(1275,123708548317337),(1276,1067482318196007054),(1277,136904298463385),(1278,3121523),(1279,12684861564),(1280,132503500562592),(1281,3449143),(1282,14630510679),(1284,139102986403957),(1285,102814874558598),(1286,316941969902793790644325449754),(1287,3416379),(1288,4722789854223926640666),(1290,16980385945),(1291,139103322218696),(1292,139100838338653),(1293,1139531116141191322),(1294,139103322202272),(1295,3481903),(1296,3383607),(1297,3449175),(1298,1035948325181448397),(1299,963870386218524806),(1300,38689426680315922522431502),(1301,15975159617400802164750),(1303,139099966382240),(1304,139103053766856),(1305,3416445),(1306,98967926202540),(1307,123709823361177),(1308,213310893555784),(1309,11745337497),(1311,12215238719),(1312,16175136817),(1313,12081045679),(1314,102816686686381),(1315,139100771729562),(1316,842269349062525062),(1318,1062978718233223343),(1319,132503769120943),(1320,18136064257745605194104854),(1321,9298244482926741102748),(1323,3416411),(1324,16912490617),(1325,139103322177736),(1326,968390482010407054),(1327,138555109933185),(1328,16644833409),(1329,136355549806721),(1330,139104395829424),(1331,1139544862318485692),(1332,1117015865105063990),(1333,113812742463633),(1334,132502762291357),(1335,139104395567264),(1336,932353986194964614),(1337,8301989710103177642144),(1338,14631485535),(1339,990912328639307915),(1340,8892366571509669814442),(1342,13208413754460270542886),(1343,128650578813027),(1344,133056611278947),(1345,9150639005139001606187),(1346,1117019166458519654),(1347,129206979223647),(1348,136905372786797),(1349,1058449279075877039),(1350,100617059377294),(1351,4722789853673566847002),(1352,102816619602090),(1353,132505715417264),(1354,129206173802669),(1355,3383659),(1356,309521584070648513799190675530),(1357,127007485706375),(1358,16174678121),(1359,15975159621799385645078),(1360,1116994424628682904),(1361,132506721919137),(1362,972895730300797011),(1363,972895727079022663),(1364,8929070911221921120426),(1365,3449203),(1366,319423290368873197568212156442),(1367,13392912720395093475376),(1368,316950433158366410535554383914),(1369,16174678125),(1370,132503567728809),(1371,118211392684167),(1373,66196621656182437952249999),(1374,309521584070567438007828676663),(1375,15101288605),(1376,309517654766519300482801418300),(1377,131956429406352),(1378,986402131606552718),(1379,83571004350519),(1380,15101165721),(1381,123709823836364),(1382,1135026963334570077),(1383,2535588437305806314868764947439645),(1384,9298010295746184970396),(1385,990912328639144083),(1386,8929237562002467578061),(1387,2040035),(1388,113809588076679),(1389,102816753819802),(1392,16624574905800796888285198),(1393,103915594293390),(1394,9335169526511208865992),(1395,316949224232528776009641082936),(1397,1918659564040838266886),(1398,32340684347767820887670790),(1399,93469629595694),(1400,765690008891220007),(1401,113643491664804369251631160),(1402,1139543212648317098),(1403,96218677321870),(1404,139104060407925),(1406,139102985822269),(1407,1139544862318485724),(1409,1859767),(1410,1139531116342493384),(1411,986406529451647123),(1413,118211393175753),(1414,139103322202328),(1415,1117027414004408500),(1416,1058466323049865370),(1417,16107962512),(1418,7933045819780329840787),(1419,139104597278907),(1421,113643491624267574021652505),(1423,123709823819987),(1424,15101239507),(1425,1094495120404332698),(1426,1058469622188753101),(1427,121510599164104),(1428,1117025214578606280),(1429,1013429227600117964),(1430,123709622509772),(1431,136904298930380),(1432,121510599188622),(1433,20106865603576428544311360690059599886),(1435,930969599781064652067789275161),(1436,1058442130840731787),(1437,1914089222441615402),(1439,12349341745),(1440,136904298913952),(1441,12148146336),(1442,1080963428049485968),(1443,17833685210871661313736710),(1444,136355885326525),(1445,8154442781860312883387),(1446,9150431837357522288792),(1447,1080983767000760399),(1448,9150598488137598763160),(1449,102815948423322),(1450,101166680875153),(1451,139104060383445),(1452,8855486591412219510928),(1453,128108205777056),(1454,977398780709625990),(1455,129207314800838),(1456,1139544861244612796),(1457,120410617782426),(1458,124807925784691),(1459,15101296785),(1460,37783396492988639521259576),(1461,38689094629935189986885658),(1462,284757342233196325944452268058),(1463,4612122917624525439038),(1464,693282995252667918627511648273),(1465,1859799),(1466,8634067138824709456076),(1467,1135037413930541228),(1468,132503768924176),(1469,13356005721448725102666),(1470,136905372786864),(1471,103366442328217),(1472,123709622419609),(1473,1135039612953886941),(1474,134702725243050),(1475,12765709902292852490266),(1476,32947139645564275264667654),(1477,101166412464273),(1478,1035925232752582790),(1479,139100570255517),(1480,228707009282110),(1481,316950432568012044583183843357),(1483,38690238436163497690366014),(1484,8634116677871190270156),(1485,102816686514329),(1486,139100570230937),(1487,123709554892945),(1488,132506654941360),(1489,9297861642867312123931),(1490,38689094494807957900247062),(1491,316949223531480426020239458329),(1492,134705275699413),(1493,13893189767),(1494,1053962173465329862),(1495,16174776489),(1496,11812470841),(1497,132506252026009),(1498,123707676098713),(1499,15101296729),(1500,1035945575932575944),(1501,136904298954967),(1502,130307229155533),(1503,103365838348433),(1504,13208413754460270772294),(1505,1058472370632253645),(1506,8671005660219757420744),(1507,1085497268340605101),(1508,16175169641),(1509,101716839465128),(1510,8707921672962785788108),(1511,8671005662968670707912),(1512,1139544312227045589),(1513,12349472829),(1514,15100805209),(1515,15101239456),(1516,102816283861146),(1517,136905372827879),(1518,1135039612953886924),(1519,8633923006042299809964),(1520,9335151511563212128460),(1521,13892698187),(1522,316950432973840415854866948125),(1523,11611119761),(1524,132503299317935),(1525,3911169165215450349574),(1526,123708816728209),(1527,1053937981860438159),(1528,132503232192680),(1529,1085459879911727257),(1530,9298280541963685781725),(1531,139104060407995),(1532,63145348290971402350547985950191345693),(1533,9335137998015349260457),(1534,12617777209),(1535,132504641470601),(1536,16711622828),(1537,6494042135150822826097),(1538,8486466158039729242251),(1539,579425459663930110101102878920),(1540,11437526291494759424041),(1541,16175161517),(1542,1139531665762648237),(1543,1013431426757615773),(1544,9298240006267967611082),(1545,76171182131347190535807180),(1546,12616933425),(1547,114852565094406983399596124),(1548,792729753094414482),(1549,123708749971616),(1550,33853944816845430664527916),(1551,1080994218401956011),(1552,113813010661514),(1553,129207382008015),(1555,12349341757),(1556,1666430276203339874),(1557,132503701921952),(1558,120960977616923),(1559,120960977616971),(1560,1139543212648267957),(1561,9335169527061367455956),(1562,103366642786331),(1563,3039579),(1564,316950433269073898224575283262),(1565,12617777201),(1567,1062978719844114637),(1568,9335169527061367455961),(1569,8929066404873044705419),(1570,8154447280511064170674),(1571,132506990600392),(1572,132503768924305),(1573,1139543211708489904),(1574,132506990485703),(1575,16175136913),(1576,130305953980587),(1579,61149599567608199878102809868119703568),(1580,139100570198161),(1581,132503500488849),(1582,132503500464273),(1583,198465338834984),(1585,139100771664026),(1587,1089975025887764626),(1588,8929066404872709161106),(1589,1139543212648243401),(1590,1135039057157390433),(1591,8929215044004330766538),(1592,8929282601297611768013),(1593,73148129640483477639479442),(1594,15101296797),(1595,9298244509317235048649),(1597,70729097265498520244568235),(1598,1085484072120484009),(1599,123709823836361),(1600,1135039612953878729),(1601,9335169527061703000269),(1602,599233709255209296722970951818),(1603,599233709292125307270466224332),(1604,76473487400253688167121097),(1605,121510733349021),(1606,13577348635934797389872),(1608,139103053725791),(1609,1139544862318362829),(1610,132506923630797),(1611,1085496717980852429),(1612,1121528812594921645),(1613,139104060407965),(1614,842274297200484505),(1615,1139547609687875765),(1616,38689906390261073732845630),(1617,1612416766616059942),(1618,139104396075113),(1619,1139547611365474472),(1620,129758144512075),(1621,15101263965),(1622,113643749955257346237980728),(1623,139104597278893),(1625,130306826453197),(1627,1139544862318100653),(1630,13892149319),(1631,10805313552),(1632,136905372541104),(1633,623994928667413969166757707983),(1634,599234011523580212577161568458),(1635,8486488679886760829128),(1636,1035947225669820618),(1637,1058466323519676623),(1638,1139547611231649980),(1639,8670987639222433071242),(1640,113809252556943),(1641,139104597401773),(1642,120410416398475),(1643,8929215044004330725581),(1644,986399382491603098),(1645,76473708765686172778922184),(1646,129207784562827),(1647,127007486197961),(1648,1058472920723677391),(1649,139100905898152),(1650,16980091048),(1651,8265136760399987286172),(1652,13208413748962376736809),(1653,139100771729578),(1654,767558189680284468151704805398),(1655,139104597278877),(1656,139100570230929),(1657,121510599155912),(1658,63140926257734053179022696360545189960),(1659,38689869402176441069002778),(1660,129206508961931),(1661,1094495119531794579),(1662,132506722083019),(1663,9298280541963685626060),(1665,1139543212648243404),(1666,8634058129426230116553),(1667,1135039612953886923),(1668,623996742093032377856999153864),(1669,132506990731433),(1670,1094477525197996179),(1671,139104396075184),(1672,129207314800733),(1673,100067437764751),(1674,123707676074137),(1675,113812943519879),(1676,12618090910408166268950),(1677,1139543212648267963),(1678,8965964399367460831366),(1679,27808651550416138681237526),(1680,40213568972642385775932990387867746447),(1681,1139531664621772981),(1682,9335137971074227364009),(1684,9335137988668561154249),(1685,2810159),(1686,139104932864160),(1687,1139544311153000629),(1688,1139531664621740208),(1689,1139544312226742453),(1690,16174710961),(1691,13872496542763753201720),(1692,15975159621799385546774),(1693,1085495068377907400),(1694,2332704912893443004169322554933273),(1695,14020088509750865256508),(1696,134702792351904),(1697,9335151511563211866289),(1698,12617973809),(1699,12685107368),(1701,37783396502006285545832488),(1702,8670987648569691291822),(1703,104575551798932480008347677),(1704,927841588460920886),(1705,1080987068086222902),(1706,1080963975791370294),(1707,1058448728716075162),(1708,74958012939024632014700569),(1709,114852675792881974466011165),(1711,1094477525802123432),(1712,132506252083360),(1713,11585037196439035723823),(1714,123709555277981),(1715,102816485294234),(1716,1139540463198052540),(1717,986391685037899933),(1718,316941969865886788397945847837),(1719,1049465718582927530),(1720,139104395657389),(1721,792729753027223687),(1722,1058449279075868826),(1723,1085463729074946190),(1724,981904030141407378),(1725,8486322025257252274310),(1726,1139544860908757171),(1727,896312544523829383),(1728,73148683047312037668110543),(1729,120960977551507),(1730,9187564045425740357849),(1731,120411087610010),(1732,614092012594657280801826586802),(1733,932341339932188806),(1734,1094478076094881962),(1735,102816485294240),(1736,103366241026201),(1737,12147990681),(1738,1094478076094660755),(1739,117581244339748101895807014),(1740,932341891634348177),(1741,981870491076845706),(1742,139102986313901),(1743,1049465169229701254),(1744,1040428282691272873),(1745,103366643761299),(1746,37782510954696409776373792),(1747,1040448076048335047),(1748,16175169711),(1749,85771571437601),(1750,1139531116342476954),(1751,623996742093032377857200455883),(1752,13651113095330338922551),(1753,1103514961828012178),(1754,132506990272685),(1755,8620303888645783627377463232553007),(1756,15975159617400802197518),(1757,98416425255046),(1758,114852675792886373519163437),(1759,115154907229775632706363448),(1760,1135028616763613340),(1761,34760011924705551143452694),(1762,69520023853914703256576147),(1763,113811198722191),(1764,32340979549718945017839630),(1765,8634085135073625366571),(1766,1135039063399309484),(1767,267427389981714203185978359822),(1768,1612398074918617126),(1769,1058470171944542378),(1770,3911169165217732329512),(1771,1878064824006098994),(1772,1013431426891849881),(1774,132503702012077),(1775,14056995511447220715576),(1776,316950433453550344511523618872),(1777,136901815607456),(1778,599229175598864247485581377675),(1780,1089992620221554834),(1781,8486511180284925698087),(1782,9335146996416699236506),(1783,9298244509316563935374),(1784,9335092956520846581959),(1785,1049465171377447046),(1786,71032730817082911062605966),(1787,1035947225669755014),(1788,15717511525130361974661126),(1789,1121499672852365472),(1790,13651113095330943262770),(1791,136905372827849),(1792,129207784546474),(1793,113259361722383),(1794,1008919575893254240),(1795,38689094494803009225408526),(1797,15033311311),(1799,871548477895258300936769241117),(1800,1085496717980688557),(1801,16107962574),(1802,1035941171577012321),(1803,16107815009),(1805,846779546095444138),(1806,842273747780362407),(1807,6936818043812968784040),(1808,38689574254271261716135983),(1809,136904298946720),(1810,1139544860841803964),(1811,9335169527061367193780),(1812,1139544311153205436),(1813,9664602191),(1814,842272098110234792),(1815,123707676098705),(1816,131952201146465),(1817,132502963724459),(1819,2596448045819348736855267885908000),(1820,15089981652178473156648),(1822,102816753819818),(1823,101716571013289),(1824,76473487157030168680571050),(1825,96768768532615),(1826,76473708765660331235451051),(1827,139104395583661),(1828,1139539913509036205),(1829,842269349196808334),(1832,128657693171867),(1833,9335133465825064108176),(1835,1053939631262097546),(1836,132505983983792),(1837,224308023312483),(1838,123709488201888),(1839,128651249983597),(1840,8634062630277010899082),(1841,132506252181657),(1844,1139547611231781052),(1845,8486321992267675230262),(1846,684626315781611544),(1847,102816686710944),(1848,9335151511563211866284),(1849,626471413208682846405227020459),(1850,139103321718941),(1851,139104932864145),(1853,6899879516919020281999),(1854,1058470170803527855),(1855,614092012926716688527107997874),(1856,614091408057942482793086238886),(1857,9298172442926029996188),(1858,1139540463198101691),(1859,136901010202784),(1860,9335137998014946959547),(1861,15235178663),(1862,1121528814004240556),(1863,96217066512527),(1864,132503232192687),(1865,1053944579802652841),(1866,9335169527061702738093),(1867,7969898747490334834833),(1868,15101264017),(1869,9335169514413695025309),(1870,139100771778736),(1871,1121528813870096557),(1872,914332989407846546),(1873,132503769120814),(1874,136904835563696),(1875,9664471119),(1876,100616656650385),(1877,74962292980016535538368664),(1878,139104060121269),(1879,1139547607473193129),(1880,132506721837225),(1882,136905372369068),(1883,9150427333757626589336),(1884,119853948723275),(1885,1099002567986659442),(1886,13651108587333000773682),(1887,8634085101539662078048),(1888,623992812493741742514926829724),(1889,626472620216036572670006296749),(1890,13355929156955920621615),(1891,138553095626845),(1892,15101264025),(1893,8633913992795529773222),(1894,25390246351217788077613065),(1897,1499222),(1898,9298249001915302977622),(1899,13355924648408021327914),(1903,136901748301977),(1904,83571004678233),(1906,100617059377312),(1907,1117015867252736089),(1908,16107815056),(1909,139100570378413),(1910,1035945026109628550),(1911,131953275035745),(1912,103366442475617),(1913,96768768655499),(1914,70729023460506727251017897),(1915,139104596238397),(1916,1085491220020011184),(1918,88520954617953),(1920,1892466),(1921,128104850071694),(1922,8634058125027780444298),(1923,136904298692761),(1924,6899884020519520125071),(1926,117657945710681),(1927,14020088508102268911676),(1929,1013431422931935385),(1930,1139545409590984885),(1931,102265051635847),(1932,1058466322848276625),(1933,129207314800775),(1934,76473745650166568704188588),(1935,13208386729564038815782),(1936,129207314800782),(1937,9150431837357253959832),(1939,139100503318704),(1940,1139511322851246248),(1941,9298086840444423774301),(1942,16175136948),(1943,119311441715402),(1944,8744810635517526139046),(1945,132504641470633),(1946,1085495617529675945),(1947,8892384588107202551974),(1950,132506990739629),(1952,12416639148),(1953,10805452879),(1954,113810930253963),(1955,1139543211641364653),(1956,139104395591853),(1957,13825745009),(1958,626470808782878217314353496270),(1959,1116971880479072335),(1961,1049431081818857606),(1964,72844717449827969993670829),(1966,1062978719843836079),(1967,842273747646120104),(1968,9298249016208954138736),(1970,9150688575524651630772),(1974,1139509673046835345),(1975,9150675031733708955702),(1976,9298212957725321977899),(1977,111830250545370408986271794),(1978,70729097265501268822294696),(1979,932341891634348167),(1980,136901815558313),(1981,1121499673389293740),(1982,96768164479022),(1983,108202661326189092844003375),(1984,932341341542989959),(1985,1085470326882951336),(1987,1080987064529297504),(1988,83568722632727),(1990,1139543211641512124),(1991,4908922536848503224489126426689708),(1993,9298140877039728304144),(1994,981870491076804751),(1995,76472675473257231524511897),(1996,1139543208956919976),(1997,1094478076094881946),(1998,8855491110951476633678),(1999,111829881506892948957519927),(2000,1824007880823758854),(2001,950362888019001491),(2002,98967926169768),(2003,128105185681579),(2004,108203104088588605979025455),(2005,76473450479738993033724076),(2006,1053910490579599466),(2007,7626800101776696917023053826572344),(2008,1139544862251368629),(2009,138554572284001),(2011,8855491099955487432747),(2012,139100368928921),(2013,1080963428250927248),(2014,132503500431505),(2015,102815948341393),(2016,139104396075177),(2017,139100771663923),(2018,101166345355421),(2019,139104396050605),(2021,85772108308513),(2022,1139543212648358057),(2024,16980517037),(2025,16107446351),(2029,136900540342417),(2030,101166882201745),(2031,83572548182049),(2032,132503433453728),(2033,71032730817082911062605962),(2036,9298140877040802078813),(2037,132503768899729),(2038,626472622208528154498507923630),(2039,113812742217867),(2040,1040451924875927691),(2044,72846414689906435691167920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c0dd81d11805 0xea41c588d9035e 0x3cc35b81af0536 0xd321bac02f03ba) (w 0x25344aa89ad0d22 0x21b43a28ee71346 0x33c41c883a911b2 0x3cc35b832d06ea)) (q (w 0x3d04017808103ba 0xcb601780f30d6e 0x33741bacd831841 0x21d443e8541082e) (w 0x67446985b71332 0xcb40d380f30156 0x69c1888081031e 0x188c0e740ab865a))) (q (q (w 0x236a188c6910e26 0xab418b80f101ee 0x9dc10688cb068e 0xea41b28ce503a2) (w 0x264418c8691069a 0x1d140e088dd11aa 0x21b43ef87491312 0x233c437871f10d6)) (q (w 0x774040800311b2 0x3ce055802f01e6 0x3cc07bcf0d11b9 0x2ae36580ab0356) (w 0xeba079c5550375 0x3b940dd41c1852a 0x2ac29a81dd145e 0x13dc46840ab805e)))) (q (q (q (w 0x2ae36880aa865b 0x3c9c0dd8d0f0aa9 0x2ac0ee829d1c8e 0x1dd2017c02f0102) (w 0x1b3c0174081871e 0x2ae2388c56805f 0x360a0eec471110d 0x33e22aac4171822)) (q (w 0x55c66c455b8106 0x163e2a487da82af 0x2da34ac6230e29 0x56c0074697840a) (w 0xf601e81ba8dcb 0x1cb2114c2291035 0x188c30747158116 0x1d7e23e8ebc8eb7))) (q (q (w 0x1dd646687fb11ad 0x3a523cccae50775 0x1ee67d58af50496 0x112c1da84351651) (w 0x92c7d5481b975a 0xbbc6be482795ea 0xfc41fa813490eb 0x7f45c6866690ff)) (q (w 0x34406b8dc5062e 0x235c2c688cc9107 0x222e2d58ed6910f 0x2cba3f1c3190fc5) (w 0x18945574891881e 0x23423abc7190eae 0x1d5c46f45178a2e 0xc461888710912b))))) (q (q (q (q (w 0x2d9c73a81d71129 0x323244ac565034a 0x75c72984ad0b12 0x32444148b670a72) (w 0x2a6430888df152e 0x59400d845107fe 0x16ac46386c511ba 0x1b2c46d86cf11aa)) (q (w 0x225478b458991b2 0x85c46c85dd0b12 0x23542d588c71196 0x37d446b88db0d9e) (w 0x2b2444984ed1606 0x59400d86cb15aa 0x361a2c4c6c511ba 0x32440d2859f1e2e))) (q (q (w 0x345c3de879910ca 0x22560b2801b1756 0x39d2451cb310b49 0x162446748a7834a) (w 0x1b3c3628ac9112a 0x1b2c56a8b031bea 0x3c5a2c4c1650036 0x3244188853b13fe)) (q (w 0x1d5c47b88df07fe 0x85c46c81d70bba 0xb541d447579196 0x199c2ed8b1b0632) (w 0x23dc40b827f1312 0x1d5c5d583ff0c22 0x224c10b85ab09da 0x237446588db11aa)))) (q (q (q (w 0x1c446386cf0d8a 0x2b545648589010e 0x233c0b2801b0d96 0x5940048fe311ae) (w 0x3c8440740879606 0x2404381db011a 0xa1c00d408782ca 0x12ec25f8738850f)) (q (w 0x36dc42686df0977 0xa1c46f82190c4a 0x235c38c88db1502 0x1b3c46a85dd118e) (w 0x73a25fc8d911ba 0x1b1425f41cf8976 0x12fe46786cb010e 0x3d6223bc6c508ed))) (q (q (w 0x6ec6ee837b0546 0x1efc68385fb0586 0x1b1425f8bab08ee 0x1b3c51286cb010e) (w 0xedc6d6447782ca 0x30cc1aa8383095a 0x12fe64887130e1a 0x18942ee8a81039d)) (q (w 0x236446a88db0076 0x2ac20e7c6cf0d96 0x24cc49b85ab0bba 0x12fc46f81cf0f62) (w 0x237417e8719183e 0x289436588d70d8a 0x9fc7c0820d0d9e 0x23404381db04f6)))))) (q (q (q (q (q (w 0xafa0e7c16508ee 0xa643df81bb0706 0x9ec10e81cf1a2e 0x11dc0ed808d1f02) (w 0x1b1436586cf144a 0x59478d808702ca 0x21e3688a750da2 0x6ea05ac2050169)) (q (w 0x23620e7ca43043e 0x76e46a88db1532 0x76a10fca991271 0x1b1446e88cf09da) (w 0xffc2b1889311be 0x354080853f0a72 0x29d4365801b01a2 0x34646b8087001e))) (q (q (w 0x267442284c30e95 0x864080c4bb1322 0x23742ee88db1502 0x193457c86de88ef) (w 0xc4440b838f1312 0x75c10b84ed0c22 0x1c6454088cb1126 0x2b245b388cf0bba)) (q (w 0x6c0b28ad5050e 0x237446b88d914ea 0xffc64888c70d8a 0x3c53a8c911b06) (w 0x21344c84287810e 0x2a0401d8db70976 0x189446785dd11b6 0x1b2c463828711be)))) (q (q (q (w 0x236436288dd11ae 0x1f8c031428791aa 0x211c40280db1636 0x1b2c46d88130a72) (w 0xc4618a8f3080c7 0xc563268eeb051e 0x30cc359838f01e5 0x1b1418a870d0e26)) (q (w 0x2b24449806302b6 0x29d400d816515aa 0x1b1446e85dd11ae 0x23545408c9111b2) (w 0x3c06882870d96 0x402031c8cf010e 0x177446d8a810076 0x20a442b883c8077))) (q (q (w 0x13cc40b8a971312 0x177438c8a9916f6 0x2f02068c5ab0c4a 0x112c42b83bd12ee) (w 0x16ac6c18541182e 0x344564889c8203 0x24e476a810107fe 0x237403188df0076)) (q (w 0x59456a88d70d8a 0x235453a801b0d96 0xee043800f11b2 0x105c6618c911b05) (w 0x16dc043800f0076 0xee0b28a750d96 0x18e006815d1bc9 0x1252080c47711ad))))) (q (q (q (q (w 0x6c29f853b0abe 0x3420c89bf050f 0x59401d86cb14ea 0xc565dd801a8077) (w 0xff201dc6d10075 0x72a23bc5fd0082 0x12ee38c86fd13fa 0x2d8225fccbd1339)) (q (w 0x31040dc8255161e 0x360432644c38ac6 0x2b542b18c410986 0x10d463745898036) (w 0x1b2c14345fd8772 0x21c0078419137e 0x81c441428794ea 0x2a4c3cc86011b0e))) (q (q (w 0x114c53880b10cce 0xdfc1c580f28e73 0x130c6fb87390296 0x168c5978d030d96) (w 0x289404385630b3e 0xa1c53a803b0036 0x33245438dae81e7 0x29d400d8a25165e)) (q (w 0x212c5438c768297 0x28942d285a31992 0x23a39cca750036 0x157c1dd8def035a) (w 0x289439c814b0b3e 0x199a3a5ca750036 0x2d7c0478df30162 0x34043874b1e42)))) (q (q (q (w 0xec0798739050e 0xc44332428794ea 0x159421f829d0096 0x3cc39c814b0b3e) (w 0x6c01d86c514ea 0x9bc33340f3850e 0x3c845af86211be6 0xa1c58180f3150e)) (q (w 0xee53a803b010e 0x21e27e85010f31 0x3ce22584d10a6d 0x1efa043c503010d) (w 0x206c1e58b290872 0xee368803a850f 0x105c3de83f71a0d 0xec0b243119992))) (q (q (w 0x2b4a01dc6cf0da2 0xec464443f891a 0x11cc3de853689a3 0x1b8c42288670396) (w 0x1c6464188df0d26 0xc8c596850109c2 0x23742cf85051126 0x13440b2801b1776)) (q (w 0x1ce646a88db11ae 0xc8c3a5c1ab1125 0x1ec6268801b0eaf 0x134c46c8c2f1531) (w 0x6c2cf873909c2 0x235436188dd11b6 0x1ce646b81650d9a 0x2cb462084d31965))))))) (q (q (q (q (q (q (w 0x237c2cf86c30036 0x1ce60b2801b0e72 0x167c59684d31649 0x1ce600d81650e72) (w 0x2af23f1c40f1659 0xec464801b0eae 0x6c3f180f28eaf 0x20163f1801a81e7)) (q (w 0x6c2cf80f30e71 0x6c0d28f1681e7 0x6cc2408590901f 0x1f1c60482d915da) (w 0x8ec1ad82ad05a6 0x1bfc3078365041a 0xec00d85930e32 0x181c614423b8d26))) (q (q (w 0xe8c133823506b6 0x188c332827f074a 0x2a5c4338a330476 0x211442387910f46) (w 0x1c6434986df10a2 0x23446388db0e3a 0x2f7454d85db00e2 0x138426884410296)) (q (w 0x3c00888d711be 0x28cc11d88a88297 0xc8c3d18a9710ce 0x279441988291056) (w 0x17640eb85db0cba 0xf6c0468029118e 0x110438c8a9b109e 0x189400885b909a2)))) (q (q (q (w 0x87a11dc8d711b2 0x236411d88d50202 0x1474007880f0296 0x2cbc46e8b8109c2) (w 0x3cc46b88df15aa 0x1ce453b801b0b46 0x40629b83ff0a72 0x233c465875711b5)) (q (w 0x52c56981008297 0x2cbc46e88df0b46 0x3cc00d873915aa 0x114c784885a8203) (w 0xfdc06c80db0bb2 0xc440ed421f87e2 0x31bc28c83ff043e 0x52c08084a9092a))) (q (q (w 0x23745c084e10b46 0x6c39c8ad5165e 0x3cc46b85b911be 0x1ce45438cc48203) (w 0xe4c1c18f16843f 0x17cc2fa81bb057e 0x2a6c1ed80290bb2 0x130c2dc803b0da6)) (q (w 0x2cbc10f81010b12 0x1ce4079801b15aa 0xd9401a423b8a72 0x1a443cd8711141e) (w 0xae419181f50616 0x232c7c488db1126 0x8ec0078ad3119e 0x134438e85390276))))) (q (q (q (q (w 0x4044e088dd1702 0x6c56a8b2f043e 0x3a020fac73901e6 0xfc454984531a26) (w 0x7d4254851907ee 0x87c2dc81010b12 0x2b5401d8b81165e 0x167c00d873901e6)) (q (w 0x34447e40f38036 0x241c48188971ede 0x34601d890111fe 0x1dea080c41900c5) (w 0x1bfc30580530392 0x183415c82b10b8e 0x37f41de862319d2 0x235440d8b290b56))) (q (q (w 0x2a5c4338a330d9a 0x1b8c422884712ee 0x141428088930646 0x6c38c859f09c2) (w 0x1a4c268851714ea 0x3cc46b88db11ba 0x145c25f81da83eb 0x23542d588d90d26)) (q (w 0x7d43668bb711b6 0x235c46e8a750036 0x104459641db81e6 0x2ca431c8b2c83eb) (w 0x167c28081f5136a 0x6c0fa8f2e843f 0x6c2cf851714ea 0x2eec07988df03b6)))) (q (q (q (w 0x76e0798a750036 0x1d3a043c0870035 0xa543e281bb05b2 0x9dc1f383c9051e) (w 0x182c3088629041a 0xef4463844b07fe 0x33a40de81c9039a 0x25dc54b85c31782)) (q (w 0x236457985dd108a 0x1b3446a85ab010e 0x167c2d184e10f62 0x110446d8a75140a) (w 0x6c0ed84d10a2e 0x2eec07988dd11ae 0x21e0798a750036 0x167c27e850119b5))) (q (q (w 0x76c043801b1776 0x1b24043c0f314ea 0x76e0d681d681e7 0x27041ba423b8036) (w 0x3e24467437582ca 0x9dc0de830d0727 0x1e8c54b860f041a 0x8ec4288845118e)) (q (w 0x18944f38af304fe 0x1ec41ff88d91702 0xdd446a8311144a 0x6c38e86c70b46) (w 0x235c2688165010e 0x138407988df11ba 0xd6a188c01b0b3e 0x232c15383a31abe)))))) (q (q (q (q (q (w 0x235c46382310856 0x188c038829d04fe 0x2a4c33084531b3a 0x168c3cc83f707e2) (w 0x1b1c1ba83ff1382 0x167c04380f302ca 0xd4a1e4c01b0622 0x361c3888d8902f6)) (q (w 0x5ee36384890d52 0x236426881d71665 0x1c6405389e486a7 0x4a415780e30c4e) (w 0x224c5b8830b0256 0x233c4658f89115e 0x231c046800f0ef2 0x1c7443b81a506a6))) (q (q (w 0x13440b280870036 0x1e8c3b18071031e 0x17743d88af310a2 0xfc422981ad11b2) (w 0x5ec1dd83c907ca 0x270446a8a251702 0x167c2d184e10d8e 0x6c18880870076)) (q (w 0x3cc46e88d702ca 0x167c448837481c7 0x6c071831502ca 0x3cc543837481c7) (w 0x1b2453a40e381c6 0x1312043c0e3010e 0x6c071c5a50f62 0x5ee0d68e0281e7)))) (q (q (q (w 0x36a4463431184d2 0x170c37e81c90c46 0x211442389771466 0x1c645c185db0dc2) (w 0x237c26880870a82 0x23646df8c16862b 0x1b3446a85ab062a 0x237c2a087190d26)) (q (w 0x6c04388d70ac6 0x2cb407988db098a 0x3ce043801b0ac2 0x21c2b08b2d01c5) (w 0x1e4418840e38036 0x9fc31186fd10c6 0x1c7438c86670cc2 0xc4604385410036))) (q (q (w 0x137c42880f11a71 0xc442ed83f30dc2 0x134438e87190392 0x26c218ac01b0b4a) (w 0x1c0415688cb06ca 0x1e8c519830b07de 0x137c428884701e2 0x1cbc2ed83f30dc2)) (q (w 0x1c7438c8315118e 0x1a4c26880870a82 0xd4e39788c6862b 0x1b842de85db0622) (w 0x217443389890cea 0x186431186fd10ae 0x1c6418a84730a5e 0x16942af83bb0a82))))) (q (q (q (q (w 0x237c3498561165a 0xc46043801b0ac6 0x1c740e4817b04d5 0x22ba0bdc4d10036) (w 0x231c11388cb06de 0x188c30d820d02f6 0x1e4451987010dfa 0x17743708851108e)) (q (w 0x1b3446a831111b2 0x150438c869316e6 0x158c46f88db0aca 0x2cb42d280e301e6) (w 0x131400d80870ac2 0x140426a8a7281c7 0x12a079c01b0b3a 0x6b40478a4f1a8e))) (q (q (w 0x137c2fd80270097 0x114c29784191a0e 0x158c1e58b0b16be 0x1b5418c80870aca) (w 0x15841dd801b0b4a 0x5ee00d80870abe 0x344188cb15001d 0x2b2444940d18daa)) (q (w 0x137c01380d10646 0x114c1ff852f0832 0x157c1dd83cb0896 0x15842b18c130d9a) (w 0x3cc0bd8b730036 0x6c043855f0d9a 0x17ec02540d181c6 0x12e2b285631706)))) (q (q (q (w 0x189414a8bd31581 0x23c025896d08ee 0x9c0078103035a 0x14bc20c80af09be) (w 0x112c229896707fe 0x25d41dd83cb16be 0x2cac2d286c30d9a 0x15842b1854101a2)) (q (w 0x12e400d80870abe 0x112a057c31901c6 0x34607184d5100a 0x12c55083a5059d) (w 0x21c00d85630076 0x21c2af85610776 0x1b0c2d283110036 0x2d7c68385fb0d9a))) (q (q (w 0x137c22980270ac6 0x106406883cb0a5e 0x157c2b083bb1616 0x12e071801b010e) (w 0x183c2d5862512b5 0x2a5c4c48faf0c22 0x1654349885710ba 0x9dc1b2820d1086)) (q (w 0x1c6410281fb0752 0x378442140f3852a 0xea413b8365041a 0xff42ed820703fa) (w 0x237c14a871901e6 0x15040d6808f08ee 0x6c2d280870ac6 0x6c2af85610776)))))))) (q (q (q (q (q (q (q (w 0x114c013808707fe 0x9c188844b0832 0x14bc20c845309be 0x157c1dd83cb0896) (w 0x158c0578b731826 0x38c36186cd0096 0x21c00d856101a2 0xdbc1ae8918815f)) (q (w 0x16ac3128ac106ca 0x230c4af896d12ce 0x36ec057897112ea 0x14cc20c84df004e) (w 0x112c22983ff0a5e 0x12c60983bb0796 0x3445b986c30d9a 0x15842b1854101c6))) (q (q (w 0x21c00d85650abe 0x1594457404b8d92 0x1692057c0870036 0x1b8a068c01b0f62) (w 0x1c642708b81158e 0xab435240e38036 0x52c2ed83630bb2 0x38c06885a50dc2)) (q (w 0x2a5c4c4860f041a 0x218c42b885d0f46 0x14cc46c86250dfa 0x16e446b8c8107fe) (w 0x200c1e68b5f0896 0x1c7438c88dd0da6 0x237c26885410076 0x15841dd81650ac6)))) (q (q (q (w 0x12c00d80870abe 0x3ce137808e81c7 0x2eac66e86210162 0x33fc66084171e42) (w 0x2b5c2af83bb0ac6 0x15840718b2f0b4a 0x6c0258165010e 0xbfc6e8844a8207)) (q (w 0x219c5bd867707fe 0x1bf442b8977152e 0x52e31285ab0e32 0xd944148d450cb9) (w 0xffc5bd8ac1152e 0x1bc42ed83f30896 0x1c6418c814b0d22 0x14fa0bdc6250b56))) (q (q (w 0x2dec1ff8bab0dca 0x215c2398101152e 0x2b3c37e84bb1196 0x2bc26885410e32) (w 0x1b0446a88db0b56 0x59466188d70c4a 0x40c46c80e315ae 0x6c2b1804b11be)) (q (w 0xb7c0074205810e 0x3c3c46583650202 0x2bc2a087191ab6 0x59466188d70c4a) (w 0x40c46c80e315ae 0x6c2b1804b11be 0x9dc4634101810e 0x72410683a505ff))))) (q (q (q (q (w 0x2a5c2e3860d037a 0x16ac2d2885712ee 0x2b5c66188d70c4a 0x1b0446a810311b2) (w 0x13442b188df11b6 0xfcc37883bd02ca 0x1584597855f0776 0x1a44025801b010e)) (q (w 0x2a7a102c0e3040a 0x6ac40e82ad0726 0xffc2998b7b06ba 0x3c3c08088cb06ca) (w 0x1c641e782051ab6 0x18942d585a50e3a 0x2b5c66188d702f6 0x1b0446a810311b2))) (q (q (w 0x2bc07188db165e 0x237c2af85610776 0x594268801b0ac6 0x40604385410096) (w 0x81615683930615 0x1e8c465835d0356 0x2b0440e836506de 0x112c1ff853316f6)) (q (w 0x16ac312817b0202 0x40c46c8cc311ae 0x2b5c36085a511aa 0x1c7407188db165e) (w 0x158c46f84d10a82 0x157c2b083bb02ca 0x2bc025801b010e 0x3445c0889281c7)))) (q (q (q (w 0x21c00d85610646 0x8ec64640d189a2 0x29f44bb88290b4a 0x3c38a88c70392) (w 0x59426883bd079e 0x21c2af85610776 0x12c46c88d50036 0x356c67d88ca8203)) (q (w 0x237c2a087190202 0x2bc043801b0ac6 0xcf411a410381c6 0x277c1648ac9011a) (w 0x232c1b2868f06be 0x1bf46ad87030d22 0x237c2a0803b0e32 0x38c36385b5015e))) (q (q (w 0x14cc29785fb1bde 0x2e0c1f9844b0832 0x157c2b083bb0ac6 0x12c0b2801b010e) (w 0x2b24102868e8077 0x1e8c4c486e10d22 0x1c7438c886310ba 0x21c00d84d10ac2)) (q (w 0x12c46e80d101c6 0xd741648bf082f7 0x237c1b2836f1196 0x2bc043801b0ac6) (w 0x85c465420581c6 0x231c16489790477 0xa8c14e83930376 0x235c46a84d11592)))))) (q (q (q (q (q (w 0x1a3c1568def00e2 0x199410287010d22 0x17ec299803b0c46 0x176c0bd88df0a82) (w 0xfcc225852f0e32 0x15841dd85631706 0x12c0b2801b0abe 0x38c36385b5010e)) (q (w 0x14cc6ca88ca8077 0x3c3c0818d5b06ca 0xfc4080848f02f6 0x15841dd85410e32) (w 0x17742da80af0abe 0x237407186c711aa 0x235c01d88d90c4a 0x21c00d856311be))) (q (q (w 0x2344bc88c68203 0xab44ef820d0726 0x232c347835f1592 0x1bf46ad83650d22) (w 0x1064038817b1e1e 0x112c229852f0a66 0x23642ee86250202 0x1c6446b85b50076)) (q (w 0x237c26885610a82 0x6c0b280870ac6 0x1b1c46a88dd015e 0x188201dc04b01c6) (w 0x23a057ccdd01e6 0x1a1c29f89bf053a 0x3c8433380b1015e 0xeec5af83f31756)))) (q (q (q (w 0x33242d2855f0ac2 0x38c363803b082e 0x6c0258165010e 0x2b2458d889281e7) (w 0x17044bb8845119e 0x236460985dd0b52 0xec5af83bd01e6 0x237406886c711aa)) (q (w 0x59404385630ac2 0x1afc071801b0096 0x10cc5cc403b81c6 0x21c143804b936a) (w 0x34601d851714ea 0x206c071c3cb142d 0x145c043801b01a2 0x34601d8a750d9a))) (q (q (w 0x1a4c60b814b1bbd 0x145c04385410e32 0x3ce2ee803b09a2 0x237c50b85751a09) (w 0x29d4043801b01e6 0x236401d88d70a2e 0x235446d88dd01a2 0x34601d8a750d9a)) (q (w 0x232c079c4250c41 0x994275820d0746 0x1cbc13f88c70392 0x262437085db0cce) (w 0x218c42e87910f46 0x237c31186930dfa 0x1c6450b8c471aca 0x134404385410e3a))))) (q (q (q (q (w 0x16943d886cd11aa 0x29d45b98c97165a 0x40601d801b0a2e 0x169404381a51b81) (w 0x29d400d8b2d0207 0x2c4690414b8076 0x52c6878af504de 0x4041db83cb08a6)) (q (w 0x6c64b8b2d0b4a 0x29d45b988db0a2e 0x13dc45b41018076 0x52e15c834b06de) (w 0x72441c89d714f9 0x52c4658227118e 0x1bf4311861b041a 0x1d244bb8a330b2a))) (q (q (w 0x214442288470f22 0x16946b287b10dc2 0x237c608869319e6 0x150400d8719142e) (w 0x17742688517010e 0x40a0a5c03b11b2 0xec00d8a750a02 0x8347e188ca8207)) (q (w 0x72441c84eb0612 0x1e8c3c884d10e3a 0x19e40788aa482cb 0x134453a82b907de) (w 0x1c2c212417b8076 0x232c102c2270c36 0x219c0b288c702f6 0x1b8442888450f46)))) (q (q (q (w 0x177401d88db0e32 0x5ee043801b0af2 0x1e7c50f81db04d1 0x1c740e484eb03b7) (w 0x2102143c4d10036 0x5d2188c61b1c7e 0x45c46888af09ee 0x1ea43b58a0307de)) (q (w 0x1c3c1b283470f5a 0x11dc188820d0c2e 0x150450a834d1126 0x5ec34880870af2) (w 0xae4225818f0206 0x231c044808d09a2 0xf2c2298071050e 0x214457988330a2e))) (q (q (w 0x14042d287b111b2 0x2dcc06881010296 0x235446e801b11b6 0x45e01d8a750d9a) (w 0x234410684f70695 0x285423b82950622 0x23404481170e92 0x232c15c8287118e)) (q (w 0x14042d287b109a2 0x145c1e5845300e2 0x23540a581030af2 0x2dcc06881010d9a) (w 0xec46e88db14ea 0xc2208bc0870036 0x20342e1866f03b6 0x6c38e81c902ca))))))) (q (q (q (q (q (q (w 0x814463416589a2 0x15e40bd811702ca 0x114c3d880710206 0x14041e585a50896) (w 0x145c043801b0296 0x23642ee8b7311b6 0x1b3446a80d10202 0x1b2401d88dd14ea)) (q (w 0x29d4361803b14ea 0x122c592401b8076 0xee27e8cdb165a 0x17ec1ae84010329) (w 0x102043c9ed0f72 0x10633383fd0402 0x4a409580e11d99 0x406312860e81a3))) (q (q (w 0x2aa2081c2251af5 0xbcc07641178d7e 0x2f32098c131026e 0x6c4c9414b8c6e) (w 0x1c9c390896e82cb 0x5ee5d1894a82eb 0x656390872312d9 0x23420edce2b11b1)) (q (w 0x3f7c46942058eea 0xc461c48de2850f 0x3a1a18ac01b0fe1 0x724703434d854e) (w 0x18ec0dd43758036 0xf2633386650bf2 0xa1a1f3c4391651 0x6c4f144778676)))) (q (q (q (w 0x12ee72f88d88917 0x25d225fc1a50aed 0x3afc4a844c382ea 0x134614a8e86898b) (w 0x2dea0e0c3370381 0xed46734517880a 0x162610b834a8a5f 0x16464958727124d)) (q (w 0x181e4a487271289 0x189e49087291255 0x18a646e872711b1 0x85c5418729129d) (w 0x24fa337c33f118e 0x1fb233cc9490e52 0x1c9c4ad46a59456 0x1c9c7a746a992be))) (q (q (w 0x63c3b382868dc7 0x95e27b82568dcb 0xa1a38cc501142d 0xa94743471d9892) (w 0x1d5e28285a48e73 0x21e20cac1950985 0x38b2261c8850392 0x1e5c68e47638592)) (q (w 0x1dd600d878e8ed7 0x1d8e1af876306b9 0x1de649087251259 0x24b44928f9d0c19) (w 0x1e5c41d876a8ef7 0x235c28b88d88ed7 0x13144ab451791be 0x1e3e60785a4898b))))) (q (q (q (q (w 0x32723cbc19d0679 0x10cc52647b1866e 0x9fc34147c58872 0x256c0e489008d07) (w 0x3ecc7c389568fe3 0x201600d886a9007 0x3ada407c4ef134d 0x204e1bf8e711a86)) (q (w 0x33aa40bcb451699 0x2daa40ec37f10aa 0x3ae446b482b8036 0x20e631b8da89067) (w 0xd3e1df87a5069d 0x13221dfc01b1c6d 0x6c2cd44c98036 0x14ae00d852a8b37))) (q (q (w 0x149a294c01b0a51 0x6c26645278036 0x133e00d84ce899b 0x14b2265c01b0995) (w 0x6c223452d8036 0x1e9600d8998888f 0x2e9241dc01b16d1 0x6c5d3483d8036)) (q (w 0x210e00d89969083 0x2e4238fc01b0e3d 0x6c43748478036 0x213600d886c9097) (w 0x2a3a427c01b13c1 0x6c5fc48518036 0x217600d8be490ab 0x26a2431c01b1a9d)))) (q (q (q (w 0x6c65048678036 0x21b600d89ac90d7 0x17a437c01b172d 0x6c325405f8036) (w 0x1e1e00d87868c97 0x18222f5c01b0bd5 0x6c71046098036 0x220e00d8da490f3)) (q (w 0x28a22efc01b0bbd 0x6c21348918036 0x225600d8a10884f 0x33da439c01b10e5) (w 0x6c252489d8036 0x44e00d8112894b 0x30e2454c01b15cd 0x6c70748b18036))) (q (q (w 0x22de00d89aa916b 0xba45dc01b1725 0x6c033402f8036 0x2ee421a8c068037) (w 0x1bac67e40678cca 0x1f7c26648c1965e 0x2322405c80b11cb 0x191479e43938726)) (q (w 0x23a61518c9891cf 0x236a475c63b178d 0x5143c348ed8d7e 0x7fc5bb866891df) (w 0x34e43f048f1836a 0x86c46484cf0392 0x233247bc71b11aa 0x13343ee87d1088e)))))) (q (q (q (q (q (w 0x1f7641a859e8fa3 0xc3c26786731efd 0x1e345018a23100e 0xf0446481c904d2) (w 0x235446688cf0e36 0x2eac05749039c06 0x2e0c48184171e42 0x2b5c1cf88ed0b3e)) (q (w 0xea413f81ad0d82 0xeac1c98a4f118e 0x2be3628f070d86 0x2be05785f70fb9) (w 0x167c1d18cc11069 0x168a057c5a5015e 0x240e28785f7906a 0x167433085fd165d))) (q (q (w 0x19ac05786eb1206 0x79a057c6c311da 0x1bb455149038052 0x2bc37785a5015e) (w 0xf044058f7e815f 0x242e048827a9017 0x38cc2788c011f05 0x2df40f3802904f2)) (q (w 0xccc7c144f189ba 0x9dc71981bb0466 0x13c626e84f11de6 0x11f41a4874710c5) (w 0x232c46888af09ee 0x1bac467859f0a82 0x245e10688ed0d86 0xbe448b8d850de1)))) (q (q (q (w 0xebc1b281a5072e 0x13c4113839f149e 0x2df46008a79015e 0x9dc17b8278922f) (w 0x18ec110866305ef 0x13c65be84f1122e 0x1d2401a86c51191 0x153c1b788630fda)) (q (w 0x237c465847d09ee 0x23b41cf88d1115e 0x1b0c46780af034a 0x2354540858a922f) (w 0x162e467866b11a2 0xe8c1bc84dd0375 0x101468f491d922e 0x234410d88d708fa))) (q (q (w 0x162c270859f0a82 0x15c2288621119a 0xd7c21282ad02c2 0x2bc0d2835b1b46) (w 0x6ac47686c50726 0x2b822c5c9170d86 0x153c0e48529186a 0x22bc46488d508fa)) (q (w 0x1e2c52b88df11a2 0x2342493c71b04ce 0x23042cf85411b86 0x114c22883bd07fe) (w 0x83449380711c06 0x24741d4827f0b16 0x2bc1cf81ad034a 0x6ac47686c50726))))) (q (q (q (q (w 0x2b5c48b8ddd0d86 0x231c36188cf0d82 0x2aa44408662815f 0xccc1d283a10dda) (w 0x245c36280af0672 0x13c2057c8ed0cd6 0x2be36280af053a 0x13c646f872311b1)) (q (w 0x3a741bf83331551 0x8746008e9c8b17 0x89c079458b8b16 0x23066538e708ddb) (w 0x62a1e8c3d114b5 0x59442b418b819e 0x249e78985a2923b 0x166a494c21710a1))) (q (q (w 0xfc45af493189f2 0x24d611e861c9267 0x19a49bcf811b15 0x14645de49399e66) (w 0x124407780dc9277 0x186c31d870881bb 0x124623e882a81df 0xee464a85f50f31)) (q (w 0x3cd44f6463b876a 0x24f623e852c8f33 0x23724a3c2f10e21 0x16ac4b34335866a) (w 0x2576219841e92a7 0x3d124b2cd2b099d 0x25ae11782330116 0x25c61188bef1e89)))) (q (q (q (w 0x2aa24b9cdf11759 0x2b5c30d49779c7a 0x1af461b886292f3 0x54c0c5853892ff) (w 0x262e1f98bac8317 0x18a4c8c7eb0b19 0x39fa030c23100c2 0xd22031c68f1606)) (q (w 0x321a11fc245047e 0x15d464142458ac6 0x265e15c830e9327 0x2666320863716e9) (w 0x167c38289d9142d 0x26762b18f4c9337 0x8ba4d0c6c3119d 0x2244479406180c2))) (q (q (w 0x14a2117c7371222 0x1f7c425473788fa 0xa4611082909347 0x1bfa4d4c7df099d) (w 0xe1460649ab923a 0x26c66eb8846935b 0x2a340e88ef30121 0x1a8e3518d4683a3)) (q (w 0x166a4ddcb3b1099 0x2f9c46249c18a8e 0x272e56d81ba918b 0x8741bd828f1c35) (w 0x273e19983a8939b 0x26aa4e8c8191099 0x9da4d5c6250e46 0x3fa481c2791206))))))))) (q (q (q (q (q (q (q (q (w 0x369a000c0050002 0x162288453081e 0x2e7a07fc0db05a5 0x6a450b89d78a22) (w 0x278e722897693c3 0x9241298e6912ed 0x279e2bc85a093cb 0x3e024fec5490a55)) (q (w 0x15044f84a0583be 0x284661a830e940f 0x39c41778f7b0385 0x6e478e4a13843a) (w 0xe0c5c2870e9453 0x28b67568e269457 0x2c5a51ecba1142d 0x1152525ca3d05ea))) (q (q (w 0x67c49345d78bae 0x249e1918842833f 0x29362ec8d1308a5 0x128252ac1651089) (w 0x1a0c57a4a5b8d66 0x2ddc2fe46839a1e 0x351c6fd4a738c9e 0x214a53acc2b069a)) (q (w 0x3ab471e8adb0c6e 0x29de151866490a7 0xe4a4ddc4051375 0x296446e4a7b8356) (w 0x2a1e1988a4e94b3 0x236c23e84050a59 0x14b646688d111ae 0x29c42db8545010d)))) (q (q (q (w 0x2a3e69a8664810f 0x206a4c5c3b51315 0x168254bc6cd09aa 0x10cc6034a99906a) (w 0x10cc2254a9f9772 0x2ca43098bb89547 0x2a965b98ad70b6a 0x3e920b5c45d02d5)) (q (w 0x11761d683ab03fe 0x2abe36385b90bb1 0xff24fec14513f9 0x212a1feca170b3a) (w 0x2ac61e088e591ca 0x132255cc69310dd 0x11b451c447588ea 0x140401d446d88ce))) (q (q (w 0x72e23981ca8077 0x2c5c29c868506b9 0x14e2342c56306fe 0x334a51cc5371d42) (w 0x1d3230fc63f0c3e 0x210a3a6c37106e6 0x1b140174abd89da 0x24f63f5893c9583)) (q (w 0x184207ac0f50385 0x43c46849d193a2 0x2b3e36588c8821f 0x19fc1ae8b490a71) (w 0x2dda56ac6bf0d02 0x198a56ec2550e16 0xae44284adf9d4a 0xf561ea85d890a3))))) (q (q (q (q (w 0x3682570c7231095 0x18546754ae78532 0x19f434485b50942 0x92468746898d8e) (w 0x1ba574caf51f56 0x158c565406f80aa 0x9e40fb89c495e7 0x2ec39e4af9844e)) (q (w 0x2bee06b8f948177 0x1172580c9f516fd 0x2c9a581c3ab05d2 0x4be097813307f2) (w 0xfe6285851119b5 0x234a05cc1a70171 0x132a285c8d90e56 0x201451187a503ca))) (q (q (w 0x237c25d865c83cb 0x15d44d64b0991b2 0x26e64dc8950935b 0x234a49ac22b1269) (w 0x13a43d24b0f9d8e 0xefe39483be962b 0x1d1455580ab1391 0xeba055c84d100a)) (q (w 0x1ca44874b198542 0x1de2337ca830cde 0x237a313c627073e 0x7e44e547798e4a) (w 0x2a0e14d83ae9397 0x3e42664b1b835a 0x370a593c4e9163b 0x173c3334b2b877a)))) (q (q (q (w 0x112c2e88aa4965f 0x10461da8c970822 0x9f411287bb001d 0x8f23ddc37f09ae) (w 0x33ac631887502fa 0x10d460f4b3386fe 0xd742288e5117ee 0x39c413d8a4305de)) (q (w 0x2cd61bf89cd044e 0x350a59dcef50375 0x14d47b64b3d8d4e 0x298c0ca81ad1d52) (w 0x2b043628628968b 0x2da652c8ac09693 0x297c5604b6b8d8a 0x6ea5c9c6c51723))) (q (q (w 0x1b2c7f645358a6a 0x29840174b95873e 0x2d245b5839f172f 0xcac1948f989733) (w 0x2a5c6948518973f 0xe942d28a1d17ae 0x2e7e50a839f173e 0x28742d18d29142d)) (q (w 0x12c43884ba38b4a 0x2e961cf83a30da2 0x7f478b820b14e1 0xeec30080671b0e) (w 0x199432086cf165a 0x285c2cf8ba50cce 0x2e7c50a839f114e 0x82e5d181ad172a)))))) (q (q (q (q (q (w 0x1c4400588371471 0x14041f883a314e2 0x6b42ce8d291526 0x2e963c881829473) (w 0x2e9427b87ed0a51 0x2e9646588cf08fa 0x2e9e03888d111b6 0x235a215c42b11ad)) (q (w 0x14ac3f687490b12 0xffc46588d109ee 0xc5c1568ba708a2 0x3c12085c8c70216) (w 0x9fc085800d011e 0xf3c1e58667171a 0x15045d683f3079a 0xed451c859f161a))) (q (q (w 0x2e7c5d181ad0416 0x2e545cc88a7142a 0x23345a48b6b0d96 0x82e390892a8217) (w 0x189c5604589805e 0xb540e8492b9692 0x3bac79381bb151a 0x2c6c48b8589125a)) (q (w 0x42c14e8a4f075e 0x746560892b1692 0x16240dd8f491259 0x744194832f0656) (w 0x7465a4810b053a 0xa74194832b0965 0xcbe7758f2885ab 0x12ce14e82d51726)))) (q (q (q (w 0x1b140178d0f14bd 0x12cc0db81b51676 0x18dc59d44b3853a 0x11a614e81b708d2) (w 0x180454983f31d81 0xb3a48bc6670d8a 0x11a419789170d8a 0x12cc0d2866504aa)) (q (w 0xb5452783af0d9e 0x2d24085829d03a2 0x1b145318ac08217 0x9bc3dd831683a3) (w 0x3d7c0dd8ceb1c3a 0x6544e68e9d052a 0x16444e68f41005e 0xb5608586c5005e))) (q (q (w 0xcac0dd837f1d85 0xbc0ca8b451ca6 0x33741658c20862f 0x16dc08d80f30c2e) (w 0x389c13a83ab034a 0xc5c3678e9d0d96 0xb545a28e530b22 0x744017819506fe)) (q (w 0x47c1ae42cb8216 0x33740cb81f70596 0x9d471385b70236 0xeac74e81a50d96) (w 0xdfc72986cf062e 0xbc2c88195168a 0x1b1416a81d10216 0x12d4299857e823f))))) (q (q (q (q (w 0x299c31b861902fa 0x293c11a8d1b192e 0xd740dd805d0652 0x26dc2db8f5f19d6) (w 0x2e441bf86cf0a36 0xbc08f810b0c4e 0x37140b041d18d8a 0x6ec49a8f5f0802)) (q (w 0x3a2468d8637136e 0xbc52c8ddd06fe 0x42c0e881a50d8a 0x19a0e8c11f0d9e) (w 0x199436885fb14e6 0x1b142c480678cce 0x9d608f82a70d9e 0xa9c13a80671259))) (q (q (w 0x19e08f86cf0376 0x19c1bf89b71ee9 0x42c6ee81d10586 0x1f3c03341d1823e) (w 0x293c74e83791a8e 0x42c6ee81d1053a 0xe847ac4067823e 0xcac19481bb074a)) (q (w 0x169c08f810b00ce 0x19e365811f0216 0x1fa085c355024d 0x6e4720411f8532) (w 0x9d677c83ba83a3 0xb2e60f81d10c99 0xb5604683d91589 0xc5e1db86af1c49)))) (q (q (q (w 0x29c2194c4e70b35 0x15042cd432b9fde 0xa9419b83a6865f 0x1c9445a4401834e) (w 0x12ce2b58c8288d3 0x27022b5c39d138d 0x4544ca45898e4a 0xaf639082bc822b)) (q (w 0x2cda2d3c4390bf9 0xdf458045fd8e42 0x45e36281168c4f 0xf9a357cc051771) (w 0x81c47843e7876a 0x1f3e0dc88528f77 0x2792429c6c3152d 0x144c1fc48b5849e))) (q (q (w 0xb2e165864887f3 0x22c2195c0090655 0x1c9445d46498e46 0x6e390801a9163) (w 0x1dd2102c0030409 0xe144f147758006 0x77639481dc870b 0x284a089c1750225)) (q (w 0x6440684175844e 0x2ae39480aa81a3 0xdd20c8c7271151 0x1c8455c4375873a) (w 0xee281803a873b 0x3ba454c29d118d 0x6e41c240ef844e 0x44e36a8112870b))))))) (q (q (q (q (q (q (w 0xcba055c6d50155 0x954327432f8fe6 0x23c656a868e9177 0xc4a48bc08d0f4d) (w 0x14c2495c1c90bba 0xdfc1ae8b170d12 0x265627383be926b 0x2c5a049c0930065)) (q (w 0x67422e49c18d22 0xdb46de49c79b26 0x19a62fd866893c7 0x158c5ba8b1f0489) (w 0x19c22086d50966 0x279636a84b315e6 0x3a52509c9b70375 0x296251cc37f0d96))) (q (q (w 0x29c65cb802f0ac6 0x1aac62886d118e5 0x19c22086b31522 0x46a539cbf7162e) (w 0x1a140ad8a730d96 0x29c45cb8b6906fe 0x1b8e37188d88d0b 0x1a1431b8da91729)) (q (w 0x1b2c4f2468596d2 0x2da446e86290d0a 0x2db2342cb97005e 0x236c36888cf09da) (w 0x23740a280670d96 0x1a14468840511aa 0x3c9a4f2c6cf00ce 0x3d7c0dd8bdf053a)))) (q (q (q (w 0x232c1bf8a39136e 0xbc52c860513ca 0x346c0bb8b94936f 0x26dc46b8c310c6e) (w 0x694457802f14b2 0x5de5cb81ab1126 0x1014215c42b1195 0x188c31b88d70586)) (q (w 0xb0e46388d100ce 0x236c5ef86d11749 0x1c3c35582ef133a 0x23440d284410586) (w 0xbc52c85410d0a 0xa8c1d1827f02ee 0xa7446380771a6a 0x2e5c2c98cbf00ce))) (q (q (w 0x284a342c6650587 0x3c9c342870b0c86 0x5dc0178a590586 0x252a0bbc0671fa6) (w 0x2232161c9490e42 0x34ba342c88f0e42 0x86c53e46d18716 0x233c46e88d911aa)) (q (w 0xa3c57183ac933b 0x2464390891a936f 0x5ec39088c29237 0x4920bdc2c3028a) (w 0x14d45b449e582ee 0x5de0bb89e51fc2 0x14d64688f7311b9 0x22fa1cbca95072d))))) (q (q (q (q (w 0x1b8a461c8c30e4e 0x1c9c48c46e3968a 0x1b8c0174919922a 0xbe362806702ee) (w 0x1e92033c1ad18b5 0x24c446e41779e56 0x6ea371c8d314c2 0x3e9c330493190ea)) (q (w 0x279670086390cca 0x23444698d5911bd 0x69c0214a139126 0x11a021c1350266) (w 0x8844814a39833a 0x2c006809094e3 0x1de63bc88d294e7 0xc3c18682db0181))) (q (q (w 0x235465688dc8183 0x2a4627b8894951b 0x52a52aca551519 0xf042644a9593ca) (w 0x9f649b827c952f 0x14fa49bc08d156d 0x138a55cc53b1bd2 0x2b161438ac19b26)) (q (w 0x149a56ac3f31651 0x10640ab4315862a 0x2b8e63f8b2882af 0x702580c4af1a75) (w 0x86c2644b1f831e 0xf2c4de8b0a966f 0x2c7e58f8286937b 0x1d9a59dce911a1d)))) (q (q (q (w 0xdf47e54b45831e 0x10b47874b4991a6 0xc46b88471466 0x2da646c8a5911be) (w 0x199c5b489d51c7d 0x2c6c0dd8339040e 0x96c1bc837b0536 0x2ac25b4c365067e)) (q (w 0x2ac6467839309da 0x2d141bf8b691691 0x7046a383ac968b 0x2d160c78b450536) (w 0x2ac24c3c3ff130d 0x3972558c8930006 0xdbc44e4b4997da 0x29625b4c8cb09ee))) (q (q (w 0xc02f4b6b91da 0x1ede27b87b696db 0x13dc43187470069 0xae41a7474786de) (w 0xd7409d8490869f 0x1c8c001805f06ca 0xab44d84b759196 0x1b34467847d16ea)) (q (w 0x1b0446e8219069e 0x20d446885410006 0x236c4648573115e 0x237c39186cf0d8e) (w 0x236a5bac8d9142e 0x1b0446e854116da 0x2e3650b88df0d8e 0xebc1d583791a69)))))) (q (q (q (q (q (w 0xc6419188930356 0xa2a5c8c8dd1192 0xcc4449883b09da 0xc1d583ad1a6a) (w 0x213a5c9cb9111ba 0x224c145884f88fa 0x2e341b28b930356 0x296410c834f1196)) (q (w 0x236c5ba86c111ba 0x234436788c90d8e 0x22bc50b88df106a 0x1f941ce4b758ae6) (w 0x2dd446f85410006 0x1f9646d8a1711ba 0xc8c3f28a5511b1 0x23745ba80031126))) (q (q (w 0x236c50b821914b2 0xc645da47e59192 0x17c42283650dc2 0x236c00185dd02ca) (w 0x34d416681ba94ab 0x6ac6158e6306f2 0x1f9452a88d9171b 0x1504464834f1196)) (q (w 0x22bc46f883511a2 0x23745ba88d50ae6 0x236c50b821914b2 0x295636287e5805e) (w 0x233c23e8ca90a4d 0x1c0c46b86230d86 0x215c57087eb1e1e 0xc46c872302ca)))) (q (q (q (w 0xe4c50884909727 0x1b0c4648003119e 0x1e8c37688c70392 0x16dc5c983651e0e) (w 0x15043f28a551192 0x2b843f588551196 0x23440b2885711b6 0xc38f8749106a)) (q (w 0x285c46f88d90e46 0x15cc4578b7511aa 0x12443e6875e9423 0x183410686c3119e) (w 0x284446b84bb1502 0x21544658b9306ca 0x215c3a487410506 0x59438f88470fd6))) (q (q (w 0xc46c872315c2 0x237c41a88d10a82 0x236c2b988af142e 0x1f945ba88d50b6e) (w 0x149c65e82048f9b 0x233c1c9847d099e 0x232c5c686c311a2 0x1d2452b87df10aa)) (q (w 0x1c7c423884b10ae 0x23442a0800302ca 0x22bc50b88df106a 0x29543f288db0ae6) (w 0x380c1ba4a118f9a 0x18845dc88c7041a 0xc52540c8d51cfa 0x15040018a8107fe))))) (q (q (q (q (w 0x1b0c46888cf08fa 0x20d47088c0100ce 0x1f945ba85b711b6 0x1f345088a551192) (w 0x237c41a88d116d2 0x236c2b988af142e 0x232a18aca551192 0x233c23e874714ea)) (q (w 0x150418a80af0d86 0x285c46f883511a2 0x1f9446d8573115e 0xc563e68a551192) (w 0xf9c60d47478d7e 0x2a021f3cb750e8e 0x2a9436480f30c2e 0xd9436588c9035a))) (q (q (w 0x15046ad87031196 0x15cc45788df106a 0x188c18a866b16d6 0x1d1c59484390f7e) (w 0x2dac48e8a1716ea 0xc5450b80030cd6 0x6ac55847cd87ce 0xf9c46e88d50d96)) (q (w 0x2dac3e686c9119a 0x1d1c18a866b142e 0x1b2418a43e796ea 0x371c3e1827c8e8f) (w 0x27546ab8d0d13be 0x23723e6c8cb118e 0x30248eca7d0d7e 0x72448e83c7098e)))) (q (q (q (w 0x50c36588c90f9a 0x149c295813b09ee 0x15045dc86af07fe 0x15cc457883511a2) (w 0x235457087eb0cd6 0x202438f87a316ea 0x237c46c8723109a 0xc541f38003142e)) (q (w 0x2472060c747119e 0x2dd446a8acf0392 0x2364391884d1012 0xf9c0018a1711be) (w 0x2ec74747cd862a 0x111c43b816b080e 0xeec038849908c6 0x2d1a05dc7c5138a))) (q (q (w 0x356c11f852b00a6 0xdbc27b8a9104ae 0x7140e680bb1196 0x1b2c464891d037a) (w 0x233410d87cd118e 0x15043a388cf0182 0x15cc457883511a2 0x235457087eb0fa6)) (q (w 0x1d240b2885716ea 0x1c8c42688090e3e 0xc50b88df11b2 0x2baa05dc31507ce) (w 0x7140e6847f0286 0x26744678205110e 0x232435f86c9153e 0x3c3c017837106e6)))))))) (q (q (q (q (q (q (w 0x23442a080bb11ae 0x1fac2b988af106a 0x215c5ba88d515c2 0x1c8c426880902ca) (w 0xc50b88df11b2 0x21aa05dc31507ce 0x306001847d1062 0x13dc10b85071559)) (q (w 0xa3c46381d11196 0x93c12980c1005e 0x248a060c47d0492 0x15e406085ab175a) (w 0x3066ce85630aea 0x176c060806511a9 0x15043608a1707e6 0x93c1298e691b3a))) (q (q (w 0x36742b188d111ae 0x94c73488da80cb 0x268403280c1849e 0x23d423e897e80cb) (w 0x5ae48f89091166 0x94c124897900c9 0x2aac35e8d5480cb 0x2d3c23e88630fce)) (q (w 0x94c374870e847f 0x1f642674257849e 0x23441f3c47d10c6 0x8fc0b58bad077a) (w 0x3c1c1c988af067e 0x95c378869112f2 0x924017839f0542 0x1942ba85790a82)))) (q (q (q (w 0x158c12782530182 0x9240e840659b3a 0x232c12782531cd2 0x1b0c46780650d8a) (w 0x1b2435c870e80cb 0x15c412782530372 0xd6a032c0651b3a 0x2572060c35f15f6)) (q (w 0x1bc05b416b80b6 0x212c3f5852c80df 0x95e10b8894847f 0x283c01a8afd0d79) (w 0xe445a644078506 0x2f443cc447f805e 0x151463445078c6e 0x6b415546cb8016))) (q (q (w 0x1f1631489268e8f 0x11f42488c351361 0x180e30185a48f9b 0x2cb23f3c1ab13ed) (w 0x742e04831992a 0x225617a8946803b 0x7361e381cd0b8d 0x11f468c87d910c5)) (q (w 0x24261998e6e8fb3 0x247610a807906e9 0x2f1215bc0fb056d 0x1426284850f0d82) (w 0x1f5c5108ced0995 0x247e2bd8e288faf 0x251e48985ab1221 0x15aa4bfce6b11fd))))) (q (q (q (q (w 0xec2cf49d5842e 0x332c49983ba8077 0x111e3e984469267 0x355a2ccc599152d) (w 0x275c41a4a1193be 0x18dc61f814a9443 0x29561bc8f9a8297 0x3d4a540c3791b19)) (q (w 0x1ef422842098412 0x2a5e5ad86009523 0x235a552c2191519 0x1d7e46a88d10ebe) (w 0x132a556c02715b1 0x1c947d64acf8fbe 0x22c0814ad98e52 0x275c54c408b8012))) (q (q (w 0x195632a839c8207 0x20720cdc19b0c35 0x168a40ec37f1f46 0x311a38cc5a50e32) (w 0x2a6659685010c82 0x1bc257dc29b1585 0x3a7c17b42098412 0x2a1c0dd4afd8496)) (q (w 0x1a8c1d64a879a8e 0xdec0608d768d47 0x1474351819d043a 0x81c01c8a4e969f) (w 0x2a1e3338b4f150e 0x2a1c001851d1425 0x3002543c18f0de6 0x351c4818a4f043a)))) (q (q (q (w 0xbc54384dd0be2 0x81c0dd45f18cce 0x2a1e1d78b431856 0x25522f8c6670be2) (w 0x2d3e47d88a10626 0x2d225adce3305ed 0x41c54541a38346 0x11a2083c2270336)) (q (w 0x271c1ac4b4989ce 0x378c22e435986fa 0x32628980c8938f 0x2da60e3807504d5) (w 0x4aa2fbc9f70bed 0x139c26640a7814e 0x23454d4b6b8782 0x2aa4599887096eb))) (q (q (w 0x2e3601782271cfa 0x27122f8c29d0be1 0xc32013c02d004e 0x2cbc229402d8646) (w 0x13b458e4b2f84f6 0x2e4e1138b84963b 0x240a082c1b50209 0x2e563268c1f036a)) (q (w 0x114a5ccc19d0381 0x2e325cfc27b0b9e 0x197c17b4b8d86fe 0x16862b285a0974b) (w 0x19ea5d3c6f70ced 0x1a643bf82b508f6 0x18d4412881f1042 0x6412181f10cae)))))) (q (q (q (q (q (w 0x9ac2ef83eb009e 0x202438f87911e3e 0x10a44238283109a 0x1ad215ac5ab13a2) (w 0x10a62cf899b096a 0x17a23dc00310d9 0x1a4c4d5405f86de 0x195e08286668c6b)) (q (w 0x18dc6358b570a31 0x207e01783928d6b 0x2064387862309fd 0x16343c387e906ca) (w 0x27ba3c3c217080a 0x47c0e147e98ade 0x3aaa410c385067a 0x3004017893505ea))) (q (q (w 0x386c1ab83a9139a 0xed449d482586fe 0xc55e486d8c9a 0xc6446788dd0c52) (w 0x39c434883a91802 0xdfc4e68a8b104a 0x86a412c6c91126 0x1e843ef84cd0d8e)) (q (w 0x232400184ed0616 0x277c7bb889311ba 0x9cc4128a47055a 0x233c70d82250632) (w 0xdfc1d489cd1802 0x9ce364802f0726 0xd5c0dd86ab1269 0x9ea412c9cb03f2)))) (q (q (q (w 0x273470d882504e6 0x27344fa837f0752 0x39ca139c37f0752 0xa3c0dd8a810d56) (w 0xdfc139829d052a 0x9f413882e684e7 0x2ce2138c5b7044e 0xd6c6ba80571d16)) (q (w 0x2b0a173c37f044e 0xb9c00786cb0ac6 0x368c5c6861304e2 0x39c46ba822702fa) (w 0xdfc01784a1162e 0x6ec438829b04e6 0x2bea138c29d052a 0x18a411f42e7853a))) (q (q (w 0x6ac4368e850006 0x21c4467827305ce 0x1ac43598b93053a 0x9c4177835d0276) (w 0x2cd41bf82950376 0x9c45c2826f04da 0x9c614e82950376 0x6ba173c5d704f5)) (q (w 0x39440be82e70112 0x208456d82f5162e 0x89c4fa83ad0da6 0xea4017858b12ee) (w 0xb9e1bf827304e2 0x81c3698a4b0375 0x89c07a82e70cce 0xea4017858b12ee))))) (q (q (w 0xb9e1bf827304e2 0x8fa2ebca3d162d 0xc5d082bf14c2 0xbd409d85d7119e) (w 0x3d44fa882115b6 0xbc2c58977044e 0xdfc13982710752 0x9c42c586d305ce)) (w 0x11fc273005e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252047977019793419),(1,63),(2,1040451924674601102),(3,102816686538897),(13,309521584070576447957808676896),(14,7261360160768925175141195976376392),(15,130868802688602808906743815),(19,1058448728514551943),(22,93696215411453014768295958),(23,183),(26,11585073225236054728730),(28,15033934011),(29,9335110970919289053399),(30,810742501195522185),(32,596757224602989713222991478918),(33,534850550051423518200377278598),(35,96218878574749),(36,1058466323049701515),(37,8634116679520659103951),(47,37783396492987538264776733),(48,73148646149317538956542123),(49,74962403921718345767469234),(50,9335065929974877135021),(51,132506252148881),(52,16175169705),(55,505132735110898818910633697416),(63,132506654736553),(64,139099832058001),(67,189339732067392709682319730605414250553596916633141392),(69,8486434621845811880075),(73,510091144433862215064691474567),(74,117659959230615),(77,16175128745),(82,127005338452137),(83,693273020434100506016427982865),(85,343044839871536195209571239294080219758640),(87,1121528813467213953),(90,6826088033725415800972),(92,792717656788664456),(93,15101305032),(96,8043627195683057139855),(99,130869245464505973024653331),(100,136904298537113),(104,46524764912514075155380629188968103953),(110,329429556983314167756427346892381201023123),(113,9335065932723656450247),(119,76170997623352613364146330),(121,71032730812568866141847708),(122,626472622208523650349258973356),(123,136353804386393),(127,1089987120515678387),(128,13356005721448724906026),(129,8302021240245686837393),(130,8634125667475641458857),(131,9298240006267967332527),(132,130302598029450),(133,8080525187430506422427),(134,12618009843415447429145),(135,12618554794363924963398),(137,623994928667391393435467890744),(138,32340979549720044529565710),(139,1121499673859096746),(141,76473708765680674817933492),(143,132506654728361),(146,16174653600),(147,8080516174183870578843),(150,85770296336475),(151,66800678634040638034854036),(152,534854175943384603354314457224),(165,76473450479738995382894798),(167,9150580475388960710808),(171,986402131270672523),(177,119859250954395),(178,27717009470),(181,995415378242396303),(182,2039910),(183,136904298954956),(184,1499250),(186,626470808745773039090908127403),(187,5111677298569826727285816451121184),(188,103367622207080622914215958),(189,76171477202652687275352091),(191,15101264029),(193,11142887365099632590862),(194,102816552321087),(197,8117553784115227156620),(200,4464621029226359275576),(202,138555110064257),(203,8855504605810728960144),(205,9298240006267967348906),(207,15100780697),(209,123709487816849),(212,123709823328401),(216,13872496542762679066649),(217,222104838832168),(224,96218610139289),(225,626472622208523650349258932396),(229,13651540937845836177511),(230,13208332681419566800903),(231,810744151469572235),(232,9335142475223409205418),(235,131951059410991),(236,2535585960821670626636778223075368),(237,16107307087),(238,61149599567608196705159238151102537776),(242,4442229027421021012352150330933270),(250,8670983143871089336523),(258,8634058124473125273682),(260,75264635254997320633229446),(261,1117005965943611470),(268,138555109056627),(269,126457662332999),(271,74962293205220159091564751),(276,1058470171944280203),(279,6125867125761287662362824324538382),(282,1053943479552794762),(283,11879653422),(285,102261762416683),(286,8154375214670621786268),(287,1139528366019698860),(290,5132048863433349210006662137102540),(291,62476251402708055010567876863376916520),(299,4722848401019082498074),(304,85772108693537),(313,139104529899695),(314,8892344074404670046384),(318,932341341542989970),(321,3416435),(323,123155504037921),(325,1892438),(328,1058442131310518414),(346,174245177230202167180350143428537725829158),(347,93694961032858202682998803),(350,14020088512500382474269),(351,626472622208528145703354466485),(352,6789090952341407989849),(353,1135043460169998426),(354,927826745054322822),(357,73148867591322213893497014),(358,123706870669465),(359,623996742093032377854448730280),(362,8080642292017880490119),(367,986399381686542483),(379,8597218666330316988586),(383,96768433111086),(385,120410617364555),(386,616567288136508743590943850657),(392,136901345673373),(393,316949223900415307494430392345),(394,133056008265928),(395,1139547609620979900),(402,120409074057373),(403,103366442475665),(404,106390195037559124419862560),(405,113812742455435),(406,119857236893723),(407,15201112482629573869600),(410,139104395559032),(419,1414163272303001642),(420,1414163272302936090),(421,1414162721943142426),(422,136905372278944),(423,37783396492986988307603485),(425,16175136814),(428,842270997390508185),(437,14314948153214964662301),(442,4722830383870988599310),(450,76473708765659781815255213),(451,1414224295265525810),(457,117659959230487),(458,9335174031210683146397),(459,76170997515267322557137052),(460,11585118260682304167978),(461,94905289007684416478355482),(462,4612231017211466842174),(463,16980582641),(473,4237642504136466491769222900821201007961079848),(479,36574286124867380446691360),(481,103375480398456633684475911),(484,1121528814138458288),(488,9335092956520511103175),(490,8560329705973458714759),(499,284754017687187872767403073558),(503,11437499272096421175318),(508,9335142501614574313625),(510,76473118393306922014220424),(512,103365435662481),(513,132506251952273),(515,8458391268877788209022059355234330),(517,1414234198319259698),(520,132506923425997),(525,8486430115490425069607),(530,8043694750228364476572),(531,4722803382066447106074),(532,74962440810706742990872792),(533,70729023122680671581364238),(534,15100682333),(536,284758853980834193189330411567),(541,71032730812578761746538634),(543,990912328974688403),(547,1932087675817869326),(551,113813011087375),(556,8486484121854260568154),(558,103366174007456),(564,12987070831177165439005),(566,213311766036497),(567,1080987069428400270),(570,6936809416135599331503817682403334),(571,1121519464933883937),(573,544999334170386520),(575,9335169492971406205080),(578,34457559077345613054541842),(581,27717009467),(584,38689869393186286123597850),(587,133055739748507),(590,61479310120983581885907971940762877992),(591,990912328102273181),(592,139104597409979),(594,21270163250965454835942610632910028832),(595,8633913996085943459883),(598,136355885244596),(600,9150688561780017922200),(601,9335169527061702992077),(605,131957099831405),(607,16711950493),(608,1761382),(609,8486322008206566809616),(610,9298240005718076661856),(612,1540279456911474758),(613,1540279456911474710),(614,1540279456911376406),(615,1540278906820018198),(616,136900943093920),(619,103366643605651),(622,136905372336297),(625,123155772473377),(629,11437499272096421175334),(632,16913399937),(635,85768014356507),(639,109411771653779054783848495),(643,76473524293741836055969961),(644,9187537018329411272911),(645,16107962497),(646,136903761952921),(650,136901010129049),(651,109417084915129649931706447),(653,139104463233197),(658,4746653355894328173782950527434919),(659,1558296054712647754),(660,1558296054712647706),(661,1558296054712582170),(662,104581012674759272432328730),(663,1008927827197239452),(664,9003105606939358675099),(666,111834788881267204559659058),(670,990912328102002771),(674,119857237680263),(681,1837521980522823709),(682,76171182131347190535807123),(683,134702188298408),(685,129206508986507),(691,1139531116543705242),(693,11142297321521979711530),(697,123709890822301),(699,136904298463389),(706,4612208489316584243260),(707,58491143595836943550005854831098126368),(708,12987070831177367224352),(710,12765628834750780792858),(711,2596433184796258281169245700333590),(712,1117024662808698958),(714,14020088512500852293692),(716,103366958043226976719331361),(717,12987084341976316444704),(720,1013430327178428573),(723,1090001416650145997),(728,1010267275124060900622499700743),(729,73450951463264431780536494),(743,128106460790951),(746,1630433370859986986),(751,4722645732437975711782),(752,9150620988537844391975),(757,233104854622267),(758,7627077366491404415415201427030088),(760,8892339552660617142363),(763,123709756276889),(766,113643639274792352479641625),(767,103365905481785),(769,9150666052578712027296),(771,1117024663614005338),(772,63145347830456800377835441619514777626),(783,76473524266702093262626986),(787,102815881207961),(788,16644964481),(792,8707921672960638042284),(793,33853944816841031007174696),(794,37783396492999086156791868),(797,9335169526511544410281),(804,4612208498113751253054),(805,576493741612089370),(808,9298240006267967209642),(810,37783396492999086022819902),(811,8892384588107202551977),(820,1085497266058690729),(823,74962034901242087692312619),(828,1117015867520983130),(833,747792257178849425023782215718),(834,1135043455203942416),(836,139104530227387),(838,623995230898868868974619549850),(842,1139544860908814445),(843,6826088033726422458510),(844,213856219643910),(845,13651153627726985224245),(847,76171476923427309207920729),(848,36272091640008665385730100),(849,102816149667993),(850,12802319636722759286798),(852,1117024664419311718),(855,1035945575932559499),(858,76473708761182572614697112),(859,1139547061408850093),(861,134706416558269),(862,111829918476942290041921591),(872,139104530170037),(881,12987624843750588809241),(882,1008909682369298465),(886,71032730812568866141888668),(900,76171182131347188388020378),(906,120410416210059),(908,139103322169504),(910,8892339553209366544417),(911,28992077886),(918,120410415939723),(919,16175136943),(920,216055242899462),(921,91277847263391892178780174),(922,218254266155014),(923,12765664863547799822362),(924,136900540366993),(925,222652312666118),(926,224851335921670),(927,224853617901608),(928,3416427),(929,139104060407989),(930,3481969),(931,72543851008943722880893089),(932,3547451),(933,15100813336),(934,1747465378990456861),(935,216057524879400),(938,72846267097939447437983878),(939,123709487841433),(940,218256548134952),(941,1630433364417265706),(942,3318039),(943,111834272426527463511351346),(944,3514649),(945,8965964399368870363290),(947,103365838373009),(948,3318043),(949,8965964399368870273158),(950,3547421),(953,3318049),(954,2482304),(955,3187043),(956,16913268865),(957,896344759624742151614636867626),(958,990912328437547147),(959,218258695880776),(960,3318091),(961,139104396075153),(962,222656742391880),(963,5132053776805204168304699088691226),(964,13208332681418425950255),(967,1013431426622947485),(968,3547439),(971,74960226931168380869419165),(972,9335137998014074421417),(974,1761394),(977,3547447),(978,4722803382616941117472),(979,792729753027199111),(983,14020088509751603503133),(984,842269898684211353),(986,4612122917624927993888),(987,3164340652187347774002491088625686),(988,626472622208528154501192302766),(989,9298244509317503328425),(990,76171477306278366437531848),(991,76171477306278366437540040),(992,224306009833544),(993,113810661818503),(994,614090799499360025877607276569),(995,13651153631026661179442),(996,32039633624114613744893962),(997,11142315338119512449038),(998,3813556033751113162182670510907454),(999,9335137971623983227054),(1000,62262926728964229587714062),(1001,3514703),(1002,108202698242195238399959087),(1003,8376924879037196996799359030321174),(1004,284754017687192385712879280150),(1005,2596433184796295188168745448374294),(1006,123709756735688),(1007,3514711),(1009,8302021240799134081227),(1010,1117025763596148936),(1011,15101141145),(1012,9335038877586894831756),(1013,3514715),(1015,15100805213),(1016,8855473083357954695207),(1020,3514721),(1021,38689574245281106435366974),(1022,132505983885488),(1025,138554573062273),(1026,28186771518),(1027,3449191),(1028,3481959),(1029,255045270022387708618862878742),(1031,299610809242050439560963653672),(1033,626472622282310626644030046360),(1034,1837537373954220104),(1035,614090801971521016615671103632),(1036,3481963),(1037,74962293200719308108980422),(1038,9335034402026827432092),(1039,14362542103),(1041,7707632599820903830494030546501704),(1043,76473450479738993235148974),(1045,4722780864068645797914),(1046,1842038771873669164),(1047,1135030266030686301),(1048,8892389116998886039767),(1049,128657490829387),(1050,123709890977992),(1051,1103514963975757970),(1052,139104396075183),(1053,4612231017210124419128),(1054,4722645736836559159318),(1055,11342651537),(1056,38690090731581227435180057),(1057,4722911482202137542712),(1059,27918336062),(1060,63145794043468081231188187460934246448),(1061,28723642430),(1062,28455206974),(1063,316949224343263281998092230681),(1064,4722884429266077171738),(1065,8892384605702140387535),(1066,7708172398800220013494626989596701),(1068,13356375013869389955087),(1069,1053958323832209555),(1070,38690238400125353480118301),(1071,1914089222441812010),(1072,1058466873409659027),(1073,12765561280206010277917),(1074,9150598488137263218840),(1075,38689869460746876463071270),(1076,792726453888360590),(1077,4722888963654916128830),(1079,4722929496601989447742),(1080,9335133468024087371936),(1081,7140022261010161706786314215194656),(1082,139102986346675),(1084,4722848401019082522671),(1086,131955220938849),(1087,7416487435122425118868),(1088,130304208887976),(1089,4612122918174683807776),(1091,12766200854575686836250),(1093,109412029908202684592807978),(1096,4722830383871055749134),(1098,139102986379445),(1101,9298275989428407902297),(1102,4722884429816101527578),(1105,1013431426086076558),(1107,16980385949),(1108,16174686254),(1112,4612122915973915475997),(1114,76473745411448850015985837),(1115,4722911475605067776056),(1117,1135037413930401981),(1120,76473745650166568704114856),(1121,1117024659453255708),(1122,92369514078353),(1136,136345415245849),(1137,136349643120727),(1138,4722762847470307754006),(1139,132506722082989),(1140,136905372631213),(1141,132506923385005),(1142,2039922),(1143,27808651491857247890653213),(1144,73450582456313818746601626),(1147,4665464295146954218476022064865302),(1153,8486322025807343861928),(1156,136901748498592),(1157,62266173752288552179286150),(1163,932341891634372743),(1164,1117024661466521658),(1165,1135043458022514746),(1166,38689426612764127604891659),(1167,1139544310683238557),(1171,38690090862199910749888537),(1172,4722848400468722704410),(1173,2596448044912875701531488238821401),(1175,120409073991837),(1176,1139531664017686696),(1177,1058466323519627468),(1178,1139544862452310194),(1179,118211392954503),(1180,596757829582484924594895847593),(1182,15827824379233561034778),(1187,8634112156672665083962),(1193,9150638968851158327395),(1198,995415378242396298),(1202,1364638521352568854),(1205,1053956124741828779),(1208,1053956123936522411),(1209,626468390562259068386314674380),(1211,8929070911222122463402),(1212,136905037275306),(1213,2941231),(1214,8670987641972285980846),(1215,8634112154473641828406),(1216,9150621011629736509529),(1217,9150666047626010296409),(1218,783720353071489158),(1219,113811198713931),(1220,3449209),(1221,1053970420540760265),(1222,113809856544902),(1223,15034073232),(1224,15827788350986566361114),(1225,9335169527061703041229),(1226,36574286124867380379582496),(1227,93695994050526330417889302),(1228,76473450488742895968469198),(1230,108208011521560239842902054),(1231,129207784136843),(1232,2039894),(1233,23019388990),(1234,16107307105),(1235,3099395317540793450536),(1236,1932092074401251350),(1238,1139534414541709485),(1239,1058466873409683663),(1240,4722888963653842223154),(1241,1000370404307681665249976877096),(1242,127008023109834),(1243,96218878574734),(1244,8855446079355061403737),(1245,38689611206323248063561770),(1246,118211393167499),(1247,13892804747),(1248,139102986395765),(1249,129206509478030),(1250,1058448728514674830),(1251,136901815525536),(1252,7505115550093248009750285254524978),(1254,12550791341),(1255,136901815607472),(1256,4722848421910810181674),(1257,13892698183),(1258,91277847448039477437923375),(1259,123708548259985),(1260,132506990731465),(1261,12765583798204147130397),(1262,11142671185715952746510),(1263,1094477525801844870),(1264,139103321661585),(1265,114852675792886373519155245),(1266,1085496717980836020),(1267,1139534415279685789),(1268,1062978716488294539),(1269,139104596893867),(1270,139104396075240),(1272,15101296793),(1273,1139543212648317130),(1274,12416549017),(1275,123708548317337),(1276,1067482318196007054),(1277,136904298463385),(1278,12765583798203610259485),(1279,12684861564),(1280,132503500562592),(1281,3449143),(1282,1040445325121503367),(1283,15100747869),(1284,139102986403957),(1285,102814874558598),(1286,316941969902793790644325449754),(1287,3416379),(1288,73450914353572713774268550),(1289,76171477229708371443564576),(1290,16980385945),(1291,139103322218696),(1292,139100838338653),(1293,1139531116141191322),(1294,139103322202272),(1295,3481903),(1296,1013431426891325585),(1297,3449175),(1298,1035948325181448397),(1299,963870386218524806),(1300,9335174029561348718773),(1301,1139540460647653546),(1302,9335169527061367193785),(1303,139099966382240),(1304,139103053766856),(1305,3416445),(1306,98967926202540),(1307,123709823361177),(1308,96218878550169),(1309,11745337497),(1310,9335137995815923720368),(1311,12215238719),(1312,16175136817),(1313,12081045679),(1314,102816686686381),(1315,139100771729562),(1316,842269349062525062),(1318,70126220951337874474057905),(1319,132503769120943),(1320,18136064257745605194104854),(1321,9298244482926741102748),(1322,133603213615258),(1323,3416411),(1324,16913465473),(1325,1139540462392533173),(1326,968390482010407054),(1327,138555109933185),(1328,16644833409),(1329,136355549806721),(1330,139104395829424),(1331,1139544862318485692),(1332,1117015865105063990),(1333,113812742463633),(1334,132502762291357),(1335,139104395567264),(1336,71032878224385271357874344),(1337,113259563843727),(1338,136905372426400),(1339,16175169709),(1340,8892366571509669814442),(1341,1013427576117665815),(1342,13208413754460270542886),(1343,128650578813027),(1344,133603213615274),(1345,101166815117457),(1346,1117019166458519654),(1347,1085495615851724960),(1348,136905372786797),(1349,1058449279075877039),(1350,113648177664733993184927800),(1351,16175169716),(1352,623996742093032377856529334414),(1353,132505715417264),(1354,76473450479738995181469876),(1355,9150634525732052992160),(1356,1139543211977154775),(1357,127007485706375),(1358,16174678121),(1359,70730646945145091893354696),(1360,1116994424628682904),(1361,121509928083654),(1362,931007081019862647212843343928),(1363,972895727079022663),(1364,8929070911221921120426),(1365,3449203),(1366,13892771975),(1367,1053969871657287846),(1368,64684246648843011349078095),(1369,16174678125),(1370,132503567728809),(1371,118211392684167),(1372,8929210537655118545042),(1373,66196621656182437952249999),(1375,15101288605),(1376,1008905832602140705),(1377,131956429406352),(1378,123157450194977),(1379,83571004350519),(1380,15101165721),(1381,123709823836364),(1382,1135026963334570077),(1383,1932092624492707862),(1384,9298010295746184970396),(1385,990912328639144083),(1386,9150670557828144218311),(1387,2040035),(1388,1053913238821748833),(1389,102816753819802),(1390,130307833176253),(1391,1121528814205632688),(1392,235303877877822),(1393,74962293209726507833589975),(1394,9335169526511208865992),(1395,1085494515534741673),(1396,9335137998015013798062),(1397,1918659564040838266886),(1398,32340684347767820887670790),(1399,93469629595694),(1400,765690008891220007),(1401,1139534415481462988),(1402,1139543212648317098),(1403,96218677321870),(1404,1058448728514699406),(1406,616566985941785177053134708909),(1407,1139544862318485724),(1408,1085495068377948360),(1409,103366106898592),(1410,1139531116342493384),(1411,986406529451647123),(1412,111230473644551595707138096),(1413,118211393175753),(1414,139103322202328),(1415,138553499271261),(1416,1058466323049865370),(1417,16107962512),(1418,38689205310397431878516761),(1419,139104597278907),(1420,101166680899729),(1421,123707407589521),(1422,12618117929805699014681),(1423,1008902535140999201),(1424,15101239507),(1425,1094495120404332698),(1426,1058469622188753101),(1427,12618009843414642122777),(1428,1117025214578606280),(1429,60148302691345953974730774),(1430,123709622509772),(1431,8892262988718240293006),(1432,121510599188622),(1433,9334966834837874622625),(1434,626470203065373612714256285838),(1435,12618608887587232473170),(1437,1139543212647940271),(1438,76473745663680669208248497),(1439,12349341745),(1440,136904298913952),(1441,12148146336),(1442,102816082436129),(1443,17833685210871661313736710),(1444,106390084357094681826557981),(1445,8154442781860312883387),(1446,9150431837357522288792),(1447,41210611579739728238051669038187659302),(1448,9150598488137598763160),(1449,102815948423322),(1450,101166680875153),(1452,8855486591412219510928),(1453,72846377850447738093035693),(1454,977398780709625990),(1455,129207314800838),(1456,1139544861244612796),(1457,120410617782426),(1458,124807925784691),(1459,15101296785),(1460,91276187024893463522058247),(1461,103367622153040725921095702),(1462,563016481593065532),(1463,4612122917624525439038),(1464,693282995252667918627511648273),(1465,1859799),(1466,127007485976711),(1467,1135037413930541228),(1468,132503768924176),(1469,13356005721448725102666),(1470,136905372786864),(1471,103366442328217),(1472,123709622419609),(1473,1135039612953886941),(1474,134702725243050),(1475,12765709902292852490266),(1476,32947139645564275264667654),(1477,101166412464273),(1479,139100570255517),(1480,9150670551777742864441),(1482,594282856345906865302947627183),(1483,16644833463),(1484,96218610114713),(1485,102816686514329),(1486,139100570230937),(1487,8597115083538887467150),(1489,1139543211977072800),(1490,72846525437937515333279914),(1491,111830250518345513156714546),(1492,134705275699413),(1494,1053962173465329862),(1495,16174776489),(1496,11812470841),(1497,132506252026009),(1500,1035945575932575944),(1502,130307229155533),(1503,103365838348433),(1504,13208413754460270772294),(1505,1058472370632253645),(1508,16175169641),(1509,101716839465128),(1510,8707921672962785788108),(1511,8671005662968670707912),(1514,15100805209),(1515,15101239456),(1516,102816283861146),(1517,136905372827879),(1518,1135039612953886924),(1519,8633923006042299809964),(1520,9335151511563212128460),(1521,13892698187),(1523,11611119761),(1524,132503299317935),(1525,3911169165215450349574),(1528,132503232192680),(1529,1085459879911727257),(1530,9298280541963685781725),(1531,139104060407995),(1533,9335137998015349260457),(1534,12617777209),(1535,132504641470601),(1536,16711622828),(1540,11437526291494759424041),(1541,16175161517),(1544,9298240006267967611082),(1546,12616933425),(1547,114852565094406983399596124),(1548,792729753094414482),(1550,33853944816845430664527916),(1553,129207382008015),(1555,12349341757),(1557,132503701921952),(1558,120960977616923),(1560,1139543212648267957),(1561,9335169527061367455956),(1565,12617777201),(1569,8929066404873044705419),(1570,8154447280511064170674),(1571,132506990600392),(1572,132503768924305),(1573,1139543211708489904),(1574,132506990485703),(1575,16175136913),(1576,130305953980587),(1580,139100570198161),(1582,132503500464273),(1583,198465338834984),(1585,139100771664026),(1587,1089975025887764626),(1588,8929066404872709161106),(1590,1135039057157390433),(1591,8929215044004330766538),(1592,8929282601297611768013),(1594,15101296797),(1597,70729097265498520244568235),(1598,1085484072120484009),(1600,1135039612953878729),(1601,9335169527061703000269),(1602,599233709255209296722970951818),(1604,76473487400253688167121097),(1605,121510733349021),(1606,13577348635934797389872),(1609,1139544862318362829),(1610,132506923630797),(1613,139104060407965),(1615,1139547609687875765),(1617,1612416766616059942),(1618,139104396075113),(1621,15101263965),(1623,139104597278893),(1625,130306826453197),(1627,1139544862318100653),(1631,10805313552),(1632,136905372541104),(1633,623994928667413969166757707983),(1635,8486488679886760829128),(1636,1035947225669820618),(1638,1139547611231649980),(1639,8670987639222433071242),(1640,113809252556943),(1641,139104597401773),(1642,120410416398475),(1643,8929215044004330725581),(1644,986399382491603098),(1646,129207784562827),(1647,127007486197961),(1648,1058472920723677391),(1649,139100905898152),(1650,16980091048),(1652,13208413748962376736809),(1653,139100771729578),(1655,139104597278877),(1657,121510599155912),(1658,63140926257734053179022696360545189960),(1661,1094495119531794579),(1667,1135039612953886923),(1668,623996742093032377856999153864),(1669,132506990731433),(1670,1094477525197996179),(1671,139104396075184),(1672,129207314800733),(1673,100067437764751),(1674,123707676074137),(1675,113812943519879),(1676,12618090910408166268950),(1681,1139531664621772981),(1682,9335137971074227364009),(1686,139104932864160),(1688,1139531664621740208),(1689,1139544312226742453),(1690,16174710961),(1691,13872496542763753201720),(1694,2332704912893443004169322554933273),(1695,14020088509750865256508),(1696,134702792351904),(1697,9335151511563211866289),(1698,12617973809),(1699,12685107368),(1701,37783396502006285545832488),(1702,8670987648569691291822),(1704,927841588460920886),(1705,1080987068086222902),(1707,1058448728716075162),(1709,114852675792881974466011165),(1712,132506252083360),(1713,11585037196439035723823),(1715,102816485294234),(1716,1139540463198052540),(1717,986391685037899933),(1718,316941969865886788397945847837),(1719,1049465718582927530),(1720,139104395657389),(1721,792729753027223687),(1722,1058449279075868826),(1724,981904030141407378),(1725,8486322025257252274310),(1727,896312544523829383),(1729,120960977551507),(1730,9187564045425740357849),(1732,614092012594657280801826586802),(1735,102816485294240),(1736,103366241026201),(1737,12147990681),(1738,1094478076094660755),(1739,117581244339748101895807014),(1740,932341891634348177),(1741,981870491076845706),(1743,1049465169229701254),(1744,1040428282691272873),(1745,103366643761299),(1748,16175169711),(1749,85771571437601),(1752,13651113095330338922551),(1753,1103514961828012178),(1754,132506990272685),(1756,15975159617400802197518),(1757,98416425255046),(1760,1135028616763613340),(1763,113811198722191),(1764,32340979549718945017839630),(1765,8634085135073625366571),(1766,1135039063399309484),(1767,267427389981714203185978359822),(1769,1058470171944542378),(1770,3911169165217732329512),(1772,1013431426891849881),(1774,132503702012077),(1781,8486511180284925698087),(1782,9335146996416699236506),(1783,9298244509316563935374),(1785,1049465171377447046),(1787,1035947225669755014),(1788,15717511525130361974661126),(1791,136905372827849),(1792,129207784546474),(1793,113259361722383),(1794,1008919575893254240),(1797,15033311311),(1800,1085496717980688557),(1801,16107962574),(1802,1035941171577012321),(1803,16107815009),(1805,846779546095444138),(1807,6936818043812968784040),(1809,136904298946720),(1811,9335169527061367193780),(1813,9664602191),(1815,123707676098705),(1816,131952201146465),(1820,15089981652178473156648),(1822,102816753819818),(1825,96768768532615),(1828,1139539913509036205),(1829,842269349196808334),(1832,128657693171867),(1835,1053939631262097546),(1836,132505983983792),(1837,224308023312483),(1838,123709488201888),(1840,8634062630277010899082),(1844,1139547611231781052),(1846,684626315781611544),(1847,102816686710944),(1848,9335151511563211866284),(1851,139104932864145),(1853,6899879516919020281999),(1854,1058470170803527855),(1857,9298172442926029996188),(1858,1139540463198101691),(1859,136901010202784),(1862,1121528814004240556),(1864,132503232192687),(1865,1053944579802652841),(1867,7969898747490334834833),(1868,15101264017),(1869,9335169514413695025309),(1870,139100771778736),(1873,132503769120814),(1875,9664471119),(1877,74962292980016535538368664),(1878,139104060121269),(1879,1139547607473193129),(1880,132506721837225),(1882,136905372369068),(1885,1099002567986659442),(1890,13355929156955920621615),(1891,138553095626845),(1892,15101264025),(1893,8633913992795529773222),(1897,1499222),(1903,136901748301977),(1904,83571004678233),(1907,1117015867252736089),(1908,16107815056),(1909,139100570378413),(1910,1035945026109628550),(1911,131953275035745),(1912,103366442475617),(1915,139104596238397),(1918,88520954617953),(1920,1892466),(1921,128104850071694),(1922,8634058125027780444298),(1923,136904298692761),(1927,14020088508102268911676),(1930,1139545409590984885),(1932,1058466322848276625),(1933,129207314800775),(1935,13208386729564038815782),(1936,129207314800782),(1937,9150431837357253959832),(1942,16175136948),(1944,8744810635517526139046),(1947,8892384588107202551974),(1950,132506990739629),(1953,10805452879),(1955,1139543211641364653),(1957,13825745009),(1966,1062978719843836079),(1968,9298249016208954138736),(1970,9150688575524651630772),(1974,1139509673046835345),(1976,9298212957725321977899),(1979,932341891634348167),(1980,136901815558313),(1981,1121499673389293740),(1982,96768164479022),(1983,108202661326189092844003375),(1984,932341341542989959),(1988,83568722632727),(1990,1139543211641512124),(1991,4908922536848503224489126426689708),(1993,9298140877039728304144),(1995,76472675473257231524511897),(1996,1139543208956919976),(1999,111829881506892948957519927),(2000,1824007880823758854),(2004,108203104088588605979025455),(2005,76473450479738993033724076),(2006,1053910490579599466),(2008,1139544862251368629),(2011,8855491099955487432747),(2012,139100368928921),(2013,1080963428250927248),(2014,132503500431505),(2015,102815948341393),(2016,139104396075177),(2018,101166345355421),(2019,139104396050605),(2021,85772108308513),(2022,1139543212648358057),(2024,16980517037),(2029,136900540342417),(2030,101166882201745),(2036,9298140877040802078813),(2037,132503768899729),(2040,1040451924875927691),(2044,72846414689906435691167920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc11f821d03a1 0x2c54469423f805e 0x1ba44f542719126 0xea40dc824d1c4e) (w 0xdfc01781d10492 0x9243538f2284e7 0x9261bf802f13d6 0x224c46e87c51191)) (q (w 0x1a9c44988dd09da 0x204a173c8cf0d22 0xbc51f82e70d7e 0x2d32173c273047e) (w 0xbc1d583ad116a 0x3c8a2c5c1b906fe 0xbc5fb8ccd032e 0x187a2ebc1b506fe))) (q (q (w 0x175c0be82e7047a 0x2d4c1ad858b035a 0x9cc11f837f0492 0x187e4d68ac885cf) (w 0xb9c1cf8aa11bb9 0x2372173c02f0c3e 0x2c4a30fc8d3132a 0x1a9e1738c2b1f7e)) (q (w 0x187c2a08f471349 0x63c17388cf11a6 0xcec18c86a7034e 0x1a4465b8b128c3f) (w 0x69c173837f0c3e 0x1a04387461f8d4e 0x187c5228e9d04a6 0x228230fc27306fe)))) (q (q (q (w 0x1a9e3d288fb1082 0xc35387a512a9 0x39a42a08ee714c6 0x35c415082530bae) (w 0x8fc01788cf1d3a 0xab42c5818f05ce 0x9cc30f824906b6 0x1afc19e424986fe)) (q (w 0x187c12481b50372 0x1f32124c02f04e6 0x6bc2b788d10a16 0x28fc2a088db06fe) (w 0x2cac4684253805e 0xffc129856307fa 0x236c1cf88cf0c32 0x8fc1c98ad70a82))) (q (q (w 0x80410187050d22 0x9240dd8eaf054a 0x1afc0178aa908ba 0xb4a100c6b106fe) (w 0x8045ef8231001a 0xdfc01786b11552 0x80635f8249047e 0x23c2ce8b311585)) (q (w 0x8ac00582a50de2 0x3abc0ff820308ba 0x1afc0dd8aa905a6 0x804738802f047e) (w 0x94e1cf837f0492 0x14bc1ee8033001d 0x8ac1ab8ab908a2 0x1882139c0950c2e))))) (q (q (q (q (w 0x1b040f182731666 0x6b40d080b10166 0xb1c74e83ab032e 0x1afc12981b705d2) (w 0x128411f802f15ae 0xdfc12482011ce2 0x32c07540b3873e 0xccc17d40eb896e)) (q (w 0x1bc42ce81ae832f 0x3abc0ff8203054a 0x5f407581970376 0x2cc1ae835b138e) (w 0x2ce124837f0402 0x3ae4a2872b127d 0x65e4dc84e91cd9 0x234c0f1c6e70b3d))) (q (q (w 0xa941cf8b17134a 0x2cc64f81bb1d5e 0x3eec74e40b38492 0xdfc0178aa912ee) (w 0x94e01788168403 0x2374314892b11a9 0x28fc44988c911b2 0x2cc11f88cf118e)) (q (w 0x2bb446b4273805e 0x1a24038868304d6 0xef410d86d308a6 0x133406f80e10026) (w 0x1f7c5b881290256 0x1e7c3d08a1f0ec2 0x2e4427681c9061a 0x22bc19a887711aa)))) (q (q (q (w 0x28fc1c988931192 0x233c0c781a5118e 0xbc0598249047e 0x1f3c5a6401384e6) (w 0xbc13980130756 0x4e059823f06fe 0xbd417489350da5 0x6b406fc3ab169a)) (q (w 0x2cc1bf802f0026 0xdfc01780de8027 0xb2449a40df8166 0x17745a740e18d56) (w 0x25546f5894d12a2 0x1a04369412994c6 0xb9e00988d28543 0xf762ed8c4f10ed))) (q (q (w 0x72417387290626 0x233c1398003118e 0x1f3c0dd42e7847e 0xaa462783a9040e) (w 0xb9c442431386fe 0x92411f8313111a 0x9a2173c2730166 0x1e8450f8761014e)) (q (w 0xcd4191830d0f3e 0x27409540a78392 0xc8c18687a10ec2 0x23540e480a7066a) (w 0x231c0c7824905ce 0x3b9c06f82730006 0x207c11f80130166 0x2762a089c08027)))))) (q (q (q (q (q (w 0x2322009c0131125 0x4e00980a7805e 0x2f7c0e182ef1ce1 0x4ae04d81ba81bf) (w 0x1f7c26683bd155d 0x2f7c156830b0f42 0x1a0407a427397f6 0x2392173cbdf1ce2)) (q (w 0x28b430a85d9077a 0x298c17386c712ee 0xc640fc820704e6 0x28fc1bf82a50752) (w 0x15041384273805e 0x6ec0c782f5162e 0x2cca138c1ad14c6 0x31142bf42e78c2e))) (q (q (w 0x1c3c52d843305de 0xb9e1bf82e717ee 0x163c4688f211c2d 0x3a7405888d3115e) (w 0xdfc53180df04e2 0x38446d8a3f0342 0x3b9c1c982730376 0x4c053818f035a)) (q (w 0xbc467823f0166 0x1f3c1d442718492 0x9cc0dd82710552 0x233c0d68ee70726) (w 0x2cc124823f06fe 0x9c60538013005e 0x2344427809d0fb5 0x224c530833511a6)))) (q (q (q (w 0x8fc46781af1d36 0x9c40c780a70492 0x27646d80b31dce 0x1a443eb832f162d) (w 0x4ac070809c84e7 0xbc1c980130492 0x1ad42148a66813b 0x27436380b306fe)) (q (w 0x158c4b943138026 0x1e8c5c8830a865f 0x227c27689488853 0x133626684cf08fa) (w 0x285c1fe80230081 0x1f8426683bd155e 0x158c250865f0852 0x3a7449882ef029e))) (q (q (w 0x9c446781b70f9e 0xbc1c980a70006 0x27400986c711b6 0xc4c5ef82ad0166) (w 0x3e3c1bf823f0492 0xbc363831317be 0x4c124823f06fe 0x237431488408083)) (q (w 0x2cc46782ad1126 0x27605380030082 0x46c359861718dd 0xdfc2b18b611d0a) (w 0x23444d181788237 0x46c44988dd0c52 0x2f7c1ad86c711b6 0x233c0018393013a))))) (q (q (q (q (w 0x2cc124823f06fe 0x2760208013005e 0x10404e82711625 0x64c13983be8083) (w 0x224c46e88d3115e 0x29c4678e9b0726 0x38446d8319030a 0x3b9c17a8b170a82)) (q (w 0xbc5a687cf14c6 0xdfc02083ab0166 0x1244468409d847e 0x6144678a63013a) (w 0x4ec3e780e111b6 0x2c5c2a08adb047e 0x2cc0178b4d05ea 0x2761bf80410756))) (q (q (w 0x176474c83cd16b9 0x4c2a281e1142e 0x17472b861504a6 0x15e47568e3d15b6) (w 0x180c17a8b61162e 0x2d343e783ad03fe 0xdfc02083ab005e 0x4e04e80b3047e)) (q (w 0x9a450f8a611099 0x18dc17386188083 0x345c7018040813b 0x3841cf8545057e) (w 0x7dc0dd82ab03c2 0x231c31381bd1a26 0x3a7413f802f147e 0x27d41d581a70356)))) (q (q (q (w 0x4c11f837f0492 0x15141ea82be8083 0x21fc58080428167 0x197c2ec80b3144e) (w 0xd5c43a82ed1456 0x384369809d17be 0xbc1cf82a70376 0x1040d58e9d0c4e)) (q (w 0xdfc12489f50756 0xf7a04ec013047e 0x176430b898508a2 0x2ce36980df1552) (w 0x267c04784531585 0x2f7c1508e708237 0x2cc36383e30236 0x21fc22a8ac28167))) (q (q (w 0x3c6d180cb0c2e 0xed4326899f011e 0x11ba059ca270166 0x1744c28e570c2e) (w 0x80c7dd80b3022e 0x1c1437840b38556 0x125428686170a6e 0x45c18b85a71cae)) (q (w 0xaac1018fbb0d7e 0x8fc1bf83ab034e 0x92400989f51d3a 0x2c1441b8b168197) (w 0xbc36983d51462 0x1c1429b41178016 0x185c08b8935095a 0xaac1018fbb06ae))))))) (q (q (q (q (q (q (w 0x2400585450196 0x6ac0d380410166 0x27401786271d3a 0xdfc12489f50756) (w 0x2c5a08bc013047e 0x2aa43108681047a 0x189c017811706b6 0x3a7411f809d1f76)) (q (w 0x9244fa83ab034e 0x37a08bc01306fe 0x45c5ef8e710d02 0x2400585450196) (w 0x3a74313802f0166 0xeac02081a70356 0x8fc1bf824913ea 0x36ca020c09d0026))) (q (q (w 0xeea04ec0d70d02 0x186429984330a5e 0x1c3c25a809d17be 0x189c017804117ee) (w 0x9244fa83ab0356 0x106009823f06fe 0x3a7471389ed1f75 0x9244fa83ab034e)) (q (w 0x2ce009823f06fe 0x2cc31b86150401 0x16e456b85b70b92 0xeac0d380410d12) (w 0x8fc1bf824913ea 0x12bc02140418026 0x242bf852f0222 0x299c3208e5700c2)))) (q (q (q (w 0xbbc16382ed0942 0xa9c69a893101c2 0x1046318a471626 0x3a741d581ab034e) (w 0x924009862713ea 0x4e017837f047e 0xe7c7db872b1b95 0x2b62020c8c70cde)) (q (w 0x2bc4fd40438e56 0x233a030c043129e 0xdbc3618a5101f2 0x7242bb88bd028a) (w 0x250c36088a512b2 0x3eb415c8e2300c2 0x23fc36a88ed015e 0x258c021894f005e))) (q (q (w 0x2ce361801280c3 0x10448787251ee1 0x10646b821704b6 0x192065c23b11ad) (w 0x7fc0dd858b0a0a 0xeac1d689770592 0x32c1bf801319d6 0xeba032c20d005e)) (q (w 0x363c0dd82a70f76 0x13c2065c1951856 0x1bbc03283af1a6a 0x242410680650196) (w 0x32e032820d0196 0x168a06fc2a71569 0x82c49640cb8196 0x32e06585a481c3))))) (q (q (q (q (w 0x1e843ef8bd51a31 0xf1c00f880c822f 0x21ec03a8037039a 0xc7c15d806715da) (w 0xc3418783190636 0x85c38d80f9022e 0x27ec44c401f8392 0x23b4711890d003e)) (q (w 0x7e10b89111236 0x251c00f8b41119d 0x1c8c48a88ed0d82 0x32c2538f711236) (w 0x235c10b802f00ca 0x38f40ff81ba803f 0x297c1bf83ab075a 0x2aa201bcc2b14ea))) (q (q (w 0xdfc51483ad167a 0x10401b880314c6 0x7e106802f003e 0xde40180b314c5) (w 0x2412020c0b309e1 0x19601789010e4e 0x204c675809d18c5 0xdc0d58041032a)) (q (w 0x232c00f820d005e 0x258201bc8d7042e 0x25da020c94d0e4a 0x4c1bf802f0d92) (w 0x221c0e486a480cf 0x2c2c46a88d11c06 0x1f9436685410ac6 0x34d436489311666)))) (q (q (q (w 0x377474e827f054e 0x33ac631813b00ce 0x2bc4658a590026 0xdc053871b035a) (w 0x83446b8217003e 0x1de2033ca61003f 0xdc033839f003e 0xde021894e803f)) (q (w 0x10e2b5897b1f51 0xbc47d8725120d 0x1b0c26388ce80cf 0xa0c2d5867b0b8e) (w 0x280c18788070f16 0x72438d856b0f1a 0x10403388ed00eb 0x9fc1568a5f0d82))) (q (q (w 0x19e1cf8a608083 0xde00f80370082 0x10603884531c05 0xc2c0e484c10725) (w 0x224c50183230612 0x99c3c688c911ba 0x9fc017871b0082 0x2760d5839f0552)) (q (w 0xe4c46a8b2d07a1 0x1c6c184830b0392 0x32e01788c90356 0xf5c363801305ad) (w 0x99c2b58e0311aa 0xc8c065879f143e 0x1c6c46488dd1126 0x6ac1cf82ad005e)))))) (q (q (q (q (q (w 0x13dc507834a822f 0xb1c06588cb0f36 0x9fc154809d022e 0xc8c5b088d1034a) (w 0xe7c46e81ab1126 0x34d401782ad1192 0x15d43208716813b 0x2745e583aa8197)) (q (w 0x155c01b801f0196 0x34d204ec2a70546 0x1c8448240cb85d2 0x2bc52c4117920e) (w 0x27406583ab0237 0x2762788037806e 0xb441998e2f1f75 0x96c314802f167a))) (q (q (w 0x18a2065c09d006e 0xdc06580130d86 0x3472b40cb813a 0x350c5148aa91b66) (w 0xb420a7cb3d005e 0x298c59e814f1452 0xdc12d802f0196 0xe147c74037813a)) (q (w 0x276174802f05a2 0xea41748ab51f31 0x1afc53140cb806e 0x53c05982d0829f) (w 0xba401780cb14c6 0x272065c0370752 0xba401782d10166 0x53e35f8628813b)))) (q (q (q (w 0x19ac0a788ed1d55 0xba406581ab013a 0x96c01783ad0752 0x2bc278409d806e) (w 0xdc1d6877914b2 0x53c1684037813a 0x13c4175802f06fe 0xd346a3409d806e)) (q (w 0x2bc476866b05a2 0x27401b82eb005e 0x45e01781168197 0x14e2065c0cb14b1) (w 0x1fc46a414f8ac6 0x1eac50f856b030b 0x232446581bb068e 0xe3c69a8365055a))) (q (q (w 0xdfc175801f013a 0x64e065802f006e 0x224c1de89e10081 0x235419186dd0b8a) (w 0x1c6c12f807f0612 0x235203fc02f1192 0x1fc08a81c90136 0x1eac3d488091406)) (q (w 0xcd446581bb068e 0xd9415688c911ae 0x7c04e838f1a6a 0xbc01b837f05d6) (w 0x1a203fc1930196 0x1fc033409d8e0e 0xb42065c07f0ef2 0x298c401837f0d7e))))) (q (q (q (q (w 0x1fc06582eb005e 0x2bc6b04037806e 0x232203fca590ef2 0x32e017816d0392) (w 0x10141de844b11e9 0x18442e388f907fe 0x23fc47e897f1c46 0x244a0c9c8ed005e)) (q (w 0x6ec60080611cde 0x143c58085a280c3 0xccc1d582f90de2 0x23b402185db0376) (w 0x201c0c9806102da 0x9943c5878d0e82 0x194c38d86c10196 0x9fc08d82a3054e))) (q (q (w 0x10e00f807f0ef2 0x1864b4872112cd 0xdc12d8d4717bd 0x32e03f82a3054e) (w 0x5b654b8b830b45 0x64e46d86c9119d 0x1de408d82a702d9 0x16320b6c04300fe)) (q (w 0x20d42b982c302f6 0x1e2c52b85a30a82 0x46c38d807704ce 0xaa4342801f04fe) (w 0x32c48d806100fe 0x1de40b68c810086 0xcc46138dc8839b 0x12c5a8817b00e2)))) (q (q (q (w 0xeec41a85731662 0x3842d28bd70b46 0x246c0b68c81039a 0x10c0dd80610196) (w 0x9fc15382a30236 0x2592021c77900fe 0x23246c4856b08e6 0x1c14333827f11aa)) (q (w 0x31341f98393119e 0x2eb419783bd0796 0xe7c01b801f005e 0x15d45648a170ac6) (w 0x10aa025c8cd0086 0xfc4225804107fe 0x2f7c3888b2d0962 0x9fc1d186230c82))) (q (q (w 0x167c33386611f8e 0x96c5d18a1516ce 0x2334021839f006e 0x2a642cf40618096) (w 0x1b4c2fa81ba80ff 0x18c3888caf0716 0x1fc28c84b10952 0x18450a859f07ee)) (q (w 0xe7c01b802f0096 0x19c021404b8086 0x199a025c04b00c3 0x19e2f983cd149a) (w 0x4a03fc51b17bd 0x6ac19e40cb8d92 0x38601783ad0752 0x2fc4699811b873e)))))))) (q (q (q (q (q (q (q (w 0x1b1c47b416d9a66 0x33c17d83930632 0x18c23984931592 0x2d842b886c9119e) (w 0xbc0dd86ab0da2 0x1904321839f006e 0x12c220806102da 0x46c030416d8086)) (q (w 0x34c4021411b8086 0x13dc3c388d6839b 0x10c20f0c04b0086 0x25244a0889f0646) (w 0xbc0f088f91286 0x7863118043073e 0x7840fbcbdf1195 0x15e43828a3d1592))) (q (q (w 0x96c0e685410ac6 0x10c3208643006e 0x5b446d811b00c2 0x235c27f88d08237) (w 0x380c133878b0e82 0x12c220801f0e36 0x46c154827f0c46 0x2cb43598244839b)) (q (w 0x7862b18b610b3e 0x21ec20280771b9d 0x7840e68913121a 0x9fc1548bdf0376) (w 0x188c32186410236 0xdc00f825b0e36 0x18402584410086 0x146c0fb411b82da)))) (q (q (q (w 0x5b4021803704b6 0x7860d68c48839b 0x295c46884f7110d 0x9fc70182670f16) (w 0x158c35c8ead0752 0x35a438788a70a82 0xe7c00f871b0e26 0x1840f0804b0882)) (q (w 0x5b408d81cd0086 0x285a08dc04319ca 0xa9c0308add0cd2 0x1f420b6c0430236) (w 0x233c1c988330436 0x2b242cf84e109fa 0x736220802f0136 0x164c03b8cbf0b45))) (q (q (w 0x7840e6827483c3 0x46c15380610096 0x274021816d1926 0x61204ec0430236) (w 0x1b241c941858392 0xae450188db061a 0x61413581150f1a 0x232c46e88930646)) (q (w 0xbc38d88c911ae 0xd94153839f003e 0x28740f081ab06fe 0x10c0b6811b013a) (w 0x3c02021c04b00c2 0x10c5d7404b8572 0x31ec67540438236 0x2454395890e80c3))))) (q (q (q (q (w 0x22fc39588b8813b 0x46e59e88da822b 0x23b20b6cb8b0375 0x1d1c1d441858ce6) (w 0x298c0dd82f50756 0x1d615c8074839b 0x9fc00f88cb11aa 0x1b0401b806111b6)) (q (w 0xde12d8043167a 0x7c46a81d700e9 0x6b400fc6c10086 0x236c4658037075a) (w 0x10c28580b30d7e 0xde01788c911ae 0x235c465801f11b5 0x29c01b837f0d7e))) (q (q (w 0xde021850a803f 0x18a401b8e77003d 0x1aac7d8401f8086 0x10c00f84f0806f) (w 0x10e12d8cce803f 0x3612030cd2d09e1 0x7c03085a50dd6 0x18f4385816e80c3)) (q (w 0x2b5c12d838f0c62 0x2bc27880b3003e 0x78c388407580c2 0xea20b7c0af09e2) (w 0x1c1460086f116b2 0x158c2ce8bcd0c7e 0x96c03a816f0aea 0x2bc278801f15ae)))) (q (q (q (w 0x1e8203ac061035a 0x72418788d1127a 0x333c1ff832d11aa 0xae403a8cdd1a9a) (w 0x233c1c98ad711b6 0xbc38d86c30d7e 0x232c00f81a504b6 0x2bc36084f10166)) (q (w 0x18601788c900c2 0x296203ac2e90751 0x343c314416f80c2 0x7de030801f03c3) (w 0x32242f98c4d010d 0x15e450b855713da 0x299c1548d330ac6 0x18412d86371862))) (q (q (w 0x7dc1c5801f0372 0x11cc567408782de 0xba4186868f0f42 0x233c38d83ab0632) (w 0x3324405859083ff 0x1aa40ff85a90c26 0x236c3558d330d8e 0x4c07c89190fb2)) (q (w 0x3a6472e84e1119e 0x158c2bc86071186 0xe2c00f85410aea 0x6b403080651126) (w 0x7dc12d80871f76 0x3eec0d685a302de 0x5bc0fb825b010e 0x7fe366801283ef)))))) (q (q (q (q (q (w 0x3e446188e10fb1 0x233c30385410af2 0x1b345b0871111b6 0x6e412d81cd0d8e) (w 0x7fc48c889319ca 0x7dc03281c90d52 0x1960308087032a 0x343a043c0610c51)) (q (w 0x7c04381bb0546 0x302c0dd41b980ca 0x7c03281b9032a 0x1504203406180c2) (w 0x5bc7e0808680cb 0x652030c01f00c2 0x182043c061142a 0x27c4030416f942a))) (q (q (w 0x351c68a81ba832b 0x233a0dcc1ab1856 0x1fac294847d0eae 0x16cc46d80350f5a) (w 0x364c5a1836502f6 0x246c08b825b1a2a 0x17dc1618d0b0372 0x5bc00f80870356)) (q (w 0x6ec03081950a82 0x21c53b80871a16 0xd431c8ac8806b 0xd60438061003e) (w 0x27dc3008c951591 0x2ecc01a801f0356 0x3b2201ac061010e 0xd603080350a26)))) (q (q (q (w 0x18601a839f0ef1 0x18603080350a15 0x10cc4f685c913e5 0x1c4c53384b50776) (w 0x298c31b8fcd19ca 0x7c01a806114be 0x7c52f863713b2 0x21e01a806114c6)) (q (w 0x4ec299852b0cf1 0x18c43c58a4714ae 0xa8c153856b0aae 0x343c533854104fe) (w 0xbc534825b0e26 0x8340438a850c6e 0x298c4f983ff15ea 0x7c01a806114be))) (q (q (w 0x45c1bf8826822f 0x297c531801f04b6 0x339208bc03500c2 0x7c52f816f9f82) (w 0x5ee01a806114c6 0x5ec6878d331a69 0x18dc04381170b6e 0xd40308a6314be)) (q (w 0x1494798401f803e 0xd600f88c7005e 0x79c721803109bd 0x7c463829d005e) (w 0xbd40658f648063 0x1861d48a61162e 0xea40708d250c51 0x184530801f118e))))) (q (q (q (q (w 0x242a030c3a91a46 0xc402e85451316 0x207456d8e3d0c02 0x231c103823f0d9a) (w 0xd2018c2e9003e 0x6ec0188f370b9a 0x343c3338665040e 0x6ac55081a5035a)) (q (w 0xeb42ce83a9005e 0x1842b1801f118e 0x18a2018c62914c2 0x7c4638031053a) (w 0x350c3238b948063 0x1b04374870f1ce2 0xe7c00f88c7005e 0x7c4638eeb0062))) (q (q (w 0xe7c7bc88c0806b 0xd400f88c70062 0x1766008030806b 0xc400f8f7b118d) (w 0x5cc0638df880c3 0xf9c3b68121078e 0x235418f87ed0fb2 0x14a44498cbf115e)) (q (w 0x63c15c832d0f6e 0xeac46888cb08fa 0x232401886bf11b6 0x1b0446780130726) (w 0x164c78386c3034a 0x150401780310756 0xe7c28540878e22 0x1ac40438031018f)))) (q (q (q (w 0x174018806105b2 0x374c1378f2080c3 0x231c14d887d010f 0x3812065cad7003e) (w 0x2b5c0658951010e 0xea414d86b116c2 0xe7c02e801f118e 0x6ec03080350062)) (q (w 0x7c46380311ef2 0x2b4219806a8063 0x27a430e87130302 0x88431f827904b2) (w 0xd40188a2f051e 0x1862018c01f118e 0x10cc531803595ae 0xc438585750ffa))) (q (q (w 0x1863328a6280bb 0x1842b887990c51 0xe2c1c781bb15ae 0xc4385805d0c32) (w 0x312c2b18a6280c3 0x105c561406b8062 0x2b61cf80878ac6 0x6ac2b8809501b9)) (q (w 0x1b0c0b1800f0a16 0xb44056816b011a 0x1840f0839f0d7e 0xdfc1c58391005e) (w 0x231c018870b13d2 0x2e7c1824061803e 0xe8400f88c7005e 0x23bc08a40ad8062))))))) (q (q (q (q (q (q (w 0x1afc05680eb013a 0xe441b283ff083e 0x1c2c4f4854106fe 0x17400f88c70062) (w 0xd202ec39f041a 0x17201ac0310e16 0x1841cf8035010e 0x11241fe403583c2)) (q (w 0x1ac331816b14c6 0x6ec56b81fd03f6 0x9dc13c861d0c36 0x231c385838b071e) (w 0x298202ec031003e 0xd400f88c71636 0x31c01883a100ba 0xe8402e80351636))) (q (q (w 0xd600f88c70062 0xebc018838f1801 0xc201ac629006a 0x236a01ac0351896) (w 0x5bc018405d8cfa 0x14242cf40618c52 0x32fc46c8463119a 0x6ec743839f0b26)) (q (w 0xc41c5838f006a 0xe7c28580610d86 0x3241c9403580c2 0x18601786c30a16) (w 0x231c01a829519c9 0x231a01ac031003e 0xe3c00f806b946a 0xc2043c0310716)))) (q (q (q (w 0xcb4528409d99ca 0x1c3479885a7037a 0xd9400f88c717c2 0xd4018837f0722) (w 0x78c46d82b9010e 0x41418286c300c2 0xd4018837f0d7e 0x2747438339073e)) (q (w 0x18a400f88c7010e 0xd4018837f0cae 0x21c00f88c7013a 0x298c32b8ce480c3) (w 0xd400f88c7010e 0xd6018806106fe 0x232401a8061018d 0xc41bf88cb005e))) (q (q (w 0xd655a8a528063 0x2ef2030ca870ccd 0x10d4225408790a6 0x2962056c64f013b) (w 0xa7427840c78062 0x326018801f118e 0x31a065c03109e1 0x3240658a7916fa)) (q (w 0x32600f88c7005e 0xebc1d6824b1801 0x231c14e80c9018e 0xc43bc401f803e) (w 0x31c065801f015e 0x1fec37a886a803f 0xc42688190c16 0x6ea018c01f080a))))) (q (q (q (q (w 0x89c6b38af91c96 0x31e68688da815f 0x40a064c575065d 0x2ec0d440cb8a26) (w 0x18614e806081bb 0x7c23e869310d5 0x1534317886e81c3 0x1dc20d40eb803e)) (q (w 0xdbc46f40778986 0x192c70988af1cee 0x242446588c90572 0x40e00f8311005e) (w 0x382a08ace771c25 0x6cc18f88930196 0xd1c131820f09d6 0x1cec08a88df06de))) (q (q (w 0x22bc081832d027a 0x233403c807b11b2 0x1c7c50187490622 0x242446582b9100a) (w 0x232412d8a3f05b2 0x384a03dc01f005e 0xaa403d80cb835a 0x1e9203dce0311b6)) (q (w 0x7c27c89271432 0x45677088dc8207 0x32e70182a90195 0x236a08bc2c911b5) (w 0x1aac46d41218d5a 0x5ae33586b882c7 0x16e20b7c9df11b5 0x1a1c46d41738cd6)))) (q (q (q (w 0x60633582d282f7 0x1b7a0cac01f0b35 0x7c37041b9803e 0x78624488da839b) (w 0x236a0f1c66b0929 0x1a2c46d41e7891e 0x7ee00f86fc83ef 0x1972100c01f0e05)) (q (w 0x7c37f4203803e 0x88600f87008417 0x236a11dc66b0da5 0x2c8c46d423d8cfe) (w 0x91633585b6847f 0x20f2124c01f0f49 0x7c420424b803e 0x96600f8a0c84a7))) (q (q (w 0x59212fc66b1865 0x7c4214165803e 0x9c600f85ec84c7 0x2012139c01f0e3d) (w 0x7c4234275803e 0xa8600f884a8507 0x2152155c01f1099 0x7c42e42c3803e)) (q (w 0xb4600f8cf48593 0x236a169c66b18dd 0x19ac63842d799f6 0xbae00f848a85cf) (w 0x330a177c66b1905 0x37b446d42f98cd6 0xc2e3358c6885f7 0x1aea188c66b1885)))))) (q (q (q (q (q (w 0x19ac24b43138cd6 0xc6e29888da862f 0x236a18fc01f10cd 0x7c435432f9b2a) (w 0xd363358f608697 0xc121c2c66b1c4d 0x19ac0e143058cd6 0xe3e00f86088387)) (q (w 0x177a1e8c01f10f1 0x7c44843d7803e 0xf9e00f882287bf 0x161a1fec01f084d) (w 0x7c4394407803e 0x107e3358aa88837 0x1292213c01f1139 0x19ac0894429803e))) (q (q (w 0x10ae33586b68227 0x236a15fc66b057d 0x7c6b644318d1a 0x1226335851a88df) (w 0x22da245c66b1391 0x7c6ad448f803e 0x125633587b88927 0x12ca24bc66b0b4d)) (q (w 0x1dac46d44a18cd6 0xdd600f8374894b 0x236a253c76311b5 0x19ac6334395872a) (w 0x12c600f882a8953 0x264a102c01f0409 0x7c24844b38cd6 0x131e3358c848923)))) (q (q (q (w 0x8ba266c66b12ed 0x18c46d422f803e 0x133e3358db280c7 0x2142278c01f0ee9) (w 0x7c4e844f9803e 0x13fe00f89ba89fb 0x5d2284c66b0a59 0x19ac66b41758cd6)) (q (w 0xca600f83288a17 0xb2a0f2c01f03c9 0x7c58442cb8cd6 0xfe633583f88a27) (w 0x26c20bbc01f02ed 0x23c446d4519803e 0x149600f89e28a37 0x2aa0e8c66b03a1))) (q (q (w 0x19ac55c40ab8cd6 0x141e28388da8a53 0x2ac2296c6d111b5 0x7c494452f803e) (w 0x153600f8a8c8a63 0x213a2abc01f124d 0x19ac18a4571803e 0x15ce00f891c862b)) (q (w 0x236a2bfc91f11b5 0x2a0446d458794aa 0x95e00f82568b17 0x236a2c6c01f1549) (w 0x19ac07f458f9422 0xad600f82b481ff 0x3d200fc01f1091 0x34cc46d40f58cd6))))) (q (q (q (q (w 0x1fe335807e8b23 0x1ea01bc03711b5 0x28840d4407b8cd6 0x166e50182748353) (w 0xd7a2cec89b12ad 0xa82197c32f1492 0x169e001854f1322 0xd222d9ca570505)) (q (w 0x5142a7836f071e 0x1c443208f148693 0x16ac42f438f8e26 0x248c49285b78556) (w 0x116430645b98006 0x1166155881909fe 0x235446b8a7f1d89 0x171e2ee8f1e8b8b))) (q (q (w 0x244c4888fa911e5 0x176615c85308baf 0x177e26f83170f39 0x82e1b286230415) (w 0x24241998327035d 0x17b62ac805e864f 0x34642faca2304e9 0x180613f87ca8bef)) (q (w 0x4ba301c43d0c99 0x27d41d3412f93ea 0x6943c78c748c0f 0x18463ce83928c13) (w 0x1132309c0030541 0x19942e7864f086a 0x1136044827b0cce 0x109a2e7c8090555)))) (q (q (q (w 0x63c53746158276 0x189e12786648c3f 0x170a314c47d0a31 0x87448145cf8b9e) (w 0xfc05c462f836a 0x299205cc2a90776 0xe2c01e46318552 0x12dc4fa83a70272)) (q (w 0xfc037403d895e 0x3f2c01e83bb0172 0x138c31882a911a6 0x1c7201ec61f031e) (w 0xfe0c7803d0722 0x187c3038d931a69 0xf40c78391007e 0xbd4374816a807b))) (q (q (w 0x63c1d683ab1a86 0xfe01e83910af6 0x11c37281c10375 0x2f9c4d24047831e) (w 0x11fa037c3370376 0x2e3c1d6806f0236 0xe440c7803f006e 0x139c0c84037807a)) (q (w 0x23741ca8c00807f 0xc643ce88cf007e 0xe44001818f0756 0x1be46c8f0111aa) (w 0x231c3b38ac5008d 0x13aa023c391031e 0x9cc3d181c917fa 0x2e62608003031e))))))))) (q (q (q (q (q (q (q (q (w 0x3e841068b690331 0x16b43ff86210ee6 0x46e2d486050006 0x46c2cc897d1199) (w 0x43429385a907fe 0x233c248847d1f3e 0x59c2a088cb0172 0x9cc3c8825b11a2)) (q (w 0x2aac15087eb0fbe 0x130205cc00304ea 0x9fc266820d0ad6 0x2e400983ad0756) (w 0x1bc02382730f22 0xc01e818f006e 0xe442b7802f1192 0x11e2bc88d3006f))) (q (q (w 0x3e469e81230fb1 0x233c00988cb028a 0x224c46888af1cba 0x15040c785630aea) (w 0x1be01788c9008e 0x1bc05ccfcb11a5 0x3340c04047808e 0x1be1ae818705da)) (q (w 0x252c4a483231075 0x146208dc0f90bee 0x17dc349883b0602 0x227c45688ab08fa) (w 0x152412c4123912e 0x5164d482a08273 0x14620b5c54f0e6d 0x11f421384910df2)))) (q (q (q (w 0x28cc14141878572 0x5943f942599e1e 0xe5631285b685eb 0x132a23fcac904c1) (w 0x233c46e84e70bea 0x5160018144896f 0x442265cd790b3d 0x35601780d5155a)) (q (w 0x3522bac6f7068d 0x192446f40d589b6 0x11c43f8457b9d8e 0x265a261c4c31bd6) (w 0x235446488cb0392 0x23122ccc2751406 0x75c0c145f5907e 0x17de19b8a008307))) (q (q (w 0x6ea303cbf3033a 0x18e4167461f9472 0x10f462346318cca 0xbcc31883a5031a) (w 0x1b341da833d0712 0xbc550879d05de 0x29b40dd418d8d86 0x37c0c6819d0662)) (q (w 0x380c2088a9081bf 0x23520c6c3b500e2 0xbc46482f387be 0xea41c68630874b) (w 0x31740c683a4887b 0x1b34361843d04fe 0x1b0c366843d1152 0x311c31185c4831b))))) (q (q (q (q (w 0xa0c40387410bae 0x4142ed88c704ea 0xdf400189e50cce 0x6340db82a70752) (w 0x1e745b982ef01be 0xed401786cd0d86 0x23a47468d0681bf 0xed411d8bb9073e)) (q (w 0x1992082c02f0772 0x6ea0c6c43517e2 0x63422585cb11ce 0x3422082c1050136) (w 0xed478088ed15ca 0xea2082c105031b 0xa8c1c68a6d0f2e 0xbc360809b0376))) (q (q (w 0xe343228ade85df 0xbbc11d8eb50546 0x31744c743a5805e 0x18c221ac2a7156a) (w 0x10d469a86650c8a 0x10f61c88f8c886b 0x23b2082c105086a 0x4161778105074a)) (q (w 0x342c2e48f3d0375 0x18e44f28ad71652 0x3542082c3b5020a 0x83446988d506ea) (w 0x23b44bc88c700f6 0xa742088feb005e 0xbbe1c486390cca 0xf5c13980771b71)))) (q (q (q (w 0x24e04a809280ef 0xed408282ef1651 0x46c46440958c72 0xb4a08dc0030246) (w 0x3b9c08d83b90826 0x233c04a86c11e02 0x4146c9843d005e 0xbc08d88ce812b)) (q (w 0x1b047738f01087a 0x172c04941239b26 0x1984007829d0b9a 0x10dc20a818b0cca) (w 0xbc091849705a6 0x3fac6c980450772 0xed408281b70712 0xa1c50940459e02))) (q (q (w 0x3fac6c9843d0006 0x142c36081050712 0x1d7a022cf01008a 0x1664555835b055a) (w 0x293c11a88c704ea 0x1abc11d83330726 0xed40c6850b0006 0xe246c9802f119e)) (q (w 0x1160228095020a 0x24e1c48feb131d 0x11606f8105008a 0x15b454f80930375) (w 0x311c3fe82a3054e 0x46a049c439076a 0x3c040dd8d931dce 0x15b42be80930d82)))))) (q (q (q (q (q (w 0x233c3fe82a3054e 0xbc21c83b5188e 0x2b5c2e48b288127 0x10cc33080930c32) (w 0x5fc1da80450872 0x1a641b3836a808b 0xae40a0813d07a2 0x24e0df81c70bb2)) (q (w 0x6ea016c0f90059 0x2565a183af1d26 0x37e13c89b70465 0xeac13f8365003d) (w 0x260200fc319075e 0x3c0446a41058d9a 0x2c740bc848f0b7e 0x224c1c98323005a))) (q (q (w 0x1f7c13987a305fa 0x358208dc0030542 0x138c1944123853a 0x30c459d417991a6) (w 0x65446f89a50a82 0x46a0bfc4e71692 0x46e36a88cf11c6 0x387a0c5c1a71349)) (q (w 0x3de414d8bbf064e 0x293c4d2418d8072 0xe446989cd1802 0xe4778418d831a) (w 0x234c465818d0676 0x234c14e8eee831b 0x1704553867a832b 0x14ec6c1815e846b)))) (q (q (q (w 0xa8643a818082bf 0x224a151c5330e25 0x6d453842ef8dc6 0x9247f4896e836b) (w 0x65e0cb82fd8f6a 0xb7616e82e50c51 0x178c2e083e90371 0x52e0a58c3085cb)) (q (w 0x97a193c22b15e9 0xc2cd433398a2 0xbd600182f486cf 0x9ca1b5c0030b9d) (w 0x52c54a42738006 0xe260018b6e8297 0xca20b2c00302c9 0xc12542f585ea))) (q (q (w 0xa0e00182828497 0xd1a1d2c5ab12c5 0x102c1d343b586ca 0xc124427784ee) (w 0xee600184908493 0xb600181c90059 0x99a134c00304d1 0xc13242678006)) (q (w 0x9ae001826a84cb 0xc22186c0030619 0xc18743098006 0x104e001883a861f) (w 0x94a20ac0030f69 0xc13142538006 0x9d6001827484c7 0xc7a155c0030555))))) (q (q (q (q (w 0xc1a5431f8006 0x10d600188828697 0x16121ebc00307ad 0xc1fe44378006) (w 0x10a6001842887fb 0x642089c0030225 0xc32441918006 0x123e001848e887b)) (q (w 0x12c2248c0031161 0xc1ce44b18006 0x13f600184fc873b 0x2b8227fc00309fd) (w 0xc0f2450b8006 0x5de001817683cb 0x2aa28cc0030a31 0xc2ab40ab8006))) (q (q (w 0xade00182b68aaf 0x19522b6c0031425 0xc075457d8006 0xad600182b481d7) (w 0x382094c0030251 0xc31a40e18006 0x40e00181028b0b 0x1da2ccc0030b31)) (q (w 0xc2f640778006 0xfe001803e8b37 0x15ea1cac0030729 0xc02f457b8006) (w 0x12de00184b680bf 0x16da12cc00304b1 0xc22c45b78006 0x16fe001873288b3)))) (q (q (q (w 0x16ca0c3c003030d 0xc17e45b38006 0x65e001819685fb 0xb722e0c0030c51) (w 0x150412440038006 0x17260178a7a85bb 0x187a2e6c02f0615 0x392407745cf9732)) (q (w 0x1fe1bf807e81df 0x7720bac37f02e9 0xf3419541dd8ca6 0x12e44df85288657) (w 0x3b4c0b88419001a 0x15e02b872c8973 0x13242ebc7df0c25 0xcec46e88d309ce))) (q (q (w 0x233c0c78287026e 0x37dc1de84b90222 0xf8c006847307ea 0x132639680830012) (w 0x4c60c7813104c1 0x4c42d084c90a7d 0xf8c6fb83b707ea 0x4440c780830832)) (q (w 0x1cb425c8009001a 0x1584564411199aa 0xcac41a413193e2 0x106429d832b8e2a) (w 0x138c66f815687eb 0x20c20c811107ea 0xe344fa41118e5a 0x13260c483af07eb))))))) (q (q (q (q (q (q (w 0x9fc26489bd1915 0x35341398791045e 0x138c2e68ff1048a 0x1c54463800d050e) (w 0x15402c808300e2 0x44411f818f0e5a 0x11fa02ac4b90832 0x1542d185650ac2)) (q (w 0x1563968083031e 0x20c46481d705e5 0x231c39680710656 0x1663be84b90e2a) (w 0x2f74088c17b19b9 0x78c66a83f300b2 0x158c2b0855f106a 0x106429f800d0efa))) (q (q (w 0x10643be88351616 0x78e26c8cd480b3 0x14fa11fc08303ad 0x23720f1c41903c6) (w 0x233c30987f902f2 0x2f6c278818285e7 0x55c1dd843905e6 0x1c54463844b079a)) (q (w 0x164396808300e2 0x14ec255854103c6 0x8fa0abc4190a7e 0x1e44117827f0eaa) (w 0x1c54463800904e6 0x12e40f1872d00e2 0x4a0abc1570832 0xf8a0abc15703c6)))) (q (q (q (w 0x112c3118bf5189a 0x269423382d111ba 0x10d442b84e509ce 0x234c43b88df02ca) (w 0x1cb4041800902ae 0x14a4467805900aa 0x14ec2a081e3001a 0x14fc29481110832)) (q (w 0x15c20c800d03c6 0x154430800e80ab 0x184c3388ace80af 0xc8c07c85570496) (w 0x20e2b18c3080b3 0xa741d78b431d55 0xa1c0c7860681f3 0xad42db41118b26))) (q (q (w 0xf04223861282af 0x78e2ed848e8307 0x2c3a117c41311bd 0x224a11fc5410e26) (w 0x16f433b41038206 0xbce2a3839c85a3 0xeb414d8a3b1b55 0x28242ab432b831e)) (q (w 0x104c46f89ff008e 0xbc46483231f96 0x11e46e81150f3a 0x155a1e0c323091d) (w 0x313c46c43cd8d26 0xf8e24781910bb6 0x10661438be71801 0xae42758119061d))))) (q (q (q (q (w 0x10d654188c68233 0x106421ccfdb1f89 0x10e220cc2871f96 0x11a21ccbe71802) (w 0x224c2c9818f0832 0x83c10a8aea808f 0xa9c4da8a968833 0x14042818b0119e6)) (q (w 0xa9e2d285a31ac2 0x22ba223c3230321 0x11c469447f869e 0x2ec5b340478346) (w 0x2e40d1ce990a02 0x63c3c74047808e 0x168c023828704c2 0x11e0c78047050e))) (q (q (w 0x11a130c18f0eae 0x166c3ce44ab8bea 0x3efc46f88cb0973 0xcec0dd88dd0102) (w 0x234c023818f066e 0x20625588af04c2 0x1326040818f1631 0x204264818f02d9)) (q (w 0x3eac7e682448103 0x13262ac839c82db 0x234c36184b911b9 0x323446a44b984c2) (w 0xe2c2c886231e02 0x12e462c88de89cb 0x20419888af1196 0x19da255c4ab008e)))) (q (q (q (w 0x12aa25ccc091baa 0x63c04083311cde 0x9845608081808e 0xfd427144ab808e) (w 0x11c0c783af075a 0x12ac69a808104c2 0x44608884e2808f 0x11c13080811625)) (q (w 0x20654e848e808f 0x109a130c58d11b1 0x22446343f5865a 0x1c41ef88c68957) (w 0xa7e14f88c689e3 0x231c46585d911ad 0x165c12082008a03 0x352c3c282030366))) (q (q (w 0x6e4235869d08ca 0x20a44228321063a 0xa0c0b2848f1466 0x17c4463450389ce) (w 0xbdc5ad896a8a53 0x2022d0c6670b2f 0x6418f45bd8646 0x7b41324017802e)) (q (w 0x273446341ef83de 0x87610e88c68b9b 0x231a2f6ce4b118d 0x47c46345f195f2) (w 0x3dfc0c2830e823f 0x2bc46341858392 0x232408d88d0815f 0x11162228b7a8beb)))))) (q (q (q (q (q (w 0x6d6017828f0369 0x105230cce7d118d 0xa4c317461f89ce 0x235c23e80308527) (w 0x233c53f88d111be 0x10a627384288063 0x231a314c5dd0a05 0x2a8c5d6427984f2)) (q (w 0x18c6273828a8c5f 0x1f7231acc8b1845 0x337c41a463999be 0xa2a320cc230c7f) (w 0xd1418746438652 0x116622c85b88c8b 0x105427784f507cd 0xf9e0b288570a8e))) (q (q (w 0x84e10982430c19 0x2bca27acb810269 0x150c3bf45478942 0x141e31d85068a87) (w 0x16e631b8ad513d9 0xca2306c937118d 0x214463463b9a22 0x191e6f78a90810b)) (q (w 0x1c32324cfc10375 0x1a442398be11966 0x396a325c6770cf6 0x193610b84fd0e7a) (w 0x112a31fc63f135d 0x2b140dd46559ff2 0xebc14a829b051e 0x1064133428f831e)))) (q (q (q (w 0xe9a14ac2730f22 0x97613f825d076a 0x3a645b3850f1069 0x10661ff864c876b) (w 0xc3c18c81bd04ed 0x1d2413a8a030496 0x16bc109427784e6 0x143e2b78c9a8427)) (q (w 0x15bc28785d50a75 0xa141408b468a1f 0x9fc2ff830c850b 0x35ea2eac9d50392) (w 0x1c422ffc4551afe 0x15bc1c889af047a 0x7243228374847b 0x11c31488ce8adf))) (q (q (w 0x168614e85a08c8b 0xace159836907a1 0x23a1b4cbb10619 0x24cc74c83f30e5e) (w 0x2d7c6118561106a 0xfce02a8f1b1e42 0x3e413f84f11145 0x69425f8d610b46)) (q (w 0x289449940f9805e 0xfdc5c145618b4a 0x388c50e85a310ca 0xfde09882a70b4a) (w 0x18bc45184491991 0x18be15385a50b46 0x2240f38245199d 0x105c5888f2119a2))))) (q (q (q (q (w 0xe442b6464d80aa 0x195e51d87670872 0x27fc58786590401 0xc2418c83a70722) (w 0xdd413f83450686 0x215c13987a307be 0x23540e4832d02ca 0x1f439887508cbb)) (q (w 0x80200ac0150cbf 0x1e0c31188df161e 0x9fc1a188d90cca 0x541ef83750cba) (w 0x23440a48657118e 0x2f446588d5065a 0x2640b288570882 0xa1439f85b08687))) (q (q (w 0xd142b581ef0502 0xc3418782db0572 0x524463856f0392 0x235446888d90cae) (w 0x9cc3d187911196 0xc3a0f7c275100e 0x2c3c0e482010682 0x1e0c463862311be)) (q (w 0x235432b82a90cca 0x215c13987a303de 0xd0c30288cb02ca 0x4ec465864d065a) (w 0x19ec2d48d4c83df 0x2c4479084730112 0x3f45f58f9e85b7 0xa521a1c5bb0516)))) (q (q (q (w 0x16b403e867705c6 0x1cf439a88010ea6 0xc640f681c704ba 0x231c1a183ef061e) (w 0xcb40a381490cae 0x3c0415c82db11a2 0x1e8c30281ef0b76 0x9d455582730e92)) (q (w 0x4ec22080991196 0x22414d80de83df 0x13405e801481bf 0xdd413f8369002b) (w 0x231c10b81c913aa 0x232c02a80df052b 0x235446b84410132 0xcb432b829485b7))) (q (q (w 0x1e8c3c888d505b6 0x110404c88cb04e6 0x40214ac1ef11ae 0x1e4c39d828d00a2) (w 0x4061cc874f0366 0x337c0a080930831 0x143c2b383bb115e 0x90408088df1436)) (q (w 0x71c1838d6306ca 0x544ee85bf03d6 0x1d243c88441017a 0x264141874104e6) (w 0x231c10b85bb0276 0x92c18c825c817b 0x12c080c2730e92 0x9cc3c889dd0b7e)))))))) (q (q (q (q (q (q (w 0x1d4403e425d918e 0xdb40df81c70e9e 0xe643d18d63061e 0x14e203ec749042e) (w 0x1f415c81bf83c2 0x1c402680050ad2 0x9cc28788df04ba 0x231c10b82830e82)) (q (w 0x110404c813b1196 0x2d1c400821284bb 0x71c08080930e7a 0x1e444ee85bf03d6) (w 0x231c141874104e6 0xd942b388de85b7 0x12c3a48d6300fa 0x4f416d8071000a))) (q (q (w 0x2f412e88af0282 0x9cc02a80df118e 0x235c22080991196 0xa2a002c5bb0276) (w 0x196476240038006 0xa340d980030b5e 0x358c3ff87950482 0x7ac0e383071f42)) (q (w 0x110400a89dd0b7e 0x1d0413987490f22 0x231c2dd88d70506 0xae43ff82128007) (w 0x71c0808fa1168e 0x1e444ee85bf03d6 0x524141874104e6 0xfb43504015918e)))) (q (q (q (w 0x80436d84a3085e 0x27fc5878589086e 0xabc18c83a70722 0xc3413f83410572) (w 0x197c0e38265061e 0x231c10b8003002a 0xcb40a381490cae 0xa542dd800511a2)) (q (w 0x184c3fc81ef11ae 0x215c13987a30f22 0x110404c88cb02ca 0x174446a400391a6) (w 0x231c6a685a90f12 0x161de8275100e 0x6ea00acb5f1e32 0xa4421a8b4303f2))) (q (q (w 0x96c044829b04f6 0x14ac23585428097 0x18841bb83ff0f66 0x83410782e111b2) (w 0x109c27c84eb15d2 0x231c0e488cb048a 0x3a03ec6f311aa 0xfc41e78e9701ca)) (q (w 0x297422983bb0726 0x156c078802f1386 0xa1407e88ce817b 0xe9c18c83090f3a) (w 0xf7c1ba827f042a 0x1e0c46c80bd00e2 0x59c1c8807d0afe 0x9cc3d186130fd6))))) (q (q (q (q (w 0x12c46381c91196 0x2dcc667407d91aa 0x92425e855b119e 0x27f44ed854907fe) (w 0x184c3f5807d115e 0x1f602583fd1196 0x1f24242821509f1 0xfb425e849b017e)) (q (w 0x2c3c5c385890962 0x1fac220807d11be 0x232c30286130ff2 0x5446888d307fa) (w 0x1f602588c70006 0x237446c84e50375 0x23b413f82a9054a 0x2f61c88b55074e))) (q (q (w 0xef446e8a7d11b1 0xffc22588ed0f06 0x1fac05e88af13fa 0x201c0b288290c26) (w 0x8541ba40bd84ea 0x126c22887c900e2 0x162425883ed07fe 0x2f446f8b0f170e)) (q (w 0xc3c18682b90632 0x110446a81c900fa 0x1e8c30987f90fd6 0xff4465860504e6) (w 0xc00a88d111a6 0xa2a03ec04b118e 0xdda05ec34301f6 0x127425c86db08de)))) (q (q (q (w 0xb843ac87b30572 0x1cec20684830712 0x7b417081b30f02 0x2f418783ef038e) (w 0xae427c820f042a 0x1f42dd8f01084e 0x1e8c220804b118e 0x181413a8aab04e6)) (q (w 0x234446983fd1196 0xf8a00ac003002a 0xe9c19d88dd09ce 0x9fc18088cf0726) (w 0x23544ea85d50f3a 0x9cc3d18791005e 0x95c1b28f011196 0x232c46985d90a62))) (q (q (w 0x37c46388d70006 0x73a03ec01500aa 0x37c3b38e9305e2 0x2f646384350112) (w 0x37e46a8c3b13a9 0x85c1838c3b04c9 0x147c3ad823e81cb 0x234c46784b70652)) (q (w 0x235c36688dd11a2 0x1d0430987f911da 0xd9406f80e50506 0x176410b853104ae) (w 0x235c13987911196 0x54001807d017a 0x9dc0978f888007 0xa7415c88cf0822)))))) (q (q (q (q (q (w 0x23c0f3848d019e 0x269478d88eb001e 0x2c44790853b01aa 0x5620b88cb00aa) (w 0x18ec03ec6c111b9 0x188412289b5119e 0x184c3fc84f9041a 0x2372047c4171196)) (q (w 0x1e7447688cf0c76 0x1fe400a813b011e 0x36a44d240158c26 0x14fc1ff860b0c46) (w 0x9d4555867b08e6 0x224a067c2830e82 0x233c0dd82531f72 0x1b0436680a511ba))) (q (q (w 0x8cc0678a7f11aa 0xae402a88c7145e 0x28c13240cf9196 0x143c45780930b7e) (w 0x9cc3c880cf042e 0x4ec43b82830e82 0x188c6d440939196 0xffc5bd860b11b2)) (q (w 0x11cc14187410a7e 0x2aac46a85ab0cf6 0x33e46388df04ea 0x6c44578a3b1125) (w 0x237c46e82190b36 0x231c06786c101ab 0x235c4698165108a 0x2e9a067c8cb0572)))) (q (q (q (w 0x37e46a85c50b56 0x40437d83290001 0x1444ee85bf0c1e 0x1d743b4814d00e6) (w 0x1f1c0d881b30186 0x1fe446e82191812 0x21143d187910c26 0x1d0413a8aab02ca)) (q (w 0xacc10b825b0506 0xae46b1836d06de 0x237c46582730e92 0x33c6b180df0d82) (w 0x1d2415c809311be 0x1d0413a8aab04e6 0x234c465851d0506 0x609d88d710ee))) (q (q (w 0x50409e80fd0e79 0x139c457855303ca 0x233c46e87e90652 0x28bc3ce88ed00da) (w 0x15430987f9118e 0x14609d8a1b1196 0x1b64ea80a306e9 0x85c43b807391aa)) (q (w 0x144049cf011196 0x1e4450d82fb07ca 0x2f72028c13b04e6 0x2694512829d0b2e) (w 0xbc4638f010f3a 0x85c3c880728147 0x190a061c2731196 0x2692067c6130ff2))))) (w 0x78420783bb1902 0x33c2a085390a76 0x1cb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,318541518264240646043094128197494796189723),(1,67707483688223250890285088),(2,71032472508618285553926199),(3,102816686538897),(9,16980295867),(10,4766908537164123620695601339359264),(11,517972787932028935),(13,309521584070576447957808676896),(14,7261360160768925175141195976376392),(15,940945656935814674875922874425),(19,1058448728514551943),(22,93696215596118192817561625),(23,183),(24,76170960693850508305948751),(26,9298244482926204231836),(27,9335061429120135864353),(28,15033934011),(29,9335110970919289053399),(30,1139543211910078497),(31,4464621029226963460152),(32,108861315211279),(33,8670987639222432776239),(34,132505648341149),(35,1761313),(36,1058466323049701515),(37,1058459723630903441),(40,2821342389365093884803577806898391746873655323),(42,14698537099),(43,1058466873409659014),(44,4464630028179209642009),(46,16443531378),(47,4612231017210392829981),(48,132503701938336),(49,74962403881174953736159346),(50,8458391237142673787398800298926106),(51,8892371099300633583798),(52,16175169705),(53,98967926177838),(54,747748126294339399171401138193),(55,544750443698991235197847158899),(57,747785300910866501608199766033),(58,103366241181872),(59,69520835506133846121111594),(61,75263233144817881511747599),(62,1892472),(63,76473450475213952392740979),(64,1085464275340427320),(65,9335137998014946959541),(66,79724190687278),(67,596758736424455115553405264077),(69,8486434621845811880075),(71,4766908537164123418007776765673498),(73,91280762218280948328751151),(74,8633913992795529773216),(77,16175128745),(78,130306021105862),(81,5111746642254932918499526363062318),(82,127005338452137),(83,54),(85,41875550224955183330764771581166501936),(86,9298226494918054428844),(87,1058448727105191982),(89,16980582587),(90,6826088033725415800972),(92,123155772538913),(93,15101305032),(94,8634008573884255838254),(96,8043627195683057139855),(97,8486340002264648114193),(99,842266599142613106),(100,9335106470618532126927),(101,927838840822292495),(103,1040398040886378528),(104,46524764912514075155380629188968103953),(106,931007081019614942085303984183),(110,123708481151121),(111,503678055356451530824780566411419136180271),(112,4612231017210795745367),(113,9335065932723656450247),(114,343043510460961578708700315956593199685664),(117,563013732679770189),(119,8670987630975357657242),(121,71032730812568866141847708),(122,626472622134709627167687671923),(123,136353804386393),(124,72846082598946021804138551),(127,950359589014364275),(129,76471494751010680415379488),(130,9150593985084169961561),(131,9298240006267967332527),(132,130302598029450),(133,8080525187430506422427),(134,12618009843415447429145),(135,12618554794363924963398),(136,1085490665163071521),(137,76171182108771461058199608),(138,136349643186265),(139,102816485367922),(140,93695994037013331371630617),(141,963853891261915191),(143,132506654679086),(144,134704470073458),(145,132506252075168),(146,16174653600),(147,8080516174183870578843),(148,5030631862445970836595770831593519),(149,132506654769324),(150,85770296336475),(152,15101288601),(156,29319808829438021958082586),(162,47834259308566),(165,9335137998015014060238),(167,1139534415481421978),(171,307043890308155370335036063782),(175,8117553791813754781834),(177,139104664068210),(178,413),(181,104576695600647841765367834),(182,626470506329841680349968801907),(183,842271545871089778),(184,1499250),(185,15705333875),(186,76473413370052224239362163),(187,76169927396920719559032864),(188,106393736970073104081190999),(189,15235440754),(191,7139990065199669933380776849834013),(192,819754100241612915),(193,463918595677175822),(194,59489240974877389944358554225391034390),(195,37783175023969513712836634),(197,131952201113697),(198,136904231477306),(200,544997684231733304),(201,933974),(202,15033835695),(203,343044507239979076405511127419818387103776),(205,9298240006267967348906),(207,15100780697),(209,15101255825),(212,123709756219537),(216,13872496542762679066649),(218,129208052736173),(220,1693419988130267224),(223,990912328840200306),(224,96218610139289),(225,626472622134709627167352127603),(229,13651540937845836177511),(230,1693419988130267192),(232,9334894774494520754291),(235,131951059410991),(236,2535585960821670626636778223075368),(237,16107307087),(238,7464550726651088202417856934846512),(240,120410819158130),(241,128101225529400),(242,66194370657973198062354454),(243,120410684416114),(250,8670983143871089336523),(251,14161436786),(253,1711436585663037532),(255,16980435131),(256,1711436585126035516),(257,1657386792527921200),(258,1053962173397303378),(260,75264635254997320633229446),(261,1711498163213279348),(268,138555109056627),(269,126457662332999),(270,102815948431406),(271,74962293205220159091564751),(272,1711436585662906428),(276,1058470171944280203),(279,1134973634269085752),(282,61484056442545548688442607980019204146),(283,11879653422),(285,1117019165787865203),(286,9335110967619881246834),(287,1062972671993020509),(290,15436898419),(291,62476251402708055010567876863376916520),(292,53332488683552),(293,30790016974870),(297,544983387359035417),(299,481918149437284378),(300,563012083009683516),(303,9335169523761758765171),(304,113648325319812956455591992),(305,66528238829624),(307,1360113478899417102),(308,1360113478899384334),(309,1360112928808026126),(312,931039717331005828323848421448),(313,432),(314,420),(316,96768432914478),(318,932341341542989970),(321,416),(323,123155504037921),(325,1892438),(327,123157651775521),(329,8892366574258851537069),(335,132503030603822),(336,9335043393282626437235),(337,9335115471219240435867),(339,1085491219684516000),(341,424),(345,4612203991212367454255),(346,2515303550009019421672902249234470),(347,11437373171306787553299),(350,14020088512500382474269),(351,626472622171535567917967384691),(352,6789090952341407989849),(353,940939013525403965817992208413),(354,927826745054322822),(356,4612172457219889520669),(357,72544293987523164351414387),(358,123706870669465),(359,623996742093032377854448730280),(360,111829918476949987696984103),(361,8117553798412569755763),(362,8080642292017880490119),(363,986399381619105906),(366,121502545149984),(367,986399381686542483),(370,113652235457531251960594505),(371,8670983144970533838963),(373,3383355),(375,12987624843754615832608),(377,4612231017211466883163),(378,544988887400505376),(379,8597218666330316988586),(380,623994324019996184869802205299),(382,623994323392437524115768410144),(383,96768433111086),(385,120410617364555),(386,616564265563687257995042103411),(388,1396146674501828646),(389,6899902032168378056819),(390,1396146674501730326),(391,1396146124410372118),(392,6899902034917157068915),(393,134705007009907),(394,123709890822259),(395,121510196109427),(397,9003029042994028437618),(399,517972787932479526),(402,120409074057373),(403,9335137998015013806219),(405,846772947481534497),(406,119857236893723),(407,6936818041062712983666),(409,626472621396740794924316057715),(410,139104395559032),(419,1414163272303001642),(420,940939013525403961419945697309),(421,63779392733266),(422,9298239943588489093232),(423,37783396492986988307603485),(425,16175136814),(428,842270997390508185),(435,311),(437,57181517660198),(442,463901001343385614),(450,9335169523759611019379),(451,1414224295265525810),(455,9335137989766931775669),(457,117659959230487),(458,4612203994514123972650),(459,76170997515267322557137052),(460,11585118260682304167978),(461,94905289007684416478355482),(462,563016481593196636),(463,16980582641),(466,8855491060922825105507),(473,4237642504136466491769222900821201007961079848),(474,136904298946705),(476,517964540790104090),(479,36574286124867380446691360),(480,544992735422504985),(481,103375480398456633684475911),(484,1121528814138458288),(486,4612231017210124361753),(488,481918149437308975),(490,8560329705973458714759),(491,26391433527334),(494,16174096400),(495,463901001410535438),(497,653088473335136312),(499,309521584107537497796823965728),(505,1085496717913841871),(506,8043483040905179914295),(507,8892384609550565236896),(508,9335110970919087186035),(510,53332421484570),(512,103365435662481),(513,132506251952273),(515,7140032177226189398194071995605024),(517,1414234198319259698),(521,563016481593032760),(522,563003285842886688),(525,871584748658467005220858331168),(527,6936818044912748806259),(530,8043694750228364476572),(531,517946946456313882),(532,307045703955184262902547406880),(533,1139547060938580083),(534,15100682333),(536,623994324019964650324212531314),(540,136899936362641),(541,71032730812578761746538634),(542,563013732679901276),(543,990912328974688403),(546,896306371543924375888534757391),(547,4464621029226359218201),(550,5111763977948954719381432126767249),(551,113813011087375),(556,579425459663894030720105799722),(558,103366174007456),(564,12987070831177165439005),(566,213311766036497),(570,6936809416135599331503817682403334),(571,1121519464933883937),(573,544999334170386520),(575,47152719195987748139262007),(580,139104395567219),(581,7505115550093174195750185911320626),(583,66527433523256),(584,563003285641101341),(585,14020088505352482938909),(586,626472622171607639805522198643),(587,1067473522573025395),(591,990912328102273181),(592,9335169526510470668403),(594,6936818041062914310258),(595,6936818041063652671602),(596,851280397144834163),(597,113809185431598),(598,136355885244596),(601,9335169526510873321587),(605,131957099831405),(607,16711950493),(608,1761382),(609,72544035688058038629294119),(610,9298240005718076661856),(611,579422134970316159343226077299),(612,4612231017211466883101),(613,8302025744948450189458),(614,6936818046562150465651),(615,1103481976277581939),(616,136900943093920),(619,103366643605651),(622,136905372336297),(625,123155772473377),(629,11437499272096421175334),(632,783704957156515888),(634,68009604453651418717520008),(635,85768014356507),(636,517946396431958042),(638,58830449360938),(639,486447589735653418),(640,8633913991691990655002),(641,309521583996820999609073983521),(643,76473708761182573151199346),(644,104580717454789895864901658),(645,28723617905),(646,136903761952921),(647,109417121713999877736587306),(649,13577938677313427013680),(650,136901010129049),(651,109417084915129649931706447),(652,63779392602162),(653,68312389427989571186147442),(658,14020088509751536082989),(659,1558296054712647754),(660,8892339552657261420590),(662,139102986346610),(663,7896026202250874249295),(666,111834788881267204559659058),(670,990912328102002771),(674,119857237680263),(675,76473708761177075190784115),(678,13873068562588793446456),(682,76171182131347190535807123),(683,544999332492271641),(685,129206508986507),(688,71032878418063697452327072),(693,11142297321521979711530),(694,9298276029017135185952),(696,36574286205931623916429337),(697,3800385095994014294027),(698,94905289052747901348233258),(699,136904298463389),(701,9298140861647639371873),(702,4612231017211802493020),(706,4612231017211802509372),(707,102816485163122),(708,12987070831177367224352),(709,102816485294194),(710,113648325319807451179917368),(711,71031291772857637833588850),(712,1139540460714762354),(714,14020088512500852293692),(716,8486340043500360687638),(717,4612231017210728374301),(718,9298276029012705771609),(720,72846414743949630078632111),(723,4612167953620597448730),(729,347),(731,517973337956999210),(732,9335169526511544615111),(734,8892123343588780597273),(735,11142315338119445266446),(736,522480784801194034),(738,109416420787241579843117103),(739,108203325485551235583762470),(740,123709420740631),(742,12550774830),(743,98967791837337),(747,343),(748,4243233054552609906714),(751,8154433776309922652310),(752,9150620988537844391975),(757,233104854622267),(758,842268248410013742),(760,1058448728111824942),(762,981902378725998713),(763,132502493855897),(766,113643639274792352479641625),(767,69520872489714885332385934),(768,11142630616482445647886),(769,1080994218401693837),(771,132501889851545),(772,15101255837),(774,118211392626734),(776,100065759608855),(777,428),(778,698121168188039223),(780,1058470170803527726),(783,4612231007314721300512),(787,132506990387373),(788,309521583996816496009446613025),(791,72846414743959527830970528),(792,127001713975385),(793,33853944816841031007174696),(794,1058466322848481437),(796,8523409192380991660234),(797,871580820129416288927610495008),(799,71032915311551844602994890),(800,8671010169867168506058),(802,37783396483986388672765985),(803,76171477306278366437564558),(804,1139543212647940268),(805,7505118023555179703296150748282930),(808,9298240006267967209642),(810,8892384605701469159600),(842,1139544860908814445),(843,6826088033726422458510),(844,213856219643910),(845,13651153627726985224245),(847,76171476923427309207920729),(849,102816149667993),(862,111829918476942290041921591),(882,1008909682369298465),(886,71032730812568866141888668),(900,76171182131347188388020378),(908,139103322169504),(922,218254266155014),(924,136900540366993),(925,222652312666118),(926,224851335921670),(928,3416427),(929,139104060407989),(930,3481969),(932,3547451),(933,15100813336),(934,1747465378990456861),(939,123709487841433),(940,218256548134952),(943,111834272426527463511351346),(944,3514649),(955,3187043),(957,896344759624742151614636867626),(961,139104396075153),(964,13208332681418425950255),(968,3547439),(974,1761394),(977,3547447),(979,792729753027199111),(983,14020088509751603503133),(984,842269898684211353),(990,76171477306278366437531848),(991,76171477306278366437540040),(992,224306009833544),(993,113810661818503),(995,13651153631026661179442),(996,32039633624114613744893962),(997,11142315338119512449038),(1001,3514703),(1002,108202698242195238399959087),(1007,3514711),(1009,8302021240799134081227),(1011,15101141145),(1013,3514715),(1015,15100805213),(1016,8855473083357954695207),(1020,3514721),(1022,132505983885488),(1027,3449191),(1028,3481959),(1031,299610809242050439560963653672),(1034,1837537373954220104),(1036,3481963),(1037,74962293200719308108980422),(1046,1842038771873669164),(1047,1135030266030686301),(1048,8892389116998886039767),(1049,128657490829387),(1050,123709890977992),(1052,139104396075183),(1055,11342651537),(1065,8892384605702140387535),(1068,13356375013869389955087),(1069,1053958323832209555),(1073,12765561280206010277917),(1076,792726453888360590),(1080,9335133468024087371936),(1088,130304208887976),(1091,12766200854575686836250),(1093,109412029908202684592807978),(1098,139102986379445),(1108,16174686254),(1117,1135037413930401981),(1137,136349643120727),(1142,2039922),(1153,8486322025807343861928),(1156,136901748498592),(1163,932341891634372743),(1175,120409073991837),(1177,1058466323519627468),(1180,596757829582484924594895847593),(1193,9150638968851158327395),(1198,995415378242396298),(1208,1053956123936522411),(1217,9150666047626010296409),(1218,783720353071489158),(1219,113811198713931),(1220,3449209),(1222,113809856544902),(1228,76473450488742895968469198),(1230,108208011521560239842902054),(1231,129207784136843),(1232,2039894),(1234,16107307105),(1235,3099395317540793450536),(1241,1000370404307681665249976877096),(1250,1058448728514674830),(1255,136901815607472),(1257,13892698183),(1258,91277847448039477437923375),(1259,123708548259985),(1261,12765583798204147130397),(1266,1085496717980836020),(1267,1139534415279685789),(1272,15101296793),(1273,1139543212648317130),(1274,12416549017),(1276,1067482318196007054),(1278,12765583798203610259485),(1279,12684861564),(1281,3449143),(1282,1040445325121503367),(1283,15100747869),(1285,102814874558598),(1290,16980385945),(1291,139103322218696),(1294,139103322202272),(1295,3481903),(1297,3449175),(1298,1035948325181448397),(1303,139099966382240),(1305,3416445),(1307,123709823361177),(1309,11745337497),(1312,16175136817),(1313,12081045679),(1315,139100771729562),(1316,842269349062525062),(1323,3416411),(1331,1139544862318485692),(1333,113812742463633),(1337,113259563843727),(1342,13208413754460270542886),(1343,128650578813027),(1348,136905372786797),(1349,1058449279075877039),(1351,16175169716),(1353,132505715417264),(1357,127007485706375),(1365,3449203),(1369,16174678125),(1370,132503567728809),(1371,118211392684167),(1373,66196621656182437952249999),(1375,15101288605),(1377,131956429406352),(1379,83571004350519),(1380,15101165721),(1381,123709823836364),(1382,1135026963334570077),(1384,9298010295746184970396),(1385,990912328639144083),(1387,2040035),(1389,102816753819802),(1393,74962293209726507833589975),(1395,1085494515534741673),(1396,9335137998015013798062),(1397,1918659564040838266886),(1398,32340684347767820887670790),(1399,93469629595694),(1400,765690008891220007),(1402,1139543212648317098),(1403,96218677321870),(1406,616566985941785177053134708909),(1407,1139544862318485724),(1409,103366106898592),(1411,986406529451647123),(1414,139103322202328),(1415,138553499271261),(1417,16107962512),(1423,1008902535140999201),(1424,15101239507),(1426,1058469622188753101),(1427,12618009843414642122777),(1430,123709622509772),(1431,8892262988718240293006),(1433,9334966834837874622625),(1434,626470203065373612714256285838),(1435,12618608887587232473170),(1439,12349341745),(1440,136904298913952),(1441,12148146336),(1442,102816082436129),(1444,106390084357094681826557981),(1445,8154442781860312883387),(1449,102815948423322),(1455,129207314800838),(1457,120410617782426),(1458,124807925784691),(1459,15101296785),(1461,103367622153040725921095702),(1462,563016481593065532),(1466,127007485976711),(1467,1135037413930541228),(1468,132503768924176),(1469,13356005721448725102666),(1471,103366442328217),(1472,123709622419609),(1473,1135039612953886941),(1474,134702725243050),(1475,12765709902292852490266),(1476,32947139645564275264667654),(1483,16644833463),(1485,102816686514329),(1486,139100570230937),(1489,1139543211977072800),(1490,72846525437937515333279914),(1492,134705275699413),(1494,1053962173465329862),(1502,130307229155533),(1504,13208413754460270772294),(1505,1058472370632253645),(1508,16175169641),(1511,8671005662968670707912),(1515,15101239456),(1516,102816283861146),(1518,1135039612953886924),(1521,13892698187),(1524,132503299317935),(1534,12617777209),(1535,132504641470601),(1536,16711622828),(1540,11437526291494759424041),(1544,9298240006267967611082),(1546,12616933425),(1547,114852565094406983399596124),(1548,792729753094414482),(1550,33853944816845430664527916),(1553,129207382008015),(1558,120960977616923),(1560,1139543212648267957),(1572,132503768924305),(1573,1139543211708489904),(1574,132506990485703),(1575,16175136913),(1580,139100570198161),(1583,198465338834984),(1585,139100771664026),(1590,1135039057157390433),(1598,1085484072120484009),(1600,1135039612953878729),(1606,13577348635934797389872),(1617,1612416766616059942),(1618,139104396075113),(1621,15101263965),(1625,130306826453197),(1631,10805313552),(1632,136905372541104),(1635,8486488679886760829128),(1641,139104597401773),(1644,986399382491603098),(1646,129207784562827),(1647,127007486197961),(1648,1058472920723677391),(1649,139100905898152),(1650,16980091048),(1652,13208413748962376736809),(1653,139100771729578),(1655,139104597278877),(1667,1135039612953886923),(1671,139104396075184),(1674,123707676074137),(1675,113812943519879),(1682,9335137971074227364009),(1686,139104932864160),(1690,16174710961),(1691,13872496542763753201720),(1695,14020088509750865256508),(1696,134702792351904),(1698,12617973809),(1699,12685107368),(1702,8670987648569691291822),(1705,1080987068086222902),(1707,1058448728716075162),(1712,132506252083360),(1713,11585037196439035723823),(1715,102816485294234),(1717,986391685037899933),(1719,1049465718582927530),(1721,792729753027223687),(1722,1058449279075868826),(1725,8486322025257252274310),(1736,103366241026201),(1739,117581244339748101895807014),(1740,932341891634348177),(1741,981870491076845706),(1743,1049465169229701254),(1744,1040428282691272873),(1745,103366643761299),(1749,85771571437601),(1752,13651113095330338922551),(1754,132506990272685),(1757,98416425255046),(1760,1135028616763613340),(1763,113811198722191),(1766,1135039063399309484),(1769,1058470171944542378),(1772,1013431426891849881),(1783,9298244509316563935374),(1785,1049465171377447046),(1791,136905372827849),(1792,129207784546474),(1793,113259361722383),(1800,1085496717980688557),(1801,16107962574),(1802,1035941171577012321),(1803,16107815009),(1805,846779546095444138),(1809,136904298946720),(1813,9664602191),(1816,131952201146465),(1820,15089981652178473156648),(1822,102816753819818),(1825,96768768532615),(1832,128657693171867),(1836,132505983983792),(1838,123709488201888),(1840,8634062630277010899082),(1848,9335151511563211866284),(1851,139104932864145),(1853,6899879516919020281999),(1857,9298172442926029996188),(1864,132503232192687),(1870,139100771778736),(1873,132503769120814),(1875,9664471119),(1880,132506721837225),(1882,136905372369068),(1885,1099002567986659442),(1890,13355929156955920621615),(1893,8633913992795529773222),(1903,136901748301977),(1907,1117015867252736089),(1908,16107815056),(1910,1035945026109628550),(1915,139104596238397),(1918,88520954617953),(1920,1892466),(1921,128104850071694),(1922,8634058125027780444298),(1927,14020088508102268911676),(1933,129207314800775),(1935,13208386729564038815782),(1936,129207314800782),(1942,16175136948),(1947,8892384588107202551974),(1953,10805452879),(1957,13825745009),(1966,1062978719843836079),(1974,1139509673046835345),(1979,932341891634348167),(1980,136901815558313),(1982,96768164479022),(1984,932341341542989959),(1988,83568722632727),(1993,9298140877039728304144),(1995,76472675473257231524511897),(2004,108203104088588605979025455),(2012,139100368928921),(2013,1080963428250927248),(2014,132503500431505),(2015,102815948341393),(2022,1139543212648358057),(2024,16980517037),(2030,101166882201745),(2036,9298140877040802078813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573786 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1440518f010185 0x5446b88770002 0x2692000c00311a6 0x231c1b283ad053a) (w 0x2362028c5d9084e 0x233c46e84290b42 0x3c043ce88ed11aa 0x1bcc049802f118e)) (q (w 0x112a049c2730f22 0x183c00783ff07b6 0x33c07286fb02a6 0x85c02a82830e82) (w 0x22bc03e88df1196 0x28c12b839b0186 0x4028809311be 0x234c43b801511ae))) (q (q (w 0xc13987491196 0x231c41c89a48003 0xa745a183c8802b 0x5406a847111b2) (w 0x232c0b28845118e 0x8fc067401590ee 0x5b412288dd19ca 0x18dc574839f0912)) (q (w 0x24e12d88d3134a 0x39c1dd8d3517fd 0x224c09b813301d2 0x3c42758319023a) (w 0xbc46a85990392 0x1f2072c4e11196 0x11407280e7819e 0xb0c46c84e1115e)))) (q (q (q (w 0x237c58784710b12 0x1fe43f580150126 0x9cc3a487a30c26 0x234c465816510ae) (w 0xc43b800111a2 0x22bc5a185ce802b 0x23740bf829d0236 0x1e7447688cf1626)) (q (w 0x11646888d3118e 0x2ba42d48bc90b85 0x9d440389a50c6e 0x3c0446a81c904b6) (w 0x1b5c6cb846c8127 0x9d440383e709de 0x184c3fc858908e2 0x39447688dc81cb))) (q (q (w 0x1140e4809311be 0x181400a8f0111aa 0x234446986130ff2 0x5600188770002) (w 0xe441d6829d1625 0x13a44674045918e 0x3542c480938d86 0x28ec449804511be)) (q (w 0x234446988cb118e 0x72415a8788808b 0x201c46a85c50b56 0x85c141874104ea) (w 0x183c348869481cb 0x150429085230a32 0x2372074c2830e82 0x3a406789a5073e))))) (q (q (q (q (w 0xd9410b86f301ca 0x9cc3a482b91ac6 0x39c06f40e99196 0x358c07488df161e) (w 0xae4028832d008a 0x9cc3a486130ff2 0x9d45558165108a 0x234c46582830e82)) (q (w 0x2c4a022c8d711a2 0x231c0178f010b42 0x232c10b807280a3 0x1504296812a80e7) (w 0x3f4446e8073019e 0x9cc3c889a5073e 0x85c036407390ee 0x1b407388d480db))) (q (q (w 0x1140288073161e 0x234c43b801511ae 0xc13987911196 0x34940dd40018002) (w 0x125414e83af1686 0x44644003873e 0x567098001805e 0x224a001cfd10005)) (q (w 0x166c0d888af0c0e 0xbac42288dd0432 0xaa4753404591be 0x86c59388930a2a) (w 0x1f7c02286c3119e 0x232c46988cd0c26 0xeba001c2450006 0x39e0da829d1802)))) (q (q (q (w 0x3a600080030029 0x33940dd8d4114cd 0x232a07dcfd11f9a 0x5407d86c1008a) (w 0xa2a074c8d301d2 0x3ee15c86930b82 0x231c04ac29d0129 0x1bcc7e880e50203)) (q (w 0x235c46588d3008a 0x199c57e8c00823b 0xbc14e83af075a 0x231c06f8d628257) (w 0x232c46f82b90256 0x2aac3a0811d073e 0x9cc13a82830e92 0x380c300411d91ae))) (q (q (w 0x358c1b28c49075a 0x1e443a48095118e 0x11415c82731fa2 0x1b0446b88cb11a6) (w 0x540748001023a 0xf4406f80e4812b 0x1d0413a8aab0572 0xc6404040df8506)) (q (w 0x118443b82a91f7a 0x2374469802f0a5e 0x1e7446e88cf09ce 0x3c0446a801511da) (w 0x25400088d3119a 0x567dc81ba8003 0x237446a852f0bee 0x2061cf802f119a)))))) (q (q (q (q (q (w 0x2561c88591151d 0x23a000c001014d 0x23e20b853b0276 0x21dc5af80890009) (w 0x236446984711e42 0x14c23c87c8800b 0x276c27c83fd08d6 0x1fac45784f713fa)) (q (w 0x11040008e310c26 0x236446988cb0c0a 0x233a002c00511a2 0xc8c12981910982) (w 0x23740c58893022a 0x14e46582b911b2 0x269409d8a6b0a01 0x13a459381e5077a))) (q (q (w 0x224c36188cf0726 0x184c3ef802f0316 0x400288d300a6 0x27f44c3850080a7) (w 0x232c0d088af065a 0x269446886130fd6 0x400288d300a6 0x14e2ac8492800b)) (q (w 0xf8a002c0051c25 0x235458980898646 0x3c0446e81151126 0x23b400280010316) (w 0x142002c8d3000a 0x20e4574405180e6 0x17457f4073848a 0x5e40bf854115d2)))) (q (q (q (w 0x2543ce88af119e 0x184c3c187f900e6 0x147e883350c6e 0x139c16e8c3080bb) (w 0x1b347e688cf0376 0x147e8833500ba 0x22bc559805280bb 0x237c039c2a90342)) (q (w 0xf3204ac16510ae 0x29e44988dd022a 0x23442a0808f1199 0x24c20a824908c2) (w 0x21dc46f8893014e 0x14465805d012a 0x1b0c5e7408f8002 0x188c1fa88cd1bfe))) (q (q (w 0x14c1b7846111ba 0x23c0ce88af0b36 0x21dc0b2885711be 0x14465805d012a) (w 0x308c466408f8002 0x15b417784610a82 0x21dc47686130ff2 0x14465805d012a)) (q (w 0x15aa047c08f0002 0xa7460e88c7041e 0x88433284a304fe 0x12441f684670c46) (w 0x22bc029855906de 0x194c46a808f033a 0x9cc3c888df0c0a 0x25443b816510ae))))) (q (q (q (q (w 0x400288cb00ba 0x237c36080a6811f 0x24e0478f0100ba 0x166c0298a8911b9) (w 0x3c04049819d115e 0x237c0b28857011e 0x232c002800100ba 0x5dc34f841a80bb)) (q (w 0x3c7c36c84ea811f 0x19dc14e8ecb037a 0x39453f82b9118e 0x9cc3d188d51196) (w 0x1bcc13a8aab100e 0x40a049cfd1066a 0x14204ac19d0722 0x1402e88d70126))) (q (q (w 0x224c08a808880a3 0xe7c19a8051034e 0x235400280011fa2 0x8342ba85b680a3) (w 0xa7406a84dd1206 0x29fc15c88c70cee 0x1d2446a802f01be 0x2aac0b2884504e6)) (q (w 0x2342044c8df04ea 0x22bc1a4806d0146 0x40d3819d10ee 0x184c3f588cb11ae) (w 0x215c13987490f22 0x1b646f805d02ca 0x30e43b80c30145 0x1b406188ed0ad9)))) (q (q (q (w 0x1446b88cb0112 0x1cc02e88d500a2 0x59442b805111be 0x14600280011196) (w 0x19ec239830309f9 0x3a9a036c2751556 0x23340008073834e 0xf7424740c380a2)) (q (w 0x224c08a832308c2 0x3f441cf83350186 0x30e02888cd000a 0x22bc24884e90325) (w 0x22423088770342 0x30c46f80731126 0x1400088cb119a 0x14602e805111ae))) (q (q (w 0xa7401780351205 0xd61068217118e 0x47e880950669 0x5cc0334095800a) (w 0x6ec1c5852d057e 0x15042a488d10136 0xcd41cf802f019e 0x224c08a85bc80cf)) (q (w 0x3a9c061c2a9034e 0x403388cd01ab 0xcd41cf805100ba 0x25445780051fa2) (w 0x2560828ee680cf 0x155c05186f51d89 0x1ddc44980a70b5e 0x1544457846d033a))))))) (q (q (q (q (q (q (w 0x18c443b8b0f0ab2 0x446e80c3019e 0x19c46f85bb11ae 0x17402882830e82) (w 0x14436080051196 0x1b0406a88dc80bb 0x144000805d119a 0xb440e64001800a)) (q (w 0x1615c869309d6 0xf02000c00111a5 0x28542d2889309c2 0x237446c88d50bba) (w 0xfd477b886280a3 0x2c3402ec8af11a2 0x153411a86910cda 0x2aac27088cf01e2))) (q (q (w 0x92c42287eb100e 0x184c13a819104a6 0x177446582b905d6 0x237419188d911aa) (w 0x233c276848e80cf 0x2354051c5dd0f3a 0x69444980670646 0x237446c80510356)) (q (w 0x19e276805880a3 0x57a061c0510001 0xf7a067c41700aa 0x3d2a06ac1d71c06) (w 0x158c50e81a5019e 0x1941dc40e591b2 0x1b0c46788ed00cb 0x3a669681a5065a)))) (q (q (q (w 0x232c14180e511a2 0x29fc15c864a81cb 0x3c6465856311da 0x234446580e90505) (w 0x9d455588d501e2 0x30e00080c301ca 0x11cc4498b251591 0xae413087c70646)) (q (w 0x211446588df11ba 0x39613a8aab02ca 0x28a074c79d0ac1 0x3a40d588930646) (w 0x6a40ed40a391aa 0x235446e802f0a5e 0x394051879d119a 0x224a051c8d911ba))) (q (q (w 0x1af419188cf0eae 0x11fc10c8261034a 0x211446e88df1196 0x39613a8aab02ca) (w 0x27c405d81ab1d05 0x23443ce811b033e 0x28c46880e501d3 0x30c00080a391ba)) (q (w 0x29fc10c8db081cb 0x2aac078c8cb11aa 0xc8c068410384ea 0x224c1c988e30512) (w 0x15745b389f110ee 0x22bc24982bd0a82 0x237425d8c8d157e 0x232c46c88d511be))))) (q (q (q (q (w 0x215c41486130ec2 0x40c3ce88cf02ca 0x37644f840d1805e 0x224c27084468207) (w 0x22bc0d2819f0b4a 0x237446b88d10692 0x232c46c88d511be 0x9cc3a486130fd6)) (q (w 0x346068816510ae 0x2ec0d185110a5d 0x118c2d185a510ee 0x235446e88cd1e86) (w 0x231a082c02f11b2 0x39406841158536 0x1582072c0c30002 0xfd4476411d9682))) (q (q (w 0x22bc1b7811d0257 0x102c328411d897e 0x300456b82b90756 0x35446381b511da) (w 0x22ba097c8d5076a 0x237c1618133897e 0x474476812f11a2 0x237c28587eb1196)) (q (w 0x59442b82730e92 0x2b5c608412f91b2 0x33e0d28417019e 0x4ae457836f0255) (w 0x2b5c15c83870ca1 0x35446381b511da 0x22bc1b7812b019e 0x1d2409781a5035a)))) (q (q (q (w 0x232c46a88df04e6 0x22bc3f78492819f 0x4be46f84bb097e 0x19ec09d83ff0a79) (w 0x29fc15c842716f6 0xa0c3a082751556 0x23442a088ed11ae 0x22bc1a4836f0926)) (q (w 0x235c25d812f034a 0x232c46c88d511be 0x9cc3a486130fd6 0x33e067816510ae) (w 0x30e00080c301ca 0x114c13f829d09e1 0x39646a85b91a1e 0xd942838615029d))) (q (q (w 0x2bfc38981bb095a 0x18dc7e885630106 0x6ec67285908107 0x20c0a582450a0e) (w 0x18dc7e888cb01ca 0x231c4548f368107 0xc8c18681bd0392 0x285404988930c22)) (q (w 0x1e8c46b88dd11aa 0x396017808304e6 0x30a049c09311ad 0x1602072c00101ca) (w 0x168c5e18b8101f2 0x3e615385a517ae 0x694457834f01d1 0x41f988d101f2)))))) (q (q (q (q (q (w 0x237c46a88cb0186 0x3582074c0e511ba 0x231c70183df04fe 0x48e46a84030246) (w 0x14bc19180050f39 0x2aac09181ab1126 0x59413a87a3108a 0x237407488cd04e6)) (q (w 0xbc46588d511be 0x1607280c30002 0x78a074c3f70c5d 0x28944678bdd11c6) (w 0xc8c1a488d10f3a 0x6ac0d28893115e 0x1fac46e88cb01d2 0x1d2446b88df0c26))) (q (q (w 0x3c40b2885704e6 0x14ba097c2751556 0xbc09881378f3a 0x22bc0cf8136827b) (w 0x233409e88d10692 0x215c55580f1025e 0x59413a87eb0e92 0x237446b861304e6)) (q (w 0xbc46588d511be 0x30c000800501e3 0x3a0c05d400581ca 0x3962bb85a31c46) (w 0x237c46583f30255 0x4be1cf80e5034a 0x330421380bb1859 0x614463829d11da)))) (q (q (q (w 0xe4c10d814508e6 0x1e8c40386c3119e 0x233413982750256 0x694457836f025e) (w 0x235446f80e50356 0x4be1cf802f1196 0x235c15c8035068d 0x22bc1b782730e92)) (q (w 0x69447688df1196 0xd6097839f01ca 0x1600080c3000a 0x1941fc89e70659) (w 0xa0c38c88cf0236 0x23744658a1d11a2 0x17c45740c39e02 0x3c042d185410aca))) (q (q (w 0x15c4467405f9196 0x11fc0cf86091126 0x237c10c805f11a2 0x3c0446e88cb0186) (w 0x30e129828a80bf 0x224c4658f010572 0x237402f812f8356 0xc8c2098f00826f)) (q (w 0x237c27081031126 0x40e46e8a1d0b4a 0x4f650a87190235 0x22bc0cf86090235) (w 0x4f609e88df0692 0x59442b810311a2 0x184c3f582730e92 0x40e46588dd11ae))))) (q (q (q (q (w 0x231a097c8dd025e 0x2344634141844e 0x5160ef88c6811b 0x26120a9c1d3118d) (w 0xa64463415f84b6 0x5e612d822c82db 0x231a0bfc25b0461 0x96c04b4185844a)) (q (w 0x62e13788c6812f 0x231a0c8c1d5118d 0x9b446341a9852e 0x6ce57b88c68363) (w 0x231a0e3c25b10b5 0x35ec46341cf9ade 0x7566da88c683a7 0x231a0efcd99118d))) (q (q (w 0x290c46341e38622 0x7ae6d088c683cb 0x231a0f6c871118d 0x3a4446341ef9c36) (w 0x83e60c88c683f3 0x231a109c43b118d 0x39ec4634221938a 0x89e7bc88c6844b)) (q (w 0x231a116cdc7118d 0x3c0c46342319c86 0x8d63d388c68467 0x231a093c127118d) (w 0x3e04463423f97d2 0x95e12d8fba8483 0x231a12ec25b1a99 0x8a44634261945e)))) (q (q (q (w 0x99625288c68453 0x231a136c6e5118d 0xbdc463426f894e 0x9ee12d897084ef) (w 0x231a142c6ed118d 0x355c46342899aea 0x3be07788c68517 0x231a0e0c1c1118d)) (q (w 0x2a2c463428d9eba 0xa5648188c68523 0x231a0bac175118d 0x2814463429795ce) (w 0x42e08588c68533 0x231a14dcb35118d 0x245c463429d85aa 0xabe5a288c6854f))) (q (q (w 0x231a15acb1f118d 0x35cc463427d84fa 0xb465ba88c6857b 0x231a16ac58f118d) (w 0x41c463408b8116 0xb6e7bb88c6820f 0x1fa013c027118d 0x2e94463407f84b6)) (q (w 0xb7659788c684b7 0x231a171ca49118d 0x113446342938526 0xbde19788c685d7) (w 0x231a030c061118d 0x63446342fb9476 0x6560ca88c6831b 0x231a180ceb1118d)))))))) (q (q (q (q (q (q (q (w 0xcac46340a5814a 0x6d60da88c68607 0x231a183c5ff118d 0xa3c46340e781ce) (w 0x12e02588c6851f 0x233a186c4d1118d 0xbc11d4311808e 0x20fc7b64329808e)) (q (w 0x8f405c8dab1f72 0x44698329031e 0x237a11ec8d31c2e 0x27fc1d343298c8a) (w 0x80c4fe827f115e 0x186c021862307fe 0xdac2ad85a902f2 0x334c0e489a5133a))) (q (q (w 0x295c18c8691051e 0xfc23d8829100e 0x23440b282750506 0x177419486f3047a) (w 0x232c023818f11b2 0x234c46e84e711aa 0x1922021c0010622 0x3f4431b803d0e86)) (q (w 0xe5a101c00102f3 0x36ac6248fbd05e2 0x26ca11ec18f0c0e 0x18741e386230e76) (w 0x8e410a878919d2 0xf7c15b85a9041a 0x215c0e4825d06ea 0x201c13987a302ca)))) (q (q (q (w 0xcf210ac41704ea 0x12c15a8b43047a 0x1c410a88a9051e 0x63c01784171e42) (w 0x237c46e88d51196 0xc4446980430406 0x189c568404b8002 0x14c6248fbd0c46)) (q (w 0x63c30388af1b56 0x233429788df1196 0xbc0b288570096 0x10c10188dd11aa) (w 0x12e000804711a6 0x14e00081790085 0x2e1a0bcc2190d79 0x8f430383ff065a))) (q (q (w 0x237c46888cb031e 0x2a405082688407 0x295c02982028143 0x12c468811b0506) (w 0x402388dd0086 0x3004147404391a6 0x224a025c18f04c2 0x46406a831918b2)) (q (w 0x232c122825d09d6 0x12c47688d50392 0x10c00082730f46 0x91417c8e168097) (w 0x12c47688d3008e 0x1c42025c0430002 0x1a4419689ff006e 0x234c18886bd00ca))))) (q (q (q (q (w 0xa0c47686f311a2 0x662029c2751556 0x3f439a877108e2 0x224c17d81c9061e) (w 0x61c0868149028e 0x59c18882b908fa 0x14c46f812b11da 0x232c46c804b11a2)) (q (w 0x288c13987a311aa 0x10c00088d304ea 0x91412e80028097 0x63c021804b01ce) (w 0xe02188ed0002 0x1a643b780a10331 0x464187814901fa 0xadc3c882b9030e))) (q (q (w 0x23540c780e70392 0x59c46882730f46 0x237c46580030256 0xc44021804b073e) (w 0xe02188ed0002 0x10e1478b3f13a9 0x63c46c803f0632 0x1e4446b88d511a6)) (q (w 0xc000831104e6 0x22201fc8dd1196 0x12e46b88cb0126 0x72410b88590b7d) (w 0x63c03486230202 0x1e4446b88d51196 0x6ec141874104e6 0xf40408fd10a5a)))) (q (q (q (w 0x12c023818f1fa2 0x44698003007e 0x63c05e8110807b 0x28943df404b91a6) (w 0x7242df80711bde 0x235c46a80470096 0x232c00182730f22 0x14e01e803f0002)) (q (w 0xc0c032c25503a9 0x226469818f0202 0x90c1b688150401 0x178c2f28aeb0e7a) (w 0x27543ea85730732 0x2fc07e8089042e 0x233459b852f16d6 0xbc01e88df00a6))) (q (q (w 0x215c46b88d5008e 0x9cc3a4879102ca 0xc13a88071446 0x234c46e84e71196) (w 0xf601f80010622 0x313c05b80251be5 0x1c404f88770caa 0x7244ea85bf04fe)) (q (w 0x2354023818f0096 0xc139879111ae 0xf401f80011196 0x116c03c8474804b) (w 0x115c0c183c30112 0x233410d84050a5e 0xfc01e88d1004a 0x11c01788dd09ce)))))) (q (q (q (q (q (w 0x288c46b88d511a6 0xc4430987d304ea 0xa3a012c0030002 0xf60c780bd08ee) (w 0x235c01e80df11d9 0x9400088cb0006 0x224c19d8042807b 0x9401e821b164e)) (q (w 0x9cc13a87911446 0x234c46a800311ae 0x4188818f1196 0x9840e080148007) (w 0x104c12588df1f12 0xae4188818f09ce 0x2e41c6826c802b 0x5446e833b1802))) (q (q (w 0x232c469828f0632 0x560018f010002 0x20fc19b8b9d09c5 0x94c4498fb90376) (w 0x4188818f0856 0xc78088cb0572 0x76400f402591ba 0x7cc2f38857063a)) (q (w 0x59420985190e8a 0xae40c785eb0a06 0x236200fc31109ce 0x237c10c801f008a) (w 0x40c788dd004a 0xc78088d31196 0x1f2a00fc0030d82 0xe9c0a6827f009a)))) (q (q (q (w 0x1d6424083190eca 0xacc29287c70826 0x147428788df0432 0x1e440b28857042e) (w 0x1d0413a8aab04e6 0xd9409d88dd0506 0x180a012c8af07a2 0x1c5c1d68d3504a2)) (q (w 0xdc3488f970312 0x9446881790b82 0x224c1b28169115e 0x1641e88c090276) (w 0x235c0c782b90bb2 0x9d455582730f46 0xc4446988dd09ce 0x54465801f1e02))) (q (q (w 0xc36080030002 0x1902000c02f1192 0x4ba001c001082e 0x5600180010d82) (w 0x15e4677401f800a 0x9630987eb00ba 0x237c0bc84bf0255 0x1af423e8691004a)) (q (w 0x232c46886cd119e 0x478082751556 0x14200fc01f000a 0x46968ba300be) (w 0x28a012c01f031e 0x4742b088d501f2 0x7c023818f0002 0xde01288df1196))))) (q (q (q (q (w 0x2344161813302f1 0x2aac01b80031e02 0x9d442b87eb0e92 0x237c0b2861304e6) (w 0xc4400088cb004a 0x40c0284003803e 0x960008d2d1746 0x407480cf01a1)) (q (w 0x12fc46e4037804a 0x23441a4813d115e 0x9446f8037002a 0x215c0c788cb11ae) (w 0x1d2430987eb02ca 0x7c000800304e6 0x404180508007 0x5409b8000802b))) (q (q (w 0x28c0c78122802b 0x224a00fc001000a 0x3ec46881310186 0x237c00f8f010572) (w 0xc00088dd002a 0x39dc0ed40159196 0xc4668001073e 0xd4067401f802a)) (q (w 0xde1da8e2a804b 0x5400f86c10049 0x22a417f40158002 0x960288000803f) (w 0xc0128fd10101 0x160028047031e 0x400a80f101a1 0x4bc0004005800a)))) (q (q (q (w 0x3ba2002c005002a 0x140008e770006 0xb242bb88ae804b 0x236401b88d11066) (w 0x23647a188df0976 0x5400188cb119a 0xe0028001004a 0x400186c10069)) (q (w 0x601788c9000a 0xe2738ca5091d 0x105c78d8c1100ad 0x560e4830e800b) (w 0xe2738003045d 0xb9c20b89330c71 0x12ac5f140258d9a 0xde3af89a0806b))) (q (q (w 0x17ba01ec3a512b5 0x328c683403f98be 0x10e2298451077a 0x269a022c4ab1349) (w 0x275c06e404b8c5a 0x1462708caa809b 0x248445984911259 0x15e19f800080a7)) (q (w 0x33ac06b85330541 0x41c310800118c6 0x1660008141048a 0x176000879d0025) (w 0xb54145841d0861 0x8dc17f812702a6 0x5042e6858b0376 0xbc02c805d0002))))))) (q (q (q (q (q (q (w 0x17e046800e80b3 0x22c20b830705ae 0x9140b880010282 0x1e600084170c32) (w 0x4540d8829b1585 0x87407a8e9d0316 0x39c2040c00106fe 0x33ac6d18083899e)) (q (w 0x41bf808103a2 0xb2c299825e8103 0xf64046829d08aa 0x39c40e1800f0d66) (w 0x61410e835502b6 0x16404040898002 0x15041ff849e8127 0x2584312839d0c1e))) (q (q (w 0x122c03685ab12be 0x20640ac8325055a 0x413a8aab0556 0x1154583805e80db) (w 0x13f45e083ff077a 0x83415588090b56 0x132204fc001030a 0x27e04f89610c4a)) (q (w 0x2864af839512e9 0x27c4678b4911bd 0x8340b287f30142 0x18b4172880e813f) (w 0x11a467482b10c56 0xf424585b7069a 0x24044ad896d12de 0x234c03688af013e)))) (q (q (q (w 0x59442287f311ae 0x9d455582ab1012 0x11c11d406d841a 0x117c3bd406d80da) (w 0x385415588190b56 0x2844b6409f91b2 0x28e1578daa8143 0x83446b809f11a5)) (q (w 0x13142db406d80da 0x9fc0ee40a9929a 0x6f457782ff0956 0x35ac45740b78b8e) (w 0x1a4c2c287af06ca 0x237405b89610c4a 0x215c41488d90002 0x2f6155880902ca))) (q (q (w 0x205fc92f0001 0x13bc02540a38146 0x234c05e8e168097 0x164049806d11ae) (w 0x1b6059800080b3 0xd8c0f180ff1cc1 0x162049c0011ace 0x237a02cc057031a)) (q (w 0x235c46c88d5072a 0x2a6054894e8167 0x205ec2c70001 0xde400040c3822e) (w 0x3461c18000819f 0x206ac3810001 0x8ac00040dd8446 0x39e0a0800081bf))))) (q (q (q (q (w 0x2074c16f0001 0x56c00040f182ba 0x3ee0ac800081f3 0x207ec3570001) (w 0xdf4000410182aa 0x4360a880008207 0x2088c35b0001 0xd84000411786be)) (q (w 0x4761ae80008233 0x2091c3630001 0x614000412b843a 0x4ce1bf8000825f) (w 0x209bc37b0001 0xd54000413d86a2 0x51e56d80008283 0x20a4cb530001))) (q (q (w 0x2e14000414d9696 0x54e0e3800082a3 0x20aacad30001 0x368c00040c7818e) (w 0x56e384800082b3 0x20aec1e30001 0x3a74000416998c6 0x5c60f6800082df)) (q (w 0x20bcc1ef0001 0x88400041858426 0x6262f68000830f 0x20ccce3d0001) (w 0x12400041c1844a 0x71e26b80008093 0x20eac4250001 0x351c00041d99dbe)))) (q (q (q (w 0x78e16f800083bb 0x201cc0390001 0x49c00041ed99d6 0x7be5058000824f) (w 0x2101cfbf0001 0x1c00042139736 0x8561328000800f 0x210bc26f0001)) (q (w 0x1334000421b8f62 0x88620f8000843b 0x2111c2850001 0xa2c00042258512) (w 0x3be07780008457 0x2117cbd90001 0xa440004239851a 0x90e2f88000847b))) (q (q (w 0x20bac1750001 0xb2c00042518b9a 0x95621f800084a7 0x2085c10b0001) (w 0xc2c00040f381e6 0x97e708800084bb 0x2130c51b0001 0x74400042659666)) (q (w 0x306060800083a3 0x2136c5870001 0x1a8c000426f8b16 0xa161ac80008507) (w 0x2144ca470001 0xb54000428b8a52 0x22e0458000851b 0x2083c1070001)))))) (q (q (q (q (q (w 0x9c000428f864a 0x4e0098000804f 0x203fc07f0001 0x359c00042919212) (w 0xa7617180008537 0x2037c06f0001 0xbdc00042938526 0x1860308000855f)) (q (w 0x202bc0570319 0x2c1c000418d83fe 0x2be057800083ff 0x6ea000c3270001) (w 0x6260c481b38366 0x16402e42b38536 0x85c0f282a6856b 0x3ec081821504da))) (q (q (w 0x3a40f38260842b 0x2d2445742b7853a 0x1e7446788dd11be 0x5943f988d3042a) (w 0x16447682b500b2 0xad60d482bc842b 0x3a413e808d0f85 0x14e22f80528573)) (q (w 0x4a10ac2151c25 0x18a446f42bd808e 0xc4446e88d511b2 0x85415ec2bd1192) (w 0x59c051421591a6 0x16447682148147 0x2aec1194059805e 0xbac333823b035e)))) (q (q (q (w 0x184099822f03ba 0xa7408e82931152 0xa9a0b3c0e700b2 0x2adc11d41af82da) (w 0x59e0b38215811a 0x233c59b84e711b9 0x5b4625853a8467 0x34425081bb0842)) (q (w 0x3362153c12f01ce 0x5b433385fb0f7a 0xa9c07380d50376 0x6ea06ac293023a) (w 0x8416042c3819e 0x8c40bb808f13ea 0x5b415a80ed046a 0xa9c06a82c3036e))) (q (q (w 0x8cc2468487001e 0x59430987f30fbe 0x234c0b38e6108e6 0x4bc02c8293023a) (w 0x22a4167408f81ce 0x2a4c2ef889481ab 0xf4c4548ea30462 0x4bc07c800f057e)) (q (w 0x3b602c823b0282 0x188c46a85b711ad 0x50410680ed070a 0x72c46b40ed81ce) (w 0x138426f88d50432 0x101c0bb802b119e 0x5b415a82350462 0x9d455581650fe6))))) (q (q (q (q (w 0x16414980ed01aa 0x4bc07c800f042a 0x23c46980e701f6 0x23468b8cc68057) (w 0x23c2eb8232811f 0x79c0f088d3001e 0x1e74097826108e6 0x35607385b50056)) (q (w 0x6ec0f081211d75 0x3b63ce81af011e 0x5b433287051331 0xb3a090c1630376) (w 0x484203829f056a 0x233c11984731d76 0x5943f980fb0f3a 0x3c07686130fbe))) (q (q (w 0xac09780d501f2 0x39c02c82930b6a 0x112416e402b91a6 0x7e411d8e5909be) (w 0x2f40f181551cc2 0x16414e8dbb01b6 0xac09e80fd025e 0x254c4af40d581ce)) (q (w 0x2c11f81808243 0x356015805901aa 0x11cc2eb823311a5 0x85c0d78e610f3a) (w 0x3f409e80d501d2 0x164073812f0056 0x6ec13b83008057 0x356149829b03f2)))) (q (q (q (w 0x354074c8a9024d 0x42a015c02b00b2 0x35608881231152 0xac030c18f00c1) (w 0xae017805700b2 0x15e05784ab1625 0x16609e80bd0385 0x42e04687c305b5)) (q (w 0x234202bc0570101 0x235c46688d51116 0x15c0c2808082c7 0x15e122802b02ba) (w 0x25604a83950b39 0x92418c8fdd1fd1 0x28410d80950226 0x25441f888e82cf))) (q (q (w 0x2b341248c1708e2 0xa7405e81bb02ce 0x4ac0b288570216 0x83446b80a10152) (w 0x2aac08e82ad0916 0x59e122810704ea 0x59c13f81150155 0x28401c811d055a)) (q (w 0x834054802b11ae 0x223a055c245020e 0x2aa0b3cf93182e 0x2544c140ab80ae) (w 0x28418c811313ea 0x11c40b34095841a 0xb94233804a82cf 0x16dc18f82fd038a))))))))) (q (q (q (q (q (q (q (q (w 0xd34444803d12de 0x59c4ad89451202 0x6ec22982d9077a 0xea408a82370316) (w 0x211446b80a1012a 0xaac404816510ae 0x41c10680a90256 0x1894179403d848a)) (q (w 0xe9a025c94112c2 0xef4229818b0206 0x139c089810f0632 0x235c05180a1115e) (w 0x1f7c055818f0622 0x834054802b0c26 0x2561228057020e 0x235c1228107013d))) (q (q (w 0x25412281070152 0x12a04ac057041a 0xd9408c404b816e 0x122c4b78d3f055a) (w 0x234c0258945069a 0x2374122810711ae 0xaac40482751556 0x384c0b2882910ae)) (q (w 0x15e0158057012a 0x8dc0858039055d 0x15c095826d0376 0x3c0468188812b) (w 0x25404fc0c70536 0x234c70b80570116 0x256073808080af 0xf2050c2190af5)))) (q (q (q (w 0x15c0a0802b012a 0x256306829c807b 0xe9a01ec03d00b9 0x269477e89f5022a) (w 0x504095802b0ada 0xaf446c803d00ae 0x8841328170807b 0x91408386210266)) (q (w 0x20402588d880af 0x59441488dd11ae 0xf402b82ab1012 0x56415c404b8056) (w 0x1140d940578222 0xf4025826f04a2 0x267c0c2403d9c2e 0x5640418110808b))) (q (q (w 0xf601e88d28097 0x206022815d0309 0x182a041c06d0079 0x12ec4d28a7f006a) (w 0x206446a88df11ae 0x20c12281070556 0xd670b803d11da 0x23b40368245020d)) (q (w 0xd601a88d2807b 0x22a4041c2770ccd 0x186c12d83528147 0x22a401c823c8153) (w 0x91404040ab806a 0x8342db88d48103 0x235c33281790c46 0x2ac454813300ba))))) (q (q (q (q (w 0xa2c46f40ab806a 0xac055803511a2 0x30040ee8ea28057 0xa4c01ac8a909ba) (w 0x1b145cb802a8157 0x82409a402b8056 0xd945b688de816f 0xf2c26f88dd038e)) (q (w 0x53c3f18541106a 0xac24681ff04aa 0x237a085c29d0476 0x53c42b85410b2a) (w 0xd9407f81650a72 0x237414d82210246 0x42e10a802b0216 0x39c14e848d1cc1))) (q (q (w 0x37340d48c7c821f 0x6ec048814f0abe 0x8e4077848d04aa 0x97414d80af1c02) (w 0x8ec0ae810f0126 0x24608582450056 0x24e2b183330a75 0x3be0dd81e50469)) (q (w 0x42c087c1050055 0x62c0d880328227 0x2ddc5c1866507f6 0x1364089859f106a) (w 0x24c09584db09a6 0x39c2638e61090e 0x244005825d02ba 0xeea019c02b0216)))) (q (q (q (w 0x157c0df40919a2e 0x1e7404782b68127 0x15403c809f0b6a 0x8a202ac02b0126) (w 0xbfa024c04902f6 0x124146802903ca 0xa607380af0536 0x48a024c12f056d)) (q (w 0x16d4024807983ee 0xaca047c0330052 0x3c047853f00b6 0xa42da8049018e) (w 0x9b407740498066 0x16e01980490256 0x3dc047c1ab0505 0x16c0c585d7166e))) (q (q (w 0x1240048e6108e6 0x1543ce88cf0052 0x398403c802b0066 0x15401480490012) (w 0x7d411d40098066 0x20a014c70b0b3e 0xa4083803383f2 0x89431082390536)) (q (w 0x12612280e70102 0x6ec75182070601 0x4cc14480bd02ea 0x13542cf40558256) (w 0x16e7828453142e 0x12cc56580e31759 0x8ec02a809480f3 0x16602c828880ab)))))) (q (q (q (q (q (w 0x7e426f8eed18f9 0x2f406d8dbb0376 0x12cc11d8b2d0512 0xac024829d00b2) (w 0x235a02cc12f0256 0x133c387862308b2 0x16400582890952 0xac004804900aa)) (q (w 0x8340594055841a 0x24015804900aa 0x37cc043864e80b3 0x2340c586670cca) (w 0x12402c86471036 0x154095802b0012 0xb3c0fe8f7c80ab 0x1d40c040598cce))) (q (q (w 0x20640b140758952 0x12410680550556 0x235a02ac02b0012 0x6f446c88d50b8e) (w 0x21e155880905fe 0x21c049c1c1001d 0x902043c08b03a6 0x2be04680958f86)) (q (w 0x15446e8105010e 0x28c004802b0092 0x17d446e404980aa 0x6ec11b82cd0f3a) (w 0x124004802b04da 0x12ec27f40098256 0x235c46f88cd11a2 0x2334419818280ab)))) (q (q (q (w 0x16449c807111aa 0x27a02cc8cf059e 0x124004810f0116 0x26004829b0066) (w 0x1c4c044849704a5 0x2cc0a080e70ac6 0x39c10680090056 0x4bc073805a8067)) (q (w 0x1240c5816e8093 0x4ac01580f50476 0xcc07380090282 0xce073820d0166) (w 0x167c0c587fd0f7d 0x206c42986470796 0x183414e80f900f2 0x39c01580330476))) (q (q (w 0x155c09040338012 0x232428286751126 0x32cc5de847309c2 0x1c4c3488253092e) (w 0x9d455585631ce2 0x102457540498166 0x33a431680c50562 0x16dc1a5867709fa)) (q (w 0x237c10c88cd14fe 0x235446488dd11ae 0x44024823b0a8e 0x83401580f9053a) (w 0x202400481410256 0xcc13a8aab0556 0xaac40c816301ce 0xce10680e70066))))) (q (q (q (q (w 0xee015803b0475 0x96c11d88310b3d 0x8e4299803b020e 0xee122802b0c42) (w 0xac2b182a103d9 0x126004803301f2 0x235446c85dd0a25 0x191a02dc1651052)) (q (w 0x49c13f805b00be 0xec07c80f111ba 0x43c02480090066 0xee019800901d2) (w 0xa42cf85790445 0x1884083823b03ea 0x137a014c2450472 0xc5c0be84491b36))) (q (q (w 0x1834418821f03a6 0xa412d823b1cba 0xac3108e010472 0x74a014c08b048a) (w 0x4cc0ac4049956e 0x8ec024808d001e 0x2540e940498116 0x3842a5801c80b7)) (q (w 0x177460b80eb05ca 0x86446c88d114fe 0x12446a88d711be 0xaac42288571012) (w 0x28c46e844102ca 0xec01980090052 0x8ea014c10f003b 0x221c2a0802b15c6)))) (q (q (q (w 0x4ec30987eb11a2 0x2334419860b0c46 0xaac40c88d514fe 0x74014808111ae) (w 0x17400ec0090076 0x9bc03582fe8053 0x20242e181bd036a 0x235446c85dd0556)) (q (w 0x7401481070b52 0x39c05180e711ba 0x7845d48eba8067 0xa7404680910abe) (w 0x16d407c879d144a 0x2400e803301fa 0x23c08d403b8056 0x1774289827f0f3a))) (q (q (w 0x235446488dd11a2 0x20a402e803b11b2 0xcc00e802b02ca 0x3e4076829c8077) (w 0x162024c0fd0256 0x12402e86470316 0x24095803b0f3a 0xee01985b5003a)) (q (w 0x24093826f03c9 0x802024c03b003a 0x237c45786590a9e 0x177402e81030a26) (w 0x215c46c88d511a2 0x15c1b281651052 0xcc045801d0092 0x132a024c03b11ba))))))) (q (q (q (q (q (q (w 0x354031831b01b2 0x1e740fc80c302a2 0x16d401d80490106 0x74004802b0066) (w 0x12600e879c8077 0x860108023030d 0x237446681310a5d 0x7401d879d11aa)) (q (w 0x28dc457401d8056 0x150401488df0b4e 0x233446888870a5e 0x12446a88dd11ae) (w 0xcc00e86130fd6 0xac004813b0076 0x7605781ee8013 0x2407380a90079))) (q (q (w 0xd40594023848a 0x24106812b00da 0xc12019c0230053 0xe8429c82ff1b3e) (w 0x388c00580ff0746 0x97414d8123022e 0xd6004802b0066 0x16c14a808d0125)) (q (w 0xc4466403b8116 0x2d04186803b11aa 0xd94113403182d2 0x7042a7829504b2) (w 0x8b446f88d9115e 0x5a402d88d711a2 0xc601881a50146 0x23344688a7f0a2d)))) (q (q (q (w 0xaac40c803111aa 0xd401481690146 0x23b401580090046 0x2bc418740238012) (w 0x2354464822d055a 0x6ac1c983a30222 0x2471186c3024e 0x1e8c07c80330056)) (q (w 0x3ba2014c02304e6 0xa4004802b076a 0x233a014c0090156 0x234446f88af02d6) (w 0x4ec01584bf0d86 0x8c30987eb00da 0x2447680290012 0x8e28488ce8013))) (q (q (w 0x3a004c02f0011 0x237a014c0f901e2 0xd9446e88d70b0a 0x2364115811d0057) (w 0x247808009031a 0x27d40538c6c8063 0x64411b83a903be 0xce469818d0256)) (q (w 0xea414e818b1535 0xcc0dd8147017a 0x24018813d0256 0x2f454d829c8067) (w 0xc641d4818b03ca 0xcc58185c90496 0x1b34018813d055a 0x14e447c40338012))))) (q (q (q (q (w 0x1f1c2a0847308fa 0x240447f8907182e 0xcc42b8aab120a 0xc4156816504ea) (w 0x2436688cf031a 0x131c02a403381ce 0x634097820d0d9a 0xd607380330012)) (q (w 0xd406d8e6100a9 0x4bc073820d0066 0x3c04004818d0062 0x9440dd40318012) (w 0xc400480a50536 0xce2e982fe8063 0x6ec0ee823f0239 0x4ac01880090136))) (q (q (w 0x172c04e88ba806b 0x211201dc6670cca 0x17cc1ea403d82ca 0x237417a88d28093) (w 0xa6c03281ba80ab 0x170202bc297022e 0xc202cc8d10432 0xc601a800900ae)) (q (w 0xee201ac18d0011 0x22bc46888df0a9e 0x43407c8057806a 0x1b3446782d1053a) (w 0x16e018813b0012 0xffc29b8b2105a5 0x305c30788d30a82 0x63446f862508be)))) (q (q (q (w 0x237446c88d7119a 0x215c10680090d9a 0x16c155881902ca 0x1b34004405f81ce) (w 0x184c3f5805f0046 0x39c018813b00b6 0x1a4c01e81cc8047 0xc642ed88dd11be)) (q (w 0xafc4548ea30cce 0x504095811f0376 0x3e414e81450092 0x8c07381730062) (w 0x337c1c7403d8012 0x12625984230192 0x234c23e84e70271 0x12446e88d1115e))) (q (q (w 0x6ec0a0812f0276 0x1b34467812b023e 0xb4414e810d007a 0xc4004802301ce) (w 0x19942e580ac8093 0x12400488a90cce 0x12601180e70256 0x1b3446785b30a11)) (q (w 0xc409d800900b7 0x184024803d01ce 0x8e0048f010046 0x75413e8b6508a9) (w 0xf611181590182 0xbfc12780a50585 0xf401a819b0ba6 0x2414c802903de)))))) (q (q (q (q (q (w 0xc2024c0230062 0x33c0f2405f8052 0x238c2ab889280c3 0xb9c27a88c90432) (w 0x44410e82ed032a 0x1b3446780610442 0x9c01088dd006a 0xc4004812700be)) (q (w 0xb1412140218046 0x61a013c1eb0352 0x17e06080358ba6 0x12401382510585) (w 0x17c00480310046 0x114011800903de 0x9e01880490042 0x40c08882ad00b1))) (q (q (w 0x151436688cf031a 0xc40048021004e 0xa6400740218046 0x2bbc0428ee8804f) (w 0x3c4013800f028a 0x8c018800901f2 0x43408080268093 0x2436688cf00ae)) (q (w 0x12401180310276 0x24010804900b6 0xf2010c0310276 0xa64014801d03ba) (w 0x8c01082970062 0x3a4018401d8012 0x112013c0230042 0x8c00e80270066)))) (q (q (q (w 0xd2014c0090062 0x114014829f058a 0x24018801d004e 0x51400f401d8042) (w 0x240118021003a 0x7e6718178803b 0x7e406881591319 0xa6414b81d1003e)) (q (w 0xec0bc401f8012 0x8c010801f003a 0x8445480310012 0x29cc0e78c4e803b) (w 0xc40048279041e 0x22a400e80210046 0x1b3c0048f010042 0x2600486c10012))) (q (q (w 0x196c3e08e390399 0x1264232846b0502 0x9ac1dd87f10bc2 0x112c03883cb04ce) (w 0x234c0b7831908a2 0x21140f48013054a 0x241558a1f02ca 0x7e0af8450803b)) (q (w 0x761068009003a 0x2c00e81ad003d 0x2d40b7401d8012 0x7e0d082a50212) (w 0x7c010c1d700ed 0x185c31e801d012e 0xe14440824d02fe 0x2c099820d0012))))) (q (q (q (q (w 0x2c0c0c086c3001a 0x7614480130266 0x23742ca854f11a1 0x215c011c8df003f) (w 0x474457836502ca 0x741228005045e 0x4dc13d40278302 0x240c08027023a)) (q (w 0x3044219814c804f 0xe40d685a317ae 0x1172014c2450aaa 0x2e417740318342) (w 0x184c3fc8031105e 0xc606e81bb0802 0x47401881ad1605 0xa612285550052))) (q (q (w 0xd940818023115d 0xc22011c16510ae 0x354c26183d7182a 0x47415682751406) (w 0x13cc27d83b28067 0x16b423d8d370bba 0xdc433b874d0eee 0x237c46e801f0d26)) (q (w 0x2c0c0d2874b115e 0x474156803311b2 0x215c55580290046 0x59413a8829108a) (w 0x3742aa81bb03d2 0x2cc10682450c0a 0x741068009004e 0xe40d1823a803f)))) (q (q (q (w 0x83400f8021023a 0x3f72011c1810012 0x3404b81a10d2e 0x3740dd82a50016) (w 0x21a2013c20d0042 0x3404b8039035a 0x3740dd82a50016 0x7c011820d0042)) (q (w 0x14c09440298012 0xf8426f88cf1dce 0x2d8c2c184af076e 0xc405c88d902aa) (w 0x6ec20080270016 0x71c106802101ba 0x1172013c11d01fe 0x840148027035a))) (q (q (w 0x24106801d003e 0x7410680b30046 0xea40d68038803f 0x8e19c82a50e72) (w 0x8040a1813f1711 0x11f42a7816b0a4e 0xd9446f88af11a2 0x3c08e822f0022)) (q (w 0x110406f86050302 0x215c30987eb119e 0x7400286c302ca 0x234a008c01f048a) (w 0x12fc14388d1032e 0x149a013c8cf03b2 0x22bc468847d0a9e 0x11441ff802711be)))))))) (q (q (q (q (q (w 0x8c008800b02be 0x1b0c46786130fd6 0x740048245000a 0x4606e81bb003e) (w 0x6ec00880230041 0x7c106800901ba 0x46106801d0166 0x760b4824502b5)) (q (w 0xac110401f8022 0x2aac0b482ad0916 0x44091801f04ea 0x25841c98014803f) (w 0x236478786c3120e 0x8628680b6802b 0xc4c010801511ad 0x215c0aa8b630a82))) (q (q (w 0x2413a8a0302ca 0xda005c00b06ca 0x8c00582751556 0xab406680d30672) (w 0x97409181bb02a6 0x740b481490442 0x2e0048011003e 0x4619c82a50751)) (q (w 0x604687800d02fd 0x5a414484891a6a 0x45a006c0090016 0x1a200ac61b0416) (w 0x32fc6b0401d93f2 0x26441f80a711a6 0xdd4038801d1c06 0x59442b8015041a)))) (q (q (q (w 0x86446f8d350376 0x3400488d51192 0x56005824504be 0x76158831d0611) (w 0x7e15588090085 0x5c316804f15d5 0x5e1ba85b709fa 0x64010ca4107bd)) (q (w 0x176c15d801715da 0x33a43c48677003a 0x237c53f81c91f52 0x235410c88dd11ae) (w 0x2aac50182ab1012 0x54464800904ea 0x3cb200ac00d0016 0x97c75a40178bf2))) (q (q (w 0x660058015048a 0xdd40f88211007d 0x7c46a401d87be 0x110c466401f80e2) (w 0xfac34d801d003e 0x29fc0e48fa90f12 0x2aac46a88d711be 0x6415582751012)) (q (w 0x1b5400686530012 0x2e464800b002a 0x15aa006c3190bf9 0x51c10688d51a8a) (w 0x287c00580cf0536 0x2e46480090556 0x99a00ac1c907ad 0xe4a00cc2ab143e))))) (q (q (q (q (w 0x10407983d916fe 0xc3c06582a91ba6 0xab400783ab0752 0x834088819902b2) (w 0x2c4cf801507be 0x280c0e480cf048a 0x234a007c00904ea 0x29c1ce826300a2)) (q (w 0x188c46f88dd0432 0x273c33283190662 0x2354007827f0752 0x167a007c8c9019e) (w 0xe42fd8b2d0176 0x8ec55a83a91e5a 0x97c0dd8d35002e 0x3e122800f13ca))) (q (q (w 0x3c8466e815902c1 0x2c40d0820d00f6 0x9fc12b801507be 0x5e0678291139e) (w 0x345446984ef0765 0x11ec19183e91126 0x16342ee8a7d0642 0x72400b88dd0432)) (q (w 0x235446488df11b2 0x20a442288571012 0x2c12281650556 0x33c16c8009001e) (w 0x7e0cd8220802f 0x100446e8ac70b19 0x540dd81d70022 0x2354106814101ba)))) (q (q (q (w 0x7c0b2884511b2 0x2400780171192 0x62007c00b048a 0xeec626845300e2) (w 0x10cc4ae84b504fe 0x1c4c3878d0f0a66 0x44f9820d0282 0x9140048af50c6e)) (q (w 0x83403a81ec8003 0x46134826b04fe 0x18dc4f981410545 0x8340ac401595ea) (w 0x4cc0e483750022 0x23744e98a7c8023 0x2c00086c311b2 0x235415588090026))) (q (q (w 0x5600a814a8003 0x117c00bc1a311a5 0x380c466801511b2 0x287c00880710002) (w 0x72400582450556 0x3c009800911aa 0xaec57640019192 0x743498ce90cee)) (q (w 0x9d4555869b06ea 0x3ea40e4831f07d6 0x82007c2ab1012 0xaac4048fa90bb6) (w 0x3ea42ed8c4f0082 0xc7c1de82ab1012 0xac1c911ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,129208052793459),(1,72846451146494834606006328),(2,9298240006267967594703),(3,12349341841),(4,46),(5,126456052269171),(6,113645852902098896549503001),(7,20771520188574641822291274345979428870),(8,747792255001593124750335795214),(9,2072790),(10,8892384549069639835695),(11,14429593696),(13,309521584070576447957808676896),(18,8671010169867168505971),(22,93696215596118192817561625),(23,183),(28,1835197),(35,1761313),(37,626470204061502300142557282419),(38,15100747921),(42,1117015859064922144),(46,2072690),(51,544998782669348889),(55,66497856874319423049252979),(57,88520954486863),(58,819753550284472435),(62,1892472),(63,9335137997462036176943),(80,76171477202630146213634145),(83,9150269676430492966967),(93,15101305032),(95,14698234013),(101,927838840822292495),(103,1548469),(114,138555177050272),(125,14698127515),(129,1548445),(141,963853891261915191),(146,16174653600),(150,85770296336475),(152,15101288601),(153,2072765),(171,307043890308155370335036063782),(178,413),(192,819754100241612915),(198,2072807),(201,933974),(207,15100780697),(220,1693419988130267224),(232,1139510772894089331),(236,16711393433),(237,16107307087),(253,1711436585663037532),(257,11611144337),(258,1053962173397303378),(265,12349317273),(268,138555109056627),(291,62476251402708055010567876863376916520),(305,66528238829624),(312,931039717331005828323848421448),(313,432),(314,420),(322,97867072225433),(323,123155504037921),(327,14698299549),(328,16711590048),(336,9335043393282626437235),(341,424),(392,704545),(394,123709890822259),(399,517972787932479526),(421,63779392733266),(435,311),(474,136904298946705),(479,36574286124867380446691360),(495,463901001410535438),(521,563016481593032760),(534,15100682333),(540,136899936362641),(542,563013732679901276),(546,896306371543924375888534757391),(551,113813011087375),(584,563003285641101341),(605,131957099831405),(625,123155772473377),(641,309521583996820999609073983521),(644,104580717454789895864901658),(666,111834788881267204559659058),(696,36574286205931623916429337),(702,4612231017211802493020),(763,132502493855897),(771,132501889851545),(777,428),(783,4612231007314721300512),(793,33853944816841031007174696),(794,1058466322848481437),(797,871580820129416288927610495008),(799,71032915311551844602994890),(924,136900540366993),(939,123709487841433),(968,3547439),(974,1761394),(983,14020088509751603503133),(1011,15101141145),(1013,3514715),(1020,3514721),(1028,3481959),(1036,3481963),(1046,1842038771873669164),(1047,1135030266030686301),(1055,11342651537),(1142,2039922),(1220,3449209),(1234,16107307105),(1272,15101296793),(1283,15100747869),(1305,3416445),(1343,128650578813027),(1365,3449203),(1409,103366106898592),(1415,138553499271261),(1444,106390084357094681826557981),(1468,132503768924176),(1469,13356005721448725102666),(1534,12617777209),(1600,1135039612953878729),(1647,127007486197961),(1648,1058472920723677391),(1736,103366241026201),(1760,1135028616763613340),(1801,16107962574),(1832,128657693171867),(1857,9298172442926029996188),(1918,88520954617953),(1920,1892466),(2004,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2573786 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x3ea446c865b07bd 0x4155880911ae 0x113c00cc00911aa 0x5446c8b7b07fe) (w 0x237c53f82ab1032 0x446b831f077a 0x5600488d50392 0xf143298443001d)) (q (w 0x3e00481c9063e 0x3c46c84450031 0xaac40c8015119a 0x235c18f88df14fe) (w 0x2446a81c90002 0x394422880ca801f 0xba415080750756 0x1c403f80d70302))) (q (q (w 0x55c18f40158266 0x4cc0e8804a8033 0x641068011002a 0x1bcc46a88d70392) (w 0x9cc3c8800b001e 0x646480010012 0x1b34000400b831a 0x463608000801f)) (q (w 0x134003800d1125 0x233c0ed8007835a 0x1b0446e8e130d9a 0x237c4668165108a) (w 0x2ff2006c0010016 0xe4469800300e6 0x27c43f383148007 0x19c4498003002b)))) (q (q (q (w 0x4446e86cd119e 0xe000800d119a 0x164c0038017119d 0x21da003c8dd1c26) (w 0x2364231845f002e 0x10b4102400d919a 0x76c4688e1308fa 0xed44694011919a)) (q (w 0x34467801108be 0x1c46681db11b2 0xc0b2884503b6 0x1e466800b11be) (w 0x234c230807316f1 0x4b2006c1310072 0x4ec1568205050a 0x2344284853508fa))) (q (q (w 0x233c0338893001a 0x1c36088dd0d9a 0x2aac30987eb0002 0x2c46f800304ea) (w 0x3ec0374003919a 0x11cc31f88d2800f 0x86446e834b0c76 0x105c00285a90d82)) (q (w 0x1b3446786130ff2 0x1600080030016 0x27c40cf8e830629 0x46c30f88d30356) (w 0x1446886c111ba 0x2c46f86cd119e 0xec413840058002 0x7cc41686331022))))) (q (q (q (q (w 0x7ec0dc82e106e6 0x28cc4c4801b077e 0x22bc3fa87f70ab2 0x237431a84e70c76) (w 0x337c46788d30432 0x105c67080250d82 0x2c46f80030b76 0x1432986050002)) (q (w 0x234c30f807c8007 0x233c000800b11be 0x1600188d1001e 0x224a006c31513e1) (w 0x86446e8571002a 0x3c46780050d82 0x4005800311a2 0x3bf400388ae8007))) (q (q (w 0x234c01c80a70f5e 0x19c4f88892800b 0x237421e8541000a 0x59442b86c10432) (w 0x1b04050400791be 0x281c08d400f91a6 0x1b0410c88dd087a 0x12ec00388d1001e)) (q (w 0x436688cf11b2 0x2c46f800311ae 0x22bc18c8212800f 0x3e2738b4904c6) (w 0x3c4698c810019 0x86446e80671126 0x233c3f980070d82 0x237c00186cd02ca)))) (q (q (q (w 0xbc464800b0002 0x2fc0818b028003 0x80c0dd4003851e 0x138c39c818f09c6) (w 0xa1a003c18f0522 0x63c003843903b2 0x15441238004800f 0x17a418e8541161e)) (q (w 0x215c28184130afa 0xbc4648165108a 0x11c009821911be 0xc4400388dd09ce) (w 0x33c1d5400591a6 0x104c2fb83190376 0x236409288dd014e 0x1c46e84e7000a))) (q (q (w 0x2324188818f11a6 0x11c00988df005e 0x11c00980e4800b 0x1e000818f000a) (w 0x1600080150009 0x237400280671125 0xc4401788c9000e 0x1647680018002)) (q (w 0xb2003c0011e01 0x402e400b86ce 0x23740058192801b 0x4004889311aa) (w 0xbc4648007000a 0x1e0678d90800b 0xe002819d0005 0x20fc10180070375)))))) (q (q (w 0x2694003c005034e 0x139c248400991a6 0x3446f88af11ba 0x43ce88cf11da) (w 0x234c001800709c6 0x140ce86068007 0x233c47680548017 0x2c41780010f3a)) (q (w 0x138c001800d0012 0x600480070016 0xe00081310009 0x168c0cf8dc10175) (w 0x6ac3ab80130006 0x50002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  intro h15 h40 h55 h59 h61 h79 h95 h96 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573786 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1008 82),Z1860,(R Z2697 u114 114)⟩,⟨⟨Z329,Z3908,Z329,Z329⟩,Z1186,Z2080,(R u123 Z2942 123)⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,Z1344,Z2254,(R Z3200 u61 61)⟩,⟨Z712,Z1532,Z2380,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1053,(R Z1901 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u40 Z362 40),Z3931,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u96 Z1222 96),(R u34 Z2128 34),(R Z2989 u50 50)⟩,⟨⟨Z581,Z4105,Z581,Z581⟩,Z1403,Z2283,(R u63 Z3265 63)⟩,⟨(R u96 Z817 96),(R u96 Z1644 96),(R (R Z2484 u111 111) u128 128),Z3578⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3849,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1087 18),Z1958,Z2793⟩,⟨⟨(R u1 Z423 1),Z3958,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1260 u17 17),Z2177,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z626,Z4127,Z626,Z626⟩,Z1453,Z2329,Z3331⟩,⟨Z924,Z1763,(R (R Z2615 u55 55) u59 59),Z3641⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1140,(R u40 Z2020 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,(R u18 Z1299 18),Z2223,(R Z3093 u59 59)⟩,⟨⟨(R Z666 u79 79),Z4157,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1498 u125 125),Z2357,Z3437⟩,⟨(R Z964 u81 81),(R Z1795 u97 97),Z2654,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z1868,Z2710⟩,⟨⟨Z336,Z3914,Z336,Z336⟩,Z1198,Z2096,(R u123 Z2953 123)⟩,⟨⟨(R Z559 u79 79),Z4053,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1363 u59 59),Z2261,Z3222⟩,⟨Z721,(R u96 Z1538 96),(R u63 Z2390 63),Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R u34 Z1911 34),Z2757⟩,⟨⟨(R u40 Z373 40),Z3937,(R u40 Z373 40),(R u40 Z373 40)⟩,(R u96 Z1228 96),(R u98 Z2145 98),Z2997⟩,⟨⟨Z588,Z4111,Z588,Z588⟩,(R u96 Z1421 96),(R Z2299 u61 61),(R u63 Z3270 63)⟩,⟨Z821,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2488,Z3593⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3860,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1103 82),Z1997,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z434 65),(R (R Z3964 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,(R Z2191 u59 59),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z638,Z4131,Z638,Z638⟩,(R Z1470 u61 61),Z2333,Z3339⟩,⟨Z935,(R Z1768 u33 33),(R u123 Z2622 123),Z3661⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3882,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1154 u55 55),(R u40 Z2027 40),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z498,Z4029,Z498,Z498⟩,(R u82 Z1316 82),Z2230,(R u123 Z3101 123)⟩,⟨⟨Z674,Z4161,Z674,Z674⟩,Z1507,Z2362,Z3447⟩,⟨Z970,(R u34 Z1801 34),Z2665,Z3738⟩⟩⟩,⟨⟨⟨⟨Z88,Z3800,Z88,Z88⟩,Z1027,Z1881,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z348 u79 79),Z3918,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1211,(R Z2111 u97 97),Z2965⟩,⟨⟨(R Z564 u79 79),Z4059,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1369,Z2267,(R (R Z3226 u125 125) u128 128)⟩,⟨Z788,(R u96 Z1542 96),(R Z2404 u15 15),Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u81 81),(R u40 (R u34 Z1918 34) 40),Z2768⟩,⟨⟨Z387,Z3945,Z387,Z387⟩,Z1239,(R u98 Z2157 98),Z3004⟩,⟨⟨Z613,Z4115,Z613,Z613⟩,(R u96 Z1432 96),Z2309,Z3319⟩,⟨(R u18 Z890 18),(R u34 Z1719 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3598⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3864,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z443 65),(R (R Z3971 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1283 u81 81),Z2198,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z650,Z4137,Z650,Z650⟩,Z1478,Z2341,Z3384⟩,⟨Z948,Z1780,(R u123 Z2634 123),Z3684⟩⟩,⟨⟨⟨Z300,Z3886,Z300,Z300⟩,Z1161,(R u40 Z2031 40),Z2922⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R u82 Z1325 82),Z2236,(R Z3123 u128 128)⟩,⟨⟨Z692,Z4165,Z692,Z692⟩,Z1519,Z2367,Z3471⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),Z2678,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3806,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,Z1893,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z353,Z3924,Z353,Z353⟩,Z1215,Z2117,Z2971⟩,⟨⟨Z571,Z4063,Z571,Z571⟩,Z1394,Z2273,(R u63 Z3235 63)⟩,⟨(R (R Z798 u15 15) u32 32),(R u63 Z1566 63),(R u40 Z2453 40),Z3572⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2782⟩,⟨⟨(R Z405 u104 104),Z3952,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1248,Z2170,(R Z3015 u114 114)⟩,⟨⟨Z617,Z4121,Z617,Z617⟩,(R u96 Z1438 96),(R (R Z2325 u111 111) u125 125),Z3324⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,(R u40 Z2014 40),(R u40 Z2875 40)⟩,⟨⟨(R u65 Z450 65),(R (R Z3977 u15 15) u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u123 Z2210 123),Z3086⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,(R Z1494 u95 95),Z2345,Z3410⟩,⟨Z952,Z1790,(R Z2643 u119 119),Z3718⟩⟩,⟨⟨⟨Z316,Z3901,Z316,Z316⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,(R u82 Z1332 82),Z2242,Z3196⟩,⟨Z697,(R u96 Z1527 96),Z2371,Z3491⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),Z2691,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1009 82),Z1862,(R Z2699 u114 114)⟩,⟨⟨Z330,Z3909,Z330,Z330⟩,Z1188,Z2083,Z2947⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,Z1347,Z2255,(R Z3201 u61 61)⟩,⟨Z716,Z1533,Z2381,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,(R Z1903 u97 97),Z2753⟩,⟨⟨(R u40 Z363 40),Z3934,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u96 Z1223 96),(R u34 Z2131 34),(R Z2990 u50 50)⟩,⟨⟨Z584,Z4108,Z584,Z584⟩,Z1404,Z2285,(R u63 Z3266 63)⟩,⟨Z818,(R u96 Z1646 96),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3579⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3854,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),(R u40 Z1965 40),Z2794⟩,⟨⟨(R u1 Z424 1),Z3959,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,Z2181,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z627,Z4128,Z627,Z627⟩,Z1455,Z2330,Z3333⟩,⟨Z925,Z1764,(R (R Z2616 u55 55) u59 59),Z3642⟩⟩,⟨⟨⟨Z249,Z3879,Z249,Z249⟩,Z1141,(R u40 Z2021 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,(R u18 Z1303 18),Z2227,(R Z3094 u59 59)⟩,⟨⟨(R Z667 u79 79),Z4158,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1499 u95 95) u125 125),Z2358,Z3439⟩,⟨(R Z965 u81 81),(R Z1796 u97 97),Z2655,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R Z1874 u33 33),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z342,Z3915,Z342,Z342⟩,Z1201,Z2102,(R u123 Z2954 123)⟩,⟨⟨(R Z560 u79 79),Z4054,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1364 u59 59),Z2262,Z3223⟩,⟨Z722,(R u96 Z1539 96),(R u63 Z2394 63),Z3538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R u34 Z1912 34),Z2761⟩,⟨⟨Z374,Z3938,Z374,Z374⟩,Z1231,(R u98 Z2148 98),Z2998⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,(R u96 Z1425 96),(R Z2300 u61 61),(R u63 Z3272 63)⟩,⟨(R u96 Z822 96),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2499,Z3594⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1107 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z437 65),(R (R Z3965 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,(R Z2193 u59 59),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z639 u15 15),Z4132,(R Z639 u15 15),(R Z639 u15 15)⟩,(R Z1471 u61 61),Z2335,Z3341⟩,⟨Z936,Z1777,(R u123 Z2628 123),Z3668⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3883,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1155 u55 55),(R u40 Z2028 40),Z2912⟩,⟨⟨(R Z507 u66 66),Z4030,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1319 82),Z2231,(R u123 Z3105 123)⟩,⟨⟨Z676,Z4162,Z676,Z676⟩,Z1508,Z2363,Z3456⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),Z2666,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3801,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,Z1886,Z2732⟩,⟨⟨(R Z350 u79 79),(R (R Z3919 u15 15) u79 79),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1212,(R Z2112 u97 97),Z2966⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R u123 Z1371 123),Z2268,(R (R Z3227 u125 125) u128 128)⟩,⟨Z790,Z1545,Z2435,Z3546⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,(R Z1074 u81 81),(R u98 Z1936 98),(R Z2776 u50 50)⟩,⟨⟨Z396,Z3949,Z396,Z396⟩,Z1242,(R u98 Z2158 98),Z3010⟩,⟨⟨Z614,Z4118,Z614,Z614⟩,(R u96 Z1433 96),Z2311,Z3320⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2525,Z3601⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2859⟩,⟨⟨(R u65 Z446 65),(R (R Z3972 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1285 u81 81),(R u123 Z2199 123),(R u123 Z3068 123)⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,Z1479,Z2342,Z3385⟩,⟨Z949,Z1781,(R u123 Z2635 123),Z3686⟩⟩,⟨⟨⟨Z303,Z3895,Z303,Z303⟩,Z1167,Z2064,Z2932⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R u82 Z1328 82),Z2239,Z3177⟩,⟨⟨Z693,Z4166,Z693,Z693⟩,Z1520,Z2368,Z3473⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),Z2679,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3808,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1044 u17 17),Z1894,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u40 Z357 40),Z3928,(R u40 Z357 40),(R u40 Z357 40)⟩,(R u96 Z1216 96),(R u34 Z2119 34),Z2972⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,Z1397,Z2274,(R u63 Z3236 63)⟩,⟨Z814,(R u63 Z1568 63),Z2458,Z3574⟩⟩,⟨⟨⟨Z159,Z3839,Z159,Z159⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z2783⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,Z1251,Z2171,(R Z3016 u114 114)⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R u96 Z1439 96),(R (R Z2326 u111 111) u125 125),Z3325⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,(R u40 Z2016 40),(R u40 Z2878 40)⟩,⟨⟨(R u65 Z452 65),(R (R Z3978 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R u123 Z2212 123),Z3087⟩,⟨⟨Z663,Z4154,Z663,Z663⟩,(R (R Z1495 u95 95) u125 125),Z2348,Z3427⟩,⟨Z960,Z1791,Z2647,Z3719⟩⟩,⟨⟨⟨Z319,Z3902,Z319,Z319⟩,(R (R Z1180 u95 95) u119 119),Z2074,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,Z1337,Z2243,Z3197⟩,⟨Z700,(R u96 Z1528 96),Z2374,Z3495⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z2692,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1010 82),Z1866,Z2700⟩,⟨⟨Z332,Z3912,Z332,Z332⟩,Z1189,(R Z2088 u33 33),Z2948⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,Z1352,Z2256,Z3220⟩,⟨Z718,Z1535,(R u63 Z2385 63),Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z1905,Z2755⟩,⟨⟨(R u40 Z366 40),Z3935,(R u40 Z366 40),(R u40 Z366 40)⟩,(R u96 Z1225 96),(R u34 Z2134 34),(R Z2991 u50 50)⟩,⟨⟨Z586,Z4109,Z586,Z586⟩,Z1410,Z2294,(R u63 Z3267 63)⟩,⟨(R u96 Z819 96),(R u96 Z1649 96),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3589⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3858,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1094 18),Z1971,Z2795⟩,⟨⟨(R u1 Z426 1),Z3960,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1264,Z2183,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,Z1464,Z2331,Z3335⟩,⟨Z926,Z1765,(R (R Z2619 u55 55) u59 59),Z3644⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,(R Z1151 u55 55),(R u40 Z2025 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,(R u18 Z1306 18),Z2228,(R Z3096 u59 59)⟩,⟨⟨(R Z668 u79 79),Z4159,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1500,Z2359,Z3445⟩,⟨(R Z966 u81 81),Z1799,Z2656,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R Z1875 u33 33),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z345,Z3916,Z345,Z345⟩,(R Z1208 u32 32),Z2103,Z2958⟩,⟨⟨(R Z561 u79 79),Z4055,(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1366 u59 59),Z2265,(R (R Z3224 u125 125) u128 128)⟩,⟨Z723,(R u96 Z1540 96),(R u63 Z2396 63),Z3539⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1070 u81 81),(R u40 (R u34 Z1916 34) 40),Z2762⟩,⟨⟨Z381,Z3939,Z381,Z381⟩,Z1235,(R u98 Z2151 98),Z3001⟩,⟨⟨Z591,Z4113,Z591,Z591⟩,(R u96 Z1426 96),(R Z2302 u61 61),Z3317⟩,⟨(R u96 Z823 96),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3595⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3862,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R (R Z2006 u104 104) u111 111),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z440 65),(R (R Z3969 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R Z2195 u59 59),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R Z640 u15 15),Z4135,(R Z640 u15 15),(R Z640 u15 15)⟩,(R Z1472 u61 61),Z2337,Z3342⟩,⟨Z937,Z1778,(R u123 Z2629 123),Z3670⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3884,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,(R u40 Z2029 40),Z2920⟩,⟨⟨(R Z510 u66 66),Z4031,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),Z2233,(R u123 Z3106 123)⟩,⟨⟨Z687,Z4163,Z687,Z687⟩,Z1509,Z2364,Z3458⟩,⟨(R u18 Z972 18),(R u40 (R u34 Z1810 34) 40),(R Z2670 u50 50),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3803,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z1887,Z2733⟩,⟨⟨(R Z351 u79 79),Z3922,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u96 Z1213 96),(R Z2114 u97 97),Z2968⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,(R u123 Z1376 123),Z2269,(R Z3228 u125 125)⟩,⟨Z792,Z1546,(R u40 Z2437 40),Z3550⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,(R Z1075 u81 81),(R u98 Z1937 98),(R Z2779 u50 50)⟩,⟨⟨(R Z402 u104 104),Z3950,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1245,(R u98 Z2160 98),(R Z3012 u114 114)⟩,⟨⟨Z615,Z4119,Z615,Z615⟩,Z1436,Z2320,Z3321⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3613⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),(R u40 Z2871 40)⟩,⟨⟨(R u65 Z447 65),(R (R Z3975 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1286 u81 81),(R u123 Z2204 123),Z3071⟩,⟨⟨Z652,Z4139,Z652,Z652⟩,Z1481,Z2343,Z3392⟩,⟨Z950,Z1782,Z2636,Z3697⟩⟩,⟨⟨⟨Z306,Z3896,Z306,Z306⟩,(R Z1176 u95 95),Z2065,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z520,Z4038,Z520,Z520⟩,(R u82 Z1329 82),Z2240,Z3194⟩,⟨⟨Z694,Z4167,Z694,Z694⟩,(R Z1521 u32 32),Z2369,Z3488⟩,⟨(R u18 Z986 18),(R u98 Z1829 98),Z2680,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3809,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,Z1898,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u40 Z360 40),Z3929,(R u40 Z360 40),(R u40 Z360 40)⟩,(R u96 Z1217 96),(R u34 Z2125 34),Z2977⟩,⟨⟨Z575,Z4103,Z575,Z575⟩,Z1398,Z2276,(R u63 Z3246 63)⟩,⟨(R u96 Z815 96),(R u63 Z1571 63),Z2474,Z3575⟩⟩,⟨⟨⟨Z184,Z3840,Z184,Z184⟩,(R u18 Z1082 18),(R u98 Z1950 98),Z2787⟩,⟨⟨(R u1 Z417 1),Z3956,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1254,Z2174,(R Z3017 u114 114)⟩,⟨⟨Z624,Z4123,Z624,Z624⟩,Z1444,(R Z2327 u125 125),Z3327⟩,⟨Z917,Z1746,Z2598,Z3635⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1130,(R u40 Z2017 40),(R Z2881 u55 55)⟩,⟨⟨Z455,(R (R Z3979 u15 15) u79 79),Z455,Z455⟩,(R u18 Z1293 18),(R u123 Z2216 123),Z3089⟩,⟨⟨Z664,Z4155,Z664,Z664⟩,(R (R Z1496 u95 95) u125 125),Z2349,Z3428⟩,⟨Z961,(R Z1793 u97 97),Z2652,Z3721⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3906,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1181 u95 95) u119 119),Z2076,(R u123 Z2940 123)⟩,⟨⟨Z532,Z4044,Z532,Z532⟩,Z1341,Z2250,(R Z3198 u61 61)⟩,⟨Z701,(R u96 Z1529 96),Z2375,Z3496⟩,⟨(R u82 Z1000 82),(R Z1850 u104 104),(R Z2695 u114 114),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3787,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1011 82),Z1867,Z2707⟩,⟨⟨Z333,Z3913,Z333,Z333⟩,Z1192,Z2091,(R u123 Z2952 123)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1355,Z2258,Z3221⟩,⟨Z720,Z1536,(R u63 Z2388 63),Z3534⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R u40 (R u34 Z1906 34) 40),Z2756⟩,⟨⟨(R u40 Z372 40),Z3936,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u96 Z1226 96),(R u34 Z2137 34),Z2992⟩,⟨⟨Z587,Z4110,Z587,Z587⟩,Z1414,(R Z2297 u61 61),(R u63 Z3269 63)⟩,⟨(R u96 Z820 96),(R u96 (R Z1653 u95 95) 96),(R (R Z2487 u104 104) u128 128),Z3591⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,Z1100,(R Z1984 u55 55),Z2799⟩,⟨⟨Z429,(R (R Z3963 u15 15) u79 79),Z429,Z429⟩,Z1267,Z2185,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z637,Z4130,Z637,Z637⟩,(R Z1469 u61 61),Z2332,Z3337⟩,⟨Z934,Z1766,(R (R Z2620 u55 55) u59 59),Z3647⟩⟩,⟨⟨⟨Z262,Z3881,Z262,Z262⟩,(R Z1153 u55 55),(R u40 Z2026 40),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z497,Z4028,Z497,Z497⟩,(R u18 Z1308 18),Z2229,(R u123 Z3100 123)⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,Z1506,Z2361,Z3446⟩,⟨(R Z967 u81 81),(R u40 (R u34 Z1800 34) 40),Z2664,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3793,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1025,Z1880,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z347 u79 79),Z3917,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u96 Z1210 96),Z2109,(R Z2963 u125 125)⟩,⟨⟨(R Z563 u79 79),Z4056,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1367 u59 59),Z2266,(R (R Z3225 u125 125) u128 128)⟩,⟨Z777,(R u96 Z1541 96),(R u63 Z2399 63),Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1071 u81 81),(R u40 (R u34 Z1917 34) 40),Z2767⟩,⟨⟨Z385,(R (R Z3940 u15 15) u79 79),Z385,Z385⟩,Z1236,(R u98 Z2154 98),Z3003⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,(R u96 Z1427 96),Z2307,Z3318⟩,⟨(R Z825 u79 79),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3863,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),(R (R Z2007 u104 104) u119 119),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z441 65),(R (R Z3970 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1280,(R Z2196 u59 59),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z644 u15 15),Z4136,(R Z644 u15 15),(R Z644 u15 15)⟩,(R Z1473 u61 61),Z2339,Z3349⟩,⟨(R Z941 u17 17),Z1779,Z2630,Z3683⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3885,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1158,(R u40 Z2030 40),Z2921⟩,⟨⟨(R Z511 u66 66),Z4032,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1323 82),Z2235,(R u123 Z3107 123)⟩,⟨⟨Z690,Z4164,Z690,Z690⟩,Z1510,Z2365,Z3469⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1811 34) 40),(R Z2673 u50 50),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3805,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z1892,Z2736⟩,⟨⟨(R Z352 u79 79),Z3923,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1214,(R Z2115 u97 97),Z2969⟩,⟨⟨Z569,Z4062,Z569,Z569⟩,(R Z1388 u95 95),Z2272,(R Z3229 u128 128)⟩,⟨Z795,Z1551,(R u40 Z2450 40),Z3560⟩⟩,⟨⟨⟨Z146,Z3835,Z146,Z146⟩,Z1076,(R u98 Z1938 98),Z2781⟩,⟨⟨(R Z404 u104 104),Z3951,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1247,(R u98 Z2161 98),(R Z3013 u114 114)⟩,⟨⟨Z616,Z4120,Z616,Z616⟩,(R u96 Z1437 96),(R (R Z2323 u111 111) u125 125),Z3323⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3620⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R u40 Z2013 40),Z2872⟩,⟨⟨(R u65 Z449 65),(R (R Z3976 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1287 u81 81),(R u123 Z2206 123),Z3085⟩,⟨⟨Z653,Z4140,Z653,Z653⟩,Z1490,Z2344,Z3397⟩,⟨Z951,Z1789,(R u123 Z2640 123),Z3716⟩⟩,⟨⟨⟨Z310,(R (R Z3897 u15 15) u79 79),Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),Z2067,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z521,Z4039,Z521,Z521⟩,(R u82 Z1331 82),Z2241,Z3195⟩,⟨Z695,(R Z1526 u32 32),Z2370,Z3489⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2690,Z3760⟩⟩⟩,⟨⟨⟨⟨Z113,Z3810,Z113,Z113⟩,Z1052,(R Z1900 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z361,Z3930,Z361,Z361⟩,Z1218,(R u34 Z2126 34),Z2978⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,Z1402,Z2281,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z816,(R u96 Z1643 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3577⟩⟩,⟨⟨⟨Z185,Z3848,Z185,Z185⟩,(R u18 Z1083 18),(R Z1955 u104 104),Z2788⟩,⟨⟨(R u1 Z421 1),Z3957,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1256 u17 17),Z2175,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z625,Z4124,Z625,Z625⟩,Z1447,(R (R Z2328 u111 111) u125 125),Z3328⟩,⟨Z922,Z1754,Z2604,Z3639⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3877,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1135,(R u40 Z2019 40),Z2898⟩,⟨⟨Z460,(R (R Z3980 u15 15) u79 79),Z460,Z460⟩,(R u18 Z1297 18),(R Z2218 u111 111),(R Z3092 u59 59)⟩,⟨⟨(R Z665 u79 79),Z4156,(R Z665 u79 79),(R Z665 u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2356,Z3432⟩,⟨Z962,(R Z1794 u97 97),Z2653,Z3722⟩⟩,⟨⟨⟨(R Z326 u15 15),Z3907,(R Z326 u15 15),(R Z326 u15 15)⟩,Z1182,Z2077,(R u123 Z2941 123)⟩,⟨⟨(R Z534 u15 15),Z4045,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1343,Z2253,(R Z3199 u61 61)⟩,⟨Z703,(R u96 Z1530 96),Z2377,Z3498⟩,⟨(R u82 Z1007 82),Z1852,(R Z2696 u114 114),Z3773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
