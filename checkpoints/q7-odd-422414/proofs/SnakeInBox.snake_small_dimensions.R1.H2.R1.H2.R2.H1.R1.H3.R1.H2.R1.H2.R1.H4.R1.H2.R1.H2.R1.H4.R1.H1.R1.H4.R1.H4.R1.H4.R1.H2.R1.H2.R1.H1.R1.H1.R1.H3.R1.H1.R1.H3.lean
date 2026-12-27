import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14631157850) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 50033618231379) (lf 3162371)) (node (node (lf 113810124955787) (lf 138553095848026) (lf 113810124955787) (lf 113810124955787)) (lf 63225878437907) (lf 12765570287955625001034) (lf 3547567)) (node (lf 1253401) (lf 1531963) (lf 127008761233574) (lf 3457393)) (node (lf 10805829775) (lf 56630151012359) (lf 64329148555315) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 133055269986450) (lf 3326223)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 8389369941) (lf 3178833)) (node (lf 50031738724379) (lf 846779546229620890) (lf 1925227) (lf 3219847)) (node (lf 270353) (lf 7047159881) (lf 68727597867123) (lf 133051376877596))) (node (node (node (lf 5033385995) (lf 14362001475) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 12617996333166656798742) (lf 3227941)) (node (lf 15944596496403) (lf 16443154581) (lf 6376054863) (lf 3473755)) (node (lf 102814874558603) (lf 139100906021037) (lf 68727060930667) (lf 9663963152)) (node (lf 434217) (lf 129206509461643) (lf 138555110105268) (lf 133051511095326))) (node (node (node (lf 10537279629) (lf 136353267253326) (lf 10537279629) (lf 10537279629)) (lf 11216124826914660876304) (lf 8120901719) (lf 3359031)) (node (lf 47830836371463) (lf 3825655849) (lf 133056612294818) (lf 3424615)) (node (lf 103914386186381) (lf 3825606689) (lf 1135039063399415980) (lf 85772107743256)) (node (lf 127005338427527) (lf 113813078204559) (lf 1121530463204868280) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 16107552880) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 50033618214931) (lf 3260675)) (node (node (lf 113811198828687) (lf 16241279077) (lf 113811198828687) (lf 113811198828687)) (lf 133602945179827) (lf 120410684874907) (lf 3260741)) (node (lf 119307817394327) (lf 32439015923739) (lf 66527500755017) (lf 3424627)) (node (lf 720663361889681550) (lf 118211393151111) (lf 1666395641519816754) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 12482797626) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 7852433491) (lf 3244315)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 3825639445) (lf 16980353243) (lf 3277139)) (node (lf 50029859659787) (lf 4094124061) (lf 1630362445917274154) (lf 3441021)) (node (lf 88521223381137) (lf 58829174300683) (lf 68727329415221) (lf 10940039198))) (node (node (node (lf 13624254603) (lf 15704342595) (lf 13624254603) (lf 13624254603)) (lf 11879702695) (lf 119311441649815) (lf 3162407)) (node (lf 98966248267922) (lf 31339772698647) (lf 6241853473) (lf 3277149)) (node (lf 120407194820747) (lf 851282596235411612) (lf 13429734148749317144620) (lf 102264245534736)) (node (lf 1482921) (lf 1941707) (lf 66528305946681) (lf 1425571))) (node (node (node (lf 43432789811215) (lf 126458199326806) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849705) (lf 5973385241) (lf 3522871)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 958565) (lf 3260777)) (node (lf 8117414157133615939724) (lf 175925618933792) (lf 7584194609) (lf 11678187544)) (node (lf 8486322021408760414342) (lf 13893157006) (lf 68727329366077) (lf 16107462768)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 10994520700901422022666) (lf 102158438002440724053245970) (lf 3350935)) (node (node (lf 720655664502898824) (lf 131956831289446) (lf 720655664502898824) (lf 720655664502898824)) (lf 133602945163411) (lf 120960977551514) (lf 3211591)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 108807751488355205353373736) (lf 3277173)) (node (lf 2214846489) (lf 126457663250566) (lf 134706483716275) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 12483076154) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 6241820693) (lf 3490077)) (node (lf 14161191059) (lf 12416622771) (lf 138553297944732) (lf 3408215)) (node (lf 85231410240267290920763402) (lf 68723570860061) (lf 129207851638955) (lf 3408255)) (node (lf 319523) (lf 14698537163) (lf 112434676543674628493180980) (lf 10603749406))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 11745452175) (lf 118761685926038) (lf 3244331)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 1859683) (lf 3440993)) (node (lf 6862900449933387776138) (lf 1532063) (lf 132507057873069) (lf 119856431841296)) (node (lf 56628540153895) (lf 1941645) (lf 1693419988130136120) (lf 12483584058))) (node (node (node (lf 87420906365067) (lf 136353804124246) (lf 87420906365067) (lf 87420906365067)) (lf 797232803100295312) (lf 136903762043033) (lf 3522875)) (node (lf 100615985504407) (lf 8120639513) (lf 1612345848116068390) (lf 3391851)) (node (lf 18144022454295) (lf 811075) (lf 16175169768) (lf 113259898847256)) (node (lf 7046766631) (lf 925775) (lf 1711436585662906428) (lf 16644333688)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 133605092909203) (lf 3547567)) (node (node (lf 792721505079361672) (lf 131957099724906) (lf 792721505079361672) (lf 792721505079361672)) (lf 8929043885775664726162) (lf 6241869909) (lf 3244363)) (node (lf 1269787) (lf 12550824107) (lf 136905372803241) (lf 3375481)) (node (lf 270367) (lf 7047028807) (lf 134156727763122) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 48934106587159) (lf 3490079)) (node (lf 12013756563) (lf 12685090997) (lf 778271) (lf 3539287)) (node (lf 87421711769739) (lf 95509714816837451367415836) (lf 129758144315562) (lf 3539327)) (node (lf 1368227) (lf 14698504331) (lf 139104664576181) (lf 10604027934))) (node (node (node (lf 86321394720907) (lf 126457662455886) (lf 86321394720907) (lf 86321394720907)) (lf 7583703085) (lf 1777753) (lf 3162419)) (node (lf 30238650327059) (lf 828762948696850582) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 1286173) (lf 102266796621982) (lf 16980517101) (lf 131951059927056)) (node (lf 127005338443943) (lf 5302214671) (lf 136905641107641) (lf 14362632278))) (node (node (node (lf 96216999387271) (lf 128657491050586) (lf 96216999387271) (lf 96216999387271)) (lf 63225878454323) (lf 1794139) (lf 3408193)) (node (lf 118208171532435) (lf 136901614280857) (lf 128108608413863) (lf 3309933)) (node (lf 10551960966121102983182) (lf 56630687899719) (lf 16175136944) (lf 126454038577176)) (node (lf 7046897705) (lf 598033) (lf 139104597278908) (lf 12483674170))))) (node (node (node (node (node (lf 1138823) (lf 1425509) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 63227757764691) (lf 3187075)) (node (node (lf 113811198697611) (lf 15435874405) (lf 113811198697611) (lf 113811198697611)) (lf 92484965266054652776169490) (lf 12765570287955625000986) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 33539064487979) (lf 1908841) (lf 3482023)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 64329148424243) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 133053121708086) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 133055538421906) (lf 3211543)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 6241820701) (lf 3244369)) (node (lf 32437673615379) (lf 1548349) (lf 59930565173323) (lf 3375485)) (node (lf 88521357631641) (lf 1663051) (lf 66528306159701) (lf 136349911810076))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 12617996332616565440534) (lf 3260709)) (node (lf 46731190542357) (lf 1499191) (lf 6376054815) (lf 3490139)) (node (lf 120407060603019) (lf 139100906021021) (lf 62129722712109) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 2039929) (lf 136350046027806))) (node (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 5973401625) (lf 3408183)) (node (lf 47832447049751) (lf 3825655833) (lf 827491) (lf 3457383)) (node (lf 6936696433977169445004) (lf 175925887434800) (lf 1974385) (lf 86871619387416)) (node (lf 127005875298439) (lf 13893189830) (lf 136904768684216) (lf 15704342563)))) (node (node (node (node (lf 1335435) (lf 16241770610) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 63227757748243) (lf 3285391)) (node (node (lf 6420178585566483398790) (lf 16643981413) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213615283) (lf 120960977617098) (lf 3293509)) (node (lf 101715094462601) (lf 11584825526706189451290) (lf 66527500754985) (lf 3506547)) (node (lf 1318945) (lf 127007486173319) (lf 1666395641519685682) (lf 11678220316))) (node (node (node (lf 11208417415) (lf 113262180548666) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 7852466261) (lf 3277083)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 14832853149) (lf 3293523)) (node (lf 50031738740763) (lf 8389107771) (lf 1630361895557480490) (lf 3539325)) (node (lf 88521290514584) (lf 58829979607051) (lf 68727597867093) (lf 11678236702))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 118211661586583) (lf 3211559)) (node (lf 98966516703378) (lf 1396146674501828646) (lf 761889) (lf 3318163)) (node (lf 120409073901723) (lf 1135011022429913260) (lf 13429788193594314358828) (lf 9664225296)) (node (lf 1482925) (lf 1663117) (lf 66527500640313) (lf 12214255651))) (node (node (node (lf 43432789794827) (lf 128657222615126) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849681) (lf 8120901705) (lf 3359035)) (node (lf 87421443301523) (lf 3825639449) (lf 1892455) (lf 3309929)) (node (lf 8117414155484147122316) (lf 581699) (lf 7584161841) (lf 100065759117336)) (node (lf 1384489) (lf 113813011087502) (lf 68727329235005) (lf 16241279011)))) (node (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 10994736873683535806474) (lf 102158438020455122562727954) (lf 3449251)) (node (node (lf 792713258540826760) (lf 133056342933606) (lf 792713258540826760) (lf 792713258540826760)) (lf 133603213598867) (lf 990912328639266970) (lf 3342663)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 136905372803303) (lf 3309941)) (node (lf 2214846489) (lf 126458200121478) (lf 134706483585203) (lf 113260167282716))) (node (node (node (lf 92919001391241) (lf 126456320278586) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 7852433429) (lf 3359007)) (node (lf 10403111059) (lf 12685058227) (lf 778331) (lf 3424599)) (node (lf 85232590831888008332066826) (lf 8389107765) (lf 129758144512202) (lf 3441023)) (node (lf 352291) (lf 15772278987) (lf 112434676557187076642734132) (lf 113260301500446))) (node (node (node (lf 13624369291) (lf 117661569302606) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 972895731106496662) (lf 3309867)) (node (lf 30238650343447) (lf 101717107957911) (lf 63229100089443) (lf 3490145)) (node (lf 8043618172539944263826) (lf 1499311) (lf 16980484331) (lf 9664503824)) (node (lf 56628540137479) (lf 129757137682572) (lf 1693419987324829752) (lf 13825064995))) (node (node (node (lf 96216999387275) (lf 138552827412566) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 16644776150) (lf 3277117)) (node (lf 118208171548823) (lf 136901614297269) (lf 1612345298024710182) (lf 3457387)) (node (lf 17044242358287) (lf 1459221260487163970) (lf 132506990739632) (lf 117657945423896)) (node (lf 3825606697) (lf 647185) (lf 1711436585126035516) (lf 16912449571)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 133605361344659) (lf 3383707)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 8929061900174174208146) (lf 8389369947) (lf 3342667)) (node (lf 32437673631771) (lf 12550824091) (lf 131957033582760) (lf 3424633)) (node (lf 2214830105) (lf 729161) (lf 1099011914909499570) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 47834326425623) (lf 3522847)) (node (lf 14161240211) (lf 12416622741) (lf 6376087639) (lf 3359067)) (node (lf 120407194837147) (lf 103916399665309) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 1400995) (lf 15772246155) (lf 139104933028021) (lf 126454441230366))) (node (node (node (lf 9731940491) (lf 128656685744206) (lf 9731940491) (lf 9731940491)) (lf 3288670225) (lf 5973401685) (lf 3277107)) (node (lf 47830836371475) (lf 1515577) (lf 133606435250403) (lf 3228003)) (node (lf 85837127663781805736280084) (lf 4094107697) (lf 139104396091565) (lf 133050571571216)) (node (lf 127005875314855) (lf 5302181903) (lf 136905574121688) (lf 14630469667))) (node (node (node (lf 113809185431687) (lf 131956025983066) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 51133398278219) (lf 3440961)) (node (lf 118209782145171) (lf 136901614182553) (lf 127558852821190) (lf 3342701)) (node (lf 10551960966121102950414) (lf 56629748359175) (lf 132506990739632) (lf 128653061865496)) (node (lf 11879653543) (lf 925713) (lf 139104060407996) (lf 1425475))))) (node (node (node (node (node (lf 1204359) (lf 15436464230) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 63228026200147) (lf 3195139)) (node (node (lf 113810124955783) (lf 15704342629) (lf 113810124955783) (lf 113810124955783)) (lf 92487031301390908245950482) (lf 12765570287955624935450) (lf 3195205)) (node (lf 84628054252200188107210760) (lf 33539064487963) (lf 66528037642343) (lf 3359091)) (node (lf 10671579279) (lf 98531217785703672605851654) (lf 63228563054643) (lf 86871887822876))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 5973385299) (lf 3277079)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 8389369885) (lf 3260753)) (node (lf 50029859659795) (lf 4094124085) (lf 1630362445917470794) (lf 3391869)) (node (lf 88521357631633) (lf 58829979639883) (lf 66528306159669) (lf 138548935098396))) (node (node (node (lf 10403029131) (lf 827459) (lf 10403029131) (lf 10403029131)) (lf 11879702699) (lf 119311441748167) (lf 3309861)) (node (lf 86321931657363) (lf 31339772796967) (lf 6375989279) (lf 3539291)) (node (lf 120409073885339) (lf 139100905971869) (lf 68726792478765) (lf 11678122000)) (node (lf 1482915) (lf 1053962173398212746) (lf 66528306077785) (lf 138549069316126))) (node (node (node (lf 17043571204107) (lf 119861129461846) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849709) (lf 66526426882121) (lf 3424567)) (node (lf 47832446984199) (lf 8120639543) (lf 860261) (lf 3178857)) (node (lf 8117288054694580748428) (lf 175925887434784) (lf 7584194665) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 113813011087502) (lf 2072701) (lf 15704809578)))) (node (node (node (node (lf 1335443) (lf 16644423800) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 63228026183699) (lf 3293443)) (node (node (lf 1187857) (lf 16912449637) (lf 1187857) (lf 1187857)) (lf 133602810945683) (lf 990912328639266970) (lf 3342661)) (node (lf 119307280507017) (lf 1414163272303001642) (lf 66528037642281) (lf 3539315)) (node (lf 2214846493) (lf 127008023044231) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 117660227125306) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 5973385237) (lf 3293467)) (node (lf 10403094675) (lf 4094074901) (lf 139103053766813) (lf 3342675)) (node (lf 50031738707987) (lf 68723570860085) (lf 130307900334251) (lf 3359103)) (node (lf 88521290481808) (lf 12175256455500754599946) (lf 68727597867061) (lf 100066161770526))) (node (node (node (lf 11476787339) (lf 16241279043) (lf 11476787339) (lf 11476787339)) (lf 11879702671) (lf 118761685926086) (lf 3309863)) (node (lf 1237015) (lf 1396146674501828630) (lf 729121) (lf 3375457)) (node (lf 120409073868947) (lf 1532087) (lf 139104396091627) (lf 113259361976336)) (node (lf 98967590600866) (lf 1941725) (lf 1693419988130267224) (lf 12215148598))) (node (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 132503030833297) (lf 5973286937) (lf 3391803)) (node (lf 118207768879251) (lf 8120639541) (lf 1612345848116297798) (lf 3342697)) (node (lf 8117414157133615890572) (lf 614467) (lf 1657386792527921200) (lf 102264782405656)) (node (lf 3288670247) (lf 647241) (lf 1711436585663037532) (lf 16241680498)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 133605361377491) (lf 3482023)) (node (node (lf 792721505079378060) (lf 136354877866086) (lf 792721505079378060) (lf 792721505079378060)) (lf 6863008549520194945170) (lf 120410617757850) (lf 3162443)) (node (lf 7969822190145161576596) (lf 12685107371) (lf 132506789404841) (lf 3342709)) (node (lf 2214846481) (lf 598087) (lf 134156727894226) (lf 117658213859356))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 1761367) (lf 3408159)) (node (lf 12013723795) (lf 12148170901) (lf 778327) (lf 3473751)) (node (lf 85232590957988797898440714) (lf 8389107757) (lf 129758144512170) (lf 3473791)) (node (lf 417827) (lf 13893197963) (lf 139104933028083) (lf 117658348077086))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 118761685827734) (lf 3211569)) (node (lf 47830836387863) (lf 12416639143) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 8043618172539944263818) (lf 1499295) (lf 139104127639725) (lf 126453501706256)) (node (lf 10846928731713944436742) (lf 1695823) (lf 136905641238745) (lf 13825761358))) (node (node (node (lf 113809185431691) (lf 14630559834) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 14564376728) (lf 3350935)) (node (lf 118207768879239) (lf 136901614297257) (lf 128108608643271) (lf 3178861)) (node (lf 10551681742394114621454) (lf 1630279) (lf 132506990739632) (lf 119856968712216)) (node (lf 3288670217) (lf 7583948817) (lf 139104597410012) (lf 16912769148)))) (node (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 133055538446547) (lf 3211535)) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 8929061901273685835922) (lf 6241869853) (lf 3457359)) (node (lf 50029859676187) (lf 12550758555) (lf 136355080093864) (lf 3449251)) (node (lf 270365) (lf 860233) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 12617996333166656897094) (lf 3178789)) (node (lf 14161436819) (lf 16443187381) (lf 6376087631) (lf 3391835)) (node (lf 102814874558611) (lf 139100906021045) (lf 129207784521898) (lf 85771570872336)) (node (lf 1466531) (lf 129207314800843) (lf 136355885498548) (lf 128653464518686))) (node (node (node (lf 10537246859) (lf 131955220676686) (lf 10537246859) (lf 10537246859)) (lf 7583703081) (lf 66526426882133) (lf 3309875)) (node (lf 47832446984211) (lf 3825655861) (lf 128658297348258) (lf 3309923)) (node (lf 85837127663781805736280076) (lf 4094107681) (lf 16175177901) (lf 136349106503696)) (node (lf 127004935774343) (lf 43435743043599) (lf 136905574121656) (lf 14631067738))) (node (node (node (lf 113810124972175) (lf 133055537627226) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 51133398278171) (lf 3506497)) (node (lf 118208171532423) (lf 833265998702641304) (lf 127558852821158) (lf 3285391)) (node (lf 10551960965571011592206) (lf 56630687948871) (lf 1990771) (lf 131951596797976)) (node (lf 12416524455) (lf 1513271052682723344) (lf 1139544861982818492) (lf 13825851470))))) (node (node (node (node (node (lf 1335431) (lf 15704899690) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 63228026216531) (lf 3227907)) (node (node (lf 113811198697607) (lf 16107044965) (lf 113811198697607) (lf 113811198697607)) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3227973)) (node (lf 84122774184073) (lf 33539064422427) (lf 62129454243881) (lf 3391859)) (node (lf 10671546511) (lf 127008023109831) (lf 1666395641519816786) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 6241820755) (lf 3490073)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 12839492372788973043740) (lf 3162451)) (node (lf 32437673615371) (lf 4094124077) (lf 1630362445917470762) (lf 3416479)) (node (lf 88521357598865) (lf 50033081278475) (lf 68727329415253) (lf 10603487262))) (node (node (node (lf 11476770955) (lf 15435874371) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 119311441748119) (lf 3326245)) (node (lf 99516339658901) (lf 31339772796951) (lf 761945) (lf 3244381)) (node (lf 120407194820755) (lf 139100905906333) (lf 68727060930605) (lf 100065222246416)) (node (lf 1417385) (lf 1810635) (lf 66528306077753) (lf 1425443))) (node (node (node (lf 17043571204103) (lf 14362124374) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 8120901717) (lf 3506487)) (node (lf 84023517438318590189256710) (lf 66524279136297) (lf 893029) (lf 3211625)) (node (lf 8117414157133615939732) (lf 175925887369248) (lf 62129722695729) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 13893189774) (lf 68727329366109) (lf 16107044899)))) (node (node (node (node (lf 89070240874630) (lf 16912859260) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 102157552558725185994768402) (lf 3326211)) (node (node (lf 97316510998665) (lf 128658296356966) (lf 97316510998665) (lf 97316510998665)) (lf 133603213631667) (lf 120960977617050) (lf 3162439)) (node (lf 119307280490633) (lf 1414163272303001626) (lf 108807456308923179341512744) (lf 3178869)) (node (lf 2214846493) (lf 117661570228358) (lf 134706483716307) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 119859250413626) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 7852499029) (lf 3391773)) (node (lf 12013707411) (lf 7852236853) (lf 16980353181) (lf 3359063)) (node (lf 50031738707979) (lf 68723570860077) (lf 130307900137643) (lf 3383707)) (node (lf 1335331) (lf 12175328513094792527882) (lf 112434528969722038816768052) (lf 102265185058846))) (node (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (lf 11745452199) (lf 972895731106496662) (lf 3162411)) (node (lf 17044108140563) (lf 1396146674501730326) (lf 1585318752055656480) (lf 3408225)) (node (lf 120409073868939) (lf 1532079) (lf 16175177963) (lf 117657408552976)) (node (lf 1368103) (lf 1810573) (lf 1693419988130267192) (lf 12482723875))) (node (node (node (lf 9961593089371192508422) (lf 133055269191766) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030800529) (lf 8120901657) (lf 3506491)) (node (lf 87421443301511) (lf 8120639529) (lf 1612345848116297766) (lf 3359083)) (node (lf 1302559) (lf 680003) (lf 132507057856689) (lf 10201096216)) (node (lf 3825541159) (lf 7583948873) (lf 1711436585663037500) (lf 16643981347)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 120410953375891) (lf 3514795)) (node (node (lf 792721505079378056) (lf 138553901154406) (lf 792721505079378056) (lf 792721505079378056)) (lf 8929061901273753084066) (lf 1810525) (lf 3195211)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 136904835915945) (lf 3252619)) (node (lf 2214846481) (lf 5973286983) (lf 134156727894194) (lf 119857237147676))) (node (node (node (lf 1006739467) (lf 131953878499386) (lf 1006739467) (lf 1006739467)) (lf 15906218155) (lf 48934106587207) (lf 3440927)) (node (lf 14161207443) (lf 16443154611) (lf 778319) (lf 3490135)) (node (lf 87421711769747) (lf 8389107741) (lf 1062978719843958954) (lf 3506559)) (node (lf 811043) (lf 15772377291) (lf 136905641320629) (lf 119857371365406))) (node (node (node (lf 7453250302387237781643) (lf 13825253454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702993) (lf 118211594469526) (lf 3244337)) (node (lf 47832447000599) (lf 12416639127) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 8043618172539877081226) (lf 1433759) (lf 15906726061) (lf 128652524994576)) (node (lf 10847144904496058220550) (lf 5302214727) (lf 136905641238713) (lf 14362001443))) (node (node (node (lf 87420906365063) (lf 126458467762266) (lf 87420906365063) (lf 87420906365063)) (lf 63225610018867) (lf 16644776088) (lf 3375425)) (node (lf 118209782161559) (lf 136901614297241) (lf 128108608643239) (lf 3244397)) (node (lf 10551960966121102983190) (lf 56630151028807) (lf 16175169712) (lf 10201374744)) (node (lf 7046832169) (lf 925769) (lf 139104597409980) (lf 12215238710)))) (node (node (node (node (lf 4765048839) (lf 128655075131446) (lf 4765048839) (lf 4765048839)) (lf 6862972516324592599178) (lf 119861130453138) (lf 3244303)) (node (node (lf 1812111379) (lf 138554169589866) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 68725718605853) (lf 3490127)) (node (lf 50029725442067) (lf 102816351084699) (lf 136355549880488) (lf 3187075)) (node (lf 270361) (lf 598025) (lf 2007157) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 13825065027) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 12617996333166656897046) (lf 3195173)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 6376087583) (lf 3440987)) (node (lf 120407060603027) (lf 103916399599773) (lf 1941613) (lf 86871082516496)) (node (lf 1859747) (lf 120410416439435) (lf 138554908754100) (lf 131951999451166))) (node (node (node (lf 95118293082253) (lf 133054732320846) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 5973401673) (lf 3326259)) (node (lf 30238650327047) (lf 66524279136309) (lf 133056343859362) (lf 3342691)) (node (lf 86322065875085) (lf 4094042145) (lf 16980484269) (lf 138548129792016)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 136905573990584) (lf 15435874339))) (node (node (node (lf 113811198713999) (lf 136354072559706) (lf 113811198713999) (lf 113811198713999)) (lf 63225610002451) (lf 50033349713947) (lf 3522881)) (node (lf 7896026205551422750854) (lf 1116994424628740264) (lf 127558852591782) (lf 3375473)) (node (lf 10805829787) (lf 47834057990151) (lf 64329148555347) (lf 133051108442136)) (node (lf 11342766217) (lf 1728595) (lf 3129438) (lf 14362722390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2182456c4150899 0x13ba457c8a307e2 0x18ca458c1b1036e 0x5dc33b86338e5e) (w 0x22d602683e69167 0x1df245bc72f0ced 0x5da45cc8a308de 0x12cc0cc88bb8256)) (q (w 0x22f643f87c31076 0x19fa45fc07f07cd 0x185c33e467f8c32 0x1c6a460c63906d2) (w 0x231633d88c38e3a 0x13ea463c02507d1 0x1c7436848c989b6 0x14142e648cb8e36))) (q (q (w 0x21dc0958832919b 0x234631986cc919f 0x234e30d872d0bfd 0x1cb246ac72f0e31) (w 0x17fc36688d78e5e 0x236e397866a91b3 0x23763df83fb0e7d 0x70c34586cb0c89)) (q (w 0x1b8a470c37311bf 0x239627988e38c2a 0x17fc46bc8d70e31 0x1982474c8cd11cf) (w 0xef424548d591aa 0x23b61ba83e291d7 0x147a477c38707c5 0x12c1f348f18402)))) (q (q (q (w 0x23d61d983e691e7 0xfa247bc6190c75 0x9c1f448f980f6 0x23f639b85fe91f7) (w 0x18ec2ff86190e71 0x66407188ba8c77 0xca43cf48ff896a 0x18c1ba83e89203)) (q (w 0x241609581789207 0x12e43db49078332 0xa4c00749098966 0x1c7c32c490b837a) (w 0x70c142863d0cb3 0x243617282ca850b 0x5ea487c32b06c5 0xa52488c19301a6))) (q (q (w 0x8dc2fb49138562 0x236c33b4915846a 0xcac1b2830d122f 0x15342b849198332) (w 0x247623885e29237 0x1b3a48fc5b50b31 0x3a490c7250e4e 0x186c39149238fb2)) (q (w 0x1b4e36a86d2924b 0x1c0c34e49278cfa 0x1a7e36a869e8d3b 0x19e2332c6130cc9) (w 0x1eda494c7250e4e 0x50c007492b8976 0x1cbc35d492d827e 0x19ba498c6cd125f))))) (q (q (q (q (w 0x1c9c33649338c2e 0x1b0a49ac6350cdb 0x24b441749339266 0x1f74007492d8fa2) (w 0x51409e81410fbb 0x1fd4007492d925a 0x1f463e8800e926f 0x124249cc7330bfd)) (q (w 0x24f6254893b8762 0x12d442980890ffd 0x250625a87fe927f 0x54e0aa800902a5) (w 0x5563d984c310a5 0x55426284c10f69 0x51c0a4800e82ab 0x198639786608983))) (q (q (w 0x19da4a1c8c50ba1 0x9cc18749458cc2 0xb3c30b8666928f 0x1c7435949498c72) (w 0x11044a6c6371297 0x254639786ae929f 0x3a4a9c6650c6d 0x1c0c39a47cd8f9a)) (q (w 0x205c172887092ab 0x205c230882492af 0x256e393872492b3 0x177a30bc6170c71) (w 0x182c32d463988e2 0x732305c643050e 0x1a0c1b947d98fb2 0x1fd63fa81cc92bb)))) (q (q (q (w 0x18460e186110c8d 0xaa61b982a911bd 0xd9a323c5b50bbd 0x15642b848df924e) (w 0x25862da859692bf 0x14d24b1c051001d 0x1c9c35e496589b6 0x25a61c383e892cf)) (q (w 0x13fa4b5c5590aed 0x1eaa4b6c1d90a2a 0x1ed24b7c7fd098a 0x12fc432492b9256) (w 0x1e92495c92b0986 0x1cb24b8c32b0652 0x22de2ff8367116e 0x14142784973866e))) (q (q (w 0x25de3e4800e92eb 0x1ed23eac7d5001d 0x1ef24bcc4b50972 0x25f63e0897b89a6) (w 0x14da4bfc4b90f51 0x26061d982150aae 0x15e20f3c1b903cd 0x1e6a4c1c1fb0402)) (q (w 0x261641987bb0236 0x5ea39bc6d50e6d 0x185438049878c76 0x1ffc230880c8c2b) (w 0x8d411f85388e03 0x1bbe39786ee9313 0xe2c1f4498b8e32 0x263e2818578931b)))))) (q (q (q (q (q (w 0x1c224c8c3ff0929 0x1cbc38247098e3a 0x265629f85769327 0xfa24cbc38907d1) (w 0xd924ccc389010e 0x198a4cdc5f11252 0x1c124cec7070e4e 0x1c642e94705924a)) (q (w 0x267e1fd886c924b 0x1c6c2f886130e51 0x3f407c800e8c27 0x1ca601683e88e37) (w 0xd944d0c917061d 0x269638f86009347 0x269e0e180010c7a 0x17424d4c5030b9d))) (q (q (w 0x16843e149ab88de 0x1c1e3938706935b 0x15c24d7c2550aed 0x26b43e249b18a7e) (w 0x180c3008000935b 0x180e1df83e68c03 0x1e024d9c5a10b15 0xc424dac2e305ca)) (q (w 0xb943fb49b7922e 0x113e1ba844e9373 0x26ee01280b3001d 0x14ca30cc6190ce1) (w 0xba44d5467189a2 0x137e0df84de9357 0x26f602880530a79 0x14f24dfc3bd07cd)))) (q (q (q (w 0x214a4e0c04d009e 0xfec3a649c3896a 0x271e1728368938b 0x24924e4c3fb10b9) (w 0x153429a49258a0a 0x12dc25c87b29397 0x273e2cf85f4939b 0x17e24d1c3291345)) (q (w 0x17d24e8c59f0646 0x9f44d149d38a9a 0x275e4cf874e93ab 0x122a4ecc27d0b19) (w 0x12dc4e149db8952 0x25fe4bf800e9387 0x27761b289450599 0x273e2c3853f139d))) (q (q (w 0x17e24efc4b90f55 0x1c0c37949e18b3e 0x17ec15f85f48de7 0x278e13e830e8e07) (w 0x14aa378c7270de1 0x186418649e589a6 0x27a612a857893cf 0x1a0c353c71f0d4d)) (q (w 0x1a5638f869493d7 0x25da4f6c5a110c5 0x1252042c0850112 0x15042f949ef877a) (w 0x27ce20a849493e3 0xf9a4fac71d0dc1 0x81428e49f78112 0x115a28ec5710aee))))) (q (q (q (q (w 0xf1c24749f98712 0x178c15e85be93f7 0xacc1a449fd8bb6 0x28061d883e493ff) (w 0x176a4e7c9cf0a49 0xbf2501c5030b3e 0x81c28d42fd8562 0x14a2502c5db0bbe)) (q (w 0x941f24a078de6 0x1d9e3b3800e87cb 0x186e30d87230be5 0xdcc00089a50d05) (w 0x9d413d89a68d07 0x282612a857a934b 0x282e3fb82e30ed1 0x114246fc8df099d))) (q (q (w 0xef41f14a0d882a 0x177a508c7fd141f 0x70a509c5db040e 0xc542fb460b8c16) (w 0x285e1e485f4942b 0x125c0bb88d1099d 0x10544f9848b0232 0x27ee4fd849491a3)) (q (w 0x286626180d502ed 0x5e250dc7270c69 0xcac0ca830f126a 0x17fc46b85d0926b) (w 0x133a50ec5a111af 0x259c3984a1f91b2 0x288e2ff84811443 0x1a0a512c4b30936)))) (q (q (q (w 0x254c0bd43a7874e 0xcdc1b24a27859a 0x250e4a183649453 0x28ae29583090b19) (w 0x28b6281859f0b99 0x15e2517c5410a49 0x286c35e4a318a26 0x28ce20086829437)) (q (w 0x28d6220843d01b6 0x263a519c4091465 0xbc41b485d304aa 0xe9408e8484946f) (w 0x28ee1e685709473 0x28f636186d511f9 0x28fe267835d0ba1 0x115a520c11b02ed))) (q (q (w 0x126c2424a43870e 0x23ce02988f2948b 0x11842d08a3f0be1 0x291e49884ce947f) (w 0xebc30786750d35 0x154c299469b8002 0x1d12525c3b31493 0xec41f34a4d87f6)) (q (w 0x141c12e856c949f 0x1a2c36586450386 0x10ac157833506e6 0x1bfc39185ed0be6) (w 0x294e2bc880894a3 0x5dc52ac9530599 0x29661f8880894af 0x253e071894f02ed))))))) (q (q (q (q (q (q (w 0xdca52dc05900ad 0x1da252ec68d07da 0x5ac3c54a5f8326 0x17fc39b86b694c3) (w 0x22ea531c4410e6f 0x1b3c2674a658c76 0x29a639885fe94cf 0x1e2a535c4a5143d)) (q (w 0x12744078a6d8686 0x126c50f4a6f8936 0x1c94393873094e3 0x17b453ac5ff14e7) (w 0x1a36346837294ef 0x17ba53cc1150ed1 0x25543714a7b8e46 0x1414371c4ed0bfe))) (q (q (w 0x1da253ec80912ab 0x24a42f94a7f81ee 0x2a0619587f89253 0x298a35bc6d50d6d) (w 0xcac30d4a6381c6 0xd442ff87f90e5a 0x29cc2f9461b8f56 0x8744854a738bfe)) (q (w 0x1cd639a85fe843b 0x87a53eca7d1009 0x1ce2541c2950012 0x17fc1898a858c32) (w 0x2a264748808950f 0x28a2545c3510f55 0x1ff2514c6d70cfe 0x1a043344a8d87e2)))) (q (q (q (w 0x17fc16687390cd3 0x113401684508d03 0x2a460cf8a1e951f 0x2a4e1f3802907c5) (w 0xf964fc838907c9 0x2a563d583511501 0x113218fc31f043d 0x29da54bca8f0722)) (q (w 0x203c2ca8a998b3e 0x2bc0c78a609537 0x1f400787ab0172 0xfec191874500ea) (w 0x1cb439787230be6 0x29863e485ff143e 0x202453084591409 0x2a7603e87aa94c3))) (q (q (w 0x25544064a9f8e8a 0xf8c1f3837514c2 0x2a34402880907ca 0x2a4c1c949559012) (w 0x2986546839387c6 0x29324aac80912aa 0x2552526c00f00ea 0x134424d84b30b22)) (q (w 0x255454c859892ab 0xf341e4853f1536 0x126c259854f07a2 0x87a4aac553101e) (w 0x174a54cc04d043a 0x1cb439787191372 0x14418f4a9b8bfe 0x25542458800863f))))) (q (q (q (q (w 0x2a0a4aac3cd0792 0x13f401781db043a 0x7342e0851709f6 0x16542ce853d056e) (w 0x154c2ab895509b6 0x29324aac7c90792 0xf9c54983930832 0xbdc3b44a4d8f92)) (q (w 0x2a3452689549507 0x29361e4854f1012 0x10f2550c0e302ed 0x5943c54aa38e6e) (w 0x1c4a552c18b031e 0xdcc2d8868b0d96 0x2aa628284ec954f 0x2aae368894b087d))) (q (q (w 0xf24556c8ef1519 0x13f40fe85e2955f 0x155c0e64ab18a2e 0x76c27e4ab38b6e) (w 0x2a0c3fb4ab58a2e 0x62c04c87449507 0x1c9c36784cf07f6 0x12cc24d85ed0e4a)) (q (w 0x106c4b18490956f 0x7fc0fd8ab71002 0xf4427e853d03ba 0x203c28b83c9079a) (w 0x1f242cf85b51566 0x293426d89550a7e 0x2abe557841e92c7 0x136c4b18597017a)))) (q (q (q (w 0x202423c8955149a 0x14f418f8490956f 0x136c1e483cd0aae 0x2adc2cb8801063f) (w 0x202452684db12c6 0x1a1c1b949638f92 0x136c5588ab28d0f 0x2ade3e48459149a)) (q (w 0x2f423c8aaf1499 0x1a241b94aaf92aa 0x2ae638886898dfa 0x17b41578abb8b5e) (w 0x2abc2cb4abd8e46 0x202452684db156e 0x774007496392c6 0x124428b805109fa))) (q (q (w 0xf241e68ab30a7a 0x200420d831f0b2e 0x136c4aa87c912c6 0x2a741f34963949a) (w 0x4643fe8745154a 0x133c24183f107f6 0x1c9c39786cf0d76 0xb042f687250e46)) (q (w 0x126c259859f0b82 0x2ab420f46bb901e 0xffc35d8597017a 0x1c0235dc4db08f2) (w 0xf341e886bb155a 0x255429f83c90aa6 0x1aee4b18809149a 0x13ec27e802f071d)))))) (q (q (q (q (q (w 0x1402552c5030e4b 0x23c42804aad8716 0x2a4c55248f189f6 0x1442cf800f0b9a) (w 0x105418f84910b2e 0xf2429e83cd0836 0x1abc397871909b6 0x1ffc38084b5087a)) (q (w 0x1f2435d8801082a 0xdd4406895507fe 0x293426d896311e2 0x1abe28985da863f) (w 0x1aee1c588fb0a01 0x2a5218fc54f063d 0xecc54648fb8256 0x2556404831f0a66))) (q (q (w 0x14e24b1c5b50be9 0x79a526c3b3116a 0xd3416c821f038e 0x3ec2cc84510bb2) (w 0x11c42ed40fb8522 0x64c2f687690b3e 0x13b43d585030aca 0xf9c3a2837500fa)) (q (w 0x1c8c37083fb07c6 0x1cb4399872f0e3a 0x201424d8a1f0bfe 0x87a0f3c4b31012) (w 0x203c2da8a15122a 0x14e43e48a4d03ce 0x261c3d541e78766 0xf9c3a2806300fa)))) (q (q (q (w 0x1eaa48ac3fb099a 0x1c6c0768a1594be 0x245238dc7c9001e 0x114406683b30966) (w 0x202418f81e708b2 0x20220f3c95509a2 0x79e0f38915951a 0x1fdc46880d30ed1)) (q (w 0x3ec0c7845908e2 0x3c3d589df08a2 0x23cc29c84c11376 0x2a343e483e507ce) (w 0xedc24584ab0f16 0xc7c0f3880113f6 0x4ac18940fb9012 0xecc1c941e78ff2))) (q (q (w 0x23464048a8d0983 0x23424aac1a10e89 0x4a424240fb81f6 0x10040708a35074e) (w 0x1af421e84410812 0x1c7435987310e4e 0x167c2f846bd8e66 0x234626884ec8e63)) (q (w 0x13b24ddc12b0909 0x1ccc38e86e111da 0xecc29984d10bfe 0x3dc23b4a35863e) (w 0x28d252fc44d08ae 0x20342828a358966 0x16640e585c0954b 0x3c0a680b9043e))))) (q (q (q (q (w 0x2a9440089fb00a2 0x1f241d983e50a72 0xdca1f2c5e5063e 0xf945464aa58d16) (w 0xf9607d8809100a 0x167c557c4d10b29 0x167415b85c09567 0x239c2e94ab78b2a)) (q (w 0x1ff41be86e2957f 0x203428284bb0982 0x2adc26888051012 0xf943ff80fb0bca) (w 0x20041db8a608dc7 0xf9640483e50dc6 0x20342828a351519 0x3ee402880901f6))) (q (q (w 0x276a371c8e70b99 0x3ec40048e7876e 0x3ee1f2880f11ce 0x73454c85b70b31) (w 0x15c42bb85190466 0xecc29c83e71526 0x11c4548876887cb 0x2a5c530c459146b)) (q (w 0x2a3624d87fd097a 0x243c15587130b5d 0xd442f886cb0ff2 0x9543d58a950d16) (w 0x10042bb86bd06e6 0x1f1c3fd843d07da 0x126c25e85c31006 0x1cb439787230cee)))) (q (q (q (w 0x1ace399871d0d66 0x13b427981f10a21 0x1b7437584d90d7b 0x116c1b9868b0d96) (w 0x1c7437086b308be 0x1ffc1be85ff0e66 0x200c3e387fb151a 0x170c2b185210afa)) (q (w 0xf943fe84bd100a 0xf963e4831f01f6 0x1a2e0cc81a1153d 0x11bc22880ed0ed1) (w 0xc7c28e46b388b2 0x7321f2c3e501f6 0xacc4c485710a32 0x258c2cc85f7078e))) (q (q (w 0xf94407851d0b6a 0xf9607d831f0f92 0x4ac08e8a6d0ff1 0x1c7611985768dc3) (w 0x27ec18e8051043e 0x1cb61db85390f92 0x2002399c9eb06e5 0xc7c07d83e50e5a)) (q (w 0x1fe41a687f681f7 0x1cb6281857087cb 0x1b5436149eb89da 0x2a6654587f8951b) (w 0x14e2542ca850bfd 0x38c166471d8e3a 0x2a265448804953f 0x9cc105831903cd)))))))) (q (q (q (q (q (q (q (w 0x1fe454a830c83cf 0x9cc105831903ce 0x4740908a9883cf 0x2a16542830e9533) (w 0x29fa514ca29099d 0xf9a53fc9b905e2 0x23141b24ac18d16 0x2b162fa880e9587)) (q (w 0x120a563c4970936 0x15ca510c5ff1442 0x87a564c2550a06 0x2912565c317046a) (w 0x1c8c36185f111f6 0x19ac337872f0daa 0x12cc18c81e70ff2 0xe1c22641e78936))) (q (q (w 0x17ec0f3880e8cd7 0x167c1db83c71002 0x15456583a30b2a 0x259426d859d0a66) (w 0x3ee3e4831f01f6 0x5e20f3c5130ae1 0x6fc26e46c380d2 0xa6e0de829a89bb)) (q (w 0x13820f2c1b903c9 0x6f414c44e1837e 0x87e0dd821e8533 0x7a2110c1bb0441) (w 0x6f414e41e98372 0xa5e0de8296853b 0x244a14ac1bd0529 0x204042472f837a)))) (q (q (q (w 0x2160d982128103 0x16c2109c4e50a1d 0xdb41d7450f89d2 0xeb61b683ac875f) (w 0x16ca288c4e50a21 0x13a42d745b189d2 0xa1e0da82868b5f 0x752141c1b50505)) (q (w 0x139c2a541d58362 0x152627385488a97 0x103a209c36f0825 0xdbc208440f86de) (w 0x8460d982108823 0xe120ebc1b103ad 0xdac1c1438586d6 0x135e0db84d68707))) (q (q (w 0x136226ac1b709a9 0x12e448844d9836e 0x1f2649f89788b67 0x291245dc4bf1175) (w 0x12e448348fb8966 0xa160da8284920f 0xe9a34dc36d0d35 0x12cc53843a786da)) (q (w 0x244e1b78a329223 0x2306c60d0001 0x1814000460f8c1e 0x181e30380008c0b) (w 0x70a000c6090001 0x18fc0e146098c7a 0x18fe32081c28c7b 0x70a320c6430385))))) (q (q (q (q (w 0x1a141b941c38c8a 0x17fe39c85fe86e7 0x189a317c7270c5d 0x1b5431846278daa) (w 0x190e38f86d88c63 0x1922322c71f0d1d 0x1c7c32746498e3e 0x1a1639086968c9f)) (q (w 0x18f2302c7210c09 0x1c841b9463d8e42 0x1a3e38b86da86e7 0x18fa303c7170c0d) (w 0x1c5c343463f8e2e 0x1a5e37e86a48d0f 0x2352c6fd0dd1 0x1bf432040018dfa))) (q (q (w 0x18b6365862c8c83 0x1832355c6cb0d55 0x1b2c552460d8d96 0x188633a86208d97) (w 0x183a32fc6750cbd 0x6e4007460f8cea 0x7160e2800e8373 0x3a0dfc1bf001d)) (q (w 0x6ec00741af835e 0x6f60de800e8377 0x3a33ac7a9001d 0x1fb400746d58fc2) (w 0x1b6e3f4800e8db3 0x3a374c789001d 0x1f9400746fd8fe2 0x3e3a1800e8e2f)))) (q (q (q (w 0x732003c0070399 0x340e6400b8016 0x7361b884d6801b 0x136226ac37109a9) (w 0x138c0e644d786e2 0x135627184d4839b 0x1f2226bc4e309ad 0x130c55044d9896e)) (q (w 0x1c862618a628e3f 0x1c9e1f3804d12ed 0x121c221817307bd 0x1cd44b3894b0d3a) (w 0x107a39cca691272 0x1d0e05e81bd071a 0x173a169c2d30e5d 0x1c642b685ef06b6))) (q (q (w 0x29a4469861512b6 0x1c0de47898e6a 0xca41b247a98016 0x107c05e85968f93) (w 0x1f961e685768fc3 0x14723f4c39b11c1 0x142c47047ed8ab2 0x234c33b47f18a12)) (q (w 0x28ce1838528927f 0x1fda522c3550f55 0x183432e4a6386aa 0x29c61da89768cbb) (w 0x2a86194811b061d 0x1eaa552c3b10725 0x1bcc39a4acb82f2 0x2b364038809145e)))))) (q (q (q (q (q (w 0x5ec07080db0c1d 0x2b4619a8610959f 0x2aba569c3a307cd 0x13442924aaf87fe) (w 0x2b5e49f836895ab 0x107a56cc92906cd 0x13445174adb816e 0x7dc3084add8de6)) (q (w 0x2a061a68a8095bf 0xe8c1d288ef0ff9 0x18ee31d817695c3 0x140c1b488c50ba5) (w 0x23162bb857104aa 0x25da571c60f0d59 0x2b96005800d000e 0x9cc573c3ff0b31))) (q (q (w 0x2bae10688e095d3 0x29ca516ca2d0ae1 0x29ce40388090a82 0x2b62576c5131475) (w 0x15c42bc853f04aa 0xf242fd4ad98a26 0x115c1c6897695df 0x2bce2b8880895e3)) (q (w 0x2bd629380430759 0x2bde08c83ff091d 0x121457cc40d074d 0x17c257dc4bd0906) (w 0x14fc2f64afd94ea 0x2c0649f836495ff 0x17c2581c9950be5 0x9f452b4b058b06)))) (q (q (q (w 0x2c1e0bb87aa94af 0xb6c53f82f114f1 0x29fe06b843e94f3 0x1be2584c59f0b0d) (w 0x84a585c5490d96 0x25da586c63d0dce 0x262c5174b0f809e 0x23362d084d3119a)) (q (w 0x123c059805312ed 0x262e2288a8f0916 0x12244798a9312ed 0x2c4e1948b009623) (w 0x25da58ac54711c1 0x2b9258bc149028e 0x1a4c1c24b198572 0x4642474b1b8c1e))) (q (q (w 0x2a0e38f8a82963b 0x114258fc1190e3d 0x167c2ef4b2187fe 0x167c2d08ac49647) (w 0x2c9615f85fa958b 0x322593c2bf0b79 0x2ca60b68169015a 0x1732595c02908ad)) (q (w 0x1afc461872d8e5a 0x15c428186e2965b 0x2cb659684808dc7 0x2c9e2fa8b270bf5) (w 0x257a597c3c70a65 0x230c2e68b318a06 0xe8c5964b339272 0x2cce599880c965b))))) (q (q (q (q (w 0x152a59ac559158d 0x14ac59bc5250452 0x2cee59789d29673 0x15c256ac53f15a9) (w 0x16e41a38ae50a2a 0x125c2ac8ac70bf6 0x237a59ec49d0f16 0x1e2c12a8b3f833a)) (q (w 0x17dc25783230aee 0x10425a0c5590bea 0x2cd45a04b438e66 0x200448a8b330b3e) (w 0x29bc2fd4b33901e 0xe945114a6f892e 0x10f41eb84809447 0x24e4534894b12ce))) (q (q (w 0x2d160368682966b 0x84a5a3c57d164d 0x2d2e2e68b4983f2 0x134c2bf8b4d91ae) (w 0x1bdc59c89391186 0x10141b986870dce 0x29a437883a51446 0x1fe413e87f68aff)) (q (w 0x101c59a4b3986aa 0x2d460798450969f 0x17da5a9c4af0bf5 0xda41918a790582) (w 0x9bc1368ae506ce 0xfcc2bb874504aa 0x20242ac84cd0583 0x17fc33f87fd07e2)))) (q (q (q (w 0x1b845a9878a94f3 0x13442c64b55823a 0x203453c870096af 0x14cc1d1848094f3) (w 0x3ec26d83ff16b3 0x2ccc53c880e96b7 0x2cce2ac880e94f3 0x167c3c583450bed)) (q (w 0x140c57285cd033a 0x15dc2b8826f04da 0x287c46183f30e8a 0x2ccc5aec80f1272) (w 0x133a5afc459101a 0x2d6c28e4b61833e 0x2d8e1368ae496b7 0x29e448a8b5f0ff9))) (q (q (w 0x2d962ac8b2696bf 0x167c3714b678afa 0x24545af8b33158e 0x20044068a7908b2) (w 0x245651584868dc7 0x15fa53cc19f0ed1 0x67c1b2457f87da 0x2da62d08a7696bf)) (q (w 0x2dae29f831f1016 0x108a5b6c3ff0899 0x2dbe22a844d016e 0x17c45b8c1991529) (w 0x29a44ad86e30b42 0x15341604b73901a 0x17c411885488583 0x203c2d08b758bda))))))) (q (q (q (q (q (q (w 0x2dcc34386f70582 0x20241ea87fb1006 0x29a44ad85ff0cfe 0x119c235870108b2) (w 0x2bea160c807101a 0x47431d8179002a 0x6a40d3878b0f56 0x200c0c583f30e8a)) (q (w 0x1bdc2a44afb8f8e 0xf7c036860e96e7 0x11343d583750252 0x1a7c3e387fb16a2) (w 0x23f454683a5090a 0x1a34511840d07fe 0x11bc3b48afb0582 0x1164380846b08ce))) (q (q (w 0xfc423c87fb1006 0x203447e8a8d0c2e 0x203c2a68b5c8583 0x26c628189b095f7) (w 0x2bec2d085cd0bda 0x29a44ad89391186 0x7e42a281c295f7 0x17342f685f1054e)) (q (w 0x10142d08a1d0d96 0x2bec4038a230afe 0x230c4ad82c107da 0x1fec401893914d2) (w 0xfc4404880d0f8e 0x173c56483688583 0xcac3fc834d1372 0x2bee26382c08aff)))) (q (q (q (w 0x1d140d48a370ed1 0x230c371818b07e6 0xf542ff89390cfe 0x12743c5880d08f2) (w 0xfc440482c10936 0x1aa420842c195f6 0x121434487ab024a 0x29a41ff896716a2)) (q (w 0x1fec40183a51446 0x28dc18f8806946f 0x1184233846f0ed2 0x2bee405845908d6) (w 0x2d6a371c18b0dc5 0x202c5adca6912ce 0x11bc3b48a37100e 0x1164235846108ce))) (q (q (w 0xb043808a5915f6 0xcd40e14a37901a 0x104435586dc95f7 0x9541b446ab839a) (w 0x2dde18f880a96bb 0x14fc21485ed1665 0x2a41f68b4316f3 0x29a44b3895b090a)) (q (w 0x2ddc40383a51446 0x2dde21a87fb1006 0x2024160880b16b6 0x10a43964b5b87e2) (w 0x121405483ed1686 0x24e453488c312ce 0x2d6c40383a51446 0x1fec401843516ee))))) (q (q (q (q (w 0x202451b82c1101a 0x136c55b4b5b87e2 0x110400a83de96ef 0x3ec4054b7b86fe) (w 0x7325becb3507fe 0x2dfe1ef852b06fa 0x2dec3008039007e 0xfb4365895d0dba)) (q (w 0x259c378869f090a 0x24e453488fd1296 0x10045be8807074a 0x2d6c3ff8b350812) (w 0xb043e387fb1006 0x66452242c1946e 0x2d6e26d8532946f 0x143a5bec4c70581))) (q (q (w 0x2e062e685d30556 0xd9a599c49b1665 0x173428186e31412 0x17ec56383230b3e) (w 0x24e433f88c31666 0x20341ea8a590bfe 0x126c407849708f2 0x1a22160cb7d0582)) (q (w 0x1b8e3fd880307da 0x142415386cb15f5 0x28742e685ef03f2 0x1b8c35484130b42) (w 0x200c29f8559101e 0x256c46187c70ff6 0x1104052842714d2 0xdf449c894b087a)))) (q (q (q (w 0x203451685f49413 0x203c2d0872c95f7 0x1b8c354841315f6 0x110421380a51412) (w 0x24e44a588c3087a 0x125c160880d06fa 0x235a371c7010ffe 0x84c0e081f90a1e)) (q (w 0x1b2c37387131702 0x70649c88c306e6 0x10f422080a50825 0x201c29283d70e5b) (w 0x202c504c1cd063e 0x2d2c50e4b338a7e 0x1b743538b330b42 0xdcc365895d0dce))) (q (q (w 0xfb42ac880f0942 0xb0440687fb1006 0x1b8c2b187010ffe 0x1bc449c88c31296) (w 0x1a9c5044b3394d2 0xfb4365895d0dba 0x202c29f87fb1006 0x17342f583669413)) (q (w 0x15c42bb850304aa 0x230c2ff867f0996 0x230c5a64b4b9272 0x2d2c0e04b4d9272) (w 0x1fec1f685631006 0xdcc3738b4c8383 0x203c2d083ed1697 0x1fec40181c115f6)))))) (q (q (q (q (q (w 0x158c3808497101a 0x2ccc49c88c30dc6 0x128457d880e8383 0x24e44618b330382) (w 0x2d6a0e0c701092e 0xf0c24846e3876e 0x1ccc3964b338286 0x10f41ff80fa8e67)) (q (w 0x2d242e84b7d9016 0x1b1c2534b498b9a 0xffc2ca46c78d0e 0x7060e08a589707) (w 0x16242c380ab081d 0x2e1e20a80fa970b 0x2e262a783b70a65 0x124420b814312ed))) (q (q (w 0x8bc1b34b8b8916 0xbb40e183350bde 0x1b2c3e388030996 0x16842e6850b0a12) (w 0x19fc3fd8803143a 0x256c49c88c30bfe 0x2425c6c4a114d2 0x1da40d48b8f8796)) (q (w 0x183c22b80cf0046 0x5dc031806b019a 0xfb4265868d02f2 0x12843e387fb1006) (w 0x1d1400884a50f16 0x4fc3d5897707e6 0x123c08c813b00a6 0x1e2c24b84150916)))) (q (q (q (w 0x2e345a54b91894a 0x1fec40183ed07e2 0x2e4440585a10942 0x7041608801101a) (w 0x2bea0e0c5ff11ee 0x230c24b8afb8ab2 0x29640e0880f1272 0x3f407a8a148383)) (q (w 0x105c4bb471b8e36 0x3340798b06942b 0x70626381c0960f 0x2d8a5a5c4151315) (w 0x2bec4074b8d8a2a 0x230c4ad86d3147e 0x203449c8a6911fa 0x7041f888090ffe))) (q (q (w 0x2e4e0ce878a95f7 0x1b4c51f880f095a 0x23f450f88c312b6 0x203457d893914d2) (w 0x7043ff82c11002 0x1b8e18f86e2947f 0x200257dc37516f9 0x1b8e402880b0dc6)) (q (w 0x1bb42a282a70c21 0x17b42f885cd03f2 0x24e446188d7169a 0x174a5a6ca6912b6) (w 0x70c2b8850305de 0x1cb41eb85250a8a 0x257436e86a7039a 0x16b42d58a090d96))))) (q (q (q (q (w 0x200c3718807169a 0xb0440687c70ff6 0x28fc1f888090ffe 0x1bc449c88c31296) (w 0x1b8e0e083ed14d2 0x256c46b835d0be1 0x16ac3994b4d94d2 0x200c371837d169a)) (q (w 0x1ffc160880d0ff6 0x24e44a58a1f147e 0x26e2371c1c107da 0x235c51fc199148a) (w 0x29142cf8b40948b 0x20244078a1f148b 0x70440686e307e2 0x28fe51f85d08dc7))) (q (q (w 0xee405c871b15e1 0x242578c48b091e 0x4344fd83cf0096 0x13d422684570e36) (w 0x67c3b48af11476 0x1372578c4150316 0x16542cc8af101f6 0x167c2d0880b082a)) (q (w 0x2d92578ca1f169a 0x29144074b4d8952 0x287c1f9874515e2 0x70440683f11012) (w 0x1b8e16088010dc6 0x17c4490c921099d 0x2c1c08c89fa948b 0x11bc3b4845908a2)))) (q (q (q (w 0x19fc2d0857e95e3 0x133449c88c30bfe 0x256c2f685f10a7e 0x15fe40585a114d2) (w 0x1be636586f916e9 0x2d443d5819915e1 0x17fc47b846f0ed2 0x7042bf841508b2)) (q (w 0x1b8c16088010e02 0x2ac57141c1901a 0x74c2c38589170a 0x13b427980350b8a) (w 0x3dc1ba89770fee 0x1acc228844d151e 0x118422c87c70ff6 0x15fe237876908ce))) (q (q (w 0x2002578c0350d05 0x70440782c1169a 0x2df62548b4a96eb 0x11640e0880f16ea) (w 0x1b8c16088010e02 0xc7c5ad41c194b2 0x4ec03b81888583 0x1da43c5874501de)) (q (w 0x62c0cf819d0342 0x2aac26746e38f56 0x2cfe1948b3e9557 0x2d6a5bac06b0d05) (w 0xe3422a4b95878e 0x2e6648d8a58972f 0x25da5cdc67706d1 0x2fa5cec0f501da))))))))) (q (q (q (q (q (q (q (q (w 0x2ec2104b9f818a 0xbbc4874ba18922 0xcac45b4ba384ba 0x28ce5198484974b) (w 0x10f25d3c0e1074d 0x260c0f24ba986fa 0x2eb61ff843c9757 0x2e9a5d7c5c90be1)) (q (w 0x120c2218481024a 0x2bfe57f8570974f 0x2c54177825d06c5 0x17cc2f885ad0b56) (w 0x2ece0668b209763 0x2ed624783ff0b15 0xd925dbc3a30921 0x120a4e8c8d713a2))) (q (q (w 0x153c2bb4bb99766 0x2c5c1db84909777 0xd925dec7ab0dc6 0x2efe2ef8a9505b6) (w 0x2f060ce84ab0f15 0x9f429a820b0619 0x186c3fc87f70a7e 0x1eac54a835106aa)) (q (w 0x2f0e26f8a690cda 0x2125e2c3cd0a65 0x8945e3c63f0ca2 0xd9c01f81f305ba) (w 0x19fc186830f06ca 0x9f453485ff0cda 0xd441aa87f90fee 0x202c3e38803152a)))) (q (q (q (w 0x2ef440785210f56 0x2a5456c8bc2977b 0x203c52c880b0382 0x2ef45e08bbd092e) (w 0x2f062a681e6977b 0xd9a5e4c1c114b2 0x17ec191857704aa 0x17fc33f8a590a9a)) (q (w 0x674536821e9797 0x14cc29a83c3046a 0x137c52c854d0bf6 0x12a44008bcb1792) (w 0x2eaa536c801177a 0x13ec27e8355005e 0x70452c8bab8a26 0xc3c57b858c977b))) (q (q (w 0xd543fc87f704fa 0x2bde3d58a9506a2 0x2bda2f3c5e70a49 0x24e453487090cda) (w 0x20045de880509a6 0x2bde40788070f56 0x202a5dec4450919 0x2bde53684e115ee)) (q (w 0x17d25e5c02f03c9 0x16242cf8bcd8ab2 0x2ce61a88b38979f 0x12441ff83a3139d) (w 0x2ce45e749cf891e 0x201426989390e12 0x201c1f888091756 0x2f2c27d4bab8382))))) (q (q (q (q (w 0xe844704bcb89fa 0x13845d5880a979f 0x2bde53687ab15ee 0x2eae1f88aed1011) (w 0x11645df4bd18382 0x167c2ff867f143e 0x29a44ad8a950be2 0x4641ff89fa977f)) (q (w 0x2ce43fc830f0b1a 0x134c3d58a9506a2 0x29a433689390e12 0x203c5e88807100a) (w 0x2f5622c85de97a7 0x12a45e94bd785b6 0x20044058a6d15ee 0x2bde28989fc94db))) (q (q (w 0x2ac42f182d51795 0x153c2b842d589fa 0x29640e08bd38a26 0x102c06d844297b3) (w 0x2f762a7853297b7 0xf7c20183ed16e9 0xdf45bd8bdb087a 0x296426f8b8896eb)) (q (w 0x87a5ecc80117b2 0x10dc2c34bdf80a2 0x116c0358b4497c3 0xdf45ed8b7507be) (w 0xc745ef4b4587da 0x2f7e0cc84ce96eb 0x17ea5d0cba10915 0x14f25f1c5551312)))) (q (q (q (w 0x15da5bacbe316ea 0x11325aec2db16ba 0xcac1b24a15942a 0x2f9e09f848e97cb) (w 0x2e2c1dc8977082e 0x70457b8a589717 0x2e2e5c5878a95ef 0xe344078a1f094a)) (q (w 0x704270851309f6 0x2fae195836697d3 0x11c43b4819317d1 0x7041ea85130e4a) (w 0x29642708af708b2 0x29c035860097d3 0x2e2a5f6c9870c76 0x2fb438d818f0006))) (q (q (w 0x161c2c685a712ba 0x113422a83ff019a 0xdf41c083770ffe 0x27f428184ed06ea) (w 0x7043e387fb1006 0x1c244fa84d3101e 0x202c5f488051272 0x179c5c24b8b900e)) (q (w 0x1a9c35e837d07ae 0x1284365895d0dd6 0x27d42698a1f07da 0x29a437889390e12) (w 0x158c5c584590332 0x203c5f4880514b2 0x7042e187fb1006 0x201c53688011016)))))) (q (q (q (q (q (w 0x144c16a45e797b2 0x1adc34f8b449717 0x46450c8a82968b 0xffc5a283a30926) (w 0x178c2ed859f0b0e 0x200c1be84ed0a06 0x124e30b87c70ff6 0xdd42c38a0309d9)) (q (w 0x334228845507fe 0x1ffc4e781190c76 0x27d447e81c10926 0x29a437889390e12) (w 0x2e2c402819909a6 0x29b44058a590382 0x179c5ec880709c2 0x144c4af44939002))) (q (q (w 0x16ec17985dc9407 0x7045018a589433 0x754306864c9507 0x11041d481f10036) (w 0x13b42798bdb0e42 0x1fec401837d168a 0x75635b84d30f8e 0xfb430784270d19)) (q (w 0x344067806b0b0e 0x18ec0bc859f143e 0x1fec40185f50332 0x1c2447e86170f8e) (w 0x156452c4b459272 0x1da408c8b451717 0x7543ff8471139e 0x29a44fa87090de2)))) (q (q (q (w 0x201426988fd1272 0x179c24984591506 0x29b4400880b0382 0x1af2249cbd9100e) (w 0x117c22d86cb0dd6 0x1fec401837d03aa 0x3345f641d589a6 0x25741ba838108aa)) (q (w 0x169c28183ed09da 0x63c2c3858d13fa 0x12ac54b878b07fe 0x27d438481d50ffe) (w 0x296447e89390ac6 0x200c5e8880509a6 0x170c1ea87c70ff6 0x203c403880b0382))) (q (q (w 0x1da423887fe8bcf 0xfc44fa819303aa 0x201447e8939143e 0x170c2f3845917a2) (w 0x125c403880b0382 0x20045ec84930952 0xedc52441d594da 0x16ec19e85f88927)) (q (w 0x1af65ba84908bcf 0x842536c5690be5 0x2a0e304864f8c9e 0x2d1649c87090b0d) (w 0x13ac26a8b390b19 0x1b2c36e8bc30a42 0x1fec40189390e12 0x2d3c22d845f080e))))) (q (q (q (q (w 0x1eac40581d50936 0xdfc09283a696eb 0x1adc5468ba70906 0x200c47e8a2516ea) (w 0x116c22f84070f8e 0x754407849b169e 0xffc5a8437f9016 0x2e9e101857896eb)) (q (w 0xffc51283a317b9 0x75440783d5152e 0x1ffc57b8a5909be 0x2ee40bb437f86fe) (w 0x2ee617985de95ef 0x17ea5e1cab115c9 0x2f662aa8bd1868e 0x178a5eecbc906fd))) (q (q (w 0x80c2f14be985ea 0x2fb62a685190ae6 0x2b925f7c5031235 0x15dc4e982330b76) (w 0x2fb42998535078e 0x2f7426f8a590a9a 0x9c21bfc1c106fe 0x7242df4bdd8466)) (q (w 0x35c3fb4bf18a36 0x35e17a82fb0ed2 0xe041bb803f0d05 0x201426984ed0a56) (w 0x1bc447d8a590a26 0x10142068a8d13ea 0x288c47e893914d2 0x7043e387fb1006)))) (q (q (q (w 0x126c40383a51016 0x29625f9c50303aa 0x15045794bf58a26 0x176c2cf85ed0a7e) (w 0x201c0e088d30e46 0x203c5f981d50936 0x15c452c4bf786fe 0xd141a38ae497f3)) (q (w 0x2ff65fa81c097f7 0x2454107840d0c1d 0x1264537868d0ff2 0x14ac3e387fb1006) (w 0x288a5ffc5250a7e 0xddc3ff8bff16da 0x13b41ba837d0702 0x1bc45fe880509a6))) (q (q (w 0x29a454689f50e12 0xe9440588fd1272 0x2fdc0ea837f100e 0x2d543d54b6d8a06) (w 0x29642ad8bc296ab 0x176c2dd8bc397f2 0xbdc5af876897f3 0x1624181827d0fee)) (q (w 0x176c2f1859f05b6 0x14ac29f8a6f0ff2 0x2fe440284d30a4a 0x29a433b87090de2) (w 0x138440588d31272 0x7541bf8807074a 0x2fe65b681c117ee 0x16ec1bf84e11785))))))) (q (q (q (q (q (q (w 0x2fdc0e08b6d0bb6 0x1b8454c81309787 0x84432983210c5a 0x162413983090ff2) (w 0x8a401f85db0b3e 0x149429581190416 0x1c24378840d090a 0x24e45348a23151a)) (q (w 0x2f0c40284d311fa 0x7045fb8b6d17f2 0xdfc40383a51016 0x101457c413183aa) (w 0xdfe0cf89108423 0x1ffc54cc4710ed2 0x116440581c1169e 0x2be60ea849b0262))) (q (q (w 0x1e2a5a7c32b11bd 0x2db624b849d17b2 0x2f0e57c8bc9101d 0x2bca5e4cb99101d) (w 0x2ad457283f10abe 0x2be440781c11432 0xfc45294bf797fa 0x2fdc27e8bcb03f6)) (q (w 0x294e5fe8bc309c2 0x154c3b48ac716c1 0x234c366845908e2 0x2be440785d503aa) (w 0x2ea25e1c1c10262 0x2ffc5b04ba9880e 0x203c276838106ee 0x201c5f983a509a6)))) (q (q (q (w 0x234c36685031786 0x24e438489f5151a 0x11c43b48a690de2 0x23f435b8ba90ffe) (w 0x75422c8a53100a 0x2f0e09881c11016 0x2f0e5e18af91791 0x1adc5d48a350ffd)) (q (w 0x1164529880511fa 0x704098880b03aa 0xe041bb8bfe8263 0x2ffa1bbc4d3074a) (w 0xf7c27983ed002e 0x2be4407813106ee 0x2f0c40383a509a6 0x2a344fa87090de2))) (q (q (w 0x23f449c8a690d3e 0x202c0ea8a53100a 0x75639b8ba88263 0x2ee21bbc7091271) (w 0x9b43a243818b6e 0x2f2a39bc3f30aee 0x106c2ce4a539562 0xb5626d82d495f3)) (q (w 0x2ea618f8b9512c5 0xc7c5dcc4a912c5 0x2f261958ad89787 0x2962563cb8b158d) (w 0x15745724b8b967a 0x2e4e5fd8b9297e7 0x2fde1e683c90915 0x2eac54b4bf9882a))))) (q (q (q (q (w 0x11641bf4bab87aa 0x7021bfc4710ed2 0x4c254cc4591532 0x116459a83ff01f6) (w 0xe436e8b7e9803 0xfb448986cb007e 0x2a343788b7b11f6 0x23f4534869f0d6e)) (q (w 0x10046008807074a 0x126c54c87ff166a 0x15f43e387fb1006 0x2a4254cc4590262) (w 0x1da447e86171722 0x200422c81c108e2 0x13b259ac1311532 0x10f435a88e30ce2))) (q (q (w 0xedc5ad880506fa 0x200407d831f07fe 0xdf45d685948ce3 0x2024289880509ba) (w 0x19c447e86b707e2 0x11640e085030baa 0x2cd43ff81311532 0x202418f85708ce3)) (q (w 0x2dee338813107e2 0x12841eb8b790879 0x15c429f8a090a4a 0xf54402872509a2) (w 0x203c3ff84590afa 0x1c8c57f4b79900e 0x1cca5bfc8d315ff 0x167c1f68b7f0942)))) (q (q (q (w 0x137421e83ff0b2a 0x20245bc84eb06fa 0x1c8c35b86f107e2 0x2dec46988fd14d2) (w 0x2a6459a87ff0ce2 0x15f43fd8803101e 0x287a338c4590262 0x125c257878b0336)) (q (w 0x11c42a9876912c6 0x4c433881c108b2 0x134447184ec9533 0x2f421e85970d6a) (w 0x20141ff841f06fa 0x11642818ba901f6 0x7045cc87ff0b6a 0x11e454c81310ce2))) (q (q (w 0x2a645e188009533 0x2a6609886710382 0x11641f88b411011 0x4c433881c10b6a) (w 0x4c43388b8b166b 0xffc5638a2296f3 0x16d45bc84dd0b2a 0x201c09886710382)) (q (w 0x2fe45dc4ac79532 0xb34574843e96f3 0xd9433b866112a2 0xbd43b487f7033e) (w 0xae457282fb01ae 0x8fc5fa85dd05b6 0x125c4b185f90646 0x1ffc2da8459166a)))))) (q (q (q (q (q (w 0x19c4563880116f2 0x2a8a06bc1c10262 0x13741be859507fe 0x2de43ff80d7100a) (w 0x16d454c8ac71002 0x70409884590ce2 0x234c24d8afe81af 0x202428986af0b3e)) (q (w 0x19c606b81c107e2 0x109405483ed1685 0x2a541b14a9991f6 0xc7c5ef857704aa) (w 0x288a563c2db0262 0x2bfe40384dd1706 0x35c09885df158e 0x19c446986cd0cee))) (q (q (w 0x70424d83f11012 0x2b9429f8736958f 0x2cd62cf85b70bda 0xfc44048519158e) (w 0x1c8c24d81310382 0xbe453c4ac791a6 0xf5c2764a7995ca 0x12041d1853309a2)) (q (w 0x2bfc07d831f07fe 0x23f4546849b0262 0x19c4402893913ea 0x2d621ebc503101e) (w 0x19c607d83ff0b1e 0x201c1d28a991445 0x167c2f6853f0ce2 0x15f43fd880307ae)))) (q (q (q (w 0x234c391849b0262 0x203c56388fd151a 0x2a665b88b5c87af 0x15ec3a2820316c5) (w 0x14fc1f8880907e6 0x178c2cf85b70bda 0x1c8c1eb8ac78bb6 0x35c0e0813111a6)) (q (w 0x1b2a1ebc80f0936 0xffc21e845f08b6 0x148426b85950dba 0x1a0a5acc4d10afa) (w 0x10241f68039002e 0x288c47d83df0802 0x2a3434f849b074a 0x19c25aec37d11fa))) (q (q (w 0x2d642cf85ed0a7e 0x13b42788b5d100e 0x1adc54689f506fa 0x23f449c88050e46) (w 0x200c2818bfd11a6 0x126c09887c70ff6 0x35c2ed81c08ce3 0x178c54c8a5896b3)) (q (w 0x17c433b80d70382 0x2d642cf85ed0a7e 0x126c46987230ce2 0x2d2a1ebc80f07ae) (w 0x2002338c4151756 0x19c40e04a99970e 0x4c41eb880101ae 0xdf44688b888ce3))))) (q (q (q (q (w 0x29642818513100a 0x27d41eb88010382 0x234633887ff1272 0x184419984cd06c9) (w 0x1da417b87f703a2 0x116c23182230d1a 0xac421e8ae508be 0x16542cb82db07fe)) (q (w 0x1f1c3fd88030bbe 0x4c440780d70382 0xdf42788b3506fa 0x144c28c880509ba) (w 0x140c46883f11012 0x19dc40781310382 0x23f435b88d30e46 0x19c43ff893913ea))) (q (q (w 0x4c44698723158e 0x19c640780d70382 0xdf41f684c70e65 0xfc44048513100a) (w 0x1adc2be87fb1006 0x1ffc40784a111fa 0x70433884971696 0x35c09883d71002)) (q (w 0xdf450485708e67 0x131c34486a90e5a 0x1ccc1f8880907da 0x125c2508b4b0ffe) (w 0x29a433886b70de2 0x15f43fd880311fa 0x35c1eb8801101e 0x66454543d78262)))) (q (q (q (w 0x1cce2ad85f68ce3 0x2bfa468ca791726 0x176c1f888090a26 0xf5c09880d70b6a) (w 0x1cdc58c4a098382 0x258a39bc54d0bee 0x200252cc4a90ab2 0x202439b8a591412)) (q (w 0x16d42ef8a1307e2 0x70409880d707ae 0x17e411f8b188e6f 0x177c39b849712c6) (w 0x35c1eb85b51426 0x165206bc1c10262 0xecc1f141318fc2 0xf5e1d188ec8383))) (q (q (w 0x1cde2038a25087a 0x1f8621e83d70901 0x2e82476c951125e 0xf8c27a8a09978a) (w 0x1cda52cc3bd0726 0x1cde3ff88fd0d6e 0x125408c81851595 0x23dc4a8843d07fe)) (q (w 0x18c26786d70d9a 0xf8c1f383750d16 0x11640c2c0d70ffa 0xe1c27d4a798ffe) (w 0x1ff41bf87369517 0x29e21bfc45901ae 0x298406b87fd0762 0x202c407837f1002)))))))) (q (q (q (q (q (q (q (w 0x1adc54687e086ff 0x1cde06b87fd11fa 0x29e63ff87e1880e 0x298622c880b14c2) (w 0x2b2a563c3b111dd 0xfa4565c0630102 0x111426786d711ee 0x122c08c819f082e)) (q (w 0x12a41d8893d0ed2 0x116406b87fd08e2 0x2c661d88ba095ff 0x200457f8b358952) (w 0xdfc06b87fd14c2 0x298611b821e86ff 0xf04512871b1641 0x13b257fcac10746))) (q (q (w 0x2d2e1ba880509a6 0x11325acc3e311de 0x2d2e1ff866b1696 0x2d765ac83a3144a) (w 0x24e44fa8aff100e 0x202c06b87fd1222 0x29444044b638a06 0x137c299853f0a9e)) (q (w 0x1fec40188ef100a 0x16143404a518f8e 0x3345ce84ed1416 0x1134228880506ea) (w 0xf0451283ff0cd6 0xd343fb8a510746 0x2bdc1cd812b0ff2 0x2d744038aff177e)))) (q (q (q (w 0x2d8c28180d70ffa 0x23f4546861711a6 0x282e405893913ea 0x1956130863d0ca9) (w 0x231e1c488c708a9 0x282e4fe8a0b101d 0xecc47784df1491 0xe8c5a584809493)) (q (w 0x8ac5e74a5196b2 0x6641b28369143e 0xb5c3d587f704ee 0xffc20284511672) (w 0x13cc2c3858903e2 0x20145b784d306ea 0x178c545859f05b6 0x138452885030bb6))) (q (q (w 0x1fec4018a49100e 0x11e406b87fd0f8e 0x2a3446986771416 0x24e438489f511fa) (w 0x1d44bb41f19016 0xdfc0f842d780f6 0x257434a83ae83e3 0x18040728a629417)) (q (w 0x110c56780a10f56 0xf9c560837500c6 0x1ff43e387fb07c6 0xa942d84a4981ae) (w 0x1a32531c5870b1a 0x1fec401895d1492 0x1adc30b845b08be 0x120c02083a30fc2))))) (q (q (q (q (w 0x101c47e8a8d0902 0x118c5b04a499016 0x7c452487fe95ef 0x284606b8a1083e3) (w 0x140c4fa83b116b1 0x201c2708a8b1272 0x202c3ff83871422 0x2e82508c0d70ffa)) (q (w 0x29644fe4a498952 0x29fa524c3bd1492 0x29243fe4a5988c6 0x2004508843501ae) (w 0x294a524c37f03e2 0x1842529c5e305ee 0x8ac2d48a7f84ba 0x15042b685ed0d1a))) (q (q (w 0x140c289880914e6 0x116c231876914a6 0x1f1c3fd880308be 0x201c46986ff0e46) (w 0x15041af856c95ff 0x140c289880914e6 0x287c0cf876914a6 0x201c46986ff15fe)) (q (w 0x29242708b35101e 0x35c3fe8a11086a 0x7c4400837f1016 0x105c18e849486bf) (w 0xf9c0268977043e 0x14cc29e8237118e 0xdd450a431d877a 0x134c5ac84ed077e)))) (q (q (q (w 0x12a44c54a11918e 0x27f42cf858707fe 0x134c50885030bb6 0x287a4c5c80b100e) (w 0x1c244c54a158e36 0x1ffc18e893913ea 0xc7640080d70ffa 0x2f824c5c3bd0725)) (q (w 0x1a2c1b38a1f0bd2 0x149429f857704aa 0xf8c1f483a3159a 0x27f428184ed06ea) (w 0x134c06b87fd101e 0x1c244fa88d30cee 0x201c53486f11272 0x2e4c1b345e99016))) (q (q (w 0x19dc2fb85690646 0xec41f14a498a7e 0x140c276837514a7 0x27d426980d70ffa) (w 0xe44d34aff9272 0xb3c4c381d303a2 0x1eac07181990c76 0x102c59c822304ee)) (q (w 0x161c2c48ae50fee 0x16ec16d82f705f6 0x2bfc2ed85e30b3e 0x200c2f48af70ed2) (w 0x1b3426987c70ff6 0x24e4384866511a6 0x29222f4c80b100e 0x262c2f44a4991a6)))))) (q (q (q (q (q (w 0x201426f831d086a 0xd7c06b87fd1002 0xfa20f8c37f03e2 0xe1c47788c7161e) (w 0xd7e0208a0a863b 0xdfe33584170639 0x28222f4c17b0f55 0x12ac248498b877a)) (q (w 0x2bde1d988ee9417 0xe1257fc0d70ffa 0x2c3e21f843d003a 0x202c22c8aff14f1) (w 0xc7405b845494f3 0x1f8218ec66b070e 0xc743f0c7ff0e02 0x35c3fe81f114f2))) (q (q (w 0x61c2f44a799016 0x20022f4c063019a 0xecc5604a7994f2 0x1ff422c8b39943e) (w 0x154c4074b4b81ae 0x28525acc53316d6 0x25dc1ff84510d66 0x2d641d183c10902)) (q (w 0x2a3406b87fd118e 0x137c5a587e111fa 0x202c0f8880d14f2 0x22d429e46b39002) (w 0x2a2250ac3c10fc3 0x35c3fe845911de 0x29e6406880b0b42 0xdfc26f8b6b0a65)))) (q (q (q (w 0x29e406b87fd077a 0x35c3fe83bd101a 0x137c25486bc86ff 0xdfc40783bd11de) (w 0x1ffa1bfc0d70ffa 0xef43808185830a 0x7c453cc0d70ffa 0xdfe35981f106fe)) (q (w 0x1ff45a5c3bd11dd 0x2da44074b5981ae 0x137c299853f0a9a 0x202c0f8880d16b2) (w 0x35c3fe86b3077a 0x7c43598a7906fe 0x11545ce876886ff 0x2c42359c45908de))) (q (q (w 0x2b145964a798176 0xf241e38a5f07fe 0x116401388f103ca 0x203418e88ef07d2) (w 0x1404100880b03e2 0xdfc2708a8b070e 0x2b1c40080d70ffa 0xdca52fc0d70ffa)) (q (w 0x140c34885cd0b46 0xe5400e84fb070a 0x252c21e843f06ea 0x13ac1d184810d7e) (w 0x2b0420388ed0e32 0x200c47686cd099e 0x101c06b87fd0ff6 0x1ffc0c288ed9002))))) (q (q (q (q (w 0xfa20c2c80b09c2 0xec40c24ac58d16 0x1ffc47680d70ffa 0x17c20c2c80b09c2) (w 0x1c040c248ed8b42 0xdfc0f8880d14be 0x232e46584ce830b 0xdcc00f86910705)) (q (w 0x14141fb85a309de 0x200c4048a7d1512 0x27d440280d70ff6 0xffc22b4a5f9272) (w 0xe8c02784810e36 0x2552588c3e307d2 0xe8c3d583e700fa 0x147429f85250332))) (q (q (w 0x1ff450f8a5f12ab 0x29a437884d301ae 0x297e21a880d100a 0x1ff4404850514a1) (w 0x27d447e8a8d01ae 0x200440588051272 0x2c1c2284b2d88b2 0x161c29283ff08fe)) (q (w 0x294428e85c50a7e 0x11bc3b48b2d12aa 0x1ff44008a5f08b2 0x2a3430b84d301ae) (w 0x24e438489f511fa 0x20344028a690de2 0x171450849559016 0x11642bf83ff0b0e)))) (q (q (q (w 0x1ff44aa847914be 0x1c244fa84d301ae 0x202c40688051272 0x15b411285268aff) (w 0x1b2c0f781c30a86 0x168c2d285d309de 0x2024544850507ee 0x134c3e387fb1006)) (q (w 0x27d446987190dfe 0x201453486f11272 0x149c021868292ab 0x14242b8853f0a4a) (w 0x100c205801b0a06 0x13cc21e844109da 0x287c4aa8ac506ea 0x200c2bf87ff0e02))) (q (q (w 0x35c3fe87c70ff6 0x27d447e86b709a6 0x201453486f11272 0x10e4058807101a) (w 0x10a2bfc3730d21 0x10e0f8837f030a 0x13ba0c2c25914fd 0x5e20f8c50b03a2)) (q (w 0xb321bfc7ab0232 0x38c0bd4a118b06 0x297e16b8ad294a3 0x3ec1ff8419144a) (w 0x203c0218a9914ff 0xfec3a280d70ffa 0xecc1604a999012 0x15941ba84ec960f))))))) (q (q (q (q (q (w 0x664345861b07d2 0x100436586dd09ae 0x15f43fd88030e6e 0x133c06b87fd0a42) (w 0x2cb649c89f507ee 0x2cb440083bd1581 0x133c4078a990ffe 0x23644048b07100a)) (q (w 0x2a6606b87fd0086 0x1202596c02703c9 0x1da2557ca2f155e 0x2d660cf831d08e2) (w 0x200416b8ad3155d 0x167c2ca84150832 0x1c8c54686f10bda 0x137446988fd14d2))) (q (q (w 0x150406b87fd16b2 0xfa25aec809100e 0x10fc1ba80e3153a 0xabc55d8429087a) (w 0x23f439186b70bda 0x28dc3fb8a7311a6 0x35c3fe87fb1006 0x1ffc40488070a82)) (q (w 0xfec1fb874516ba 0x203c54c88d9099e 0x203440480430afa 0x2a761d98b5a9533) (w 0x2ce606b8b390ff9 0x1da45ac84711409 0x1ff446c84cf033e 0x203454c85b501ae)))) (q (q (q (w 0x18c1f44b598086 0x5f400c838496bb 0x185c07187210256 0xf1c50b4b6191fa) (w 0x2d843d5807d07ce 0x1cdc20083730d22 0xfdc2da87fb1006 0x1d1451b87f709d6)) (q (w 0x19c43fc880907f6 0x236426780d70ffa 0x2d8e0b7835896c3 0x1eac3718b171279) (w 0x19c45b0880116c6 0x133c06b87fd146e 0xdd4551467191b2 0x35c3fe83e90dc7))) (q (q (w 0x165c1ff80bd05ae 0x1d1433884dd0b2a 0x2ce45ac87ff07f6 0x1ff44068a990b6a) (w 0x19c6404804301ae 0x256c2f98ae11465 0x1b34367892f0dde 0x2b7447846ef8a82)) (q (w 0x133c5708b110d82 0x35c3fe83870dde 0x2442360c5c31012 0x1bbe1a887ab0332) (w 0x1fe2519ca8d1621 0x2bfc40386c10dde 0x2002360c671101e 0xe1c36086ef94a6))))) (q (q (w 0x1cda360c0d70ffa 0x2a663ff8b7707fe 0x1f422080e10f55 0xf9c3078aa386ea) (w 0x2abc1d183ab07c6 0xfdc2cf87450d1a 0x2a3437885ed07f6 0x100420487230d6e)) (w 0x1cdc46988fd14d2 0x200c54c88070a82 0x203c40487c70ff6 0x2a663ff80d70ffa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(33,133052584673372),(64,113810124980367),(66,1342130966025822218),(107,11677712463),(125,133606435078318),(152,1099011914909565142),(169,981886983952629915),(170,117661569892447),(194,15089945614031377539106),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,15772278982),(225,14905419600110310195234),(226,99515601338502),(230,194621209362531),(234,34760417766588171598618703),(235,1324114368224616454),(242,819750800968704134),(243,136905372827879),(244,1035927981128999046),(248,13208413748962376736809),(264,2332724719933924086383570313297926),(265,13282160193960348811304),(270,8966176068551625236614),(271,837765199746654346),(272,1053944578930204810),(321,11289668611578937106450),(322,282280554095039643588122443794),(323,11289920815357093109778),(330,837769598330101906),(331,1089973376620331187),(332,1089971177462849682),(333,1089973376486105234),(334,1089973376620322962),(340,2028448956054866966291333687558165),(352,1094503917571096750),(361,837771247530205330),(362,75264598447103960252350638),(363,932340790176391311),(382,833265998635532440),(398,1040450275608486062),(399,133606569500846),(431,262473514573395310398639980571),(441,1769969634775728194),(443,3039326),(447,86444616281037596499640334),(448,1121529912375042229),(449,12027664488512367419398),(450,12027736546106405347334),(457,126458200187082),(467,2028466290842674116885172300431366),(470,1486237360290619402),(471,1486246156383641610),(491,13892149319),(498,11677417526),(519,12470404365078758055954),(520,12470512451469814947858),(521,12470512453668838203410),(551,972895731106103367),(585,139103993348315),(608,129208053055695),(618,194620672491619),(619,194621209395299),(620,14362468447),(622,15705358563),(623,16242229475),(624,16242262243),(647,13724936101522781667380),(648,13282196226605859799080),(654,136355617013990),(676,1639371844329750572),(677,1639378441600868396),(703,1472732059369275458),(727,13724918087124272185396),(728,13724936103172250435636),(729,1288059732078305294),(755,1139547609687875765),(756,10552321319519751225376),(767,3539038),(768,14351864145614343323654),(769,120410415939723),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,1697925786780794940),(778,3481969),(779,3514655),(780,3547451),(781,6420029946984282161182),(784,3350799),(787,3514649),(790,3318043),(791,3416349),(792,3514653),(793,3383583),(796,1121530462063755417),(797,423355959239458838),(798,14499591230488700059682),(799,14647165183078376472610),(800,14794739135668052885538),(801,3187043),(802,3187015),(803,1139547611231617208),(804,3186983),(807,1751932143837470730),(810,277328793864097631546246447120),(812,3186995),(814,11326598117525976858630),(815,3350835),(816,3383607),(818,3449143),(820,3547447),(821,1040450275608510671),(822,3416379),(824,8855220847692753895512),(826,711649014735487006),(831,3547457),(832,423369154989801494),(833,247613397955916365074981273606),(834,3219787),(835,1787984033285210178),(836,1805998431794692162),(837,113811131588641),(838,1837523629186285634),(839,3252579),(842,3187019),(843,3285329),(845,32039412249651836778266630),(846,3481935),(847,3514703),(850,3285353),(851,3187027),(853,34458149440711615975153682),(855,1121530463808970968),(857,7932991760088100184153),(859,3514711),(861,127008761307271),(862,76473229078274415552708782),(864,623994323872372667937159086168),(865,86441664446133808216096785),(867,307039356319764441765111152668),(869,1824012830304174146),(873,3514721),(874,1035908187906162790),(876,1089951383434608754),(877,1080944184179867760),(880,9334903777290224918555),(881,896268008799526994),(884,702641815480746012),(887,113812742455386),(888,3416427),(889,3481963),(892,63140865388219903370051416335550316610),(894,1116972981198831736),(896,136353804566617),(897,139104060407989),(898,3121523),(899,3416435),(900,3449203),(907,1053922586415644778),(909,968369587530842145),(910,1085497268340605101),(911,10551929453568162258970),(912,396364600662482975),(914,1044962122311319758),(915,7637861869309471637638),(916,113809588076679),(918,6937420966373282454330931436748870),(919,837771247731761298),(920,1711502556964552764),(921,1139544862318100653),(922,3473502),(923,52591741555503425898864722),(924,232760233658150531925342208031),(929,8523377662784412475530),(947,684627416971264024),(964,37783396497502685851615326),(980,810746350761476242),(996,1441184320109936669),(998,819735405792378934),(1000,837749804301860922),(1002,927821796849270862),(1004,963869287847886934),(1006,981864992377716826),(1008,1058470171139195019),(1010,16175046832),(1012,247614909555912751027828621346),(1014,139104865886438),(1016,2454431560583631633385445453561890),(1018,1135006073687965820),(1110,1094495120471548102),(1111,136355549659256),(1112,196819561537571),(1113,11843233051280771596310),(1114,113813010866315),(1115,51681073430560),(1116,1117024659184681049),(1117,10551947470165694996502),(1118,86447346669393529881427990),(1119,113813010899089),(1120,157783677075488),(1121,3449209),(1122,8892393559566422835232),(1123,118761685901447),(1124,1094503917638443206),(1125,1697908742739918880),(1126,309521584070648513799190675530),(1127,8486484160886587252763),(1128,626472924513770006962043682849),(1129,3383390),(1130,3088695),(1131,544999332895195192),(1132,2891870),(1133,3383611),(1134,131951999713310),(1135,3468402265405652336672),(1136,247613397955916374972330999842),(1137,3481959),(1138,1914086473058533414),(1139,139103993290962),(1140,4464634545523806421080),(1141,1058466873409683663),(1142,14020088512500852293692),(1143,127008023109834),(1144,1117024664487215302),(1145,13892804747),(1146,15772278926),(1147,3547423),(1148,113812742217863),(1149,1558314196654440474),(1150,3506270),(1151,10551947485560669921311),(1152,1080949679992578107),(1153,13892116495),(1154,86441664500191847218667534),(1155,1288079525166702606),(1156,14631026783),(1157,1094477525801844870),(1158,1396182408629731366),(1159,1441220604195176496),(1160,68725584363552),(1161,247615514129579594972783525894),(1162,503678057627796674783938580335646133010491),(1163,2629947),(1164,4611951761595084128287),(1165,139104396075240),(1166,1121523864993988761),(1167,1139547611231568050),(1168,1715923141249400864),(1169,963850593868234838),(1170,15200662114420902264888),(1171,2892097),(1172,1445724207111176252),(1173,119861130018911),(1174,707150362641645626),(1175,3383643),(1176,2892123),(1177,2842939),(1178,309513421755047010233657466894),(1179,1134987379708313724),(1180,3440734),(1181,120960977592474),(1182,139102919450778),(1183,2629726),(1184,14362722399),(1185,4464634531777025081376),(1186,2629943),(1187,1414228693312036890),(1188,1292563883072208918),(1189,3449175),(1190,2810143),(1191,232759326963731764560974307354),(1192,3383639),(1193,2547999),(1194,594280738511622309564061040728),(1195,1117010367546572857),(1196,1117010367546597430),(1197,3416445),(1198,1747451636638875714),(1199,16980517096),(1200,1139547611231699122),(1201,1139547611231781084),(1202,1094504467595583658),(1203,3416411),(1204,127008023109774),(1205,16980517040),(1206,1085494517078286505),(1207,113261375897695),(1208,138548934582331),(1209,563001633689305117),(1210,13208413754460270542886),(1211,95667310641286),(1212,14362591327),(1213,8633787858466026315806),(1214,8929278060856559296542),(1215,711649014735487071),(1216,1058470171138973869),(1217,16174620839),(1218,8486340030308973068315),(1219,423355959239426062),(1220,129206173802669),(1221,8929282601847367581903),(1222,127007485706375),(1223,16174678121),(1224,120410080493651),(1225,3383667),(1226,16174678125),(1227,118211392684167),(1228,118211392954503),(1229,4612208486565724749856),(1230,3039543),(1231,131955757334545),(1232,1445688469694595098),(1233,2176968029766798254106),(1234,16616688732438838669006218255830958086),(1235,2028404384168011861222355525255174),(1236,1693481561117065272),(1237,1693419988129865753),(1238,9298275992726473170974),(1239,16175169585),(1240,16174129257),(1241,13651153631026661179442),(1242,136349642858551),(1243,1445688469694529562),(1244,100067236061241),(1245,104575551798932479471476767),(1246,129207784136843),(1247,129207314800782),(1248,129207784038539),(1249,14362984543),(1250,113259362263118),(1251,1441218404903419936),(1252,131955220398097),(1253,1139543212648317098),(1254,13825720415),(1255,7505387898412236316570225952514146),(1256,792358097817846380900806754336),(1257,1139544862318485724),(1258,34758794281953104350126106),(1259,131955757809750),(1260,13651108582383788974135),(1261,139102919475402),(1262,2213861520664204410902),(1263,11678236767),(1264,139102986403957),(1265,11585073225236054728730),(1266,13355960682153647882282),(1267,1950091627960090666),(1268,16175136817),(1269,13208954254035520340038),(1270,9298086821201158496334),(1271,1058466323049865370),(1272,14020088508102268911676),(1273,1094495120404332698),(1274,3449191),(1275,113813010899103),(1276,968389382498336903),(1277,14698561690),(1278,1135044011537268952),(1279,851282596168302748),(1280,120410416398478),(1281,139104932995303),(1282,1121530463741853912),(1283,1914089222441615402),(1284,8929282601847367581898),(1285,120410080518298),(1286,1094495120471548054),(1287,129207314800838),(1288,93696068076206599713513494),(1289,136905573990569),(1290,129207784562827),(1291,139104597278923),(1292,1139547610493149365),(1293,2842911),(1294,4612231017210527285304),(1295,51683221241888),(1296,423388948615282714),(1297,3948026620722459328591),(1298,68725584314442),(1299,232749654376493142173167042574),(1300,37782400265222567093338141),(1301,7505387856700126030729720984199195),(1302,13873055057845278416984),(1303,13356005721448725102666),(1304,136905372786864),(1305,8701686096752676184779844582334497),(1306,75263639126308239776120920),(1307,12282347553),(1308,856686849419560108616812060701),(1309,16175136989),(1310,2842718),(1311,13872735236292984111137),(1312,86441664356061815668711446),(1313,1040449725517127830),(1314,37783211930971210739318816),(1315,1562800753918804000),(1316,76473560885451967284748382),(1317,139103993348303),(1318,129758144356491),(1319,14698537102),(1320,86441664482175249685929998),(1321,14698537158),(1322,1292563883072307222),(1323,2332709854981049872613224501952534),(1324,12617996332616565317657),(1325,61057026490673648194666635),(1326,1837523629186342978),(1327,932340790176391243),(1328,1067455377946534026),(1329,921139219441970303187357958226),(1330,3468397745861227175958),(1331,1873549128207368224),(1332,3407966),(1333,563001636373659677),(1334,14020088508101262016561),(1335,9335115453625107456091),(1336,932356734974050438),(1337,72544183036799307500716092),(1338,3121246),(1339,563013732344250460),(1340,986404330763829403),(1341,1855551773738893372),(1342,72544035462844519069499462),(1343,601709891417629465550204674139),(1344,100616991907901),(1345,247605539200120032794440384522),(1346,423371354281492506),(1347,423370803921633306),(1348,72544035462844520277459032),(1349,1044962122311327951),(1350,3514715),(1351,118761685926023),(1352,51683221241881),(1353,13893189767),(1354,95665900724254),(1355,1035946675981140174),(1356,343045836853395118292716590747625601065048),(1357,6715398535692872826968),(1358,1094504467595583695),(1359,11437373169657520209951),(1360,1414162721943052317),(1361,56828695771345838721349942492388843527),(1362,126458535788751),(1363,307044495029306091031178526772),(1364,13208413754460270772294),(1365,28413151358217949630693398),(1366,1040455772629418119),(1368,1121523315976634537),(1369,133604756594787),(1370,1121523315976364201),(1371,1135043461848514770),(1372,1679897642228318274),(1373,297140974715023048831985532980),(1374,560806112307312162509999885396297713729597),(1375,544992735825428536),(1376,113813010890785),(1377,207261968826400),(1378,113812742455329),(1379,127008291610831),(1380,132506989699121),(1381,708164270802527116120000036890),(1382,72544183036799307769167946),(1383,67962582286409492337299852447543574538),(1384,123617277192007761833295906),(1385,13892698187),(1386,1630433372470599754),(1387,51680804995104),(1388,75264524642054433703165984),(1389,119861130453143),(1391,123616539322239865447612450),(1393,12507189738243388162054),(1394,98967724851368),(1395,134156727500883),(1396,134156726722611),(1397,17780452892579304667063722362439794722),(1398,136905372786909),(1399,139102986526908),(1400,344177557166203381993865101318),(1401,129757942759536),(1402,896368328807712184897381187659),(1403,129208120172751),(1404,1094498968963268755),(1405,846822018605690297845050703959),(1406,563013731404709948),(1408,51681073496096),(1409,14020610960294868123708),(1410,114852565067372739238002739),(1411,1094503917571137710),(1412,1666466560019808338),(1413,277331515939669829995897307180),(1414,2271889873848535090615370251567138),(1415,6937391252185562137352696987500616),(1416,7018246099649587539592222725595169),(1417,423370804324204573),(1418,20771479616325677961960456857401491490),(1420,1089992070801309903),(1421,2068998919981883390543564107759622),(1422,120960977616923),(1423,10552235715936553009183),(1424,118761685434451),(1425,136903694680181),(1426,1139545411738632373),(1427,1139547061408858332),(1428,66497856865312223794495628),(1429,968389378673074311),(1430,819750800968704143),(1431,129758144512221),(1432,16980516969),(1433,1058466873409249419),(1434,1139543761330290895),(1435,901329760961728956335557001259),(1437,9335151512113102282978),(1438,76473524293739633609252955),(1439,3468402265405585227805),(1440,76473561187196439578247256),(1441,282280555275775397087674908690),(1442,522480785271013458),(1443,1139547061006073971),(1444,931039717331005828323848421448),(1445,1058472920723677391),(1446,1139547061408899291),(1447,37782400265222567294795808),(1448,972895731106177177),(1449,139104060145821),(1450,9335115446477208117275),(1451,1666456664415027250),(1453,1094504467595583690),(1454,13893156879),(1455,175925887434777),(1458,1139547061408899292),(1459,1139547061341618291),(1462,9335110942878587396187),(1463,1089990971088363718),(1465,1783487032405606444),(1466,972895727683575891),(1467,9298276039463637147858),(1468,1139547611231641815),(1470,9335146996417504665774),(1472,931043344219167655751412547668),(1474,916177787583101432530488442964),(1475,1094503916765896878),(1476,132506923581659),(1478,72846377854950238275879057),(1479,914318695018381448),(1482,1094504467595583709),(1483,1040450275608019079),(1485,226503153811488),(1486,968369587665166474),(1487,63475173277808086433841299),(1488,1089992070801309898),(1489,11806479223655571611689),(1490,563001634427633696),(1491,132506721919145),(1495,114852565094394337404878905),(1496,517282369375258677201055587897399556145186),(1497,118761684885527),(1498,111833755868118619438080050),(1499,120960977158219),(1500,1139547611231781083),(1501,16175161520),(1502,66499000730108219589451930),(1504,1139547611097555175),(1506,129207784677578),(1507,262473513392650549699564290058),(1508,75264524642054433703157792),(1509,8560329705972183711912),(1510,139104597450972),(1512,1139540462862180509),(1513,136905372819687),(1514,136905573728345),(1515,136905572950073),(1516,1139539913106366621),(1517,103367400751573946060759059),(1518,797232803033186448),(1519,1585318752055656479),(1521,1139539913106604205),(1522,1441220604195176480),(1523,990912328638898323),(1524,1121523865061089449),(1525,1441220604195110944),(1526,9335174030111171870889),(1527,139104396075113),(1528,9298262528115334783206),(1529,1085497814405202088),(1531,15906595026),(1533,1139514621251879069),(1535,276899940508884174517193856664947793233092460054904838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b32160c3bd0581 0x190c34a81cd15ea 0x17b41fb85ab12ba 0x234c53487230de2) (w 0x200416088070a82 0x200c27586c11532 0x15f406b87fd0ff6 0x19c440785c31012)) (q (w 0xd7453942c18086 0x174c1fd874514fe 0x1ff448888d30e32 0x2024402850501ae) (w 0x16542cf8a888d2b 0x200420a8b8709ba 0x10c338880f0d2a 0x8ac2b646958582))) (q (q (w 0x7bc58a81c30be6 0x13441fb84ef0d96 0x1c8c4fa85950ba6 0x167c2d686ff0e32) (w 0x234c49c83ff0802 0x1fec40187371512 0x202440285050f8e 0x1adc57d83e28d83)) (q (w 0x1ff440083bd11fa 0x184253fc57d01ae 0x15b42e9822b03e6 0x1bfc38c83f70d1a) (w 0x234c53985ad0b56 0x29fc40385411512 0x141434a87ff0d82 0x200c40782c1100a)))) (q (q (q (w 0x202402187c70ff6 0x136c47842c18ce2 0x23f45198a1e8d2b 0x1bbc06b87fd070e) (w 0x1b0606b87fd070e 0x1bbe06b8b070ff9 0xf8c1f38aa31225 0x159429283a30756)) (q (w 0x190c38881cd1702 0xfdc3a2895d0d12 0x1c6435b86f107f6 0x234c47e8a690802) (w 0x200c37788070e6e 0x20242be87c70ff6 0x35c3fe84eb0bca 0x12b45f344018ffe))) (q (q (w 0x106c3d5818f0f16 0x1d1452782d700fa 0x200446c84cf07f6 0x35c3fe86c10802) (w 0x10c16086711012 0x133c51b8a9a8583 0x2024402850511b2 0x2a245598a7c8803)) (q (w 0x19c416084008d83 0x10061ff8a248583 0x150453988d31579 0x1fec4018b07100e) (w 0x116c22f88090afa 0x1164407831d0ffe 0x2aea338c0d70ffa 0x17cc2f682af0856))))) (q (q (q (q (w 0xf9a46cc3f70e6f 0xb5c4bb89138782 0xfec46387451467 0x1ff43ff80fb0832) (w 0x1164404804301ae 0x28944004a7d8582 0xf8c1d183bd14ff 0x135c2768375086e)) (q (w 0x1cdc36585650dba 0x117c29087fb1006 0x24e439189f508b6 0x2014404857d11a6) (w 0x19c453e80d70ffa 0x19c602182c1101e 0x1504469872311b1 0x200c4078671100e))) (q (q (w 0x2024021857d0ff6 0xc743fe46718582 0x2366160845901ae 0xb3416580e503ad) (w 0x1a34308864d0546 0x133412e83650d96 0x19dc37f86650ada 0x200c46989391492)) (q (w 0x140c16d87c70ff6 0x1fdc22d845f0bb6 0xbe4572822305ee 0x284c2ef84630ed2) (w 0x13ac46c87ff08b2 0x19c42da82c11012 0x16d4502880d0086 0x1164021880d0ce2)))) (q (q (q (w 0xc7438046718582 0x35c3fe84590b86 0x19c42308a7c91b3 0x5ec54a4a498582) (w 0x13c41c1801d0032 0xdcc0e1869103da 0x133411585ad0d96 0x185c4fa856d0bda)) (q (w 0x24e453986ff0e46 0x201c2a088d311fa 0x1fec401880f1492 0x119c230846b0f8e) (w 0x2364402850501ae 0x292633888090582 0x13c40bd81d300dd 0xdd43d587f7006a))) (q (q (w 0x2d4406680f7173a 0x1202539c451089a 0x29cc1ff841914be 0xfec3a2868d0c42) (w 0x14143fd8803099a 0x20242358467100a 0x27d447e8a8d0c2e 0x1c0423787691272)) (q (w 0x35c3fe84590b86 0x29245be880111b2 0x116433885c30e02 0x15c2160c0430582) (w 0x144c47784cd8792 0x3ec22283e28c43 0x29443fb46718766 0xf9c5408a9500c6)))))) (q (q (q (q (q (w 0x15c429f83c90be6 0x1b5c36788f712b6 0x1ffc06b87fd099e 0x23661608513146a) (w 0x23642b883c91581 0x144c40780d70ffa 0x175409848d98582 0xe4c1e48aa50ae2)) (q (w 0x35c3fe84c109ba 0xb0402188d9146a 0x19ac2c78a8a91b3 0x1c9a51ac5130d5e) (w 0x106418f8539118e 0x1064228431f81f6 0x1d416b871b0e4f 0x1c6c39389769493))) (q (q (w 0x1d1452483e7076a 0x287c463871b8342 0x236406b87fd0086 0x130428982d494bf) (w 0x2fca16ac0d70ffa 0x15c42bc85b70406 0x29ce28986af0bc6 0x2f7c54a87310261)) (q (w 0x234c3668723154a 0x1ff416a8a7309ba 0x236452f880f01ae 0xc7a46cc2c10086) (w 0x106446389770782 0x105453f431f81f6 0x13b4228852307fe 0xf8c1f383750bd2)))) (q (q (q (w 0x26c2128b428a47 0xed440089770902 0x140c29183a30762 0xe6c39b853f0ae2) (w 0x10d42be87fb1006 0x185c4698723118e 0x24e44fa88fd151a 0xc7c4038a35100a)) (q (w 0x35c3fe880d08b2 0x1ff422c88c70e36 0x183a291c80f01ae 0x2a543fb812903a6) (w 0x4c42cf85f11502 0x102421b850309e2 0xf2424084850ae2 0xe4c34688010746))) (q (q (w 0x1f1c3fd8803154a 0x20143ff845b08be 0x24e43918a8d13ea 0x29cc26e88d311fa) (w 0x1164291880f05aa 0x236406b87fd101a 0xb56160880d0086 0x10de2da84591681)) (q (w 0x177c50988d1143d 0x17da291c4370b6a 0x156457285770472 0x13742cb82b10e37) (w 0x1abc50985df063e 0xbe438d42b18b6a 0xac43ff84630ed2 0x10dc2ef8a130a46))))) (q (q (q (q (w 0x10c40682d50b6a 0xac606b87fd0582 0x1d143678197099d 0x20416b89670f56) (w 0x290c1ff84190902 0xed41d88b9d1002 0xe1c47783e90746 0x2c44400419788b2)) (q (w 0x287c222841512ce 0x65c26e8ab714d2 0x1ff4021867108ee 0x116415885c301ae) (w 0xb5607188ba832f 0x65c15885c308e5 0x6c06c8af0832f 0x2f416582cd12ee))) (q (q (w 0x165c2ca87f704e6 0x17cc2cf85c91502 0x147429f861b0bda 0x170c3e387fb1006) (w 0x29a44ad89390cca 0x133c2358467118e 0xc7c46986cd09ba 0xc7e06b87fd063a)) (q (w 0x10de28e83c907cd 0xc7c0d087451492 0x35c3fe831d0b86 0xacc14a431d901e) (w 0x148e3098a3e863f 0x167c2ca84f50999 0x6641f38a950a46 0xd8a266c80f0d16)))) (q (q (q (w 0x174c54a850313d2 0x19fc38c89b90332 0xffc21e86b912a2 0x28dc5628375099a) (w 0x1ffc06b87fd143e 0x133640785c30e02 0x13341c983c90a39 0xc742e180d70ffa)) (q (w 0xac41608043032e 0x2b2c2ac8b54832f 0x105420c88010102 0x1b5c47b85e908ae) (w 0xf8c02786b3099e 0xc7606b87fd07d2 0xc74266c3870fd9 0xc762e180d70ffa))) (q (q (w 0x1c042ac8a2d1681 0x133c36888c30b86 0xc762e1831d0e02 0xb5c20c80ed08ad) (w 0x2e32266c4cd07d2 0x15c42bb851d0b72 0x133438085591682 0x67c0d087690e8a)) (q (w 0x35c3fe85c3063a 0x13362a68576863b 0xb04158831d032d 0x9cc2cb40438086) (w 0x115c1f0848c832f 0xb060318a4e8563 0x18c0bc81191275 0x125c47e8617149e))))))) (q (q (q (q (q (q (w 0x203c021849b1002 0x14aa18ec0d70ffa 0x4ec49d4523841e 0x12943c5831d0f56) (w 0x200406b87fd092e 0xc76021880f0936 0x13fa2f4c41b17cd 0x16cc1f246138716)) (q (w 0x2dc33543e5920a 0x1ffa30dc38708aa 0x19c606b87fd15ee 0x8045fd8aef11dd) (w 0x19c4270850109f6 0xc74400849d0f16 0x1ff41c38043092e 0x13fa338c7ff01ae))) (q (q (w 0x2cc521468b83f6 0xb5c4cb46b38176 0x6a40b346cf9466 0x5e43b486e1018a) (w 0x18c03e87ab07ca 0x125c36788f507cb 0x10c24e878b063a 0x23f430b80d70ffa)) (q (w 0x1b8640483fb0e8a 0x1594277801f09d9 0x298c23d852517fe 0x20142f284d312aa) (w 0x1c1c37888fd151a 0x1c4c49c89f514d2 0x200c40483f70d96 0x11ee02184990ff6)))) (q (q (q (w 0x5e4380c06311e9 0x1b8409b81190f56 0x1d1423d88070d9e 0x202447e861707f6) (w 0x10c24e878b063a 0x11ee06b87fd0ffe 0x14cc29a83c1043d 0x1b862a68b6d14de)) (q (w 0x1bec206801f0c1d 0x245410784ef09da 0x8a43fc85030a96 0x14942958a6f0ae2) (w 0x1fec1f183a30ab2 0x158c40085e50f8e 0x13b238dc80709a6 0x27d438d83751662))) (q (q (w 0x24e454686f10e0e 0x201c26988fd14d2 0x201426f847b0dc2 0xc74400880b0ce2) (w 0x11ee06b87fd0086 0x11ec338c4c70085 0x35c0e087fc88f7 0x1f41bf83e48383)) (q (w 0x2c3a16bc06305ae 0xd9a1bfc95d0c8a 0x1b8c0e043e58646 0x2004405847b080e) (w 0x1adc1fb837e8383 0x1fec401880911fa 0x28640f2437f81ae 0x15c40fd823b15ca))))) (q (q (q (q (w 0x13ec27e838b0af2 0x125c5b246e38a26 0x1264275837f0dc6 0x101c0e084e10086) (w 0xc7423d880b1002 0x183a1bfc0d70ffa 0x28c3468bff0756 0x10f42c6801d06f2)) (q (w 0x2a343788707087e 0x134c47e8a690d6e 0x704403837f100a 0xc743e387fb1006) (w 0x11ec20380430932 0x178a0e0c8011016 0x7021bfc51705f6 0x2b1c0e0c043098e))) (q (q (w 0xd6223dc0d70ffa 0x51c3d546e385b2 0x18c08c8acb02f2 0x1f1e0fd81e48e37) (w 0x70418e847b1669 0x2bca23dc0d70ffa 0xdd427685030aca 0x1c6c29283e90a7e)) (q (w 0x24e430b86f113ea 0x201c26988fd14d2 0x122c24788eb0746 0x35c3fe8043092e) (w 0x202c23d88050382 0x1af61de86bc8acb 0x1bc43838a79139d 0x1af440384d314d2)))) (q (q (q (w 0x70418e8043092e 0x201426f80d70ffa 0x7062b2880b08f6 0x163c4e9447b8dde) (w 0x1d141fd88090dc2 0x125c07d84190d9e 0x16d4360880c81f7 0xf9c1f48a1706ea)) (q (w 0x20241fd874505ae 0x70424b80d70ffa 0x10c24e878b063a 0x1ff407d84c08acb) (w 0xc740e0804301ae 0x17ea07dc80108f6 0x149429f856907ca 0x190c1f381cd0746))) (q (q (w 0xfdc3a2895d05ae 0x185c33b86f107f6 0x202447e88d314d2 0x35c3fe87fb1006) (w 0xc740e0857d092e 0x10c24e878b0932 0x3ec2758b3d100e 0x200418e81c10086)) (q (w 0x10641c48a7081f7 0xf9c1ba843d0ffe 0xffc3a282d707d2 0x125c404856507f6) (w 0xc740e0849d0f16 0x73606b87fd0086 0x7342ac89630a39 0x3ec47e86170d6e)))))) (q (q (q (q (q (w 0x10c18e81c1092e 0xda207dc6711002 0x230c33b85d30ad6 0x122a0e0c93911a6) (w 0x125c1d8893d14f2 0x1ff407d831d0086 0x10e02184cb01ae 0x10f206bc407087d)) (q (w 0xefc4bb40fb880e 0x13b44d88524839b 0xc762d0894285af 0xc421f2c8d31249) (w 0x16ec2ef447b9266 0x163e30c83108acb 0x15642b885d50be9 0x16b42d58b148ce3))) (q (q (w 0x1b0609084828d7b 0xae01580b70371 0x1e32367c3f31029 0x126c24e88270686) (w 0x1bbe1fd87468dc3 0x205238dc49b169d 0x2dd4241474587e2 0x8b421682a88f17)) (q (w 0xaa60ae815b03e6 0x208209bc1370f99 0x1294514442d87e2 0x200e1f987468ff3) (w 0x105c22b83e10929 0x2016178882487c3 0x1d1a403c0f30ed5 0x11bc40346cf8d9e)))) (q (q (q (w 0x14f2403c82512b2 0x24fc487480989b6 0xe2424483ea901f 0x1d14410448993f2) (w 0x4de09c813691a3 0x183a46cc92917d5 0xd9248ac123024e 0x17c2492c2ed0666)) (q (w 0x24a619983650556 0x24ce19589b717d5 0x24ee09281290c19 0x22fa49fc49d167d) (w 0x2c3e649558766 0x1fc37749b1801a 0x92c3e346ef8fee 0x9342bb424b804e))) (q (q (w 0x26c600389b08f8f 0x1eb24dbc03d0d35 0x2ec24549b986ae 0xa342cd49cf8922) (w 0x285e1a285f88b37 0xc7250cc1d909f9 0x2241f44a298656 0x133c4988480945b)) (q (w 0x28ce55c8b809263 0x5b251ac8f30f99 0x7a2056c169015a 0x1d43e641e98402) (w 0x242c57c407b80f6 0x16dc2cb4a378f9a 0x2cc51a4a3f8516 0x47425f8178946b))))) (q (q (q (q (w 0x297e24589089493 0x29be4e688bf13bd 0x23e2538c4951211 0x12a424748f98712) (w 0x27341d88a6e94e7 0x294c4e64a6f9212 0x1f1c3df4a539212 0xf34537873f07f6)) (q (w 0x29bc52f83e70116 0x27344bc8a530712 0x27344798a708117 0x273448483b10116) (w 0x1f1e13e85888117 0x297e4fe8bf11409 0xed41f3808313bd 0x22c20b838912fe))) (q (q (w 0x294c4e689791212 0x24262cf85e08117 0x115234cc63f0d31 0x15da015c44d0056) (w 0x12e4045497984ca 0x25fe17189dc8117 0xa524e6c0b50379 0x27762ce8595056e)) (q (w 0x115a4efc5450bdd 0x10542ce4a538722 0x165415b859c94df 0xa542ce4a71882a) (w 0x22a538c41514e2 0x8040f24a7986ae 0x200227dc4fb0a02 0x31408a4a7d94f2)))) (q (q (q (w 0x29f62598a7c94ff 0x298629e8a610a65 0x2a0625b8a790ff9 0x2a263b980f90ecd) (w 0x22a54ac3870a01 0x61c04540818102 0x2060408a809533 0x2040a383e109b1)) (q (w 0x2a640458a8114fa 0x11c406581148103 0xb8c17287670dfa 0x6744ea40cb85b6) (w 0x71453886d90196 0x1f343e886e9037e 0x32c24487fc8197 0xd441aa84b714f2))) (q (q (w 0x6240a4813b0232 0x32e045808114fa 0x1ffa1f0c37509e5 0x32e25a8a790196) (w 0x248c4e180810e51 0x12d453e89c30c06 0x25da244c0cb0102 0x12243fe80fd0c06)) (q (w 0x29f453c808b0196 0x27ea065c081096e 0x32c0a38189016e 0x20653e808b0102) (w 0x22a065c38709f5 0x17da0bfc08102fe 0x162a244c5f9079a 0x15fc1c144b784fa)))))))) (q (q (q (q (q (q (q (w 0x1c1c2c544d986d6 0x180e13e82ca8aff 0x27ec1f384170399 0x29e425989971002) (w 0x11141f4417f82fe 0xdc427189a6839b 0x5fe0bf8a808ecf 0x200622b80290721)) (q (w 0x9e01380290a01 0x5fa4bbc7070b19 0x206040808b0302 0x2060408a791281) (w 0xc32045c51309f9 0x56a0bfc275065a 0x1622060c11f0182 0xc5c14a411f89a6))) (q (q (w 0x17dc1e382b30a76 0x165405e85530bea 0x14f20c0c5b50b2e 0x24d2196c5350792) (w 0x20dc3df88a500d2 0x24ca29dc85d0eb2 0x25063a6886304be 0x270e41583f50e91)) (q (w 0x784280838d08e9 0xa540e581bb043e 0xe3a4eac0bd0632 0x86c50a84fb088a) (w 0x1c843a34a798006 0x25041fa873f0e9e 0x4440c5853b1386 0x82c22c827313aa)))) (q (q (q (w 0xb41ba82b50e5e 0x24c549838d02aa 0x46401382450046 0x78428087430922) (w 0x72c10f83570376 0x29e405e8319052a 0xf241e8854f0a36 0xc6414a81c9079a)) (q (w 0x146a15ac0bd065a 0x91412785770a02 0xeec098821f088a 0x177415a8533076e) (w 0xa5439781c90396 0x2f40c0832d0632 0x10a0c0c5970b2a 0x38c21f42b592de))) (q (q (w 0x14ee03080988633 0x22424a0c3f10f65 0x46c3cf496f87e2 0x1efa4e1c8370f7e) (w 0x38c51349d59282 0x29e60408042944f 0x177c3978a7d869e 0x165c2ca80bd0302)) (q (w 0x2f1424881308303 0x17fa397c05500a2 0x1b624f3c32b13ce 0x1f42540c00b000e) (w 0x208254cc00b000e 0xfcc3a44a9b8aee 0x2a660068a989547 0x19d2557c3f11055))))) (q (q (q (q (w 0x2ace00680070016 0x1402465c8cb0ba1 0x136c27e4ab989b6 0x1d241f9882a957b) (w 0x2b162ad89789583 0x2b2e10a85550a69 0x1cf24e4c3f31391 0x1e92566c79f07f6)) (q (w 0x1d2256ec49b093a 0x21ea570c83707f6 0x2bc642a8aef87e2 0x2bce43f846f0ee9) (w 0x15ca57ac49d0f1d 0x10645294af78a9a 0x2bee1f8875895f3 0x208257fc3f30ea1))) (q (q (w 0xfc43b84b078af2 0x2c5e1f9875c9623 0x2b743cb84a51101 0x2cc61f9885495bb) (w 0x17da4f6c9ed10bd 0xdf440a4b398b6a 0x2cfe269881c967b 0x2b9a5a0c3fb0e75)) (q (w 0xfcc3a74ae78b3e 0x2d565988750969f 0x27264e48afb0e99 0x1fa257dc2371565) (w 0x17bc11581f3054e 0x50c24842a78ada 0x2d66282856c8fd3 0x2d86136826f1565)))) (q (q (q (w 0x274a5b1c6450c11 0x15ca592c54d164a 0xcf42fb4b658a26 0x1c242c6433d8b76) (w 0x179c1e6833c96d3 0x2dae28c8ba6867b 0x257a1bbc3770b11 0x9a42bc4b6d8a32)) (q (w 0x2dd65d385e296e3 0xcf619e8b6d1565 0x1eec13e897d06ed 0x7f417a84fd0f5a) (w 0x14645f685e309c2 0x1ebc2da87c10b3e 0x7f65098081067a 0x30c1cd84631685))) (q (q (w 0x3040ad84cf04fa 0x18bc369830f0d82 0x19e433e88db125e 0xca409083650cee) (w 0x12a425787b70f0a 0x2040cf85f9092e 0xbe417987630f5a 0x1ee43d882db0572)) (q (w 0x2acc2dd85df0b76 0x30619e87af03fa 0x24fa061c5d51799 0x1edc3c28559135e) (w 0x20406184a9095e 0x30422c833d0f5e 0x16ec2fa40c192be 0x7f61d284848187)))))) (q (q (q (q (q (w 0xe4217ac145091d 0xcf62118b6f000a 0x1eda1bbc0810e35 0x24530462f8936) (w 0x2acc0ed81d9052a 0x16542ce85b7043a 0x1cbc33a41db89b6 0x1eaa38dc0bd0b26)) (q (w 0x165c2db8ab303b2 0x136c19681db0e36 0x1cbe1d98b5b0aae 0x1c6e2ca871b0b2d) (w 0x1c6c2ea872f09f9 0x1c6e1c5838709b6 0x136c2db8ab11565 0x19d426d8a148e5f))) (q (q (w 0x1c6c3978597017a 0x2a7238dc38b09b6 0x136c196871b046e 0x1cbe28b84fc8e37) (w 0x2d6c2ab81db1566 0x16542db832d0766 0x155e1c584db0e36 0x120c22e846506bd)) (q (w 0x2544497843d0902 0x1e1424f85ed0e46 0x2ec3db892b02d6 0x1ed43dc87b10836) (w 0x285433a435f87fe 0x170415f835e88bb 0x106c05881310b3e 0x154c3e28ab708ba)))) (q (q (q (w 0x2d6c29f83cd07a2 0xf5426d85210766 0x147c5e5435f8f86 0xd7a22ec1c7042a) (w 0xdd41c3838b0aae 0x14543df894106bf 0x2acc10f81d909fa 0x2ada232c05509b6)) (q (w 0x8d45ca849f8bf6 0x136c05e828d08ca 0x8e455944658a5e 0x155e28a85fb0aee) (w 0x147c0e38353043d 0x4c42dc82950aae 0x14bc5ca8743156e 0x119433a838d0e4a))) (q (q (w 0xedc26d835f00aa 0x2e543a1849e88cb 0x136c2328317076e 0x107a18bc0550a5e) (w 0x19d2232c38f000a 0x119224fc38d0832 0x167424f8465876e 0xd7c26d8055062e)) (q (w 0x106c1e18674862f 0x136c18b832c8aaf 0x17b61f887be862f 0x2d6c1af87b30a9e) (w 0x15e43df4317862e 0xfd6049873f07ea 0xcb45ad851715f5 0x136c24f84650e4a))))) (q (q (q (q (w 0x1c6e18b85b706be 0x145c27e802f03b5 0x136c5ad82371566 0x79c4ea41db862e) (w 0xd7c19681db0792 0x1c6c26d83170b6e 0x165c144818083b7 0x29823a1c4db0e37)) (q (w 0x2f414a835308ca 0x119626d85950b2e 0x1d0c232828f0301 0x76c2ca8597093e) (w 0x76e18b835f09b6 0x2ad455982190659 0x136c18b81db0512 0xa5410e832c851f))) (q (q (w 0x2400184db0b6e 0x604147831703b6 0x87618b84db051e 0x2acc0fd81ff07e9) (w 0xa3e3d98237008e 0xa3a1fac4db0659 0x1545ad89c106be 0x864559851709fa)) (q (w 0x165c2db81db07ea 0x76e26d8317043a 0x16dc10ec54f0a3d 0x13ec55982890b2e) (w 0x15410d821916b6 0x136c28082010006 0x19d2001c1db1192 0x165c10f80bd03c2)))) (q (q (q (w 0xa262db8a3f0b2a 0xa2c33a81e1043d 0xa2e2ca8597017a 0x8dc55982890439) (w 0x232426d85010402 0x87a10ec00303b6 0x12020efc1df069a 0xb942e7428f8936)) (q (w 0x24ac14786bf1186 0x19d42ab84190f6e 0x77c3d687ab03c2 0x16e455b87c507fe) (w 0xa2414587c30b3e 0x140c26d85010396 0xe8c00181db1192 0x1eaa001c21d16b6))) (q (q (w 0x8040018ab3042a 0x76c46484db0a02 0x76e38a850e8007 0xe26d80030659) (w 0x17f20efc05302ad 0x2b5a100c4af068e 0x1cd210ec19f05c6 0x1e02144c4d311ca)) (q (w 0x1dca145c46108c6 0x11bc3b1428f88de 0x164c05e829a862f 0xa3c438429b856e) (w 0xfc43be428b8516 0xd7e34c83ae851f 0x1f02231c0f70f69 0x14642bc44658006))))))) (q (q (q (q (q (q (w 0x147e1f88b06893f 0x155e0cc81a10e7d 0x1f3235fc5530bf5 0x2b6a075c0eb01de) (w 0x3c407540ef888e 0x3c625f89ba81d7 0xc623a1c00d0f51 0x12ec06b43198986)) (q (w 0x1ea625e8a3881af 0x2412361c4c50d85 0x130c5ed47ab897e 0x24162618a5091cb) (w 0x1d9a49fc4b911f9 0xdbc5a14767836e 0x257e2748aba92a3 0x2c520eac4bd03a9))) (q (q (w 0x139c35e49af89ce 0x1fc627287f08d7b 0x1ce24ddc4c3159d 0x12d452c44c5898a) (w 0x3ee25d80fa896b 0x22da25dc4bd1445 0x187c03747398652 0x17042cb461f8c0e)) (q (w 0x288e0128b2a8b83 0x22fa51cc26b0af1 0x125c2474a3f877a 0x296626984ee94a3) (w 0xbe01784f903d1 0x218c54ec3f30ebd 0x2ad636f84d69563 0x2aee44b85051155)))) (q (q (q (w 0x14d42998055043d 0x2b6e15f85dc959f 0x1c005800d0df9 0x2c1e1c7850095f7) (w 0x15c258ac3a50a55 0xef45494b2b87a2 0x118e23187629687 0x1cca5b6c4070b0d)) (q (w 0x340df45bd8b7a 0x6e25bdc0070016 0x89c5414b7d801a 0x19ce320867296ff) (w 0xf9a5c0c5a11049 0x14142e74247848e 0x2e1e20a85949707 0x1242547c415151d))) (q (q (w 0x1cc42ef4b8b828a 0x2e360c2868c8e63 0x29425c8c7070b11 0x1c144764a5187fe) (w 0x2e4e53a88ec8e0b 0x2b9e2418ae70be1 0x23f44698a8d0e46 0x2e7628a85789733)) (q (w 0x1ef25d3c37d0f65 0xb32001c7c10006 0x1544f94ba984fa 0xd5c3b44bab80a2) (w 0x10d407e8a888ed3 0x2c00387169513 0x1c0dd4bad801a 0x1c3ea4bbf801a))))) (q (q (q (q (w 0x1e5a5e1c00d0016 0x5e43d58bcb8236 0x2f6e2da85dc979f 0x17da5e5c12b1795) (w 0x34c3b945d78bae 0x11bc50f4bdf81c6 0x1e125f0c0810eda 0x205a5f3c1210256)) (q (w 0x3565ef876b01aa 0x1b525efc00b001d 0x2fc6005800d000e 0x27ea540c00d1501) (w 0x38c1674bf3882a 0xb8c0c8836497eb 0xc3c01f808497f3 0xaac0e14bfb861a))) (q (q (w 0x6ea5fec4e903de 0x12da5ffc0ed01ea 0x12b42fc44b7880e 0x300643988650f2a) (w 0xa525eac59f17a9 0xb9456b4c038012 0xbe417d8bc295af 0x205c06a8a56980b)) (q (w 0x90411d809494af 0x301e24b81688483 0x1b2a604c67f17d5 0xbc45af4c0b8942) (w 0x2b461998ad0981b 0x29b2607c1850e29 0x257a608c8d30e46 0x17bc1b284a10556)))) (q (q (q (w 0x1a32609c54113e2 0x10ac4af4c158942 0x61460a8a77143e 0x1c8c1fb8c130666) (w 0x304e2a088d30cee 0x303e1558c0f0b5d 0x2ab20cbc59f032d 0x255c1b24aad83c2)) (q (w 0x306600d81d6982f 0x17ba60dc0a3050d 0x26fa60ec56d0b8e 0x28fc3a74c1f80c6) (w 0x21941f883fb10a6 0x16ac1cb8b8c9843 0x2aa42e785d30b5a 0x1cd449c88e31186))) (q (q (w 0x19240eb4c238a0a 0x17a43ca4c258c12 0x125c24d84a510ca 0x30a63798526984f) (w 0x248a615c3bd139d 0x2a4e24881431526 0x2c2a5a7c26b169d 0x17cc212839b045e)) (q (w 0x1b4c3918483099e 0xc4433788db151a 0xcac24d812b1266 0x1042616c1990972) (w 0x120c2678c2f884a 0x30b449981850d5a 0x2a3425c81990936 0x4ac188866f0da6)))))) (q (q (q (q (q (w 0x49c30049338656 0x61455a8c22985b 0x144c2ee480f901e 0x15dc407886c956b) (w 0x219c420887112ae 0x203e434829f0fae 0x203c2ee85770a35 0x279a0e4c1c90972)) (q (w 0xcac580451b8972 0x722407c1990972 0x15f440782db048a 0x21ac2cb84db0a5a) (w 0x24cc610886c8393 0x146c2ee827b0a32 0x203c16d895705ba 0x219c42081c90fb2))) (q (q (w 0x85410588170fae 0x5ea0e4c57d10d6 0x245406f82cf002e 0x18cc33088db0622) (w 0x266c2358677182a 0x21c44ab894306ca 0x205c3eb88671082 0x146e0cc84b90656)) (q (w 0x136c296c1d90e5d 0x126c0958b988e5f 0x269a499c4b90656 0x5ec117812700da) (w 0x9ec16385ef0622 0x2e9430b87230c32 0x24fc46985ff13ce 0x1f5c433884110a6)))) (q (q (q (w 0xb740cc84b90656 0x250c12889be9287 0x82c407893310ca 0x16dc3ec81eb10d6) (w 0x205c0e4859f0a36 0x72643582150416 0x279a0f5c63f16e5 0x12e40e4886f04fa)) (q (w 0x7263da820b102e 0x203e2a08c290e69 0x1cd437989950a4d 0x24ce268820b048a) (w 0x21b22c7c58f0bfd 0x1344105880f1266 0x263402a89229267 0x24ac20d825107ce))) (q (q (w 0x148426e893302aa 0x20b40e485970b32 0x17bc4ca886c9267 0x2e9439182551826) (w 0x1f5c433884111a6 0x250e0cc84b90656 0x15f4105851b0b86 0x1ed40e489330b3e)) (q (w 0x66458041c9905a 0x2044f3451b8972 0x9f4416820b1267 0x20b440b81c910de) (w 0x125c6138a928393 0x1ed24c6c49b10ca 0x255c549c32b0a36 0x153c1d9853896e7))))) (q (q (q (q (w 0x14e41db88649847 0x11642a781991222 0x1f642a88978984f 0x177c2f185b70a32) (w 0x1ed454982db184e 0x6644888c2092f3 0xb145fd4c2188b2 0x18fc268865109de)) (q (w 0x17bc29f85470a6a 0x1cd4391861911c6 0xb8419588d30bfe 0x13040aa4c2785ba) (w 0x178c2cf8503184e 0x2a4c16d8c210bbe 0x219c434897910da 0xfd443587b50fae))) (q (q (w 0xfd6435881716e6 0x13062a783b70a71 0x89431f865117f5 0x279c0cc8619174a) (w 0x1f5c43380810bfe 0xb8416e86518656 0x21bc13e87b51526 0x79a1fac3f5102e)) (q (w 0x167c4a149798a7e 0x137454982e50b2e 0x1ed42be8521102e 0x26341e481e69287) (w 0x66456c84a50f2a 0x144c5a78578931b 0x2b641f8886c95b3 0x128438a85ae95b3)))) (q (q (q (w 0x150460881850bde 0x2b64429898d10da 0x219c4698ba50e46 0x2042be832b0fae) (w 0x255c16e82e50332 0x1ed440b89431526 0x1aa4207494387ea 0x16242c686410b4e)) (q (w 0x1c1c10681230256 0xcac53489e7150a 0x19dc0b883648b4f 0x26364698a850d02) (w 0x37c1688017130d 0x83c10681230ece 0x2a142d381990cd2 0x219c04085ff13ce))) (q (q (w 0x169e13e832b0fae 0x21bc54982e105ba 0x205c0e483f51286 0x2a120e4c7b5105a) (w 0x1ed4432892b0256 0x107e20f859c87eb 0x2b9a0e4c3570391 0x27ba4a1c95b12ce)) (q (w 0x2042ff4ad9827e 0xd9c5a7c67f15cf 0x2fee06f860096e7 0x180406f8067130d) (w 0x96c12b82dd0c12 0x30461958ba50a36 0x73c610c20b04a5 0x195c6098260984f))))))))) (q (q (q (q (q (q (q (q (w 0x49c328863f1822 0xb9417082dd0246 0x279c28d8a85044a 0x1f5c4338841174a) (w 0x12e42be832b102e 0x20b43da81c904e6 0x1942130c7b50332 0x2a4c17082dd0b4e)) (q (w 0x205c3da826110de 0xd5c41681c904e6 0x541cd86828393 0x17c401b8433013a) (w 0x56c0bc8177099e 0x185c369872302ba 0xc3c33788db0c62 0x12e4198811b094a))) (q (q (w 0xd141a387d8813b 0x98628a8af682b7 0x21cc0ad8269133d 0x169e2cf89a88867) (w 0x18fe134826713ad 0x19462da89570a35 0x1e5419481c910e6 0x16d460b4657905a)) (q (w 0x2042ff85f90cfe 0x144c26684dc933f 0xb6c4ab8bdb12c2 0x99c219874e9353) (w 0x21c2219c87302b6 0x17e42cf85b51356 0x22ec43284ad0866 0x19dc33d86331186)))) (q (q (q (w 0x954171887306d2 0x21c414588d68867 0xa2e040859f0b6a 0x21924d5c0631841) (w 0x275e08c812b0922 0xc8c4f3c0811601 0x145c2a984dc9527 0x25845ed896315ef)) (q (w 0x56c54982db12ae 0x7dc4704a93895e 0x1c6423584670b9e 0x210456b88d311ae) (w 0xc9c04087d710ce 0x21c44ab899f064a 0x205c2fc859f0b6a 0xffc3288598933f))) (q (q (w 0x4ac4958a3d0906 0x267a328c7b510ca 0x21cc4168a93095e 0x10cc3da492b8392) (w 0xa2c2fc4433902e 0x1e541948b728517 0x24ac12a899f905a 0x304624e86c09527)) (q (w 0x26a604089a91601 0xfc41e488bf10a5 0x26a4436825f0e9e 0x1e5419485f5133e) (w 0x195c41681c910e6 0x195e3da892b1526 0x125c19484a90ca1 0x1e540e488730cae))))) (q (q (q (q (w 0x16c2328c82d1256 0x192430446578852 0x37c01d86008e9f 0x22ec3d58a8701b2) (w 0x18fc3ec492b8256 0x30042dd85fb0476 0xda417086091256 0x2b5c30b867f10e2)) (q (w 0x2104040893f0bfe 0x9f443987d710ce 0x9540ac881710de 0x18fe19283270646) (w 0x20412a88b70f6a 0x2a141e489d68fb3 0x17d440b886f04fa 0x1c1c08c8bb490e3))) (q (q (w 0x167c1fa8a69150a 0x21bc13e87b510e2 0x21cc040882d102e 0x73c16543f58392) (w 0x18c10582e104a6 0x24ac3d58a870c12 0x19a447e86170256 0xb8430148718bfe)) (q (w 0xec1298767039e 0x36406f820b00c6 0x46431d8a8702f2 0xffc4388865091e) (w 0x185c33485890b16 0x29a447e85ff0e0e 0x9f43eb88671082 0xc942fc859f10de)))) (q (q (q (w 0x1f641fa8323064e 0x21cc40b882d0102 0x1d9e32887b50392 0x19b43ecc08114d1) (w 0x46c45bc30f10e3 0x205c437827d0f6a 0x1d9c3ca892b8652 0x17e23b3c82d0ca2)) (q (w 0x26324cfc2b3056e 0x9cc40b882d12ae 0x2f6c57b8594931b 0x56c14a82fb017a) (w 0x16d44b185f9068a 0x21cc04083f5131a 0x56e0e487670f6a 0xfd608d89571345))) (q (q (w 0x258c2fc823f13fd 0x1e5449583f50b6a 0x9cc3da887302b6 0x56e41681c90ece) (w 0xadc0b583d10bf9 0xa7414b80b9015e 0x2bc1e8816a852f 0x164414d89dd0172)) (q (w 0x1e5414b85f90bf6 0x1d9c0ad83230652 0x2be0e48873105a 0x9cc13e865110dd) (w 0x25fa0adc817105a 0x1ed43b9881701aa 0x354219863e82d7 0xca43ca87730f6a)))))) (q (q (q (q (q (w 0xa2c439429782d6 0xc8c40b877305c6 0x7240ad80af02d6 0xade58e8a568517) (w 0x82c43481e104a5 0xc4c49184d300c6 0x46409f886b02ea 0x123c24583bf077a)) (q (w 0x1ed445d886502aa 0x16242c583ff056e 0x22ec43285f90b3e 0x198c30b866d0e0e) (w 0xa2c4378ba90cce 0xc8c1948795052e 0x1dcc06a82e302d6 0x21cc40b882d015e))) (q (q (w 0x2be0ad87b50392 0x180206ac11b1341 0x5e406c80df006e 0x8b4304811b1482) (w 0x19bc318861702ba 0xd9417082dd061e 0x1f5c433884106ce 0x35408d8497102e)) (q (w 0x2043da84af0f2a 0xca42578794806f 0x20b40ad80af006e 0x1ed40cc81c910e6) (w 0x2be2da85f8806f 0x278a01bc357006d 0x298206ac67711b6 0x14420aac3bd0fc2)))) (q (q (q (w 0x56e27784f30732 0x30b201bc0370ffd 0x5ae304815d8246 0x13ba0bac0d917f5) (w 0x195c2c641c989ae 0x1c5426a822d8b12 0xa2e30486110c86 0x70c26a85a50b11)) (q (w 0x2f414a42978dba 0x184421581da856f 0x126c095894283b7 0x3c21ccc12b128e) (w 0x8ec29c43f5874a 0x15742bb44338466 0x19e44ad8b028a23 0x162e02f80948abb))) (q (q (w 0x17f601b83530ffd 0x18fe15e82b90bed 0x2ba328c4d30b19 0x145448d4657895e) (w 0x174c215850e8ecf 0x954266450f8b9e 0x1e562dd84888ee7 0xa1a3ebc6ed02b5)) (q (w 0x126c43f42878cba 0x18a409a465d9156 0x146441041358c0e 0xdbc22146079362) (w 0x29c143462986d6 0x96c1b44287836a 0x1c7a40bc2e10fc3 0xce2435c0e314aa))))) (q (q (q (q (w 0x19ce15183398ce6 0x2262491c49b0be1 0x9bc24f492b87e2 0x251e1358a309287) (w 0x1a0a4abc2dd0c11 0x13fa4bfc3ed08b6 0x126c59844ff8a2e 0x126c57e498d899e)) (q (w 0x22941f888629343 0xa3e14787709347 0x20164da88050ed5 0x177a4d4c00b177d) (w 0x4c24dac5bb05f2 0x10e424149d78b6a 0xdd407d49ff951a 0x295e17288c494ab))) (q (q (w 0x287c47e89ff0c75 0x298628c857093ff 0x2a4e3ae82e50e8d 0x231257bc3f11145) (w 0xf0c29c48c588c2 0x1d7c24d875095fb 0x18be31787c4963b 0x1bd2598c3d911f5)) (q (w 0x12ec4244bb58c02 0x27fa5dfc36f1086 0x9cc54249ff8256 0x2154090879297f7) (w 0x13a427285cc9803 0x1eb41728b009827 0x144c2f14b018f86 0x21940718818982f)))) (q (q (q (w 0x292630b8a4890cb 0x24da2c5c26d0b15 0x17c0b44c2d8936 0x16403a80909863) (w 0x30d601980909867 0x305261bc04d0121 0x345ef4c3995a2 0x24444134bdf800e)) (q (w 0x30f609588109877 0x30c261fc06102c9 0x2b40ef4c31868e 0xd140b34c4187a6) (w 0x4fc3ea4c43818e 0x188c0744c458286 0x188e1f68c1481d3 0x2e72623c39d12bd))) (q (q (w 0x31040b44c4984de 0x312e13e8a849883 0x1cf60ce81a10e79 0x120a626c3f1106d) (w 0x177a108c4850422 0x174a627c2f90b6e 0x13ca628c2e508c2 0xec3064c5386fa)) (q (w 0x216c2a0885c98ab 0x2054172886098af 0x26c41728afa98b3 0x234c3918b0298b7) (w 0x31761f8879e9607 0x1772626cc4d1055 0x2a6262fc2fb0a2e 0x17ea630c347068a))))))) (q (q (q (q (q (q (w 0x3436d4c63895a 0x1e4a632c00b000e 0x101c2c64c67833a 0x67439c4c6984fa) (w 0x221c42588e08e73 0x17c1214c6b8fce 0xd2c11e81648487 0x15ce56a8572847b)) (q (w 0x2952201c4030d05 0x12743d44a5588b2 0x4a41d584868f53 0x81411989a895ab) (w 0x20d43d4878e8467 0x1d0c006841e8f53 0x20dc5c1883a98db 0x1d0c20f4c6f9066))) (q (q (w 0x23e04783d2883f 0x31c641e87ab0f89 0x2902639c45908a5 0x67c3be4c75831e) (w 0x6640cf876298ef 0x345bd841e98f3 0x2c00387dc883f 0x11bc4304c7b801a)) (q (w 0x11bc39d4c7d8ee2 0x133c63e83f30eba 0x1596179856498fb 0x11be3c1846f1155) (w 0x31fe267849b1561 0x31fc63e849b08dd 0x218c62b85f288df 0x31fe3a1896098af)))) (q (q (q (w 0x28ca4b7c96f10b1 0x15345674a33885e 0x35c4a688ba9903 0x2204579898c9907) (w 0x11be63e846f163a 0x22024c6c3c700ad 0x4ac4404af398e2 0xf242bb4c71907a)) (q (w 0x23c2642c8ef18fb 0x1c5be48f1870e 0x2bd44174b7d8016 0x1c641fb8a3295eb) (w 0x14144698a1f11d2 0x321e1fd875e9467 0xb60168449071d 0xe3e52088bb0f2d))) (q (q (w 0x14f2224c54114ed 0xedc5044c898376 0x90612085609413 0x2fca5f0cbe11075) (w 0x3cc5444c8b8292 0x2ff60d88bfc9513 0x3042630c34318c1 0x12e463a4c118966)) (q (w 0x12fe25f8ad48973 0x2a0a2dec1cb0b79 0x6cc5bf4a838366 0x2c2e2738b0a95ab) (w 0x7aa513c4c3144d 0x130c4a741eb89ce 0x2760c7809c8987 0xe624a7c1b51349))))) (q (q (q (q (w 0x12f40fe43998966 0x2696136851083fb 0x1fe2259c4b31341 0x12f410847f9833a) (w 0x12f65d387ba8423 0x21024d0c51313d1 0x11844164b7f8c52 0x21ce2308872905b)) (q (w 0x1366277801f09b1 0xa9a123c2470a71 0x105424542a7935e 0x2c8622c8b20974f) (w 0x31d6451846110d9 0x1eda416c82d1075 0xcb2646cbe71796 0x67c3b64c8f8376))) (q (q (w 0x1df41958c0c9923 0x10a606c8a5106e 0x21244d74c9386a6 0x2f144e74c958fc6) (w 0x1d44894c97877a 0xffc24b8aaa9227 0x44224ac4950922 0x32555c0c50352)) (q (w 0x12bc6188167068a 0x118a64cc0c50066 0x1e12231c0cd0c76 0x1eca64dc19d0332) (w 0x12b42474c9d8332 0x32860cc87ba993f 0xff2651c1990ce9 0x5462a4ca580ca)))) (q (q (q (w 0xa845c64c558386 0x287c54283f7084a 0x1ce40908c1106ca 0x234c33b8329093a) (w 0x29b2542c8fd151a 0x1c8c5d2832b0936 0xc9c3084a6d91a6 0x329e25687a2971b)) (q (w 0x2a3450f8b210905 0x2c8631d80cd11fa 0x32a60da81b70b19 0x194202ac0551169) (w 0xbbc3f04651880e 0x272c11a85bc8fc3 0x272c2e045bd9902 0x6fc0dd81c5037a))) (q (q (w 0x234c33b89d0838b 0x272c11a8c808b83 0x27462d08a44916b 0xa12640c25517d5) (w 0xbbc32a4285844a 0x32b61ab80429957 0x32be05c80bb0b39 0x32c60d0819f0e75)) (q (w 0xfa2374c19d0dd1 0x102c2014cb380fe 0x19b419583988807 0xa4420c859c8733) (w 0x32d61dc848a8523 0x2a5265bc3c91741 0xe1c30d802b037e 0xf2412585768057)))))) (q (q (q (q (q (w 0x92e4778a9512d2 0x1c9a30dc5411929 0x6fc64740f981f2 0x284c17e85968e4f) (w 0x2c406442fd8bbe 0x218c0fe88808163 0x20458040c9913e 0xa40128454991f)) (q (w 0x1ecc25d87bc8053 0x4ac2414c958f6e 0xcac4f84cb98102 0x19f4369846e9977) (w 0x1572237c08117d6 0x2014237836504aa 0xa41c8446f8656 0x15761958c8e8053))) (q (q (w 0x1d4233ec1a10e99 0x6642f6474d8342 0x323e0cc87b68bdb 0x327265ec1990f79) (w 0xfc44524cbf8bda 0xad613582b49983 0x14a40fe830713e1 0x234c3798a8d0e46)) (q (w 0x2042a0873511fa 0x33161f88c769987 0x218c42a8c9d06ed 0x331e0408a1e86ef) (w 0xfd43df45ed8bda 0x2fec5cc43f590f6 0x4860908b998102 0x22ca5fdc0811959)))) (q (q (q (w 0x22ce0408bf901a6 0x2e92664c32b1731 0x16dc3574ba58102 0x13d407689dc9997) (w 0x32e2666c44d08a2 0x20424b83ff147a 0x28f46668a96947b 0xc0424b855d08de)) (q (w 0x3022237cbfb0aae 0x32e42bb86c504aa 0x2a5c1ff8c95079a 0x155c51d846f15da) (w 0xd4c5aa849717f6 0x2e62237c0810086 0x20464946c58256 0x146c4ad8bae947b))) (q (q (w 0x2d560408a69143e 0x2fec1e682b50aed 0x125c581446f88de 0xfb44a84b038102) (w 0x30261e68b94975f 0x33360408c930ab9 0x10ac1f6892912bd 0x12cc488867f12b6)) (q (w 0x333e04085ff14d2 0x1ec43d98ccd0b86 0x1b14195857d092e 0x33361958bfb092e) (w 0x256c2f9853f0a39 0x204195849714d2 0x2d841c0835899a3 0xc046688b0304d6))))) (q (q (q (q (w 0x155c195846f1812 0xcac3628bfb199a 0xf640784381892e 0x1b1616d873088df) (w 0x204534851b12b6 0x323c1958b5510fe 0x2fec24b83810f6e 0x4b42d58bae8703)) (q (w 0x15f464a8b990966 0x11ec65c47318f72 0xf3428e447b8256 0xf1c21987e49607) (w 0x259c2378af28867 0xc042ff8a6911ee 0x11be04087c51102 0x11ba5b0c51917d1))) (q (q (w 0x1f1443184970332 0x315a1c0c38117f6 0xe94661446f8656 0x2fa63cf879d175f) (w 0x65e18781970be1 0x15041ff8b5118ed 0xfb45d84c578976 0x1f8c44c889d1763)) (q (w 0x303263bc5f309ce 0xffc3df88a316a2 0x17cc63b84bb0a82 0x4ac2378bbf0656) (w 0x29a4664867f12b6 0x125c04083010bfe 0x4825a8c38115e2 0x32e464a41218662)))) (q (q (q (w 0xfd65d783f498ef 0x68c22a80290311 0xc043df8c0d01e6 0xd7e3e9835e8053) (w 0x1f7c5d7c3ed0d79 0x14144588bae981b 0x12041b6835f181a 0x139c0978a9707fe)) (q (w 0x2e8c04085470b5a 0x17c408c812b0052 0x17fc33f8b990be6 0x27d4534895b12ce) (w 0x22bc19580811272 0xe0424b84b11812 0xb3a014cb510a42 0x2ec21afc2e703a2))) (q (q (w 0x17fc534867f12b6 0x1f6c43a8843092e 0x21ec040832b10aa 0xa41c0854790fe) (w 0x226462b8cce8053 0x29a44ad85f30afa 0x1c438b4b518102 0x1dec0798b970312)) (q (w 0x2d442a08a6d033e 0xcac2f980f9034a 0x3e60408a6912b6 0x272407c83f50f79) (w 0x256c2378bbf17d2 0x48408c812b12ce 0xe0424b8cc914d2 0x302404080290b86)))))))) (q (q (q (q (q (q (q (w 0x17c42cf8a0481f3 0xcac0408a6912b6 0xe0401480f9092e 0x3e605a82d28053) (w 0x268c1c0802915e1 0x316455f40298702 0x954281837706aa 0x218422c87e50ae2)) (q (w 0x29d423741218102 0xa41e684970242 0x1cc2090c0811812 0x4ac5fd87c30656) (w 0x302424b84351992 0xb9455f41218242 0x323c1aa881905a7 0x15c412a850311be))) (q (q (w 0x21fc22c84970fca 0x21541958aef0102 0x48601483cd0242 0x1dc4237819f1241) (w 0x32b42f643778102 0x4842388aed06ee 0xa422c84971812 0x147423741218102)) (q (w 0xdde0408a6912b6 0xe0628e84bb1255 0x165c03880770379 0x17c408c859f0312) (w 0x62c647874d032e 0x29a450f866d12b6 0x10641bb83810656 0x137455b83ff01de)))) (q (q (q (w 0x1c9a0cbc08108b2 0x200403880770832 0x287c08c867d0312 0x20419584971732) (w 0x299a1bbc1a301e6 0xddc3d98c9d0732 0x14e21bbc081092e 0xd5c0388223043e)) (q (w 0xfb40c487591616 0x4640d085ab0be6 0x287c259884b12b6 0xc041f88a691732) (w 0xcac22c80810a42 0x68c079851d15ee 0x13ca0d1c477092e 0xe643df4381858a))) (q (q (w 0x20428e83f114d2 0xf3422c83770346 0x151a0d1c477078e 0x125c0cb81a30a3a) (w 0x48401483cd0962 0x65e12a87e48243 0x11c45fd8c79143d 0xa422c84970242)) (q (w 0x140c16941218102 0x22ac1aa8571104e 0x291c07841a38102 0x3302169c0810332) (w 0xe9416987c50346 0x68e4408863113e 0x30241f8851d1149 0x218c22c84970346))))) (q (q (q (q (w 0x68e0908029079a 0x125c2388a910f05 0x48401481a308b2 0x1b043ce40298102) (w 0x29a44b380810976 0xbc458941218102 0x20443087930ee2 0x1144066838e8347)) (q (w 0x4840fe83ff0f7a 0x185c534896717ce 0x234a090c08111fa 0x30443c942d38102) (w 0x3274590437790aa 0xe3e0408be70f66 0xe3c090cc9b0241 0xad44b5438f892e))) (q (q (w 0xe3c42a83f30ea2 0x217215acbfb0052 0x1f4c3c98c9d150a 0x4840408857107e) (w 0x2fec24b82b515e2 0x277405a859c8243 0x12bc09042b588a2 0x12bc01441218052)) (q (w 0x25440528a40871f 0x20442b87930f66 0xf645e787bc8733 0xe6c212839903fa) (w 0x1b4c63b8485099e 0x29a447e89670c2e 0x5da0fec08117ce 0x44a1ccc0811292)))) (q (q (q (w 0x68a1fac0c501da 0x68e0408c010f16 0x2c041b282f108c5 0x29943c287c30652) (w 0x120c1ff8451019a 0x29a42ff89670cfe 0xbc60408be7086a 0x1b041f887ed0f3d)) (q (w 0xffc53489670346 0x68e0408497152e 0x118e42a87ed15dd 0xa40908c090346) (w 0x68c17884628347 0x48401484971812 0x18220d1c029095e 0x2e5458142f185da))) (q (q (w 0x31741bb44638a9a 0x20447e8a8d0d82 0xddc0ce879686ef 0x118c6048a9707fe) (w 0xa409081a3092e 0xd220d1c029095e 0x12241e382b91312 0x12bc32385b50602)) (q (w 0x48601481a30242 0x7f20d1cbe7061d 0x295c40c41fd9936 0x1fb45ca81fd10fe) (w 0x125c1ab83531936 0x10c1e684590afa 0x2040148121086a 0x6743cf41fd871e)))))) (q (q (q (q (q (w 0x20450f8c6707e2 0x4840fe8459092e 0x1f920fec029095e 0x258415983490472) (w 0x122418081e709ba 0x7f41e680290b6a 0x133c6628c668693 0x2ba424143778102)) (q (w 0x1b5c30c8be70346 0xd5c04086cd125e 0xd241c7c3770086 0x1224191847108b2) (w 0xa409081fd0b6a 0x237a1a4c081092e 0x11643cb819b032e 0x16d42448323092e))) (q (q (w 0x7f423887750052 0x20620cbc0810242 0x19fc5af82e31926 0x125c26784638dae) (w 0x16d4244832308b2 0x1dd43cb819b0052 0x4840fe834908e2 0x66e01484af0102)) (q (w 0x1440c4818b11bd 0x914138821f00e2 0xffc077847b0182 0x2dec10582b30b32) (w 0x14cc29c898904aa 0xc0448d84cd0a32 0x20419185b508b2 0x11c42da8459071e)))) (q (q (q (w 0xdda077c0810646 0xc8c22c819708c6 0xf1c07784710eea 0x66c2da8489079a) (w 0x4840fe84970052 0xa601484af0102 0x2e5a077c2e30ee9 0x9bc54c40f581ea)) (q (w 0xffc227412184da 0x1f941358aa2832f 0x10c1a780291056 0xd3c626419b8102) (w 0x204014819b0086 0x10e0ec84fe8053 0x66e1c681e10a01 0x2b5a0fec0811271))) (q (q (w 0xd3c3fe43498102 0xe3e1a787f686ef 0x1f0a227c68f0ded 0x6643d644638332) (w 0x12c60408a2088df 0x2a5a27fcb7b18fd 0x2182280c029067a 0x73c129454793da)) (q (w 0x5ec167825500c6 0x19fc47b866906d2 0x20446545ed8102 0x5de04081768bff) (w 0x10f20bdc08102f5 0x204267443d8102 0x5e60408178899f 0x12120bec08102f9))))) (q (q (q (q (w 0x20424144858102 0x120604084808907 0x110a220c0810881 0x20421f44438102) (w 0x121e0408486887f 0x261a1efc08107bd 0x2044b9467d8102 0x1bde04088de8d1f)) (q (w 0x2872398c0811269 0x204520474d8102 0x1a0604086808f17 0x1e22400c08111ad) (w 0x20447e47898102 0x1cd604087349197 0x1cb2469c081150d 0x20431d472d8102))) (q (q (w 0x235e0408b0e8c77 0xa22360c0810d81 0x2045a242898102 0x876040821c91bf) (w 0x29da474c08111d1 0x2045c948fd8102 0x203e040880e9243 0x1fe2495c08113fd)) (q (w 0x2042c747f98102 0x18a604086288b1f 0x312a39cc0810e71 0x204519492f8102) (w 0xf9604083e4926b 0x2afa224c0810891 0x20453549398102 0x25ce0408b7e9293)))) (q (q (q (w 0x29124c3c08113a1 0x2040e049898102 0x27460408a648383 0x2a1224ac0810929) (w 0x2042e049ed8102 0x20604089308b83 0x1102498ca491195 0x16dc63649ff8d6e)) (q (w 0x154438e41318262 0x1c761328a788aa3 0x20724a6c94d0885 0x21a643487bb144e) (w 0x287631a89670905 0x59250fc3a30901 0x2ecc2434a2180b2 0x11a4236868c944f))) (q (q (w 0x1b661df86d89467 0x177c16c834d0535 0xb6608d81788537 0x290621380a90d05) (w 0x10c6218809f0d05 0x28c2522c4171485 0x5da523c1e70476 0x27e0678103013e)) (q (w 0x6643e083571015 0x295e30b88ca9493 0x256c3ec4a6582fa 0x594087809894cf) (w 0x101c2584a6980c2 0x29b6203848694d7 0x29e253ac0c10f85 0x286c2434a7784d2))))))) (q (q (q (q (q (w 0x2a165da854a9437 0x15be4b5856f0bad 0x20da2ebc9f714f1 0x9ac53c49f784fa) (w 0x83c1068a84950f 0x2a461248a78950b 0x8c611882290621 0xb42551c3531041)) (q (w 0x1abc54b4abf84fa 0xcf619e841c95af 0x2f4220ec5130e49 0x286c3d547258ab6) (w 0xb4c5cd4a1b8256 0x3c577c1a115d3 0x2c0038ae504d6 0xb6c5b585bb001a))) (q (q (w 0x178c2ed82550ab6 0x14922f1c5790ae2 0x27d437884ed07ae 0x2a0426981fd0fb2) (w 0x1d0c5d68bf112c2 0x14fc2ad854d16f6 0xf5e2f185190a06 0xda451681950181)) (q (w 0x13b42c482c506ea 0x19dc4fa870909de 0xd4c30382d303fa 0x134c28185df0b3e) (w 0x2b943a189611502 0x2dec4e580070e2e 0x1464005800d1352 0xb6c57747438ac6)))) (q (q (q (w 0x2b94135800f0e86 0x34005800717e2 0x15dc12a85e30a32 0x1c742bb474387ae) (w 0xf5e1eb8743145b 0x16ec2ef82b90add 0x110a1ebc5e307ae 0x280c1eb456f880e)) (q (w 0x2f0c56287fc87af 0x17ea2b2cb610aca 0x156c4e58433046a 0x15961eb85648867) (w 0x33421d845310a5 0xb6c276868106ea 0x27d42ed85df0a06 0x16342cf83ff03fa))) (q (q (w 0x1c2442c827d0b12 0x280c2b2881503fa 0xddc415443b87ae 0xdde1eb885f0876) (w 0x2f439983410529 0x16542cb89b5180a 0x159432385b505fa 0x134c1bb42fd87ae)) (q (w 0x148426e82fd10be 0xbf650183d710b2 0xbf442d854d1675 0x29845e1434187ae) (w 0x16ec1e385fb046a 0x15344e585330682 0xd061eb82fd10b6 0xd945bd820118cd))))) (q (q (q (w 0x2ce416d863f0646 0x137c5f686470b6a 0xbf442d854d0682 0x280c1eb82d30cee) (w 0xbf60c888b28403 0x1f621a0c6b70885 0x6dc29543778afe 0xf74221443b8366)) (q (w 0x25a0bec48702fa 0x1ed21eec0790062 0x114e0cc85fd06a2 0x133a2b2ca070e69) (w 0xaf417f457f8936 0x80c04c42ff8bb2 0x176e06281648bb3 0x1cd22f1c2b915b5))) (q (w 0xb4c53d463f8de6 0x182a3a1c5410e67 0xb2c16782a30146 0x96433f866906ca) (w 0x1ed65748ae704ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1040418382992457758),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(19,127008760782983),(20,1094496220117393614),(21,8523368657784717525126),(22,119310837670039),(23,128106460790951),(27,117660227911766),(33,1121523314097250473),(42,13892935819),(61,7637771781922016583734),(64,3394610785512663367712),(66,1342130966025822218),(69,1121528813870399654),(71,8707854105771483734153),(78,309515235402071392051897032733),(79,708186330525489717430808944659),(86,8117414157133615882380),(87,1139547611231649980),(88,116010557571221),(96,9335174030106943537182),(97,1139547610761887925),(100,856730678146176996341057290266),(101,69823804979453883109982342),(106,11843327642267988451354),(107,12618090910408166268950),(116,118477903405421912725274630),(117,716156463526002742),(119,981868287690743863),(120,12765561280205473407007),(122,1040450275608043655),(124,102266997989527),(125,12618090910408166268998),(143,13651113095330943262770),(144,8892168412026620747834),(152,75264598406563865883410600),(154,1825580289944514897476308764278790),(155,6715331001493094449206),(169,981886983952629915),(170,8670987648569691291822),(173,891425031574052344718489354278),(174,117570471193471488694116358),(181,16616688732437931716369072554770653190),(186,117570471175457090184601610),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,57496048109911269118111202800784588822),(191,11585118260682304167978),(192,9187577560622870315190),(194,15089945614031377539106),(203,972895727079022663),(205,1040455773166362759),(209,94906506713487256108621874),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,544997683224838176),(225,14905419600110310195234),(226,74962367019223544285446278),(228,108211921663782136115421222),(230,977399330801049742),(234,4243215057748501389391),(235,1324114368224616454),(237,2515308503280075520234416035397666),(239,8043694749126906568850),(242,819750800968704134),(243,136905372827879),(244,1049465169229701254),(245,33853944816827836330737698),(248,13208413748962376736809),(254,420),(256,1139547611097399374),(264,57491443542417847953778846112267059206),(265,13282160193960348811304),(270,3691380761),(271,837765199746654346),(272,1053944578930204810),(278,921139219441970303187357696050),(280,1414190210337841178),(281,128105185681579),(286,5111711970866114490478215791067284),(288,76171182140358783877128334),(289,71333560125763489681875089),(291,8707921662516351344815),(293,8892371099301170503862),(304,9335137998015349260457),(321,11289668611578937106450),(322,2312442299146564760276648040136722),(323,282270278373146871828672757766),(324,517972787932479526),(325,4125806661722910743014263376384913609589063714),(327,131955221004312),(328,1094498968694874259),(330,837769598330101906),(331,549957784193497929607120731413282958934050),(332,1089971177462849682),(333,75263602214811197378969750),(334,1089973376620322962),(339,2329668603827925542803029412029136331589442111276283396130),(340,25942769225122153478127861994331950864809295323162),(344,544759813907237043329574289551),(346,73450582442805770187129014),(347,950361788171845811),(352,14698536975),(361,413),(362,86441553801713007995387935),(363,896376796195283413657660768326),(364,10551803340134145040398),(376,117270269065076169429549090),(378,990912328639144093),(382,270246216292581401),(383,1103501218134016168),(395,711652312129151006),(396,12617969311018801094687),(398,37783396492985339107278880),(399,851282596369686674),(406,15772434602),(412,2515266397298923014271456770277404),(414,8929260079450982867150),(416,1932092074401251350),(420,66524144861216),(431,11437526317883373985814),(441,1769969634775728194),(443,63779392602162),(447,1121523315305160857),(448,108202661326179745518772275),(449,12027664488512367419398),(450,12027736546106405347334),(455,12550848566),(457,126458200187082),(460,16926990787607296603275286),(467,2028466290842674116885172300431366),(470,1486237360290619402),(471,1486246156383641610),(491,1139547611097399503),(494,6494042131851751071879),(495,1504245711217672206),(496,1612398074918617126),(498,544997684231733304),(506,65289927079803932852248712),(512,116006866083914),(513,2332724718724998235238793394339846),(519,12470404365078758055954),(520,12470512451469814947858),(521,12470512453668838203410),(526,9187564043226314358990),(527,8966099522201434030248),(534,131953609793590),(536,2028471238975573999544143318171654),(537,1139543212648317101),(539,1117025214175764622),(541,199018785882147),(542,1540279456911474758),(543,1540279456911474710),(544,1540279456911376406),(545,1540278906820018198),(548,563013732679901276),(551,2990435),(553,14362001441),(558,614090803705735664514888999083),(561,136350046027809),(562,1058472916629209118),(567,100066161770529),(573,27808651527886044909617183),(576,1558296054712647754),(577,1558296054712647706),(578,1558296054712582170),(579,1558295504352788506),(580,16980541628),(585,139103993348315),(586,66196141802109452939427862),(591,136905372336297),(600,50583642456090),(601,68727262109756),(602,1540278906819895321),(603,111829918476942290041921591),(604,1288061931101593622),(605,481935743771099215),(606,8486430102296889712670),(607,12765628834200420605963),(608,132506923524266),(609,26599578080272879938953242),(610,27506272499040244306853919),(614,139104396075184),(615,193520221224992),(618,194620672491619),(619,194621209395299),(620,59485062437019639940397353020015837255),(622,15705358563),(623,16242229475),(624,16242262243),(637,8523413684433464967302),(639,9335174031206992150696),(640,8486497689285307326670),(647,931043344219167655751412285492),(648,16174678189),(653,4026990623),(654,136355617013990),(655,1044935180919889974),(657,13355924648406880313355),(662,1121523315976298665),(669,792721505884709000),(675,9298276038911934242894),(676,1639371844329750572),(677,1639378441600868396),(680,132506923385005),(683,10604380193),(686,74960116142587303669530654),(690,59380809154602),(695,12618090910408099020822),(697,109416679050727388246532170),(703,1585335794418778144),(709,8892109854235006476430),(711,32989308600346),(717,9003105606938620502163),(723,1693488165703065656),(727,13724918087124272185396),(728,13724936103172250435636),(729,1288059732078305294),(734,626472622208528154501192302766),(736,9335043359741414146080),(747,13893189791),(748,6826056503580221866120),(749,66496823744058005826723980),(753,136904768463029),(755,1139547609687875765),(756,1094495670428213395),(758,1072108970797892674968132771862),(766,14362820694),(767,4464634533977927385120),(768,14351864145614343323654),(769,11437499272096421175334),(770,14499438098204019736582),(771,75264229273503114548084790),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,1044962121035858055),(778,3481969),(779,3514655),(780,3547451),(781,579393721486876025016562384936),(783,193138594659002634868287946758),(784,1121528813870309583),(785,15053106169082238591042),(787,3514649),(788,188022327369750),(790,3318043),(791,1135026963468754974),(792,3514653),(793,3383583),(796,1121530462063755417),(797,17594266632214),(798,14499591230488700059682),(799,363),(800,14794739135668052885538),(801,3187043),(802,3187015),(803,1139547611231617208),(804,3186983),(807,1751932143837470730),(808,111829881547431942942285874),(810,277328793864097631546246447120),(811,1139547611231387805),(812,3186995),(814,1135043460169924701),(815,3350835),(816,3383607),(818,3449143),(820,3547447),(821,1040450275608510671),(822,3416379),(824,1139547611097432281),(825,2515266397298923009767857142906908),(826,711649014735487006),(830,17594266599438),(831,3547457),(832,30790016974870),(833,247613397955916365074981273606),(834,3219787),(835,1787984033285210178),(836,1805998431794692162),(837,1044962120431968425),(838,1837523629186285634),(839,68722698223645),(842,9150679567226556440774),(843,3285329),(844,12212194965348715659298),(845,32039412249651836778266630),(846,3481935),(847,3514703),(850,3285353),(851,3187027),(853,34458149440711615975153682),(855,1121530463808970968),(857,1040449725315375251),(859,3514711),(861,127008761307271),(862,2535600817311215543840439949131810),(863,139103993299132),(864,12765561280206010277917),(865,10551893412126692425745),(866,114857140314784724117061689),(867,307039356319764441765111152668),(869,1824012830304174146),(871,113261912653878),(873,3514721),(874,1035908187906162790),(876,73148092692946082948235378),(877,1080944184179867760),(880,6973711533054328791094),(881,56221839815635784063762582),(884,702641815480746017),(887,932345188021313590),(888,3416427),(889,3481963),(891,414379548256632864),(892,63140865388219903370051416335550316610),(894,1116972981198831736),(896,15772278799),(897,139104060407989),(898,13688047119174080364604),(899,3416435),(900,3449203),(907,1053922586415644778),(909,9187577560622870315189),(910,16174686381),(911,10551929453568162258970),(912,396364600662482975),(914,1139543211641249949),(915,129202415288454),(916,113809588076679),(918,846853145309220565352855535686),(919,9187573052624927580329),(920,37781108803954884980383758),(921,68727262249020),(922,424),(923,63140865398124028221031242144504414274),(924,3959816221),(926,10470162465),(929,563013732679901244),(930,113261912399926),(934,563016481593032760),(935,10884029392041627942946),(947,1139543212648358057),(948,10671554584),(953,139104396075057),(964,4612231017761558331496),(965,10551803340134145040406),(970,139104932561077),(980,856725236208822013031818412063),(981,10551947470165694996494),(986,2312474499490454489182211777249312),(995,13651113095330338922551),(996,1441184320109936669),(998,819735405792378934),(1000,837749804301860922),(1002,927821796849270862),(1003,1010267275345448851108805279782),(1004,416),(1006,981864992377716826),(1008,1441218403963764753),(1010,16175046832),(1012,990912328102027403),(1014,139104865886438),(1016,299613227610234528381664591906),(1018,1135006073687965820),(1020,68725382774813),(1024,66528238829624),(1025,100065222451254),(1026,136351656902713),(1027,9150404803113427607606),(1028,1094503917571096746),(1031,563012083009732650),(1035,1441182120080048145),(1046,1117010367815032890),(1074,8043744286519219970071),(1076,4665484102188652763256395961466894),(1077,26296202859679909463449626),(1080,315),(1081,1135024762164027481),(1110,1094495120471548102),(1111,136355549659256),(1112,196819561537571),(1114,76473450479738993235148974),(1115,32989308665882),(1116,1117024659184681049),(1117,10551947470165694996502),(1118,86447346669393529881427990),(1119,113813010899089),(1120,157783677075488),(1121,3449209),(1122,8892393559566355726368),(1123,118761685901447),(1124,1094503917638443206),(1125,428),(1126,309521584070648513799190675530),(1127,8486484160886587252763),(1128,131955221250102),(1129,32438948806682),(1130,3088695),(1131,846849518089030855946956030024),(1132,37782916774041237999452192),(1133,3383611),(1134,131951999713310),(1135,63779392733266),(1136,247613397955916374972330999842),(1137,3481959),(1138,12618090908207934595091),(1139,139103993290962),(1140,544999334170386520),(1141,1058466873409683663),(1142,14020088512500852293692),(1143,127008023109834),(1144,9150666051479267893455),(1145,13892804747),(1146,15772278926),(1147,3547423),(1148,118211392708743),(1149,1558314196654440474),(1150,68727262249052),(1151,10551947485560669921311),(1152,1080949679992578107),(1153,13892116495),(1154,10551929453568162258958),(1155,1288079525166702606),(1156,1121523865061097589),(1157,1094477525801844870),(1158,1396182408629731366),(1159,1441220604195176496),(1160,68725584363552),(1161,129206508986507),(1162,123615100291544634567647238),(1163,2629947),(1164,4611951761595084128287),(1165,139104396075240),(1166,1121523864993988761),(1167,1139547611231568050),(1168,563016481593065532),(1169,1711436585662898236),(1170,1441220608355901472),(1171,2892097),(1172,14020966716625668972576),(1173,3394610784961363705887),(1174,707150362641645626),(1175,517946946456313882),(1176,409845160357371918),(1177,68723436568618),(1178,2515318406800869481699317691990048),(1179,1134987379708313724),(1180,66527433523256),(1181,122407096840658888262115334),(1182,139102919450778),(1183,3506207),(1184,113260301787166),(1185,136905372278929),(1186,2629943),(1187,1121528813869981841),(1188,68725382578205),(1189,3449175),(1190,1292580927314640918),(1191,2028404386284037923462673126735878),(1192,34458075595187426402304018),(1193,2547999),(1194,129206509232273),(1195,117269494108169190139822114),(1196,1117010367546597430),(1197,3416445),(1198,1747451636638875714),(1199,36272091640008665117245492),(1200,1139547611231699122),(1201,1139547611231781084),(1202,1094504467595583658),(1203,3416411),(1204,127008023109774),(1205,16980517040),(1206,1085494517078286505),(1207,131956832059494),(1208,138548934582331),(1209,188030850195478),(1210,13208413754460270542886),(1211,1878064273109434418),(1212,136905372786797),(1213,8633787858466026315806),(1214,8929278060856559296542),(1215,2028461339989211299521756143894534),(1216,1058470171138973869),(1217,16174620839),(1218,8486340030308973068315),(1219,37783396492987540009615392),(1220,4612208486567603830816),(1221,8929282601847367581903),(1222,8154226577188200743051),(1223,16174678121),(1224,120410080493651),(1225,3383667),(1226,16174678125),(1227,118211392684167),(1228,118211392954503),(1229,4612208486565724749856),(1230,3039543),(1231,139102986346675),(1232,136905372786737),(1233,138554572914812),(1234,16174653585),(1235,2028404384168011861222355525255174),(1236,98967590625448),(1237,792729752825061391),(1238,9298275992726473170974),(1239,2535581007851665260734022372622370),(1240,819754099772031030),(1241,13651153631026661179442),(1242,1139547609419391129),(1243,32039412249651836778307590),(1244,100067302621214),(1245,8296213655892576140887563882840074),(1246,129207784136843),(1247,129207314800782),(1248,129207784038539),(1249,8855274911783164182555),(1250,113259362263118),(1251,1441218404903419936),(1252,16107815056),(1253,1139543212648317098),(1254,98416425255046),(1255,120960977551507),(1256,409860003831472150),(1257,1139544862318485724),(1258,131955221053470),(1259,9335174031210079535318),(1260,13651108582383788974135),(1261,139102919475402),(1262,8966135548799832473746),(1263,14020088509751536091181),(1264,139102986403957),(1265,11585073225236054728730),(1266,13355960682153647882282),(1267,4026990624),(1268,16175136817),(1269,13208954254035520340038),(1270,279804675381590999284989558813),(1271,1058466323049865370),(1272,14020088508102268911676),(1273,1094495120404332698),(1274,3449191),(1275,8855274888140710928435),(1276,968389382498336903),(1277,14698561690),(1278,1135044011537268952),(1279,1932092624492609558),(1280,120410416398478),(1281,139104932995303),(1282,1121530463741853912),(1284,1090000317608321238),(1285,120410080518298),(1286,1094495120471548054),(1287,129207314800838),(1288,93696068076206599713513494),(1289,136905573990569),(1290,129207784562827),(1291,1139544860908757149),(1292,1044962122311000233),(1293,27506087995559712257204238),(1294,1292583676697788442),(1295,1558357077675171922),(1296,66496823744058005491163275),(1297,118211594018951),(1298,68725584314442),(1299,104580053358429218768371735),(1300,37783396492985339040170016),(1301,7505387856700126030729720984199195),(1302,16175169709),(1303,13356005721448725102666),(1304,136905372786864),(1305,1837523629521780761),(1306,7637771786870221488182),(1307,601707171482019217629267410998),(1308,132506721837201),(1309,16175136989),(1310,183),(1311,1058466322848276625),(1312,2028471242300341508532294832439302),(1313,1040449725517127830),(1314,8523382168583599734931),(1315,136905372786861),(1316,16241279009),(1317,139103993348303),(1318,129758144356491),(1319,14698537102),(1320,120406858768467),(1321,8486470663288824971398),(1322,12618550336945597931607),(1323,287),(1324,13208386729564038815782),(1325,61057026490673648194666635),(1326,1837523629186342978),(1327,9298280542513844240600),(1329,921139219441970303187357958226),(1330,17044175241230),(1331,381),(1332,544759208005255990796482715793),(1333,517964540790104090),(1334,12765664862997775466522),(1335,1094498968963571890),(1336,73450582456316567458594962),(1337,139102919475354),(1338,9335137963375833579550),(1339,16174686377),(1340,174),(1342,187),(1343,65288783381671362860073107),(1345,30225285546889652440727562),(1346,20605305834445074782220036534379364358),(1347,16174686353),(1348,968361341193633816),(1349,1044962122311327951),(1350,3514715),(1351,1094495120471548039),(1352,1450151),(1353,1116992772810154000),(1354,1040455773166624934),(1355,1035946675981140174),(1356,837768498281513018),(1357,1062949579429642294),(1358,138548129792079),(1359,11437373169657520209951),(1360,1414162721943052317),(1361,131953140301878),(1362,126458535788751),(1363,307044495029306091031178526772),(1364,13208413754460270772294),(1365,55616380669045303061651592),(1366,1040455772629491847),(1367,113262180835386),(1368,138552290705532),(1369,810742502202261534),(1370,1121530463808970936),(1371,1135043461848514770),(1372,1094503917571063974),(1373,9298276032309361516649),(1374,1094503917638443174),(1375,11437499272096353927190),(1376,113262181089338),(1377,207261968826400),(1379,127008291610831),(1380,132506989699121),(1381,1139539913509036205),(1382,131951865495580),(1383,8707921672960638042284),(1384,15089999657227509891106),(1385,13892698187),(1386,30225396254380090508771338),(1387,75264635367604908268863694),(1388,8670956118424497135763),(1390,138553096110173),(1391,123616539322239865447612450),(1392,131953878761530),(1393,12507189738243388162054),(1395,432),(1396,3758489632),(1397,17780452892579304667063722362439794722),(1398,136905372786909),(1400,131956026753114),(1401,708177872841491411418101317646),(1402,981886983817895994),(1403,136355548954703),(1404,73450730012249808406995078),(1405,1116991675178483832),(1406,1062978719373934731),(1407,119856431841359),(1410,114852565067372739238002739),(1411,8523413693231168536710),(1412,1666466560019808338),(1413,33853944816845430396043308),(1414,2271889873848535090615370251567138),(1416,113259899133976),(1418,13355924648408021327914),(1419,136349106503759),(1420,1089992070801309903),(1421,2068998919981883390543564107759622),(1422,1135026962529230864),(1423,10552235715936553009183),(1425,136903694680181),(1426,1139543212648267957),(1427,1139547061408858332),(1428,66497856865312223794495628),(1429,16175136909),(1430,819750800968704143),(1431,129758144512221),(1432,12765709898993511907343),(1433,1058466873409249419),(1434,1139543761330290895),(1435,901329760961728956335557001259),(1436,1139547611231781052),(1438,7600878270131204579382),(1439,8486321992267675230262),(1440,83572548313112),(1441,129207314800775),(1443,1139547061006073971),(1444,931039717331005828323848421448),(1445,1058472920723677391),(1446,1139547061408899291),(1447,321),(1449,139104060145821),(1450,4612231004563861405727),(1451,1666456664415027250),(1452,13577348635934797389872),(1453,1094504467595583690),(1454,13893156879),(1457,12064621012759039246370),(1458,1121528814205984944),(1459,1139547061341618291),(1460,1896078671618916402),(1462,13651113095330339184727),(1463,1089990971088363718),(1464,132506721837225),(1465,4026925088),(1466,1121528813937426601),(1467,9298276039463637147858),(1468,1139547611231641815),(1469,124806650757288),(1470,98967590600871),(1472,9150404784419448447030),(1473,13872496542763753201720),(1474,916177787583101432530488442964),(1475,1099011914909573335),(1476,132506923581659),(1477,990912328102273181),(1478,123616354679162591376637986),(1479,914318695018381448),(1480,1878064824006230066),(1483,1040450275608019079),(1486,132506654736553),(1487,63475173277808086433841299),(1488,1089992070801309898),(1490,68723436552224),(1491,1094495670428688586),(1492,11437499272096421175318),(1493,1094495120404078731),(1497,118761684885527),(1499,120960977158219),(1500,1139547611231781083),(1501,16175161520),(1502,66499000730108219589451930),(1504,1139547611097555175),(1505,927840490828922958),(1506,129207784677578),(1507,262473513392650549699564290058),(1508,75264524642054433703157792),(1509,981870484633411611),(1510,139104597450972),(1513,136905372819687),(1514,136901546647641),(1515,136905572950073),(1516,1139539913106366621),(1517,1139547611231748280),(1518,797232803033186448),(1519,810742502202146832),(1520,9150422813659686715424),(1521,1139539913106604205),(1522,1441220604195176480),(1523,711654509138894875),(1525,1441220604195110944),(1527,139104396075113),(1529,133605361377434),(1530,11437373169657520111647),(1531,15906595026),(1532,1441184869798633497),(1533,159),(1534,1819518574713471015),(1535,968367938397724810),(1537,837769598330101899),(1539,6936696433977169379421),(1541,14942425704639981224002),(1543,2434178864865948503441732438204450),(1545,206716307021912),(1546,15053106169082238533698),(1547,1121528813870317752),(1548,1324114368224616471),(1549,11289920815357093109783),(1550,7708226811039945284971416212938800),(1551,129207314800655),(1552,792729752825872427),(1553,132506923425962),(1554,252569993078367505851036745734),(1555,792729751214448679),(1556,1914089222441812010),(1557,1058466873409659027),(1558,9297816614570505773147),(1559,12470512453119216607250),(1560,76472675437228434505547921),(1561,7637672708777528352904),(1562,6235720156976579199116),(1563,6309507128873035325576),(1564,309515236398254127625273671714),(1565,9297978718315480530976),(1566,6863008500583537827867),(1567,8117288054694580748433),(1568,4787193425972473769899013956673676),(1569,76472675473257231524511897),(1570,8080601732130087682126),(1571,36272091640020210794643508),(1572,132506654679185),(1574,131955221282874),(1575,1121529912375025817),(1576,1693419987324821559),(1577,13208332681419566997542),(1578,16616688715104353277841031299877453839),(1580,1117005969499996217),(1581,9150404814659709632569),(1583,1121530463137374361),(1584,1139514620849135674),(1585,1139540462795194525),(1586,1080962878159519856),(1588,111829881506892948957519927),(1589,72539681625892216029675560),(1591,931005871798895159290219675704),(1592,9298140900131283918875),(1593,968389381894357081),(1594,1117024663345430617),(1596,10604445729),(1597,981883686357368922),(1598,16174899376),(1600,1441249195926708256),(1601,284753715345052498618726211606),(1602,1085494518219399344),(1603,138548129792113),(1604,8670987639219748421766),(1605,1094495120403980427),(1606,981871590654828571),(1607,119857371365409),(1608,102264782405665),(1611,1058470171944542355),(1612,626446022704158281875865084041),(1613,10604478497),(1614,113260301500449),(1615,1139531116342124698),(1616,126454441230369),(1617,711649014735487009),(1618,101553901269621717048877067),(1619,9335169515515353694236),(1620,203417369329699),(1621,2454448890835900699883448677187600),(1623,133605830647955),(1624,10201727009),(1625,113812742463633),(1626,120960977617035),(1627,1090001416717295830),(1629,14020088508102268911675),(1630,128653464518689),(1631,131955221053473),(1635,6174736416),(1637,9187573055923462799541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffa3fec2a30c15 0x2c3201bc037069e 0xb140ad47ff83ee 0x15961d2856490a7) (w 0xc6e2c9831b091d 0x101c2c9c3a5090d 0x22ce40c8815103e 0x1a0a503ca670be5)) (q (w 0x3c40528425007a 0x5e400a8a8d0d82 0x46c31d88cb0c2e 0x269a341ccc70736) (w 0xc4401d8015041a 0x232c30b863b02f2 0x1a32360c7d90cda 0x232a530c45b08be))) (q (q (w 0x29ee1be89ff93fe 0x4c11582ad134d 0xda404f810303ea 0x281a04fc17b020a) (w 0x168447e41f58656 0x95c12d82f0855b 0x2572178c36706ca 0xf1c1f348fd87f2)) (q (w 0x281e0c687c8934f 0x14aa04fc09f06c9 0x21943db463f8c7e 0x20ea540c0fb0882) (w 0x4ac41b4ac585ca 0xf43004adb90f6 0x2bbe13e88d295cb 0x25165d4894517c9)))) (q (q (q (w 0xdb41b885251091 0x146c19281849603 0xd3c41c82e50692 0x213434683570f82) (w 0x208c52487eb1112 0x704453846708d6 0x208c45382e51492 0x1fc4b44b0386a6)) (q (w 0x22ec0958a26961b 0x289c1d8887c944f 0x289e1f383a31492 0xec406989d110f9) (w 0x23dc51384710efe 0xf9c3ec8ae712ce 0x208c03f8a491606 0x1f041a7883906a6))) (q (q (w 0x14bc1104a2786ae 0x8861298055046e 0x15e42bb838703d2 0x9ac47c83e707d2) (w 0xd4c1a78a271142 0x1d6a0f4ca7900fe 0x32ea0f4c1e907f6 0x327c24788a9092e)) (q (w 0x1e844df83ff1136 0x46408d887d0886 0x1f0438f82d501c6 0x29241a983571046) (w 0x104a11bc3e906ea 0x14be2208443084a 0x11c43bf82e30a35 0xd4c4118bfb0f82))))) (q (q (q (q (w 0x22823bfc80b0656 0x2fac12a83f11462 0x29ec44982d30cee 0x208c3bf886f01c6) (w 0x2fec3e0880b06a6 0x2f923bfc4591492 0x10bc2d747a1969e 0xcac0fa88938bde)) (q (w 0x8da513c2d30e46 0x232c39188f70d6e 0x20e453c82d315ce 0x208c071867c846f) (w 0x8dc031880b06a6 0x8de5fd87c11492 0x8dc581c3f110bd 0x21bc0f48b02846f))) (q (q (w 0xc940e141e9846e 0x253c306830f046f 0x5e406c80df00d6 0x2b9c30c88f70c76) (w 0xfa401782209607 0x1fc2bc857707ce 0x1eaa017c35304d6 0xbc53c422194ae)) (q (w 0x5e2587c1e91142 0xb84193816b82d6 0x2dcc47b80df05ba 0x2c4e573867d15d2) (w 0x265c1f384170db1 0x21bc43e811913f6 0x23dc07187ab02f2 0x1f045248ae70cfa)))) (q (q (q (w 0xc9430446d997f6 0x21be0b98175061e 0x18ec340815d12ad 0x2b9c30c894f10de) (w 0x95c1938b7290df 0xb4c33b881710de 0x213436c806500ce 0x1f0452487eb1112)) (q (w 0x5740bc46d997f6 0x2b9c33e88f701be 0xd9412b83250c12 0x1fac444884d06d2) (w 0x292440b8bfb0f82 0x37c12b816a92af 0x2b9c33e8b1311ee 0x1fac444884d05ba))) (q (q (w 0x255c5fd87c11492 0xd4c4118a49102e 0x208c36c8063169e 0x1d6c41c8a7906a6) (w 0x86c29e416b961e 0x79c59343c18782 0x137c2a68539078e 0x91426646d99396)) (q (w 0x7aa36cc6d90eb7 0x2c3e2f78957845e 0x229c3bf85df0b3e 0xb6c0f982dd05ca) (w 0x19dc3918beb17ca 0xb4c1958a490fd6 0xd4c41186d91152 0x29e4290885f1142)))))) (q (q (q (q (q (w 0x4645db887c8bbf 0x8bc18885650a52 0x2b9c30c822b044a 0x21ba294c7d90de2) (w 0xc9c170806b00da 0x19dc1b383691626 0x25ac454456585a6 0x19dc58181f317ca)) (q (w 0x1f042b2825505a6 0x22243f58a4917f6 0x31f424846d9909a 0x464095887d0eff) (w 0x9543f285290db2 0x29245fd87c10aca 0x14a642688890fd6 0x7cc165830306c9))) (q (q (w 0x14a441146d983da 0x177c44d880b06a6 0x7a4450816b10be 0x34c4e8416b9072) (w 0x14a609e816283d3 0x177e071894d1209 0x252c6638a51087d 0xdf42b747eb83fa)) (q (w 0x47e08f88788adf 0x1f62411c3bb0a71 0x1f043dd897d1722 0x20e61fd8bde8f83) (w 0x2ad2426c49b1255 0x2092179c2f30b6e 0x252c0fe485f86a6 0x226e28c8b7090fb)))) (q (q (q (w 0x2802450c2691739 0x133a453c0870712 0x327c64d494d88c2 0x28062da859492fb) (w 0x2f1a524c3cd196d 0x2f42284a518366 0x1ffe27287fe9607 0x2902589c5590bf5)) (q (w 0x6a45344a4186de 0x2a0621a8a8094d3 0x2a12201c36f0805 0x6744f64a858366) (w 0x2c0e05a8b0293db 0x2a3a590c71f006d 0xe44824b2788e2 0xdd42214b3b826a))) (q (q (w 0x11842ff4b4587d2 0x17e41e68b388bff 0x2d4617287ac969f 0x115c0a3838d037d) (w 0x2d7e20a8c8b17e6 0x277a5b0c06312d1 0x464603432f865e 0x1e3a4efc4870902)) (q (w 0x125c2528491125a 0x3e42cc492d88f2 0x15dc119857081f3 0x2062119c32d0a9e) (w 0x3225b5c77501a6 0x5b2064c7c518e2 0x1160ab8153008a 0x20aa0a9c23d02cd))))) (q (q (q (q (w 0x8f63d988550256 0x87a2c9c12b0b25 0xfc411e4b719806 0xa4c2ce4b7f95b6) (w 0x12c0ab42938832 0x62c0b48c9a8097 0x2e4e5a887c29723 0x228a562cac51021)) (q (w 0x1a0a5cac82105ca 0x24c4e44683893a 0x2bc11f89628127 0x2e6e16e81849733) (w 0x21fc5cec2e517c9 0x1efc12f873e9747 0x2ebe0768aaa975b 0x16ca5d8c49b10c5))) (q (q (w 0x3b405f4bb580c6 0x1e3c19b883c976f 0x16e450b497192e2 0x1160228166977f) (w 0x10f25d8cbb110a9 0xcac46c4bc786fa 0xcac13e88a891b3 0x1eea188c3110626)) (q (w 0x1c6a454c81d01c6 0x69c089471b8b6e 0x2e448f41138062 0x2cf445440b98176) (w 0x12f421f843d0632 0x188c2674b3d887a 0x24a411786088c47 0xd9c1b281f30be6)))) (q (q (q (w 0x2f461128a50979f 0x2f7e187830d007e 0x68e3c283290345 0x2c4a154c39b0551) (w 0x99c5594b13895e 0x3142944be984c6 0x114427c829a8a53 0xa6e07b82f708aa)) (q (w 0x22725f6c3570f7d 0x1e3a4e3c81f138e 0x2f2c417811d17ce 0x287650e81769797) (w 0x1e4a5f3c5b51425 0x13c1e94bf18652 0x300e61e88189803 0x1e7a602c26904c1))) (q (q (w 0xaa0c6c7bf031a 0x231c47783e9009e 0x136626c84ec8057 0x13ba57cc00515f1) (w 0x13fa0fcc1f903de 0x2bc3238be70572 0x301e26d8cae97cf 0x30261b4890f1921)) (q (w 0x303641a84d31065 0x10c259fcb3f103d 0x1a7c1ef439f873e 0x30460438a788863) (w 0x2f9a511c4151445 0x15345974be79732 0x1d640ca87be965f 0x312e2d084b6987b))))))) (q (q (q (q (q (q (w 0x219a62bc12b090d 0x138c43a888916da 0x19443de486789d2 0x1ca2444c7bb0f6e) (w 0x16d45a74729804a 0x2db66088996969f 0xed402d805500ad 0x7d202ac07511e6)) (q (w 0x12ca02bcba50ad2 0x16e4f38cc70b92 0xbb417785cb054d 0x206c40986c0854f) (w 0xa840d980a3058e 0x163c45b863b04b6 0xa861958ba513ce 0x2d7c0a3814b14e1))) (q (q (w 0x1c40c445c997e6 0x60c4fd41398272 0x22a0c1c4150b92 0x265a2e4cb7d16f6) (w 0x32e54a80cb165a 0x15442bb8247043d 0x87e61183b30a9e 0x2dd22a8c4190b35)) (q (w 0x106418f459b8a32 0xc7e2da8a010b2e 0x25a209cc1a50271 0xc7c05740898112) (w 0x3e607c85e0834b 0xc7e22684f50569 0x166427a80b508ad 0x13d414945958b2a)))) (q (q (q (w 0x16542ea844d063e 0x6dc58a87e2863f 0x1c54513444d8366 0x24cc0c285810b2b) (w 0x1bcc2a0817f0a4e 0x1d0c57386190e6a 0x6142ca45cb8656 0x22dc0b882cc8b2b)) (q (w 0x19fc16e827517ca 0x5c61958ae70cd2 0x9d60c283f70d19 0x311c2b645e182e2) (w 0x149c49985cb0b02 0x1cd4379861502fe 0x1d0c2178ae70c32 0x5fe2a081f50656))) (q (q (w 0xb840bf839d15d5 0x1cd430a890f0ada 0x1d0c2178ae70cfe 0x5fe2a081f50656) (w 0x17842e5c3570f85 0x213c3f7817f14f2 0xcac3a1842f1116 0x20ec44e854103ea)) (q (w 0x5c42e5880c8bc3 0x5720b8c83b0bc2 0x172e0bd817700ce 0x17860d981b70a4d) (w 0x29720b5c34f02d5 0x18565198cc70932 0x49431d80a5090d 0xb32406c8cb151a))))) (q (q (q (q (w 0x19a4069863b060a 0x5ac40548f395ce 0x102406d817c82d7 0x102624b85c082fb) (w 0x2b443a182ab13cd 0xb944f342ab830a 0xe743ff480b95a2 0x119c15788e0944f)) (q (w 0x24e42e7822b0736 0x19dc0fe88c306ca 0x119c663439b85a6 0xfe40e18c0b0d96) (w 0x19dc49287e104ae 0x21c1f548e185a6 0x1a2a1c4c3bd0712 0xc1434043eb840a))) (q (q (w 0x279a345c63b13ce 0xe8c5154a338b8e 0x327c25683ff0922 0x2cec0bb4a2b8232) (w 0x2bae2d0874294bb 0x2e92015c3870055 0x2f92596c25f032a 0x1f62362c32b0d8a)) (q (w 0x136c5c44b3b92ce 0x24bc23e837696bf 0x2dd62d0827d1242 0x120a55ccab902d5) (w 0x257221cc4c90872 0x1da463c44838932 0x1da65a7816a8993 0x5aa5a7c53f03e9)))) (q (q (q (w 0x1a440a4a6f94de 0x1a44304b7d8e8e 0x1b940ad4c118eba 0x16762ce816a9847) (w 0xda4a7c94f0619 0x247c0b54c4781c6 0x31760148962923f 0x2dca57ccaf902d5)) (q (w 0x319e41b8901031a 0x22dc25887231609 0x332c2e44b0585a6 0xf642424c6d948e) (w 0xbbc4d78c1c98ef 0x1a340c2836305da 0x31f65438576983b 0x2fa263fc89b14f1))) (q (q (w 0x243c3d74be98332 0x168446f490f8f8a 0x4940be4c8b880e 0x20dc554883282fb) (w 0x9f416e8bde9927 0x1cc52d4c9583e6 0x25964b2816a94b7 0x5aa18bc3170f85)) (q (w 0xa340b54415882a 0x16de2db816a851b 0x5aa2dcc5b902d5 0x16640b545978b2e) (w 0x136e26d816a8b33 0x5aa2dfc57d0b7d 0x15f4270490b9216 0x16462c8816a89c3)))))) (q (q (q (q (q (w 0x108a14cc57d0531 0x16d40b544238afa 0x10862be84208b6b 0x5aa20dc41b02d5) (w 0x15f414e44198832 0x27ce4f9816a853b 0x27f226fc57d09bd 0x2adc0b549fd8afa)) (q (w 0x258e4b1816a956f 0x2dba5bbcb7702d5 0x23240b54b6f8afa 0x2d6e5ad816a9193) (w 0x5aa456c8ad02d5 0x15f45d04b7996f2 0x1a5634a816a9743 0x5aa4c5c57d1315))) (q (q (w 0x29c40b545e98bd2 0x6060c0816a94e3 0x5aa51bca3702d5 0x2a3c0b5496192c2) (w 0x2e1e5c3816a951f 0x5aa59ccb3902d5 0x27740b54bdb97b6 0x2eae5d5816a93bb)) (q (w 0x5aa5dccbb902d5 0x2bc0b54bf397e6 0x191e323816a815f 0x5aa32bc65702d5) (w 0x1cbc0b548099012 0x28262be8a088e5f 0x16f2148c29102d5 0x15f452445bd8afa)))) (q (q (q (w 0x2d362be8b4c9493 0x5aa0e2c1c502d5 0xa40b54cad995e 0xad615a816a8053) (w 0x297a5d3cba702d5 0x15f42a34a5f8afa 0x107e20f816a8a8f 0x5aa19ec57d0679)) (q (w 0x4c40b549d793ae 0x2806500816a8263 0x5aa55ecabd02d5 0x15f458c431b8636) (w 0xbce179816a9633 0x5aa59ac57d1669 0x15f43e04b27964e 0x2e665cc816a8f83))) (q (q (w 0x5aa05cc0b902d5 0x2efc0b544ff89fe 0x1c6e38d816a977f 0x5aa188c57d0621) (w 0x6940b542938526 0x15462a8816a834b 0x5aa603cc0702d5 0x15f443341838306)) (q (w 0x3e607c816a8afb 0x5aa433cbe702d5 0xc7c0b54a0d941a 0x288e511816a863f) (w 0x5aa5afcb5f02d5 0x31b40b54be798ba 0x5ae627816a98bb 0xc9c185822506cd))))) (q (q (q (q (w 0xb8416e82c70c12 0x20da185c6190cfe 0xa6c48e4c4f9202 0x32be2698b1498db) (w 0x2a65bc2e313cd 0x30a2133c26704c6 0x21fa614c73509a6 0xcac2f74cb988c2)) (q (w 0x33061ff85929977 0x5a2661c95b0be5 0x29620abc0ad02ae 0x126413a4cc58a0a) (w 0x2ba44f38cc7064a 0x332e13e86809993 0x125c6634ccd85c6 0x2082668c459199f))) (q (q (w 0x128c40c8275169a 0x1ce466382ed093a 0x1f2c40d882513ce 0x204419484591026) (w 0x2082669c78d033a 0x1ce417582750ce2 0x204c3e5881b13ce 0x128c24b819d0652)) (q (w 0x11c43b5878d1022 0x6746638a7d19a6 0xbae413878d08b2 0x1e3422c819d1291) (w 0x11cc175c2eb0947 0x1ce624b88210ce2 0x1ce41f88b191029 0x127440c849705d6)))) (q (q (q (w 0x12a45d042eb8f1a 0x6746634739876e 0x67622c82eb0f1a 0x6760ce84a3104d) (w 0x5a2175c87d01ad 0x128e0ce81450796 0xcec05883cb02c9 0x5145c582f50946)) (q (w 0x1dac0c98ccf033a 0x2b2441040b188b2 0x2bac0cc8b730b9a 0xc8c1a188271702) (w 0xb4c40f81690e32 0x20941db83c90796 0x116423884ab1416 0xbd6058819d028a))) (q (q (w 0x282c21083cb0bb5 0x2c417a89fb0956 0x29b2058c19d028a 0x4a40bc82f5807a) (w 0x331c1ca84830c02 0x185c17580db01c2 0x2a040cc88cb151a 0x206c01b88cb0d6e)) (q (w 0x1eb422c88130f96 0x43c04844219032 0x2b40b6807b0947 0xfec40a874700c2) (w 0x1b845b3882107e2 0x24446638827092e 0x116421084710332 0x1ee40c87ad033a)))))))) (q (q (q (q (q (q (q (w 0x17ec2f383d11651 0x67423b8343095e 0x1ec3b581931876 0x1eb422c80b11032) (w 0x1eb40cc8cd080f7 0x134447885fc815b 0x1a3421388df11ae 0xc9c31e86110d22)) (q (w 0x15ac40e881506ce 0x206c41088e907e2 0x19dc40888130f96 0x331c46586b705a6) (w 0xbbc176839d08b2 0xd9a058c8250b8e 0xfdc13a868d171a 0x1604515881887a3))) (q (q (w 0xc9c2c7830d0256 0x25a43f64421841a 0x205454080630bfa 0xfb41ca8479120e) (w 0x1844364868d094e 0x274c40f84210c82 0x168441383d11042 0xbb4177859f0b46)) (q (w 0x1f2c40d85d30b9a 0x20440ce81591026 0x185c38c8677104a 0x7f438488cb0d6e) (w 0x1cd43798ae70c32 0x6641698459198e 0x2b7c57443d18f5a 0x28cc2e3868d064e)))) (q (q (q (w 0x2cfa210c5a30b4a 0x209c27588df1236 0x1a3460a8b49084e 0x206c31e86110dce) (w 0x1c6422c88130f96 0xd9a253c56305a6 0x2c4253832713d2 0x108440082ed05de)) (q (w 0x331c1e88503073a 0x209416986770332 0x116440987cb1036 0x2b403d88110f5a) (w 0x2b61f88a9a80f7 0x624048805901d5 0x11bc1ab87f68163 0x17e410182fe87a3))) (q (q (w 0x58407581130222 0x2c402c813702be 0x147a04bc0970122 0x2aac4d88203040e) (w 0x4dc3e68c311886 0x1c403b881501d6 0x26c203bc09700fa 0xcc09b8c311886)) (q (w 0xd2a03bc0770062 0x9cc2cc40978472 0xf443d088268163 0x26e43fb40eb9022) (w 0x44e1db8ba68223 0x4de33c895b0bdd 0x28b20afc3f31525 0x238c39a41618ab6))))) (q (q (q (q (w 0x2fd430187ae840f 0x20ac19489e685ff 0x214c116434b8f26 0x190430887110dda) (w 0x173a210c2dd05c2 0xb2a237c2e51586 0x1eb2253c2cd1832 0x147e40888190442)) (q (w 0x326a2c0ca870aad 0x11841f245a3895e 0x176e3348ae68b8f 0x2fca2f3cbfb18f1) (w 0x2e1a348ca71195a 0xc6e3488a6f0636 0x8c5be81ab0121 0x334031845713f2))) (q (q (w 0x1eb41e8817702f2 0x133c366814b0c66 0xf3c5478b2708b2 0x4640a2814f146e) (w 0x10541e88ab717e6 0xc6c25484970d22 0x5161db84dc8047 0x8c20a8457071a)) (q (w 0x18ec3d6414b974e 0x52c06683d101fa 0x3f620a848f0232 0xe4427a85710859) (w 0x115c5fb83b1102a 0x14c07e87cd0166 0x8c20a8ba7091e 0x2c62cf80b08167)))) (q (q (q (w 0x20441988989061e 0x12a43c6882707a2 0x186420a81190956 0x11641e884cf0dae) (w 0x10544fd80b3092e 0x28d44f740fd871e 0x8c20a866b09ba 0x52e07e8a0d151e)) (q (w 0x52c01184db152d 0x1eb20a5c41501fa 0x1cac47b878b0306 0x33424b83d10be2) (w 0x12ac3c68331141a 0x8c26e84a9104e 0x331a0a7c0b301fa 0x9cc04e87ad100e))) (q (q (w 0x53c2cf859901f2 0x204c3e5881b1022 0x283424b841507a2 0x209c255878d09ea) (w 0x22b401184dd0952 0xe3c0a580b301fa 0x153c26889ea8047 0x7f44fa8b89013b)) (q (w 0xfc44108b5f103a 0x3e62a68bb88167 0x207426d8b890859 0x8c01b80b306fa) (w 0x3f63758b488167 0x3f20a5c40711ad 0x204c40d8c0b1702 0x1dc03d40fd904a)))))) (q (q (q (q (q (w 0x11dc0ce84af0352 0x26c413780ac80ef 0x1c942ac85fb068a 0x67425783f11042) (w 0x4fc0a187cc815b 0x6a453483dd029f 0xfcc410874704d6 0xf44663849707e2)) (q (w 0x38448a418388b2 0xfe422081790d1a 0x1d1c1ba80630942 0x22fc1f183e7104e) (w 0x60c40a83b1166a 0x67440987cb1036 0xe3c40887ad0fee 0x7f44a58cc708ea))) (q (q (w 0xf4401b88cb0c2e 0x2b9453641ab88b2 0xe5400e80db12ba 0xbac11084990256) (w 0x259c0d588191502 0x331c0fe87d91296 0x1f2c40d8459006e 0x20443d683d11026)) (q (w 0x18fc40f401d871e 0xc4c24388f50b0a 0x1ac01d803d102a 0x1f644b3866d0256) (w 0x6ae1e8822100c6 0x180430a88fd0c3d 0x34406781ab0c1e 0x331c11089d10932)))) (q (q (q (w 0xf4440987cb1036 0xe3c40887ad08b2 0x34600e84710ed6 0x2b43078623104d) (w 0x33c40a8b7d00d6 0x5e40bb8011114e 0x1f2c40d8119029e 0x1eb43fb819d1026)) (q (w 0x206400e84710ed6 0x1b3422c83d101a2 0x2b6465861705a6 0x9ac2bb83c91415) (w 0x20541d888be819f 0x33e067882107e2 0x20541d88bbd07c5 0x2b4067874707e6))) (q (q (w 0x7406888190956 0xac200ec7f7033a 0xf8c1f3814f088a 0x205408483b1114e) (w 0x1fdc0ce818300f6 0x331c24b847708e6 0x1ee22c83d1003a 0x18c03b83e716f9)) (q (w 0xe3c40887ad0442 0x1ec40c8911104e 0x2b61e88459003a 0xe8c47e880d0c01) (w 0x209c03b80ad0e8e 0x24440d58499002a 0x1ec40c822113a2 0xe3c408801d198e))))) (q (q (q (q (w 0x1f2c40d84590f5a 0x1fdc1ab83d11026 0x1de38481fc803b 0x319203dc7051895) (w 0x28c423940ad8a2e 0x1abc15e85c8819f 0x3461348265182e 0xd8a084c2e506c9)) (q (w 0x17320a7cae70cfe 0x113c2a44183873a 0x17ac1bb419d89aa 0x9f4203892f14d6) (w 0x99653389f08357 0xac608489271299 0x173a15ec5411851 0x11840e043138a16))) (q (q (w 0x1d4651431b85ca 0x252c5a243638aae 0xed41f1438f83fa 0x3345ae867c879f) (w 0x124029816487f3 0x14e1a088ca8093 0x3fa1a0c1a91441 0x3fe51e80b70e52)) (q (w 0xfa2216c8731155 0x19d2222c0ff0896 0x111c05b83cf118e 0x326a1e7c0ff0896) (w 0x2da2024c18b0092 0x1f4426981fd04fa 0xfe2223c7170daa 0x3fe07f83cf0896)))) (q (q (q (w 0x2dc222802506c5 0x13ec223402581fe 0x3fe1aa8024816f 0x1f341a880b70b2d) (w 0x110c01b40b7837e 0xffc06683750896 0xa564cf8294879f 0xfa446586b7079d)) (q (w 0x9601280ff030e 0x5a207fc4230051 0x247202ec05d131a 0x168421641878a32) (w 0x104a1e7c5cf0ba6 0x14c21280a915c6 0xe4036837d14f6 0x303a1fcc67d0c76))) (q (q (w 0x9944f38b73085e 0xe7c08244138e86 0x2eb41b341038206 0x11165118968873f) (w 0x112e42080e312e5 0x1f6437889951601 0x1a4218444f8a42 0xdac1ab87b11196)) (q (w 0x113c135874b06da 0x11ce1a887b0889f 0x113e41f844f14f1 0x1f6437889791601) (w 0xac22544f58a42 0x15c4281893908b2 0x1ec427a884f05ca 0x2c0429f88cb0d6e))))))) (q (q (q (q (q (q (w 0x148422787d90de2 0xd5c3d844f586a2 0x1adc31480e309f7 0xdc413e858d0e16) (w 0xc141b2451986de 0x152654f81990e3e 0x21440cc8c81019d 0x213c2898c1717b6)) (q (w 0x19a42a482db05ca 0x18a435c867f11ee 0x14645fd87b101c6 0x13d453c8829086a) (w 0x18c50d88428a33 0xdb41f48199158e 0x1464420838706de 0x13d622784f51052))) (q (q (w 0x210427a80890f61 0x113e2278a790a32 0x11ea27ac34f1051 0xcac196849b0416) (w 0xdbc26d86911086 0x2faa23dc34f1052 0x14661958be5192a 0x1634386867f0c32)) (q (w 0x21141b8847b04fa 0xd3c41482c306de 0xda223dc44f1092 0x25922a4c2e50ee6) (w 0x264c266824513b2 0x2f0442785490cee 0x20a423d88510a9a 0x21241b78371069e)))) (q (q (q (w 0xdc44ec447b889e 0x2d7c414857186de 0xd3c41482d51086 0x1ae435888f70e0e) (w 0x11ec42080e30c52 0x11ee22788490332 0x17ae1b7836d18ad 0x14a03bc0770ae1)) (q (w 0x11ec3fd457181c6 0x8ca239c47308f7 0x136c56786158396 0x113c424835708e6) (w 0x21242a7847b0f62 0x18845a3444f889e 0x1dc22744738a9a 0x113c1a88828889f))) (q (q (w 0x23aa227c47b0f62 0x210a23dc4150956 0xd3c4df882905aa 0xdbc1b585df00c6) (w 0x17ac4df88428bbf 0x18a63d8834f1052 0x18a403f81950e95 0x1ac447b89670bbe)) (q (w 0x1ec407189730d72 0x1d2a2efc84106ae 0x1a428186299472 0x1a7447183df09da) (w 0xdac07189730d6a 0x211c420837106da 0x177c41f84fb089e 0xf7c03486288bbf))))) (q (q (q (q (w 0x210c3c8847b107e 0x2a3433f85eb140e 0x1cd434e88cb15ce 0xd5c3d8836d06d6) (w 0x140c2ef834f1052 0x1a410384ec80d3 0x113c423837106d6 0x11ee2f584fa80d3)) (q (w 0x1fec27a807700d1 0x140c48e897280d3 0x27d427984ed0592 0xb8c427876f03fa) (w 0x211c1b8836b05ca 0x1a443e82db089e 0x27d437982d680d3 0xdb41b581fd0e6a))) (q (q (w 0x2124227884706e2 0x6643d8406980d2 0x1de03b882885af 0x113e4218b3b0bd5) (w 0x17aa279c34f0ff5 0x1a4422744f5951a 0xb0c26e834f1052 0xfec3a5444f8ff6)) (q (w 0x1a442587fb12aa 0x113e3fd84fb089e 0x1ec22efc3570ff5 0x113c42085df0ae2) (w 0x1da1b5c36f06d6 0xdae1b5807789e6 0x20fa1b7c44b09f5 0x1a4425836b07e2)))) (q (q (q (w 0x301c20d89ee86d7 0x1e441918c628897 0x1ec40cc8a070212 0x113e3fd82e506ae) (w 0xc8c16b856916e5 0x113c4278b3906ae 0x19fc3798b010a7e 0x13cc4148ae70e6a)) (q (w 0xb5e034884b0ff6 0x232c41484f50f61 0xdba227c34f06ae 0x1adc23d88430d22) (w 0x20a426d88cb151a 0x1fec1b58077069e 0x113c421436b8586 0x1bcc517885105ae))) (q (q (w 0x1dc1b588490e6a 0x1a4425837106da 0xd4c40940698ff6 0x2f32034c7fb00d2) (w 0x116436240778b6a 0xdae4bb87d885af 0x5e20f0c1e114f1 0x2f5a1b6c06b0252)) (q (w 0xddc34082eb0b3e 0x1de014807686df 0x65612f819515d1 0x65e27681970b19) (w 0x1ffa12fc8c102f1 0xdc62e985d10b4a 0x542227c41713f5 0x27ca0a8c491139e)))))) (q (q (q (q (q (w 0x290421f447b877a 0x13d628b8abc89e7 0x119c13ac06904e9 0x126455344fb864a) (w 0x1c8401b457180d2 0x165a2efc375070e 0x136c24945978b4e 0x17ae17289388b4f)) (q (w 0x20424d865d104e 0x21fc2f588188103 0x2f742bb40818102 0xe8c040818b171e) (w 0xcb434a854f16b6 0x206464850309b6 0x22d20c0c5d50301 0x2042a685fb062a))) (q (q (w 0x105407f81810d2a 0x78c01081dd07fe 0x232455c8457065a 0x9c0cd845912d2) (w 0x136c0028b97071a 0x2b3c0ec89a88043 0x9e27c891b08ba 0x24a040c43308b9)) (q (w 0x1454104820504a2 0x2af40408acf1352 0x167422b828d004e 0x6ec20c82930522) (w 0xecc1e583bb17ce 0x169c196855316b6 0x2dda013c02109b6 0x86c53c40818832)))) (q (q (q (w 0xcb401080810376 0x7fc049408189b6 0x270400584f503f6 0x14cc2a7871b09b6) (w 0x11c1dd821912d2 0x20426d832d1382 0x71c5b84047804e 0x2af4146824f03ca)) (q (w 0xa4c148831f0b3a 0x20402381bb0832 0x9c26d832d0042 0x9e1a887be8043) (w 0xe409280191635 0x19f431d805308be 0x11e034840705d6 0x142427683970b99))) (q (q (w 0x24e5978b248103 0x1f7a07fc3470485 0x6060d881b718a6 0x120a0e3c4a90ce1) (w 0x185c1f6836d02ea 0x76603488cb198e 0x2e52049c0930465 0x254c0bb41dd8cae)) (q (w 0x109424041e3859a 0xac23888f083cb 0x81662789e683ff 0x8940f98c5505b1) (w 0x814633861704f2 0x232c31d88b70b1e 0x20dc3df88870fce 0x1a40c68c4f0f3e))))) (q (q (q (q (w 0x866071863a8413 0xb1c45b423390da 0x313c41b863b040a 0x93e2388a0c8487) (w 0x29e41a982431041 0x6343df814d0232 0x27ec0a6c147027e 0x1efa146c41b031b)) (q (w 0xa4e5fd82918332 0x27fa013c199004d 0x2f40c642d987b6 0x2ff40e9860c817b) (w 0x1a40718a9f05a2 0x8264e18208862b 0x21b41ff80e3071d 0x2a8c1ab87bf082e))) (q (q (w 0x19f21c7c063063f 0xc7c03f838f187a 0x1efc1a9882101c6 0x29e420b886d06ae) (w 0x5c0cc867c863f 0x5740fe866505a2 0x1f9c17082dd0c12 0x1a441b87bf110e)) (q (w 0x2264106827d1996 0xc3c186883713de 0xa3413e80cd10e2 0x327c452832b17f6) (w 0xe3e41b814d063e 0xb8c06981911289 0x2fc062877d0323 0x1efc41b828d071e)))) (q (q (q (w 0x327c45280bd17f6 0x2fec104814d063e 0x208205ec28d0136 0xd3c05e80bf947a) (w 0x19b455040bd94f2 0x25fc16c414d8c6a 0x18ec33e812700da 0x26c0cc820980d2)) (q (w 0x2f442e88870fce 0x21b40718a7d106e 0x53425c428d8f7e 0x2fe14680be829b) (w 0x2fec05f84170319 0x69c03e8188817f 0x63619182fc80fb 0x20dc56d827d03c5))) (q (q (w 0xe9459b8b14834f 0x20840cc8232851b 0xc7e5fd87bf147a 0x133c2bf82a50ae1) (w 0xe5446186cd0ba2 0x130c43586370c66 0x2e540cc838f8e3e 0x31d44518821110e)) (q (w 0xa941ce8570872f 0x17442e984cf0afe 0x18dc31988c30d9a 0x20da152c17703c6) (w 0x9cc48582af061e 0x167c1ce85990ae2 0x19b446185d10ba6 0x2400286350c6e))))))))) (q (q (q (q (q (q (q (q (w 0x228c18f8419110e 0x1605f887b0936 0x5d4351836d1949 0x1a424c84830d0e) (w 0xf6c1ce893887b7 0x5e443d88870fce 0x21ec45182a5000a 0x2fec3df8887017e)) (q (w 0x331c5ca8a3d1042 0x2fec3df8199147a 0x10960768450800b 0x106400284591172) (w 0x254450e4005863e 0x64c234846d0936 0x3b448f877d114a 0x116422880cd016a))) (q (q (w 0x1efc43d88870136 0xc7c20c843517f6 0x2ba05ac005017e 0x15fc24b88a5031a) (w 0x5dc31986cd099e 0x10920c6c19301a6 0x2d40c6877d08e2 0x208418f8419000a)) (q (w 0x1efc05f887b147a 0x10645db400597f6 0x60348000816b 0x183a18fc0690c19) (w 0x1a44dd443380d2 0x11a603486c688bb 0x1b2a236c0690d11 0x1a44ae448180d2)))) (q (q (q (w 0x130e034868c8973 0x18021b9c06906e5 0x1a430244ed80d2 0x13e6034873689eb) (w 0x26ba284c06912bd 0x1a449d457180d2 0x169e03486bc8b33 0x1fc22eac0691229)) (q (w 0x1a458545eb80d2 0x18160348c0a8c03 0x5d2306c0691829 0x1a40ae417580d2) (w 0x4d6034813482bb 0xa1a307c0690df1 0x1a449a428780d2 0x18ce03489ec8c53))) (q (q (w 0x1b02335c0691509 0x1a4437468780d2 0x27e034809e8d13 0x29822b2c0690ac9) (w 0x1a4341468d80d2 0x187e034861e8d07 0x188a154c0690551 0x1a40bf462380d2)) (q (w 0xa9e03482a682ff 0xe6a2e5c0690b95 0x1a4470439b80d2 0x1a760348a5c8d2b) (w 0x253a351c0691871 0x1a424146b180d2 0x1ad60348c1c8907 0xfe235cc0691991))))) (q (q (q (q (w 0x1a408143f980d2 0x40e60d82ce80d3 0x1b6c041c08314f1 0x1af64b48a430832) (w 0x2c640080b10d01 0xba180c3010bf9 0x5bc5e5402f869e 0x63e0c78682869f)) (q (w 0x20e1df808307cd 0x22721dfc11b0b1d 0x227c40f8835173a 0x20c6158c888d07) (w 0x1b064e78083037e 0xfb4157822b0ffd 0x200449c851b15d2 0x209c17287f30332))) (q (q (w 0x1b2620a848e8d8f 0x1f12365c4ed0971 0x81c52c46d58332 0x153c526821e840f) (w 0x1b861ca8a40843f 0x17461728a110ba1 0x28c216cc2d90cf9 0xbbc30446e781a2)) (q (w 0x24945b98ae9066a 0x148a37cc2d30cee 0x5d45f645238752 0x221c41b83250c12) (w 0xfc18747058fce 0xc436d4721861a 0x6a408a8117018a 0x22dc163863a8e57)))) (q (q (q (w 0x35606a83668e6f 0xc9c47187090841 0x1cd40fe8ae909a6 0x22641a48ba516e6) (w 0x69a1b3c7e7110e 0x17f23a5c2e301a6 0x9f4435876b92d2 0x29423b7cadb106e)) (q (w 0x2bbc11083270076 0xb74170827d116e 0x83c36c86888ee7 0x2bbc11086770cd2) (w 0xd9c3c5c2d315ce 0x22643f388871122 0x21743c585648f23 0x1f9c443879103fe))) (q (q (w 0x279a3c5c4e11132 0x1df443d878b064e 0x17f40d380df0e96 0x20dc13e8adb10d6) (w 0x2b6c49788368f17 0x19439587588f63 0x3340ba8471006a 0x5e438f81770bfa)) (q (w 0x1824395ca570fce 0x221c16d82e1172a 0x1df456d82c30fce 0x313c19383250e96) (w 0x1caa3acc8370f62 0x221c3f3860915b6 0x12bc5ec472b989e 0xbec63286570f16)))))) (q (q (q (q (q (w 0x313c191872b05f2 0x1cae41b832b114a 0x1cac3be874b0cad 0x20dc627832b114a) (w 0x4a4034472b8646 0x5dc2d984cf0026 0x189c30b86d3020a 0x1822009c0d30326)) (q (w 0xef4360406989da 0x6643d741059686 0x326c019853a82ef 0x62c134855718f2) (w 0x117c22d83a68327 0x754203817d098a 0x2a3435b861706fa 0x10c4465417d9196))) (q (q (w 0x86c57e41d586fa 0x9a64fb88208437 0xe9e24b85fb0c5d 0xba617480d303c5) (w 0xba2218c03b0c3d 0xfcc32a42e984fa 0x278c48b8108898b 0xfb40ba84828b67)) (q (w 0x1fcc446861706da 0x1ffc2e7474b8936 0x2dcc31882a88fe3 0xaa649f8cc70a36) (w 0x103426183ab0865 0x18ec2588485002a 0x232c546811d1262 0xf4206869a823b)))) (q (q (q (w 0x218c5d888fb0962 0xeae4658a8d0fa6 0x842206c3451625 0x221a108c17900da) (w 0xf6c108463187e2 0x3a2108c63b02f2 0x1eac45d806d09ea 0x126c15640e986da)) (q (w 0x76423384b887b7 0x232c30b836d02ea 0xfb41f882108d37 0x8464658a8d0c2e) (w 0xc9419381ed0ca9 0x1fde0848349121a 0x2b62131c2630aad 0x176c30147fb882e))) (q (q (w 0x201e0958b048bb7 0x282a409c4711369 0x18140e148298772 0x44e2558112907f) (w 0x24e2420c41517ed 0x18940734843931e 0x1e453c40e78002 0x1840c580310122)) (q (w 0x31e45fd85571936 0x4fc246403197f6 0x1fa46514079882e 0x189664d803100f2) (w 0x29e23f4ca5b14f1 0x12ac312407380e6 0x25f436a46259936 0x211664d8417027e))))) (q (q (q (q (w 0xc442283b91945 0x31c04b48458c4a 0x211e02c834102d2 0x12ac0b382b302a5) (w 0x328c0628417176e 0x31e4018818b0772 0x328a0a9c5e51936 0x21140a98143027e)) (q (w 0x54e0188c9b0c4a 0x2da0a3c147089d 0xfc41ba86db1712 0x2de1aa81bf07be) (w 0x167c05b83a31415 0xffc46583770d3e 0x6244fd87d500c6 0x2a2413e835700fa))) (q (q (w 0xf4414e800f0992 0xd540d0819f0d22 0x51c01881bf0fa2 0x282a007c1530316) (w 0x62c0798189009e 0x4e40668ccc80fb 0x1b2205bc4c91962 0xd541e880b70956)) (q (w 0x54c007807d1922 0x62403886e8801f 0x3c2f3873d01e6 0x54c0c581470062) (w 0x52409d86e8801f 0xc40a98147001e 0x1c622c802a801f 0x22aa03ec32b1241)))) (q (q (q (w 0xd7466540b782e2 0xd1400540f3925e 0x11c44334139868e 0x32f42f086b48277) (w 0x19dc37f87230de6 0x13a42d685ab0ace 0xb4c39a83ef0042 0x2dd44008939029e)) (q (w 0x11c4231845905ca 0x29e20a3c32b18f2 0xbc53c414980fe 0x59e030809482a7) (w 0x1fc64d818b048a 0x15465141718aae 0x134c15a84190313 0x15b429f8535197a))) (q (q (w 0xd4c0b8825304aa 0x25d455481cf09a2 0xdd401782910a0a 0x1bfc018807f07d2) (w 0x155c0fe89f505a6 0x5c65fd8ca108c6 0x67e5fd8a3d06b1 0x67a0d0c41908a1)) (q (w 0x2334148417182e2 0xd1415f85510daa 0x9ac1318157001a 0x32f426e83a30066) (w 0x22fc0488095134e 0x328c53c807f12aa 0x3c018818b00aa 0x1842318ca108b2))))))) (q (q (q (q (q (q (w 0x2fec0b88c9b0aae 0x1e220abcbfb18f2 0x2ffc53f41718b42 0x14cc29a83bb1946) (w 0x2e0c16d81710a7e 0x179c018818b0a0a 0xb4c38c8c9b09be 0x2fec23185a11942)) (q (w 0x67e2d08cba82e3 0x14fc0b8851d0521 0xb4c39186d5033e 0x5c65fd817708c6) (w 0x91653c835307a1 0x32f4269858904fa 0x118c2d087d90e0e 0x9ac1368ace84a7))) (q (q (w 0x23a428182910af6 0x137c0b884590b9a 0x94c29f85a10aae 0x1b542318723033e) (w 0x5dc65082d30e32 0x1844261417197f6 0x55c1f88c9c84a7 0x98e5fd829117f6)) (q (w 0x5c413185a316cd 0x3b457c417197f6 0xf941b08b5884c7 0xf4c29f854f0522) (w 0x118c16986ff0776 0x2e4c12a814e84db 0xc8c08c8a3d14d2 0xe942c989df090e)))) (q (q (q (w 0x62c22c826d197a 0x16465088cb151a 0xe4422a426d8aae 0x294c1ff826d053b) (w 0x3c64781770052 0x179c1318ca3193a 0x5c464d803102ae 0x99c53c426d97f6)) (q (w 0x31c133c1070132 0xf6453242b580b2 0xffc24384b10c5e 0xd564658a8d191e) (w 0x4e41aa810d152d 0x46402580910066 0x33415a816502da 0x3274651805904da))) (q (q (w 0x326c018818b0aae 0x98c007802917f6 0x55e0ab85e702e2 0x2814148859f0891) (w 0x2c257858b0daa 0x244c6198cbd0066 0x326c63c818b00ea 0x68203ac4970aae)) (q (w 0x5ac03a8ca301da 0x31e423880310052 0x269417c800c80eb 0x11c407680c5022a) (w 0x12bc52f89430312 0x11c42ab8c9b0062 0x140403a818b18f2 0x2a5a03acc7908e2))))) (q (q (q (q (w 0x294a0b8c4710846 0xc40b880ed067a 0x30fa0b8cc7908e2 0x3b406284510176) (w 0x68621184508313 0x11415f8139012d 0x68408581070c72 0x16461980950066)) (q (w 0x5c40c48ca306c6 0x11c42ab8c9b0062 0x55c0c5807518f2 0x23a085c00f17f6) (w 0x211c00581df0476 0x16461980950066 0x31e40c58ca306c6 0x252047c5571936))) (q (q (w 0x1141a080970096 0x62c15a417180b2 0x244025884683bf 0x77c14e426d8132) (w 0x624651808f02e2 0x1d4085886702d6 0x155c64d800f0062 0x2fec0c58c7908e2)) (q (w 0x164136407582ae 0x12ec29c8cbc811f 0x58c15c800d046a 0x45401983ff0176) (w 0x3b40c583f508a2 0x32740078c8f018a 0x9ac3f240bb97f6 0xd4c1e881470522)))) (q (q (q (w 0x42e36a88ef193a 0x2ec238807d08c5 0xf341e388ef0052 0x12bc0bb86d500c2) (w 0x125c03a8bfb001e 0x149421386aa8177 0x2a343788485090e 0xf4c29f88cb0fb2)) (q (w 0x301c65e83c5074a 0x46404d800909d6 0xf4208acc9d191e 0x29e41a98147925e) (w 0x1acc1918177022a 0x1840b2816d0232 0x3c0c584350176 0x155c062807517f6))) (q (q (w 0x2ee5fd8c9b17f6 0x4564fe829b028d 0x4ac08a892108c5 0x5dc1958497191e) (w 0xac01484af0daa 0x2fec64d8075001e 0x118c57689d4822b 0x5dc19581151242)) (q (w 0xa425786d5092e 0x326c03a800f0056 0xbdc636411597f6 0x55e5f48a78828f) (w 0x5c607980cd0341 0x108c047810708a1 0x4641a081690272 0xdfc0a383d102e2)))))) (q (q (q (q (q (w 0x1640bb800f0316 0x326c01880bb1946 0x2fec03a81150aae 0x6c400d80e6811f) (w 0x24345d4812b025a 0xf4413e82e502e2 0xd40bb8101086a 0x19a401880bb1946)) (q (w 0x2fec0078c8f15ce 0x3c07b81a081cf 0x39c23140f78176 0x23e07b8bfb011e) (w 0x4e41e98a870481 0x24404a88090066 0x124022804b00a2 0x1d4007818b02ca))) (q (q (w 0xc405d8ca300b2 0x4545fd85571936 0x62c1334045811e 0xc405d8ca300b2) (w 0x326c02280c70aae 0x80c08b405197f6 0x252047c0330132 0x2c04b823f1802)) (q (w 0x62c028808f0272 0xc405d8ca300b2 0x11406381150aae 0x3102028cbfb1936) (w 0x254019800b0476 0x1445c8804b0122 0x16408a8045018e 0x62c64d85571946)))) (q (q (q (w 0x2ec5fd800f0062 0x5b402584a2808b 0x155c64d818b1722 0x1b5403e80288097) (w 0x125c1e384af11de 0x3c0bb80750096 0x328c02c847108c6 0x155c64d80310176)) (q (w 0x328a025cbfb008a 0x155c01880bb00e6 0x2a1c2b0405197f6 0xa4010804907a6) (w 0x1ce2ab8c9b00b2 0x1f629f8a67033d 0x326c02c804907a5 0x42c53c40498aae))) (q (q (w 0x1cc03e8049078e 0x43c11c81390daa 0x24404a8033021a 0x164025805112d2) (w 0x5dc6478ca308c6 0x1142388c9b0aae 0x3c018818b0176 0x2fec63c807517f6)) (q (w 0x4f406280b4801f 0x3c0188ca31216 0x1fa2022cc9b18f2 0x3c64d80450282) (w 0xcec0b140498aae 0x30d4005404b818e 0x1640258217009a 0x326c02281410aae))))) (q (q (q (q (w 0x1360c5800f18f2 0x30d4005833f00b9 0x12c0268049009e 0x62c022814100b2) (w 0x155c64d8c79001e 0xd3414c8320808b 0x328c0a082170093 0x72c02f833f0a52)) (q (w 0x31e400780310316 0x13602285571936 0x62c007804b0091 0x13e137853a8093) (w 0x208c647853f07b5 0x9c5758cbd1052 0x62c2388463009e 0x2c0198141008a))) (q (q (w 0xc8c2ab8c79009a 0x326c00783430daa 0x208c29f873280a3 0x1662d08aeb197a) (w 0x11402c8a1308c5 0x31e4019804f004e 0x326c2ab804d0016 0x1b542df800f0316)) (q (w 0xc8c1a18051008a 0x12c02280090092 0x3c63c8c9b0282 0x2c0198c370316) (w 0x3c0c581410096 0x1342ab8c9b18f2 0xcc2ec8bae8013 0x328c09e804b001a)))) (q (q (q (w 0x3c018818b0012 0x1342ab8c9b18f2 0xd4464d855700c2 0x24741474009801e) (w 0x10ac284400b85b6 0x2c1402d892907da 0xcac24d89111246 0xb4c33b87d912b6)) (q (w 0x3e2a98962801b 0x115a013c5791131 0x17ca018c455039a 0x15b40e184cb0456) (w 0xfdc2d585a70902 0x1c6417382df0b9a 0xb4c49c895b0dfe 0x32f2019c4610fb2))) (q (q (w 0x2ecc258404597f6 0x1a6c4e840498c76 0x13607189d08097 0x183434683950881) (w 0x14608c87ea809f 0x283202cc06d0ba9 0x15ac013405b819a 0x9e12a85cf0a06)) (q (w 0x227c2cf85590bed 0x169413a88990b42 0x271c4f38323004e 0xb0c44287e308ce) (w 0x170c16987190cee 0x5c00c8288804f 0xfc020863e80bb 0x17e26386c4807f)))))))) (q (q (q (q (q (q (q (w 0x29e2030c4a910cd 0xfe443b40438086 0xcac65b40738fb6 0x1f606b887e80eb) (w 0x331a047c039013d 0x136c04940918812 0xa944618c12812b 0x25e45d812b0c6e)) (q (w 0x19944a585d1087d 0x2a1c26640999186 0xfe01f8178813f 0xe5400c803909e5) (w 0x18ec33e8cc70d6e 0x1f6c43a88cb13fe 0x1f4c37040b585d6 0x6416c8cc710ae))) (q (q (w 0x10fc31d867d0072 0x23a05dc8cb0d6e 0x3bc31386170cee 0x232c169863b0cfa) (w 0x23e3ed88751032 0x1f6c43a8433009d 0xe46638c7108fa 0x6431d843f0152)) (q (w 0x19f446586b70882 0x1adc05d8440818b 0x191424140bb9196 0x1adc07d83950296) (w 0x12e2063c8cb198e 0xfb439680d78d4e 0x7f4663894b0942 0x2ec25e89fe81cf)))) (q (q (q (w 0x5e402081d481ef 0xfb45e3840300d6 0x7f407088f71296 0x1e0a07dca7b15ce) (w 0xc7c32641079222 0x101c417410b83ae 0x4362c4858704fa 0x185c53689b702f1)) (q (w 0x3252087c8cb151a 0x45e5d4811586b6 0xfcc518826b0e7d 0x1b9a096c7b313aa) (w 0x26403e413988b2 0x1524440407d9296 0x1f443f867b173a 0x1f618080e31906))) (q (q (w 0x140c2e988d50c05 0x5060718abe827b 0x1f0c5c981c10f7d 0x36c0708432828f) (w 0x52e06380470d1a 0x38c3e580fb1029 0x3dc0b1c0e31036 0x5a627686e482cb)) (q (w 0x3de07b816312dd 0x19b416986770a31 0xb5441e41638fb2 0x8820b8c881104e) (w 0x2044601814b05ea 0x1c1c65488cb151a 0x11a0a5c4070fb2 0x15f4654814b01c6))))) (q (q (q (q (w 0xdc20387d90e0e 0x1e0038b068297 0x1e320d0c71f1165 0x206c3e58811031e) (w 0x17f431d80e310ca 0x118431441cb869e 0x77e172838e839b 0x207440d86291049)) (q (w 0x85e19584128407 0x992019c5050065 0x8d636a862f0656 0x15a11cc6330f09) (w 0x8fe3e2823b8c5e 0x20ec3e187310eb9 0x207c10b88208483 0x99e40d87cb1022))) (q (q (w 0x2ce07180b31029 0x200a136c74f094d 0x15743e2428f81c6 0x135c21986de8533) (w 0xa76609888a8537 0x20443c6818f1031 0x1e8a0c7c81b0f96 0x9f43c387990fee)) (q (w 0x19fc63b8af5093a 0x16ca152cae70cd2 0x20bc43f87970652 0x1b0c1a9818f054a) (w 0x29e44b3861702f2 0x326c2b187d91196 0x1e72152c34f02de 0x126424e84110b26)))) (q (q (q (w 0x463b86a915ea 0x185c226817906da 0x37c06c89670de2 0x18ec3ec88cb01c6) (w 0x63c1a7816f1936 0x72c0668020856b 0x42215cc34f0c76 0x21fc3cb867f0652)) (q (w 0xae415a8ae7105e 0xa940b78c9b031e 0x15345a942a5947a 0x119c03686ca856b) (w 0x95434d88430cfa 0x2b1441d8ae907da 0x49460188310f9e 0x232c30b836d0256))) (q (q (w 0x1c943818b7a8573 0x15340498c05095e 0x20441f6869a857f 0x76216fc8311076) (w 0x222c41282e7898e 0x207c660845085d7 0xa3444242f5803a 0x1a6c17bc6f509c6)) (q (w 0xbac1f682f502ea 0x5e41b68c7705be 0x18ec06688cb0c2e 0x9f43fb4301889a) (w 0x68418085fc8643 0x158c2f282b9057e 0x1f64378896707aa 0xa941a988cb0c2e)))))) (q (q (q (q (q (w 0xcee19a87f08603 0x16844928ae907da 0x1f3c562883b0212 0x19fc0958c0318e2) (w 0xcfe169871915ce 0x31dc24d874b104d 0x232c30b81790c76 0x13ac180833f0683)) (q (w 0xd4c3ec89670ac6 0xcfe1f987f68603 0x20bc43f881904fa 0xd4c18087db10ea) (w 0x2b9c334867f0ac6 0x322c118819c8603 0x32f415f86d5033e 0x118c203812b0b26))) (q (q (w 0x242298c8f02ee 0xa942b184eb0602 0x1f644ad89670cda 0x13b20ceca7902de) (w 0x207c25c83a5101a 0x232c30b836d1036 0x12c0ba82f68463 0xbac24c83ed0462)) (q (w 0x18ec1b6844d18ee 0x232c30b817900da 0xae431d82df0463 0x259c2f2856306a6) (w 0x2543ec86f1089a 0xae215fca79033a 0x259c1a9834106a6 0xae653c82bf0fb2)))) (q (q (q (w 0x9bc53c85731431 0x32f420f83a50a2a 0x168c04a8bbf0e4a 0x1f6437885570012) (w 0x2cc4532409582de 0x259c09583d101c6 0xd4c00484530fb2 0x5dc04a86d514f2)) (q (w 0x674152816f0572 0x6761918b12812b 0x2b9c33f88190212 0x5bc647887f147a) (w 0x2062137c2a5012a 0xcac33f8109147a 0x21fc137888115ce 0x5bc04a8c8f105e))) (q (q (w 0x22ac19589e2812b 0x206c5e8426f904a 0xae619585b2854b 0x33407180210bf9) (w 0x21842a48814857f 0x11cc1e388ee85d7 0x13ac175814b05ef 0x28f4573867f012a)) (q (w 0x7b4107868885d7 0x2bbc30180df064e 0x274411085b30692 0x218442d881518b2) (w 0x215c3e9882b047a 0xc06573866902de 0x1384275824b0295 0x25451e82eb0602))))) (q (q (q (q (w 0xbae03885fc8497 0x218440a8b9d10c5 0x1d3441e43419056 0x8821a1c83b158a) (w 0x11641a1834d96c2 0x19fc1a0814b0056 0x13ac1258a3d15ce 0xc9c11b424b812a)) (q (w 0x13b418f82f10fc2 0xd2c0ce89e6846f 0x67604a8a3d18b2 0x19403382a3050d) (w 0x279c33e863b0d02 0xfa41268c8480cf 0x12bc0e5424d870e 0x28f40b78359049a))) (q (q (w 0x9340e5434b833a 0x6740b78a3d06b2 0x1034392841e86a3 0x9341a588a106a2) (w 0x67451e816f06b2 0x279a126c24b033b 0x218c1958a3d18b2 0xd2e12680951056)) (q (w 0x15d21a8c82d0afd 0x95428183e30792 0x19fc46183690ba6 0x11642bf86d70da2) (w 0xd5641d883d158a 0x259c0768c2d01e1 0x1eac1ff86351486 0xe8c03180871436)))) (q (q (q (w 0x23bc1f48477076a 0xe1c1aa83870056 0x28f41a5824d0056 0x31440fb860a8697) (w 0x230c19a8369153e 0x4942d6867f0cd2 0x17fc36b86d10562 0x20b41a8849b071e)) (q (w 0x20ec3e788310bfa 0x92c41e8811158a 0x209a1a8ca3d049a 0x22ac446842d03be) (w 0x17f4126812b109a 0x92c1a58351147a 0x77e51e816f06b2 0xbdc03e8cb90bf9))) (q (q (w 0x2064417809510aa 0x4f203ec1df147a 0x2a545458459039e 0xe741b8413d8056) (w 0xb943ed8cb918a2 0x4241b4832710fe 0x2a7c33086770e32 0x1f4270813d0bfa)) (q (w 0x25442a856309d6 0x206413e887f05ca 0x1f60ef882f147a 0x251418e807110c9) (w 0x215403e88810656 0x2064172882f012a 0x6740ef887f147a 0x1c43d0888080e3))))))) (q (q (q (w 0x21fc51e881905ca 0x3272038c1df105e 0x155c04a815302de 0x1822038c07102de) (w 0xec12e807d82ea 0x8844e88327064a 0x9f445b88d30aca 0x222c3f788251146)) (q (w 0x11ac0ec40958256 0x624211404b8096 0x69a0cec1a908a2 0x1f9c4438b950096) (w 0xfc403880951042 0x12bc0ce89c4834f 0x17f44318459019a 0x7040f1877117e2))) (q (w 0xba42d9831b0572 0x218440a8c5904fa 0x313409581a710ba 0x1c45788071147a) (w 0x34f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1040418382992457758),(2,1080944732324888602),(3,571996610354788217590283305126),(4,1761313),(5,75264487753119371585069080),(6,4612095889428147601434),(7,1139547610694778994),(9,8701401335480732963349955216662553),(14,119309226369078),(16,1058472920454709362),(17,986406528108871734),(18,14161666199),(19,579392512634829878631049125920),(20,995415378846400626),(21,127008090284239),(22,119310837670039),(23,132505044115601),(24,968387732626915470),(25,2535600816101920748820185536020513),(27,14362787926),(31,86442144147048117584379915),(33,136904701427881),(34,15704342561),(35,2332729671694228797331117286088726),(36,65289926773522866186215450),(37,20106601902536183356552592840787746839),(38,3357699267022003896351),(39,123323051736643528397873174),(40,8080070268882895724566),(41,47834259308566),(42,13892722827),(43,563012082002780192),(44,123615579906890551015989263),(45,986407080079278103),(46,517972787932028935),(47,940931153109909574209629544480),(48,1139547609621004402),(51,282267860447734166629275320337),(52,247603725516224686323537100806),(56,9150670555078358155295),(57,4665493985154719288114523450630166),(58,562982392705581081),(59,76473745654661374050680946),(60,8117553798961654112403),(61,2535600816705977789725482202652727),(62,2028377149487147582856308617043978),(64,113652235457531251960594505),(65,14698537099),(66,1342130966025822218),(68,1040449725315539103),(69,1121528813870399654),(71,4422015949712865986464101894922262),(72,1139477232084254752),(73,139104396075234),(74,41210936098283714778547633101478297631),(75,20106885856273354563037176162448302102),(76,127243907144467899847467030),(78,13208954253494086066246),(79,139104396075153),(86,75264487757631765561573488),(87,1139547609687883890),(88,63473070155292609173970966),(89,581898014753630906328421752855),(90,65890700316498841330507798),(91,76171477274726773384159287),(92,1139547605325471858),(93,7600454922966447415318),(94,1080984320984899696),(95,131956093378672),(96,9335174030106943537182),(97,1139547610761887925),(98,623987673119585815857245446166),(99,284757040333796326963105349664),(100,7018337715373481954060030612308060),(101,69823804979453883109982376),(103,1085494518353674416),(104,9187564043225642967215),(106,34758831188952051725107226),(107,186373932482632),(115,2535583481011882170359681764605984),(116,389298149470488493894053819065873750753298),(117,1135009372893020214),(119,981868287690743863),(120,12765561280205473407007),(121,4243016879569996300310),(122,1040450275608043655),(123,39881505337842624211369948195810705439),(124,9335174030111171895410),(125,2332732150294427396269865938714655),(126,511825889608668849076150633834767496839222),(127,76473265746556739791331473),(129,6288304630892586417713187142393894),(130,129207382008015),(131,9297843610326659235864),(132,1441218405239021600),(133,30829084315358019092299782),(134,916141522391061676920597569591),(135,156547502900490542402913964823707813822470),(136,12214255646),(137,1058466323385000050),(138,777461105199692869254003482673),(139,6369444173131509922946491580030998),(142,156547669236544085281509733718415139659805),(143,916146359274931756155043266610),(144,8892168412026620747834),(150,9187518993482722295838),(152,75263971181234360897831026),(154,222846737750257574251306500102),(155,1445724207648178236),(156,1121528813869981785),(157,9335174018564957085810),(158,4685796232328693161147684136353847),(160,93695994163116321102151711),(162,126459072700619),(163,74962256073004388922425374),(164,13892722831),(165,36225803781362843976263949142540419103),(166,265739867886166038),(167,4026990640),(168,66499000662538279307149450),(169,16174932113),(170,8670987648569691291822),(171,810745250310135841),(173,891425031574052344718489354278),(174,14351832620417824284678),(175,1116992772810334265),(176,16980517037),(177,37783175091530654948974624),(178,38219483505852614703060040131673325599),(179,792721505884709006),(180,1625818158386462726),(181,1121515066619011186),(184,5801393134317497750423480742182943),(186,14351814606019314769930),(187,102265185058849),(188,1288047087694594062),(189,1288047087694561294),(190,2332732150294538076734308196016134),(191,20771621603098540048358049804645171234),(192,1612415116274950179),(193,1693419988130136137),(194,15089945614031377539106),(195,9187564034427402395801),(196,544758907212647124888466907281),(198,41377089429394565182752422806423814169),(199,8043618185734082969631),(200,4612203964823819771929),(201,1085463728806412321),(202,62126165319697),(203,61484056442545548688442607980019204146),(205,1040455773166362759),(206,4462669919950422985359186046623859),(207,14020088512500852424763),(208,470998320466051795553780915749505871372314),(209,94906506713487256041439262),(210,626472923849592661209804882034),(211,614088082995339621107706888223),(213,37783175023969513712836634),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,544997683224838176),(225,14905419600110310195234),(226,74962293205176722878677106),(227,1139547611097424089),(228,108211921663782136115421222),(229,65894353213230434427863071),(230,307045703955184262902748733472),(234,463918595677175822),(235,1324114368224616454),(237,2515308503280075520234416035397666),(238,626470202364374810015726174265),(240,15503515783),(241,16926990841650492131721238),(242,12765561280206480253002),(243,136905372827879),(244,3357573164031870754841),(245,33853944816827836330737698),(248,13208413748962376736809),(250,68726725247035),(252,1612345298024603689),(254,420),(255,8855477611153751400601),(256,1139547611097399374),(257,5030607089134385638533765167235104),(258,8855274910680699306016),(259,517972787999858726),(260,2028456385810464504892163100950546),(264,2332724719933776404322046907244570),(265,13282160193960348811304),(267,2535598340524442599377111708090400),(268,391843406298734618),(269,1062978719373975691),(270,3691380761),(271,132506923425978),(272,409860003831472142),(278,921139219441970303187357696050),(280,33070332911130015918315110412044522329498324295706),(281,72543444887774695153459226),(282,623987672086680748717123051550),(283,53171574250564517535711672885842100230),(284,391236204690559708058771275806),(285,623987672086734795211186372638),(286,8043708259925788049435),(287,76170370127768642862186526),(288,5030498143158111526688189019537422),(289,594267439663483196602566565914),(290,442401),(291,8707921662516351344815),(295,9187464955233519714418),(297,30226244867657875998441506),(303,2066251526631850197006),(304,9335137998015349260457),(305,8486470661086244921458),(306,563012083009683516),(307,4868357717036552249655011769237536),(308,8855274924974552252467),(310,51509653890049997393332488773183012898),(311,777502516148259315945191202842),(314,4169414566804074143778),(321,11289668611578937106450),(322,2312442299146564760276648040136722),(323,34456525915544701768908806),(324,517972787932479526),(325,4125806661722910743014263376384913609589063714),(326,901329760961728956335557140559),(327,6715263409010675802135),(328,131951999451169),(329,16107044897),(330,9335043395481851289746),(331,549957784193497929607120731413282958934050),(332,76171477040524195503800350),(333,34458297014635613919461382),(334,206724829847640),(336,450647957179610338971116322833),(338,450642212826580781818586660874),(339,4237642504136567911247601883830629527078772770),(340,247615815364689620277586534426),(341,8295815047059457006195102043095072),(342,563016481593196636),(344,4464526444836212367392),(346,1139543212648005789),(347,950361788171845811),(348,37783396492969395852935194),(350,4612203994514123972650),(351,71032915135853724371771415),(352,14698536975),(361,413),(362,86441553801713007995387935),(363,940931153109499728501596971040),(364,3247018813573319352342),(367,41209840848156351547838317052777717783),(371,2028471244718451352638989550215191),(373,1040445325859037270),(376,960738189015586722443776229393),(377,9187564043223428407410),(378,470989680098624262520963309167350720675871),(382,270246216292581401),(383,767579045237236939775961128998),(384,337598992326523045658965520909663547424799),(389,71952335094390630085134960507564015639),(392,94909974516707936260407322),(393,13872496542763081728041),(394,421969577030705656456758333513648002187274),(395,1116979579207753758),(396,12617969311018801094687),(397,544997683157721120),(398,37783396492985339107278880),(399,1823976541990764550),(400,435612939698094220827694842564069046878224),(406,15772434602),(407,14020088509751536082989),(412,2515266397298923014271456770277404),(413,4192710258614144092930721958932119117738942498),(414,8486484177386577969267),(415,435612939698086789559906908187437400604704),(416,792357796619792001923417751584),(417,76171477058551791911370810),(420,66524144861216),(422,69823399114991684550918175),(423,981886983817388059),(431,11437526317883373985814),(435,4868357695575536308212293714706464),(437,63228495937586),(438,10551947481160811274251),(439,616528899539132577154924429334),(441,216060746432584),(443,63779392602162),(447,1121523315305160857),(448,108202661326179745518772275),(449,12027664488512367419398),(450,12027736546106405347334),(452,8670956121173276352647),(457,126458200187082),(459,41210936177530615606217091490934677530),(460,16926990787607296603275286),(461,299612925267973050145893007392),(463,96722920717973624549802014),(467,8707845090874372104222),(469,41875103942584502774632550822037282822),(470,1486237360290619402),(471,1486246156383641610),(479,270248416054075421),(480,1058470171138973835),(487,931007081019790585770514645048),(491,1139547611097399503),(494,6494042131851751071879),(496,1612398074918617126),(498,544997684231733304),(501,127006882013353),(508,2312449737668424247267662166745110),(512,116006866083914),(513,284756435391235136135400341510),(519,12470404365078758055954),(521,2535598340524442599377111775199264),(522,120410953375858),(524,118211661160562),(525,120410684416114),(526,9187564043226314358990),(527,8043744285425212391538),(528,33801217365467661710479232388333880489371964375074),(530,972895731106128019),(534,1135043459901522009),(536,23575640055607891937320966),(537,1841990940500246534),(539,1117025214175764622),(540,104575441104955036557066263),(541,199018785882147),(542,1540279456911474758),(544,1540279456911376406),(545,1540278906820018198),(546,8523382168583599612018),(547,4746653355892999837050313785360439),(548,563013732679901276),(549,8671010166567827824754),(550,1630431714076123171),(553,14362001441),(558,1012721393541430119660534218762),(561,136350046027809),(562,1058472916629209118),(564,37480390175752495332655132),(566,220458792943688),(567,4464634540573118095392),(573,8670956121173276180594),(576,222657816199240),(579,1558295504352788506),(580,16980541628),(585,139103993348315),(586,66196141802109452939427862),(591,136905372336297),(595,93702598165047054264844328),(601,68727262109756),(602,1540278906819895321),(603,111829918476942290041921591),(606,8486430102296889712670),(607,12765628834200420605963),(608,132506923524266),(609,224307083640904),(610,277328794860235325074491899938),(614,139104396075184),(615,193520221224992),(618,194620672491619),(619,194621209395299),(620,7261360160768999016161786257326152),(621,129208120270962),(622,15705358563),(623,15436898419),(624,15705333875),(630,1751918947952836614),(634,1769933346462318598),(636,7707625170669437038700102800842824),(637,299615645351215808447584280610),(639,9335173996571838972018),(644,4427745561524495253556),(647,931043344219167655751412285492),(648,16174678189),(653,4026990623),(655,65893320177534707198853134),(657,13355924648407215857675),(662,1121523315976298665),(663,846853145309220564801958363154),(675,9298276019114752237646),(676,96723400707168341942788128),(677,1639378441600868396),(683,10604380193),(690,247611886318976968973818789919),(695,103367400792108542871592982),(696,309519165997517732022256468002),(704,132503030710305),(711,32989308600346),(712,134705409581170),(714,20771621605576233810990787261303758882),(715,113647624244424871515144248),(716,14942272545964605792262),(717,136905372663977),(718,124258908258418),(727,13724918087124272185396),(728,13724936103172250435636),(729,36574249064727902658232346),(730,139104933027954),(731,136905640812658),(732,139104664068210),(734,626472622171607639805522198643),(736,9335043359741414146080),(739,544997684231725112),(740,9187564043223227007144),(741,963203790936997240536834424849),(746,15089702383366206349318),(747,13893189791),(749,517946396499173414),(751,69823103931107737904537631),(752,199018853261347),(753,136904768463029),(756,990912325082046578),(757,36573880323514956138250274),(758,1072108970797892674968132771862),(766,14362820694),(768,4132561623150076952620),(769,11437499272096421175334),(770,1824026575273435208),(771,75264229273503114548084790),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,1837537374155546696),(775,7707625169460437423101979533148232),(776,15089887040847405711394),(777,1044962121035858055),(778,132506923581613),(779,3514655),(780,3547451),(781,579393721486876025016562384936),(783,23575307942155871548686342),(784,1121528813870309583),(785,123323420671525002253295648),(788,307045703955184262902748741664),(790,3318043),(791,1135026963468754974),(792,16106954831),(793,4169414570652834480157),(796,1121530462063755417),(797,17594266632214),(798,14499591230488700059682),(799,58830449360938),(800,14794739135668052885538),(801,3187043),(803,1139547609419415666),(804,3186983),(807,1751932143837470730),(808,111829881547431942942285874),(810,277328793864097631546246447120),(811,1139547607540146290),(812,3186995),(814,1135043460169924701),(815,3350835),(816,3383607),(818,3449143),(820,3547447),(821,307042983687595643459164323846),(822,3416379),(824,1139547611097432281),(825,2515266397298923009767857142906908),(826,711649014735487006),(830,17594266599438),(831,3547457),(832,30790016974870),(833,792357796619918102712984354848),(834,3219787),(835,145657469609199642671983077534381105168402),(836,136122750940485778154724214206602305159174),(837,2176968032515577339926),(838,224307083681879),(839,68722698223645),(840,8338914727845095194738),(842,37783396425409902474952721),(843,3285329),(844,12212194965348715659298),(846,3189129079498501617188107814150684140422447110),(849,37782621630646255477915682),(850,3285353),(851,3187027),(855,1121530463808970968),(856,52174227224088951577941800193437548550),(857,1040449725315375251),(859,3514711),(860,279804675381690078478268121120),(861,127008761307271),(862,594281042256097556076757401712),(863,139103993299132),(864,8670960626971927199878),(865,10551893412126692425745),(866,940931153109909574209830871072),(867,5111617867775685849833351997415455),(868,990912328974418034),(869,30226244867647978648715270),(871,113261912653878),(873,3514721),(874,138549069316129),(876,792375319070627035314632597536),(877,1080944184179867760),(881,56221839815635784063762582),(883,1121528813870317743),(887,932345188021313590),(888,3416427),(891,414379548256632864),(892,117270416733627991049125920),(894,1116972981198831736),(896,15772278799),(897,139104060407989),(898,39880612835046621321395870992745816074),(899,3416435),(900,3449203),(907,1053922586415644778),(909,1121525514999603314),(910,16174686381),(911,10551929453568162258970),(912,1414163272303001611),(915,129202415288454),(916,13892771975),(917,22747295617143131117063090150218298031348463697951),(919,9187537021625127215218),(921,68727262249020),(923,18136064266755552825303066),(924,1139539913039593587),(929,563013732679901244),(930,113261912399926),(934,563016481593032760),(940,4868318102952823195198904185651231),(941,1139543212647899307),(947,1139543212648358057),(948,139104932561010),(949,1040445325859471446),(951,2676403880956371528608055507274922307856105503),(953,19109802622441665846501988808920391706),(959,1085488471173628058),(965,39881586497192807100286866479332458527),(968,21925134060230659347520825251581982248843505516550),(970,139104932561077),(980,856725236208822013031818412063),(981,10551947470165694996494),(984,594277112176858300195380060191),(986,2312474499490454489182211777249312),(992,70730646661362233630933022),(995,13651113095330338922551),(996,1441184320109936669),(998,819735405792378934),(1000,837749804301860922),(1003,1010267275345448851108805279782),(1004,416),(1006,981864992377716826),(1008,1441218403963764753),(1013,8080367507011749019670),(1014,139104865886438),(1018,1135006073687965820),(1019,435612939698086789559169020407340656230416),(1020,68725382774813),(1021,8670956121173276205203),(1022,2312442301262406305528384630046738),(1023,277330306866150144393750085666),(1024,66528238829624),(1026,136351656902713),(1027,37783175028475312430604319),(1028,1058472919582457970),(1029,1012672735531866478068896120864),(1030,409868250168680467),(1031,563012083009732650),(1033,1139547609352282265),(1035,1441182120080048145),(1044,120407060594827),(1046,1117010367815032890),(1052,810742502202146929),(1055,309515236398254119927551426594),(1056,130306826494066),(1057,1085464275340427320),(1062,4612095893826194112543),(1071,136351186878518),(1074,8043744286519219970071),(1075,1139547609688113266),(1076,4665484102188652763256395961466894),(1077,26296202859679909463449626),(1092,7505070978810781734718419558088734),(1097,7708236714560222679029069828816948),(1101,136905372328105),(1104,132506654728361),(1108,8486322015906839584791),(1111,136355549659256),(1112,196819561537571),(1115,32989308665882),(1117,10551947470165694996502),(1118,86447346669393529881427990),(1119,113813010899089),(1121,3449209),(1122,8892393559566355726368),(1123,118761685901447),(1125,428),(1127,8486484160886587252763),(1128,131955221250102),(1129,32438948806682),(1132,4612172457768638611488),(1133,3383611),(1134,131951999713310),(1135,63779392733266),(1138,12618090908207934595091),(1139,139103993290962),(1140,544999334170386520),(1142,14020088512500852293692),(1144,9150666051479267893455),(1145,18438295717155610491609113),(1146,15772278926),(1147,3547423),(1148,118211392708743),(1151,10551947485560669921311),(1152,1080949679992578107),(1153,13892116495),(1154,10551929453568162258958),(1155,1288079525166702606),(1156,1121523865061097589),(1158,1396182408629731366),(1159,96723363565939879458504734),(1160,68725584363552),(1161,129206508986507),(1164,4611951761595084128287),(1165,139104396075240),(1166,1121523864993988761),(1170,1441220608355901472),(1172,14020966716625668972576),(1173,3394610784961363705887),(1174,66196141946249932333359162),(1175,517946946456313882),(1177,68723436568618),(1179,1134987379708313724),(1180,66527433523256),(1182,139102919450778),(1183,3506207),(1184,113260301787166),(1186,37783174879837282938126358),(1187,1121528813869981841),(1188,68725382578205),(1190,1585333595462623264),(1192,34458075595187426402304018),(1194,129206509232273),(1195,33853944816827836666282018),(1196,1117010367546597430),(1197,3416445),(1200,1139547610090455154),(1201,1139547610761887858),(1204,127008023109774),(1205,16980517040),(1206,1085494517078286505),(1208,138550948626493),(1213,8633787858466026315806),(1216,1058470171138973869),(1217,16174620839),(1218,8486340030308973068315),(1219,37783396492987540009615392),(1221,8670987648570161225843),(1223,16174678121),(1224,120410080493651),(1225,3383667),(1227,118211392684167),(1228,118211392954503),(1229,4612208486565724749856),(1230,3039543),(1231,139102986346675),(1232,136905372786737),(1233,138554572914812),(1234,16174653585),(1237,792729752825061391),(1238,9298275992726473170974),(1241,13651153631026661179442),(1246,129207784136843),(1247,129207314800782),(1249,8855274911783164182555),(1252,16107815056),(1253,1139543212648317098),(1254,98416425255046),(1255,120960977551507),(1256,409860003831472150),(1258,131955221053470),(1259,9335174021863693795442),(1261,139102919475402),(1262,8338874179505261527154),(1264,139102986403957),(1265,11585073225236054728730),(1266,13355960682153647882282),(1267,4026990624),(1272,14020088508102268911676),(1274,3449191),(1278,1135044010866049139),(1280,1139547610090717298),(1281,139104932995303),(1282,1121530463741853912),(1283,1441184320109928477),(1284,1058470171944599667),(1285,120410080518298),(1286,986407080079573106),(1287,129207314800838),(1290,129207784562827),(1291,1139544860908757149),(1292,1044962122311000233),(1295,1558357077675171922),(1298,68725584314442),(1299,33853797224860848480419874),(1300,37783396492985339040170016),(1303,13356005721448725102666),(1304,136905372786864),(1309,16175136989),(1310,183),(1311,1058466322848276625),(1312,247616118444865889210602700806),(1313,1040449725517127830),(1314,8523382168583599734931),(1315,136905372786861),(1316,130306826485875),(1317,139103993348303),(1319,14698537102),(1320,32040223802813787805122570),(1322,12618550336945597931607),(1329,921139219441970303187357958226),(1335,1017933926738837618),(1337,139102919475354),(1338,9335137963375833579550),(1339,16174686377),(1340,174),(1342,187),(1344,846816880043695580120248672326),(1345,30225285546889652440727562),(1347,16174686353),(1349,1044962122311327951),(1350,3514715),(1352,1450151),(1353,1116992772810154000),(1354,1040455773166624934),(1355,1035946675981140174),(1356,837768498281513018),(1358,138548129792079),(1359,11437373169657520209951),(1360,1414162721943052317),(1362,126458535788751),(1364,13208413754460270772294),(1365,55616380669045303061651592),(1366,1040455772629491847),(1367,113262180835386),(1368,138552290705532),(1369,810742502202261534),(1370,1121530463808970936),(1373,9298276032309361516649),(1374,1058473471284396146),(1376,113262181089338),(1378,1116994974383554617),(1379,127008291610831),(1381,1139539913509036205),(1382,131951865495580),(1384,15089999657227509891106),(1385,13892698187),(1386,30225396254380090508771338),(1387,75264635367604908268863694),(1389,8855419042361449373723),(1390,138553096110173),(1392,131953878761530),(1395,432),(1396,3758489632),(1397,4612231017211802509372),(1398,136905372786909),(1399,517946396431958042),(1400,131956026753114),(1401,708177872841491411418101317646),(1402,981886983817895994),(1403,136355548954703),(1405,1116991675178483832),(1407,119856431841359),(1409,118761685672083),(1412,1666466560019808338),(1414,1040449725315539089),(1415,63140865388219903369871250357873868834),(1416,113259899133976),(1417,139104395690141),(1419,136349106503759),(1422,1135026962529230864),(1423,10552235715936553009183),(1424,86446092128594904578514970),(1425,136903694680181),(1426,1139543212648267957),(1427,9187464955233519591538),(1429,16175136909),(1430,563012079787958289),(1433,1058466873409249419),(1434,1139531116610969715),(1438,846820507706706249576388157522),(1439,8634112154473641828406),(1440,83572548313112),(1441,129207314800775),(1445,1058472920723677391),(1446,1139547061341610099),(1447,130300517253179),(1448,819742001720664094),(1450,4612231004563861405727),(1451,1666456664415027250),(1454,13893156879),(1455,1085496718316494962),(1457,12064621012759039246370),(1458,1121528814205984944),(1461,8043600154838469697559),(1462,14430101639),(1463,981903480452595827),(1465,4026925088),(1468,1139547609620996210),(1469,124806650757288),(1470,7600878292668978028559),(1471,72543592885137676270034971),(1474,916177787583101432530488442964),(1476,132506923581659),(1478,123616354679162591376637986),(1479,914318695018381448),(1481,1116992773749678110),(1482,1117024661197946937),(1483,1040450275608019079),(1484,1139547609687761010),(1485,123616834470147793982201890),(1486,11806479223651947700256),(1487,63475173277808086433841299),(1489,792356586586802898517040226336),(1490,68723436552224),(1491,990912328974811250),(1492,11437499272096421175318),(1493,986406527370879090),(1496,1135026966689980494),(1498,1288108112200589337),(1501,16175161520),(1503,1139531664151781490),(1504,1139547611097555175),(1505,927840490828922958),(1506,129207784677578),(1507,12618036865563303231567),(1508,75264524642054433703157792),(1510,139104597450972),(1511,7870515857365382719099762496520224),(1513,136905372819687),(1514,136901546647641),(1516,1139539913106366621),(1517,1139547610493157490),(1519,6368939089060312379133258705018920),(1520,9150422813659686715424),(1521,1139539913106604205),(1522,1441220604195176480),(1525,1441220604195110944),(1527,139104396075113),(1528,927827290380279867),(1529,120410952908914),(1530,11437373169657520111647),(1531,15906595026),(1532,1441184869798633497),(1533,159),(1534,1819518574713471015),(1537,8043618185727237677083),(1539,1058472916428152946),(1540,11806753960276076724272),(1542,8634112156672665083962),(1544,9150512881256066441231),(1547,1121528813870317752),(1551,129207314800655),(1552,792729752825872427),(1553,960749673774033640112840310822),(1554,252569993078367505851036745734),(1555,792729751214448679),(1556,517973337956999210),(1559,12470512453119216607250),(1568,4787193425972473769899013956673676),(1570,8080601732130087682126),(1571,963870379506655255),(1572,132506654679185),(1574,131955221282874),(1576,1693419987324821559),(1580,1117005969499996217),(1581,9150404814659709632569),(1582,9187564043225642893426),(1583,1121530463137374361),(1584,1139514620849135674),(1588,111829881506892948957519927),(1589,72539681625892216029675560),(1591,931005871798895159290219675704),(1592,9298140900131283918875),(1593,968389381894357081),(1594,1117024663345430617),(1595,12765561280205808680975),(1596,10604445729),(1597,981883686357368922),(1598,16175169681),(1599,16712081577),(1603,138548129792113),(1606,981871590654828571),(1607,119857371365409),(1609,886437612163849164542370693178),(1611,1058470171944542355),(1612,626446022704158281875865084041),(1613,10604478497),(1614,113260301500449),(1615,1139531116342124698),(1616,126454441230369),(1617,711649014735487009),(1619,9335169515515353694236),(1620,203417369329699),(1621,2454448890835900699883448677187600),(1622,124255217016946),(1623,109412029908202684592807978),(1625,113812742463633),(1626,120960977617035),(1627,32989040082969),(1630,128653464518689),(1631,131955221053473),(1633,1878069771338743868),(1634,108203325485551235583762470),(1635,6174736416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76622c802b1059 0x1164230802b0bf9 0x1dbc031822083bf 0x1c44108837172a) (w 0x702125ca3d034e 0xd34126c83b158a 0x13ac0a5802b08b2 0x92c51e81a707aa)) (q (w 0xba60ec824c8497 0xc6c17282eb0381 0x92c43f887b1032 0x66451e81a700e2) (w 0x18c071876a834f 0x2742125c22113a2 0x28f441082eb8096 0x221c3f3883710ba))) (q (q (w 0xbde03888a310f6 0x12fc30f434b87e2 0x3644a88a8d10b6 0x232c0ca8015057e) (w 0x1f4c42b822113a2 0x70423584671056 0x218440a8c590636 0x69c17b8a3d0696)) (q (w 0x20da17bc07115e2 0xbdc03882e985d2 0x8463a434b947a 0x277415f8025012e) (w 0x228c0028821172a 0x136c51e82f700e2 0xd461a5812b034e 0x27421aac0ed0041)))) (q (q (q (w 0x69c51e8825057e 0x6a464c43578696 0x3344138a931556 0x2744488818f07f6) (w 0x256440282e505b6 0x20143e68355180e 0xd441a58a3d05ca 0xbdc1e08aad06ae)) (q (w 0x7020c7c1a709b6 0x230c2cb435592b2 0x73c31b8273157a 0xafc1cc82d510d6) (w 0x17f409584db06aa 0x9cc0c78a7884e7 0xd2c1a8835711e2 0xbdc0d3807109b6))) (q (q (w 0x1ff454f418f947a 0xe8c4b4880d0bfa 0x9743a488bf00fe 0x65453c866904b2) (w 0x20dc573834913ce 0x1f3c41d8811158a 0xbdc0d380711062 0x21c35e4273947a)) (q (w 0x116404b83e9019a 0x2084451802b070e 0xe5c2fe409794f2 0x69c0388b95012e) (w 0x9cc0958a3d05ee 0x69e1258824812f 0x36c2618b8d0d0d 0x24ac4e8849907ee))))) (q (q (q (q (w 0xbbc40d87cb103e 0x92e09582e505da 0x17f4125804d06a9 0xbdc04b81a7069a) (w 0x136139818f147a 0x1d4204bc31b0bf9 0x65453c8865161a 0x21ec40c82e50d16)) (q (w 0x28f4026882f10fe 0x1360cc807105ee 0x2e12038c5df16b9 0x1814375418f89aa) (w 0x57c62c41a78426 0x95451e815f95d2 0x209a109c54d0aee 0x2c5c125cba50692))) (q (q (w 0x9cc125886084e7 0xafe0ba85ca84e7 0xb7433786090c2e 0x96e12d8257022a) (w 0x216042831f0ca5 0x96c4a2891901be 0x95c12081270246 0x1d7460888ab04fa)) (q (w 0x5bc44587ef104a 0xa5c4ce84a68483 0x28f4367425b8c9a 0x894302825a852f) (w 0x13940fb83a10366 0x11bc48c831d1336 0x168414b827d05ca 0x9042758a9d0656)))) (q (q (q (w 0x28f4560821304e6 0x58c43142418a42 0x14841208857102a 0x84e1098ac1147a) (w 0x2c9409082611531 0x20ea090c1610952 0xccc19d42418692 0xd0c4f3871908d6)) (q (w 0x168456287cf05a6 0x69a130c83b107a 0x266c237846b03ee 0x9020d3c5a1063a) (w 0x13ac408812104c2 0x84c51e8563009a 0x1b741f686048243 0x123c1ff858d09aa))) (q (q (w 0x1802120c521092e 0x2364215822907da 0xc3412086f70be2 0x46446d899312b6) (w 0x2fac06a86770cf2 0x356195827d0a42 0x22ac445852102c5 0x1aa40c74241904a)) (q (w 0x181423684610dba 0x23b41f684a101fa 0x19ec4c9895b1186 0x168440d86770cf2) (w 0x19541178732831f 0x24945f58be503e6 0x209c19585a1031e 0x11e4275881b0f96)))))) (q (q (q (q (q (w 0xedc505418f8a42 0x97c4d5831084e7 0x73c3d282730232 0x198446d890d1542) (w 0xb9413e83690cee 0x19540f685da84bf 0x2342b18327064a 0xa5e44687f305ca)) (q (w 0x7b4112831f04b5 0x24345d4830d0036 0x42433b866111b6 0x13ac0938123052e) (w 0x1fcc172827d0a42 0x1ac042425b911a 0x185c33681790622 0x7b430186670cc6))) (q (q (w 0xc9406c80df0caa 0x96c2d981e3064e 0x14843f9888d04be 0x29e4135808d0ac6) (w 0x18320f1c2e504fa 0x37c23584e50866 0x266c09381230366 0x24644a2831d08de)) (q (w 0x78c19585a10572 0x9040c7827d05ca 0x84c0468121013e 0x2360268563147a) (w 0x37c4d9846b1481 0x264c18e899b024e 0x9f419582b9128a 0x31642a388630cee)))) (q (q (q (w 0x215c3e98341102a 0x48404f8241011a 0x3134046ca3d0426 0xa2c19289e6813f) (w 0x97430c8707022a 0x159457387d904b2 0x1fbc41288a304fa 0x13541b541219116)) (q (w 0x1b6c00885d50dbe 0x327c2568b3307fe 0x14840b781191386 0x1afa0c7c0bf0fce) (w 0x16cc1918901095a 0x1341348821031e 0x13ac29085e50242 0x27c0468a3d07e2))) (q (q (w 0x2e5c62282728243 0x2ea455080cd0f26 0x63e13e866111b6 0x198c38389e11709) (w 0x192435384d5094e 0x2fc430484ad0c86 0x96412e8323064a 0x63c33b83690212)) (q (w 0x7042fe845908ce 0x205462c827d0636 0x1f4c4308a7906a6 0x13ac090885d10ae) (w 0x234026852108f2 0x58c4554121813e 0x69a0c7c88b104a 0x2e5445280d50656))))) (q (q (q (q (w 0x14840c788871042 0x1342758a3d07e2 0x236090809f011a 0x29e41a981631029) (w 0x484046885710c6 0x9b2046c09f0a42 0x27e193832504ba 0x23406acb5f0099)) (q (w 0x1b42ea868c8243 0x69e33e82d90c76 0x1a220f1c46105b1 0x96412e806b00da) (w 0x2bda109c5650cfa 0x1a442fe80b303c6 0x136c0268121147a 0x1a4404b4121811a))) (q (q (w 0x35442e8a3d102a 0x23426d812110c2 0x12ac082408d809a 0x17f4071814d0f46) (w 0x20ec4128b4b04fa 0x25e046804d147a 0x26424a8637163d 0x20445a585fd01c6)) (q (w 0x41206ac3bd03b2 0x46443541218952 0x209c505827d05ca 0x209a0a6c32b12e2) (w 0x53423089870562 0x53424b8104829b 0x3545a581210bfa 0x23402683bd147a)))) (q (q (q (w 0x38c04c4097812e 0x2ab422581ba8133 0x25c26d880902aa 0x13404683bd0106) (w 0x38c172868a811b 0x2360cc808c812f 0x209406ac0e3034d 0x2534090c88b0fde)) (q (w 0xb4c33b86cd0682 0x50e0a18828829b 0x2a820f1c68d0c45 0x20ec41287a304fa) (w 0xb7410684c48483 0x15945f2893303e6 0x20ec41288ab04fa 0xd042b1888b0fde))) (q (q (w 0x23416986770d06 0x9841a4425b947a 0x2234190425f9022 0x32aa130c8270fe6) (w 0x2494197881b0f96 0x9842d08b9d17ca 0xb4c391867707e6 0x97c12581fd0cca)) (q (w 0x2d341a0868304b6 0x19dc2b1804d09d6 0x96e0468a3d05a6 0xc9c19281ed04d9) (w 0x9a41a481090c06 0x1f9c4438821172a 0x7f433282d30cee 0xa2e27583f104bf))))))) (q (q (q (q (q (q (w 0x146c1b4827d013d 0x215c3e98c59102a 0x199416986770516 0x97e275825f03fa) (w 0x313204fc09f0211 0x96c51e88af04be 0x119c311425b8332 0x1bf212fc3ed0986)) (q (w 0xb4455680cd148a 0x2a5428a81cf0196 0x32e41280831516 0xc9c145c20d0619) (w 0x49c00b82e10d12 0x50438f8905153e 0x199430c80cb0bfa 0x7f4573827d0c2e))) (q (q (w 0x227451e88251196 0x13444587ef1076 0x289a065c08d09c2 0x200449c822b0b4a) (w 0x204456283490212 0xa5e27587cf03b2 0xac00e82e50279 0x16840c180fc827b)) (q (w 0x118404c8b4d104e 0x7f42b184eb129a 0x17f416987190d9a 0x28f414b84e1027a) (w 0x158c0658ae70cfe 0x32e12d808d009a 0xffc22f83850885 0x175464f87eb0d26)))) (q (q (q (w 0x1c7c48280170232 0x90405b80e30282 0x185c3f788a3104a 0x7f433288cb0d6e) (w 0x293a07ecae70c32 0xfec3a3813d8292 0x118404c81839042 0x28f417480fd03fa)) (q (w 0x13ac06588f10bfa 0xf5404684e1009a 0x281a04cc19904b6 0x19dc08d83290e6e) (w 0x4645f940cb85a6 0xcac5f280fd8e6e 0xb4c33b896b1156 0x222c3f7856504aa))) (q (q (w 0x4842fe425b90c2 0x118c04c804d04b6 0x28f4412883b02de 0x1b22090c8af10c2) (w 0x331c31d84970232 0x105422c8a43019a 0x25b212dc04d0056 0x17a457d86fd0716)) (q (w 0x5842568bbf06b2 0x14242f842978106 0xac616987230656 0xae6284832f0c21) (w 0x117c22d82b1009e 0x46417082dd0fd6 0x18ec34587230d6e 0xac607182d31196))))) (q (q (q (q (w 0x32c3d182971156 0x222c0b7825b0bfa 0x23444e883b0fde 0x209212dc04d104a) (w 0x111437e42978196 0xba604184ad0bd2 0x1ab422f83850a5d 0x48c2ea87eb0d26)) (q (w 0x38c38f80110232 0x1adc2f485fd0dfa 0x232c25682e90c2e 0x228c14b87a3016e) (w 0x4841ea808304b6 0x118c41d8a3d104a 0x11e4275816f0fde 0x4860268099011a))) (q (q (w 0x32d40de81bf14dd 0x6f620a84ad0bd2 0xd2412dc25512d5 0x40c48642979022) (w 0x195412f81ed0cbe 0xccc11586d30cca 0x146c49f81fd07e6 0x158c14b883d0692)) (q (w 0x204441587cf1062 0x26451e8121158a 0x95442085768207 0x24e2174c0230692) (w 0x1fcc1f684590ffe 0xcac1928a0d10c6 0x1a2c28d822b019a 0xbde01182e50496)))) (q (q (q (w 0x25aa18ec0df02f5 0xb94367832184d6 0x118466384970b82 0x48451e82e90bfa) (w 0x1a1a19dc04d0132 0x18343e582ef0baa 0x3841958be5124a 0x1b1c1f680e301b6)) (q (w 0xd04341829d05b2 0x53416986770e32 0x17f42308a3d09d6 0xcec0a6c08d0242) (w 0x264026810305d2 0x40e2b18a3d0242 0xd6216ccbf30bf9 0x40e51e816f0206))) (q (q (w 0x6f412142e9989a 0x116408c838d0382 0x3345068bf308ae 0x8c17284150d16) (w 0x17f404b88d0837b 0x26402682e9037a 0x6f60818a3d0242 0x704345845900b5)) (q (w 0x16e01182f705ca 0x17f40a6831b11a1 0x13ac0de8c4d00b6 0x28f40908099009a) (w 0x18ea02dc1990206 0x2b14048405180a2 0x16c51e812103b2 0x116417280908207)))))) (q (q (q (q (q (w 0x316a0a6c02b0046 0x17ec2fc855b0b72 0x1a1c0ae82f0837b 0xbb445081bd0646) (w 0x207c3a3849705de 0xa7406d80e10f96 0x14404b894d0122 0x1c640a685fd08c2)) (q (w 0xbc16986770d9a 0x5bc04683590206 0x26451e805b0242 0x3340584097809a) (w 0x105422c82e51486 0x1d1a058c02b0046 0x92c34a8a79005e 0x38c40887cb104e))) (q (q (w 0x17f42308051053a 0x25c16987190162 0x16c090804d0132 0x2c4c3c6402f947a) (w 0x6fa04bc3230652 0x290c5f986b30e52 0x2c60418691082a 0x16c51e802f0305)) (q (w 0x1184028402f809a 0x2c42fe802f01c6 0x2640908a3d00b6 0x18ea017c199009a) (w 0x10ca026c67d00b2 0x16602680df01b2 0x16e5ca82e5016d 0x26601c80a70c3d)))) (q (q (q (w 0x20aa038c0710cf9 0x2042058c82f0f52 0x300c1184103947a 0x40c51e8819102a) (w 0x232c3ec8a8d0de2 0x179401784df0126 0xca41df41038ac6 0x40e5a681028243)) (q (w 0x133412a826b02bd 0x137c2de81030586 0x1e64175414d805e 0x32c5f881b30f2e) (w 0x2c412089e315de 0x232c54682c3069e 0x19ca058cae70c32 0x32bc0f88681044a))) (q (q (w 0x303416f83490212 0x20ec41a8ac51066 0x20bc41887cf1056 0x27d416986770586) (w 0xbc3ec86f103fa 0x8c2058c0b102b2 0x57e4658a8d0256 0x1f6c43a833f10fd)) (q (w 0xb4c33b82c302be 0x57e13e81fd0cca 0x57c0c1c30110a9 0x1f6437882c30162) (w 0x169415185888163 0x2d34058415f8672 0x158c2f28103029a 0x16f43ad89ca8207))))) (q (q (q (q (w 0x1e3a0a6c02f09be 0x1f3c4188af5023a 0x5640af411d905e 0x210c233846b023a) (w 0x7c408482550456 0x28f44088ac50692 0x20d43e788310bca 0x2b9c33f8c0d1066)) (q (w 0x7f438489f51076 0x4765a6802f029a 0x18fc292880d0cd5 0x2b4c4e88221002a) (w 0x57e3ec80630de2 0x225444e822109a6 0x6f62b1802f10fe 0x207c59f815f0a3d))) (q (q (w 0xbc0b78a3d1032 0x53408185630bca 0x308453c415f823a 0x8c6577806303b3) (w 0x65a121c12b0442 0x21dc08f84d30b8a 0x73c22c80270486 0x38c48688430bfa)) (q (w 0x27d43848255019a 0x7f41a4868b0cca 0xbc0de82e504fa 0x57c0a681030bca) (w 0x329c2484103823a 0x40a08ec1190236 0x169413a4103969a 0x9341a48c6f08ce)))) (q (q (q (w 0x28f40a6c811158a 0x20ec41b82d30e32 0x40c01788310f9e 0x6f651e882482bf) (w 0x2342151c16f16fd 0x40c174ca7906a6 0x21fc04a886085d7 0x5e44d58aee812b)) (q (w 0x243412a81cf0546 0x9f453c80950692 0x185c08182eb0586 0x2560fe86651196) (w 0x212087c0db021d 0x24bc06c803b064e 0x5451e882515de 0x21fc45e812b0442))) (q (q (w 0x232c30b816f0fde 0x160c04084d88547 0x121c46984990b0a 0x1c6401e803b01e2) (w 0x27d44658a8d05a6 0x1a141d740f183fa 0x187c037880d0c3a 0xfec00a810f01e2)) (q (w 0x2084282822113a2 0x206c3e588191806 0x1822078c02f103a 0x43e095815d10ea) (w 0x7b4087823102f1 0xc9c0e781b10036 0x243412a868b064a 0x9f41a482e50212)))))))) (q (q (q (q (q (q (q (w 0x19dc1518a3d01e2 0x1994465861705a6 0x40c04a83d503fa 0x5e200dc15f0a42) (w 0x307c0bc409580d6 0x185c45783bd023a 0x3132078c83b1196 0x28fc3a4411d8206)) (q (w 0x20dc08e815507f6 0xbc081801b09be 0x1b0c0938704823b 0x180c3fb832703a2) (w 0x9a453c81090d16 0x224451e8821172a 0x19dc42e87e7110e 0x1994465861705a6))) (q (q (w 0x30920afc02f03fa 0x96412e80df064a 0xd241098109121a 0x220c3ef881d04fa) (w 0x1994169867710b2 0x13ec0e0423183fa 0x205462c83490212 0x141445883f110ae)) (q (w 0x57c53c83530462 0x19dc081801b01e2 0x4740fe89f505a6 0x12b456640f1805e) (w 0x4844df810500fe 0x5541de853d0416 0x6c26f811d01e2 0x208200dc02f0206)))) (q (q (q (w 0x6c08185e50162 0x6c51e818307e2 0x20ec0a6883680ff 0xb4c38c88310f9e) (w 0x187c40b86888163 0x364577820d041e 0x2094095822101be 0x1fbc43f889d117a)) (q (w 0xb4c33b816f1116 0x2082078c8cb0c2e 0x2aa2082cb950f16 0x207459f851f1206) (w 0x4140fe89f502de 0xf5451e80b101e2 0x40c017801b00fe 0x5e4107861e823b))) (q (q (w 0x364013810f15de 0x70419281b101be 0x2434166825904ba 0x9f41a482e50212) (w 0x3c408283fb023a 0x1fc1ea8a3d0162 0x232c30b82d30cee 0x40c00d81fd0cca)) (q (w 0xc9c382407f805e 0x1a2c4f381f10a46 0x22645ca882109a6 0x7f44fa885d1122) (w 0xbc53c87d90de2 0x9c26981968163 0x7042fe80cd08b2 0xb9418d82cd004f))))) (q (q (q (q (w 0x8c4282874504fa 0x28f462688af0162 0x7f438489f50cca 0x2c601781030036) (w 0x9641578b630705 0xc6c637846b003e 0x33140f883490212 0x2044562824d1926)) (q (w 0x20d441b8833181a 0x19dc41887cf1076 0x7f44fa82d30e32 0x3c64cb85fc803f) (w 0x5e438f86fd00c6 0xffc2478119027e 0x134c13e84ad0b1a 0x225444e88250482))) (q (q (w 0x7f438488cb0c2e 0x4160418ae70c32 0x9f41a482e5013d 0x224444187df103a) (w 0x7f433282d30cee 0x2a7c04380f0813f 0x9a441086db14f2 0x7f433280bd172a)) (q (w 0x32cc53c40878106 0x1d1c59f8aa906ea 0x7f44fa809f07f6 0x9c34540f1805e) (w 0x3c413e82e50636 0x41404f80870a0a 0x2c41ea8a3d003e 0x6c0fe870913ea)))) (q (q (q (w 0x6e03f802f0206 0x204456283131015 0x20ac2d0825f147a 0x1f3c41d883d1066) (w 0xb4c38c86cd1062 0x1b0a00fc02f0036 0x7b432a860902ba 0x2434192832703a6)) (q (w 0x22343f9827d0212 0x255a013c897104e 0x24942f787cb05de 0x16845ce832b17ca) (w 0xd040c7824b004e 0x19dc2b1801f147a 0x232c30b82d30e46 0x148400d81fd0cca))) (q (q (w 0x1974403401f805e 0x217a013c8ab10fe 0xcac013815502c6 0x1484445883b1156) (w 0x119c235860e804f 0xb4c391849b1222 0xab428586a280ff 0x14fc23581090b9e)) (q (w 0x14cc1a18811158a 0x1fc41783bd147a 0x1f3c41e88330b42 0x19dc29084df1062) (w 0x1f2043c2d30e32 0xc94193803b0db2 0x92c41381090622 0x1fcc57989d1147a)))))) (q (q (q (q (q (w 0x5bc4408c71111a 0x232c30b82d30cee 0x2b9c30c81fd0cca 0x8bc3ed81ea80fb) (w 0x24942f784b305de 0x16841958ba517ca 0xb4c391867700fa 0x3c60ae86088163)) (q (w 0x1f8412b832501be 0x98408481170622 0x67c44687f3104e 0x14f4125853f0416) (w 0x2c41de8a3d0a66 0x148426f8027010e 0x199416987230cee 0xbc573861903fa))) (q (q (w 0x7e00f85630036 0x20c3fd83890fa1 0x11ac15385ce804f 0x1bfc38c872308ce) (w 0x14142d082d311d2 0x20ec41b883d1066 0x1c9a043c8310f9e 0x262c0aa80830712)) (q (w 0xfc4431807d192e 0x21c26f88ab114a 0x222c0b181bc80fb 0x1f2c23582a68163) (w 0x2e5417288e91036 0x27c37f87230942 0xcac1698b5513ce 0x1f40588a3d0b42)))) (q (q (q (w 0x148400d802f010e 0x1a541fe401f803e 0x196434b825f0df2 0x17aa03ec65b0cbe) (w 0xd0c2e7833508ce 0xa0c16182e50212 0x2042c480ab00fa 0x1c644fa8709124a)) (q (w 0x7f42b1867f0da6 0x168446588df05a6 0x20cc606808715ce 0x20c43e7883b107a) (w 0x90c356840e80fb 0x73c06c84290c22 0x16342c48325064e 0x7c412a8681153e))) (q (q (w 0x9f417281090c06 0x1c2451e88270496 0x7f433f866913ea 0x1fcc44f8ae709a6) (w 0x1f444b88ab111a 0x21e017801b003e 0x27e10685450a4d 0x49c30482bf0ca9)) (q (w 0xd4c412826f05ba 0x1bc40f9809f14f2 0x2e944f386170c32 0x232c2698ae70fb2) (w 0x222c3f78895113a 0x1f4043832b0ac6 0x2ae017801b003e 0x1c8c17682ef161d))))) (q (q (q (q (w 0xcac1698ba513ce 0x20412940b18fc6 0x2cfc40e881b0f96 0xb9417682ef065e) (w 0x1c6439189f50942 0x7f45aa89e70162 0x28f42d0832b05a6 0x1f42b180870156)) (q (w 0x21e017801b003e 0xf3c06683ff18e5 0xb94340858d0382 0xdd451e882704fa) (w 0x22942698abb1552 0x1c6444b88ab113e 0x7f438489f505a6 0xaac1fb860c8157))) (q (q (w 0x227445189f10163 0xb4c391888b0fde 0x4162b488988207 0x224463584d30101) (w 0x1284117810515d6 0x16844928b550bde 0x2e945f281f30206 0x1c8c4fa80ab0656)) (q (w 0xb4c0fe86770e32 0x6c017807d010e 0x152c293401b803e 0x1bec38a822d0606) (w 0x1c2419283270c22 0x8bc293401f83fa 0x7b4103407d841a 0x279c574801f03ee)))) (q (q (q (w 0xf418f408189a6 0x18ec0bc863f002a 0x8b414083050606 0xc9c30881c30e2a) (w 0x1c244658617064a 0x28f4413403d83fa 0x14fc09b8364810f 0x28c13c86868157)) (q (w 0x762081c63b116e 0x28f414b410584aa 0x9d208ec83b022f 0xd240848c6f055e) (w 0x119c51e8811158a 0x31c408e8adb0c52 0x20cc41d87cf1062 0x6c16987190cee))) (q (q (w 0x28f4601411d805e 0x4de0e8890c8243 0xc9418280df021e 0xb94084868b0456) (w 0x19dc09587db0692 0x4840fe866505a6 0x474095887f10ee 0x1a44416411d805e)) (q (w 0x2b142a4809109ba 0x20ec00d8a3d1022 0x48601782d30cee 0x20dc41e893d155d) (w 0x2182090c83d0242 0x14c031837507d2 0x2094071890507f2 0x1fbc23c8a7906a6))))))) (q (q (q (q (q (q (w 0x17f44658617112a 0x12b464f86c907fe 0x46c08c88ab0f46 0x1b240b98868827f) (w 0x424256868b060a 0x5bc40e898505ca 0x53616986770232 0x8c348854909b9)) (q (w 0xde417883fc82ab 0x18245e3843d064e 0x1f2c0ae83ff0d42 0x38417682ef091e) (w 0x24414e849701c6 0x17f4230894d0fd6 0x46451e814d02aa 0xb4c38c86cd0cee))) (q (q (w 0x5362b188cb0d6e 0x5320afc0e30d15 0x21a0a6c01b005e 0x17f421687eb01c6) (w 0x4fc0a6811917e6 0x6c08e81190242 0x10545394087805e 0xd4c1018b94829b)) (q (w 0x11a4217880114f2 0x123c1ff843d072a 0xa743f5849701c6 0x5342fe8461129a) (w 0x1c64366811b08f2 0x4fc46586b705a6 0x6c08e81190242 0x10b208dc087005e)))) (q (q (q (w 0x223444b862917e6 0x5cc1fc414d914a 0x46c0a6418383aa 0x474090813f010e) (w 0x21e08c801b005e 0x20f208dc0e305b1 0xabc0ed4117822e 0xf94637825d04b2)) (q (w 0x2044562834913ce 0x1c6408b8837147a 0x1f3c418801b05a6 0x45e01788331076) (w 0x47630887150a1d 0x1a22090c7ed1155 0x1594035825d04b2 0x1940ba830a827f))) (q (q (w 0x53631d8ae7032a 0x2e3c37e8cad1931 0x266430f83e7006a 0x6a443080630fde) (w 0x13740a68a790eba 0x228c09f886111ea 0x1e8c3c085fd0242 0x38c06c80df00c6)) (q (w 0x18ec11080cb03d2 0x22ac43f8a3d104a 0x6c017888b0fde 0x8da090c117010e) (w 0xbc3f6418f80ca 0x21ec0258820833f 0x12e1f887e7110e 0x18a44f384fb15d1))))) (q (q (q (q (w 0x216462c88570fa6 0x28f431d804b10ba 0x4840cf801b005e 0x187a025c087022e) (w 0x1b6c06c8035031e 0x1f9c4438821000a 0x165b6801507aa 0xf2c1e381a91881)) (q (w 0x1e6c3bc83230792 0x32c069810907ce 0x19dc0b7881d0eaa 0x12fc3ee41bd85a6) (w 0x187426b806f006a 0xdcc1ff84190dba 0x119c23584510902 0x2aa4271862908b2))) (q (q (w 0x26640188375037a 0x27d44658a8d07aa 0x33400a806303fa 0x6c0028a7907f6) (w 0x12c08b8121033e 0x5e416986770c76 0xbc51e88cb0c2e 0x80c4104005810e)) (q (w 0x142fe871f08c2 0x21c090819f0036 0xbc51e88cb0c2e 0x1d7c0d48166800b) (w 0x9543d2818f0f06 0x92c06580d901a6 0x5433b8a3d104e 0x884169863b00c6)))) (q (q (q (w 0x1444687f31102 0x1608b80870242 0x283441b845907c9 0x2b1407185fd02aa) (w 0xbc41d88331022 0x2e9a018c0cd0036 0x17f42568691028a 0x209406580e30f46)) (q (w 0xfb421386ca806b 0x5bc62c8b3d00d6 0x25c343404b929a 0xbbc02589bf103e) (w 0x1f2c4ac809105da 0x17f438f80db1036 0x18c35b86cd02aa 0x232c30b8179002a))) (q (q (w 0xb4c33b8031006a 0x1451e80870c76 0x1372025c02f0036 0x1be20a869111ce) (w 0x22a440d81cd1041 0x12c03785fd0e3e 0x140b78031006a 0x185c16986770036)) (q (w 0xbc51e863b1196 0x44c26e4031810e 0x38c3d285fd0d22 0xc441e88270196) (w 0x6c0178a3d0c76 0x279a002c005010e 0x28f4018c8250e6e 0x20ec195887f0256)))))) (q (q (q (q (q (w 0x17141cd4035800a 0xfc4488807f06be 0xd240fe866505be 0x20bc3e7883105ca) (w 0xb4c33b8c03173a 0x300c5ce88330a42 0x2e7a025c2d30cee 0x71420c80ed1606)) (q (w 0x9d43a488371226 0x11642338695118e 0x249424d891117c2 0xd3c08c82d30cee) (w 0x8f441787cf1062 0x300c1a48b9d0096 0x12e169867702de 0x1be3e782df105d))) (q (q (w 0x2e742c782ef0549 0x1bc195824b17ca 0x19dc492852100d6 0x12c0bc863b05a6) (w 0x232c30b801b006a 0x142f2802f147a 0x1bc47a834080df 0x185c025817900c6)) (q (w 0x28f416988cb0cee 0x6c00285e5005e 0x74c143404b806a 0x1c7c5fa8a9f0252) (w 0x20cc4178811158a 0xa12037c01b005e 0x18ec45b858f01b6 0x2e741778c031036)))) (q (q (q (w 0x1bc195824b17ca 0x185c3328925147a 0xb4c46581fd0cee 0x6c01a804b0bfa) (w 0xb3201ac0050bca 0x1822025c35f0ffa 0x37c0ba8287026e 0x12e09481250096)) (q (w 0x126c48884590091 0x42419a804b00ff 0x20bc4088ac5124a 0x20c43e7883b1066) (w 0xb4c33b81fd0cca 0x6c51e8005005e 0x300c0958ba28097 0x187c0748818810f))) (q (q (w 0x6d4051803b002a 0x22dc2c781790e6e 0x40404382a10c76 0x12c1958be5100a) (w 0x1a0c4658617086a 0x142f282d30cee 0x1ba01aca3d006a 0x2062025c83b124a)) (q (w 0x12c043871f109a 0x185c33280350bfa 0xb4c46581fd0cee 0x2f3a01ac005147a) (w 0x13b409a8497066e 0x10405080e10922 0x11e40c183f90746 0x46416987230cee))))) (q (q (q (q (w 0x13a427385ee8083 0x6c5f980348097 0xd7c3fe406f8232 0x1a043328335014e) (w 0x17f407181fd13ce 0x20c400d800500de 0xbc419883b0f9e 0x1be51e8ac51022)) (q (w 0x12ac3c740878c76 0x11641db87f9174e 0x137404380cd141a 0x1400d802f0d22) (w 0x21e51e8ac5006a 0x21c048c2190bf9 0x1be51e881100de 0xcac4f380fd0045))) (q (q (w 0x26fc21b805a810f 0x24141fc806310c2 0x1fbc44a882501c6 0x232c30b84790bca) (w 0xcac4f380870bfa 0xbc0028a3d00de 0x10f204bc01b006a 0x11741ff860d072a)) (q (w 0x1fac24b8173091e 0x2e743e58959129a 0x19dc08c8127012e 0x232c35b86170d9a) (w 0x17f416987230096 0x28f4037832b010e 0xd600d8005006a 0x18ec17680a30509)))) (q (q (q (w 0xc439b88b70b1e 0x7cc391804b006a 0xcac5d282d313ce 0x6c0028a3d00de) (w 0x6e5d584c0800b 0x12018cc1f1209 0xd65e980058332 0x9c2037ca871461)) (q (w 0x291c51889830492 0x1401a84e10116 0x317201ac00500de 0x25c466140878b36) (w 0x30240b6867915ba 0x178c2ee82db0576 0x31fc2e440978b6e 0x2bb452381ad012e))) (q (q (w 0x14fc51882551656 0x25e2898a0303ce 0x2862db82f90bb9 0xb420e85910dc5) (w 0x226c1f581fb156a 0x11c405085c905f6 0x28c40438ab1012e 0x280c289816f148e)) (q (w 0xd62016c035000a 0x312413585c905e6 0xd40b78a471462 0x2724016c02d000a) (w 0x1f9c4438210806b 0x21e5788adb10ba 0x1e4c3b884970339 0x32c0f48049019a))))))))) (q (q (q (q (q (q (q (q (w 0xfc4415823d13a2 0xba4578816f010e 0x21a01ac02d006a 0xd4c0a588d107e2) (w 0xd42758af114f2 0x7a45884035805a 0x746268af1010e 0xb40028471147a)) (q (w 0x28f400e4087806a 0x21c2fe80b501c6 0xda201ac03508b2 0xcac497408784ba) (w 0x2b6c45288371042 0x11c40c6877c812f 0x8cc014886708b2 0xc8c17e87708143))) (q (q (w 0xa443380af08e2 0x4ac05083f10122 0x2464688af1189a 0x242050c0290275) (w 0x344524091947a 0x15a051c12b07e2 0x28c42e88631762 0x21a051caf1189a)) (q (w 0x1b418e408785c2 0xd404880a2814f 0x1bd2016c005005a 0x149414682290c9e) (w 0x185c31f86f106da 0x20d446583a50fb2 0x40a048c82b181a 0x1bc404081f9003e)))) (q (q (q (w 0x7f43ec84d313ea 0x216442b87d310b6 0x2a5a051c0050b86 0x19f42fe83d90802) (w 0x116446586b70ade 0xcf454b40b59222 0x17f4070817c81d3 0x244422c80b501d2)) (q (w 0x1f3c419883d1056 0x116402f40b59062 0x3a6269803c80bf 0x309a05ac0b5105d) (w 0x159418882cb04aa 0x1fcc53c827d0ee6 0x1fc4138863111a 0x1994110812b00c6))) (q (q (w 0x3b6573861903fa 0x21d440c81631101 0x5c407685fc81fb 0x4ac00a83ab001a) (w 0x2d407e89d10442 0x185c26f85210126 0x1b6439540ed9196 0x15945778325064e)) (q (w 0x221c41087590f62 0x199416986770fce 0x3b41f8800503fa 0xec03440fd8256) (w 0x2bbc06c8325064e 0x1f4c40a808713c6 0x5407e885710ba 0x19dc4e882210256))))) (q (q (q (q (w 0x3b4573861905a6 0xb40768c4d15e2 0x9ac5dd40ed947a 0x20ac1f9874901fb) (w 0xfcc006875e8203 0x1dc07e8aff0256 0x125c2a6896281fb 0x23fc426892b104e)) (q (w 0x1ce43280728227 0x17f446586170226 0x1fc43140fd81fa 0x1dc42fe80a10227) (w 0x20544e881e901c6 0x40407e8855047a 0x28f4016816f06b2 0x4fa050c0ed000a))) (q (q (w 0x209c452888d0fe6 0x2744110800d002a 0x3c006c1130256 0x234207ec12b0052) (w 0x3f42fe89d101c6 0x3b40508af1189a 0x2d2050ca3d000a 0x158c41780910bca)) (q (w 0x8b427182e68123 0x278c02c83250e2a 0xdb42268c7704fa 0x17f403f80a305ea) (w 0x274411081a1019a 0x2a3430b85c30256 0x18640fe87091196 0x143ec86f115ce)))) (q (q (q (w 0x1dd2051c0910ac6 0x116423880d9011e 0x206421a8ad7081e 0x102c18a408f87fe) (w 0x10a4356808f0bfa 0x47c2c680590b3e 0x9f4269852300fa 0x215440c88790aca)) (q (w 0x28c43b87db10ea 0x7f438486650122 0x16600287d90de2 0x278c19383f10f21) (w 0x18644658a8d05ea 0x54066812b15ce 0x278a047c22113a2 0x205442d808701d2))) (q (q (w 0x216442b885d0fa6 0x6842fe807f011e 0xb4c33b85c30256 0x18644658a8d0c2e) (w 0x1646268af115ce 0x28451e802d000a 0x24446178a2480b3 0x23e21a8077107a)) (q (w 0xdf4071868d0881 0x10cc354808f0bfa 0x20341b680a70002 0x232c1d286170d6e) (w 0x20cc4158811106a 0x322047c8310f9e 0x218c44687f305ce 0x274403f8a8d104e)))))) (q (q (q (q (q (w 0x5bc01481a51196 0x246047812b09ba 0x232c30b89d702e1 0x244051c5fd109a) (w 0x31ea048c4dd011e 0x5ac0c3810f0446 0x1cdc17082dd08e2 0x1d45f2877505b6)) (q (w 0x1f6c03b88810656 0x185c05382d30cee 0x17f203bc8551196 0x215440c807700e6) (w 0x32039c091105e 0x4ac26e8029034a 0x13740518073189a 0x1cc5788073189a))) (q (q (w 0xb400280a100b2 0x125c246400d947a 0x1665e28490805b 0x69c07085d503c5) (w 0xfc43f38887114a 0x17ec2af8bc280ef 0x16a413a40918f2a 0x2fdc0f340a18942)) (q (w 0x221c34680fa8147 0xfc407085d5016b 0x232c30b867d02f2 0x10cc1f880b48193) (w 0x2394064806d00d6 0x1b646586b706fa 0x1d2205ac9a11749 0x1441583f300de)))) (q (q (q (w 0x22c1248a308193 0x144c1ac891b09c2 0x167c0558b6481d3 0x1abc068832b05b6) (w 0x2ae00e8827182e 0x218c1f989470ebd 0x5bc0748359016a 0x29e205ac0c9000a)) (q (w 0x20ac1f987490642 0x20403e84208193 0x13343ab807d89a6 0x1d4c3a0856504aa) (w 0x158c1f987470eaa 0x17940fe870913ea 0x3440e3820081a3 0x32453c85c30642))) (q (q (w 0x14c03584028193 0x38c48280a708be 0x20ac408816506fa 0x5bc41887cf1066) (w 0x8b2035c8cb0c2e 0xb7438a820909c6 0x1c7c54f804d0246 0x232c30b827d01c6)) (q (w 0x3460fe87090cca 0x2d43ec86f10191 0x326002800d147a 0x2b54541822516e5) (w 0x149410383a903a2 0x14fc281829f1852 0x15dc4d285791532 0x29e4418826b1136))))) (q (q (q (q (w 0x2e243a48835181a 0x20cc415881107e6 0xa7c32a40e989be 0x27c0fc89a50c0e) (w 0x1d1c59f89fd174a 0x74413881f01d6 0x158c40e881b0f96 0x1952076c1fd13ea)) (q (w 0x27c0f980fb85ba 0x1d5c5d28be509a6 0x1d7c3aa87530e82 0x227a07ec2d30cee) (w 0x1082087c88502c6 0x30a42698081041a 0x1c244fa8897111a 0x3ea089c5e103fa))) (q (q (w 0x24cc02581f3044a 0x44c1958ba517ca 0x15dc29f810f0bc2 0x3b413e80fd04d6) (w 0x19dc2b185c31712 0x29e426f82d30e46 0x18e2076c0e907e6 0x1dc416d80fb8b3e)) (q (w 0x9f40c88be50b12 0x216440a886309a6 0x3a45c480ed10b6 0x7f438482d30cee) (w 0x12c0d340e989be 0x1c8c07180d10656 0x25421940d185a6 0x1a3447280e10baa)))) (q (q (q (w 0x206c0b2837d034e 0x5bc0c080d1103a 0x27d446586b70c2e 0x73c082409583fa) (w 0x5045d2893300c6 0x2054431827d120a 0x3a42fe806b012a 0x185c33286f10192)) (q (w 0x2d446581fd0fb2 0x28f400680050b86 0x239a05acc4d012b 0x1344270858d07fe) (w 0x38631885648193 0x2fc3cf81430db5 0x324065819b07e2 0x29e40fe870904fa))) (q (q (w 0x2f0c1a3809081d3 0x16ec50b40918a5a 0x1e4c2568a790122 0x32c13e80c901d2) (w 0x2d40fe870911a2 0x140068095147a 0x7bc00b810a8123 0x50434581230362)) (q (w 0x241438f8039189a 0x185c33288d101c6 0x2442fe88cb03fa 0x24604a8a3d09d6) (w 0x32650283ff1611 0x13bc17185030015 0x6c40db87df0c06 0x3a60fe89f50cca))))))) (q (q (q (q (q (q (w 0x221c44c807d06cd 0x170c24983f11122 0x7f438489f50bca 0x1426f87d90de2) (w 0xffc5fb85f480fb 0x3b62c4858d0b3e 0x12b4249885b09a6 0x3a403e88590f26)) (q (w 0x234405a80cb04fa 0x340fe8709012a 0x1404884df147a 0x20543e5806c80fb) (w 0x215c346406d903a 0x6c400b843301a2 0x1c7c0a080390246 0x3dc035806d120a))) (q (q (w 0x185c332807d0bfa 0x5bc04888cb03fa 0x25451e80050b86 0x1b620b87cc80d7) (w 0x1f651e809511a1 0xb74112812300d1 0x24cc497872105c2 0x2294070832b17ca)) (q (w 0xb4c33b87e7110e 0x185c0538ae70c32 0x1fca048c27d1196 0x6cc0db87e3101e) (w 0x2d41f8809081a3 0x24604a806b00fa 0x2f9425082dd04e9 0x218c42e8057174a)))) (q (q (q (w 0x24442b882b0fa6 0x25403e82d30cee 0x21c058407d80d6 0x28a048c057174a) (w 0x2c9c0df40a3882a 0x1d40a1877d016b 0xfc405f88a50f3e 0x216a05fcb790196)) (q (w 0x1f4c431885d042e 0x28c62680bf10ae 0x8c3488b7909b6 0x1f451e800d0b86) (w 0x2df433e40a3800a 0x14205fc815051e 0x251c05f80e30272 0x3451e816f06b2))) (q (q (w 0x2fe05185fd000a 0x38c31d80771899 0x13a03bc2d30d9a 0x1a2c5d280571736) (w 0x20ac3e9886310ba 0x1adc030807710ae 0x38c02888cb08b2 0x28c2fe80bf11a2)) (q (w 0x1403e8a3d001a 0x258420d8294809f 0x39a028c4a91402 0x11e4028882700be) (w 0x8c2fe88111036 0x137416987230cee 0x17f41be83f90166 0x207440a87cb0046))))) (q (q (q (q (w 0x6c4085405188f2 0x41c5b5405f83de 0xb42030c45908e2 0x9f45d4812300be) (w 0x17f4127877080bf 0x1de06680e301a6 0x18c5b587ab0ed9 0x17f4015896908e2)) (q (w 0x185c051c0e301a6 0xfa403188cb0cfa 0x27342ce40b3870e 0xdd45404025804a) (w 0x12b464d40bf87d2 0x27c41ff802c81c3 0xc2418383a30b1a 0x207459f82bd145e))) (q (q (w 0x141c034402d8232 0x16240cb80a5055e 0x1c244fa830f0b1a 0x334573861903fa) (w 0xc5406b840e80d3 0x47c2c6809f0852 0x1c24332827d09a6 0x49c3ec86f103fa)) (q (w 0x4ac43a87db0246 0x1fc44b40a587ee 0x197466340d790ee 0x182422c806103e2) (w 0x5d427482af00d2 0x134c113820f0b12 0x27d4497827d15de 0x34c06f81fd0e12)))) (q (q (q (w 0x89c04240618c76 0x2bbc06c81b30076 0xa6a00ac015125e 0xcc229403b836e) (w 0x23c16f40338012 0x1a4441787cf1056 0x137440880e30bfa 0x21620b842480d3)) (q (w 0x12441ff8b571379 0x21433a83c30916 0x34e48880e6811f 0x1eec2cf897b0b11) (w 0x7f4384802b140a 0x23e07a808e81cf 0xcc44a48bd50be1 0x3a61698723094a))) (q (q (w 0x3d64b082b71401 0x65a07bc6910bf9 0x25ec13e8ba9019a 0x1c244fa8ae70cd2) (w 0x26b43e340fd83fa 0x4163d787bb12f6 0x29e2083c21514f1 0x260453c410b84a2)) (q (w 0x45e45f8a788227 0x29e208fc95514f1 0x91c53c41218e5e 0x4a62f68a78824b) (w 0x29e209ac52d14f1 0xf7453c41378336 0x4ee5658a788273 0x29e209fca1914f1)))))) (q (q (q (q (q (w 0x22453c41458712 0x5563738a788113 0x29e2096c12d14f1 0x64c53c41658436) (w 0x4060808a7882db 0x29e2055c0ab14f1 0x242294027804e 0x1e9c01987c482e7)) (q (w 0x101c1b740338f72 0x1e5bd800682fb 0x60e2688c6909b5 0x120412c82af0385) (w 0xda404385cf0212 0x1c640b9846708d6 0xb4c2e383e50cee 0x1efc28287b90f4e))) (q (q (w 0x1f0c3dd82c31726 0x16042664109800a 0x1f0c16986770a92 0x279a084c109000a) (w 0x1ebc3e2832b0066 0x266c03d81728067 0x1f1419587b70c5e 0x132c5a7857480f7)) (q (w 0x5cc12a8c510a06 0xb4c4f3814f0e32 0x1f1419580330f7e 0x1f0c3dd8b930212) (w 0x2fec00282c30f5e 0x964192811c8067 0xd244f3871904ba 0x24e2084c2e505a6)))) (q (q (q (w 0x5e208ec46117de 0x137c525414f802a 0x2a7c0e9809882f3 0x20dc0ca871f120a) (w 0x19a447b87af1066 0x2b6a04cc1b115ce 0x5c4df861f07f6 0xe409180630362)) (q (w 0xf5438f89050282 0x133a0c3c2c3006e 0x279c16d864708b2 0x3c24b87690646) (w 0x1ed20c6c2d30d9a 0x1f3c41888370132 0x331c22d82748133 0x57c3d387b90f7e))) (q (q (w 0x2bc24b8099064a 0x2664f38ae90646 0x63e01981790319 0x27520c8c06b0f5d) (w 0xa20c9c18f00d6 0x812007c00f16f2 0xb6c256809907e2 0x2ec22c864710ce)) (q (w 0xdc4ea800d01c6 0xb0c0c78193001e 0x47c4ea400f8066 0x2fec00785570332) (w 0x13a42718588801f 0x2665fd87ae8053 0x1c7c00b81b101e1 0x2422078c9050282))))) (q (q (q (q (w 0xffc27883770a06 0x33422a845106ea 0x27d4573866905a2 0x47c570418f83fa) (w 0x64e5fd87af00fa 0x37c304815d029d 0x2ba4345822b064a 0xa457388f70a36)) (q (w 0x53e13e81fd0e12 0xb240e9815d0c75 0x11c4193818f0c12 0x4543c1818716e6) (w 0x53c16d82e305ba 0x225c452807d010e 0xa40b187c50fe6 0x23dc33486190e12))) (q (q (w 0xb4c57381fd0cee 0x9f400780330a42 0x2f14360418f8326 0x63a0c9c3bd1686) (w 0x14fc29b418f97f6 0x28940fa820b0746 0x6ac095862f1266 0x1b540b98c8f080e)) (q (w 0x82c196419584fa 0x5dc13e86d51266 0x2fec0c784df001e 0x31c400a863a831f) (w 0xa40b187c515e6 0x2b9c0fe88f70e12 0x24b4154401584fa 0x5144b8878f0232)))) (q (q (q (w 0x20c43e7802708f6 0xda013c3bd107a 0xb0c01380318062 0x3c4658617031e) (w 0x15c41d181e4804f 0xfdc49483e709f2 0x20bc0a489110936 0x63c2e1802715c2)) (q (w 0x232c54688310f9e 0x21c391800f107a 0x20dc01982d30cee 0x24da013c7af189a) (w 0xc404187fb028a 0xb0c3e280cb0f4a 0x19f2018cae711ee 0xf845074145983e))) (q (q (w 0xb1416381450f76 0x12c0f982dd17be 0xc41958ba517ca 0x19dc290819309a2) (w 0x2b9c30c82d30e46 0x2bca018c1fd13ea 0x2b9c47b800f0e02 0x58e00c84f0828b)) (q (w 0xfec2ca861f0ace 0x1cdc01c8adb119e 0x2e940fe89f50cfa 0xb74391832b0096) (w 0x65e169867717ca 0x9ec0cb823b0f7d 0x2f7c0da82c5058e 0x2f9402581f305ba)))))))) (q (q (w 0xc40a2832b174a 0x3c2e1852107aa 0x1c8c33b8027031e 0xcc573861905a6) (w 0x159c0b188588063 0x2cb42ca82130c3e 0x12c5d281fd13ea 0x49c33e82dd0e46)) (w 0xb4c33b8be50e6e 0x1458656 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,1040418382992457758),(2,16644522015),(3,69823362217048873356296358),(4,1761313),(5,75264487753119371585069080),(6,981897980946939935),(7,9335133494415654862903),(9,8701401335480732963349955216662553),(10,5111707018198229673814347408138272),(13,8892389109851388731506),(14,119309226369078),(15,4036603680928788265304912132200573380002644002),(16,1058472920454709362),(17,986406528108871734),(18,8338860649461973041266),(19,594282251735224921717989629984),(20,203417369485362),(21,127008090284239),(22,284383559821217172344920345452291851139774541633863707),(23,136354945515551),(24,594282251735319512710038085664),(25,1117021915640709175),(26,69823509791004757741273119),(27,14362787926),(29,4206335084793312657414),(30,1382809556954843590091062144868479267229663263),(31,86442144147048117584379915),(32,2442101759366151978968425057591092927604711451),(33,136904701427881),(34,15704342561),(35,2332729671694228797331117286088726),(36,65289926773522866186215450),(37,208915598712892),(38,123615579906890551083130902),(39,1040444776102756383),(40,41376886865294350178043729655256842271),(41,47834259308566),(42,13892722827),(43,563012082002780192),(44,1058470171944501402),(45,623996742056138865518175526967),(46,517972787932028935),(47,51509917566327511716459643920892116998),(48,188588702612368905185677804622401246348244473321087002),(51,282267860447734166629275320337),(52,328071086296125683925811072467196396691479),(53,9334980345082570604575),(54,66196621674212228617781302),(55,136905372786833),(56,571990866776021933899389329430),(57,338961285193281095766812555645094738526239),(58,562982392705581081),(59,5050862271313015344525336002158615),(60,8117553798961654112403),(61,41875103823744072761008423797384470558),(62,927843785537486879),(63,7932662951678455308314),(64,4036603680928788265304912242890043921801691168),(65,14698537099),(66,986407080079597715),(67,1441214006856851488),(68,127008023109791),(69,1121528813870399654),(70,1117021915707818015),(71,4125957765538992014025039784228984939442749470),(72,6490680592334458338469295243411488),(73,139104396075234),(74,8892258487313541365791),(75,623994323392626722030972960799),(76,12482723870),(78,13208954253494086066246),(79,13356005718149585920045),(80,309520375144828895321053863970),(81,389324404664698830578083149166215768039447),(82,318540519436469501580852173003409827553307),(83,10551893424771143294983),(85,5111783787106088913473426736726048),(86,75264487757631765561573488),(87,1139547609687883890),(88,2535581007247792741303312011509792),(89,41376907145230794609018828846126071839),(90,616562754185024769432535253106),(91,76171477274726773384159287),(92,1139547605325471858),(93,7600454922966447415318),(94,1080984320984899696),(95,6937123888874626202336520194162775),(96,9335174030106943537182),(97,1139547610761887925),(98,623987673119585815857245446166),(99,284757040333796326963105349664),(100,916150893558925516147774087266),(101,265742616732360733),(103,1085494518353674416),(104,138554169499683),(105,309519467896949264999437090848),(106,247614304908503979427350446111),(107,623991301078208245861194129434),(112,1139532216457740321),(115,41377089726531611257882184406868049950),(116,9187307279762229297181),(117,1135009372893020214),(118,111834973357766817956511794),(119,981868287690743863),(120,3457004807909685036328169793717562286308327455),(121,4243016879569996300310),(122,76473745587089785239273586),(123,8338914711901907599446),(124,9335174030111171895410),(125,1121514517064523893),(126,318540188954993883128265057253411095240734),(127,76473265746556739791331473),(128,1085496716638502970),(129,19109822904841900322993826641530314778),(130,61481906586361469475084013708197158942),(131,15772000427),(132,20605488388512722830974282736544792608),(133,1400975),(134,916141522391061676920597569591),(135,76170960229920369300398112),(136,12214255646),(137,129207784562861),(138,777461105199692869254003482673),(139,13893189777),(141,66195551506313385737445399),(142,9335137998007966556216),(143,15772278929),(144,1121525515335049330),(146,1062978718568890545),(148,130872492118500487259742230),(150,1121523314633981982),(152,75263971181234360897831026),(154,136904701657257),(155,127008761372807),(156,792721505616273543),(157,139103993348269),(158,14698537105),(159,127558852821161),(160,93695994163116321102151711),(161,14698127499),(162,172125251039627692410814793465148117828070350419836946),(163,74962256073004388922425374),(164,13892722831),(165,36225803781362843976263949142540419103),(166,18777373827515850492025972285337903119),(167,2332739565541992721744220328820767),(168,66499000662538279307149450),(169,16174932113),(170,136905372786904),(171,810745250310135841),(173,891425031574052344718489354278),(174,14351832620417824284678),(175,3209999211993493667871),(176,16980517037),(178,129758144454795),(179,792721505884709006),(180,1625818158386462726),(181,1121515066619011186),(182,132502493839393),(184,5801393134317497750423480742182943),(185,704545),(186,14351814606019314769930),(187,102265185058849),(188,1139539913777733747),(189,1288047087694561294),(190,75259875432023017860251670),(191,20771621603098540048358049804645171234),(192,1612415116274950179),(193,916146661986501892092209881143),(194,15089945614031377539106),(195,3457004828681610910245478350489793921724710943),(196,544758907212647124888466907281),(198,1139547610693910560),(199,8855495627749337227319),(200,76472158986940063462932512),(201,129207784661199),(202,5111749120251037375838562650873889),(209,94906506713487256041439262),(215,80273610948643),(220,91819019944070),(221,94018043199622),(223,124804368777350),(225,14905419600110310195234),(228,108211921663782136115421222),(229,65894353213230434427863071),(234,463918595677175822),(235,1324114368224616454),(238,626470202364374810015726174265),(239,1040445325859299417),(240,15503515783),(250,68726725247035),(252,1612345298024603689),(254,420),(255,8855477611153751400601),(256,1139547611097399374),(267,2535598340524442599377111708090400),(270,3691380761),(271,132506923425978),(278,921139219441970303187357696050),(282,623987672086680748717123051550),(284,391236204690559708058771275806),(287,76170370127768642862186526),(290,442401),(301,16980516913),(305,8486470661086244921458),(306,563012083009683516),(307,4868357717036552249655011769237536),(310,51509653890049997393332488773183012898),(313,129207314391194),(314,4169414566804074143778),(324,517972787932479526),(325,11585037196439035723821),(328,131951999451169),(329,16107044897),(332,76171477040524195503800350),(336,450647957179610338971116322833),(344,2442101760363296099647841984705103359971164191),(346,1139543212648005789),(348,37363872916020050857844235003505016070969108004898),(351,7890565455356656166736593024065546),(352,14698536975),(361,413),(362,86441553801713007995387935),(363,940931153109499728501596971040),(383,767579045237236939775961128998),(394,421969577030705656456758333513648002187274),(395,1116979579207753758),(396,12617969311018801094687),(399,1823976541990764550),(406,15772434602),(435,4868357695575536308212293714706464),(447,1121523315305160857),(448,108202661326179745518772275),(457,126458200187082),(463,96722920717973624549802014),(467,8707845090874372104222),(470,1486237360290619402),(491,1139547611097399503),(508,2312449737668424247267662166745110),(521,2535598340524442599377111775199264),(525,120410684416114),(527,8043744285425212391538),(528,33801217365467661710479232388333880489371964375074),(536,23575640055607891937320966),(537,1841990940500246534),(540,104575441104955036557066263),(541,199018785882147),(547,4746653355892999837050313785360439),(548,563013732679901276),(561,136350046027809),(562,1058472916629209118),(580,16980541628),(591,136905372336297),(602,1540278906819895321),(603,111829918476942290041921591),(606,8486430102296889712670),(607,12765628834200420605963),(608,132506923524266),(621,129208120270962),(622,15705358563),(623,15436898419),(624,15705333875),(634,1769933346462318598),(639,9335173996571838972018),(648,16174678189),(655,65893320177534707198853134),(657,13355924648407215857675),(683,10604380193),(714,20771621605576233810990787261303758882),(716,14942272545964605792262),(727,13724918087124272185396),(728,13724936103172250435636),(729,36574249064727902658232346),(730,139104933027954),(731,136905640812658),(739,544997684231725112),(740,9187564043223227007144),(747,13893189791),(756,990912325082046578),(766,14362820694),(769,11437499272096421175334),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(777,1044962121035858055),(778,132506923581613),(779,3514655),(780,3547451),(781,579393721486876025016562384936),(783,23575307942155871548686342),(784,1121528813870309583),(790,3318043),(791,1135026963468754974),(793,4169414570652834480157),(796,1121530462063755417),(797,17594266632214),(798,14499591230488700059682),(799,58830449360938),(800,14794739135668052885538),(803,1139547609419415666),(808,111829881547431942942285874),(810,277328793864097631546246447120),(811,1139547607540146290),(820,3547447),(822,3416379),(824,1139547611097432281),(832,30790016974870),(836,136122750940485778154724214206602305159174),(837,2176968032515577339926),(838,224307083681879),(839,68722698223645),(840,8338914727845095194738),(844,12212194965348715659298),(846,3189129079498501617188107814150684140422447110),(849,37782621630646255477915682),(850,3285353),(856,52174227224088951577941800193437548550),(859,3514711),(860,279804675381690078478268121120),(861,127008761307271),(866,940931153109909574209830871072),(874,138549069316129),(876,792375319070627035314632597536),(877,1080944184179867760),(887,932345188021313590),(888,3416427),(897,139104060407989),(900,3449203),(907,1053922586415644778),(909,1121525514999603314),(910,16174686381),(911,10551929453568162258970),(912,1414163272303001611),(923,18136064266755552825303066),(924,1139539913039593587),(929,563013732679901244),(934,563016481593032760),(947,1139543212648358057),(948,139104932561010),(953,19109802622441665846501988808920391706),(959,1085488471173628058),(970,139104932561077),(992,70730646661362233630933022),(996,1441184320109936669),(998,819735405792378934),(1000,837749804301860922),(1003,1010267275345448851108805279782),(1004,416),(1018,1135006073687965820),(1024,66528238829624),(1033,1139547609352282265),(1035,1441182120080048145),(1052,810742502202146929),(1055,309515236398254119927551426594),(1057,1085464275340427320),(1075,1139547609688113266),(1092,7505070978810781734718419558088734),(1097,7708236714560222679029069828816948),(1115,32989308665882),(1117,10551947470165694996502),(1122,8892393559566355726368),(1125,428),(1127,8486484160886587252763),(1133,3383611),(1134,131951999713310),(1135,63779392733266),(1145,18438295717155610491609113),(1147,3547423),(1148,118211392708743),(1154,10551929453568162258958),(1155,1288079525166702606),(1159,96723363565939879458504734),(1160,68725584363552),(1166,1121523864993988761),(1173,3394610784961363705887),(1175,517946946456313882),(1177,68723436568618),(1179,1134987379708313724),(1180,66527433523256),(1182,139102919450778),(1183,3506207),(1184,113260301787166),(1200,1139547610090455154),(1204,127008023109774),(1213,8633787858466026315806),(1223,16174678121),(1224,120410080493651),(1225,3383667),(1229,4612208486565724749856),(1231,139102986346675),(1232,136905372786737),(1233,138554572914812),(1238,9298275992726473170974),(1246,129207784136843),(1247,129207314800782),(1255,120960977551507),(1256,409860003831472150),(1258,131955221053470),(1259,9335174021863693795442),(1261,139102919475402),(1266,13355960682153647882282),(1267,4026990624),(1274,3449191),(1281,139104932995303),(1282,1121530463741853912),(1284,1058470171944599667),(1290,129207784562827),(1295,1558357077675171922),(1300,37783396492985339040170016),(1303,13356005721448725102666),(1304,136905372786864),(1309,16175136989),(1310,183),(1316,130306826485875),(1317,139103993348303),(1319,14698537102),(1320,32040223802813787805122570),(1322,12618550336945597931607),(1329,921139219441970303187357958226),(1338,9335137963375833579550),(1339,16174686377),(1342,187),(1345,30225285546889652440727562),(1347,16174686353),(1350,3514715),(1352,1450151),(1356,837768498281513018),(1359,11437373169657520209951),(1362,126458535788751),(1369,810742502202261534),(1370,1121530463808970936),(1379,127008291610831),(1384,15089999657227509891106),(1385,13892698187),(1389,8855419042361449373723),(1392,131953878761530),(1395,432),(1396,3758489632),(1397,4612231017211802509372),(1399,517946396431958042),(1401,708177872841491411418101317646),(1422,1135026962529230864),(1424,86446092128594904578514970),(1425,136903694680181),(1434,1139531116610969715),(1439,8634112154473641828406),(1440,83572548313112),(1448,819742001720664094),(1462,14430101639),(1463,981903480452595827),(1465,4026925088),(1468,1139547609620996210),(1469,124806650757288),(1476,132506923581659),(1481,1116992773749678110),(1484,1139547609687761010),(1486,11806479223651947700256),(1490,68723436552224),(1498,1288108112200589337),(1504,1139547611097555175),(1506,129207784677578),(1508,75264524642054433703157792),(1510,139104597450972),(1513,136905372819687),(1514,136901546647641),(1516,1139539913106366621),(1517,1139547610493157490),(1519,6368939089060312379133258705018920),(1521,1139539913106604205),(1522,1441220604195176480),(1525,1441220604195110944),(1531,15906595026),(1532,1441184869798633497),(1533,159),(1534,1819518574713471015),(1537,8043618185727237677083),(1542,8634112156672665083962),(1547,1121528813870317752),(1553,960749673774033640112840310822),(1571,963870379506655255),(1574,131955221282874),(1576,1693419987324821559),(1583,1121530463137374361),(1584,1139514620849135674),(1588,111829881506892948957519927),(1592,9298140900131283918875),(1596,10604445729),(1598,16175169681),(1599,16712081577),(1603,138548129792113),(1606,981871590654828571),(1607,119857371365409),(1613,10604478497),(1614,113260301500449),(1616,126454441230369),(1617,711649014735487009),(1620,203417369329699),(1627,32989040082969),(1630,128653464518689),(1631,131955221053473),(1635,6174736416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29c026803b0fad 0x49c0a2889110ba 0x7f44fa88f70e6e 0x9ec16382c5036a) (w 0x2b9c30c82dd17be 0x19dc5f28ba503e6 0xcac16987230096 0x13629089a313aa)) (q (w 0x1320a2c00d13a9 0xcc00785c30062 0x1652007c027031e 0x2fec00740278ad2) (w 0x3c08f8556801f 0x32fc007403197f6 0x2442007cbfb0062 0x1c8c33b849b05ae))) (q (q (w 0x87c007403185a6 0xecc0928576809b 0x2fec2ab41258a9e 0x63e0ca817682c7) (w 0x2e2204ac0950f5d 0x2520cbc00f09be 0x65c0498521002a 0x63c026800f09be)) (q (w 0x137c00781970126 0x464139409397f6 0x1dc065863b0f26 0x1de019804d0f66) (w 0x1a4400d82630169 0x225c07183f88037 0x7f44fa81810f8a 0x1eec25e8380816b)))) (q (q (q (w 0xb8416e80d517be 0xcac5d28be50096 0x6045c484d1016a 0x19dc290801b006e) (w 0x2b9c30c82d30e46 0x1dc23c81fd13ea 0xb0c07c804d0202 0x24c019800f17f6)) (q (w 0x2e9410e87828037 0xb8c4798bf881ab 0xb4c33b87c50f06 0xec1628c22831f) (w 0x2f7c093812302ba 0xb8416e8737014e 0x1de43b287770ec6 0x63c03a832b17ca))) (q (q (w 0x170c290801b01aa 0x23dc16986770ac6 0x7f44fa8ae70c32 0x3e4026810100ee) (w 0x24c019800f17f6 0x58400680c08037 0x1f1401887b68077 0x6c01d800d0f5e)) (q (w 0xcc0078bfb009a 0x4cc000862a8037 0x22dc39080dd01ca 0x657386190d02) (w 0x2fec38d86151565 0x2fec0cc816d013a 0x32741be81fd13ea 0x2fec00d81731942))))) (q (q (q (q (w 0x134019800f0126 0x1f0c2308146801f 0x116404481468037 0x2fec00d40338056) (w 0xb0c007808d006e 0x3c04682c30066 0x3c04689d48067 0x9b2019c03317f6)) (q (w 0xc9c19281ed0362 0x19a44f38ae90c06 0x7f4384802915ce 0xc9c390403b84fa) (w 0x75c32584f50c7a 0x37428685a505fe 0x2004336866901ca 0x1f6457386811272))) (q (q (w 0x26b403d404d84fa 0x118402640778f86 0xcc0b984eb009b 0x1efc16187c316a2) (w 0x2343dc87a70f5e 0x2aca019cbfb001e 0x5843b382b5068a 0x264c24b808e80f7)) (q (w 0x19dc4cd8459062e 0x1dc5ce832b1452 0x2d4403d87c5135a 0x1de13e82c30f86) (w 0x28a43e2854d1189 0x82c260407b88c2 0x19dc64688db061a 0x1e1419487c90b66)))) (q (q (q (w 0x2d4403d803700ee 0x1de13e82c30f86 0x118408e874d0f89 0x1f0c5a8807702e6) (w 0x3c04687af0586 0x1192019cbfb0066 0xcc007808d17f6 0x1de525806a8067)) (q (w 0x19a40a58187105d 0xd4573861707aa 0x3c27582c3127e 0x1efc525894080f7) (w 0xe34021407780ee 0x1e45f181bf16f6 0xedc0b2870302a2 0xcc00785530952))) (q (q (w 0xd203cc0770e72 0xcc00782c30166 0xea01ac07900f6 0x13ac409876305c6) (w 0xec171800a80f7 0x13ac28b8043070e 0xf1c5ec82388017 0x2dec2aa81070a72)) (q (w 0x1ee43d3807b0016 0x17da005c7b70f7e 0x1ee2dd83450aa6 0x10e0218a5506fd) (w 0xd1c1d38a1f0a71 0x10c5bd8555020e 0x68c25a876300f6 0x1c2c30c86b7151a)))))) (q (q (q (q (q (w 0xdc0c184070e1a 0x1ebc3db827d0016 0x3c03b8079006a 0xcc5e082c30066) (w 0x2aca005cbfb001e 0x4ec64d807b0332 0x3c0198bfb026a 0x2439c40358016)) (q (w 0x155408380fe80ef 0x1c2c35b804316f6 0x55c03b8c8f0306 0x155c63c8c9b00f6) (w 0x3c0198bfb02ee 0x2e01a800b02e6 0xd60fe87090219 0x273c4de81370375))) (q (q (w 0xcb45048059178a 0x2642021c00f076e 0x9f4577858d0232 0x1eba02cc1fd0e12) (w 0x14c402c407780fa 0x1da02cc4d10416 0x42c1f3407982ee 0x313203dc3b70a72)) (q (w 0x10c29c807b00b2 0x2fec03b4059876e 0x7f4384858d04fa 0x2fdc0048ac707fe) (w 0x134400780591492 0x3c0198bd30086 0x5629080148087 0x2fec0bb40598016)))) (q (q (q (w 0x2c00a8c4c80f7 0x2fec03c401597f6 0x6540c18c8e811b 0x164570408f82e6) (w 0x175a049c043023e 0x47c0b180930766 0x7f4384808e8127 0x2345fd800b001e)) (q (w 0x560218093002a 0x55202cc04300b1 0x20f4417891108b2 0xcc00a80430016) (w 0x2f22005c059001e 0x2fec00540438936 0x2fec03785568017 0x3c00a800b00b3))) (q (q (w 0x44c098400b8066 0x1aec50a80250042 0x5626d81930242 0x13c007800b0066) (w 0x3c00585210006 0x664001402197f6 0x84007800b0a42 0x141407e400397f6)) (q (w 0x51c3df803708b2 0x1eec3d78b930036 0xc16180050f86 0x3e1d889da8017) (w 0xfec1d181170e91 0x105c007883d145e 0x303441a88370fa2 0x20c00187d90de2))))) (q (q (q (q (w 0x105c223401b96da 0x1c5a010c00307fe 0x24dc36d81af0122 0x212012c2d30cee) (w 0x2c40fa403388e2 0x21c0c78541174a 0xa41698677021e 0x3440fe870904fa)) (q (w 0x3c01280bd0066 0x6c13e80290042 0xc0fe870916da 0x2a0a00dc0830016) (w 0x82c2a1812905ba 0xf9c1d1863f0a4a 0x241438f80630072 0x20dc3d7808701c6))) (q (q (w 0x19dc4188c0d106a 0x1bc457388f705a6 0x6c01b80030fb2 0x6c59a40218586) (w 0xe8c10689e48067 0x5c1f3868900be 0x1c7c0a08063024e 0x19a447b80e3120a)) (q (w 0xdc3ec86f115ce 0x1c2413e80290586 0xfdc41f406f83fa 0x1f1402b85a9013e) (w 0x2163dd897b0f82 0x344087808700de 0xb4c33b8025017a 0xa404187d90de2)))) (q (q (q (w 0x2360fe870904fa 0x1a24269809f0459 0x49c02f82dd0e1e 0x241438f8a9f02ba) (w 0x2b9c33488f701c6 0x9f401487d90de2 0x214047c1fd0e12 0xb4c33b80d1010e)) (q (w 0x9f401487d90de2 0x21608781fd0e12 0xd9c49986d9011d 0x1f9c44888a50f7e) (w 0xb4c33b810f010a 0x21613e8ae70cd2 0xcc04280110119 0xb0c00d80370042))) (q (q (w 0x4600585c30006 0x4400dc07d13a9 0x1db417180128023 0x20c43e7845908e2) (w 0x101413a8ae88027 0x162446f82c504ee 0x28141ba859f0512 0x1c24465801316de)) (q (w 0x20cc41887cf03fa 0x20dc0018835181a 0x1c4c2d84013905e 0xc64215805d0b32) (w 0xd4482871f04ee 0x4c01b8651080e 0x2b9c47b82c30bca 0x7f438488cb0d6e))))))) (q (q (q (q (q (q (w 0x303441987cf0b86 0x4e4178003106a 0x2b84517814915a5 0x20dc3d78013107a) (w 0x1f643788c0d106a 0x4e008800b0006 0x53c43c812b0ee5 0x1c2413e80290fc6)) (q (w 0x11c4077402183fa 0x40c4f38a050256 0x134c2c4803d0b3e 0x1c2413e80290b86) (w 0x19dc04385e503fa 0x37c218403385a6 0x241c577814d01b2 0xcc43b88cf1176))) (q (q (w 0x9f40148ae711ee 0x21c01081fd0e12 0xce00182d30cee 0x10ec3ed847f15dd) (w 0x8401981b31952 0x1c241698677010e 0xc3ec86f103fa 0x2041ad892e8043)) (q (w 0x224444c836715b6 0xa43ec86f10fce 0xc0fe870904fa 0xcc1ea80208067) (w 0x21e2010c5c30bca 0xb5400b81b1011e 0x8401b89050282 0x19dc1618033010e)))) (q (q (q (w 0x2b9c33488f705a6 0x862f285c30006 0x11c435c82e30ec5 0x222401b80e708b2) (w 0x843df87b70f4e 0xa4008800b0586 0x7f4384801304fa 0x294638400b8006)) (q (w 0xc06882c300c2 0x8446780d68043 0x25c068808700de 0xb4c33b82c3021e) (w 0x2c00980110006 0x8411f87be8043 0x51400880130016 0x49c079400b8022))) (q (q (w 0x38c0a081b1062a 0x9f40b98ae70cd2 0x5fc1b080008023 0x443df87a70656) (w 0x1bc42d0809f0b52 0xa42c48c690fb2 0x1c24269858d0816 0x4e0b9827d03fa)) (q (w 0x4c36a80e101d9 0x9f40ac8c69191e 0x328403d8c9b09a6 0x1c240058173197a) (w 0x2e5fd800303fa 0xe7a009c0f1006d 0x412010c7c50656 0x7f4384800517f6))))) (q (q (q (q (w 0x49c00b805e8067 0x50407189050e3e 0x25a45da876c806b 0x13843d7807703fe) (w 0xc57388f70016 0x17c0448c4c80bf 0x2cd441740618016 0x1dc07183d5008e)) (q (w 0x1f3c00584eb0f5e 0x1845fd82c3006e 0xbc5fd8b9280c3 0x1be275803b0586) (w 0x25a43be81491681 0xb8c00d807783fe 0xc27084eb0076 0x31a00dc00b00c2))) (q (q (w 0x2cd43db84b717aa 0x1c2413e802907aa 0x2504161803703fa 0x6c01b80350f7e) (w 0x2b9c33488f70586 0x1bc275803b05b6 0x6e5fd800b00c2 0x2e4c3d3804d0f7d)) (q (w 0x13ac161802f08c6 0x9f401481730016 0x7f4384801b00f6 0x10e40978432805f) (w 0x37405f81730d1a 0x101c0be8ca901ca 0x5240178b35191e 0x5cc00482c30aae)))) (q (q (q (w 0xa44658a8d0d6e 0x1c2400d807b04fa 0x32fc00d402f83fa 0x1d0a00dcbfb005e) (w 0x14c2c184490d46 0x187c00b801905a2 0x117c04187d10136 0x11c0388039105e)) (q (w 0xdc07189050e3e 0xfec1ea86bb00be 0x13ac27082c300f2 0x1f3c573866911ee) (w 0x6c41e88351062 0xb4c33b8837010e 0x5e00587af0006 0x664ea804f0015))) (q (q (w 0x52402b8a4f0c5d 0xd43e280210f7e 0xb0c00c8077006e 0x23dc169867709c2) (w 0x6c0018ae70cd2 0x5c275803b05c6 0x2da005cbfb0016 0xc022829115d6)) (q (w 0x2c36a807b0656 0x11e411a40178036 0x5fc1b08a9f0002 0x19a40b987430b52) (w 0x7f4384802915ce 0x6cc1958c9b02b2 0xa4413e86d51266 0xc02280170b86)))))) (q (q (q (q (q (w 0x2fec005807b0036 0x5e00280988017 0x258407a82b30f29 0x6e00582c30033) (w 0x1da449e8c610395 0xb6c3b6863918be 0x16d416189e7196e 0x46431c8b208043)) (q (w 0x32dc01082db0eda 0x2b9c47b82c313ce 0xc8c24440218b6a 0x13742da804f0042) (w 0x2c00180170036 0x10ac2d740218132 0x1a8a017c449198e 0x2b4438a802f07ee))) (q (q (w 0x5c2e184130666 0x19dc04388310f9e 0x8441e800b05a6 0x1ec0018835106e) (w 0x1ee42828108802f 0x2fec3dd87c30f4e 0x2c00b85e5000a 0xbe5fd87be8043)) (q (w 0x171a010c021000a 0x5cc3dd84631726 0x8400282c317f6 0x2752010c005005e) (w 0x140a387c303be 0x865fd82c30042 0x12bc2fa83c9022d 0x2754400859f0073)))) (q (q (q (w 0x155c2318b9308c2 0x2fec0b982c31936 0x28a010c0050042 0x57c345803716f2) (w 0x137400b800b0586 0x2b9c47b80030036 0xd1c1a28838808f 0xb6c5ed86570a2e)) (q (w 0x6c26e800b008e 0x2c2da80390006 0x14e6238070809b 0x191c3b0845908e2) (w 0x32c02382db05c6 0x137400b800b0586 0xaa02fc0030036 0x13402f406188e2))) (q (q (w 0xc00d84dd009e 0x4f43db404d8042 0x16d401c87850c66 0x4b45fd87b90f4e) (w 0x5c0268bfb11ba 0x2c001801b09ba 0xd14056404d8042 0xb6c0ee8bdb068e)) (q (w 0x2c161804700be 0x1efc001801b09ba 0x1345fd87bf009e 0x84001801b09ba) (w 0xd1c1a28006808f 0x1e5ed865709ee 0xbe427f84af1731 0x31e401c8c5f000e))))) (q (q (q (q (w 0x11c0048c9b0aae 0x137400585b517f6 0x1e00180210036 0x2f9400dcbfb0f89) (w 0xb0c169867700b6 0x140018007002e 0x8d409e85568043 0x14010804517f6)) (q (w 0xa4c0018017000e 0x2fec4ea40218042 0x92010c0050042 0x23e40d480550312) (w 0x5340248b1d092e 0x11c4638888115e6 0x2c01082c30d22 0x1fcc57388f709ba))) (q (q (w 0x32c3d288a5111a 0x1c00b816f031e 0xb040b840258006 0xb0c0128037120a) (w 0x960038ae711ee 0x11e434880b5006d 0x94006803990c6 0x1374003800b0586)) (q (w 0x13c2012c16f0006 0x159c44781d306f6 0x128452886b10c36 0x15c12c8595042e) (w 0x27d4573861901a2 0xcac0258ba503fa 0x2f9417082dd0e46 0x3da023c2d30cee)))) (q (q (q (w 0x1f9c44c8adb0562 0x12c39b8127008e 0xb0c012832b17ca 0x842e180170016) (w 0xb4c391867709ba 0x6c012c003000e 0xb140e44049800e 0x1c842b386df111e)) (q (w 0x11c2ca8185042e 0x27d4573861901a2 0xcac0258ba503fa 0x19dc5f282dd0e46) (w 0x170c024802f05a6 0x2c00b80070042 0xae2012c0250006 0x34c346845f08b6))) (q (q (w 0x321a023c03706fa 0x18401b8171027a 0xb0c0b7804f031e 0x23dc0128021002e) (w 0x6c00388a515ce 0x344013401b800e 0x1c8c0258ba50b86 0x2b6a013c32b05a6)) (q (w 0x170c00587370562 0x1c8c02589e70042 0x1f9c00b832b05a6 0xdc01780031132) (w 0x9c3be82c300c2 0x9419589e705ba 0x6c03a800b0042 0x1260018007002e)))))))) (q (q (q (q (q (q (q (w 0x9c024804f005d 0x1c00589e705ba 0xcac01280210006 0x1b52005c0170036) (w 0x132c132401b97f6 0x11400d82930656 0x5c00180070016 0x2e4c12d8ae8800f)) (q (w 0x2fec00380050586 0x118454388428017 0x5cc5c987c30aae 0x14161800b17f6) (w 0x1164029400b800e 0x1ebc02783d70c42 0x2fec00580070586 0x331c24b8670802f))) (q (q (w 0x1c0c883d708b2 0x137400c8bfb0016 0x5c00580030586 0x6e4d08ae8802f) (w 0x4ca010cbdb05b6 0x2fec06040258152 0x744040814e804f 0x19a4301803b0362)) (q (w 0xa43ec86f115ce 0xbe0fe870904fa 0xf5c19384710025 0x4543bd806b16e6) (w 0x186433488f70586 0x1c2413e802915ce 0xb8417182dd03fa 0x5c0b08a75005e)))) (q (q (q (w 0x158c2f2800b0b86 0x1082009c003000e 0x134c01e803b8516 0xa44fa8ae70c32) (w 0xb840fe870904fa 0x1ac23883d6807b 0xb0c3bc8035006e 0xb8c573866911ee)) (q (w 0x5c0b08a75005e 0x158c2f2800b0b86 0x1a940ad4035800e 0xf411681b10e22) (w 0xb84009803509a6 0x158c53a802f05ba 0x27d42e181610bca 0x2c00381fd0e12))) (q (q (w 0xea009c01704fa 0x2b9c30c84d3003e 0xa43ec86f113ea 0xb840fe870904fa) (w 0x645fd8012803f 0x2c00182c309ba 0x180c16d8ab48027 0x13f42e481cf0b76)) (q (w 0x144c0b084e1026a 0xc00985130042 0x1c00b8ae70cd2 0x156406140138016) (w 0x138409f85c91476 0x2c28981610006 0x1ec0094017800e 0x58454f80268043))))) (q (q (q (q (w 0x2c5738669000e 0x8413e801302e6 0x6cc00f8ca0804f 0x9c1ae830d17f6) (w 0x2b9c30c802104fa 0x170c2f280070ac6 0x4c00180450016 0x267c25489d68043)) (q (w 0x1374010896101ea 0x2400580030586 0x4e00b80098026 0x4c2da8a3b1799) (w 0x1c00580090a26 0x2e00180330013 0x2b9c47b8065007d 0x5d413f86808027))) (q (q (w 0x1bb40ad81d3063e 0xcd456881c30c12 0xb4c33b83650666 0x1a3a00bc1fd13ea) (w 0x17434e831504ae 0x194407189050816 0x16342cf8639006e 0x19a447b82c30b12)) (q (w 0x4c0fe870915ce 0x56c02e81688043 0x9fc16382c502f6 0xb6c171876d0042) (w 0x1d2440b8013002e 0x158c3d7809502a6 0x2b9c47b82d30cee 0x2c2e181fd13ea)))) (q (q (q (w 0x20d441887cf000e 0x20f44198003181a 0x1f1200bcbfb0012 0xb4c33b8be5005e) (w 0x1fcc00f88968043 0x3a4012858c803f 0xafc3dd897b0062 0x70c30486550c5a)) (q (w 0x24bc39081b3044a 0x7c1958ba51266 0x8416d82dd05c2 0x186447b8563021e) (w 0x9f401485c315ce 0x5c5fd81fd0e12 0x2c0018009000e 0x4ca00bc07b0017))) (q (q (w 0xa244978bfd0c5a 0xdf419580110002 0x327420581810a46 0x54c04f85890b1a) (w 0x155c269865102b2 0x2fec36a8ca11936 0x2c0228173000e 0x1bc40fe870913ea)) (q (w 0x9f400180090fb2 0x166403f4001802e 0x7b434881c3105e 0x2a7c16580df006e) (w 0x19a426e82c30d02 0x441887cf15ce 0xd9419a833315d2 0x20f400182d30cee)))))) (q (q (q (q (q (w 0x364305400b8012 0xb4c33b881700ce 0x74403482ce8023 0x443a4865502a6) (w 0x2ba419983350016 0x42b182c306ca 0x2b9c33482d30cee 0x20cc41887cf0006)) (q (w 0x2e0038009107a 0x14fc38888930be5 0x95412b85770c82 0x170c169872316e6) (w 0x5e38e85108023 0xdc55280e30189 0x16dc0b5863908b2 0x31fc00b8a99003f))) (q (q (w 0xb8c3b680090586 0x1c000800b05b6 0x10401b400b800a 0x1cc415863b0d22) (w 0xb0c002800b00d2 0x400184dd000e 0x20f441988310f9e 0xa62005c0990012)) (q (w 0x8600482c3000a 0x11c40b580170fe9 0x57c12a8037093e 0x2c00082c315d2) (w 0x1fd2012c009000e 0xb0c63f8017003e 0x5e00080070012 0xb6c00b803900e5)))) (q (q (q (w 0x24161818f004a 0x84000800309ba 0xe4a00bc00b000e 0x14fc1e485ef01f6) (w 0x4439d401f8aee 0x12c0a9801f0eca 0xb7416d82d30e46 0x125c3bf401185c2)) (q (w 0xdc05d84590d8a 0x4400686910236 0x1c39184dd0586 0x2e9412a80750002) (w 0x2f9419587370232 0x2c00182d30cee 0x460058021002e 0x7c34880470f65))) (q (q (w 0xb6c16e82e10f6e 0x2f94018876304aa 0x1ef41958075174a 0x1f143d387bb0f72) (w 0xb0c01085c30022 0x1c8c33b800109ba 0x2c001800905a6 0x328a005cbfb000e)) (q (w 0x4e45fb81430836 0x31e464d818b18fa 0x59a008c557150e 0x323c1d281d500c6) (w 0x54c5438c9d0022 0x62c64d85571942 0x1c5fd804502e6 0x600580030002))))) (q (q (q (q (w 0x2fec00280210f5d 0x1c644c78c508017 0x243c12a817305a6 0x141618b930f86) (w 0x2400382d30cee 0x28c2005cbfb0016 0xc270808b1522 0xe0058001000e)) (q (w 0x2c000801b000d 0x1c7453b8a988023 0x1db42db891d019e 0xb6c1718c17156a) (w 0x400585130022 0x1fd200bc003000e 0x95438e8a77174a 0xb6c55a85b71462))) (q (q (w 0x2c00480170022 0x1640018001000e 0x600580070002 0x22a001c1e10c25) (w 0x12ac2f481bf0372 0xe28980030106 0x140008a3d0f59 0x126c02b400797f6)) (q (w 0x204441088271032 0x45c3a340098002 0x2e41083bd07f6 0x400581790011) (w 0x1b40074011947a 0x459a808316da 0x298c2198714801f 0x101c06d8499097e)))) (q (q (q (w 0x27440fe87091256 0xdc0648450802f 0x1744e880cd002e 0x1794007851f1032) (w 0x743e588110b86 0x232c5468b3f103e 0x1c0fe8709103a 0x3e00087ad0022)) (q (w 0xcac01681f90205 0x3c413800901d6 0x208440d87cb0f5a 0xb4c3918b3f103e) (w 0x27d40008811103a 0x1f6437881fd0e12 0x3e51e8bfb0022 0x3c00c818d09b9))) (q (q (w 0x26fc0044011800e 0x1c2e182670022 0x40088827001e 0x28f400088210dde) (w 0x15c05087428013 0x2cd4413832b174a 0x206c3e5800b103e 0x2e00e802b1042)) (q (w 0xac005814b1031 0x4408801d0f5a 0x28f400484eb07aa 0x2e43e6400b97f6) (w 0x20c1f4838b127a 0x107c62f8474801f 0x219c5cc878d068a 0x24ac24b849d015e))))))) (q (q (q (q (w 0x25a42fe800f1032 0x1bbc2da80011022 0x1c004800b1042 0x99c413400f8002) (w 0x2c00a85c3001e 0x44400080070012 0x912003ca3d0002 0x91400340098002)) (q (w 0x2e09280078002 0x1a62007c0050221 0x14ac18683ad04f2 0x2c8c2c44011813e) (w 0x7cc09580110612 0x2fac19582a105b6 0x3ac30c87090de2 0x1f640098677104e))) (q (q (w 0xb4c1008ae703fa 0x1f2c408801d167e 0x14000881f1036 0x300c0118aa48023) (w 0x4400c88270542 0xf5400281530e8e 0x137440f8811000e 0x4088800b0002)) (q (w 0x7410080aa8017 0x204400383d5001e 0x12007c00b0002 0x1c00087ad1406) (w 0xc3c640118016 0x10c5e48819094a 0x20440038011104e 0x1eb4002800f0016)))) (q (q (w 0x91451e8bfb0002 0x1f43d640038002 0x142003c0030002 0x1eb4002800d009e) (w 0x1a000c0030002 0x28f40004003947a 0x29f45fd80090006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h32 h40 h48 h55 h59 h61 h95 h97 h102 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4024 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z2065,Z3317⟩,⟨⟨Z341,Z4132,Z341,Z341⟩,Z1254,(R Z2297 u61 61),Z3620⟩,⟨Z565,Z1447,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R u95 Z758 95),Z1765,Z2921,Z3938⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,(R (R Z2114 u97 97) u106 106),Z3390⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),(R u48 Z2341 48),Z3689⟩,⟨Z628,(R Z1498 u125 125),Z2700,Z3868⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1813 34),Z2966,Z3958⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4081,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R Z2195 u59 59),Z3491⟩,⟨Z460,(R u82 Z1334 82),(R u63 Z2399 63),Z3738⟩,⟨Z652,Z1535,Z2755,Z3898⟩,⟨(R u18 Z891 18),Z1894,(R (R Z3017 u106 106) u114 114),Z3978⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4112,(R u102 Z288 102),(R u102 Z288 102)⟩,(R Z1205 u23 23),(R u48 Z2229 48),Z3572⟩,⟨Z530,(R u32 Z1399 32),(R (R Z2539 u97 97) u114 114),Z3787⟩,⟨Z705,(R u32 Z1623 32),(R Z2801 u114 114),Z3918⟩,⟨Z962,Z1997,(R Z3121 u123 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),Z2077,Z3323⟩,⟨⟨Z346,Z4147,Z346,Z346⟩,Z1265,Z2320,Z3637⟩,⟨Z598,Z1464,Z2655,Z3837⟩,⟨(R Z772 u111 111),Z1790,(R (R Z2934 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4051,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u34 Z2125 34),Z3445⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1302 18),(R u102 Z2363 102),Z3703⟩,⟨Z633,(R u32 Z1503 32),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨Z814,Z1868,Z2972,Z3962⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4093,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u95 Z1160 95),Z2205,Z3498⟩,⟨(R (R Z509 u66 66) u106 106),Z1349,(R u48 Z2448 48),Z3746⟩,⟨Z659,(R Z1547 u96 96),(R Z2776 u38 38),Z3902⟩,⟨(R u82 Z907 82),(R u102 (R u98 Z1937 98) 102),Z3087,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z309,Z4118,Z309,Z309⟩,Z1215,(R u48 Z2236 48),Z3579⟩,⟨Z536,Z1404,(R u34 (R u18 Z2561 18) 34),Z3797⟩,⟨Z721,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u40 Z2875 40),(R Z3922 u23 23)⟩,⟨Z967,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3195,Z4010⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R Z1044 u23 23),Z2088,Z3328⟩,⟨⟨(R Z401 u104 104),Z4154,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1277,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),Z2673,Z3847⟩,⟨(R u32 Z783 32),(R (R Z1795 u97 97) u100 100),Z2947,Z3947⟩⟩,⟨⟨⟨Z172,Z4057,Z172,Z172⟩,(R u18 Z1094 18),(R u34 Z2135 34),Z3456⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R (R Z2378 u106 106) u112 112),Z3718⟩,⟨Z639,Z1510,Z2745,Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),(R u102 Z1880 102),Z2990,Z3967⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1169 95),(R (R Z2219 u111 111) u123 123),Z3521⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),Z2488,Z3760⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2783,Z3908⟩,⟨Z926,(R u102 (R u98 Z1950 98) 102),(R (R Z3094 u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨Z328,Z4122,Z328,Z328⟩,(R Z1229 u96 96),Z2259,Z3596⟩,⟨Z544,(R u32 Z1413 32),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨Z725,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3928⟩,⟨(R u18 Z974 18),(R u48 (R u40 Z2019 40) 48),(R (R Z3200 u61 61) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,Z2106,Z3339⟩,⟨⟨(R Z405 u104 104),Z4158,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1285,(R u48 Z2330 48),Z3665⟩,⟨Z618,(R u95 Z1484 95),Z2691,Z3858⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z2174,Z3465⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),(R u63 (R u48 Z2392 48) 63),Z3724⟩,⟨Z646,Z1525,(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),(R u102 Z1887 102),Z2998,Z3973⟩⟩,⟨⟨⟨Z275,Z4108,Z275,Z275⟩,(R u32 Z1197 32),Z2223,Z3553⟩,⟨Z524,(R Z1391 u123 123),Z2513,Z3765⟩,⟨Z671,(R (R u95 Z1600 95) u96 96),(R u102 Z2793 102),Z3914⟩,⟨Z950,(R u40 Z1962 40),Z3113,Z3996⟩⟩,⟨⟨⟨Z332,Z4128,Z332,Z332⟩,Z1242,Z2276,Z3615⟩,⟨Z551,Z1436,Z2630,Z3816⟩,⟨(R Z748 u31 31),Z1754,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3934⟩,⟨(R u18 Z985 18),(R u48 (R u40 Z2029 40) 48),(R (R Z3226 u125 125) u128 128),(R Z4018 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4026 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z2067,Z3318⟩,⟨⟨Z342,Z4141,Z342,Z342⟩,Z1256,(R Z2299 u61 61),Z3632⟩,⟨Z588,Z1452,Z2647,Z3830⟩,⟨(R u95 Z762 95),Z1768,Z2922,Z3939⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R (R Z2115 u97 97) u106 106),Z3424⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),(R u48 Z2342 48),Z3691⟩,⟨Z630,Z1500,Z2706,Z3873⟩,⟨Z804,Z1852,Z2968,Z3959⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R Z2196 u59 59),Z3493⟩,⟨Z472,Z1341,(R u63 Z2401 63),Z3739⟩,⟨Z653,Z1536,Z2757,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,Z3071,Z3979⟩⟩,⟨⟨⟨Z300,Z4113,Z300,Z300⟩,Z1211,(R u48 Z2230 48),Z3574⟩,⟨Z531,(R u32 Z1400 32),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z718,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2859,Z3919⟩,⟨Z963,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4031 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,Z2080,Z3324⟩,⟨⟨Z347,Z4149,Z347,Z347⟩,Z1268,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z599,(R Z1468 u31 31),Z2656,Z3840⟩,⟨Z777,Z1791,(R (R Z2935 u59 59) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4053,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),(R u34 Z2131 34),Z3446⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),(R u102 Z2364 102),Z3704⟩,⟨Z634,(R u32 Z1504 32),(R (R Z2726 u55 55) u61 61),Z3879⟩,⟨(R (R Z826 u96 96) u112 112),Z1872,Z2977,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,Z2211,Z3500⟩,⟨(R (R Z510 u66 66) u106 106),(R (R Z1363 u31 31) u59 59),(R u48 (R u40 Z2450 40) 48),Z3756⟩,⟨Z660,(R Z1548 u96 96),(R Z2779 u38 38),Z3904⟩,⟨(R u82 Z910 82),(R u102 (R u98 Z1938 98) 102),Z3091,Z3983⟩⟩,⟨⟨⟨Z315,Z4119,Z315,Z315⟩,Z1218,(R u48 Z2240 48),Z3589⟩,⟨Z539,(R u32 Z1406 32),Z2594,Z3799⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R u40 Z2878 40),Z3923⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3196,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1046 u23 23),Z2089,Z3333⟩,⟨⟨(R Z402 u104 104),Z4155,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1280,(R Z2327 u125 125),Z3651⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2678,Z3848⟩,⟨(R u48 Z784 48),(R (R Z1796 u97 97) u100 100),Z2948,Z3949⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3460⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R u63 (R u48 Z2385 48) 63),Z3719⟩,⟨Z640,(R u32 Z1513 32),(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),(R u102 Z1881 102),Z2991,Z3969⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4103,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1178 u119 119),(R Z2220 u123 123),Z3524⟩,⟨Z518,Z1370,Z2499,Z3762⟩,⟨Z667,(R u127 (R u95 Z1597 95) 127),(R u102 Z2787 102),Z3910⟩,⟨Z937,(R (R u102 Z1955 102) u104 104),(R (R Z3096 u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z329,Z4123,Z329,Z329⟩,Z1235,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3602⟩,⟨Z545,Z1424,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z735,(R (R u34 (R Z1729 u2 2) 34) u38 38),(R (R Z2907 u119 119) u128 128),Z3929⟩,⟨(R u18 Z981 18),(R u48 (R u40 Z2020 40) 48),(R (R Z3201 u61 61) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,Z2109,Z3341⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,Z1286,(R u48 Z2332 48),Z3670⟩,⟨Z621,(R u95 Z1485 95),(R (R Z2696 u100 100) u114 114),Z3860⟩,⟨(R u48 Z790 48),(R u40 (R u34 Z1810 34) 40),(R Z2962 u123 123),Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2185,Z3467⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),(R u63 Z2394 63),Z3733⟩,⟨Z648,Z1532,(R Z2751 u125 125),Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),(R u102 Z1888 102),Z3004,Z3975⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4109,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u32 Z1199 32),(R u48 Z2224 48),Z3559⟩,⟨Z525,Z1394,Z2525,Z3769⟩,⟨Z694,(R u32 Z1617 32),Z2794,Z3915⟩,⟨Z952,(R u40 Z1965 40),(R (R Z3118 u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨Z333,Z4129,Z333,Z333⟩,Z1247,Z2281,Z3616⟩,⟨Z554,Z1440,(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨(R Z749 u31 31),Z1756,(R (R Z2911 u104 104) u128 128),Z3935⟩,⟨(R u82 Z997 82),(R u48 (R u40 Z2031 40) 48),(R (R Z3227 u125 125) u128 128),(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z2070,Z3319⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,Z1259,(R Z2300 u61 61),Z3633⟩,⟨Z590,Z1453,Z2652,Z3833⟩,⟨(R u95 Z764 95),Z1769,Z2932,Z3940⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3427⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),(R u48 Z2345 48),Z3692⟩,⟨Z631,(R u32 Z1501 32),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z805,Z1866,Z2969,Z3960⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4087,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u95 Z1157 95),Z2198,Z3495⟩,⟨Z486,Z1343,(R u63 Z2402 63),Z3741⟩,⟨Z654,Z1545,Z2762,(R Z3900 u23 23)⟩,⟨(R u82 Z903 82),(R Z1904 u97 97),Z3085,Z3980⟩⟩,⟨⟨⟨Z302,Z4114,Z302,Z302⟩,Z1212,Z2231,Z3575⟩,⟨Z532,(R u32 Z1401 32),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨Z719,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u40 Z2871 40),Z3920⟩,⟨Z964,(R (R Z2006 u104 104) u111 111),Z3177,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z2083,Z3325⟩,⟨⟨Z353,Z4151,Z353,Z353⟩,Z1271,(R Z2324 u111 111),Z3641⟩,⟨Z600,(R (R Z1469 u31 31) u61 61),Z2665,Z3841⟩,⟨(R u32 Z780 32),Z1792,(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),(R u34 Z2132 34),Z3447⟩,⟨(R u65 Z437 65),(R u18 Z1305 18),Z2365,Z3706⟩,⟨Z637,Z1507,Z2733,Z3880⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1874 u38 38),Z2978,Z3964⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u95 Z1163 95),(R (R Z2217 u111 111) u123 123),Z3505⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),(R u48 (R u40 Z2453 40) 48),Z3758⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),Z2781,Z3906⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u102 (R u98 Z1948 98) 102),(R (R Z3092 u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨Z318,Z4120,Z318,Z318⟩,Z1224,(R u48 Z2241 48),Z3591⟩,⟨Z542,(R u32 Z1407 32),(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z3924⟩,⟨(R u18 Z971 18),(R u48 (R u40 Z2016 40) 48),(R (R Z3198 u61 61) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,Z2102,Z3335⟩,⟨⟨(R Z403 u104 104),Z4156,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1282,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨Z614,(R u95 Z1475 95),Z2680,Z3849⟩,⟨(R u32 Z785 32),(R u40 (R u34 Z1800 34) 40),(R (R Z2959 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,(R u82 Z1107 82),Z2170,Z3462⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),(R u63 (R u48 Z2388 48) 63),Z3721⟩,⟨Z643,(R u32 Z1515 32),(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),(R u102 Z1882 102),Z2992,Z3970⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨Z519,(R u95 Z1372 95),Z2511,Z3763⟩,⟨Z668,(R u127 (R u95 Z1598 95) 127),Z2788,Z3912⟩,⟨(R Z938 u23 23),Z1958,Z3111,Z3994⟩⟩,⟨⟨⟨Z330,Z4125,Z330,Z330⟩,Z1236,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3613⟩,⟨Z547,Z1429,Z2623,Z3810⟩,⟨(R Z745 u31 31),Z1746,(R (R Z2908 u104 104) u119 119),Z3930⟩,⟨(R u18 Z982 18),(R u40 Z2021 40),(R (R Z3224 u125 125) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,(R (R Z2111 u97 97) u106 106),Z3384⟩,⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1287,(R u48 Z2333 48),Z3684⟩,⟨Z622,(R u95 Z1487 95),(R (R Z2697 u100 100) u114 114),Z3861⟩,⟨(R u48 (R u32 Z793 32) 48),(R u40 (R u34 Z1811 34) 40),(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R Z2191 u59 59),Z3488⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R u63 Z2396 63),Z3735⟩,⟨Z650,Z1533,(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),Z1892,(R (R Z3015 u106 106) u114 114),Z3976⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4110,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u32 Z1200 32),Z2226,Z3560⟩,⟨Z528,(R u32 Z1395 32),(R (R Z2537 u97 97) u114 114),Z3773⟩,⟨Z695,(R u32 Z1618 32),(R u102 Z2795 102),Z3916⟩,⟨Z953,Z1971,(R (R Z3119 u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨Z335,Z4130,Z335,Z335⟩,Z1248,Z2283,Z3618⟩,⟨Z556,(R Z1441 u96 96),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨(R Z750 u31 31),Z1763,Z2912,Z3936⟩,⟨(R u82 Z998 82),(R u40 (R Z2034 u38 38) 40),(R Z3229 u128 128),(R Z4022 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),Z2076,Z3321⟩,⟨⟨Z345,Z4145,Z345,Z345⟩,Z1260,(R Z2302 u61 61),Z3635⟩,⟨Z593,Z1455,Z2654,Z3835⟩,⟨(R u95 Z767 95),Z1789,(R (R Z2933 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3437⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),(R Z2354 u38 38),Z3697⟩,⟨Z632,(R u32 Z1502 32),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z808,Z1867,Z2971,Z3961⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4091,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,Z2200,Z3496⟩,⟨Z497,Z1344,(R u48 (R u40 Z2446 40) 48),Z3745⟩,⟨Z657,Z1546,Z2768,Z3901⟩,⟨(R u82 Z906 82),(R u102 (R u98 Z1936 98) 102),Z3086,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z305,Z4116,Z305,Z305⟩,Z1214,(R u48 Z2235 48),Z3578⟩,⟨Z534,Z1403,(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨Z720,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2872,Z3921⟩,⟨Z966,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3194,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4033 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,Z2086,Z3327⟩,⟨⟨Z391,Z4153,Z391,Z391⟩,Z1274,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z606,(R (R Z1470 u31 31) u61 61),Z2670,Z3842⟩,⟨(R u48 Z781 48),(R (R Z1794 u97 97) u100 100),Z2946,Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R u34 Z2134 34),Z3452⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R u102 Z2375 102),Z3716⟩,⟨Z638,Z1509,Z2736,Z3881⟩,⟨Z830,(R Z1875 u38 38),Z2989,Z3965⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1166 95),(R Z2218 u111 111),Z3517⟩,⟨Z513,(R (R Z1366 u31 31) u59 59),(R (R u48 Z2458 48) u64 64),Z3759⟩,⟨Z664,(R u127 (R u95 Z1594 95) 127),(R u102 Z2782 102),Z3907⟩,⟨Z917,(R u102 (R u98 Z1949 98) 102),(R (R Z3093 u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4121,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1227,(R u48 Z2242 48),Z3595⟩,⟨Z543,(R u32 Z1412 32),(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),Z2898,Z3926⟩,⟨(R u18 Z972 18),(R u40 Z2017 40),(R (R Z3199 u61 61) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,Z2103,Z3337⟩,⟨⟨(R Z404 u104 104),Z4157,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1283,Z2329,Z3663⟩,⟨Z616,Z1478,Z2682,Z3854⟩,⟨(R u48 Z786 48),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4061,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1109 82),Z2172,Z3463⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),(R u63 (R u48 Z2390 48) 63),Z3722⟩,⟨Z645,(R u32 Z1516 32),(R Z2749 u119 119),Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),(R u102 Z1886 102),Z2995,Z3971⟩⟩,⟨⟨⟨Z244,Z4106,Z244,Z244⟩,(R u32 Z1196 32),(R (R Z2222 u111 111) u123 123),Z3547⟩,⟨Z522,(R u95 Z1373 95),Z2512,Z3764⟩,⟨Z670,(R u127 (R u95 Z1599 95) 127),(R u102 Z2789 102),Z3913⟩,⟨(R Z940 u23 23),(R u40 Z1959 40),Z3112,Z3995⟩⟩,⟨⟨⟨Z331,Z4127,Z331,Z331⟩,Z1239,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3614⟩,⟨Z548,Z1430,Z2624,Z3813⟩,⟨(R Z747 u31 31),Z1752,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3932⟩,⟨(R u18 Z983 18),(R u48 (R u40 Z2028 40) 48),(R (R Z3225 u125 125) u128 128),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1070,(R (R Z2112 u97 97) u106 106),Z3385⟩,⟨⟨(R u1 Z411 1),Z4161,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,Z2339,Z3686⟩,⟨Z625,Z1490,(R (R Z2699 u100 100) u114 114),Z3866⟩,⟨(R u48 (R u32 Z796 32) 48),(R u40 (R u34 Z1812 34) 40),Z2965,Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4079,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R Z2193 u59 59),Z3489⟩,⟨Z455,(R u82 Z1332 82),(R u63 Z2398 63),Z3737⟩,⟨Z651,Z1534,Z2753,Z3897⟩,⟨(R u82 (R u65 Z866 65) 82),Z1893,(R (R Z3016 u106 106) u114 114),Z3977⟩⟩,⟨⟨⟨Z287,Z4111,Z287,Z287⟩,(R u32 Z1202 32),(R u48 Z2228 48),Z3561⟩,⟨Z529,Z1398,(R (R Z2538 u97 97) u114 114),Z3774⟩,⟨Z702,(R u32 Z1620 32),(R u102 Z2799 102),Z3917⟩,⟨Z961,(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨Z336,Z4131,Z336,Z336⟩,Z1251,Z2294,Z3619⟩,⟨Z564,(R Z1442 u96 96),(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨(R u95 Z753 95),Z1764,Z2920,Z3937⟩,⟨(R u82 Z999 82),Z2064,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4023 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
