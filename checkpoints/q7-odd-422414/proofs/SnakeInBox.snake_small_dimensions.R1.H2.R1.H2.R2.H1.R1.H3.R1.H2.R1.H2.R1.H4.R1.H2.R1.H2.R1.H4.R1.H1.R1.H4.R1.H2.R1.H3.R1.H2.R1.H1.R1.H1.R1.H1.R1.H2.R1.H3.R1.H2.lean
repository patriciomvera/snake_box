import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2048420 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234829) (lf 50033618231379) (lf 139104664527037)) (node (node (lf 11745239183) (lf 704576) (lf 11745239183) (lf 11745239183)) (lf 1089971177395601554) (lf 1810525) (lf 3359023)) (node (node (lf 12550643867) (lf 138554572243056) (lf 12550643867) (lf 12550643867)) (lf 35738222026805) (lf 66527500755017) (lf 3440993)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 132507057660081) (lf 3506559))) (node (node (node (lf 9597689991) (lf 16643981347) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899641358) (lf 5973385237) (lf 1056881)) (node (node (lf 1812127763) (lf 737358) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835947542) (lf 139103053652125) (lf 3522875)) (node (lf 8117414157133615939724) (lf 138551150198956) (lf 8855486620552901755048) (lf 3309929)) (node (lf 3288670247) (lf 58829174300683) (lf 133605898215603) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 47834326425623) (lf 3383707)) (node (node (lf 29139004497941) (lf 16643981398) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558569) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 4362346525) (lf 96718788228421268288176160) (lf 62129722712141) (lf 3457393)) (node (lf 15637749897) (lf 15906480331) (lf 112434676557187076642734132) (lf 1875992))) (node (node (node (lf 9887797121271134789642) (lf 138550679928886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1080961228892078224) (lf 8120901705) (lf 3326235)) (node (node (lf 48929945346069) (lf 16242221170) (lf 48929945346069) (lf 48929945346069)) (lf 1531963) (lf 57731273482311) (lf 3408215)) (node (lf 368681) (lf 47834058006599) (lf 139104396091597) (lf 3424633)) (node (lf 102816082649227) (lf 62127843434573) (lf 136905641238713) (lf 10469720092)))) (node (node (node (node (lf 1204363) (lf 1335382) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 50033618214931) (lf 139104597278908)) (node (node (lf 26940249612303) (lf 15435874368) (lf 26940249612303) (lf 26940249612303)) (lf 7852171315) (lf 6241869853) (lf 3162419)) (node (lf 12550627467) (lf 68723570860061) (lf 108807456308923179341512744) (lf 3539297)) (node (lf 127005338443943) (lf 14564270279) (lf 132506990543024) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 14832804051) (lf 3187075)) (node (node (lf 5570256915) (lf 15704342606) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 138553297830044) (lf 3350935)) (node (lf 1319067) (lf 4362592311) (lf 1630362445917470794) (lf 3441003)) (node (lf 7046832169) (lf 13691871370) (lf 1099011914909499570) (lf 10469212184))) (node (node (node (lf 11476770955) (lf 12214337590) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 1540279456911376406) (lf 3326223)) (node (node (lf 30238247673875) (lf 15435874394) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136297) (lf 1053968771944571042) (lf 3342663)) (node (lf 4362346513) (lf 614467) (lf 59930564993069) (lf 3359091)) (node (lf 58827831877675) (lf 15906611405) (lf 139104933028053) (lf 16241279000))) (node (node (node (lf 918828891648401546) (lf 12482953274) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 136354006204616) (lf 3178789)) (node (node (lf 48932092846089) (lf 16913309820) (lf 48932092846089) (lf 48932092846089)) (lf 32439015923739) (lf 1612345298024710182) (lf 3539287)) (node (lf 1417385) (lf 47834057990151) (lf 8855504637150434525356) (lf 3219847)) (node (lf 6862972516324592599178) (lf 5436465169) (lf 136905573990584) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 1876131) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 102158438020455122562727954) (lf 25636634686)) (node (node (lf 6493974569610265067656) (lf 16643981376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074901) (lf 68725718605853) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 132506789404873) (lf 3342691)) (node (lf 100617059360903) (lf 14027399305) (lf 64329148555347) (lf 9664200720))) (node (node (node (lf 7305658333200028598407) (lf 11677581358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768655502) (lf 16443449557) (lf 3285391)) (node (node (lf 10403111059) (lf 16912449614) (lf 10403111059) (lf 10403111059)) (lf 828762948696850582) (lf 5973352481) (lf 3473729)) (node (lf 1269911) (lf 4228309039) (lf 130307900334283) (lf 3178861)) (node (lf 11879653543) (lf 7315497035) (lf 66528306159701) (lf 12214255640))) (node (node (node (lf 13624270987) (lf 12214550582) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 48934106603545) (lf 3522833)) (node (node (lf 47832447000599) (lf 16643981402) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 860261) (lf 3440975)) (node (lf 319523) (lf 1679561) (lf 110016824868412175078228012) (lf 3506547)) (node (lf 90067113590792198824411146) (lf 44535523106831) (lf 1135043461982748884) (lf 10940022812))) (node (node (node (lf 43433863553039) (lf 126456320278586) (lf 43433863553039) (lf 43433863553039)) (lf 63225878437907) (lf 51133398278219) (lf 3309861)) (node (node (lf 50029725442067) (lf 136354877866086) (lf 50029725442067) (lf 50029725442067)) (lf 11584834533905444192282) (lf 1044962122311188646) (lf 3440987)) (node (lf 1368103) (lf 13423403142) (lf 62129722499121) (lf 3441021)) (node (lf 3288703019) (lf 7583965257) (lf 2072701) (lf 11677319203)))) (node (node (node (node (lf 4764852231) (lf 16107044899) (lf 4764852231) (lf 4764852231)) (lf 26941189349415) (lf 6241820755) (lf 8658067521)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772796951) (lf 6241755165) (lf 3522871)) (node (lf 121508719730829) (lf 139100906021037) (lf 136905372803273) (lf 3457383)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1666395641519685682) (lf 9664413712))) (node (node (node (lf 109960827576454) (lf 15369355310) (lf 109960827576454) (lf 109960827576454)) (lf 62125695688749) (lf 16443416725) (lf 3449251)) (node (node (lf 14161240211) (lf 15435874390) (lf 14161240211) (lf 14161240211)) (lf 100617260679318) (lf 1585337443753263136) (lf 3178821)) (node (lf 1318945) (lf 35738222010401) (lf 129758144315562) (lf 3285391)) (node (lf 12416589993) (lf 7315628109) (lf 68727597867093) (lf 639000))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 48934106505241) (lf 3293463)) (node (node (lf 10256777027746147745798) (lf 15705350250) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 66524279021593) (lf 1908965) (lf 3162451)) (node (lf 1368227) (lf 1876173) (lf 132507057873069) (lf 3342709)) (node (lf 129204361732267) (lf 1504246261309030414) (lf 13872528070710125199416) (lf 10469507100))) (node (node (node (lf 9731956875) (lf 136351925076026) (lf 9731956875) (lf 9731956875)) (lf 133603213631667) (lf 1558296054712647754) (lf 3309863)) (node (node (lf 50031738707979) (lf 136355146301546) (lf 50031738707979) (lf 50031738707979)) (lf 103366643826842) (lf 1908841) (lf 3244381)) (node (lf 30239724199943) (lf 7047028807) (lf 13577380161132188794928) (lf 3383707)) (node (lf 3288702989) (lf 132505178546321) (lf 14020102025498824900668) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 639011) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 63227757764691) (lf 139104127525053)) (node (node (lf 11745222795) (lf 737344) (lf 11745222795) (lf 11745222795)) (lf 1089973376418857106) (lf 6241869909) (lf 3457327)) (node (node (lf 102814874558611) (lf 136355683172466) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026797) (lf 66527500754985) (lf 3473761)) (node (lf 88859811120682653817520134) (lf 5973286921) (lf 132506990739664) (lf 3539327))) (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (lf 11142112669538808283150) (lf 7852499029) (lf 8657969217)) (node (node (lf 3422740499) (lf 827470) (lf 3422740499) (lf 3422740499)) (lf 11437233557518980268054) (lf 138553297895628) (lf 3277117)) (node (lf 8117414155484147122316) (lf 138551150198940) (lf 9150634525732254580904) (lf 3342697)) (node (lf 3825541159) (lf 58829979607051) (lf 134156727894226) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 35737416605713) (lf 1540279456911474758) (lf 3326217)) (node (node (lf 46731190542357) (lf 16912449622) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558553) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 35736342700049) (lf 96718788228421268019740704) (lf 62129722712109) (lf 3482023)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 139104933028083) (lf 15435874328))) (node (node (node (lf 86321394720907) (lf 12482773050) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 5973286937) (lf 3375389)) (node (node (lf 31338296188951) (lf 16643981413) (lf 31338296188951) (lf 31338296188951)) (lf 33539064487979) (lf 1612345848116297798) (lf 3424599)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 139104396091565) (lf 3449251)) (node (lf 129205167055019) (lf 5436465225) (lf 136905641107641) (lf 10469810204)))) (node (node (node (node (lf 1335435) (lf 737315) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 63228026183699) (lf 139104060407996)) (node (node (lf 82209907429036952849072140) (lf 15704342592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094107701) (lf 51133398294557) (lf 3277107)) (node (lf 1286173) (lf 35738221977629) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 100616656707719) (lf 15638012103) (lf 132506722107568) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 16443416787) (lf 3195139)) (node (node (lf 10403094675) (lf 16107044942) (lf 10403094675) (lf 10403094675)) (lf 101717107957911) (lf 6241853521) (lf 3375425)) (node (lf 1319063) (lf 4362592303) (lf 1630362445917470762) (lf 3457387)) (node (lf 3825541129) (lf 1679437) (lf 133605831098546) (lf 286744))) (node (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (lf 62126769446929) (lf 1540278906820018198) (lf 3375377)) (node (node (lf 47830433718291) (lf 15704342618) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 1089997568963535010) (lf 3440973)) (node (lf 10805813393) (lf 680003) (lf 68727060930637) (lf 3391859)) (node (lf 32438747488267) (lf 15906480269) (lf 1135043461982863588) (lf 16643981336))) (node (node (node (lf 918828892453707914) (lf 12482986042) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 14564360392) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 128658296356966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11584834534455804051498) (lf 128108608643239) (lf 3211609)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 9298226494919463764140) (lf 3375485)) (node (lf 8633859947400709554314) (lf 62127843434513) (lf 1121530463204868280) (lf 133051376877596)))) (node (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 14228807826) (lf 8658067577)) (node (node (lf 7674566190327676371080) (lf 16912449600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 8389369941) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 132506789404841) (lf 3359079)) (node (lf 127005875364007) (lf 15638143177) (lf 64329148424243) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 11677646894) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96218677297294) (lf 14564368533) (lf 3293443)) (node (node (lf 12013723795) (lf 737366) (lf 12013723795) (lf 12013723795)) (lf 101167352135846) (lf 1585337443753328720) (lf 3506497)) (node (lf 1269903) (lf 11732417495893935570990) (lf 130307900334251) (lf 3244397)) (node (lf 12416524455) (lf 6241787981) (lf 66528306159669) (lf 12482723864))) (node (node (node (lf 11476885643) (lf 12214640694) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 5973401673) (lf 3162391)) (node (node (lf 47832446984211) (lf 16912449626) (lf 47832446984211) (lf 47832446984211)) (lf 35737953443865) (lf 893029) (lf 3457359)) (node (lf 352291) (lf 1745097) (lf 110016824881924623227781164) (lf 3539315)) (node (lf 90068884532266470469812234) (lf 43435743043599) (lf 2039929) (lf 95667980976156))) (node (node (node (lf 43433863536651) (lf 128655343566906) (lf 43433863536651) (lf 43433863536651)) (lf 92484965266054652776169490) (lf 51133398278171) (lf 3326245)) (node (node (lf 50029725442059) (lf 138553901154406) (lf 50029725442059) (lf 50029725442059)) (lf 103916399648939) (lf 1044962122311188646) (lf 3473755)) (node (lf 30239724216359) (lf 1646665) (lf 62129454063665) (lf 3473789)) (node (lf 4094009387) (lf 5436416017) (lf 68727329366109) (lf 11678277678)))) (node (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (lf 26941189316623) (lf 7852433491) (lf 8658034801)) (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638441930775) (lf 8389369885) (lf 3359035)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 136905372803241) (lf 3506535)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 1666395090623021106) (lf 15369109520))) (node (node (node (lf 109962438189190) (lf 126455514972206) (lf 109962438189190) (lf 109962438189190)) (lf 35737416622121) (lf 48934106587207) (lf 3482023)) (node (node (lf 14161436819) (lf 15704342614) (lf 14161436819) (lf 14161436819)) (lf 1515577) (lf 1585337443484827680) (lf 3195205)) (node (lf 35736342732825) (lf 35738221944865) (lf 129207784521898) (lf 3375473)) (node (lf 15637815465) (lf 100344827939109294114947084) (lf 68727597867061) (lf 704536))) (node (node (node (lf 15944059559947) (lf 131953610063926) (lf 15944059559947) (lf 15944059559947)) (lf 797232803100295312) (lf 66526426882073) (lf 3375385)) (node (node (lf 12282159251) (lf 16107044965) (lf 12282159251) (lf 12282159251)) (lf 136901614297257) (lf 1941733) (lf 3293523)) (node (lf 1400995) (lf 1876181) (lf 139104127639757) (lf 3252619)) (node (lf 102815948431499) (lf 1504245711217672206) (lf 13872528070710125068344) (lf 10469531676))) (node (node (node (lf 96216999387275) (lf 138550948364346) (lf 96216999387275) (lf 96216999387275)) (lf 133602945163411) (lf 1558296054712647706) (lf 3326247)) (node (node (lf 10404224881745549475850) (lf 138554169589866) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 103366643761306) (lf 66528037642343) (lf 3318163)) (node (lf 56628540203047) (lf 5973352521) (lf 13577380161131920359472) (lf 3408255)) (node (lf 7315267629) (lf 131955422757064) (lf 14020102025498824769596) (lf 12483584058))))) (node (node (node (node (node (lf 1204359) (lf 1335374) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 63228026200147) (lf 139104597410012)) (node (node (lf 11745222791) (lf 827456) (lf 11745222791) (lf 11745222791)) (lf 3825639475) (lf 6241869901) (lf 3506479)) (node (node (lf 102814874558603) (lf 138554706460786) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026781) (lf 66528037642313) (lf 3490145)) (node (lf 100617059377319) (lf 7047028745) (lf 132506990739632) (lf 9663873040))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 102762974726248130400632852) (lf 1056833)) (node (node (lf 5570224147) (lf 1876046) (lf 5570224147) (lf 5570224147)) (lf 11437260579666835849238) (lf 121510263619740) (lf 3326269)) (node (lf 8117414157133615890572) (lf 138551150084252) (lf 9150666052578913616040) (lf 3359083)) (node (lf 7046766631) (lf 129206375243915) (lf 134156727894194) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 138550143057966) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 12617969311018801217558) (lf 3293453)) (node (node (lf 14228299922) (lf 827482) (lf 14228299922) (lf 14228299922)) (lf 66524816023607) (lf 106994141370980030466244642) (lf 3162439)) (node (lf 2214797329) (lf 96718788228420168508112928) (lf 68726792478797) (lf 3506545)) (node (lf 1400875) (lf 14832771277) (lf 136905641320661) (lf 15704342552))) (node (node (node (lf 95117487743115) (lf 12482797626) (lf 95117487743115) (lf 95117487743115)) (lf 32439284441139) (lf 8120901657) (lf 3490077)) (node (node (lf 48930482233367) (lf 16644874360) (lf 48930482233367) (lf 48930482233367)) (lf 33539064487963) (lf 1612345848116297766) (lf 3473751)) (node (lf 1384611) (lf 56630687899719) (lf 132507057627309) (lf 3506553)) (node (lf 129204361715851) (lf 62127843434569) (lf 136905574121688) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 1335386) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 102157552558725185994768402) (lf 1139544861982818492)) (node (node (lf 82209907429036952849072136) (lf 16107044928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825639445) (lf 68725718605901) (lf 3309875)) (node (lf 33537319477275) (lf 68723839311925) (lf 108807751488355205353373736) (lf 3260771)) (node (lf 127005875314855) (lf 14564335817) (lf 1085497268139327664) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 11677466670) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 14295916693) (lf 3227907)) (node (node (lf 12013707411) (lf 16241279054) (lf 12013707411) (lf 12013707411)) (lf 101717107859607) (lf 6241853473) (lf 3408193)) (node (lf 1319055) (lf 4228341815) (lf 1630362445917274154) (lf 3506539)) (node (lf 7046897705) (lf 5436448843) (lf 2007157) (lf 1335320))) (node (node (node (lf 10403045515) (lf 12214452278) (lf 10403045515) (lf 10403045515)) (lf 97318524526737) (lf 1777753) (lf 3457297)) (node (node (lf 30238247673863) (lf 16107044954) (lf 30238247673863) (lf 30238247673863)) (lf 35737953542169) (lf 1089999767986790562) (lf 3359055)) (node (lf 10805805200) (lf 811075) (lf 68727060930605) (lf 3424627)) (node (lf 58827831894059) (lf 44535523139655) (lf 1117027414004498644) (lf 16912449560))) (node (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 16644776148) (lf 3227941)) (node (node (lf 84628054252200188107210760) (lf 131956831289446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11584834534455804051482) (lf 127558852821190) (lf 3359067)) (node (lf 1876141) (lf 98531217821732469624815622) (lf 9298240007367613317292) (lf 3391869)) (node (lf 8633913990596238000266) (lf 7583965261) (lf 136904768684216) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 1744981) (lf 8658067569)) (node (node (lf 7674638247921714299016) (lf 639043) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 6241820701) (lf 3473719)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 136904835915977) (lf 3408231)) (node (lf 127005338427527) (lf 14564270217) (lf 1666395641519816786) (lf 9664315408))) (node (node (node (lf 92918464454791) (lf 11677679662) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 16443482325) (lf 3326211)) (node (node (lf 14161207443) (lf 827478) (lf 14161207443) (lf 14161207443)) (lf 101167352135830) (lf 1585317652275527712) (lf 3522881)) (node (lf 1237135) (lf 35738356162593) (lf 129758144512202) (lf 3309933)) (node (lf 11342766217) (lf 7315529805) (lf 68727329415253) (lf 524312))) (node (node (node (lf 13624369291) (lf 15369420854) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 8120901719) (lf 3211543)) (node (node (lf 47832446984199) (lf 15435874405) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023593) (lf 958565) (lf 3490127)) (node (lf 417827) (lf 1876169) (lf 139104396091627) (lf 3277173)) (node (lf 102816082665643) (lf 1504246261309063238) (lf 66527500640313) (lf 100066027552796))) (node (node (node (lf 43433863536647) (lf 131953878499386) (lf 43433863536647) (lf 43433863536647)) (lf 92487031319405306755432466) (lf 51133398212635) (lf 3162407)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 127558852591782) (lf 3490139)) (node (lf 56628003282983) (lf 5436416071) (lf 13577380161132188991568) (lf 3506557)) (node (lf 7315234859) (lf 7583965201) (lf 68727329235005) (lf 12214255651)))) (node (node (node (node (lf 4764917767) (lf 16241279011) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674150) (lf 6241853525) (lf 1056889)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 132506789159081) (lf 3178857)) (node (lf 8486322021408760414342) (lf 58829979639883) (lf 134706483716307) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 128654538260526) (lf 1138699) (lf 1138699)) (lf 35737416622097) (lf 48934106587159) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 16107044950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558581) (lf 1859683) (lf 3227973)) (node (lf 2214830105) (lf 96718788228421268288241712) (lf 1941613) (lf 3408241)) (node (lf 12416524425) (lf 14027432139) (lf 112434528969722038816768052) (lf 737304))) (node (node (node (lf 24740957888523) (lf 133053121708086) (lf 24740957888523) (lf 24740957888523)) (lf 1080961229026328720) (lf 8120901717) (lf 3522841)) (node (node (lf 12282159239) (lf 16108003440) (lf 12282159239) (lf 12282159239)) (lf 12416630952) (lf 2007269) (lf 3424597)) (node (lf 1466531) (lf 125358554317000) (lf 139104127639725) (lf 3375481)) (node (lf 129205167038635) (lf 1712209) (lf 13872528070709319761976) (lf 10469621788))) (node (node (node (lf 9731956871) (lf 548928) (lf 9731956871) (lf 9731956871)) (lf 133603213598867) (lf 1558296054712582170) (lf 3162411)) (node (node (lf 10537361555) (lf 133057014022256) (lf 10537361555) (lf 10537361555)) (lf 102816283967642) (lf 62129454243913) (lf 3375457)) (node (lf 56628003266567) (lf 7047094345) (lf 132507057856721) (lf 3441023)) (node (lf 4094009357) (lf 114912656949392) (lf 14020102025498287898684) (lf 524323))))) (node (node (node (node (node (lf 1335431) (lf 704547) (lf 1335431) (lf 1335431)) (lf 11611234445) (lf 63228026216531) (lf 139104597409980)) (node (node (lf 1187857) (lf 1876032) (lf 1187857) (lf 1187857)) (lf 4094074931) (lf 8389369947) (lf 3522863)) (node (node (lf 12550627475) (lf 138555109113976) (lf 12550627475) (lf 12550627475)) (lf 68723839311931) (lf 66528037642281) (lf 3514795)) (node (lf 96218610196615) (lf 14027399367) (lf 1085497268139327664) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 97318524477583) (lf 14564368595) (lf 3162371)) (node (node (lf 3422773267) (lf 15435874382) (lf 3422773267) (lf 3422773267)) (lf 11437260579116744491030) (lf 138553297895580) (lf 3309887)) (node (lf 10805797007) (lf 4362592315) (lf 1925227) (lf 3391851)) (node (lf 3825606697) (lf 15705145547) (lf 134156727763122) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 1540279456911474710) (lf 3211535)) (node (node (lf 1237015) (lf 1876058) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 133606435250403) (lf 3211591)) (node (lf 4362346521) (lf 581699) (lf 68726792478765) (lf 3539313)) (node (lf 32438747504683) (lf 15906513101) (lf 139104664576213) (lf 16107044888))) (node (node (node (lf 95118293082253) (lf 12482887738) (lf 95118293082253) (lf 95118293082253)) (lf 63225610018867) (lf 103972048106303450790821912) (lf 3522845)) (node (node (lf 48932092846103) (lf 16912449637) (lf 48932092846103) (lf 48932092846103)) (lf 33539064422427) (lf 1612345848116068390) (lf 3490135)) (node (lf 1417379) (lf 56630687948871) (lf 139104127393965) (lf 3187075)) (node (lf 129205167022219) (lf 7583965263) (lf 136905574121656) (lf 128653330300956)))) (node (node (node (node (lf 89070240874630) (lf 1335397) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 102158438002440724053245970) (lf 1056831)) (node (node (lf 114910844559497) (lf 16241279040) (lf 114910844559497) (lf 114910844559497)) (lf 7852204085) (lf 51133398229021) (lf 3359031)) (node (lf 51131384569869) (lf 35738221912093) (lf 136905372803303) (lf 3309923)) (node (lf 127004935774343) (lf 15638077641) (lf 1990771) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (lf 96768768688270) (lf 14832836821) (lf 3260675)) (node (node (lf 14161191059) (lf 16643981390) (lf 14161191059) (lf 14161191059)) (lf 100617327796375) (lf 6241787937) (lf 3440961)) (node (lf 10403111055) (lf 4228341807) (lf 1630361895557480490) (lf 3539307)) (node (lf 7046766601) (lf 6241755211) (lf 68727597867123) (lf 11677319192))) (node (node (node (lf 11476787339) (lf 12214517814) (lf 11476787339) (lf 11476787339)) (lf 132503030849709) (lf 5973401685) (lf 3490065)) (node (node (lf 47830433718279) (lf 16241279066) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023605) (lf 827491) (lf 3408207)) (node (lf 1335331) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 58827831861259) (lf 44535523139599) (lf 1135041812513980628) (lf 10469269532))) (node (node (node (lf 43431850270727) (lf 15369453626) (lf 43431850270727) (lf 43431850270727)) (lf 63225610002451) (lf 16644776136) (lf 3260709)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 127558852821158) (lf 3391835)) (node (lf 125355869667490) (lf 15436677319) (lf 1974385) (lf 3416479)) (node (lf 1417261) (lf 5436448785) (lf 1121530463204868280) (lf 138548935098396)))) (node (node (node (node (lf 2617368583) (lf 15704809578) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 5973385299) (lf 1056893)) (node (node (lf 7674638256168252850316) (lf 704579) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772796967) (lf 8389369933) (lf 3506487)) (node (lf 103914386137229) (lf 103916399599773) (lf 136904835915945) (lf 3424615)) (node (lf 127005875298439) (lf 15638012041) (lf 1666395641519816754) (lf 9664380944))) (node (node (node (lf 110512261177481) (lf 11677769774) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622125) (lf 14832803989) (lf 3350935)) (node (node (lf 12013756563) (lf 1876054) (lf 12013756563) (lf 12013756563)) (lf 101167352037526) (lf 1585337443753328672) (lf 3547567)) (node (lf 87971266216078) (lf 35738222010417) (lf 129758144512170) (lf 3342701)) (node (lf 15637749927) (lf 5436448781) (lf 68727329415221) (lf 548888))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 5973401625) (lf 3277079)) (node (node (lf 10256632912558071889926) (lf 15436914790) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 66524816023577) (lf 1876195) (lf 3539279)) (node (lf 811043) (lf 1745101) (lf 132507057873101) (lf 3309941)) (node (lf 96218878664843) (lf 1504246261309063182) (lf 13872528070710125199448) (lf 102265050841116))) (node (node (node (lf 9961448974183116652550) (lf 133053390143546) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 102816619585683) (lf 50033349713947) (lf 3211559)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 103366643826858) (lf 127008761233574) (lf 3539291)) (node (lf 56628540153895) (lf 5973286983) (lf 13577380161132188991536) (lf 3359103)) (node (lf 4094042157) (lf 132505178579089) (lf 14020102025498824900700) (lf 12215148598)))) (node (node (node (node (lf 4765048839) (lf 16241680498) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899674126) (lf 7852466261) (lf 8658034753)) (node (node (lf 3422724115) (lf 704590) (lf 3422724115) (lf 3422724115)) (lf 11437260579666835947558) (lf 139103053717661) (lf 3506491)) (node (lf 8117414157133615939732) (lf 103916332482716) (lf 136904835670185) (lf 3211625)) (node (lf 1384489) (lf 50033081278475) (lf 134706483716275) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 62126769446959) (lf 48934106488855) (lf 3547567)) (node (node (lf 15944596496403) (lf 16241279062) (lf 15944596496403) (lf 15944596496403)) (lf 31339772813337) (lf 63229100089443) (lf 3260741)) (node (lf 2214830097) (lf 96718788228421268288241696) (lf 68727060930667) (lf 3441009)) (node (lf 15637881001) (lf 14832738507) (lf 112434676543674628493180980) (lf 827416))) (node (node (node (lf 42333143965709) (lf 136351656640566) (lf 42333143965709) (lf 42333143965709)) (lf 1080961229026295952) (lf 5973385241) (lf 3244315)) (node (node (lf 100065692762246) (lf 16241279077) (lf 100065692762246) (lf 100065692762246)) (lf 16644513960) (lf 1892455) (lf 3359063)) (node (lf 1859747) (lf 1630279) (lf 130307900154029) (lf 3408249)) (node (lf 129204227498123) (lf 5436465229) (lf 136905641238745) (lf 10469687324))) (node (node (node (lf 96216999387271) (lf 639040) (lf 96216999387271) (lf 96216999387271)) (lf 837769598262853778) (lf 1558295504352788506) (lf 3309867)) (node (node (lf 10537361547) (lf 136355548954736) (lf 10537361547) (lf 10537361547)) (lf 1548349) (lf 62129454243881) (lf 3408225)) (node (lf 56628540137479) (lf 5436416009) (lf 132507057856689) (lf 3473791)) (node (lf 7315365933) (lf 1728595) (lf 139104664527069) (lf 1335360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b2484c4d30aa1 0x1e42120c2410496 0x906120878b047e 0x22bc485c3e707a9) (w 0xe341ae490d91fe 0x24463bc8712921f 0x1ad2489c7790d55 0x24561a186b58c7e)) (q (w 0x1abc48bc7630ec1 0x246e1a185d91233 0x24763b087630e7d 0x131c276491f8af6) (w 0x248e3bc86809243 0x249619583291051 0x1d84493c7630e01 0x176c495c4bb1253))) (q (q (w 0x24be27d85d6925b 0x24c632087770c21 0x1bf2499c2d70bb5 0x1de43bb49358ef2) (w 0x24e630886fd126f 0x24443ae493b8976 0x24f627d892f09c6 0x12ea34dc7790d35)) (q (w 0x18ec38c493f8292 0xad24a0c4e90e33 0x1d724a1c2b90366 0x25163088937926e) (w 0x1d742ec4947925e 0x1a0648986809293 0x14924a5c4650f75 0xef4487494d836e)))) (q (q (q (w 0x25463bc873a929f 0x18442bd89538eee 0x255e31e876492ab 0x19b44acc75b0e65) (w 0x1af24adc1630aa2 0x25661a7855112b2 0x8ca327c7070c9d 0x5ec10e495d83c6)) (q (w 0x247e48f892e92bf 0xd0a4b0c27905ed 0x12243f44963847e 0xb7c15a4965919a) (w 0x25a63c0861092cf 0x12ea4b5c0c70569 0x20b24b6c3f5028a 0xca4423496f865e))) (q (q (w 0x73410f4971864e 0xcac193882a92e7 0x25de22a894a92eb 0x15ea4bcc1390976) (w 0x1cec1a184bb0baa 0x3a4bdc6ab0dfa 0x1a224bec15d04fa 0xb1414f46898ece)) (q (w 0x2606011803a92ff 0x260e2ba89510e25 0x261611780510a71 0x261e0ec824f0ab2) (w 0x262610282090c0d 0xcfc175869b0d55 0x26362aa85829317 0x143c4c7c19309dd))))) (q (q (q (q (w 0x223441688491112 0x170c2d349919122 0x224c18d88629327 0x1db43b786fe932b) (w 0x266618d82f8932f 0x3a4cdc809001d 0x267641487f70106 0x1c124cfc3270681)) (q (w 0x268e35989a18e0e 0x1d0c36949a58972 0x1b5638386d4934f 0x1ab24d4c6390d25) (w 0x1bb24d5c76d0ede 0x26be37e89ad8ef2 0x1a7234fc63d0d3d 0x1a7c37a49b18ede))) (q (q (w 0x2036406800e8d3f 0x3a4d9c9ad0ed5 0x1ffc00749b5904e 0x1fee3fd800e8fff) (w 0x19cc1a786370d85 0x26e63be8610936f 0x1a0a4ddc1930459 0x1ac411089bd8c76)) (q (w 0x2046408800e937f 0x176a4e0c7790d1d 0x24642ed495792ae 0x27164e086aa9387) (w 0x18f434b49c7854a 0x136c26e86048c7b 0x272e3b186e29393 0x3a4e6c7790dbd)))) (q (q (q (w 0x1d0c3bf47f78fee 0x884341c6110d06 0x1a1e31f8686939f 0x1b424abc9570dcd) (w 0xb1446049d19396 0xae24e9c881109e 0x115442f49d58326 0x273437e49d7909e)) (q (w 0x276e3b7876c93b3 0x179a4eec1b702dd 0x244c36f49df8376 0x9d4318868a93c3) (w 0x20240b742758cde 0x1ae41a74631916e 0x136c26e86069013 0x23a4413816e93c7))) (q (q (w 0x2796084897c904f 0x18de0b186370ce5 0xa361a7828d0d86 0x3c339c04d0465) (w 0xbec17b80b70552 0x1b7c22449e783aa 0x27ae2e185e893d3 0x17a42f684dd13b9)) (q (w 0x13742d249dd82b2 0xbda4f7c4d713db 0xd024f8c2f900a6 0x20c41849f39346) (w 0x424083880c93eb 0x27e6198882c93ef 0x27ee43f83291099 0x27f60848107001d)))))) (q (q (q (q (q (w 0x16924ffc1e30a71 0x131c29b4a018b86 0x26fe4df83409407 0x1bf4502c7790d99) (w 0x1bba504c3d9140f 0x282e37086ef8ede 0x170c2f24a0d88f6 0x22f428788b8941f)) (q (w 0x284e2b085889423 0x2856312861d1121 0x139c50bc7190dc9 0x1d8c3684a198892) (w 0x28760c984f49437 0x232250fc1930465 0x1fba510c8ef080e 0x1dda511c307060a))) (q (q (w 0x289630883411226 0x289e3e983131089 0xbea514c4fb09cd 0x3a339c1e10ce6) (w 0x20140074a2b8fe6 0x28b60f0822e900b 0x148a0cdc1590335 0x28be2c48585071e)) (q (w 0x179a518c7070f01 0xad2519c4d909ba 0xe4c2c54a3584ee 0x18ec3a04a37871a) (w 0x15429c84cc9473 0x20cc22a88429477 0x8141098538947b 0x29063bc8724947f)))) (q (q (q (w 0x1d32521c23d0685 0x13c0484a458ec6 0x1de43a44a478092 0x292e0df8a2e9493) (w 0x96a526c53d0b09 0x5ec4644a4f8372 0x1d742ee4a5190a2 0x17ec31c877094a7)) (q (w 0x136c2b547718ec2 0x29564ed875e8ad7 0x7aa52bc1470f75 0x296617c82fd040a) (w 0x19a452dc7670c4d 0x176252ec1630002 0x16c42ed4a5f89f2 0x298e23285da94c3))) (q (q (w 0x88a532c76f0e95 0x1dbc38a4a67839a 0x166c274874b8e96 0x29ae16187ba94d3) (w 0x1a0610f86810681 0x189e31486270001 0x18a606e80db001d 0x1cf2392c7250a59)) (q (w 0x19043924a6d93b6 0x29be10181ec8e4b 0x1f2a538ca6b067d 0x210a539c2c3058a) (w 0x20b253ac879039a 0x1a8253bc829058a 0x16bc2fd463f8c7e 0x298e1658a628d43))))) (q (q (q (q (w 0x132a53cc17b09d1 0x1daa265c15f09ae 0x15429d4a7b8d36 0x14429d4a7d80a6) (w 0xb141a14a7f809e 0x2a0e2aa85369503 0x1ac24a8c9510d99 0x182231dc7410c76)) (q (w 0x18123a0c5ad05fe 0x27141504a858aaa 0x12042d68608938b 0x2a263a1872a950f) (w 0x2a2e102820b045d 0xbb2546c1b1045d 0x7342964a8f84da 0x1c9e3b787269523))) (q (q (w 0x14f43054a938d22 0x1d343b18728952b 0x2a5e31f82ea8e9b 0xa7a54cc5110b05) (w 0x160a31cc6390d26 0x10d430546938a7a 0x1b663b386d89537 0x16bc4584a9d8d72)) (q (w 0xbf40ad8a58953f 0x2a862e4860894b3 0x1e82551c58b1119 0x8fc552c83f047a) (w 0x9045524aa7842e 0x2aa629f85fc954b 0x2242555c9cd0e75 0x14fc2bc4aad8596)))) (q (q (q (w 0x2ac63b18716955f 0x16b42d785e51121 0x16240dd85229567 0xe541ae4ab58b06) (w 0x82c18f4ab78862 0x2aee0b482de9573 0x1d2632087490b29 0xd7255ec5391115)) (q (w 0x173c2f24abf8852 0x2b0e22d85da9583 0x5a412e4ac58b5e 0x6e416e425d84be) (w 0x17a40df852084bf 0x7941194ac78bca 0x2b2e544852c9593 0x2b3615a81b30335))) (q (q (w 0x1eb40074acf8572 0x1cfe39f857a8f5b 0x1906320876b0bf9 0xd3c0008a5b0d71) (w 0x9941358a5c8d73 0x2b460dc816e94b7 0xbaa0b2c165001d 0x2b0253dc5fb14f6)) (q (w 0xae2569c5e509ba 0x9e417e4ad584f2 0x26de4db816295af 0x181256cc2ff0c15) (w 0x170c3024adb8862 0x2b7e0bd88b895bb 0x2b8645980f50fbd 0xd72264c4d70991))))))) (q (q (q (q (q (q (w 0x224a01bc16b006e 0xdc2571c6170c4a 0x27cc25b4ae58712 0x129c1ab84a893e7) (w 0x12a61fa84ba894f 0x168a573c7070e89 0x6fc2f44ae9886a 0x18244224aeb8bca)) (q (w 0x9d613a816295db 0x176a577c2790b55 0x16bc49bc611126e 0x2bce49c84b695e3) (w 0x11e457ac6ef0ef5 0x185c2438af78c22 0xe6c1cf86b895f3 0xe3c1c384f495f7))) (q (q (w 0x2bfe109860495fb 0x2bac302821302dd 0x1864189833e9603 0x187c4e1833e9607) (w 0x249431186109387 0x14bc174859a960b 0x11e432086ec960f 0x2144203884e8c83)) (q (w 0x2c2e50384b29613 0x12ea586c50f0b15 0x17b2587c44913b2 0x100435c4ad195a2) (w 0x13e42c54b118812 0xd0c2ee82351627 0x1d0c3794b1585ae 0x1cae29784790e56)))) (q (q (q (w 0x24ac2ee4b17873a 0xea495c4fb08ca 0x8604d80970042 0x8ca58cc48708f9) (w 0x26bc25b4a8d951a 0x1c1c3a84b1b88f6 0x1c1258ec6f50b2a 0x9e42d24ae795ce)) (q (w 0x13f41f88574963f 0x162c300856c9643 0x9fc0b481b105f6 0x15742e84b238332) (w 0xaa40b785ed164b 0x168c2d58b23031a 0xe2c1c3841309de 0x14dc1b88ae506a6))) (q (q (w 0x15642924b23898e 0x2ca62e2816f164f 0xaa40b785e9164d 0x2ca42d185a5084e) (w 0x5ba593c1b706ba 0x145420985a3164a 0x6dc0cc8b2706a6 0x20e43f984ed09ee)) (q (w 0xe9402a8b23098e 0x20e43f9853b0a6e 0x9fa591c009098e 0x131c59185ab03ce) (w 0x5ba592c0090fe6 0x281c1ea4b27947e 0x1b9a596c4bb1657 0x16041fd463d8c7a))))) (q (q (q (q (w 0xbea049c0910126 0x121c2fe882b05fe 0x15541508845065a 0x169c41f853304c6) (w 0x17742d684fb0b46 0x1d743b5869714c6 0x1b7c37387790e0e 0xd9c22d80d10892)) (q (w 0x14f43d782cb1066 0x16064148b251076 0x20c2597c5551089 0x5ba2c0c8350b02) (w 0x2cc65758ac70ab2 0xa84599c3291059 0x138c27c85e70576 0x1b9c38386970e36))) (q (q (w 0x2cd613188290892 0x2cd459bc0d10f5d 0x2cc4226883306ce 0x17142d185a7097a) (w 0x20ec41488390fe6 0x2cbe597883e966b 0x12da59cc61b0c26 0x1602493c6e3124e)) (q (w 0x20c459a88431672 0x6f42f34581964a 0x2cba59dc03b0382 0x9fa59ec6210c2e) (w 0x1fcc2e285a713ca 0x4f407f87d293cb 0x20ac1968610967f 0x1b9c383878113fa)))) (q (q (q (w 0x1fcc51e8b370892 0x20cc1b389e51066 0x20c42c088290012 0x210a592cb251076) (w 0x16045928b3913ca 0x79c56b45818012 0x2c9628984ee93cb 0x5bc2b68b41831a)) (q (w 0x2c8c2d181df0b8e 0xd5c41c87f3098e 0x2d0e1f184ba83bf 0x20fa5a2cb3f0f5d) (w 0x1bf42aa84bb07ce 0x1ddc2438779108a 0x20b25a3c61115e6 0x2d2e5a38b4992ea))) (q (q (w 0x1f4c03c80630125 0x4e40a2813d0f16 0x1ebc59d88351696 0x1fcc2e28b31089a) (w 0x20c44f283571072 0x20c2049c58103be 0x2d3641a8b3b9696 0xfa43c54b4f947a)) (q (w 0x4dc036807907b2 0x1b8c3698449018e 0x1df43bf87630e86 0x2d4e0d8819a96a3) (w 0xd9c5a88b490c21 0x4e441d88331062 0x138a5aaca3d16a3 0x2d3a5abc70f098a)))))) (q (q (q (q (q (w 0x77c4f2809316aa 0x2d2c41a40938b02 0x9e422687af167e 0x1fcc2e285a71662) (w 0x2bea59fc1df1072 0x112423e801b0a02 0x1b7c37684e909c6 0x102438387790e36)) (q (w 0x12dc58d87050dfa 0x3fc41a87d30912 0x20dc3f8882f147a 0x20cc418836701de) (w 0x1bec33c4b4b9086 0x40d281810c66 0x2d2a33cc4e909c6 0x14c29d84bd082a))) (q (q (w 0x2cfc5a281df1076 0x2cf42c080931062 0x176c14d84488127 0x18444198367147a) (w 0x1dbc3af877b0dc2 0xbec17f85f90eda 0x210c3f9882904fe 0x28f45a88b3a83bf)) (q (w 0x77c4f288431672 0x171c42188451672 0x16ac41d85ad0b8a 0x20c441a8b230b46) (w 0x24c02b80550a62 0x1b9a049c53d0012 0x11240efc6111462 0x344418829b86ce)))) (q (q (q (w 0x20ac226832d0f5e 0x131c4be8b311076 0x17142d185a71066 0x14c63f980931072) (w 0x25f42d5853305f9 0x28c65a388348b03 0xf641ed83e315f5 0x31c06a813700da)) (q (w 0x1d0c37186d30892 0x18443be877f0ec6 0x28c409c8835065a 0x20dc3f8882f147a) (w 0x20c41968833082a 0x1604415883106ce 0x20ec3f9800f013a 0x1dec30845819066))) (q (q (w 0x20ac3b7832d1463 0x121c2fb89fd0eda 0x126c57949fd8fe6 0x21144fe88349647) (w 0x2dc2d385ad0b8e 0x24c007853d0b02 0x7a2298c5310fe6 0x16ac29d897d0412)) (q (w 0xacc5a9858a8b03 0xaec41f84f907ba 0x176c49785d70966 0x1db43b7875f0dfe) (w 0x20d441d84870bee 0x171c4228843147a 0x9ec2d385ad0b8a 0x131c59e85311052))))) (q (q (q (q (w 0x24c007853d0b02 0x24c1ab83a90fe6 0x211418d87d28127 0x27a2298c4870912) (w 0x14c457645818ef2 0x51c41649e9890e 0x169c13c8b4d13fb 0x11343d78831166a)) (q (w 0x20e43f985c51662 0x2cd62438af295db 0x1eba4f4c48113d1 0x1dbc3bd4b3b88ca) (w 0x17dc59fc6110eda 0x171c4228487168b 0x2c9c17b4b478b5a 0x9e456a85330316))) (q (q (w 0x1b0c1a74b2795de 0xf5435483df0d87 0x14040c08afb0cf6 0x138c27484090a06) (w 0x1b8c38b86d30886 0x1dfc25e87630e86 0x2d1c30885a30efa 0x105441b87f1105e)) (q (w 0x38c3d74b4786ce 0x1b842ed84b70892 0x1db43b7875f0dfe 0x171c42284870bee) (w 0xf9c5974b4b8b5a 0x2cbe25b84bb090e 0x2d361ea84af08f9 0x18a45938b49168d)))) (q (q (q (w 0x14f441c87f3106a 0x20c441980110006 0x2cdc22446299052 0xd9c4b487070dce) (w 0x13a414e8448964f 0x1c1c3bc871b0dbe 0x2c9a59bc7050dfa 0x51c3d74b279666)) (q (w 0x2c9c4194b33905a 0x210c51e86291062 0x18a641d809315da 0xc31483570751) (w 0x63c59246298126 0x13ba0c7c16f0ada 0x5a459484ed005e 0x131c2d185c7031e))) (q (q (w 0x2cf4314418f86ae 0x20e43f98093031e 0x63e49a868e8127 0x138a314c9ab0bf9) (w 0x51c587468f9306 0x24d4259498381a2 0x115c3d749ab8eee 0x13ec1f3868e95db)) (q (w 0x1b9e38386e68d1f 0x7a2592c1e712f9 0xf52593c27f0012 0x18fc3c14b2987ba) (w 0x15d2178c61105e2 0x20fc27d892f123a 0x1ad45814b3d9076 0x1adc34c4b478e12)))))))) (q (q (q (q (q (q (q (w 0x184415087830d33 0x2d4606882cb169f 0x20ca5a9c14715e5 0xf9c59e4b5595da) (w 0x2b9c2594b3d907e 0x1dfc3084b598aea 0x17f25adc7430eff 0x1dd638287070eea)) (q (w 0x21125aec699054d 0x11342f64b5f8c2e 0x15d42598b6189f2 0x1e2a5b1c83107ce) (w 0x22409c8235012e 0xb415b408980da 0xb6c2f64b65805e 0x2c16582882c96cf))) (q (q (w 0x17dc3b6876f0ef6 0x211430a85a30b5a 0x1c1c3c08b048ef7 0x2b1c22684b30e0a) (w 0x2d623c0c83f1072 0x2c1642184fb147a 0x167c41883e70f02 0x20ec41f86150ef6)) (q (w 0x2d8a3bdc845090e 0x1db43b786ff0e7a 0x16b42e885f705b6 0x5bc42286150b46) (w 0x2d623c0c8390fe6 0xb6c2f3844d09f2 0x20c41f38b05158e 0x1dec0b787810b3e)))) (q (q (q (w 0x18542af853d0fe6 0x121c2ab883b107e 0x24c1ae855b108a 0x26c120477b9072) (w 0x210c2f6816f037a 0x113427c84fb046a 0x12cc2ba85790272 0x1cf441883e70972)) (q (w 0x17dc3b6876f0dfe 0x121c3bd85a70b5a 0x157c1e3853d0fe6 0x20ec41f86150796) (w 0xd742ad88450aae 0x66a39ec8390126 0x1dee15982b50056 0x2c9a39ec73d1069))) (q (q (w 0x13bc017818d164a 0x5bc2e8851709da 0x131c2d185ab0a76 0xf042ad855f0e7a) (w 0x20e43f9809306ba 0x1cf622684b28127 0x110a3c0c9af0971 0xf9c1b385751556)) (q (w 0x47c3e94aab8c42 0x4e417f80ef021a 0x1bc459785fd08f6 0x1de43b186fd0ed6) (w 0xd9c22186df0dc6 0x2241ec410d9062 0x1cec36884bb0af2 0x1b8c3bc87630dfa))))) (q (q (q (q (w 0x2bb41f384430dbe 0x1842044c83106ce 0xb5c3d7495392a6 0xf1c1e58088960b) (w 0x20ec04983ff0a7a 0x226419883f0c42 0x28f427d8aab1061 0x109c2158ac71086)) (q (w 0x20e4419808906ba 0x20ec04983ff0a7a 0x13ec2714089907e 0x2c9e0dc82b69557) (w 0x10ac21387f31661 0x20e4044855706ba 0x272c2234b2f8126 0x28f40864b638e02))) (q (q (w 0xffc29e8487165e 0x211441a8429085a 0x155c1ae88330aaa 0x20ec04988390112) (w 0x2ce45988842821b 0xd74213842b021a 0x20e43f980890aae 0x6cc2f640898126)) (q (w 0x10b628b84ef021b 0x10ac1ae855f02dd 0x2cbe0c684ee8abf 0x2c043044b318a2e) (w 0x170c1ae84270852 0x26c3c54b018ab6 0x12cc25b83f50272 0x17dc3b6876f0dfe)))) (q (q (q (w 0x1af41a74b69890e 0x6d40d88b688d7b 0x145c1e383cb09de 0x16b4215855f06ba) (w 0x211404484c70a7a 0x1fcc41c80931602 0x12cc1f388308abf 0x11e437687790dfa)) (q (w 0x15b4104853b0732 0x169405d841306ae 0x22426383ff0abe 0x2c044228487107e) (w 0x2d543f988390126 0x1bf4259455f906a 0x13bc017837096ab 0x13da5b5c4ed16d3))) (q (q (w 0x15d24a6c4ed129a 0x20c45b583e709f2 0x110c36f87790e76 0xffc29e8833147a) (w 0x25341af883f0126 0x20e404484c70abe 0x1a743b78a308abf 0x17924a6c2ef0d3b)) (q (w 0x144c0b74b6d8a1e 0x157c2ac84c716d6 0x22604488390fe6 0x2ce44218b0116bd) (w 0x24c41c87f30112 0x24e1cc85388113 0x5243c5455f838a 0x1bf457684b29603)))))) (q (q (q (q (q (w 0xf9c30887770ef2 0x2d5e37d8b569673 0x4588863309fa 0x11241cf8409002a) (w 0x1b7c48583d90886 0x1c1c3bc871b0d9a 0xd9c25987050dfa 0x6dc2904b5f87ce)) (q (w 0x2dc65768b5e96df 0x17ea5b9c46b0bd9 0x2d7c4184b758b5a 0x20bc2438b7096ef) (w 0x20fc41d88370fe2 0x163c5b8c8311066 0x20e41ae83ab0a4e 0x12ca5bcc83f0c42))) (q (q (w 0x20d25bdc44913b2 0x2ddc41a4b7996f2 0x2b745638481089a 0x20cc5bc88450b86) (w 0x20dc3f8882f0c42 0x20ec04485270b1e 0x20fc41c835d0756 0x2de6360834e96ef)) (q (w 0x19c427186fb06c6 0x69c2d18163097a 0x15ec2d685b90b76 0x1c6c3a2892f0bba) (w 0x153438287070eca 0x13ec30d8b590966 0x12f42d145b987ce 0x1d962e885a28b77)))) (q (q (q (w 0x15443b181fb0e7d 0x175c59e87310ec2 0x168c38585ad0ece 0x1fc441784bd098a) (w 0x186c293858f106e 0x20fc1f3883b09f6 0x12cc24086048aa3 0x1c4c2d687790dfa)) (q (w 0x13ec30d84e3127a 0x1cc641f83e71076 0x154641883670aa2 0x175a0fdc1fb12b1) (w 0x16e4418473f9252 0x20dc3f8882f090e 0x1d8642183ab1076 0x28f43b085511089))) (q (q (w 0x210c41f83ab1076 0x20e41ae8b771066 0x16222a8c8350112 0x694286476187ee) (w 0x18420d2c4e309d2 0x146c0b749599356 0xefc1e28a3f0b06 0x26ae2e18add0c0e)) (q (w 0x2cf61eb8a070971 0xd3c27c8b570d81 0xf741f184010b06 0x1b8c38b84b30886) (w 0x1df43bc87630dfa 0xada371c3670eee 0xa742d188290bc2 0x112425e8171018e))))) (q (q (q (q (w 0x1c6c36f84e309ce 0x1c1437e87070ef2 0x95c0b7429d89f2 0xa7425983e90f16) (w 0x1fcc2c185890a36 0x2b425abc3671072 0xa742c2820308d6 0xf741de84b30a72)) (q (w 0x20bc371861116ae 0x149c2c788370fe2 0x211424386170756 0x20e4044835d1356) (w 0x2bb441983670fe6 0x154441d88311066 0x10242008afa8dc7 0xf5422185010036))) (q (q (w 0x1b3436f84e309d2 0x1bf438387790e36 0x18742598b7b0e0a 0x25ac53b46cd86ce) (w 0x5244e18b0f0576 0x167c17f882d12ea 0x1814305831b0b5a 0x121c24488450fa6)) (q (w 0x20cc51e83670d9a 0x14d43c584bd0c3a 0xef41e283f71062 0x1b8c4218ab507ba) (w 0x22441b87f1105e 0x154441c835d1076 0x1b7e54e834e8aa3 0x20d2371ca090975)))) (q (q (q (w 0x1c1c37a45518aa2 0xe6c585890a8deb 0x20c45b8836707ce 0x20e441f8ac7089a) (w 0x20cc2e2883b0b1e 0xf7439e4705890e 0x138c27c85830bca 0x1de43b186fd0e2e)) (q (w 0x5ba39ec7770efa 0xa742c282590406 0x2d5c1ee83fd0966 0x20c41b388390fe6) (w 0xd9c39e861115da 0x20ec2d184bd1062 0x2cac259429d890e 0xd9c5ab83dd0eef))) (q (q (w 0xd9c39e861115da 0xa7429c83991062 0xd5c04485270e0a 0x15442e285a3097a) (w 0xa76243883b1066 0x11f419f89130dd9 0x20b407a89750282 0xc6451f882b0732)) (q (w 0x17a43e9816f0576 0x10bc24f82ff15d6 0x211456e86070902 0x22441c87f3053a) (w 0x20b214ec5510b8a 0xa7441a46ed8c4a 0x251c41f429d8dda 0x121c2a58b5e8e0b))))))) (q (q (q (q (q (q (w 0x1c16382883a8e7b 0x24923bcc54b16b1 0x12da3bec97504f2 0x15c1d44913968e) (w 0x270e29b85351357 0x1dbc27c875f0bad 0x17ec12c876d0b0e 0x153c0f781ff02de)) (q (w 0x1e2c36086fb0e6a 0xf8c1ef83e9069e 0x12f441f86cd07ba 0x20bc41889c30e7a) (w 0x20e441b87f30fe2 0x20b22a7c4870a4e 0x1a7417646c1960a 0x16e41f387788d3b))) (q (q (w 0x17cc49e45b989f6 0x16e61b385b90d1e 0x21122f9ca1b0e2d 0x20bc41f85b90e62) (w 0x12f430e88370fe2 0x16e641d83670b46 0x121c347c6051089 0x20bc36687178902)) (q (w 0x1c4a366c8370fe2 0x1b3441a4713926a 0x28f42dc8ab507ba 0x210c41d88391062) (w 0xa742d184bd1066 0x153c5a545b98112 0x187420a83570b1e 0xd9c2e388450b5a)))) (q (q (q (w 0x28f441d88351062 0x154442188330b72 0x12e214ec29d0112 0x1546240854f9272) (w 0x11ea2dccb5b0da5 0x1612369c61115ea 0xd9c1ea473189f2 0x1d7e1b3890a8e7b)) (q (w 0x1db6179820503d1 0x2dac51e84f90bad 0xd5c4d5476f9086 0x22426385351406) (w 0x1df453d4779853a 0x774415882d060e 0x20e43f9851702de 0x2dac13185ad038a))) (q (q (w 0x182c4228765090e 0x16ac02b876d0b46 0x20d41df87f31406 0x14d441c877906ba) (w 0x1db614e8089098e 0x21123bcc50f0b05 0x187430b88430b86 0xa7426385a30eda)) (q (w 0x1db61af83d8853b 0x20aa3f9c2c30685 0x6d44c0493585de 0x13260af84c8927b) (w 0x662141c15d0505 0x13742e6419982b2 0x173e26e85ce8b9b 0xa02266c15f0999))))) (q (q (q (q (w 0x56c0f4428182ba 0x7b60ad81ec83d3 0x6720f5c15b03d5 0x13742e5419d82b2) (w 0x9fe0ae827e8b97 0x15a22e8c4dd0ba1 0x1364290456989b6 0x149626c85248a43)) (q (w 0x148a2b6c4db0ad9 0x137455b452389b2 0x26ae0ad8a6e9303 0x1422497c61b125d) (w 0x13542df450989a2 0xdb61a3836c8b7f 0x142a0e9c15303a5 0x1344286450b89a2))) (q (q (w 0x170626a85c08a1b 0x9ca2dec4d50b79 0x5440c0427382aa 0x154e26985528303) (w 0x1032208c34b0821 0xd2c207440d8696 0x7460a981d0881f 0xdaa0c1c1510305)) (q (w 0x55c261436b868e 0x13060ab84c08987 0x298a262c1570989 0x20c5644a098c3a) (w 0x25b6310896c9437 0x12a24bfc32912fd 0x57c51d44a98c42 0x298e1a48afa9477)))) (q (q (q (w 0x2c424f9c62513e5 0x59c4f34a6f8696 0x24ae30e892a82cf 0x25ea4c1c4571305) (w 0x18cc000497b8c3e 0x18d631a80008c67 0x2315c62b0001 0x18bc000462d8c5a)) (q (w 0x18be33481628003 0x58a334c66b02c5 0x19bc0b1466b8cda 0x58e33881628cdb) (w 0xd3a199c6a70665 0x1afc1a7466f8d76 0xeee36583ba869f 0x1842212c6dd0849))) (q (q (w 0x1d8c21246118f06 0x19363a1864c884b 0x1942332c7070cc9 0x1adc32e46518d6e) (w 0x199e35b86668cbb 0x1b12338c7670e15 0x1d9c32946a78ece 0x19d63b386748ca7)) (q (w 0x18aa33ec7670cf9 0x1da4334462b8ed2 0x19be3b4866e8cd3 0x19aa316c75b0c59) (w 0x1d6c35e466b8eb6 0x1aee39c870c8d6f 0x19b2000c7390001 0x1ce41a7466d8e72)))))) (q (q (q (q (q (w 0x191637d8644869f 0x1b6a32cc6fb0cb1 0x1bec31946bd8df6 0x1afe37d8b788c67) (w 0x1922321c6a90c85 0x1aa433046498d52 0x19ee354867a8cc3 0x18d2352c6a90d49)) (q (w 0x56400746358d52 0x57e0af800e82b3 0x3a0a7c14f001d 0x574007415b82b6) (w 0x1aa6400800e82bb 0x3a362c80f001d 0x207c00746cb902a 0x1b7640d800e8db7))) (q (q (w 0x3a37dc7d1001d 0x205c00747079046 0x3e3c4800e8e17 0x5ba003c00702dd) (w 0x340b7400b8016 0x5be1a684c2801b 0x1312260c34d0981 0x133c0b7434d869a)) (q (w 0x130626784c082df 0x13321a6c4cf0699 0x18744bc44c389ae 0x13360298a3a898b) (w 0x1cf2386c6171669 0x1bbc3674739873a 0x1d0e011819a8e7b 0x5723adc0bb0b49)))) (q (q (q (w 0x104a3b1c00b000e 0xcfa3adc5a30eb6 0xb5c5814767860a 0x1e0e1ce8af68ed3) (w 0x26da3c4c3c90b11 0x140c4db47d186f6 0x24c435545018a02 0x20064e883da8a07)) (q (w 0x2ba2407c03f14dd 0x10ac2d548158852 0x3dc0e848178b4a 0x1afc404867f0c4e) (w 0xda41b081f50772 0x14bc23c847f0082 0x1bd41eb83d50a52 0x1dfc4b489a71512))) (q (q (w 0xe743f8882f106e 0x206e10985688cff 0x40417c481f8c12 0x25e618886369047) (w 0x1ae24f3c5c516d9 0x57a51dc36906c2 0x15d253dc0dd01b6 0xffc2dd495392a6)) (q (w 0x2ade2818342953b 0x168a314c6290681 0x16e41eb4ac78b5a 0x340038a2a9593) (w 0xffc2d34ad18016 0xad257ac26315d3 0x18a257dc27b01b6 0x160c2c5853d046a))))) (q (q (q (q (w 0xffc22346298a1e 0x165452286d09623 0x2cd639e84789657 0xcfa5a3c35f07a9) (w 0x2cfc2fd4b4b8d6a 0xd7c063844a96af 0xbdc083828096b3 0xe743204b5b85f6)) (q (w 0x1bd438d4b718a7e 0xe741b384e308f2 0x2de6281833e96ef 0x2df606e80db1455) (w 0x111a5bfc31b0c11 0x9c0ac4b8181a2 0x25ae131896a9707 0x2e161eb803f08fd))) (q (q (w 0x124418987710bb5 0xd8453147718b5e 0x16525c4c369170f 0x1afc3904b8b8b5a) (w 0x2e3e2aa89c2971b 0x1d7419f87410bb5 0x2e4637489cd0d6a 0x2e4e334871f0a11)) (q (w 0x110c2948a890dc9 0x101c1ce8367097e 0x2e5e0658a62972b 0x15d25ccc2ff0bf5) (w 0x101c4194b9b8a7e 0x172440f8604973b 0x2e7e2878b6a903f 0x17a25d0c5590b09)))) (q (q (q (w 0x2e8e2fd82bb0b5a 0x15ea5d2c3071449 0x1a3a31dc3430c76 0x11e2347c5ad0b5e) (w 0x17343024b1d963a 0x1824044881a974f 0xd742e384810e2e 0xf9c42089591072)) (q (w 0x104537481b907e 0x14bc48583d706d2 0x1fc441b839d0cfe 0x1b54518872707ce) (w 0x131c3b7467f92d2 0x1c3c0b7867f107a 0x12cc28284830d7e 0x25a448b89a10bae))) (q (q (w 0x20bc41b88331372 0x20c41f388411086 0x20fc421870509be 0x20c441a881b0756) (w 0x25c03683d68e0b 0x20b411a8aa5073a 0x156c1e38579107a 0x12cc38b853d0796)) (q (w 0x24c436a89a10e76 0x2ea641f83e712d2 0x2ea25d5c3bf0a69 0x20c440d87050b5a) (w 0x2c044cf4705906a 0x16142c1823507ee 0x14c4415882d1037 0x20d4240860b05fe))))))))) (q (q (q (q (q (q (q (q (w 0xf742c14b018ac2 0x1ad42b08b010966 0x2c064b489a10c22 0x1afc0b783650885) (w 0x168c0b1867107fe 0x72425e82cf0c5e 0x20ac2968529105a 0x121438b89e90a7a)) (q (w 0x21043f8882f106e 0x132426f85088393 0xffc33785a30e3e 0x12cc23c837d07be) (w 0xd7420a85c70392 0x175c27c81ad1602 0x245c37787271342 0x28c44b489371396))) (q (q (w 0x20e441e839d1372 0x20d4418882f106e 0x14da0e4c56f1082 0x1674298831d03d2) (w 0x122438b860b0fa6 0xe6457b4b018902 0x2ad41ee86cc9753 0x12f4263859d1076)) (q (w 0xa7404488431072 0xe945808ba88d9b 0xffc36689c30a6a 0x210c0e48089053a) (w 0x20cc42088351062 0x110c07b8a3a8393 0x168c13183ff05da 0xd740e784bd102e)))) (q (q (q (w 0x20ac17f852d0a52 0x27a4304853d0ac2 0x120424284230e2e 0x1fc441788371072) (w 0x154a0e7c39d0b5a 0x14bc1d2c52903ea 0x1adc25e87331477 0x10041f183df0b46)) (q (w 0x73c23c84b307fe 0x272c37787271342 0x26e451889690c7e 0x20bc41b839d0c22) (w 0x73e2d6856f108a 0x1b345428bab1385 0x16b40e7883d0112 0x20d441888330392))) (q (q (w 0x24fa0e4c841108a 0xfdc359878b1342 0x2b42366c5831036 0xf74366481b9072) (w 0x20b440d85130b06 0xbfc298831d1056 0x1f4c24085610c16 0x1b7c207493f8912)) (q (w 0x21140e48704881f 0x1204298860a8393 0x98c15a8a768dbf 0x1a3c49b85990576) (w 0x272c22380c7148a 0x18d2382c8331372 0x11fc0228ab58142 0x18d2568c39d0a5a))))) (q (q (q (q (w 0x166c0518a63170a 0x1c1429e8ad10982 0x120c35f86c30e1e 0xd841b48481090a) (w 0x110c22384b306ce 0x1bbc39386d51342 0x28c44b489cb148a 0x20dc41f83e71372)) (q (w 0x101c41887f1105e 0x2b4436147059066 0x11e41b08369090a 0x1bbc3938443088e) (w 0xe744dc8a311396 0x15541ae883d082a 0x20dc41c853d0ac2 0x24da580c7f1105e))) (q (q (w 0x1204347882d160a 0x20c442184071602 0x11e41e684b28d1f 0x272c37789a10886) (w 0xf364dc8a3112d2 0x20cc20387050d1e 0xdb2347c8431062 0xf5c485836d8032)) (q (w 0x7c4177470587ce 0x18240b1882b05fe 0x20dc2d685b313d2 0x16520f8c4810fe2) (w 0x11d426081f108e2 0x1b1c3878705073a 0x141c282866f0d7e 0x20dc2ba857909f6)))) (q (q (q (w 0xf9c2418485105e 0x26e452286110c7e 0x24c439d89690daa 0x11d61f3895883e3) (w 0x24dc2eb81ad0a11 0x26e448b84bf0b22 0x1adc38f87331476 0xe743c184050cde)) (q (w 0x21124f4ca310e4e 0x101c1e6468f8d1e 0x20d434781c89477 0x1b0419f882c8393) (w 0x1204421860b05fe 0xf5425f836c8d1f 0x20f41ce852907ae 0x14f40f8883f0aaa))) (q (q (w 0x1ad439386d50d1e 0x210c3088a3112d2 0x12b4255866f0d8e 0x11844178837090a) (w 0x7c6421845d08aa 0xfc00c86350d91 0x242c1eb87050816 0x1a3e1f3847908fa)) (q (w 0x1b0624f84a106b9 0xe6423c46c98c16 0xffc582c5351603 0x15d25c2c29d098e) (w 0x14a4382890b09c2 0x24c439386d50e76 0x722270ca3112d2 0x1cda0e4c8431676)))))) (q (q (q (q (q (w 0xe745964ba98c6e 0x2eb65ce87829757 0x162412c82571035 0x12cc1ee83e90f16) (w 0x2b6a5d7c9691342 0x16ec2944adb885e 0x16ee1ce8a310e4e 0xdb2583cb0708fd)) (q (w 0x19bc1eb83d50d8e 0x27a25d8c4610956 0x27a625983e307be 0x17625d9c147067d) (w 0x2ed6283857b034e 0x165c2ec84fb0981 0x2ed40b182870516 0x15342a586bf0e1e))) (q (q (w 0x118422e85f70bf6 0x291448b89db1472 0x26e4518877f08ea 0x17da2a6c3e70b5e) (w 0x121c2d7854d0a7e 0x11d22a6ca3113b6 0x2ec25dac8431676 0x165449b840708e2)) (q (w 0x58c26085b3059e 0x141412286bf0e1e 0x15d42bc84fb0a0e 0x29144b486d507ce) (w 0x12143bf8a391372 0x15340e44bb18906 0x20dc41787f11086 0x4e459d84ba976f)))) (q (q (q (w 0x15340f888449677 0x210c41b882f0fe2 0x2ec441641f1976a 0xd4c2c78ba70a7a) (w 0x25a44d08b3b176e 0x21145da848107ce 0x20bc3f888430a9a 0x6840b1454d906e)) (q (w 0x13942bd85b31763 0x150c27d84bf125e 0x2ac41f384e10e0a 0x1dfc51c89b9122e) (w 0x11fc01f8ab489c3 0x642708407088e 0x15341ce890b07ae 0x1afc36186c703e2))) (q (q (w 0x2ed424284830cde 0x268459d8bb706e6 0x25a436a86e70dea 0x1fc4417883707ce) (w 0x15545d741f19086 0x13e434944e1908a 0x16bc2eb85f70a87 0x276c4dc891709c2)) (q (w 0x268425983dd1462 0x151c0b144e192d2 0x17dc2fd828b035a 0x16bc57886bf0bae) (w 0x20f43c189e9080a 0x12cc1f183df09c2 0x268448b89db147a 0x20dc4b489b91462))))) (q (q (q (q (w 0x20fc42187f1105e 0x12f42cb440583e2 0x153658a882c89c3 0x14f42aa8ad11079) (w 0x2e9a382c7f1105e 0x15343d749e986a6 0x72409c84bb07ba 0xd84361870513d2)) (q (w 0x101c223844306d2 0x1ad448b87271066 0x28c437386f51342 0x20dc4b486111372) (w 0x1204421858f105e 0x121c4228483090a 0x28f40f8883f080a 0x7c61a889c28393))) (q (q (w 0x160a202c39d1079 0x16122a6c38b070e 0xf52382c589071e 0x2e121b6c3d706da) (w 0x1d920f8c4c703e2 0xfc1ed4765898e 0x6c531862708fa 0x1c3c1a6844909d2)) (q (w 0x12cc1ef86bf1012 0x2ac437786d51342 0x26e451889691396 0xd9c1e684010812) (w 0x1d9455ac83b13d3 0x1554044835306e6 0x20bc41b88390a4e 0x20fc0e488410fe2)))) (q (q (q (w 0x20cc1e683ff176a 0x541ed4765947a 0x29bc568c3690892 0x12cc02283e307be) (w 0x1b544d0847d0a5a 0x25a44e586ef0e4e 0x20f41ce89b91462 0x1fc441b853d0eca)) (q (w 0x1d9651e8833079a 0x270c4f484c71075 0x149c14e835106e6 0x21043f8882f106e) (w 0x5ba4f4c3cd07fe 0x2cee1ed852f06ce 0x2b44313803f008a 0xf7c35f88090e1e))) (q (q (w 0x268423e84b307c6 0x272c37787270daa 0xe744dc8a3112d2 0x10043b289e9107a) (w 0x20dc41983cd0812 0x28f40e487f1105e 0x27a6490883c8ecb 0x16fa5c2c4c70a69)) (q (w 0x13d25d3c5dd051e 0x2e9c2eb4baf831a 0x110c238890a974f 0x5bc33f89e8976b) (w 0x1afc38788411076 0x13e41b3882f106e 0xd841a78755174e 0x245c36a8bb506be))))))) (q (q (q (q (q (q (w 0x20dc4dc89691396 0x120c2438485105e 0xdcc0e7876e8cff 0x12f40b7870f0d7e) (w 0x155441e839d0a52 0x121441788370a7a 0x210424388450906 0x20cc33f883f1076)) (q (w 0x210c0e48765147a 0x28c439389b9122e 0x29dc2a68bae839f 0x206c49b835d0a26) (w 0x1c5c18e85ad0b8e 0x120441c81cf0c16 0x210449f84890fa6 0x20fc41d8487108a))) (q (q (w 0x1d9451e88330cfe 0x20f20e7c8430392 0x1c5e29e85550a5a 0x182c36f82ff1269) (w 0xf8c53780410e2e 0x11cc56883d507b6 0x1c9c36a844308e2 0x28c44b4863f1396)) (q (w 0x73c1b386111372 0x20dc419867f107e 0x121424088430fe2 0x7243b28487108a) (w 0xebc1ea41c9947a 0x5431a41cf8766 0x19fe1ec83d50086 0x110c22480a50821)))) (q (q (q (w 0x1c5e1f186be8823 0x9ca3b2c20b0b09 0x4f43d7476f8532 0x1adc37c849c926b) (w 0x1be61ff85a2893b 0x15d42bd83b903f5 0x2b1a49fc4fb03f7 0x72441a49e987fe)) (q (w 0x17ec4cb84b68393 0x29de5a58708947b 0x13ba49ac9350fa5 0x12da1c5c4f70716) (w 0xefc4e14ac796c6 0xbf25a5c4c7170a 0xe4c4c64b638502 0xd9c2214bb7871a))) (q (q (w 0x2eee1ff84429773 0x24da5dec1dd05f5 0x14442654bbf8b5a 0x2f062aa898d1386) (w 0x206a5e1c2790565 0x1d0419f4bc58632 0x6a42854741926e 0x2f2657684ba978f)) (q (w 0x20fa5e5c2bb067d 0x16b42f34b399672 0x276c19f85fb0576 0x12e438486ff0d6a) (w 0x18a6287862907ba 0x142a5e6c3e70a9d 0x25442bc450b971a 0x13b40178198979f))))) (q (q (q (q (w 0xa0c15c4bd189de 0x2f5606e819717a7 0xaec5ebc44d0bd1 0xd0a5ecc33f15e6) (w 0x14641ae4bdb8576 0x13b41c48b6a97bb 0x2f6e35a8bda97bf 0x243e21783c5121d)) (q (w 0x2b061a985191581 0x17b410581b91035 0x1554287860b0b0a 0x8d41a1882c97c3) (w 0xcfa5f1c2bb0e0a 0x6a42854be5860e 0x2fa620c86c297cf 0x2fae2ae83190c15))) (q (q (w 0x2fb64dc8a450b29 0x28ea5f7c4f909d9 0x2114243884115da 0x9dc15c4aed906a) (w 0xf9c33f844a97e3 0x2db4531883f06d2 0x16542cd85ad014e 0x101c3f884df0982)) (q (w 0xe6c35f870f0d86 0x20ca5f9c82f106e 0x10b440d4aed95da 0x2fde18e860a97eb) (w 0xe6458e4bf98aba 0x270c10184bd0a72 0x16b40dc83c51036 0x161424085ed131a)))) (q (q (q (w 0x15545f0850f16da 0x13045c54be1880e 0x1afc27c870f0bca 0x12b45da836103f6) (w 0x20dc24284831792 0x137c2f88527105e 0x2f8441f83e7080e 0x114c2278bf283f7)) (q (w 0x7ec51d847b08f2 0x1b5437386f5148a 0x25a44dc86fd0e76 0x20d40e484071262) (w 0x7ee57685271082 0x20ca5c5caeb1035 0x145c5b341fb83f6 0x16642d68b8a9793))) (q (q (w 0x114c361867f0146 0xd9c221844b0956 0x1fc44178837080e 0x17b25c5c483090a) (w 0x155428d85850372 0x2fe45c5883297c3 0x72424084890fa6 0x25a437386d515da)) (q (w 0x210441a89b9148a 0x26325c5c1fb1076 0xf9c273883f09f2 0x298c33f801b07ba) (w 0x113c050839b0d86 0x11ec23c844b08a6 0x20dc20383671476 0x1b9c36a87f1105e)))))) (q (q (q (q (q (w 0x26e455889690dea 0x2e2c4198841106a 0x7ee57681fb1076 0x2bb641e8bad1081) (w 0x7ec4228835090e 0x2eb618e881a9717 0x120424487d30c16 0x101c1bb868e97e7)) (q (w 0x14f45f9878308ea 0x20fc1f3890b0aea 0x20bc26f850f0a2e 0x2e2c1ce81c90fe2) (w 0x1b54498873b09f2 0x7ec41e89690dea 0x20ca347c841106a 0x20ec25f84e306ce))) (q (q (w 0x21044dc8ab10d1e 0x1a3e27c81fb107a 0x2f9a5fac56317e9 0x242c2bc857506f2) (w 0x14f45fa883f07ce 0x137c2e9882f106e 0x13b41ee8b4697cf 0x6cc2794b478b06)) (q (w 0x20fc485835f17e6 0x12142f68be7168e 0x2e7458344f38906 0x14a429e86df1056) (w 0x1c9c279883b097e 0x1cec36a86f5148a 0x24c44b489b91462 0x20f41ce84c31082)))) (q (q (q (w 0x7245c5883503f6 0x7ec57644f38d1e 0x20ca0fdc4f3106a 0x7ec22688411476) (w 0x28aa279c835090e 0x2fe43e9468f84ee 0x11f2576c4810912 0x1832583c4b7135e)) (q (w 0x122429e87d3175a 0xf9c23a85750902 0x145c498883f0e76 0x20d427c85df0a1e) (w 0x13cc42281fb089a 0x263441f4b478392 0x162a5c5c3dd07ce 0xb45724b9d87ba))) (q (q (w 0x63427a82b717cf 0x28ec576881b05b6 0x113442088351066 0x13cc4228b4703f6) (w 0x130c5ef4aed8392 0x2d1c0fd8aed17e7 0x2fd6077813695db 0x11fc09c806d018e)) (q (w 0x1bd425d83d7088e 0x25a437e86d50dce 0x1b344164bfb9262 0x1b7c17f835d1056) (w 0x2edc2aa860b15b6 0x1b36240844d1072 0xd845fec0d314c5 0x1b9c5da844706d2))))) (q (q (q (q (w 0x20fc4b48bfb0daa 0x101c51d84830d9a 0x1fc441b8b8b1066 0x7ec2268841106a) (w 0x20a45a384f3108a 0x7ec5a38bf315da 0x1b362038bb889e7 0x20ec4b486e71066)) (q (w 0x210441a844d09e6 0x77c36641fb83f6 0x13ce2638bde83bf 0xfa42c482570f15) (w 0x77417b482987ba 0x2d2c56e4a3b84f2 0x1632044c5150112 0x2eb43e94aed84ae))) (q (q (w 0x2d1e24084890c12 0x181a5a5c2130c11 0x2eb449a4b8b8a7a 0x2fce4d0872c975b) (w 0xd445fdc35708d5 0x30064d084ba97ff 0x203a601c27905f1 0x2c641ed83e307be)) (q (w 0xd9c1ce84b315a2 0x1bf436a86e70dea 0x24c44b4883b107a 0x20dc1c9850f053a) (w 0x20fc0fd81c90fe2 0x20cc1e683ff08ea 0x2ad2407c44d090e 0x149c14e84f306e6)))) (q (q (q (w 0x163c3f8882f106e 0x11341e683ff03f6 0xfc3878b3a956b 0xf7c53786bf008a) (w 0x12cc5688b1907c6 0x1b5437386f50e4e 0x24c44b48a310dfa 0x203c55a883d073a)) (q (w 0x121c41983cd0802 0x163c3f8882f106e 0x2e6a1e6c44d03f6 0x2eec2d1480f87ce) (w 0x2cee41d84c906ce 0xf3642283cd1069 0x1b9425e871909c5 0xd9c05d84430b4a))) (q (q (w 0x20ec1ff84270826 0x13e41c98089053a 0x22641985c3089a 0x2ad436a86e71769) (w 0x20ec1b3844d12d2 0x7241e6808909e6 0x20fa279c83303f6 0x2ad42798481150a)) (q (w 0xf340e485c30112 0x22641a883303f6 0x145c41f8b4708e9 0x7242e1844d0a1e) (w 0x16ea279c1fb079a 0xffc1ee883f0d26 0x11343c184b308ea 0x7ec1e681c90b86)))))))) (q (q (q (q (q (q (q (w 0x22441e89310dfa 0x27f419f45bb89e6 0x182417f87af105a 0x179c15d85bb0902) (w 0xf340e485c309e6 0x2cec49886ab03f6 0x11344b486e71066 0x7ec1e681c90b86)) (q (w 0x1a4a044c8350112 0x1dac25985f707ba 0x7c21e6c4870dfa 0x203c2ba883d0a7a) (w 0x20fc39d86f507ce 0x13e4287893112d2 0x7c624381fb0392 0x20f426486f90f05))) (q (q (w 0x12e419d882c89e7 0x2c122ddc3e70af6 0x167614e83ff0b3a 0x121c2ce8b3317c5) (w 0xe6c35f469383f6 0x110c23c8453089e 0xd342d1870f07fe 0x1be625e858f0a4e)) (q (w 0xf7c01f80170d71 0xf6c200840907c6 0xe743c187391632 0x25a437a86d5090e) (w 0x14642ce4ab586ce 0x16742dd883e8b3b 0x16b42fb85fb0a7a 0x139c55a883d0df2)))) (q (q (q (w 0x1bd4558836709c6 0x1bf439d876b0dce 0x24c44b489b91076 0x20bc41b84f903e2) (w 0x121c0e481fb0fe2 0x2242f281c883e3 0x17b43498b388b3b 0x14f435580890392)) (q (w 0x7c42ce85ad0bee 0x1bd424389310ed6 0x10ec59445bb92d2 0x17dc29e83cd0b06) (w 0x14fc41f84870ed6 0x16ec41e839d0f06 0x1b542ce85ad0bee 0x121c49889690ed6))) (q (q (w 0x20d4422883303e2 0xf36033809083e3 0x12e42ba8bad1715 0xf9c49886fd0e76) (w 0x170c2f284f915d6 0x7240f881fb0112 0x16ee2b186068b3b 0x167441f850f09e5)) (q (w 0x7ec04485c30bca 0x206a279c1c903e2 0x20d2349c5551052 0x24e425c869309e6) (w 0x2bac2ce883f1666 0x7ec04481f10b86 0x84c40d44f38392 0x13cc2408add0c12))))) (q (q (q (q (w 0x2240f885c315d6 0x18ca044c1c903f6 0x9e43bd41c98142 0x7ee0dd852083e3) (w 0x7a2279c55706b9 0x10ac1ae459d8412 0x166c14485c08857 0x1be626086938b2a)) (q (w 0x20a62ac82570b11 0xd7249cc4571701 0x2b9c2bc481f903e 0x110c00e836a956b) (w 0x12f43a4436b888e 0x24a649484b68e93 0x1292363c66f0d8d 0x92431b4b0586a6))) (q (q (w 0x1d5c2de4b29848a 0x31c58845bd8d7e 0xa4c20f85bc9623 0x2cce2e285a28b7b) (w 0x16f62fe85bd0bed 0xd7259cc5ad1731 0x2cee2aa8bb715b6 0x162a48ac9150e11)) (q (w 0x9f417e4b478372 0x2afe1df8abe9703 0x17725c5c35f0891 0x2244184945928a) (w 0x1a2e34582728113 0x169a5ccc1c50a5d 0x1d5a59cc2f91672 0x2b9c25d4b9b8d7e)))) (q (q (q (w 0x115425d4bad8aea 0x1cfe39f84ba976b 0x24ea5dbc6e70ea1 0x15cc1a14bbb87ba) (w 0x245c35584bb0bba 0x25a44dc89311342 0x2b9e573857a8ae7 0x111a5f1c3f50952)) (q (w 0x101c2214c05880e 0x11e4505844a980f 0x1a7e34f82ee9813 0x1792605c45b1085) (w 0x1ce2606c605121e 0x1812607c39d166a 0x1b54396457d8afa 0x22637680889823))) (q (q (w 0x1bb624d8775096d 0x12a23bac4310b9d 0xa0a55ac3f5156a 0x304e15982b701b6) (w 0x247a51ec49b1479 0xf0c034491f89f6 0x305607a847a8787 0x1ec260bc4571065)) (q (w 0x168c42e4c1988ae 0x306e1ff84bd0b22 0x1224430831b0fa9 0x245425d4c1d890e) (w 0x78417d4c1f85ae 0xedc210828c9843 0x44c08881a703f2 0xa3607e87f6834f)))))) (q (q (q (q (q (w 0x217a489c49b1225 0x78c17e4c2385ae 0x309e09e87b0984b 0xa32614c4c70a75) (w 0x79c17e428d81fe 0x30b62328af29857 0xc3419f828f0bf5 0x8dc11d862e985f)) (q (w 0x30ce1da85529863 0x30d618082cd067d 0x58a509c3f71425 0x1fda61bc2370476) (w 0x30e642a800d0016 0x2c6a61dc2d50c6d 0x1c61c4c3d8912 0x2fbe25e8bee9873))) (q (q (w 0x30fe21884270b45 0x214203fc07f0461 0x12f42764c41890e 0x311612a822e9887) (w 0x30fa623c1e305f5 0x93c1174c49898e 0x313621384129897 0x283660384071419)) (q (w 0x26ae11889ab0465 0x294a627c2550461 0x26bc23c4a53939a 0x200436649af896e) (w 0x282c221480186ce 0x41c3fb4c5188fe 0xf041d447f78212 0x11ba629c53b0a6e)))) (q (q (q (w 0x2e9a236c46d06a6 0x215461c446f9736 0x2e9e13e82f89737 0x30e618d8103023d) (w 0x2ae09080ab0249 0x26c0e083970041 0x315e0db819c98ab 0xbda62cc1890459)) (q (w 0x162262dc2fb016e 0x2406f4c5d8416 0x3186505847898bf 0x2bca631c6fd096d) (w 0x8440344c658c2e 0x2182633c11d023e 0x14f42954c698e1a 0x13a43a5859498d7))) (q (q (w 0x5a41278a2e8e97 0x31be1de83fc98db 0xbf2638c20b0649 0x271c1a14c73855e) (w 0x31d6059815c938f 0x2d8a63bc27f0b55 0x64c15b4b6383c2 0x56c0ac823298f3)) (q (w 0x271e16189c698f7 0x13b427b81b70331 0x31fe0a387bc98fb 0x14d2640c1cd0439) (w 0x13d22cec53b0b3a 0x5d452e4c838726 0x9b42cc4c8582fa 0x322651988e4990f))))) (q (q (q (q (w 0x1662645c44d0bc9 0x1a1c10e4c8d94ca 0x3246136829e991f 0x1c523f9c23f0fe5) (w 0x324e274852f0e4e 0x3256013802909ed 0x266a64bc5af0bed 0x317a64cc0dd01b6)) (q (w 0x116c4994c5f8006 0x326e10785689267 0xadc15980dd18e9 0x295652a85f8993b) (w 0x13ba64fc4c90b49 0xf745894ca18a1e 0x159e2b3860a9627 0x328e0e684bf0a55))) (q (q (w 0x232a279ca3709e5 0x2fc0884ca5897e 0x12fc2cb4ca781e2 0x32ae28c85829953) (w 0x30fc656c5c30eb5 0x157418c8606995f 0x179413f84d90ec6 0x168c05d8caf15d6)) (q (w 0x14ea657c5c30b4a 0x1d6a1e0c5370782 0x1c344504cb1987e 0x32d61b383d89967) (w 0x15ea65bc3e70f29 0x1a0c1114cb987d6 0x24944fc88489977 0x18841f38bac924b)))) (q (q (q (w 0x273e0bd89ce93f3 0x179a5d6c70d1105 0x156429b4cbd8372 0xbec02a83a8997f) (w 0xf0429b82130a76 0x9fc575876303ba 0x179426c85a50176 0xf5a658c5a31962)) (q (w 0x8fc43f4cc187ce 0x330e2ba857707ce 0x242a54bca970c21 0x14dc1cc853d179e) (w 0x2f3e1f386210a76 0x183c244878108f9 0x2c00386da8f03 0x1c3fd4cc591c2))) (q (q (w 0xf5a663c86f0016 0x564116473d8e7a 0x3326005800702b6 0x2c6a665c9a10ea1) (w 0x1345c14ccd88aa 0x1db25c1c22f045a 0x101c58d4ccf940a 0x334e0068cc699a3)) (q (w 0x2e0a66ac10905f5 0x346644cd798b6 0x335e66b82fa9993 0x82c0b34cd983aa) (w 0x181c21a85cc99b7 0x29542ec4cdd8c16 0x337e00687fe94ab 0x221c0ea81e1000e))))))) (q (q (q (q (q (q (w 0x1c0058cde99c3 0x205c2e84cdf910e 0x2143ff45d18b4a 0x162c1e3856a99c7) (w 0xfa43c04ce58b0a 0x20c6714ce7873a 0x75c042815a99c7 0x33a6127822d0462)) (q (w 0x1d2a675c4551101 0x176a3a5c367080e 0x4fc67349299252 0x41c08487fe99cf) (w 0xbf410282f899db 0x33b4197886299df 0x33c60c98197105a 0x6541968ced10c5))) (q (q (w 0x33c667889251092 0x183c1f4839d1679 0x25be4b78862967b 0x13dc15c827b0985) (w 0xcbc424882d19c6 0xe2c1b84cf3865a 0x22241b3888099eb 0x33e626384ee99ef)) (q (w 0x220467dc36710fd 0x6e40d9822c99fb 0x34061af84f699ff 0x3332681c5ab111d) (w 0x1bca666c60f080e 0x2cf44fd4d059282 0xc645ad4d0780da 0x169c21484129a13)))) (q (q (q (w 0x2a6c2e64d0b8c12 0x2d2e5a586049537 0x343611981d91355 0x31b2687c4891679) (w 0x157429b4c6d8ac6 0x1b8a689c1d91a23 0x11541b383e90292 0x3456193860f10d2)) (q (w 0x345e0ea8a8b05f5 0x346617e82a90465 0x346e0dc81b30455 0x22aa2e5ca9b0b95) (w 0x1fba54dc3e907ea 0x12ea3f7c4870912 0x32de30784a9196e 0x34763d9813d0fad))) (q (q (w 0x1ef268fc60f1879 0x25ba690c8d108ca 0xfa4371496f92ea 0xc9c66f4d238c1e) (w 0xcb44244cc7998e 0x1e32196c97110c6 0x349642c884d167a 0x348a693c4890fad)) (q (w 0x28141eb4d2986be 0x34b62aa85849a57 0x3a697c39d07a9 0x34c604280810106) (w 0x14ba699c22905f9 0x12241ce84b717e6 0x298c1eb4bf38c1e 0x222c19488589a6b))))) (q (q (q (q (w 0x34e625f8c929a6f 0x220c44984871679 0x338c194899c9a77 0x21424cec217010a) (w 0xcac40d4d3d8652 0x2cd41ed481b99be 0x34fe0ed82fa966b 0x1fbc3f0849b11a5)) (q (w 0x2a7e54f88ac8fdf 0x12da6a0c60f1251 0xcc44194b37966e 0x170c3034d43909e) (w 0x249e4938c049a8b 0x215a6a3c4bf10ad 0x183c5634d4986ce 0xe7c1cd8a6e958f))) (q (q (w 0x353609f8b3c9a97 0x1ed2687c13f1a1d 0x2c3a6a7c7b10652 0x13d40a2888919fa) (w 0x94c0dd87911536 0x31826a8c45704a2 0x354466f4c61880e 0x2c245634d519102)) (q (w 0x13d46a48b0e9aa7 0x94c0dd878d1536 0x213422b8b9b04a2 0x35441948147109e) (w 0x345c016802b0462 0x267409b80c701be 0x35266a789250c1e 0x78c6294d518202)))) (q (q (q (w 0x222419488569aab 0x337c1948b9a9aaf 0x101c25e8d029ab3 0x115c5638bf307fe) (w 0x340e440888310fe 0x2c2425e85ab10b9 0x115c5638bf307fe 0xca44278851109a)) (q (w 0x115c6a94d039a06 0x2b1a6a9c84f10ba 0x220c4478457080e 0x354e6a983291102) (w 0x356e3ea83290fb1 0x131c0b884e91aad 0x78c29d8233097a 0xe745318d3706c2))) (q (q (w 0x26b4488847d0732 0x102420086fd10ba 0x122458d84b71612 0x1fd4307884d08ae) (w 0x44424813b10a6 0x353c3fb884f10a2 0x2c1a3fbc92501de 0x4f422b8489073a)) (q (w 0x3bc6a7860f10fe 0x1fdc19488831102 0x115c2448b369abb 0x314c67e84bd027a) (w 0x78c4ae81951aae 0x220c3ff8d5d1a6e 0x356c3fb83291102 0x353c492860f133a)))))) (q (q (q (w 0x1fde6a481091aa2 0x2daa59bc5ad15d1 0x135c6a4c35509b2 0x357619488829aa3) (w 0x340c2448d5f90a2 0x353c6ad8d37027a 0xbf40f181c5018e 0x1fdc08381370166)) (q (w 0xca44304d03924a 0x265c59c4d619126 0x2a6c0a28d530972 0xca43c84b398c1e) (w 0x121c6ae4d638f1a 0x6242644c419882 0x354c12985ab0462 0xbf40f181451672))) (q (q (w 0x33f422b8b7a9673 0x16ac6a981471102 0x2646ab84c907ba 0x94411881b50312) (w 0x35846208b391ac6 0x78c681831b1ab2 0x2cc68b82f905fa 0x183c09b80c7016a)) (w 0x1fdc0838d4f124a 0x214460e8d248167 0x358c0a28d3b0652 0xb399a6e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(5,125355869667467),(6,125355869667475),(7,657604719695413264),(16,62871522110316105037914252),(27,954875282531164297),(63,792729752825897095),(68,11677450286),(73,129758144053323),(85,8117414157133615882380),(89,842273196614991935),(134,1121523865060974759),(167,80273610948643),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,56826413437437686706446470),(183,194621209362531),(192,10846928735012546469894),(193,10847144912192706764806),(199,2892087),(204,819750800968704134),(205,1035923583082487942),(206,1035927981128999046),(210,7302553858654636807934968194465862),(211,212523165492200682788326650029407069528578917757329434),(228,122406174359336165880971270),(231,1504253408134668358),(232,10994520702001000833034),(233,10994736881380184383498),(239,316947410474810426097557692478),(244,837765199746654346),(245,1053937981860438154),(246,1053944578930204810),(248,73450729886136926427529384),(253,1080992019110232241),(288,95667176218673),(302,131953275027600),(303,12416630961),(313,11289668611578937106450),(314,2312442300355490579888528234397714),(319,102266796662930),(320,133053122240658),(321,133053390676114),(326,819741454247182390),(333,38689426653311919024750614),(334,8966176081197418266670),(376,4722645738485490991130),(406,12483739711),(409,14905257476571978448942),(422,194621209395299),(423,14794739153262386675778),(437,846849518089030855946956030024),(438,827042477460455760500823244872),(453,127008761258150),(466,7383693401798483610300883088785451),(477,126941195970631135958482956),(480,129207784546474),(481,914325292021031050),(486,53199119357155448965939336),(514,8633859902864313901102),(518,12470404365078758055954),(519,2312442308819152052944432278290450),(520,846853145309220565352855535686),(530,127243722573444371188432916),(533,1103507267192979656),(534,1121523315976634537),(566,2031833),(567,4192714342501109059612010883309064809450373186),(570,4722875440210979184702),(590,2515266406971510306941989988876316),(595,16913244316),(596,1585329197147226129),(608,194620672491619),(609,16242262243),(610,193524852006992),(612,15705358563),(613,16242229475),(614,8929287106547042967691),(624,1666456664482406450),(633,72846525446943617425506480),(640,20106703344301110340738612848971055138),(641,21542993982),(644,13282160193960348811304),(645,2434149150677748508063339809095720),(646,13282196226605859799080),(656,1080992019110232232),(657,1117020816129196200),(658,1117024664621220008),(664,6973711528656282279982),(673,132505110683753),(678,132506990485703),(679,576511335207518240),(680,995365891762274336),(681,13429788193594314162220),(687,129758143275051),(691,1139531665762648237),(692,1080994218401956012),(693,1135037413930401964),(694,1135039063399170220),(697,316949224232461206070567043104),(702,9335151512112900833489),(704,1860035030454681622),(718,8670987639222433071242),(732,22482518078),(733,1139544862318100653),(734,4237315833064303522959802078134545244209348674),(735,13724936101522781667380),(736,13724936103172250435636),(741,1117027414004564156),(742,136355885498580),(743,138554908754132),(744,1135043461848514738),(761,2941263),(776,28992077886),(787,14351864145614343323654),(788,41377110001486974984876906507166777376),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,11544100950),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,15532437764030356406310),(797,2596428235151315392007591835336736),(798,2810167),(799,3547451),(800,316950432973831408656149200956),(801,3350793),(802,3318029),(804,3350799),(806,3481873),(807,3514641),(808,3547409),(809,3186967),(812,3318039),(814,3547417),(816,3350811),(818,3514653),(819,3547421),(820,14499591230488700059682),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,3187043),(825,846779546028261515),(826,3186983),(828,487301465229079083184048208329127470645254),(829,3350823),(830,3186987),(831,8296332496021207130562548075782162),(832,2596309380213084943215205860769806),(833,20335034430),(835,3547439),(836,3186995),(837,14757656497436332810258),(839,56524034381554891686461486),(841,921139219441970303187357958226),(844,3547447),(845,3383611),(846,4722645739035850850330),(847,12802319643320634392602),(848,114852675792889122835365948),(850,3350845),(851,3187015),(852,80273610948675),(858,3547457),(859,14647165200672710262850),(860,2028448957264014187361744988487686),(861,3285347),(862,3318099),(863,14942313105852063088706),(864,1139536064882999453),(865,15052993570294320398402),(866,80273610948709),(867,12064621030353373036610),(868,9335115476166841434269),(869,1035908187906162790),(870,103367400792108542938767439),(873,4722780864068645797914),(874,3514703),(876,3187027),(877,1089951383434608754),(878,1080944184179867760),(879,76473265796096880280297518),(881,38688873214956512068501518),(883,3514711),(886,38690238400123703272931357),(887,3416411),(890,3514715),(892,61816607172050968150277726847409750098),(893,702641815480746012),(898,132506990485680),(899,1116972981198831736),(901,1053922586415644778),(902,562999987106463776),(905,2941281),(907,122407428963142850071593026),(908,3481959),(914,1860046026913169450),(915,3416427),(917,32342381650910976496189482),(920,132506990280809),(924,100949254004974105169363023),(926,1562793056464879630),(927,38690090862208708587946016),(928,53174251825758666165072948498203607072),(929,1035923583082487945),(932,1860111448459337810),(933,287236849531992826346637746214),(934,3039595),(941,134156727894228),(943,12322934004626561294410),(944,1085497266327126161),(945,1026919132875260050),(946,1085497268139172013),(947,792320313167227029267520159773),(948,792319408538911166997647826969),(950,1504311682318065678),(951,92484965279565451658190866),(952,2596457950851484363689407642271773),(954,138554908754137),(955,38689020824938449124016198),(956,1121528814205984976),(957,8486331036855090659496),(958,1094473127419191359),(959,28455206974),(960,27506014208585616442236954),(961,38689574245281106435366974),(964,1085489020191482032),(982,80273610948632),(1000,16617155289764583561958767352223170594),(1015,16912711773),(1017,6490688019973144353109767635599385),(1019,842273196615024703),(1021,837749804301860922),(1023,80273610948672),(1024,284757342233196325944452268046),(1026,80273610948686),(1028,14315123807345938333762),(1030,80273610948698),(1031,111225898334040836727963727),(1032,125903880405126),(1034,133605831188693),(1035,133605831123122),(1037,95669055717439),(1039,626472924366164552817562976456),(1041,103366643826845),(1043,138550009200764),(1044,1085496716772614289),(1156,13429788191944845393964),(1157,1504264403250921542),(1158,12323542065895017365574),(1159,125359158403281),(1160,3383655),(1161,316950432235840032573164355613),(1162,106692426240241958711066656),(1163,3449209),(1164,3088705),(1165,2596448045819606860651415803920416),(1166,3088753),(1167,316949224343254281395974570032),(1168,1094503917638443206),(1169,3383599),(1170,12215238719),(1171,316947410068982056475947171862),(1172,38690090862202111517982752),(1173,36574175471417936736157721),(1174,38690090862199911957856288),(1175,13872496542763753201752),(1176,27717009470),(1177,113643749955257344492838937),(1178,95667980976161),(1179,4722911482202137542712),(1180,1540278906819895321),(1181,576509136184262688),(1182,13423141001),(1183,33615965075103633936962293803352315611877976113218),(1184,1914086473058533414),(1185,100617260703894),(1186,4722911475605067776056),(1187,38690090862213657396969534),(1188,15200693644017212915768),(1189,8120901718),(1190,4722645739035850784794),(1191,1026940026280878283),(1192,3023183),(1193,4722875449008145956926),(1194,4722875446807511941168),(1195,12655042961845294661688),(1196,576511335744536638),(1197,2515288693821595256373964144181282),(1198,1058448728514674830),(1199,91277699689437103546294314),(1200,1094478076094898346),(1201,792320314938127972791786790944),(1202,131951865233501),(1203,1116993324848578710),(1204,28723642430),(1205,101167351095319),(1206,1585329197147168785),(1207,12483674175),(1208,102266795728959),(1209,91277847263391892245962766),(1210,102266258858047),(1211,991321),(1212,1012672734756945604285477224482),(1213,1020099166546521173416250572832),(1214,1094477525801844870),(1215,11437526296992653131814),(1216,134704738697353),(1217,38688836321463416511717401),(1218,8707921645472109117579),(1219,1085496714558021771),(1220,139104596893867),(1221,2596309380213084992759750101123104),(1222,1139543212648366288),(1223,1044962122311065775),(1224,68308736531263476317208622),(1225,1139547611231568050),(1226,851266649557827642),(1227,3121505),(1228,1139513522008596634),(1229,80273610948694),(1230,819751349247926335),(1231,96718788228420168709439520),(1232,3514721),(1233,2892097),(1234,1445725855304777760),(1235,3481935),(1236,3449143),(1237,8633913992245169733770),(1238,3383643),(1239,38689020838453646253965344),(1240,3416379),(1241,3121499),(1242,1134987379708313724),(1243,2028448957264014187371642338213922),(1244,28186771518),(1245,1040432131049119914),(1246,3481903),(1247,2596309380213084943215205592334350),(1248,3383607),(1249,129758144512204),(1250,11843088949288446083094),(1251,2596309380212900475769520291782678),(1252,16980418780),(1253,3449175),(1254,3383639),(1255,38689426536200734446575630),(1256,2810191),(1257,136351656362041),(1258,1040432131183337622),(1259,136351656386614),(1260,2892119),(1261,3416445),(1262,1121515066820493479),(1263,1121530459983323305),(1264,2810177),(1265,16980418748),(1266,8966176068551893532811),(1267,9187573055923462799573),(1268,133605830336595),(1269,1139547611231617208),(1270,133606032556210),(1271,16309330098),(1272,103366643826827),(1273,27808540770861508565794848),(1274,78624410157102),(1275,102814740168794),(1276,4169450606598625550368),(1277,12214452287),(1278,95660598894617),(1279,1062978718233223343),(1280,1139547611231699122),(1281,1094504467595583658),(1282,3383631),(1283,2892111),(1284,1693419988129865753),(1285,2842967),(1286,34760011924706101771681818),(1287,1139547611231748312),(1288,1121524407836917846),(1289,1139543210634641553),(1290,2031745),(1291,2941271),(1292,31435871735624143372337174),(1293,129204361674891),(1294,1044962120432017583),(1295,1040432130981970062),(1296,1089997560506671187),(1297,1134992872366907451),(1298,4722659250934311682080),(1299,9297942725251046023214),(1300,13208413754460270542886),(1301,783706608773414958),(1302,842269899086741643),(1303,74962293209726508034556072),(1304,27918336062),(1305,16711983288),(1306,842274297670189203),(1307,132505715417264),(1308,3481969),(1309,8966176069101918019757),(1310,38690238436152500291895325),(1311,129206173802669),(1312,3383659),(1313,792320313167227027617648738321),(1314,3449203),(1315,6494024117452704669832),(1316,3383667),(1317,614091105974093065720966881456),(1318,132506721845357),(1319,833263249520951440),(1320,1035927975893524519),(1321,12655042961844489355320),(1322,316950433453554850310979551288),(1323,5771894817),(1324,8633918497494601515146),(1325,16616688732438838669006218255830958086),(1326,2028404384168011861222355525255174),(1327,13873000952519625441336),(1328,113643749955256794804297784),(1329,2028466290842674116885172300431366),(1330,3416435),(1331,91277847263391892178780174),(1332,34760417784597621097512998),(1333,47283362537527),(1334,3121521),(1335,2028466291749516060052333485178886),(1336,792320313942003792811739504672),(1337,136343804387383),(1338,9150422825756194070571),(1339,106692426240241958979567648),(1340,13208332681418425950255),(1341,124806851911818),(1342,129207784136843),(1343,129207784038539),(1344,792320315233275877971072516128),(1345,1139543212648317098),(1346,1139544862318485724),(1347,139100838338653),(1348,3481963),(1349,103915594293390),(1350,96218677321870),(1351,94904919870141509616984090),(1352,13355929156954310008879),(1353,2974007),(1354,139102986403949),(1355,4722645739035850850346),(1356,1085497268072218825),(1357,16106790929),(1358,134156726853715),(1359,1135040155125456974),(1360,1139547609688088764),(1361,1044949474571321408),(1362,1080959577744744497),(1363,1080943079768596527),(1364,114852675792884724251983932),(1365,13208413754460270772294),(1366,1116927895785627673),(1367,111225898334040836727767088),(1368,3449191),(1369,8560262096448073392192),(1370,38689795678265933438386193),(1371,4722659250934043246624),(1372,103916332523676),(1373,16644513965),(1374,1062960574143217728),(1375,1026942225236975816),(1376,76171514204273961640591561),(1377,113643749955257344492765209),(1378,930969599781064652067789275161),(1379,27808540869951695685419030),(1380,4722726814275510714382),(1381,1914089222441615402),(1382,69519986937908557633470598),(1383,8486326530506415587462),(1384,103375480398456633684475911),(1385,9298280542513307254996),(1386,1094477526070509718),(1387,1094477526070542490),(1388,139104060407869),(1389,139104060383445),(1390,1139547611231781084),(1391,1035875196986581031),(1392,85767678812187),(1393,2064513),(1394,14564253830),(1395,13023977838920633810992),(1396,134156727500883),(1397,136905573990569),(1398,8892393620597372199057),(1399,1094498968359362743),(1400,38690238458685343715016760),(1401,576511335744389152),(1402,134156726722611),(1403,4722780864068645896254),(1404,562999986703908926),(1405,133603012305043),(1406,127007620407462),(1407,1139544860908822701),(1408,1558357077675171922),(1409,96718677547956825762299933),(1410,121509726724252),(1411,38689020838453645716750362),(1412,100063276326966),(1413,1508776250088030288),(1414,1121528813870252208),(1415,38688873246482259215908886),(1416,1540347081171599447),(1417,132502963167313),(1418,511837853857498581910317588311912999026713),(1419,32342381650910976496230442),(1420,1558314196654440474),(1421,38689020838453646253621274),(1422,35063091961364546388115530),(1423,1099011914909311159),(1424,13577380161132188983369),(1425,4722929481205739159581),(1426,8966176068551625236614),(1427,824256049930616982),(1428,123616834470152191827386402),(1429,1508769654561849426),(1430,38688873214956512337248288),(1431,1044962122311065769),(1432,1121523315976364201),(1433,1121529913046376658),(1434,27808651527896491276943374),(1435,133602609111123),(1436,41875428419069963334553258492973752334),(1437,9335137998015148269772),(1438,264946977058585755721895387150),(1439,25569525822),(1440,1085494518957400233),(1441,12987084337027641581600),(1442,4722929496601989447742),(1443,1085495067505270953),(1444,102266258841646),(1445,139104597278893),(1446,856755455849084218238610710554),(1447,4722645736836559159318),(1448,38690090731581227435180057),(1449,4722780862418237505561),(1450,1855553421395558480),(1451,4722929496600915460156),(1452,1540340484101824594),(1453,1089974476467519658),(1454,15975159621249294188566),(1455,95791385763420436887082490356234549334797336139284514),(1456,136901546549337),(1457,73146911988719982226849931),(1458,109413756493959),(1459,1121523865061089449),(1460,1044962122311205063),(1461,127558852821192),(1462,1121530463808970968),(1463,8855486620552901755047),(1464,2596457948433337581060219975884860),(1465,1121523864792793272),(1466,14020628948305098539068),(1467,2170475350252355925755882562535503),(1468,4722659250934311747616),(1469,38689020824942297481789462),(1470,824254399454986286),(1471,1139544860908806301),(1472,1094477525197996179),(1473,792729753094414482),(1474,1094504467595583690),(1475,16617195862012337906097615151594356742),(1476,2028466291749552967052931537059858),(1477,1540340479873966102),(1478,13318999627365622546498),(1479,1139543212648317132),(1480,56995782313640299299671393796509597728),(1481,2271889873848535090615370251567138),(1482,284758853980834210783664201807),(1483,136128068501605072126751667825461067702278),(1484,1630397080533745738),(1485,100067102228534),(1486,132506721845329),(1487,1121528813870399688),(1488,1085496718383251629),(1489,940909693458729988909940834361),(1490,38690238206454625577861152),(1491,1094478076094660755),(1492,13466573562360965169186),(1493,316944992180435823872713474080),(1494,562998336228409376),(1495,1044962120432017577),(1496,122105197364106410166902818),(1497,96718788228421268288241689),(1498,12987084355170120368160),(1499,3039575),(1500,12618036865563303231567),(1501,941322696770699296),(1502,1058449279075852442),(1503,9039481123396343283768),(1504,76473487400253687496016073),(1505,1094477526137757862),(1506,9334903784442621657134),(1507,13282196222757367775281),(1508,1121523315305275561),(1509,96720891440974097103159328),(1510,4722875440210375065632),(1511,71032730596354845093445680),(1512,8560329705972183711912),(1513,8929061901822569136274),(1514,8929264565456209068167),(1515,136905573728345),(1516,6490987641057296432382173484908576),(1517,130873045845087371288510496),(1518,9187564044325960188108),(1519,127558852821209),(1520,9335174030111171870889),(1521,38689795660251534928904209),(1522,792320315380849830561017430048),(1523,14564253847),(1524,123314123368387317909225538),(1525,1139539913106481325),(1526,4722888963654916128830),(1527,127006881423459),(1528,842273746773524627),(1529,2170460491344738048905030718980125),(1530,87970997714971),(1531,1139540462862180509),(1532,1139539913106366621),(1533,14564303048),(1534,136128068501605072126751667837006543773702),(1535,1777869),(1536,1932114614792355872),(1537,1094478076094898330),(1538,12618090910408166268950),(1539,12618090910408166268998),(1540,27808651550416138681237526),(1541,9150368735829206351897),(1542,76473745668182069678473425),(1543,264950301641537240492568870991),(1544,2974031),(1545,1089973376754573478),(1546,12765561280206010277917),(1547,95663484682265),(1548,100061531529270),(1549,9002830827430517301302),(1550,6973711533054328791094),(1551,2596448037356240679633472985497625),(1552,846779546028163211),(1553,9150404751430072582169),(1554,1058448728716075162),(1555,100059182276637),(1556,1094503917571096746),(1557,1058448728715903115),(1558,4722911469006252933145),(1559,7708107969703015732529355913863200),(1560,117269494144196338226946082),(1561,13429788193594314203180),(1562,792320313167227029267318833177),(1563,122105197422654854925770786),(1564,76472675500278829288685715),(1565,1012671525831125987457279295522),(1566,38688983931451398062055450),(1567,133605831155925),(1569,127558852591715),(1570,1085463728873414798),(1571,1058449279075868826),(1572,1094503917571219669),(1573,1085463729074946190),(1574,14564352146),(1575,1085463728604979342),(1576,27506309415048039130251290),(1577,129207784259722),(1578,8597119583838905966732),(1579,1049465169229701254),(1580,1040428282691272873),(1581,103366643761299),(1582,1085497266528559277),(1583,12215050379),(1584,12654984399105542512714),(1585,1855553421395558432),(1586,563000536862277664),(1587,544755278406032920444406988938),(1588,76169041660440417046806560),(1589,1630433364417462314),(1590,76473708761179824573505709),(1591,114912589840528),(1592,138551150125212),(1593,6899906535768877908119),(1594,98416425255046),(1595,8966135548799832473746),(1596,1040432681274695830),(1597,788210208669253766),(1598,8523413684433464967302),(1599,6040330273),(1600,91277847263391892245962790),(1601,1040450824424702118),(1602,17115838850114959986196219847254360074),(1603,13651113095329265180727),(1604,15369437304),(1605,136905574121561),(1606,1878064824006098994),(1607,15975159617400802197542),(1608,93695994050526330485137446),(1609,32342566145363964701524006),(1610,127008760782983),(1611,114852675792889122835497052),(1612,100615448510550),(1613,1080994218401956017),(1614,101167352037514),(1615,1099011915446534322),(1616,1121528813870399654),(1617,109412029912708484048576559),(1618,1053905541636317274),(1619,703177750965524787600633831443),(1620,13651113095330943262770),(1621,1121528814205796553),(1622,1139547611231699156),(1623,9335174031210683580598),(1624,9187577560622870315190),(1625,562998337167933472),(1626,12322888959833724805134),(1627,12987156408366178754592),(1628,111225898279992691517685777),(1629,4722645731887884320782),(1630,1121530463204548777),(1631,1085496717980573866),(1632,1504264403250921486),(1633,13577380161132188991535),(1634,1089965679099134066),(1635,837764099966386239),(1636,1026917483809177768),(1637,3039585),(1638,299616249518986732075993006106),(1639,1860096052880334862),(1640,316947410068982056475947171866),(1641,1026922981165957178),(1642,103366643761291),(1643,846779546095444138),(1644,846779546095444141),(1645,56524108186547236784939142),(1646,1139547061408858300),(1647,11544100928),(1648,842269349062705216),(1649,96217066496064),(1650,9298244509318241452204),(1651,32342123337931752686698513),(1652,1085463729074913426),(1653,8120901696),(1654,102814740168768),(1655,102816283992218),(1656,1040423333545902143),(1657,4746655835400593790465839397855291),(1658,1040455772092547206),(1659,126449139376192),(1660,1094503917638443174),(1661,56630687883328),(1662,6912794688),(1663,101716571013289),(1664,127008760971335),(1666,1562805702123634726),(1667,450653397345947256027846279185),(1668,9335142475223409205418),(1669,9335151513209392218258),(1670,6862977020473640075402),(1671,32342123337931752686624782),(1672,1139539913509019818),(1673,1139539913509036205),(1674,460550268420589904088094875662),(1675,842269349196808334),(1676,56524108186546136937611406),(1677,833262149740863630),(1678,102265050841121),(1679,27506309392519592814026778),(1680,16643735641),(1681,26599282932372098632523790),(1683,837755298839748666),(1684,60147306508603781648883726),(1685,1860030631871332366),(1686,1139543212648366256),(1687,12322906976431257542726),(1688,96217066496016),(1689,6899884020519520125071),(1690,454633859402228370675813027716574434410502),(1691,128655075131455),(1692,34760565381063810864201766),(1693,623954121480380178538606764046),(1694,100061598457919),(1695,846779545893945483),(1696,36574286102347181608861728),(1697,100067235774527),(1698,1139547611231781052),(1699,8486321992267675230262),(1700,15504023778),(1701,2028466291749516073564784185065478),(1702,264946977058585755721694060558),(1703,12214329368),(1704,1892581),(1706,1058470169796796554),(1707,126456051843135),(1708,100067102228543),(1709,100066027626524),(1711,12214550591),(1712,138550679928895),(1713,100065222320144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048420,get4 s2048420 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048420 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51469d8d071a79 0xbf40f18b389883 0x1fdc0838d4f05f2 0x2cc04089fb00da) (w 0x310259cc5f1124a 0x3582620c9fb00da 0x1fdc0838b391332 0x35342448d5a9333)) (q (w 0xbf40f18d371abe 0x27ec03687f7020e 0x249405980811ac6 0x27fa4ccc9991ab6) (w 0xbfc1cc85fd0a7a 0x28144ed82fb07ae 0x34dc37e86ff03c6 0x35842438c410972))) (q (q (w 0xfa46af806d0c1e 0x2046b1814513f6 0x13d466786fc9673 0x316424481bb0972) (w 0xc6c0068d5b0312 0xbec26b84cb0632 0x2430781e318a6 0x30e46ad4c419abe)) (q (w 0x34dc68384810912 0xfa40a28b391882 0x2664056827d1abe 0x41c6a789fb1ac6) (w 0x2cc040806d0fee 0x78c67f40b3924a 0x32540ca82308fef 0x2ce60c3807e9333)))) (q (q (q (w 0x30e6012802b0461 0xadc1598c4198ea 0x1b041e284a4999f 0x76465f4d03886a) (w 0x9ec00684cb1a0f 0x17a41c98b6e9a4b 0x2dbc2f64d3d8bce 0x34f42e7843106a6)) (q (w 0x35360d982de96df 0x310a6a7c35707f9 0x83c1164c4386be 0xf9c25c4d538412) (w 0x8c402781ec9abb 0x6cc0b48cff1acb 0x13ec2bb4d678372 0x110c4e883d49ad3))) (q (q (w 0xa14051876e93a3 0xe0c0098032850b 0xfa404684bb07b2 0x181c681860a8027) (w 0xe0e28785848067 0x318a3b7c4571275 0x1894498814708ae 0x340e1ce847c98c7)) (q (w 0x254a6b5c3f906b9 0x14aa4a9c6150a7e 0xe244904d6d839a 0x145c2774d6f8726) (w 0x13bc0dd82309ae3 0x1a26344862e9ae7 0x18326bac4810c15 0x2ada306c6c1063a))))) (q (q (q (q (w 0x35de0a386250586 0x250625f89410efd 0x3272604c4071811 0x11546444d7982b2) (w 0x115422b87ca9913 0x35ec4a588c09af7 0x1ed422b88809297 0x101c59587389afb)) (q (w 0xc9c6be4b2b897e 0x36061ce88fa9aff 0x360e3dc8457113d 0x1f126c2c3970129) (w 0x115c3e44d8788ae 0x362e027822c9b13 0x26126c6c06d0455 0x362c118498583ca))) (q (q (w 0x179c21884f29b17 0x166a279c5ed19ca 0x2ede2038c05176e 0x363e0dd81b70461) (w 0x28d26c8c51b19c9 0x20c5164a3581b6 0x364e0848c20945b 0x252a6cac367161d)) (q (w 0x33226cbc44d0bda 0x33226a4c1891a92 0x366626b84c90312 0x366e084810702b1) (w 0xe7469c4d9d826e 0x213442e83671a73 0x34e443f4d9f909e 0x367c1948cfd111e)))) (q (q (q (w 0x355c0e281e31a6e 0x35640d88189045e 0x34e66af817112fa 0x1ce422184ab08f1) (w 0xe7436a86e70dea 0x22442408adc9b43 0x14fc27d8c0f1126 0x14f42c2888d07ce)) (q (w 0x1cb438d852d09ce 0x223c2d583ff1b42 0x315c67e8c93097e 0xe7444081711aae) (w 0x7146a48d5f10fe 0xbf40f18d37044a 0x162c42d4da1946a 0xffc60783dd07ce))) (q (q (w 0x6dc6ab8d9f0b56 0x213c4268d591a92 0x5c46d08329183a 0x8940e282f91abe) (w 0x28d417e81e31a6e 0xbf40f182251b32 0x345c0ac8a351a72 0x13a269ccd9d0252)) (q (w 0xd9c36684bf142e 0x14dc46b8cc511b2 0x2294644819304f2 0x356426b84db118e) (w 0xbf40d887630c62 0x34e400481e1145a 0x36740b881291a2e 0x12fc682847e91af)))))) (q (q (q (q (q (w 0x11ac2f248d9873a 0xd5426e835b09b2 0x34641128cc9142f 0x345c0d98d5905be) (w 0x31d246bcd9b11ae 0x322617c82fb03c2 0x341642783291101 0x13441a383610a15)) (q (w 0x120454a85788a17 0x24c423a873b1a33 0x12c1e14d3987ce 0xf0e30a8aae8097) (w 0x1a823b1c00d0ec5 0x185455446a18c26 0x2abe0b68c6c9553 0x13324cec99d1249))) (q (q (w 0xd5456044cd89ae 0x2b061938c3486ab 0x2eca61ac6211ab9 0x184c3b84bb38c4a) (w 0x103e1a5840e8ee3 0x203a5eac00517a9 0xca43f9480f8c42 0x31b65198d3c8fe7)) (q (w 0x3642306c16d0c19 0xd9c2854d3d82d2 0x251e30d89468a17 0x11d2578c61315e1) (w 0x188455a44758c42 0x30be30c8c2e956b 0x330a340c32b0d01 0xc9c5d24cc38c42)))) (q (q (q (w 0x271e19489c6974b 0x1402642c1511909 0x187439f450189a2 0x35261948d768e7f) (w 0x2e425a9c62516a5 0x187c58a4b918c3e 0x2c863108b20962b 0x2d8a4c1c6251305)) (q (w 0x188c3f94b638012 0x2f061a88bc08fe7 0x24fa5d2c6191749 0x1894314461b8c36) (w 0x24fe3108d388c53 0x28925afc62116bd 0x8242b44d39860a 0x334e4378cd28ad3))) (q (q (w 0x255e60385af12ad 0xf6268fc4071a3d 0x131c5b44d5d86d2 0xb841964b699242) (w 0x36460ff89b69aef 0x35fc30780f519a1 0x366625f84e499a3 0x12da6cec3e91061)) (q (w 0x183c3764d9f9342 0x7e00f81808ddb 0x1e9a6cecd9d0f15 0x1f726d0c8b107d2) (w 0x1bb26d1c78707d2 0x8240f643098612 0xc266bf83089b4b 0x36961168d8b1b49))))) (q (q (q (q (w 0x2546d3c3971279 0x20411781ed0092 0x158c43f83e90f22 0xc9c2c4858b1b4a) (w 0x36a6170896f07ba 0x15ac04a83511279 0x8bc10481ed0092 0x1e426d5cda50102)) (q (w 0x21fc6d58dad87d2 0xb844b783dd0b12 0x139a6d4c3271b52 0x52c0354dab86ce) (w 0x148c1cb8099012a 0x8bc6c7819303ca 0xfa43c880810462 0x162443f85590aae))) (q (q (w 0x25bc1ee8d77064e 0x1ffa035cda905c2 0x8c4117819103ca 0x156466f452399c6) (w 0x2e74035851b0b12 0x1ae19383dd1b52 0x222467e89571105 0x2244449853309de)) (q (w 0x6fc16d8d2d0b0a 0x9ec4408cdf111e 0x327415c81d90576 0xc9c6bf860f045a) (w 0x36c00482e112de 0x1c441a649579aee 0x244433f86cd09d2 0x2dec37e8a05139a)))) (q (q (q (w 0x28ba33fc60f0966 0x15545428d2d0bc2 0x19fc24084871126 0x35fc67e887f1106) (w 0x221c43e87fd00d6 0x22240c281710a4e 0xb844b78d770326 0xea233fc3271102)) (q (w 0x349415a4b9d877a 0x255c0c981850cfe 0xb844b78327110e 0x19fe6bb80db013a) (w 0x1ce2400c39d1001 0x139438d887f0daa 0x220c444888b09f2 0x5c444584bf0b0a))) (q (q (w 0x16924abc8890462 0x9ec16f85850bc2 0x255c4474d2595f6 0x7b426482091a4a) (w 0x8c41178193030a 0xb844b7806b064e 0x255e33f8d770012 0x5c427c8da50b09)) (q (w 0x222c25f84e909c6 0xf643688ab10cfe 0x21fc1b3806b00da 0xc9c170896f12ae) (w 0x36a613d85aa9a4b 0x110c1ff8d25111e 0xd9c1ec86d11396 0x35dc6bf88890992))))))) (q (q (q (q (q (q (w 0x21fc036867f00d6 0xe2a692c32712ae 0xae41b8827b0986 0x255c692819319e6) (w 0x14170896f064e 0x220433f8d7701b6 0x2eac441467f864e 0x35fc30781370272)) (q (w 0x1ce44414957864e 0x31c22486e5134e 0x1ac6bf836712ae 0x64c44485231116) (w 0x6443ff80531102 0x338c6bb822f0462 0xc9c170896f0cfe 0xff2035c32710fe))) (q (q (w 0x136c4e1467f97f6 0x2fee26b8bab86b2 0x33ce14180050335 0x349626c84db0b09) (w 0x36be458836711e5 0x36c60c98185145d 0x2d7a51ec60f1479 0x64c6364b5f8762)) (q (w 0x1ffc0eb8cde9b67 0x8bc0c281911b6b 0x36de57d8ce30462 0x33f41fa895710fd) (w 0x1f6407e814b0f22 0x4e429f83270612 0xc2619388891126 0xc2409b80b90b55)))) (q (q (q (w 0x75c44584c90ffe 0x337c446822f03b2 0x6440c985c305b6 0x25bc6db82ad0552) (w 0x35dc193806b05c2 0x255e37e896c8613 0xd9c1f583d9140a 0x1b4040887f0f22)) (q (w 0x35fc0c988890612 0x25bc44087b5111a 0xc9c6bb806b05c2 0x36c13d82b88613) (w 0x8c46ddcce31b73 0xffc25e85a89b7b 0x272c558844309d2 0xd9c1f583d90da2))) (q (q (w 0x1b4040887f0f22 0xb844b783271afe 0x8bc0ec8c9e9b7f 0x337c15483091b7e) (w 0x22346db82db1102 0x64c444817100d6 0x35dc170896f1b7a 0x9ec6da4309864e)) (q (w 0x272c3668882993f 0x22041b383d90da2 0xae40c988891b6b 0x338c06d806d1afe) (w 0x2043c883eb1aee 0xc9c170896f10fe 0x262469d888a9b6f 0x1ed466f814503b2))))) (q (q (q (q (w 0x1b41168c1305b6 0xc24040879110fe 0xc9c6bb82e112de 0x34ec1548db29a77) (w 0x36dc170896f1aee 0xc9c4468309111e 0x35fc6da4d3b80d6 0x2cac4454db5864e)) (q (w 0x36de6da88889657 0x1e441f5806d0326 0x223c6bb887f0102 0xc9c170896f111a) (w 0x130c2778db69b7f 0xb6c2f08cdf03b2 0xfac036822d1826 0x35dc43f80810f22))) (q (q (w 0x1ac4468309111e 0x34ec19382e112de 0x34ee184806b1b7e 0x222c29181d90019) (w 0xf9c20389d1073a 0x33f4440887f1106 0x8bc0c981851112 0x25bc4478d3b0462)) (q (w 0x35fc1708887111a 0xc240358d77064e 0x148e2448cd08613 0x12ec65b8a9b0f41) (w 0x36cc15b4cb78c1e 0x644029815c99a3 0x2dc6718231045e 0x36ce09e87d89a77)))) (q (q (q (w 0x1ed43ff892b01fa 0xaec02983e71112 0x8bc43f8cf10322 0x224409982b9056a) (w 0xc24035888d1a76 0xc9c6bb82e112de 0x36de0298b829a77 0x34ec06e80db0ffe)) (q (w 0xc9c170896f1aee 0x13ec67d8a189a77 0x8c40b881931112 0x31c06d888119c6) (w 0xb844b78d771afe 0x1ac193888d1122 0x1c4c2734a198612 0xf9c27d83670976))) (q (q (w 0x4e40b881931112 0x183c09b82311102 0x22344488d771afe 0x286443f830900d6) (w 0xc9c170896f1a76 0x139c2f983d88e27 0x222427d8a1986ce 0x35dc19381710326)) (q (w 0x287267dc2e112de 0x22240a281bf1a52 0x223c6da87b505be 0x220467d8dbd199e) (w 0xc244488d771afe 0x1e441f5808300da 0x25bc43f87130102 0x1ac193888d05c2)))))) (q (q (q (q (q (w 0x13bc1c5852480d7 0x149606d815a8613 0x1122389cd8b199d 0x183c1b384fb14a6) (w 0x33ee042815c94a7 0xf9c694c60f1b29 0x8bc02981369a77 0x20543ad4d958106)) (q (w 0x14d402b81e89b6b 0x80c0f44dbd8a6e 0x36fe5018b8500ae 0x20b26e0c4390189) (w 0x562197c32f064e 0x2c1a6e1cc9d0322 0x37463d4b078912 0xc9c43f4dc581b6))) (q (q (w 0x3a6e4c3e71b8f 0x346e14dcb81ba 0x373e2038c509b9b 0x374629b83c10ad9) (w 0x247a6e9c00d18f5 0x1ac11a8d7f0c1e 0x374158491f9b92 0x3438342b18322)) (q (w 0x375647280070016 0xb843ff81911a19 0xc9c1978ce31aee 0x1d144d0896c9baf) (w 0x9343c887b51afe 0x1ac0dc8cdf065e 0x16b45954745864e 0x181c29b887f1106)))) (q (q (q (w 0x37246a2888f0996 0x2224107820b1102 0x337c1018ce3143e 0x35dc035832f0372) (w 0x4e4596496d864e 0x15443f813706ce 0xf0c44585390732 0x35fc307896d1126)) (q (w 0x375c1078dc9046a 0x80c6718a1f1112 0x6e46bb8cdf065e 0x1d14193888100d6) (w 0x1d1415682328e8b 0x337c101832f19c6 0x1ac19381b91aee 0x25b667a84f68e8b))) (q (q (w 0x46c0a285230fb1 0x2b4447812d1106 0x343415c827b016e 0x82c3da888105c2) (w 0x337c1268791041a 0x36c00483270372 0x35dc035832f0e8a 0xe641ce8abc8a47)) (q (w 0x21fc4418145165a 0xc9c6bf860f19fa 0x148c0c988891b92 0x80c126820f0f22) (w 0x6e444887b519be 0xcbc0358d77064e 0x224c2e18cd08a47 0x223c22483c3018e))))) (q (q (q (q (w 0x281420389cb0e76 0xd9c39c89d10da2 0x8d46bb83271afe 0x37242b7832f00d6) (w 0x2d7c2bc46d1873a 0x273451c875f180e 0x12cc37e8703140a 0x1ac11a8d7f0c1e)) (q (w 0x221443e87fd1b92 0x337a3a2c367064e 0x32724efc5c313be 0x132a112c22503ca) (w 0x224c5fc8bcf13be 0x120424484870fb2 0x8941b382350e8a 0x137c44086d11116))) (q (q (w 0xc9c6bb806b065e 0x89619388831b8e 0x6ec4e58b8b1439 0x130c2978c9f0e52) (w 0x35fc1ce896d097a 0xcbc6bb819300d6 0x714193888b1102 0x20c50d8a1f10fe)) (q (w 0xacc64e80c701ba 0x894444819318f2 0xcbc6bb83271106 0x89629183271122) (w 0x28a2291c39d08fd 0x15ec39d891119fa 0xadc444817109f6 0x35dc193860f18f2)))) (q (q (q (w 0x3724197806b046a 0x6e416f46d1844a 0x174c03586d10e53 0x1ca403546d1844a) (w 0xc22394c2250ba6 0x255a3a2cc9f0986 0x28741af8449139a 0x1d1412881bb0f22)) (q (w 0x31c2b7806b1afe 0x1ca415988810f6a 0x338c11285d30466 0x36c06e87ff1436) (w 0xc9c1978d770da2 0xd9c2c0873a8e53 0x222427d887f0af6 0x8d46bf860f0e52))) (q (q (w 0x8940638dc900d6 0x160619386d11102 0x164425e85a9111d 0x244422384e507fe) (w 0x16b42bd873b139a 0xabc444891f09f6 0x22042c081710326 0x8d41938d7f0c1e)) (q (w 0x8946e4832f00d6 0x8966bb86d1018e 0x160645f85af1185 0x337a2c8c4c312d9) (w 0x223412985a9849e 0x1ca61ce852e8da3 0x1b423a2c25319bd 0x894197806b064e)))))))) (q (q (q (q (q (q (q (w 0x8963078b0680d7 0x335a193c00d0db9 0x764116432f83c6 0xe5e1cb803a8da3) (w 0x174248fc5330b09 0x158c30545d184f2 0x277e203859492af 0x172e2b185cb0b75)) (q (w 0x2af6232849b1a81 0x2f0a347c68f0569 0x57a0f8c1f10362 0x135c003800b001a) (w 0x2cae0068158960f 0x11f2351c66d0d45 0x16bc42f4b5f8732 0x12fc5554b8b90ba))) (q (q (w 0x2aa453683c2979f 0xbec18b87628787 0xac15a4a6d85fa 0xad2668c2791786) (w 0xac0c58cf58ec6 0x35fe59486c29aef 0x17e413182ff05ed 0x372622d8c049b8f)) (q (w 0x375e0138025056d 0x37661c7838d0bd9 0x2a2a6edc2790b9d 0x8ca026c2fd009a) (w 0x13417b4ddd8322 0x377e1058d8a809b 0x37466e8820f0a6d 0x2dda6f0c1bb0611)))) (q (q (q (w 0x64c1594b77880e 0xadc0c687629bc7 0x6344b64de5856a 0x11ec59b85fa9bcf) (w 0x24c437a876b166f 0x265c3504de992d2 0x1dd42f64deb896e 0xa826f7c5e71bdb)) (q (w 0x33fc5834df184da 0x37d616d8b069be7 0x25a46fbc6d507b5 0x1ac05987b29bf3) (w 0x37f616e85e89bf7 0x37fe06d80dd0f59 0x1f04005800d0f59 0xada700c7c1000e))) (q (q (w 0x75462d4e03830a 0x34003815a9c0b 0x2c00388049c0f 0x2132704c8a5001a) (w 0x222705c8a702f6 0x12fc5bb4b499692 0x35b43a6859696ef 0x2f423a6c26d097e)) (q (w 0x170c2f34bd18a1e 0x21ac40088689c1b 0x2006439887710e2 0xa7a707cb8d0a19) (w 0x12fc0bd8d6d1526 0x2e32549c26d0662 0x6a428683b10836 0x14bc2cd859706f2))))) (q (q (q (q (w 0x2a4c10e84e509d2 0x1c644de84bf039a 0x1a4453286951512 0xcc40bd826d053e) (w 0x1a562f085ba8d23 0x153a549c5e10b09 0x18746164b8d8c3a 0x4f43c24c2d8f92)) (q (w 0x187449d413f827e 0x32460358c909c23 0x3312709c6990c21 0x323c3084e15801a) (w 0x1a76035869c991f 0x344270bc0850465 0x8fc1a04d1183ba 0x386e13582a69c33))) (q (q (w 0x321a70ec94b126d 0x16b45eb4c87880e 0x137426c85e497af 0x2a9c120888c9c3f) (w 0x2a9e1628ab68483 0x169a710c2a90459 0x28d46e14e2384f2 0x3112713ca2d1c4b)) (q (w 0x1a7c23e4e298102 0x38ae0c98d528d3f 0x307a716c4810241 0x1eec31288c11296) (w 0x38be0c38230983f 0x25e2718c2d71765 0x38c43dd4979861a 0x3642718c6110d6a)))) (q (q (q (w 0x36462bd857707da 0x38ce22e84610d7d 0x177271ac21319ad 0x2ca43ac4e379296) (w 0x176422e82930b7e 0x38ca71cc33f0bba 0x28e42ba8e110a82 0x94431845418efe)) (q (w 0x124c3614e33849a 0x11845a14e3b892e 0x38f62c78c129687 0x37864c781931bc1) (w 0x87410f80170305 0x38fe0fa8908802f 0x258c18183011875 0x13261dc23f0682))) (q (q (w 0x40c4cd404d83c2 0x3906054840e8207 0x38da721cd490f75 0xd7271bc4ef09f2) (w 0x5ec2724e458716 0x5c211892e9c8f 0x1a1c22e867515e6 0xc0c30886c30c5e)) (q (w 0xb3c1a081cd1876 0x9ca497c96305aa 0x38fc00b42738d12 0x1b0c35f867b0e6a) (w 0x141c282845d0772 0x15ec2bc84bb0972 0x1ac43598a391342 0x1a260ec8df4802f)))))) (q (q (q (q (q (w 0x13ec555801f09c9 0x1cd655d81ec803f 0x11d2555cc9512d9 0x362c39a4e3f9296) (w 0x8a446b4735845a 0x392e03589309c93 0x35c2726c50f0bcd 0x18c42638d718312)) (q (w 0x94c12786309c9f 0x394e1258cb89ca3 0x2de272ac1430f75 0x205c2094e578c32) (w 0x295c72b4e598b56 0x395e535830700d6 0x396e4348881109e 0x2cde4ed86ef166d))) (q (q (w 0x384272ec1710459 0x153a72fc8c11296 0xc743184e618936 0x39962898d2c9cc7) (w 0x1b02733c9a50685 0x39a62b1860b0e0a 0x15e425c853d1ae9 0x1ac43598a391342)) (q (w 0x39b62d68a5e9cd7 0x18c2737c45d0d85 0x9c62b4e718aba 0x2ba62e18ae898af) (w 0x1aaa72ec1c51cb9 0x122460a4e739c96 0x106e20d85c09ceb 0x18c233ac6750c5d)))) (q (q (q (w 0x39cc19f4e778ac6 0x21a403587bb0586 0x4da739c881109e 0x295c7394e79818e) (w 0x2ada739c8810c4a 0x18940358e7b846a 0x39fe3dd82c31cfb 0x16b42e18e1d1181)) (q (w 0x230c434806b0c12 0x3e41784e1d9cb6 0x8b445981c51d03 0x5c40d0862f0c4e) (w 0x1a6406480cd1922 0x225c3088b4f1a92 0xb0c0358807116a 0x39fc70e88bf04da))) (q (q (w 0x189442787bb0586 0x39cc180830305fe 0x220452b88691102 0x38760358a248193) (w 0x103a547c06b151d 0x3974175440f8736 0x1ac4e0869b1922 0x170c3044e5d84da)) (q (w 0x9ac20b840e9cff 0x39d423e84b71686 0x26b472e89a105da 0xcfc35586b30d36) (w 0x1ac45a88c113a6 0x18942448305109e 0x1a72207c8810282 0x1ac5e64e5d84da))))) (q (q (q (q (w 0xfa47334bcd8c4a 0x22f2733c6251caa 0x1e5c12a8e3f9c7e 0x14b2741c2351cce) (w 0x2a244bf847d05d2 0x25a43bf89a90dea 0x22ec0b8839d1372 0x1c1429e85551b4a)) (q (w 0x3a0c71f886900d6 0x120403588b70d82 0x38fe460862510d2 0x8d412a8e670f2d) (w 0x5045e688bd081e 0x274c71f87df15c2 0x396c461884f00d6 0x227c06484811102))) (q (q (w 0x399a207c8691166 0x1204719879714d6 0x17925e6c06b046a 0x146451b87050bfe) (w 0xf9c52b854e8bff 0x22dc36085ff117a 0x17fe312848100d6 0x39d445f826315d1)) (q (w 0x1a6c4d68a8f05da 0x7e43e84ae980d6 0xb0415e8421076e 0x44408984b9096e) (w 0x198c37e833f0682 0xc140a08ae90d56 0x2f342ff87df15c2 0x227c4598625081e)))) (q (q (q (w 0x225c44080c90902 0x21a40358807116a 0x32672d88c3109e 0x359a089c4811719) (w 0x39dc0fcc1bf1a5a 0x103e244854e876f 0x7341a6442180d6 0x5400e822309d2)) (q (w 0x30c4338865301b2 0xa94648826504d6 0x996035817b053e 0x9ae30886b517b1) (w 0x139427483790a19 0x213c72b886886f3 0xd722ffc8811186 0x194e2c48a370792))) (q (q (w 0xa7a331c91714bd 0x22ca164c2c902e6 0x73454b47d1890e 0x1b473c4a5f80d6) (w 0x2ba61a684e8952f 0x166a5e6c0f91165 0x130420dc5970836 0x18bc31b86710eb2)) (q (w 0x32ba5ecc2c1057a 0x108c2df4caf898e 0x9942328a0916a6 0x87411d86370eb2) (w 0x2ac44bf8c9105c6 0x26e43438699122e 0x1894035817b0c22 0x227a132c3010606))))))) (q (q (q (q (q (q (w 0x5411d8a5b00e6 0xa941718223043a 0x201c45a889712fe 0x13ba4bfc30300d6) (w 0x38fe26385a51cda 0x10c2a9823f12e5 0x22ec297852b0762 0x98c1718a5b1c7e)) (q (w 0x18dc39b806b112e 0xc044038303116a 0x18942638e3694b7 0x38de4e988c11102) (w 0x14bc17880470391 0x2d3c71b88bb039a 0x18bc338816f14b6 0x5c40bc817302c6))) (q (q (w 0x1a1c34c891712fe 0x28c430889b90e4e 0xc0c312806b0b1e 0x274c13288b90602) (w 0x17c44408e731182 0x213c06488330bfe 0x225c45a880710d2 0x18cc0e58e808393)) (q (w 0x166c2d880a5081a 0x1ac5188a650b2e 0x30cc29646bd8d7a 0x51c0238e5f0fe6) (w 0xbc405080d90c66 0x1cdc35e84c1039a 0x18bc31b86590ce2 0x3244164817902c6)))) (q (q (q (w 0x2d3c39386b50d32 0x22fc1368a310c22 0x22d444b82650392 0x20cc427806b100e) (w 0x18942ff85f10192 0x21a473983010606 0x11e4e988c11102 0x22f406cc23f1c85)) (q (w 0x127c3ad84c90aaa 0x137c2e18d451cfe 0x107c2118b1a8393 0x2942cc85c11166) (w 0x72c17380150c66 0x18dc10e82210eb2 0xb0419c833702c6 0x22fc1368c91054e))) (q (q (w 0x299434386990392 0x225c0bd8a310c22 0x17c40358807116a 0xc0418182ff0c4a) (w 0x2962e983050fbe 0x35b40a38d9f0e59 0x131c22688bb0f76 0x14543ad85e5097a)) (q (w 0x14f4240849f0d82 0x22dc2e18d451cfe 0x2f620e4c8b90c4a 0x1ac14f83371902) (w 0x22ca132c26d0606 0xbc45e6863301ee 0x1d6420d84c1039a 0x58c31786370ce2))))) (q (q (q (q (w 0x1a64132817902e6 0x28c43088a650d0e 0x2940e488bf04da 0x1ac40388b5112e) (w 0xc0c17f86250be2 0x174c18287df0602 0x21a44408e73008e 0x17fc0648833109e)) (q (w 0xd5c40a881e808f 0x872052c75b06a6 0x2ec13f40c9838e 0x71e2e3860882e7) (w 0x3912132c5550b11 0x194a164c4c70b8e 0x29ac4274337885e 0x38c22ffc881083f))) (q (q (w 0x21a4183862500d6 0x25b2329c8c31182 0x13e46454659898e 0x205616d86308d7b) (w 0x119a4bfc51b0c61 0x14e2233c66f0dd6 0x2f72375c203041e 0x15962c4858b0aca)) (q (w 0x159452dc3f71ad5 0x2f6623585e8979b 0x2f7612c82570c61 0x8d434080710f2e) (w 0x18945ba826a9867 0x1c14637853884d7 0x7642ac8e290b12 0x320627c898e96eb)))) (q (q (q (w 0x31e41598d8b1881 0x1dac1354c418326 0x1894035826b9262 0x230c4598487060e) (w 0x295c44088690ca6 0x94c0fc46539102 0x252c5dd8b1483f3 0x1d7435588c10f76)) (q (w 0x21a403586251262 0x322e25f859a9777 0xca6b5cbbb1179 0x38c62c48d9f8e0a) (w 0x2d2a6b5cd6b1101 0x1acc4d084b90902 0x18343ef8305067e 0x162438285e107ba))) (q (q (w 0x205472883b70b0a 0x1894434806b0576 0xbfc51243b7808e 0x38fe72888bc9c6f) (w 0x168c61f827b0825 0x39162e185a513d6 0x18c427285630e61 0x26e40b881851562)) (q (w 0x391445f8c13097e 0x22e4264886900d6 0x38fc45d80471882 0x2dd428d8dcc9c7f) (w 0x15547288585130a 0xedc71f8047116e 0x220431288bd1ad6 0xaec73d43b78ca6)))))) (q (q (q (q (q (w 0x2dd6312886900d6 0x1aac3ae8e390685 0x118430d4d6b8c4a 0x24c470884830e76) (w 0x22d444b88b9171a 0x24c44bd44619182 0x8c404087970496 0x22cc1f384610326)) (q (w 0x1894434806b113e 0x2dd429380470be2 0x64c39a461b9182 0x19d400f4735808e) (w 0x12fc12482450602 0x35ac5588343067e 0x13ec49889b90d56 0x1ac40388b51172))) (q (q (w 0x23043128047052a 0x2dd439a401f90d2 0xaec30d88bb003e 0xedc32985f11102) (w 0xb544ad461b9066 0xc041a18d6907da 0x1aac39d897b0606 0x18940358931144a)) (q (w 0x22cc1f384608ceb 0x149c312806b113e 0xf9c44f446190d2 0x1ac498897b0e6b) (w 0x118462082350c4a 0x2304023883310d2 0x16b44a344618be2 0x14f46c8860708ba)))) (q (q (q (w 0x25ec6b482ff07e2 0x24c439d84fb144a 0x1cd42a049478c4a 0x22d444b824502c6) (w 0xb3c16a84fb100e 0x251c312886900d6 0x22e400f82d5059e 0x1ac40388b5112e)) (q (w 0x7e43488c10be2 0x182430384a11935 0x34e451287df05fe 0x130c2cf823500d6) (w 0x21a462082b31bc2 0x11c0c9856f0c4a 0x186c23088bb003e 0x20cc1db86531102))) (q (q (w 0xefc4c283a8803f 0x14e46a28add0416 0x39aa167c55d03b2 0xb5644f834307ce) (w 0x64c11682350416 0x76429b82cf0996 0x1ac15d88150aba 0x1186023862510d2)) (q (w 0xbfc39a8d190a9d 0x1ac4988a250e76 0x150611a862510d2 0x27ac706839303f5) (w 0x39fc1c986c083f7 0x18c230dc9eb1c1a 0x8c4117818503b2 0x8a47388536928f))))) (q (q (q (q (w 0x251c53f8ccf030a 0x170c6368712928f 0x15044a384cb12b7 0x150623080470ade) (w 0x64c60982cf1c9d 0xb3e02384610a82 0x170c50089891c41 0x15c42a8860a88c3)) (q (w 0x106c171852b0a7a 0x2b0459482ff0eb2 0x1c9c5328343067e 0x12fc4988a310d56) (w 0x201c45a8461117e 0x39ec3dd85d30be2 0x189415d8047102a 0x22e4264886900d6))) (q (q (w 0x32042bd42e39176 0x1ac41fa84c31472 0x82c1a187971a8a 0x1ac11a8e33041e) (w 0x1186023862510d2 0x8146a284c31555 0x1184118822d1b4a 0xaec40a82e30326)) (q (w 0x2d8427242e3808e 0x304c3cb81710952 0x26e437e8ab11c66 0x7ec45f84bf1262) (w 0x21a4023856f00d6 0xfb45f444619172 0x113431b893b15e6 0x165c5f685ed04d2)))) (q (q (q (w 0x13e427e84ff03de 0x31b427286310b5a 0x225c6098171030a 0x11c2b78807116a) (w 0x2ac45188a65117e 0x21a403588b91372 0x11844ad88bf097e 0x11862b780471172)) (q (w 0x113427c8be30f2d 0x8d44f58e0d1c66 0x11840c98c411826 0x7c16788bb05c6) (w 0x18940238833076e 0x39f200fc6531102 0x292c69642cf8576 0xb3e2aa88b7059e))) (q (q (w 0xb8e318820b0b95 0xede2aa81b91b7e 0x12e42d684811509 0x245c4d085d908c3) (w 0xbfc19f86af0d66 0x1c141ee84f90066 0xb3c1db82651a5a 0x21a403588b70aaa)) (q (w 0xaec46082170c4a 0xede0df8b2e859f 0x22f42a0c50312c5 0x21a403582bb059e) (w 0x1ac71b42cf8c4a 0x22042a8c62510d2 0x15c4089860a8ae3 0x18c40dd898d07ba))))))))) (q (q (q (q (q (q (q (q (w 0x194c2aa886900d6 0x167c3bd4113846a 0x80c1058a830b76 0x194c10b811302d2) (w 0x15c2089c047003e 0xd741fb8797047a 0xc7c3608a850b8e 0x28bc38281690066)) (q (w 0x230445b811304ca 0x194c2aa8881059e 0x8142e54113803e 0x2a0c29a805703d2) (w 0x7c10b81130996 0x11f2089c6530aaa 0x1a6c4d682ef0abe 0x1f7c182899f0d56))) (q (q (w 0x22dc36088b315c2 0xca177c48100d6 0x39943828631040a 0x22dc6df8a0304ca) (w 0xf7460f455f8aaa 0x21a40358513131a 0x85c2af82e3046a 0x2a0c2758c1285c7)) (q (w 0x1c143188033040a 0xb8c1328d2d1cca 0x22dc2aa81130abe 0x7c1678217008e) (w 0x1822089c8810ca6 0x19d445c42cf8902 0x17c44348807116a 0x8fc32985271182)))) (q (q (q (w 0x7c4408113117a 0x248c39a801685c7 0x1ac45a88970d56 0x149c023829510d2) (w 0x156c164401789be 0x1f7c360860b0c12 0x5c1a082ff060a 0x22dc318818d0716)) (q (w 0x17c4312886900d6 0x5e02384c7047e 0x30ec1f683f11cdd 0x2684355897b096e) (w 0x182c34289230902 0x5c40e28205043a 0x5a42ae83091406 0x22d444b84c7002e))) (q (q (w 0x1894434806b100e 0x5e45e823f1182 0x11745f68419096d 0x1c4436184c10b62) (w 0x25ec61d83ed07e2 0x22fc49886ab0dfa 0x8fc17184df002e 0x225c2938113117a)) (q (w 0x21a40358807116a 0x7c32988810c4a 0x2ea42a940179182 0xfb41f8892e8227) (w 0x2eec45e823f12f6 0x225c49886ab0eba 0xa540358807116a 0x21a44608625008e))))) (q (q (q (q (w 0xec42a942c99176 0xb8e3938d6d0a5e 0x1cbc0e186b51795 0xdc425e8d6d006a) (w 0x13bc27a853d15fa 0x144c0c685850b16 0xfe42c5438b80d6 0x5c16444198a22)) (q (w 0x99200bc01f1102 0x12e440a83dd0416 0x1acc22689a113d6 0xbfc240899f13e6) (w 0x21a40358d4515ba 0xb262aa8625008e 0x7a43ef82031cd1 0x289402b82ff060a))) (q (q (w 0xb242658a830a6a 0x1894434806b116e 0xaec53b42c98aaa 0x1f7c24485e90972) (w 0x398c17f88b30b92 0x146c0198b3b06ba 0x1c143cb83dd07ee 0x8d411e82651a5a)) (q (w 0x1ac45b85550592 0xb2610b862510d2 0x170c30d85bb1029 0x5d4089445d916e) (w 0x35b4297821d0762 0x28c43bf8727137a 0x1f7c22e88bf097e 0xbfc18183050602)))) (q (q (q (w 0x1ac40388b51c3a 0x7342b785f1008e 0xaec4c5451190d2 0x1ac5008e4504c6) (w 0x154a2afc04710d2 0x14bc31b83b10e6e 0x297c39382691ada 0x157c45f84bf1462)) (q (w 0x17c40358807116a 0x8ec43481cd0ade 0x28c22a9c511046e 0x1cdc45f84bf05c6) (w 0xc043ef863708ba 0x8dc2a982ff060a 0x13240e685110476 0x22d445c82c91176))) (q (q (w 0x11c434806b100e 0xb262b785f10c4a 0x7142f6894f0a71 0xbfc1058c33102a) (w 0x2452171c8b7113e 0x12046ec84b90576 0x1724171860b0066 0x34b41ee8c0d046a)) (q (w 0x1ac45b8555131a 0xb24287862510d2 0xe2c31842e3808e 0x8f41c187970ac6) (w 0x11c4348e1d046a 0x15345b5438b9176 0x2cc427686310ac6 0xc143ef81c90986)))))) (q (q (q (q (q (w 0x143c171838b05fe 0x189443482c909be 0x8fc2a842c9808e 0x5c16488bd05c7) (w 0xe2e329801f1102 0x22ca22ec6251c39 0x11343618af30906 0x13fc1f685ed0c6e)) (q (w 0x15dc590857909f2 0x24c439d8dbd0a7a 0xc043ef861b0996 0x205422e8303060a) (w 0x201c45b88b5112e 0x11c312886900d6 0x36142f645119172 0x87c3cb82bb00da))) (q (q (w 0xf741fa844d0686 0x7141018207137a 0x1dfc2a78af30d56 0x120417789310a6e) (w 0x15746a2860b0996 0x1894434806b0a22 0xb2445e823f042e 0x153639a8e6a8a23)) (q (w 0x2f242a8c38909e9 0xbbc3188515031a 0x154e43480470c16 0x17240c6855108d5) (w 0x20542f385ed0c62 0xd743608aa08aa3 0x154c2ad85510a2a 0x15341a083050fbe)))) (q (q (q (w 0x11c434806b116e 0x15344cf45518c4a 0x153611f862510d2 0x21a403582bb05a9) (w 0x14e216ac23f0c4a 0x8740e282e716be 0x1bf40b88687135a 0xe2425b84f50e12)) (q (w 0x22cc16a85ed089a 0x120417785150a9a 0x14442a8855d0c16 0x1894434806b0716) (w 0x5c16488bd047e 0xb5600f88810ca6 0x18dc13887590835 0x8740d18043190a))) (q (q (w 0x26f41a1852f12e6 0x1dfc355872714ca 0x22fc25f89311462 0x1ac40388b5112e) (w 0x170c05242ef839a 0x3874181830105de 0x17c445b88b90992 0x22ec45e823f0ba6)) (q (w 0xbbe11f845c814b 0x17b42e4838908d5 0x1aac1a182bb0bce 0x13b40b8821d1246) (w 0x1894434806b09de 0xe2e16488bd047e 0x22dc1c585150d91 0x117631286828717))))) (q (q (q (q (w 0x15dc3a38bdb1825 0x8740b884ef09f2 0x130c1c5853d08ba 0xbbc18287df0392) (w 0x73417180a509be 0x22f411f82d51176 0x1ac00f80170592 0x2204312804710d2)) (q (w 0x1c9c29740178ca6 0x29625f801f9462 0x5e4408a57002d 0x72631b872306f1) (w 0x2a42164c1bf0b09 0x61460942d5873a 0xbbe279858485c7 0x224442f83291261))) (q (q (w 0x11765d688928717 0x2142279c2c50fa9 0x121c46845118e1a 0xfa449d454d920e) (w 0xc5c5cd4551909a 0x156e0ea8ce48aa7 0xaf4160824302c5 0x2a02121c33f0682)) (q (w 0x101c2cc455f847a 0x186e0ea87628ae3 0xd7c27a467594da 0x1b262638e588d07) (w 0x1c00581590571 0x22ba39ac763001a 0x12dc25c845507d2 0xbf410283248e6f)))) (q (q (q (w 0x82417d475985f2 0x216a497c213102b 0x2224a3cb9b0a36 0x1b40b8821b0462) (w 0x91c1a1495b846a 0x25e4121497b8582 0xfbc4bd86c30d7e 0x153c3558453089e)) (q (w 0x90e24389310e1a 0x48a351c6a30629 0x29e24c2c2fb0092 0x146c177498b86ce) (w 0x82c1c1499f84b2 0xf8c58749f38426 0x2dba525c36108a6 0x8cc5198193188a))) (q (q (w 0x88a52fc07b03c2 0xcac4224a79808a 0x2a462da8a629503 0x1e92550c23d1449) (w 0x1cde39b84b708aa 0x2b863f68da31769 0x126c4838da11769 0x216a39bc73715c2)) (q (w 0x1e82570c8570a1e 0x1e8654d879507ce 0x376a54dc51709e9 0x10cc2f44b21886a) (w 0x2b406282810b8a 0x14d2597c2070246 0x7ac02580690796 0x167c06289850246))))))) (q (q (q (q (q (q (w 0x12e13e82fb0b8a 0x11ac091835100d1 0x17b42f38431018a 0x2c921e5c1e11b1e) (w 0x168c1b784c90062 0x31340e081b70a2e 0x12c2f485e70726 0x28cc13e87630796)) (q (w 0x173c5ec404b85f6 0x48c034835106ae 0x12c1408009015a 0x1ed2025c2fb165e) (w 0x24ec512806988ae 0x17b428d87a10482 0x2eb21e5c08915c6 0xf2c22680891542))) (q (q (w 0x2a3417f813915c6 0xf2e0968a330ec6 0x1e643c2848718c5 0xf2e1e585cf8f22) (w 0xf2c4498aa10f4d 0xbcc3b18a8d0112 0x28cc02582ff062e 0x4a40968ae30272)) (q (w 0xfa445043cb8256 0x12dc25d8487130b 0x1ad45218bac9543 0x2c960448aa10e12) (w 0xfa4597c4870a9d 0x2c9422b8d830f7a 0x3444e245cf8b9e 0x21843d387cd1486)))) (q (q (q (w 0x8c404485cf1126 0xaec16e81b30372 0xfa46c14b2584c6 0x11aa5afc54f15e6) (w 0x17a42f3842f0726 0x7546c7876296c3 0x1e34161878496eb 0x2e362e78b5f0f22)) (q (w 0x1e9c3e6823d1a91 0x2245c6889310c2 0xd4423585ed16ea 0xbec5b084350946) (w 0x28cc1e58481022a 0x4b45718139164a 0x2a346ac43cb8252 0x2dca592c92505e6))) (q (q (w 0x10d42518b7506a2 0xbec519804b16c2 0x6cc0dc82308097 0x345c592804b05ba) (w 0x4a409583cb124a 0x121c5ab404b825a 0x146c12c858a8797 0x754126822e96af)) (q (w 0x179c4be877496e7 0x9446c78e2f0bda 0x2e365b98a330ec6 0x1312025c14b0095) (w 0x241c6d08a431346 0x22409c85cf0f4e 0x308c3d845cf924a 0x11742e78ba994e6))))) (q (q (q (q (w 0x1ed22e7c139124a 0x1e92539ca73155a 0x12ec2ee8da11542 0x1a5c4e089a10eba) (w 0x1f3412187b4955b 0x1efc3db87bd0f0a 0xa8414f80d102a2 0x1e32121ca73155a)) (q (w 0x98c27c82430aa2 0x1a5c3d08c008487 0x5c40f1829f19ca 0x2a822a8c231045e) (w 0x1e143e687b5122a 0x36845508790922b 0x268435584bb0686 0x34415086971382))) (q (q (w 0x29cc2a88235122a 0x245628888608aa3 0x345c13182430aa2 0x154626c8b748487) (w 0x2dec6ab81710d05 0x3441f48d290546 0xca453987b510fe 0x355c621852e8547)) (q (w 0xfa439c839d1a5e 0x34dc2a882a3109a 0x78c34c8a051482 0xbec38486fd038a) (w 0x358c59284871542 0x345c1218d611abe 0x4e409681290b9e 0x12c4a5826315c6)))) (q (q (q (w 0xc4c135404b8296 0x115c3d487cd0f6a 0xb0c38687bc8487 0xb0c3e6426b88ba) (w 0x9ae09c845d04d6 0x1ea43e689130f69 0x9ac151c2a101a2 0x90c25b87090d32)) (q (w 0x1fbc1318ae30272 0x1ffc0dc8e2e84d7 0x223c13e8d59171a 0x115c0688d93124e) (w 0xca45b987b5064a 0x4e413589251abe 0x1fbc096814d15c6 0x306c23c426b8096))) (q (q (w 0x78c69b839d17e6 0x2dcc19282fb038a 0x17ec2d6870d124a 0x1bf437f89ad13b6) (w 0x1f5422b8313096e 0x2124430884d10a2 0x2b8c09c826b0f62 0x1fbc094812d029a)) (q (w 0x29cc151426b8096 0x217c3b487d48547 0xa8c3d8884910c2 0x2fcc54e888e8547) (w 0x21fc2d685af1272 0x29cc1948d410f6a 0x11e425e89e88aa3 0xe745f98d4110ba)))))) (q (q (q (q (q (w 0x212442682d70ee2 0x34dc1c585510f62 0xc9417d81c503c6 0x35846af8d5b16e6) (w 0x27344d682a3124a 0x1c2437e86b50d32 0x1fbc135894b096e 0x12c0a6812d0252)) (q (w 0x12e1318ae30272 0x2d7a135c1dd197d 0x52c3de8785090e 0x2b8c09c84570f9a) (w 0x9e452f8b8c8547 0x154616d87628717 0x1c3449d83e90f31 0xb6c70145cf9966))) (q (q (w 0x52c2e746758cea 0x1a0e1518ae30272 0x52c3b4cda11275 0x2b8c09c82a30d06) (w 0x1ed419587ae8547 0x16641b08a908d07 0x26b45248c0708f2 0x1bf406780cb139a)) (q (w 0x121c2038aa1124e 0x20c441b87f11082 0x27a622b88350f16 0x32c1eb8a910b31) (w 0x2814524801d06c2 0x101c37e8d23124e 0x2a841f48071090e 0x1e4443f8883111e)))) (q (q (q (w 0x27a419588850ffa 0x2a04449401d88ae 0x76341801d13d3 0x4a4095814b0cea) (w 0x98c57181390546 0xa8e50b804b04f2 0x90e22b86830485 0x16d433ac0cf170d)) (q (w 0x249c603847914bf 0x21042038ca70bf6 0x289c41888370fe2 0x199c41a882d0fa6) (w 0x1bf44d689cd0e12 0x2a0625b86ff13b6 0x166423c80f114bd 0x101c68f8927180e))) (q (q (w 0x1f6443f8883111e 0x2a0419588850ffa 0x1bf452489ad139a 0x27a452fcaf3096e) (w 0x90c4f4caf30d06 0xe2c68b85508487 0x4a43f78243142e 0x4e4151814d025a)) (q (w 0x12c13c826315c6 0xa8e16b8af08487 0x52c00e85cf0ed1 0x7609c894b15c6) (w 0x4e400e87ef13d1 0x8c200ec94b15c6 0x23921c5c251030a 0x2c9c11842a38546))))) (q (q (q (q (w 0xc46b4551830a 0x1d8c6e182b70546 0x337c7008cc5104e 0x4ac68b855105be) (w 0x252c00e812d0252 0x12c13c82770486 0x2484447401d84c6 0x8fc512404b9116)) (q (w 0xa8e0058e068487 0x173e12b82590ec5 0x182c2d684811251 0x238470a47698c0e) (w 0x2c1c151853691cb 0x27a618c8bbc9243 0x1a0240ac3191029 0x1e0a540c23d00e2))) (q (q (w 0x367c2b24a91880e 0xbec2dd82030b92 0x255a54ec319102a 0xb143c649578632) (w 0xcfc11e8aad8f4a 0x2a1c5794b258682 0x2b662408ad896bf 0x1c00581590565)) (q (w 0x21fc038879096eb 0x9e440a8cdc971b 0x20564f182f90ec6 0xd641ad84a51391) (w 0xd6e18c881486b3 0x2ed6515832b0ffd 0x20ea1adc16906b5 0x20d441888410d9a)))) (q (q (q (w 0xf9c5738c349777 0x1e9c243879895cf 0x1fa41898900977b 0x30d44d1896297b3) (w 0x1d8c15182fc97b7 0x126424a86c297d3 0x12661858636892b 0x22025f9c4810971)) (q (w 0x189a600c8330656 0xf3c23e84790152 0x26da1e7c07500e6 0x6346094c1b8906) (w 0x135426885d6983f 0x9943828c6e8baf 0xada611c5550a72 0x8841a181710576))) (q (q (w 0x121424186be8443 0x30ee28785ec9867 0x334472c89f102bd 0x71411149f184f2) (w 0x318e0c68bc29887 0x155413282571241 0x33440af8e589243 0xc6469f4c6f84f2)) (q (w 0x40e08281029903 0x2f6619f896317b1 0x321649781dd0a6d 0xbf4264818d0545) (w 0x9e45e18e5913ca 0x81c08d4c819902 0x34fa64dc31705f6 0xc645f44cb3862e)))))))) (q (q (q (q (q (q (w 0xc74250856697d3 0x27ac0db8c128acf 0x1d8c5ba4cc58bda 0x333e031809096eb) (w 0x351253aca7511f1 0x17e269cc55d063a 0x188c121428f851e 0x17e66ed85e88487)) (q (w 0x13ba69fc56706b9 0x191a6a0c1bf0366 0x197c07d46478c56 0x2a6054862d8c5a) (w 0x197e0a081490f0d 0x57a6b4c4bd09d1 0x18226b5c4c9032e 0x2efe24084ad177e))) (q (q (w 0x36aa3b0c5570ec1 0x11542ee4d8582f6 0x13a26c8c625058a 0x15643b14d9f86ce) (w 0x131c28989c3102e 0x349420c835d16d2 0x14fc45547618ec2 0x13cc3f648179152)) (q (w 0x213416288ae89e7 0x36f628b85e69b4b 0x26fa6dfc31d19a5 0xe6437549bf8656) (w 0x267e519899e9b9b 0xc9e0058007064d 0x306a6f0c1410fb9 0x11d42838505090a)))) (q (q (q (w 0x9b4203859a8a0b 0x236c44c89b68a0f 0x6d43a149b79032 0x23ec24388ca8e87) (w 0xc84108811c9837 0x168c0b985a48643 0x169607c863282e7 0x29a61b384bf14d1)) (q (w 0x14da6b4c1711ad1 0x3dc2d24e038426 0x381e4ca87d88b4b 0x17c424084890c12) (w 0x162412b87909c2b 0x337a70ec3dd07d2 0x5c46804e219a22 0x38ce2cf85e69a03))) (q (q (w 0xada71bc4890fb1 0x16ea5acc4f716b2 0x2efa71cc5630eca 0x11d4708848115fe) (w 0x13e471c888d07ce 0x24dc3ae85ad0bba 0x158c70e4aff9262 0x166a708c3e7111a)) (q (w 0x272c5228c0512d6 0x26cc2fb496b880e 0x387610182a29367 0x5ec6cc4e398376) (w 0x1d8c0068e589b33 0x345ba4e3f960e 0x2fce5f9860a96eb 0x391624a86430025))))) (q (q (q (q (w 0x2c1c6298bab0545 0x393e5b086089757 0x395e3e381471119 0x17b272dcdd907f5) (w 0x8404d8c55072a 0x39fa010c14b00ce 0x203272fc5c316c2 0x2036006800b000e)) (q (w 0x63428b8e0d1825 0xc9e46e83269cc7 0x399e3dc8465115d 0x2032735c3e71275) (w 0x119443c480d918e 0x1e9423287849cdb 0x12dc25c8e6707d2 0xf741f38aa29cdf))) (q (q (w 0x205608088149547 0x4fc3d481450f0d 0x39c605680c4827f 0x21fc66f8e111275) (w 0x39ce44087b508ae 0x342a73ac31d19bd 0x312685c5c304f2 0x4940558e778b92)) (q (w 0x12044ac40ab8c12 0xd8461940ab8156 0x1b9c22481630966 0x38c16c82d10dfa) (w 0x224457f893112d2 0x220c442887d0ffa 0x38440f7888108ae 0x19c055887f19be)))) (q (q (q (w 0x115c43f8cdf1c22 0x4f43ec81391102 0x1ed473981450f22 0x1f6421088628157) (w 0x337c708831d0632 0x4f473a87d8824b 0x220c43f80ab024a 0x2efc5aa40ab8f6a)) (q (w 0x220422b893b1262 0x2b545888e22824b 0x16cc263888e85a3 0x8e44448505076e) (w 0x34b4446857909f6 0x181429e82d51116 0x16b425985dd0902 0x1bf439d875d1512))) (q (q (w 0x2654498877f126e 0x49449d813d0fb2 0x6e40df88911546 0x21fc2f882bb05b6) (w 0x220c442887d0ffa 0x2ac44087b508ae 0x4ac09a8098824b 0x2a8c0db81c1056e)) (q (w 0xfa4446879104b2 0x8e643f83dd07ce 0xb541af804b19ed 0x1b9c5448449180a) (w 0x12e44089690efe 0xbe408f82771b81 0x301c44742d98202 0x176c448850b1cbe)))))) (q (q (q (q (q (w 0x330c27c804b01c6 0xb544458555111a 0x25a43bf86e71512 0x16b429e82d910c6) (w 0x67c43f86090c16 0x120409c875d0e76 0x220c2598483090a 0x1bf425d813d0fb2)) (q (w 0x8e444084571262 0x10863da80ab024a 0x22340c684fb1111 0x222c0638a85056e) (w 0x181429e82d50096 0x2a242ee85db0b5a 0x2ebc67b404b8efe 0x12c071844906be))) (q (q (w 0x12e4b486e71102 0xadc64e8135199d 0xb560dd81b70382 0x398c44781df1111) (w 0xb5402588911c1a 0x1e44210831b132a 0x4f40a284810fb2 0x1d7425d84b30272)) (q (w 0x49411c89310dfa 0x220c43f85f10156 0x12e44087b508ae 0x15c2055cd1f111d) (w 0x9e44c4888f0b5a 0x49617c82fb04c6 0x40468580ab0fb1 0x292409280ef020e)))) (q (q (q (w 0x206c70884bb0dfa 0x115c441887f05be 0x2ae4b788810f6a 0x9dc4c48e771935) (w 0x205417c82fb1036 0x4e409e87d90202 0x2ae4b787b50156 0x2ac16ac3191035)) (q (w 0x33c5cb40ab92de 0x101c4938a6108f2 0xbe41b98279111e 0x221c43f81010d82) (w 0x115c44188850ffa 0x19d423c44219102 0x249c60380f10a0b 0x388c4478ccd080e))) (q (q (w 0x1f6425284150852 0x26b448b83c90842 0x1c043048e15139a 0x24b425d85ad0dfa) (w 0x22143fe887f0ed2 0x1ac44084571106 0x4dc03e8bb4882b 0xbec1558277148e)) (q (w 0x1f643c8810105f2 0x105409c813d028a 0x6f415d896f0f6a 0x6fc55182db1122) (w 0x105643f80ab0372 0x2b541ff80c7158d 0x141460344219c46 0x223c203892714c2))))) (q (q (w 0x26b448b8ca70842 0x1bf43808667139a 0x24b425d85ad0e12 0xc6c3ec813d0912) (w 0x2244551841505fe 0xb6c0dc81b3037e 0x1ff443f82bb0156 0x1ed422b8883110a)) (w 0x55c96f1102 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(5,125355869667467),(6,125355869667475),(7,657604719695413264),(9,3925385817382702776456505317245334546639101966),(11,1523798),(14,1135009922448367703),(15,4722848421910810181674),(16,616557010495933885395412164753),(25,9335115476167445512380),(27,954875282531164297),(35,12483739734),(37,9334876730401881571375),(38,842270998598623371),(52,5973401664),(53,516155),(63,792729752825897095),(68,11677450286),(73,129758144053323),(82,38689869460746876731506730),(84,205517995937372217347250667526),(85,76471384210186965745139775),(89,102816552321087),(100,91276187042908412123127846),(108,508954041255387183),(129,842259452384034902),(134,1121523865060974759),(137,2515296122368525333366585419956258),(146,61481926720204061800075840850263466048),(159,10470162465),(167,80273610948643),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,56826413437437686706446470),(183,194621209362531),(185,1099011914909302966),(192,10846928735012546469894),(193,10847144912192706764806),(199,2892087),(204,819750800968704134),(205,1035923583082487942),(206,1035927981128999046),(210,7302553858654636807934968194465862),(211,212523165492200682788326650029407069528578917757329434),(227,1139544311153205436),(228,487304290122605574901487157182466651111458),(231,1504253408134668358),(232,10994520702001000833034),(233,10994736881380184383498),(239,316947410474810426097557692478),(244,837765199746654346),(245,1053937981860438154),(246,1053944578930204810),(248,73450729886136926427553966),(252,9335137971074227364009),(253,76473745663680668939780273),(272,435611611727694491975387501541289779003406),(274,27506309356490795795062810),(284,828762948092174400),(288,1080959577744613423),(289,4169256928723025125408),(302,131953275027600),(303,12416630961),(306,1139543212648169648),(309,1085496717980688557),(313,2028384577732141402395546015252498),(314,2312442300355490579888528234397714),(319,102266796662930),(320,133053122240658),(321,133053390676114),(322,1378133375638200343),(326,819741454247182390),(327,114852675792881972318511157),(333,38689426653311919024750614),(334,8966176081197418266670),(337,125355869692072),(344,828762948696924295),(356,1085497264984948905),(359,139104597016669),(360,846824740312156493980273147991),(362,9334903784442621657151),(364,74054823865568015718547613),(369,8929061902373466005673),(375,623997044324478273213512941740),(376,4722645738485490991130),(388,9150666051479267508390),(400,623988277693617480518136447124),(403,131952939434096),(406,12483739711),(407,1058449279075877039),(409,14905257476571978448942),(411,8892357585753643548848),(422,194621209395299),(423,14794739153262386675778),(426,9298280542513911234761),(428,16980418716),(429,9335169496821240537242),(437,846849518089030855946956030024),(438,827042477460455760500823244872),(444,891425031574052344718489354278),(449,1121528814205984944),(453,824254950418817166),(459,128104380047494),(466,7383693401798483610300883088785451),(475,1040455771153162409),(477,126941195970631135958482956),(480,129207784546474),(481,37783101309053563100954672),(485,4722929496600848351292),(486,53199119357155448965939336),(487,64640729236572871077548868048787881999),(514,8633859902864313901102),(518,12470404365078758055954),(519,4722776354420362051613),(520,846853145309220565352855535686),(524,1085494517279621265),(525,921139219441970303187357696050),(527,100061330022457),(530,127243722573444371188432916),(533,1103507267192979656),(534,1121523315976634537),(558,1134955488904462368),(560,871586261107387398641316134944),(563,2434136767347830231678982132613144),(566,2031833),(567,4192714342501109059612010883309064809450373186),(570,508957341333971006),(586,15052993575241854238749),(588,1012665177679282903948303024157),(590,2515266406971510306941989988876316),(595,16913244316),(596,1585329197147226129),(608,194620672491619),(609,16242262243),(610,193524852006992),(612,15705358563),(613,16242229475),(614,1090000867430719627),(624,1666456664482406450),(633,9150404801458388541468),(640,2454431560583041301546289728946210),(641,21542993982),(643,111829881506892948957519927),(644,13282160193960348811304),(646,13282196226605859799080),(648,6715177841166370914336),(656,1080992019110232232),(657,12765628834200420999194),(658,824252750187544710),(664,6973711528656282279982),(672,38689795484596856347287584),(673,132505110683753),(678,138555109081181),(679,576511335207518240),(680,824254950418858126),(681,6973711533059362496566),(685,623994626214584604382704558251),(687,6490688022390995992339025985011729),(690,75264524628591471362441389),(691,139101979648157),(692,1080994218401956011),(693,1135037413930401964),(694,1135039063399170220),(697,316949224232461206070567043104),(702,9335151512112900833489),(704,1135040155125456982),(712,1089999768187617414),(718,8670987639222433071242),(722,122407096840672632358789126),(724,1085464828720775232),(732,22482518078),(733,1139544862318100653),(734,4237315833064303522959802078134545244209348674),(735,13724936101522781667380),(736,13724936103172250435636),(741,9335169527061702738093),(742,136355885498580),(743,1085492866535792785),(744,9298276039463032807607),(747,1693423836756484184),(761,2941263),(764,623997043402050974995499638963),(767,12214517817),(774,9335151509361906786461),(776,28992077886),(781,8412557569159909957800),(787,14351864145614343323654),(788,5050916748228279671985533182509088),(789,14499438098204019736582),(790,163425615864559321056148537350),(791,14315123789751604543522),(792,11544100950),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,15532437764030356406310),(797,2596428235151315392007591835336736),(798,2810167),(799,3547451),(800,316950432973831408656149200956),(801,3350793),(802,3318029),(803,9998432544218889142278),(804,3350799),(806,3481873),(807,3514641),(808,3547409),(809,16912957526),(812,1094503917570801798),(814,3547417),(815,85771571175457),(816,3350811),(817,15533207919153485086776),(818,3514653),(819,3547421),(820,14499591230488700059682),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,3187043),(825,846779546028261515),(828,487301465229079083184048208329127470645254),(829,3350823),(830,3186987),(831,119311039004816),(832,316932297315451575566866841614),(833,11677458456),(835,3547439),(836,75264303263144142135746731),(837,14757656497436332810258),(839,463045192032726535539801505838),(840,163354646046384696539016463816118745096239),(841,921139219441970303187357958226),(842,76473745654669618575777965),(844,3547447),(845,3383611),(846,576493741612089370),(847,227808473021303582470382632986),(848,14020088512500852293692),(849,2515266397298923014271456770277404),(850,3350845),(851,3187015),(852,80273610948675),(858,3547457),(859,14647165200672710262850),(860,2028448957264014187361744988487686),(861,3285347),(862,136905573081177),(863,14942313105852063088706),(864,1139536064882999453),(865,15052993570294320398402),(866,80273610948709),(867,12064621030353373036610),(868,1094503917570900114),(869,1035908187906162790),(870,103367400792108542938767439),(872,1058442681200779430),(873,4722780864068645797914),(874,3514703),(876,3187027),(877,1089951383434608754),(878,1080944184179867760),(879,76473265796096880280297518),(881,38688873214956512068501518),(883,3514711),(885,129206173704365),(886,37782916756028488824389661),(887,3416411),(890,3514715),(892,61816607172050968150277726847409750098),(893,702641815480746012),(898,132506990485680),(899,1116972981198831736),(901,1053922586415644778),(902,562999987106463776),(905,828762948562706598),(907,122407428963142850071593026),(908,3481959),(914,1860046026913169450),(915,3416427),(916,13355924648408021327914),(917,32342381650910976496189482),(920,132506990280809),(922,1026921331898515606),(923,871585959133831136442225188896),(924,100949254004974105169363023),(926,1562793056464879630),(927,4464634540574997348384),(928,53174251825758666165072948498203607072),(929,126455515504777),(930,1085464828720808000),(932,1860111448459337810),(933,287236849531992826346637746214),(934,287236849716500806075570118703),(940,1135009922381217946),(941,134156727894228),(943,12322934004626561294410),(944,8966203116541158228113),(945,125356339462312),(946,1085497268139172013),(947,792320313167227029267520159773),(950,1504311682318065678),(951,4722758340021852569625),(952,309521584070549424159477661725),(954,138554908754137),(955,38689020824938449124016198),(956,1121528814205984976),(957,8486331036855090659496),(958,1094473127419191359),(959,28455206974),(960,27506014208585616442236954),(961,38689574245281106435366974),(964,1085489020191482032),(976,16107307089),(982,80273610948632),(1000,8389369942),(1015,16912711773),(1017,96718234826095207838384153),(1019,1058448729185837225),(1021,837749804301860922),(1023,80273610948672),(1024,599233709660911500678794788878),(1026,80273610948686),(1028,14315123807345938333762),(1030,11544100954),(1031,13577366650333239771215),(1032,125903880405126),(1034,76473708522465401802915997),(1035,1080992561818869838),(1037,95669055717439),(1039,626472924366164552817562976456),(1041,103366643826845),(1043,138550009200764),(1044,1085496716772614289),(1131,56523739179593322934091839),(1132,2332742054721546701969483549163546),(1138,133052451061874),(1156,13429788191944845393964),(1157,1504264403250921542),(1158,12323542065895017365574),(1159,125359158403281),(1160,3383655),(1161,316950432235840032573164355613),(1162,9297978716664468258848),(1163,3449209),(1164,3088705),(1165,2596448045819606860651415803920416),(1166,3088753),(1167,8892389116999019921579),(1168,76473450479740094021697681),(1169,3383599),(1170,12215238719),(1171,316947410068982056475947171862),(1172,38690090862202111517982752),(1173,36574175471417936736157721),(1174,38690090862199911957856288),(1175,130304678666394),(1176,27717009470),(1177,113643749955257344492838937),(1178,95667980976161),(1179,4722911482202137542712),(1180,1540278906819895321),(1181,576509136184262688),(1182,13423141001),(1183,76471494575352151798169648),(1184,38689869460746876463071270),(1185,100617260703894),(1186,4722911475605067776056),(1187,9187527987487635800118),(1188,15200693644017212915768),(1189,2031705),(1190,4722645739035850784794),(1191,1026940026280878283),(1192,3023183),(1193,4612194984016132833342),(1194,4722875446807511941168),(1195,1139543211641364653),(1197,34088149114895),(1198,1058448728514674830),(1199,91277699689437103546294314),(1200,1094478076094898346),(1201,792320314938127972791786790944),(1202,131951865233501),(1203,1116993324848578710),(1204,28723642430),(1205,1042401130418018763224119967831),(1206,127008760971398),(1207,12483674175),(1208,102266795728959),(1209,91277847263391892245962766),(1210,102266258858047),(1211,991321),(1212,123617277192009961460531234),(1213,792320313167227027067490271249),(1214,1094477525801844870),(1215,1121528814004174934),(1216,134704738697353),(1217,3210093795282921119769),(1218,6040461329),(1219,1085496714558021771),(1220,139104596893867),(1221,108202661326189092844003375),(1222,1139543212648366288),(1223,1044962122311065775),(1224,68308736531263476317208622),(1225,1139547611231568050),(1226,851266649557827642),(1227,3121505),(1228,1040455770549117063),(1229,80273610948694),(1230,100065357193279),(1231,76171514199739022173347985),(1232,3514721),(1233,2892097),(1234,1445725855304777760),(1235,3481935),(1236,3449143),(1237,8633913992245169733770),(1238,3383643),(1239,38689020838453646253965344),(1240,3416379),(1241,12802616916633994494044),(1242,1134987379708313724),(1243,594245071879327059109264850984),(1244,28186771518),(1245,1040432131049119914),(1246,3481903),(1247,316932297315451575566598406158),(1248,3383607),(1249,129758144512204),(1250,11843088949288446083094),(1251,316932297130984129881297854486),(1252,16980418780),(1253,3449175),(1254,3383639),(1255,38689426536200734446575630),(1256,26599578134329822517215302),(1257,136351656362041),(1258,1040432131183337622),(1259,136351656386614),(1260,2892119),(1261,3416445),(1262,1121515066820493479),(1263,13651113095330339184727),(1264,2810177),(1265,16980418748),(1266,8966176068551893532811),(1267,9187573055923462799573),(1268,1139539910891774106),(1269,1139547611231617208),(1270,133606032556210),(1271,16309330098),(1272,8965964399369474465938),(1273,1121528813870096557),(1274,78624410157102),(1275,102814740168794),(1276,4169450606598625550368),(1277,12214452287),(1278,95660598894617),(1279,1062978718233223343),(1280,1139547611231699122),(1281,1094504467595583658),(1282,3383631),(1283,2892111),(1284,1693419988129865753),(1285,2842967),(1286,34760011924706101771681818),(1287,1139547611231748312),(1288,1121524407836917846),(1289,1139543210634641553),(1290,2031745),(1291,2040037),(1292,31435871731116696058249230),(1293,129204361674891),(1294,1044962120432017583),(1295,1040432130981970062),(1296,1089997560506671187),(1297,1134992872366907451),(1298,4722659250934311682080),(1299,9297942725251046023214),(1300,13208413754460270542886),(1301,783706608773414958),(1302,102816149790859),(1303,74962293209726508034556072),(1304,27918336062),(1305,16711983288),(1306,102816686727315),(1307,132505715417264),(1308,3481969),(1309,8966176069101918019757),(1310,37783211903933668177215517),(1311,129206173802669),(1312,3383659),(1313,792320313167227027617648738321),(1314,3449203),(1315,6494024117452704669832),(1316,3383667),(1317,4722758339472834953238),(1318,132506721845357),(1319,833263249520951440),(1320,1035927975893524519),(1321,2454451367623817491130021256298518),(1322,316950433453554850310979551288),(1323,5771894817),(1324,8633918497494601515146),(1325,1085492868750647441),(1326,2028404384168011861222355525255174),(1327,2810223317259911265436655328735208531443318809),(1328,113643749955256794804297784),(1329,2028466290842674116885172300431366),(1330,3416435),(1331,91277847263391892178780174),(1332,284758551601733291994249576486),(1333,47283362537527),(1334,8412557564211637756058),(1335,2028466291749516060052333485178886),(1336,792320313942003792811739504672),(1337,16643465271),(1338,9150639005139001606187),(1339,106692426240241958979567648),(1340,91276186988859717694111755),(1341,124806851911818),(1342,129207784136843),(1343,129207784038539),(1344,316936528740341710701602275345),(1345,1139543212648317098),(1346,1139544862318485724),(1347,139100838338653),(1348,3481963),(1349,103915594293390),(1350,96218677321870),(1351,11585073225236054728730),(1352,316947410622388883936128917566),(1353,9187582063123052830896),(1354,139102986403949),(1355,87971265175567),(1356,1085497268072218825),(1357,1121523314097201318),(1358,76473745654666869729501338),(1359,1135040155125456974),(1360,12987084357369210339345),(1361,1044931876009664576),(1362,1080959577744744497),(1363,38690090632502035633012768),(1364,14020088508102268911676),(1365,127008760971407),(1366,9150404794861318774800),(1367,9335169526511208620205),(1368,3449191),(1369,8560262096448073392192),(1370,4169450597799847788561),(1371,4722659250934043246624),(1372,103916332523676),(1373,16644513965),(1374,309521584107316793922929532953),(1375,1026942225236975816),(1376,96718788228419618550841369),(1377,113643749955257344492765209),(1378,930969599781064652067789275161),(1380,4722726814275510714382),(1381,1914089222441615402),(1382,69519986937908557633470598),(1383,8486326530506415587462),(1384,103375480398456633684475911),(1385,9298280542513307254996),(1386,1094477526070509718),(1387,1094477526070542490),(1388,139104059367485),(1389,139104060383445),(1390,1139547611231781084),(1391,1035875196986581031),(1392,9187527987483609186358),(1393,2064513),(1394,14564253830),(1395,38689795660253736032665632),(1396,108211921663782136048042022),(1397,136905573990569),(1398,8892393620597372199057),(1399,1094498968359362743),(1400,4612231017210124419128),(1401,576511335744389152),(1402,134156726722611),(1403,4722780864068645896254),(1404,562999986703908926),(1405,133603012305043),(1406,127007620407462),(1408,1558357077675171922),(1409,96718677547956825762299933),(1410,121509726724252),(1411,15235121320),(1412,100063276326966),(1413,1508776250088030288),(1414,1121528813870252208),(1415,38688873246482259215908886),(1417,132502963167313),(1418,62480206769714182103696266515259326489),(1419,32342381650910976496230442),(1420,1558314196654440474),(1421,38689020838453646253621274),(1422,35063091961364546388115530),(1423,1099011914909311159),(1424,9298262516566905512115),(1425,4722929481205739159581),(1426,53174150319632040882461218977415028768),(1427,824256049930616982),(1428,123616834470152191827386402),(1429,8412490009117648306310),(1430,38688873214956512337248288),(1431,4722929482856214806560),(1432,1121523315976364201),(1433,1121529913046376658),(1434,27808651527896491276943374),(1435,8458366497383761163934009743867930),(1436,792729753027223687),(1437,9335137998015148269772),(1438,264946977058585755721895387150),(1439,25569525822),(1440,1085494518957400233),(1441,12987084355169583439904),(1442,4722929496601989447742),(1443,1085495067505270953),(1444,12483674158),(1445,139104597278893),(1446,856755455849084218238610710554),(1447,4722645736836559159318),(1448,38690090731581227435180057),(1449,414379548592291865),(1450,1855553421395558480),(1451,1121528812326428817),(1452,846820810676039937130448478290),(1453,1089974476467519658),(1454,15975159621249294188566),(1455,76471494642922089731309600),(1456,136905574031544),(1457,8929066404873044705419),(1458,109413756493959),(1459,1121523865061089449),(1460,1094503917638443208),(1461,127558852821192),(1462,1121530463808970968),(1463,623997044361407791260415492263),(1464,2596457948433337581060219975884860),(1465,842269349196734606),(1466,1026921882392559784),(1467,284758551638698843234070356047),(1468,4722659250934311747616),(1469,38689020824942297481789462),(1470,824254399454986286),(1471,1139544860908806301),(1472,1094477525197996179),(1473,792729753094414482),(1474,1094504467595583690),(1475,16617195862012337906097615151594356742),(1476,2028466291749552967052931537059858),(1477,9150675031733708955702),(1478,79169132552207),(1479,1139543212648317132),(1480,6957492958207785945055953966006304),(1481,2271889873848535090615370251567138),(1482,284758853980834210783664201807),(1484,1630397080533745738),(1485,100067102228534),(1486,14027415690),(1487,1121528813870399688),(1488,1085496718383251629),(1489,940909693458729988909940834361),(1490,562985691509030944),(1491,1094478076094660755),(1492,136351656190009),(1493,129204160364682),(1494,562998336228409376),(1496,122105197364106410166902818),(1497,11806208975238779568153),(1498,783706608773414975),(1499,34760233285634986286137366),(1500,12618036865563303231567),(1501,103372086837106047573483566),(1502,138548129538064),(1504,9335142504913780211913),(1505,1094477526137757862),(1506,9334903784442621657134),(1507,13282196222757367775281),(1508,1121523315305275561),(1509,96720891440974097103159328),(1510,75264524628591469214933137),(1511,108203325485551235583762502),(1512,75264524642109965081100456),(1513,8929061901822569136274),(1514,1089998115900416135),(1515,136901546647641),(1516,53174231592875126823705870541974265888),(1517,2596428231524501039675556892106784),(1518,132503030603862),(1519,127558852821209),(1520,9335174030111171870889),(1521,38689795660251534928904209),(1522,792320315380849830561017430048),(1523,14564253847),(1524,9335079425928473149594),(1525,1139539913106481325),(1526,4722888963654916128830),(1527,127006881423459),(1528,842273746773524627),(1529,106394807241541539150299168),(1530,87970997714971),(1531,1139540462862180509),(1532,1139539913106366621),(1533,1925349),(1534,136128068501605072126751667837006543773702),(1535,1777869),(1536,11677646911),(1537,1094478076094898330),(1538,12618090910408166268950),(1539,12618090910408166268998),(1540,34760011924705551143452694),(1541,9150368735829206351897),(1542,76473745668182069678473425),(1543,264950301641537240492568870991),(1544,2974031),(1545,1089973376754573478),(1546,12765561280206010277917),(1547,95663484682265),(1548,100061531529270),(1549,138554169442397),(1550,6973711533054328791094),(1551,8929264565456276480169),(1552,846779546028163211),(1553,9335137998011658223760),(1554,1058448728716075162),(1555,100059182276637),(1556,1094503917571096746),(1557,1058448728715903115),(1558,8928769129908672118816),(1559,940931148534558564588705980448),(1560,117269494144196338226946082),(1562,1585329197416046624),(1563,122105197422654854925770786),(1564,96768768532615),(1565,1121528813870317752),(1566,38688983931451398062055450),(1567,133605831155925),(1568,1040432681274704047),(1569,11142603570144864419854),(1570,1085463728873414798),(1571,1058449279075868826),(1572,1094503917571219669),(1573,1085463729074946190),(1574,14564352146),(1575,1085463728604979342),(1576,27506309415048039130251290),(1577,129207784259722),(1578,8597119583838905966732),(1579,1049465169229701263),(1580,1040428282691272873),(1581,103366643761299),(1582,1085497266528559277),(1583,12215050379),(1584,12654984399105542512714),(1585,8966158054153451397289),(1586,563000536862277664),(1587,544755278406032920444406988938),(1588,76169041660440417046806560),(1589,1630433364417462314),(1590,9187577558973266985127),(1591,8965959894120512241802),(1592,138551150125212),(1593,6899906535768877908119),(1594,98416425255046),(1595,8966135548799832473746),(1596,1040432681274695830),(1597,788210208669253766),(1598,8523413684433464967302),(1599,6040330273),(1600,5132051337498636941152632966365323),(1601,1040450824424702118),(1602,1058470169796780186),(1603,111829918476942290041921591),(1604,6936818041062713122950),(1605,13651108587333000773682),(1606,1878064824006098994),(1607,4722645732437975711782),(1608,11437499272096421175334),(1609,32342566145363964701524006),(1610,127008760782983),(1611,114852675792889122835497052),(1612,100615448510550),(1614,101167352037514),(1615,601694174053664785228046057536),(1616,1121528813870399654),(1617,109412029912708484048576559),(1618,1053905541636317274),(1619,703177750965524787600633831443),(1620,13651113095330943262770),(1621,1121528814205796553),(1622,1139547611231699156),(1623,9335174031210683621558),(1624,9187577560622870315190),(1625,842268248611438731),(1626,12322888959833724805134),(1627,12987588770972836552736),(1628,111225898279992691517685777),(1629,4722645731887884320782),(1630,1121530463204548777),(1631,1085496717980573866),(1632,1504264403250921486),(1634,76473745542053789099810985),(1635,837764099966386239),(1636,1026917483809177768),(1637,3039585),(1640,1094477526137757831),(1641,102266125484090),(1642,103366643761291),(1643,846779546095444138),(1644,846779546095444141),(1645,56524108186547236784939142),(1646,1139547061408858300),(1647,11544100928),(1648,842269349062705216),(1649,96217066496064),(1650,9298244509318241452204),(1651,32342123337931752686698513),(1652,1085463729074913426),(1653,8120901696),(1654,102814740168768),(1655,102816283992218),(1656,1040423333545902143),(1657,73148498426726920123383975),(1658,8412544060559849750678),(1659,126449139376192),(1660,1094503917638443174),(1661,806240550365814922),(1662,6912794688),(1663,101716571013289),(1664,127008760193063),(1665,12765628834750780792858),(1666,12214517823),(1667,1085496717980590253),(1668,9335142475223409205418),(1670,6862977020473640075402),(1671,32342123337931752686624782),(1672,1139539913509134509),(1673,1139539913509036205),(1674,460550268420589904088094875662),(1675,842269349196808334),(1676,911200340408682802216799174704),(1677,833262149740863630),(1678,102265050841121),(1679,284753715345052500817749450778),(1680,16643735641),(1681,26599282932372098632523790),(1682,16175112368),(1683,837755298839748666),(1684,255042247670913658701652164630),(1685,1860030631871332366),(1686,1139543212648366256),(1687,12322906976431257542726),(1688,96217066496016),(1689,6899884020519520125071),(1690,454633859402228370675813027716574434410502),(1691,128655075131455),(1692,9335174031210683146397),(1693,279805581965369832403850493974),(1694,9298280541963685331113),(1695,9335079438573729325213),(1696,127008761127081),(1697,100067235774527),(1698,1139547611231781052),(1699,8486321992267675230262),(1700,35737819283481),(1701,2028466291749516073564784185065478),(1702,16644513959),(1703,117112015749264),(1704,1892581),(1705,130303873360038),(1706,1058470169796796554),(1707,126456051843135),(1708,100067102228543),(1709,100066027626524),(1710,12322816898391328538631),(1711,12214550591),(1712,138550679928895),(1713,100065222320144),(1714,70729023428980979902275750),(1715,1053944579802652841),(1716,1612413472376414278),(1717,8634098644228005576842),(1718,13355929156955920621615),(1719,1094503917571219657),(1720,1121523315976298665),(1721,8523413671788208767118),(1722,139104060145757),(1723,8412544060559849742471),(1724,828762946549137542),(1725,16643727447),(1726,729152),(1727,18777373889419200718953653516160606242),(1728,9298212923638247186507),(1729,729166),(1730,108202698242195238399959087),(1731,128649974718551),(1732,133048558100567),(1733,96768768655499),(1734,792729753094504463),(1735,128104850071694),(1736,13872496536164938293303),(1737,103366643802251),(1738,792729752423284875),(1739,15570763865),(1740,108203104088588605979025455),(1741,102815545647238),(1742,95667175956526),(1743,13208332681419566997542),(1744,138548129792081),(1745,85771571306524),(1746,1116992768381034553),(1747,15637733513),(1748,1094498968359329939),(1749,13208337187767973437478),(1750,79170273665088),(1751,1135033558256771143),(1752,614091105974070521880817033383),(1753,85766202204185),(1754,134156727894237),(1755,792729752087707787),(1756,133602945056915),(1757,8965941874773059559488),(1758,1121530463137497257),(1759,9334903783892463099962),(1761,828762948495360138),(1762,824254949210833034),(1763,940890953411425507378065145907),(1764,103367622207080622914215958),(1765,6752188454795442470928),(1766,129204495949899),(1767,34759975017706604842237978),(1768,9298240006267967250602),(1769,68915228853171165716365446),(1770,136350985945208),(1771,101167351849095),(1772,136903225057464),(1773,9298262511619103187123),(1774,824254950485901447),(1775,851276548451647627),(1776,85767141990433),(1777,1040432681274720431),(1778,8523422683936205406358),(1779,1040455771018829958),(1780,4929066279031579836464804787617818),(1781,316950433453550337914185416736),(1782,9298280544163245916344),(1783,1135044011537268920),(1784,93695994050526330485137430),(1785,1022418831984132266),(1786,1121521114201645228),(1787,1932087675817869326),(1788,4722722307926835838990),(1789,100066296061976),(1790,1121530462130847912),(1791,100615448510488),(1792,11544100888),(1793,1058470169930997930),(1794,846779546028318867),(1795,851248503589388316),(1796,11544100942),(1797,1035927975088218151),(1798,1139547611231748280),(1799,2434166482744992868098160277864488),(1800,1139505818917003328),(1801,20871905342),(1802,9335151430739509641274),(1803,96218677297287),(1804,792320314938127972792055226400),(1805,93694038682141518159069203),(1806,125356205236392),(1807,16711983320),(1808,9335110971466829856832),(1809,1099011913835569335),(1810,842274297670393994),(1811,842274297670402223),(1812,132502896590993),(1813,1067480117562171565),(1814,6936696433977169379421),(1815,792729753027199111),(1816,9335137998564903846064),(1817,9187573050975391776947),(1818,8744598960837414461610),(1819,85768148836416),(1820,128108406907051),(1821,15053106169082238533698),(1822,837770698042949747),(1823,133605965004968),(1824,282280555275775397087943393307),(1825,47283362521136),(1826,17678366104437747007989719086057356938170941851829477191065614),(1827,13208337187768711438383),(1828,56523739197617067829280831),(1829,27717009467),(1830,1121530463808970936),(1831,1139547611298496696),(1832,132503030849622),(1833,111225898279992691517825041),(1834,47283362340881),(1835,16107044897),(1836,133605830836370),(1837,1121528262638010552),(1838,4722884429816101527578),(1840,4722929476807692648477),(1842,9335137998015349260457),(1843,16643727438),(1844,76473450448192904250106013),(1845,4722875438011351810080),(1846,1116994968142430233),(1847,12987624799772540108832),(1848,14228545685),(1853,6530723898583773806624),(1855,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048420 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38440928ccb0975 0x220c43f81011036 0x25bc44087b508ae 0x108657d89f0882b) (w 0x3bc06381251bc9 0x1b3468f89271112 0x12dc37e89cd1492 0x21fc20a87d90912)) (q (w 0x1ed422b8883110e 0x2ac210888f1102 0x396c010412592de 0x20541018567153a) (w 0x1e4408082fb1036 0x49409e81450fb2 0x2ac4b788870f6a 0x2d62010c96f05aa))) (q (q (w 0x1b3425e8889031a 0x1bf438089cd12d6 0xb643ec4125880e 0x4e409e84811c2a) (w 0x223c09284bb0966 0x115c441887f0842 0xb5611c88810f6a 0x33446378ced1901)) (q (w 0x12ec092888f15f6 0xb5418d87d9027a 0x25bc05580210472 0x220422b804b00d6) (w 0x21fc3da88871106 0x11944834021842e 0x39b43d9404b8f9a 0x12dc2438da08157)))) (q (q (q (w 0x121c02542d58976 0x115c46142d99cde 0xb6416a44158f9a 0xb6622b87c285ab) (w 0x17f2210c10105f5 0x2a8a282c8b1102e 0x12cc12b83dd18aa 0x24c423a86fd111a)) (q (w 0x5143ec879100ce 0x337c3868139027a 0x194c43f848708ae 0x1ed4449896f1106) (w 0x312285c2170042 0x48608d8121086e 0xbe41038277003a 0x76080831705f6))) (q (q (w 0x340c17f8a3b1115 0x9e43ac80ef166e 0x1bf44d686ff1126 0x98c0778758886f) (w 0x10dc4478a5f1a3e 0x121c43f84b70e1a 0x1ed422b88931106 0x220466f801d0fb2)) (q (w 0x4f401082170a16 0x220466f801d0fb2 0x7601087b50a16 0x8e421bc1bf1545) (w 0x22343c884b304b2 0x24c423a81450dfa 0x21fc2438457175a 0x224c4b788830ca6))))) (q (q (q (q (w 0x7410b80210f6a 0x33b44f284c88a17 0x334472c8c6f031a 0x15c613c8afb1786) (w 0x21fc11c81b9086d 0x4942b8888e8473 0x496440887f1106 0x16b455982d1111d)) (q (w 0x6fc448846d0bb6 0x49415d82db0366 0x1bf438089cd122e 0x121c22b82390966) (w 0x7428588831102 0x7601088930f6a 0x11aa010c7631401 0x38344f58c3f0a3e))) (q (q (w 0x8e60128ad4824b 0x2ef44698d211541 0x23ea168ce6f05aa 0x1b0a16ac87b039a) (w 0x10de1f683f108be 0x142e37e83e91a55 0x15c600580071655 0x21aa329c5c318d9)) (q (w 0x144c67246759a4e 0x20561f387b88ed3 0x205e3bd8cf31825 0x13ba4acc53f1689) (w 0x27960c6896b8376 0x27c63e384571179 0x21a252fcd871175 0x1f7a434c7b308ae)))) (q (q (q (w 0x1ef2550c7a908ae 0x65c64e4aa388ae 0xe1435c4ab39af2 0x25c1c8803a8d73) (w 0x1ac4a243918122 0x1c1c3fd86dd09f6 0x16bc55e4ac78d96 0x21ec43b88790fae)) (q (w 0x1ac68e806b0f66 0x7060e08396957b 0x32ca120c2170481 0xc6c6df4105820a) (w 0xbb603582ec872f 0xcca175c06b05d5 0x1ac4b9433380d6 0x2bfe3118e5292e7))) (q (q (w 0x290a4b1c62312c5 0xca44bd4a438656 0x28be6928a2e92f7 0x2a7234fc06b0d3d) (w 0xb6c6624a9d82da 0x157e195855e9623 0x267a4e7c331139d 0x134c089499f82d2)) (q (w 0xbc603582f08227 0x2f8a269c61d1259 0x184c52a492d8c42 0x2a9e1948aa694ab) (w 0x2f322b2c16d0ac9 0x185c1e54b2b82da 0x2d663128bda8797 0x2532489c6171225)))))) (q (q (q (q (q (w 0x28cc5b7494d80d6 0x2e5e0b68e6896df 0x11ba177cd2505dd 0x1ac6f8446f8bae) (w 0x258e1958962975b 0x2b9a5a1c61d1685 0x187c2af4ae78c42 0x2a9e30f8aa68abf)) (q (w 0x2caa19bcd25066d 0xcac5ac4b2b84ae 0x244e0a0891296b3 0xf5a5cbc31d172d) (w 0xd4c6a74baf87d2 0x149606e8524977f 0xd1c44d8c07112d 0x2f6e10482a2979b))) (q (q (w 0x1eca5f1c0f51879 0x2eda619c78f028a 0x12443eb4c3d897e 0xd9c4644c5590d6) (w 0x25b2636c449180a 0x1c005800d02b2 0x1f9407a88c8801b 0x326e13b815c9903)) (q (w 0x3052000c0010d15 0x1a6c4d682ed15ea 0x1a2e6b2822c85db 0x1a6e31884551ba9) (w 0xa8a57ac48911a1 0x8b44088c1583aa 0x204613b82a91b16 0xe42659c1851b15)))) (q (q (q (w 0x81c1c84cc38092 0x5143c84cc5845e 0x338c0a48d30999b 0x218c0a387b2999f) (w 0x342e21a85a699e7 0x3486446832b107d 0x2b3613b8acd17e1 0x349e17d83190015)) (q (w 0xbf2695c489124d 0x76c0054ce199c2 0xbfc3404d279a4e 0x1a0617e82f9038a) (w 0xbec17c827702b5 0x41c08086fa9a9f 0x42408386dc9acb 0x370666687b49b7f))) (q (q (w 0xbf26f8c4891869 0xb7a708c1e304ee 0x220a70acd7902ca 0x148c43f4e379c6e) (w 0x32d2291c88b1106 0xbfc5e54a07940e 0xa3e147833e9797 0x394e08381090e0d)) (q (w 0x290a72dc4390245 0x166a72fc32b0a06 0x31aa731c15502ae 0x101c6454c6b838a) (w 0x32ce1298cb29917 0x39a612981850459 0x1d0649886ab0e81 0x21fa610cc211a9d))))) (q (q (q (q (w 0x26143cc4d4f99ee 0x218c651888e930b 0x1e12651c88b1112 0x1ca2736c149028e) (w 0x222c43f8e6f897e 0x3052739c88f1106 0x305611882330372 0x1dc273ac1e105f9)) (q (w 0x71429c477185ae 0x1c960e287249cef 0x1e1e09d81430f0d 0x2aa21e1c24b0785) (w 0x5fc52e4e798626 0x17a457582dc94bb 0x3a062878bde9cfb 0x143c27781b11a79))) (q (q (w 0xc4c1e14e8397a2 0x1ecc09d87d68787 0x3a1e53988489d0b 0x8bc546820d04c1) (w 0x5243ca4e8980b2 0x1ac5f24e8b90fe 0x1ef409d87e097cb 0x31fe63f88829d1b)) (q (w 0x3a3e44581470f89 0x3a461a883530945 0x3a4e3cc81cd1501 0xfa4038850b0971) (w 0x32ee0bd8cba8a17 0x3a5612c82571019 0x1bac3c4c3c50f11 0x146c5b34e97877e)))) (q (q (q (w 0x203c1af8bee9d33 0x290451c8d2f0a52 0xf9c3b58773140a 0x1dce1ce8aa90a7e) (w 0x26ce29f89b31a05 0x2aa645083e71199 0x2c125f7c5550e09 0x8fc19e4b0586a2)) (q (w 0x1884312888c9d37 0x37067368dc09d3b 0x21fa74fc1cd162d 0x5043f44de19bc2) (w 0x378423a888d1d43 0x2ea41a14ea395e6 0x3a9e1f38e569d4b 0x3862176c0f505d9))) (q (q (w 0xfac1e14e198656 0x1da60b487688787 0x2a2685c4291a15 0x11e4681803f00de) (w 0x1bf450289ad07ae 0x3aa61ce83e90972 0x186e17d861b05f1 0x296203fc19500fd)) (q (w 0xf9c47a4eab92fa 0x2a6e0c48a9a9d5b 0xf6c1ec839d1d59 0x37d40c682b29d5b) (w 0x7840ad4eaf84f2 0x1dac39282fa9d63 0xe744d985f701de 0x3ac417e47258a7e))))))) (q (q (q (q (q (q (w 0x8d417f8cd69367 0xefc4ff4eb1867e 0x5ec42d4eb38792 0x7143944eb591da) (w 0x3ac675883429d6f 0x820fdc1b903f5 0x146c2c14021960e 0xe7439e84789d73)) (q (w 0x300c02989608e7b 0x3aee18c8a3a80a7 0x37b254fca9f115d 0xe0c726850f0ac6) (w 0x61467f82b69bdb 0x9411947358e6a 0x57613b82af02ba 0x19ca012c0251bb9))) (q (q (w 0x204417e46739bbe 0x61411781331c4e 0x222408c22d0322 0x37760368071045e) (w 0x6726efc0710f4d 0x315c1174ebd804e 0xe7442c4c57845a 0x3b060b883789d7f)) (q (w 0x3b0e22f84630d85 0x12ea762c0790121 0x31040444ec79346 0x386419f82bb046a) (w 0x7642614ec98682 0x93403f822d12da 0x3b366c488be9d97 0x1cec25c83b90af1)))) (q (q (q (w 0x10aa1dcc3ed0dfa 0x10ae2f685e90a32 0x3b3e1ef84850971 0xa3a768c1470f91) (w 0xa3e71d863712f2 0x2db262ec56318b9 0x83c5864e3b8b92 0x3b1c5214ed38ef2)) (q (w 0x3b562438ea89d8f 0x88635a86870441 0x8c276bc1450f91 0x20c6254ed9810a) (w 0x30ae0848c2a9db7 0x4726dbc0091b6d 0x2a3276ec06301fe 0xcac1214edf83c6))) (q (q (w 0xee1ca803a8487 0x1b8a770c1cd05e1 0x187c3a046e387ce 0x1d061898e188c3f) (w 0xd0c19f81a112f1 0x1140fa81d08343 0x222c2918e73172a 0x1b94544840700d6)) (q (w 0x223c36686e10dde 0x27420e8c87f1106 0x21fc1ce836700d2 0x9e400e81d08a47) (w 0xc6c0a582f90166 0x224c3ec80ef0cfa 0x121c2448c511012 0x221430784ab0906))))) (q (q (q (q (w 0xd9c035886310fa 0xf8c1ef839d0a4e 0x1a422141d18a46 0x74423c86f11396) (w 0x36b40e8c39d06ce 0x71473f8e728a47 0x1b3c17d88910e4e 0x1ce418d810108aa)) (q (w 0xfa444987d913a2 0x1ac43184870912 0x12041b38527073a 0x31440e8879098a3) (w 0x7442918c0e83a3 0x148e00e882c83a3 0x384439a8ce31a2d 0x221c00e882d03c6))) (q (q (w 0x36b60348d1e98a3 0x4cc416819112b9 0x3b8e676860f003a 0x3bc09c8dad111d) (w 0x21226d6c8831102 0x292c44580d11dc6 0x2c6c1128d4b073a 0x1ff4442888308ae)) (q (w 0x1ac431860f0272 0x292e3da801101de 0x2222772cc051105 0x101c0e84ee7897e) (w 0x64413b81589dd3 0x222a0acc2b7056a 0x218c20381d11aaa 0x8aa775c87f00d6)))) (q (q (q (w 0x4ac059422b98e2 0x1ac43180db1ddb 0x1ac77688629ddf 0x1e4412a888c9ddb) (w 0x345c546800a9de3 0x744168ef383c2 0x33b43078887026a 0x1ffc035886301ba)) (q (w 0x3bb67768eef01ba 0x9ca777c9d90891 0x1ac2cd85950512 0x3bd616d82b484e7) (w 0x1afc14a801d0665 0x131424184850166 0xd8437786fd08f2 0x2ebc4e886cf140a))) (q (q (w 0xe64199cceb07d2 0x218c307887d110a 0x2ebe441840700d6 0x183c43e88850665) (w 0x101c441806b10c6 0x121c64b43339106 0x183c29e85551126 0x1a341428598992f)) (q (w 0x298c3198a610b62 0xa161cf860f00d6 0x218c3078ee318a1 0x3a245d5468d80d6) (w 0x4a44978c97151a 0x2cc0f189ff025a 0x3bb44ed868d124a 0xe744458baf010e)))))) (q (q (q (q (q (w 0x1ac43188830666 0x1a3426280b2975f 0x1316776806b10c6 0x31463da80d11b91) (w 0xfa45d786ff0989 0x220c199839d1116 0x13160c984f68667 0x2fd25d7c35f1a9e)) (q (w 0x20b45d78dcf0102 0x222c261801d073a 0x3bb43078ceb0d1a 0xa12346c58f1106) (w 0x292448b8c0706c2 0x12dc37e8701139a 0x122407880cf135e 0x11543ec8d2b1a3e))) (q (q (w 0x221409c814b0f6a 0x101c307887d0ffa 0x1a3405942859106 0xa160358863050a) (w 0xc44588d71435 0x22242658ee91dd6 0x220c776806b10c6 0x65446b468d8b1e)) (q (w 0x33ac1f489d0975f 0x130c1ce84f706be 0x1a345d7895d1116 0xccc0368b8d105a) (w 0x1ac43182850f22 0x220c203858f1dda 0x74492428590fe 0x8ca199c60f105a)))) (q (q (q (w 0x2cc5fac2b905ea 0x3bb43468dad175e 0x338c08087d90b1e 0x21fc0358863020e) (w 0x20c7754c978666 0x220c44484cb0d1a 0x316a346c87f0b1e 0x1cf43ec8487132a)) (q (w 0x3554114888b1a1e 0x220c035886312da 0x20c0428ce300da 0x21fc040879107d2) (w 0x265609680b28e7b 0x338c39e84c31c22 0x101c2c7806b10c6 0xccc64b868d1106))) (q (q (w 0x130c6b88cde8e7b 0x1cf45d7895d1a2e 0x218c1998c970d1a 0x22442c78eed00d6) (w 0x64446b4285850a 0x292a64bcad50e7b 0x292e08087d90912 0x33ae441806b10c6)) (q (w 0x33ac30d8a8b1c7d 0x2cc44388d7030e 0x1ac4318eed192e 0x22342438724830f) (w 0x39fc12985ad1126 0xffc1798d590b46 0x222426481d11cb2 0x222c64b88830c1e))))) (q (q (q (q (w 0x218c68b823112ba 0x61c776823300d6 0x746142888f0666 0x39646b882f30c35) (w 0x17b42268cb68e4b 0x363c12982510372 0x1ca439689a11c7e 0x7140e88725097a)) (q (w 0x221c1188d170466 0x325c05981391106 0x61c4ae888b1dda 0x218c142888f0666) (w 0x1452581d180d6 0x3bb464b80b31106 0x218c142888f0666 0x5bc394472580d6))) (q (q (w 0x2814520870f0e72 0x1bc01f86fd0c66 0x3aa459e84b919ce 0x292e1f4860f00d6) (w 0x1ac24384891c0d 0x1e441288ce09517 0x8c40e28a8b1496 0x27413e8b81174e)) (q (w 0x222c3928ced03a2 0x2cc09c818712ba 0x218c43e87fd192e 0xccc4418eed00d6) (w 0x292a0e8c285111e 0x2b5405981391516 0x30940e282291116 0x41c13e8b81174e)))) (q (q (q (w 0x2046718791013a 0x218c43e87fd03a2 0xccc4418eed00d6 0xad20e8c285111e) (w 0x218c13c8ad51a9a 0x61c4ae433380d6 0x2e02392c06b10c6 0x78c392899d024e)) (q (w 0x49e0358863124a 0x1ac43183330166 0x8a45c047259dda 0x1ac4318187133a) (w 0x2a2c59e4187924a 0x2044ce8791174e 0x4e4035886300da 0x94471f499d924a))) (q (q (w 0x26bc2048a4b0f22 0x183c43e87fd110e 0x292e441839d111e 0x14f43c88ab51119) (w 0x186c305814b04a6 0x122454588930fb2 0x71411a8a4b090e 0x26741198d170462)) (q (w 0x218c4418887030e 0x222c448845500d6 0xa1444781d10e4a 0x1f624cec9250272) (w 0x218c0778101044a 0x2cc4ce813900d6 0x1c94445839d0666 0x218c0e8889108aa)))))))) (q (q (q (q (q (q (q (w 0x223c4418eed00d6 0x337a0e8c87f050a 0xcce15a82050366 0x9e456a8ad71806) (w 0xbe2392c06b10c6 0x1ac43182fd0666 0x2224774887e8667 0x7740ed888b1566)) (q (w 0x223c441806b10c6 0x148a392ceed0e4a 0x221c3928763030a 0x1ac43182770c1e) (w 0x148e77683330552 0x20b4392c60f0039 0xc64253499d830a 0xbec4ce876314da))) (q (q (w 0x218c44383330a46 0xcce77681d100d6 0x1c944168ce31829 0x221c1998bf1056e) (w 0xcce776806b10c6 0x1642253c39d135d 0x1ac43188d712ba 0x2494776888f0d1a)) (q (w 0x272c62845238666 0x12041ce84790de2 0x220c203884903a2 0xc922c8c33310fe) (w 0xea44ff8a3f0c06 0x3acc5b18c47022a 0x7442c8888b0c07 0x223c03588630166)))) (q (q (q (w 0x7422c8c333124a 0x1ac43180b30c06 0x2232301c333124a 0x13bc1af850f1216) (w 0x1c9643f819509ee 0x269c392812d0a45 0x130c1ce84790de6 0x164444886031116)) (q (w 0x220c44784070d1a 0x218c05981d10902 0xccc492887f00d6 0x218c19989948a47) (w 0x1a4525459180d6 0x61c1188233038a 0x74424085911a2e 0x249443f80b30272))) (q (q (w 0x218c291858f0666 0x49c445418780d6 0x2cc43f8523030e 0x61e03588630666) (w 0x325c059812710fd 0x61c0838eed19c6 0x2492093c06b10c6 0x1ac43181271dc6)) (q (w 0x33c42644127830e 0x3bb413c8ad51cb2 0x1ac4318187020e 0x4a40594127824e) (w 0x218c0c3812703a3 0xa14447412780d6 0x1b4a093c881024e 0x34042254187880e))))) (q (q (q (q (w 0xa164d489cb054e 0x178466f824f102d 0x16243bc85830a36 0x2245c689728667) (w 0x3a6411a8cdf049e 0x296c019890f0e0a 0x3a74443860f0666 0x2b8c30385c90c16)) (q (w 0x3762291c863142a 0x221c019870504be 0xafc163811284bf 0x1a4465182bf8f6a) (w 0x7bc127888b0112 0xd7466f83ab1d2e 0x160c65588890a36 0x212412f85890ef2))) (q (q (w 0x221c2f885d30c1e 0x223c43e87fd110a 0x17243058e9d0c42 0x218c50a8ae30c0e) (w 0x7347398888858f 0x218c261888b09da 0x93c044838f070e 0x182c4878e9919be)) (q (w 0xb1c19980330e0a 0x221c5718a150c0e 0x22021c7c60f1d3a 0x220c1cc8b1d080e) (w 0xe3c54186eb097a 0x1c1474c8cdf0406 0xb1c1998033121e 0x16b474e888f110e)))) (q (q (q (w 0x182c2408a150c0e 0x2e341eb42c795c6 0x93c37580890732 0x3a642918cdf1116) (w 0x1a1c36a870510fe 0xf7452d8033121e 0xb1c199872f0e5a 0x351474e88870c1e)) (q (w 0x2b8c30385c90c16 0x13341d442c7942a 0x337c4f48d110dd6 0xf1448787051d32) (w 0x182c6a288870066 0x3ae42658e208667 0xcce6a283330ef2 0x1d4437a8d0310fd))) (q (q (w 0xbdc07782630b2e 0x337c4418203153a 0x160c444851b097e 0x351444785890ef2) (w 0x182c24086070b5a 0x3a7416383331116 0x2c12199ca1515c6 0x3a6466f8a9d0202)) (q (w 0xb1c1998033121e 0x2b8c3058e9d110e 0xafc3a642c7942a 0x22444588630d22) (w 0x80c1278e9716b6 0xd7466f83ab03de 0x160c65588890a36 0x212412f85890ef2)))))) (q (q (q (q (q (w 0x223c2d685c9058e 0x183c6a286070c16 0x2b8c2f88a150ba6 0x21f43fe8885110e) (w 0x11aa12fce9d0c42 0x172415fc5ed1bb2 0x146c2c28c0d0372 0x3a744438ae3142a)) (q (w 0xcce67e83d8858f 0x12fc2cb874f134e 0x308c1368ddd1116 0x296c447879110fe) (w 0x183c2d685c90b86 0x3a744438ae3142a 0x243c6fe438f87ba 0x221c14a838f0c0a))) (q (q (w 0x218c105820502d2 0x3a744f988890632 0xe3e571825f142a 0x12d444782ed0df9) (w 0x33f44408457141a 0x220c3da813d01ea 0xf7417f86050902 0x27cc444831910c6)) (q (w 0xc743ec8a151d3a 0xcca176cae304be 0x12fc272871b0daa 0x308c0b88ddd1116) (w 0x223c609879110fe 0x17242e185e114b6 0x13e41c7884905da 0xc644f985851112)))) (q (q (q (w 0x3a7430782050416 0x2b8c443825f07ba 0xb1c66f42ed942a 0x146c66f42c785da) (w 0x97c163858318ba 0x97e5718a151d3a 0x146c2c281b9057d 0x97e312825e857f)) (q (w 0xb1e28d8cbd0b15 0xbb61af84ed19ed 0xd7c150863d0891 0x13242d384f504c6) (w 0x3441ae8c3f084e 0xb6c5758849146e 0x170c15d81b90366 0x158426d860f1c1a))) (q (q (w 0x158c66f851b0aaa 0x3a74312825f15c6 0x21fa199c457142a 0x155444583dd1a5e) (w 0x269c12f8ae31d3a 0xccc4478c070dca 0x3b9a1c7c4570c4a 0x16b40d8859509de)) (q (w 0x29941c782c70b16 0x146c4458c070dc2 0x115c50a856319be 0x97c74e85550986) (w 0xccc447840715c6 0xbb443f438f8c4a 0x220c19984c3071e 0x158c66f851b0aaa))))) (q (q (q (q (w 0x285474e825f15c6 0x18943da86251102 0xbb63738c0684bf 0xea2199c40708fd) (w 0x1c6e9438f877e 0x34442443bf8016 0x2ea474344b58f6a 0x148e00483a8899b)) (q (w 0x130a2c8c56317ed 0x146c507842d17c2 0x15f62be85ee885b 0x290c35989a117e5) (w 0x1e54745824f1062 0x2cac4f9838307ba 0x21fc70485631da6 0xaec2168e3b04be))) (q (q (w 0x42469346039876 0x1a36203844a8c7b 0x222348c5550065 0x50c72f46d3924a) (w 0x14d41de89c28e4b 0x1ee46c18b528e9b 0x182c41884810656 0x16247048c5d049e)) (q (w 0x392c43347799d32 0x219c035833f0d56 0x4ec2dd82ff0632 0xaec30687b90fba) (w 0x158c2f285e90a32 0x1e524b9ce991c12 0x341c59588310e4a 0x8ec0ba8c8e933b)))) (q (q (q (w 0x35b429783b10226 0x1ac5188727039a 0x1f743c387668227 0x20c41278b2b172e) (w 0x12fc2cb82690226 0x1aac522899d1152 0x17c403589311372 0x5d60f788030ade)) (q (w 0x1dea134c24f19b1 0x165c2c582630bc2 0x1e54522825714b6 0x22a425f87251372) (w 0x20c419588a5133a 0x5d4433831904d2 0x17242e184cb115a 0x382445389730b5a))) (q (q (w 0x81430541759d32 0xec62b18a831d2e 0x38242b180330ef1 0x17b428c88a51d32) (w 0x180c43f81750576 0x3b04389452f84be 0x44c4dc88311562 0x82c18c886700d6)) (q (w 0xec445484bf0a5e 0x18dc28c872306ba 0xaec16982cd0bda 0x15bc2f885d302ea) (w 0x229c45288031146 0x132c45685c903de 0x97c43f89730b86 0x44e3018e991c12))))))) (q (q (q (q (q (q (w 0x5d62cb8a451371 0x227a089c1130f71 0xaec2718b4f0882 0x2ac42f285e909f2) (w 0x165c2cd85ad1372 0x26e452288a704da 0x44c43f884d0652 0x1ee2297c25f0c06)) (q (w 0x17bc15d833f0276 0xc6c70487dd0a36 0x17be30482ff0632 0x2fb44508407113d) (w 0x21fc194825f0b5a 0x1c96089884d115a 0xbfc7588c6b0c0d 0x382c6f08831067e))) (q (q (w 0x146415d84e50d82 0x17bc2f285e909f2 0x22b429788670e4a 0x26e455888a7114a) (w 0x24c43558a310e4e 0x44c43f884d0652 0x39f2297c25f0c06 0x14ba2f7c1130b86)) (q (w 0x229c2f788ad097e 0xe3c542452f8c06 0x2a0c2aa853500ae 0x28922f7c52f1152) (w 0x34b452d82351d16 0x814704851b1d72 0x17241c7860b05fe 0x2a0c29a80570bde)))) (q (q (q (w 0x213443f8329114a 0x22a42aa825f0226 0x18346f040578a5e 0x146417f833f160e) (w 0x283c2e18d450576 0x15c2658be113d6 0x1aac29788a90aaa 0x213443f83291262)) (q (w 0x15e12f86030226 0xb6c297c1850e25 0x180e11f863a8bdf 0x13b65b5838709d9) (w 0x2fac4f48055071d 0x369443f463b8dd6 0xc245558d728e4b 0x1e1e2488b368ef3))) (q (q (w 0x28c2451c6e70895 0xe645644973991a 0x2e0c54682610dd6 0x266c042825f03c6) (w 0x341400b81070212 0x22c087847c933b 0x1ad432886ef0682 0xe741eb86d70d9e)) (q (w 0x97c682899d1176 0x22f41f5808701de 0x4043ef88811caa 0x102c35c410f802e) (w 0x32e402d805f0916 0x22c046847d08fe 0x281432886ef0e76 0xe741eb86d70d9e))))) (q (q (q (q (w 0x2b544ae88bf1176 0x2140878c990322 0x4243ef899b0022 0x22d472a8101020e) (w 0x5c12f8897100e 0x22f41f580ef1102 0x74c10f8089188e 0x7f40d5862f0cfa)) (q (w 0x22c04682ff0516 0x1a1c32883410686 0x97c40388b50d6a 0xfac2b782e11102) (w 0xe7445d839f002e 0x1843a0890880b7 0x58c33586450e66 0x17e10083430516))) (q (q (w 0x22a030ce77043d 0xd0c32781ad00be 0x1a1449186ab0682 0x14f44ff883300c2) (w 0x16c3a38cb90af2 0x220412f8807116a 0xe6c1cc801707d6 0x39541ce88bb073e)) (q (w 0x2f9c2f6405b9102 0x2e84318405f856e 0x39441168c5909d6 0x295c440406183c6) (w 0x43e565877e8117 0x18c20d5c487096d 0x144c2c541d3862e 0x806535834283fb)))) (q (q (q (w 0xb1c22683dd0975 0x255c2e18631141e 0xa41b8440b8116 0x191616e85ec8917) (w 0x2202328c9f304d1 0x29ac55b466b8486 0x1a162e18b608cfb 0x1db427a46b985ba)) (q (w 0x84c107832e8d9f 0x6244b58c588e83 0x213c045867c8e8f 0x8bc75e822c8edb) (w 0x10de21b84b89213 0x19ae04582ff0cd5 0x213c44080d91065 0x22cc2438c3481b3))) (q (q (w 0x24c437e808b113e 0x350c3b649239186 0x26761fa84b892d7 0x9d24e1ce130549) (w 0xa7c15282870146 0x91435a8699067e 0x27fe55b86110492 0x27fa50ac1e31d61)) (q (w 0xb840458807116a 0x292e1f384ba93ff 0x11c4278a6b13fd 0x27fe4408d0504be) (w 0x1a8c4dc82870c71 0xcfc1a181f70492 0x22d408589310d56 0x17c4170808b100e)))))) (q (q (q (q (q (w 0xe8c244847c8c73 0x1eec06686331166 0x3bc4278897100e 0xa94131826f05f2) (w 0x28c44d486ef053e 0x92445d81631372 0x285417f81f70616 0x22d4355833f0686)) (q (w 0x18e43ef808b100e 0x341444089ff0bfe 0x11c42780d904be 0x336682825f1262) (w 0x248a1d1c5031429 0x33612f8d05019a 0x22c44f8df11165 0x18ce5d782328bff))) (q (q (w 0x213c04582ff14e1 0x97c68286ab1102 0x10de21b8b528c73 0xfc61f884630975) (w 0xc2c31b8437092a 0x352419f8249048a 0x201c45a87bb0586 0x97c427808b112e)) (q (w 0x1bf435588811a0a 0x52c0408136892b 0xa1c5a780c70202 0xcfc12482450d46) (w 0x1f7c3dd82c31a92 0x22c40388b5092a 0x11c06c82e1109e 0x1aac4408d0504be)))) (q (q (q (w 0x34644ce44958be2 0x12543cb824b07ea 0x1bf4440825f0116 0xa3a1fac6390e76) (w 0x924122843707e2 0x1eec1618d490342 0x22d41fa88c30a7e 0x213c0458897100e)) (q (w 0x2204682825f019a 0x24c43b586fd0d56 0x1db20d0c25f1a0a 0x8d44408d0504be) (w 0x11c0f1822d048b 0x68445d80cd02e2 0x22c55340cd81b2 0x2a0a0d0c84f01b3))) (q (q (w 0xe74459424983c6 0xa3e3bf8a890a5a 0x2e4a0d0c1a11101 0xe1c24543f18352) (w 0x6240fe823109e2 0x75431883f58a26 0x22c49886ab1d62 0x8d402380cd117a)) (q (w 0x2204682861d0342 0x38c221bc5d313a6 0xbfc0e2852b0a7a 0x1aac544833f1d62) (w 0x22e425f89310efe 0x341444089d3086e 0x174c30e81a1046a 0x22ec45f88b70116))))) (q (q (q (q (w 0x11c06688bd0492 0x14f44bf85848343 0x10de0e281d50a56 0x22c21b8a6b1d61) (w 0x1aac4408047109e 0x34143bf8a891262 0x10de06688bd04be 0x1aac21b82350401)) (q (w 0x22c45c84bf1262 0x341412f88bb109e 0x194431842019102 0x68446082011ae2) (w 0x22f402388bf0492 0x2f7c5b641a1819a 0x2e7a100c8c10a1e 0x92646085e306aa))) (q (q (w 0x92421bc7751875 0x22f446081a10402 0x371c14f4201819a 0x1aac35689c113b6) (w 0x341444089d30686 0x13bc2c58171046a 0x14dc29e884f0116 0x33445e804703c6)) (q (w 0xbfc4e98a548493 0x11c27c857f19ae 0x14f42e980cd117a 0x122c27682488917) (w 0x174c02381e30a6e 0x38d467242498c26 0x2a9c440448b8b0a 0x1256427808b046a)))) (q (q (q (w 0x274c2ec89191d61 0x122c27c8d051102 0x22f4023808b092a 0x230c30985d3019a) (w 0x2522278c8c30492 0x174c68289d31262 0x15fe5d782308a5b 0x75424a87690c61)) (q (w 0x8042c0824909e2 0x230c06688bd008e 0x13e429642018342 0x11c0f181d519ca) (w 0x230c30980cd117a 0x5a41d18ce48493 0x22c124890918ae 0x184c06688bd008e))) (q (q (w 0x274c4408d051186 0x8d406c42498ba6 0x68442788810492 0x8d472140d98402) (w 0xde614b83788493 0xf741cc8ac9113d 0x34f42c5806d0a76 0x22f44848c57045e)) (q (w 0x34f431843a3819a 0x9241d181e303aa 0x213c12f8d051102 0x68406688bd008e) (w 0x36606c88c10402 0x18dc3618363113d 0x14ac0bb85470a8a 0x1c6454484e309ca))))))))) (q (q (q (q (q (q (q (q (w 0x339425f877f09f2 0x7140f181d51176 0x201c45a80470746 0x33445e884f112e) (w 0x97c2da85b71172 0x230c2d788c11a0a 0x80406c88810492 0x36645f884f0342)) (q (w 0x36426180610995 0x18606688bd008e 0x1afc077848f08f9 0x9bc20b82fd081a) (w 0x1b642cb859504c6 0xe04284871d0e42 0x225c45a85db0bb2 0x23044e984610732))) (q (q (w 0x26b452489171342 0x1aac35786b3085a 0xf741de83411676 0x8d412f88810fbe) (w 0x399417f831b131a 0x18c45ad819f0a26 0x22dc427808b1a12 0x12f40308d43117e)) (q (w 0x11c29c84cb09be 0x33445e84c30aaa 0x8d427c891a81b3 0x10b20bbc5890b06) (w 0x15543058cdd121e 0x130c2658513131a 0xbfc540889e8343 0x22c12c87970342)))) (q (q (q (w 0x3994440825f116e 0x22f403088330c62 0x7740e284cb019a 0x366261804701b2) (w 0x17f2100c2cb126d 0x230c29e8b3f0fa2 0x3932124c2ff04be 0x2f745278363886e)) (q (w 0xe8e460838313e6 0x9241d182c516f1 0x97c265808b05fe 0x25dc26942499102) (w 0x220442782c50116 0xe8e1ee80d90b02 0x5dc1dec53316b5 0x22c16285810746))) (q (q (w 0x924440825f0986 0x22f40308d4301b2 0xe8e023884f019a 0xe0a206cb5b008d) (w 0x10340ee8533149e 0x1846a182490986 0x23041b18047109e 0x22f426580d90746)) (q (w 0xef41c1440d819a 0x130c265840d17ba 0x1846a180d90492 0x11c42780cd117a) (w 0x1aba06cc3a31182 0x8d43b642498cc6 0x1844b543a38b16 0x3b0c4bc8bb2877b))))) (q (q (q (q (w 0x22d424b87bb0586 0x10364278897100e 0x17243048bcb0af9 0x8ec20688c31296) (w 0x296c4198d430116 0x120406688bd116e 0x24c4355876d089a 0xf74045893b0a9e)) (q (w 0x103644080611a86 0x4a20bc7d10a9d 0x190c11e897b1a92 0xebc1bb86c31102) (w 0xf642a7893b083a 0x10343cb807107ae 0x1aac32586fd0daa 0x22d444f893112d2))) (q (q (w 0x350c427808b112e 0x4e1ee80611066 0x26340ee81bb0c61 0x22f40238a8304ca) (w 0x14b21bbc0d9019a 0x25fc46043af8b02 0x33445e84f9075e 0x77444083a3081b)) (q (w 0xddc06688bd008e 0xe8e00980611a86 0xef411a840d0b15 0x22f465f801306ee) (w 0x220406c83a3019a 0x22c11a867c81b3 0x22e40fe863086ef 0x162427c85631b32)))) (q (q (q (w 0x22f442783770b16 0x22ec00988bf019a 0x350c06c877f0e32 0xdde44080611066) (w 0xebc6cc8a111181 0x22fc066884f09f2 0x350c3bf87191066 0x8d41de406180c2)) (q (w 0x22041bb80610b16 0x33445e80d91176 0x43a009c25f0026 0xa3c44f4061873a) (w 0x22ec7288cd7038a 0x97c303853d0aaa 0xf744a584d281b3 0x15841ae851d0b16))) (q (q (w 0x16b446088b70116 0x39447188e510b8e 0x22dc4e980d90c62 0x22f468280470026) (w 0x243c16340d9819a 0x39fc318810f95d6 0x22f445b80d90b86 0x102a06cc013019a)) (q (w 0x383408782bb14ee 0x97c45b808b0a36 0x274c5bc428f9102 0x22f4009828f06ef) (w 0xbfc12f8047019a 0xa3e68288810116 0x274c2c28249067d 0x16b42e186011182)))))) (q (q (q (q (q (w 0xbfc3188e51051e 0x33445e808b01b2 0x2204682825f0026 0x12e45048e4481b3) (w 0x1e5c0388b43047a 0x245c32689a1113e 0x1acc1ee8a5b140a 0x5dc35586af0d62)) (q (w 0xc6c300833f0fbe 0x22c44b88b505fe 0x157a124c5ad116e 0xf7452d8797134a) (w 0x22c30581770902 0x296c2c54177916e 0x157c1a18797046a 0xd7428e8503051f))) (q (q (w 0x274c12481770ac2 0x16b42e185c71182 0x22f445b884f0116 0x97c0238013019a) (w 0x36441988811a0a 0x22c1474249833e 0xd7428e8503116e 0x181c30483c9116e)) (q (w 0x7f456f428f9066 0x1a641ee8235053e 0x98c308854f154e 0x22c14784290b4e) (w 0xa3e41986090902 0x43e45b810f1181 0x182408782c5051d 0x43c17f8b78821f)))) (q (q (q (w 0x33445e801304be 0x3414440808b109e 0x274c28d8e0c821f 0x18c4124810f0576) (w 0x36400980cd117a 0x23044e9817681b3 0x35142d685c71066 0xc642b185bb04d2)) (q (w 0x33445e884f01b2 0x341412f80470026 0x146c1bb40d99102 0x36446186170116) (w 0x43e44080cd117a 0x185c04585031605 0x74c3ef88811186 0x213c440810f14d6))) (q (q (w 0x341417f804701b2 0x185c4a58944821f 0x341427c80d91186 0x1f7a0bbc9d31182) (w 0xa7c58182631046 0x1aac34c8881083e 0x22c0bd89310c22 0x3644618617109e)) (q (w 0x2844682810f008e 0x18c20e9c0cd02ee 0x146c0e9808904d2 0x11c06688bd02ee) (w 0x2892087cd05021e 0xf7420b41778116 0x230c30b808b0b16 0x43c06688bd01b2))))) (q (q (q (q (w 0x74e4278331048a 0x2e0a124c55b0915 0x28b44be4269820e 0x8bc0138269184a) (w 0x43c12481e3045a 0x33445e801301b2 0x11c0e98833048a 0x11e09c8a248027)) (q (w 0x33603580b3108d 0x36622784530d85 0x2c52087c5b90e71 0x1b0a0e9c6ab0eba) (w 0x1b8a122c3e507c2 0x276460242498c42 0x3982134c4570976 0x2a340ce428f8c2e))) (q (q (w 0xe7405243778466 0xebe58587388747 0x13a21deca6f0885 0x314a0bec34d02fa) (w 0x61419343c9898e 0x82c102881087c3 0x64461043e187c2 0xf860c88dbf07c2)) (q (w 0x82c19343e5856e 0x7841f0822d19fe 0x30521f2cd9307ca 0xadc5f886dd010a) (w 0xf861f283e111ba 0x39d21f2cc95143d 0x36c06e86dd1b7e 0x20c0ae440b87c2)))) (q (q (q (w 0xf8420582af0466 0x5740f0852482bb 0x3184603415d87c2 0x21e4162886287c3) (w 0x10365ae86108817 0x105e0b48563145d 0x87220ec26d05e1 0x94c62c441f847e)) (q (w 0x78469882328853 0x372c0c282b304ee 0x61415982b704ee 0x118606d8bf0886f) (w 0x30540f08085001e 0x6143cd843719fe 0x21dc0688268801f 0x17f221bc86b0f66))) (q (q (w 0x6ec4c6447d860e 0x8fc2bd448b84ca 0x108618d8420891f 0x208a24ac147111d) (w 0x79c66a44978636 0x14261f3892a89e3 0x17e219bc90f066d 0x37bc29083530726)) (q (w 0x93c3b1451d84f2 0x14b6734822d0a43 0x227a0bac4bf02e9 0x22b445488a71916) (w 0x115c3c245459142 0x156e1b3868c8a8f 0x223c2afcee51101 0x16060ee85388afb))))))) (q (q (q (q (q (q (w 0x16322dac0dd1935 0x260401c856107ee 0x14b201cc1c3072a 0x32a43f343f783c2) (w 0x2c8472d8dda8b8f 0x3b145df85888bf3 0x3354109820b0256 0x16d40ed80030382)) (q (w 0x28cc6f7851b0ec6 0x20d231cc2790556 0x20cc41e883b187a 0xcac09346439082) (w 0x1e7414d87968c97 0xa6c51084468c9b 0x18e410882fa8ca3 0x76c28c810908d6))) (q (q (w 0x37bc28d87630b6a 0x18e613c82ab1466 0x85610682150b11 0xe9e09a83a700b1) (w 0x198e341864b182d 0x4245df8215074d 0x1d8c2da81db197e 0x132c5198def0a36)) (q (w 0x376c1ab827906c6 0x85615586390bd2 0x1e4032812b0721 0x8543b180030b9e) (w 0x28cc13c8def0a36 0x2202032c5b50556 0x1514328808b0682 0x24c44e58a450d56)))) (q (q (q (w 0x97c321864b1372 0x13d42658a83042b 0x31c17d82ff17ce 0x1c432643a7889a) (w 0x2914343821f0a8a 0x190c32589b90c22 0xbcc0f381a11682 0x8d412c83a7038a)) (q (w 0x97c2f3844d0072 0x19431e851b1d32 0x98c51983f70212 0xabc15580c704f2) (w 0x25a201cc5b50006 0x2562032c25f0c96 0x97c32589530956 0x166425f8a20843f))) (q (q (w 0x8521d3cd890b2e 0xfde11a81bb1b2e 0x70c218839508d5 0x207a2e7c5ed0bce) (w 0x177c2358b6106ae 0x7411f89648c73 0x190c10a864b1d46 0x29141d3421584be)) (q (w 0x198c04489b90cd6 0x16b410a8a5f13e2 0x173c28f86390bd2 0x97c17f831b07ee) (w 0x9041f3857a842b 0x291439d80910a8a 0x24c427c81c10376 0x198c6cb80891372))))) (q (q (q (q (w 0x1512048c25f13e2 0x259411f8a45127e 0x192c751801d1372 0x12409080910c86) (w 0x25b412f821505f6 0x22f2048c4c30006 0x1514328808b1cd6 0x1944dc86e7148a)) (q (w 0x85612f86430c96 0x87c20a80910c79 0x17a404484f90b5a 0x297c4f886631b2e) (w 0x3bcc4b68215089a 0xc06381350256 0x1052048c4c30212 0x8564f88a5f101e))) (q (q (w 0x9dc13c82630121 0x16d401c82af0556 0x249a048c2ab1466 0x97c33181470a62) (w 0x20d43d788330112 0x5da10fc4f11082 0x5de11f864b04be 0x365a1d3c1471029)) (q (w 0xe9c602857b09f2 0x1cec3738ed118fe 0x5dc121893100ca 0xbfc10f864b047e) (w 0x16620bbc25f09e2 0x1b9c522857d17ae 0x220c20380651372 0x223c0938881105a)))) (q (q (q (w 0x30120bbc25f02ee 0x22f403286e713e2 0x5dc47e88cd107e 0x9e413180911436) (w 0xe415782ab018e 0x10cc06240918b6a 0x9dc2fc81230bd2 0x240411f889282ef)) (q (w 0x9061208ab6843f 0xd8e15b83630335 0xfde16d851b1bdd 0x2f6228fcde516dd) (w 0x27cc09b81390a06 0x321429c84cb00a2 0xbec497810504be 0x15f6325810903b6))) (q (q (w 0xe641ce85391079 0x198c2038935135e 0x20d441888411066 0x31922ccc25f0112) (w 0x13e4282821f042a 0xcfc15d8def06c6 0x2894355873b0ed6 0x5a4325825f1262)) (q (w 0x1e41c8421585fe 0x87e00181391cda 0xaec15b84eb1bdd 0x854642857d0996) (w 0x20442cc801d043e 0xbec3f7821118e2 0x5a40ed8105125e 0x9e408480030122)))))) (q (q (q (q (q (w 0x147c15b410584be 0x9e43b182db07ee 0x285c08282158122 0x4dc09c854e820b) (w 0x16640cd864b1bae 0x14742c483dd02b2 0x31c43f7892f04be 0x5b40b48a6d05f6)) (q (w 0x24415b8279020a 0x87e13b81051566 0xcfc19e823f1d41 0xd8e17f89f30a06) (w 0x3a3c1fbca911da1 0xcfc2a28c7f0116 0x24c44dc86ab148a 0x192c1b184cb0a6e))) (q (q (w 0xaa41168599003a 0x31c43f7821f0576 0x24bc17d8a6d05fe 0x9e40b6816904c6) (w 0x340c63f421f84be 0x115c57943639d1e 0x2bca275c8b30f7a 0xd8c2758d0314be)) (q (w 0x26e437a8a450a8a 0xd8e12f864b00ca 0x20cc3e986631a3d 0x140e04488351082) (w 0x8cc62582a916dd 0x24d4281450584f2 0x132c62983630a0a 0x3bc082827904c6)))) (q (q (q (w 0x87c08087ef0266 0x3b440c38c7e86c7 0x22c49a801d0c96 0x36245a9450584be) (w 0x22f228ec1870f92 0xc4c15d862916b2 0x230c3ef889f1566 0x147c28e84ea8a3f)) (q (w 0x1414281801d0c96 0x4cc3f78363143e 0x9dc10f80ef0202 0x87e12f8279020a) (w 0x36246c38a911b05 0xe8c45c436395e6 0x22fc44f851f1176 0x7432584eb06c6))) (q (q (w 0x129a1d1c7ef04be 0x20cc41e8663080e 0x22441a88311082 0xe8e3f7825f0746) (w 0x3a3c00e864b07ed 0x31fc6f0808b126a 0xe8e12f87ef0746 0x227c45d8ea90f2d)) (q (w 0x13ac1b18897100e 0x2efc2c4824086c7 0x5dc09182bb018a 0x7432583630902) (w 0x42c12f827905c2 0x9dc090814b0272 0x20f476a878a8247 0x20c442287f1105e))))) (q (q (q (q (w 0x4e40a58123106a 0x7741d1810b0242 0x75410482070406 0x87c0e282f305ea) (w 0x41413b82e104be 0x78c29b412184f2 0x5de30e89288247 0x360a10fceef096d)) (q (w 0xd8e4f8824187ce 0xf621d1c2db18c5 0x6cc15143f787d6 0x13ae0c68b06894f) (w 0x25b40018c951a19 0x383417745038326 0x10c451b846a8a0b 0x112228ece4d1876))) (q (q (w 0x49a28fc45701a2 0x347c3e945458652 0x1ac41580ef0202 0x16666058bb68afb) (w 0x25722dac64b1061 0x6445fa45cf8e7a 0x1ac433810718f6 0x38222fcc5b513f6)) (q (w 0x16d42fc85511a2e 0x17e6035886713f6 0x1ac4338d330b69 0x201408382770572) (w 0x1ac43385f9010a 0x1cd22fcc9fb0b6a 0x27d40f088d70ce6 0x16d410b85f90006)))) (q (q (q (w 0x1ac43388a513f6 0x219c0f082328bf3 0x36c40289f500d6 0x85c4fd85f901ba) (w 0x4240f08c730b6a 0x17e406e80db100a 0x1ac2da89fb10ce 0x33240c2868a8b6b)) (q (w 0x187604882b68bf3 0xbe017802d15a9 0x27b211cc0270471 0x8142538629960e) (w 0x300c0d9827915ae 0x18e613c82b50572 0x222c4448175111d 0x115425b417584be))) (q (q (w 0x187630e82b28c87 0x1872326c51b0b15 0x2f6a0c5c18b05b6 0x18a4151465189b6) (w 0x19ae4b180888c53 0x168a339c1091ac9 0x14c45a4467d8b86 0x1a2e5e28b488a63)) (q (w 0x386230cc61917c9 0x75c76d468d8c46 0x1b8e0a58edc8dbb 0x6aa38ec33112bd) (w 0x97c00e41ab8c2e 0x1cf63108a4a803b 0x16d23b4cb350b69 0x14566476d9a46)))))))) (q (q (q (q (q (q (w 0x1e6e3098ac48eeb 0x1d9a1dcc6210771 0xcac20f476780d6 0x48e3a08122883f) (w 0x2d2219bcd25066d 0x278c01946df8dbe 0x1d063a585b48067 0x16d23a5cd290b69)) (q (w 0x122c49047d194a6 0x203e69d85b48917 0xfc2408c61516e1 0x34542da43f189a2) (w 0x20ae46c85b4902b 0x2c8a30ac61512b1 0x184c6f548318c2e 0x15862b0860a8c27))) (q (q (w 0x3bca427c6231d91 0xcac59248a58212 0xfd612983f4916f 0x5d20d0c4d70341) (w 0x18942b94175824e 0x22ee0b48cc48ae7 0x882301c6230c05 0x97c1a042218656)) (q (w 0x188e0f1822e8683 0x2cc2198c3311975 0x188473548d99d5e 0x229604188a48c43) (w 0x180a45dc24d1175 0x121c3b946038656 0x237628b84c88ee7 0x5da48dcb91088d)))) (q (q (q (w 0xc64583492188aa 0x1392494c6091247 0x27c13a492b89a2 0x8261048a2e813f) (w 0x2a13ac2631cb1 0x38b249acbab17f6 0x24fe23f847901de 0x1fa24a4c1710c39)) (q (w 0x77462949538c42 0x8f43b7878492b3 0x296c00b8e6d144a 0x5b412f85c5003a) (w 0x82c2c483dd05fe 0x205c5a4896f0426 0x11aa3b7c9f302d2 0x1545ce495f987e))) (q (q (w 0x10cc49d8139023a 0x257c2648539129e 0x11344b783dd04be 0x844102816d121e) (w 0xc8c109820b0b12 0x17a44f98169102e 0x1dec09085190ede 0x1d92090c9f302d2)) (q (w 0x2b72090c1210426 0xc6440b89eb066e 0x27cc10581690242 0x286440241218426) (w 0x2bec6bc43378d96 0x81411686dd0322 0x35e228cc20b0242 0x134116819101b6))))) (q (q (q (q (w 0x48410582050072 0xad408281588073 0xe609083190072 0x28644388c810d39) (w 0x11ac08e83230226 0x4b45df83fd0f12 0xbfc12f8e29002e 0x5c4382821113e6)) (q (w 0x814625806d045a 0x16241ee858509f2 0x98c109820b0242 0xe414180ad016e) (w 0xcda01cc519056a 0x1b40418c9901b6 0x64427c83dd0072 0x312c2c2858902e2))) (q (q (w 0x27cc1058121045a 0x220a01cc213040a 0x97c46588a11d26 0x44e22b870c809b) (w 0x115c20a84870f79 0x3b7a08ec4bb0972 0x24d2090cd5514fe 0x14e2191cd0707ea)) (q (w 0x261c1278589173a 0x8ba19bc55903b2 0x160a28cca7f1ba2 0x155c3a685891c72) (w 0xc8408f43c18782 0x1ecc16b88788643 0x24d40ec89088aaf 0x146628c8c528e9b)))) (q (q (q (w 0x8ca3b2c1b1164d 0x234a3b7c9ab03ae 0xb7c5ba477b9b02 0x102e2058846921f) (w 0x22321e0c3c1171d 0x222444887b50a12 0x188447f450990fe 0x39fc1098adc929f)) (q (w 0x25ae0e6872892bf 0x38ca4bfc2511671 0x37d42f782b30376 0xb224c0c18502d2) (w 0x61473487130a66 0x6ec2c142c984a6 0x399c38647138b12 0xf6a4c3c8a11162))) (q (q (w 0x22c24cec7291822 0xc4c43d49a5890e 0x24024e9ca230fae 0x22824f1c7cd03a6) (w 0x14041f849a5934a 0x148612985208a03 0x58c59482d30685 0x58e23386bf0d86)) (q (w 0x119e29a86510a75 0x14d61ec85f31451 0x27522f9c1451275 0x12f4265859b04c6) (w 0x3443e149eb8b1e 0x12dc75384b293db 0x111c4f6885693eb 0xf9c43f49ed9772)))))) (q (q (q (q (q (w 0x52c3c749fb911a 0x157451f8d4493ff 0x1936129864c9413 0x286605c80b71325) (w 0x288639e89d91771 0xd720d3c37b034d 0x25822b0c6c10ac2 0x14ba0f5c05303d6)) (q (w 0x10e4738452f84a6 0x393221cc11f05f2 0xd9c5e74a238b5a 0x28b6028838e9453) (w 0x2baa1c7c38f0a71 0x28543354a2f8b86 0x19ae12f87b50f8e 0x220a50ac45b03a5))) (q (q (w 0x82519c7bd0586 0x77c3e14a4b945e 0x23d2527c7bd0f92 0x1ef2529c8cd00c2) (w 0x22cc44188d11266 0xbc1b8493384be 0x2f0c0df84f4805f 0x81c4b04a55831a)) (q (w 0x253c45742078422 0x2040a487a48423 0x26124a7c139026e 0x2bcc49d8da30912) (w 0x643238076930b 0x1bf450283d71a5e 0x1e0425c80f301e2 0x151c25b4019873a)))) (q (q (q (w 0x388c3d140f18f2e 0x17ec1ff84070b5a 0x1bfc4d689db08f2 0x197c07840f38dfa) (w 0x1e3c3cb80f30216 0x1e441898d6300d6 0x3c61ce849104be 0xb0461880c90c5d)) (q (w 0x1cc19840c9857a 0x34c70d40f38396 0xeb41da85288663 0x6b40d184e4875b) (w 0xe0c1e38b0c876b 0x28bc70f802089cb 0x71e24f81c68043 0x1ed2294cb531b65))) (q (q (w 0x38da317c7a90282 0x14a63178529028e 0x191e43984bf10e1 0x24ea32fcd4710b1) (w 0x73438e46ff88aa 0x864af80208e3b 0x1e066248d6f06b9 0x1a7a4c6c6911319)) (q (w 0x24062469f873a 0x17ce1f485f2818b 0x231446f89df1169 0x24efc4d5099e) (w 0x295e14480a38146 0xadc15c81bf0ec5 0x1b9c2234a6b89b2 0x1e44254888c94db))))) (q (q (q (w 0x2e405a86388953 0x2d613c8aef1cb2 0x6440ea824f0459 0xc961928c468173) (w 0x14e17f805313a5 0x1bea538c5590a71 0x1cf237dc0db01ba 0x1a7a4d1c9631346)) (q (w 0x1a7e43c88f914ea 0x121c58c80a908f1 0x15c45838ca08153 0x146c5a385ec94ef) (w 0x1ebc3b8884294ff 0x1a8442147718fa6 0x20fc4d6850f0ed6 0xe74248881108f2))) (q (w 0x17c441e87d3144e 0x216c1298e3e8d43 0xc9411888590ee6 0x4b40958d17175e) (w 0x356c42a83130252 0xcb442e80b3124a 0x49c19485f10b6a 0x1503)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125355869667463),(5,125355869667467),(6,1040456873416163496),(7,6899906538517791113232),(9,1491030),(11,1523798),(12,11693206313754377352113341563175231762949076131856),(14,12281446447),(15,4722848421910810181674),(16,1139547611231650008),(18,824254950485975175),(23,1094484673970004151),(25,1139540462124204220),(27,954875282531164297),(28,9187564020133751349421),(29,119308287025286),(35,5940428088225068187696),(37,138555109113945),(38,70727473515105990843162656),(41,76171292577585963893006397),(43,1139547611097399374),(45,2292137616294608742198304535879694),(47,9187523493234663153830),(48,38689611206323248063561770),(50,3506223),(52,5973401664),(53,516155),(63,1040428282691068039),(68,11677450286),(69,704545),(72,1121499123834839191),(73,129758144053323),(79,2312442300355490579888528234397717),(81,1338782651207984607975840772341766),(82,38689869460746876731506730),(84,57491646344225522674726174636533432326),(85,136351924822074),(89,102816552321087),(90,133605830910135),(92,8892172917275381571719),(98,14228299915),(100,528168413846539287180160827843960281284642),(102,100066296062006),(108,15052993573043837698114),(120,356564514194065579107529498640),(121,38689426612764127604891659),(129,842259452384034902),(130,9298280512273448853643),(134,1121523865060974759),(135,316944992623171196288982704190),(137,4612095893826395439129),(142,12987642805372205006880),(144,1058470169796796585),(145,1058470169796796589),(146,9335174031210079256745),(147,524351),(159,10470162465),(167,80273610948643),(172,6899911046515867697290),(173,94018043199622),(174,1080966727188471920),(175,124804368777350),(177,131646793073555944723233504734770078373673784334724770425716621344),(178,92918531571846),(179,56826413437437686706446470),(183,194621209362531),(185,1099011914909302966),(186,8929278100439850025010),(187,4464634533977927385120),(190,886472062269703258505560317959),(192,10846928735012546469894),(193,10847144912192706764806),(195,38689869393186286123597850),(197,1121499123834757255),(199,2892087),(204,819750800968704134),(205,1035923583082487942),(206,1035927981128999046),(208,9335142504913243177129),(210,7302553858654636807934968194465862),(211,25942769225122153660669548427196984680334556897306),(213,1585335794418778144),(224,15637487750),(227,1139544310683238557),(228,487304290122605574901487157182466651111458),(231,1504253408134668358),(232,102816552280127),(233,8356949506672030896337829201444889),(239,316947410474810426097557692478),(244,837765199746654346),(245,73450877464594764998754476),(246,1053944578930204810),(248,73450729886136926427553966),(252,9335137971074227364009),(253,76473745663680668939722921),(254,1085494517749383337),(256,38690090862199910749888537),(259,1094477526070567053),(260,74962293182675219765354664),(264,9150665990447110275104),(266,76171514141193877023252652),(271,38689020824942296810389526),(272,8782736489774992637541603795533838),(274,27506309356490795795062810),(277,76169300293204904636547214),(284,1094477526070321287),(288,7584030801),(289,508942496047685664),(290,123314603015258981840576578),(292,4169360520860974448654),(302,131953275027600),(303,129),(306,1139543212648169648),(308,316947410032070549528281030678),(309,1085496717980688557),(313,503637012723911955489638223225871143288850),(314,133605830574131),(319,102266796662930),(320,133053122240658),(321,133053390676114),(322,8539466439743022005193428015923222),(326,819741454247182390),(327,562993938047434781),(333,38689426653311919024750614),(334,8966176081197418266670),(337,125355869692072),(344,828762948696924295),(351,9187564045974153863337),(355,1121530463808782505),(356,8892389114247288053929),(359,139104597016669),(360,12987642871346728271904),(362,9298212957725321977899),(364,126450683027543),(369,8929061902373466005673),(373,1414163272303001642),(374,15827824379233628250182),(375,76171514199765411257778348),(376,576493191252230170),(388,9150666051479267508390),(400,76170444040871572367687828),(401,1085496718316552367),(402,76170997447705630625464474),(403,131952939434096),(406,12483739711),(407,1058449279075877039),(408,93694961032858202682998803),(409,12765664862997775466522),(411,132506923163821),(416,11806208975238779502624),(422,194621209395299),(423,14794739153262386675778),(426,9298280542513911234761),(428,16980418716),(429,9335169496821240537242),(433,16106856529),(437,846849518089030855946956030024),(438,827042477460455760500823244872),(443,8486322025257252274310),(444,59822521210098784730594229708680224808),(449,1121528814205984944),(453,824254950418817166),(455,1062978719508152458),(456,53198934889708114599313542),(459,1139514620849135674),(465,9187573050422951600297),(466,7383693401798483610300883088785451),(467,62127843319841),(470,1630361895557537869),(471,2596413379569055351506290824839247),(472,9335137998015013953709),(474,1612345298024603689),(475,1040455771153162409),(476,1855545174051389472),(477,126941195970631135958482956),(478,465522895143708307142464802077541291606022),(479,1026916933852004494),(480,1139543212648333538),(481,309519165923766788373600247825),(484,1094503917570834570),(485,563013731203137596),(486,53199119357155448965939336),(487,64640729236572871077548868048787881999),(496,34760011924706101771714630),(498,8523413676186657964167),(504,277330306866150144393750085666),(506,1085494518957334697),(507,12322933991431280402446),(514,8633859902864313901102),(517,1116994974383554617),(518,4722645736286467702806),(519,4722776354420362051613),(520,846853145309220565352855535686),(522,16912449625),(523,9335169526511208628397),(524,1085494517279621265),(525,921139219441970303187357696050),(526,4722884429266077171738),(527,11142342363015744405542),(528,139100771664029),(530,127243722573444371188432916),(532,1085494515534741673),(533,75264524628593670587252920),(534,9335174030110903435433),(539,599219198787494473329384284192),(540,74054823865568014175019162),(558,1134955488904462368),(560,102816619479187),(563,129207784521896),(566,2031833),(567,511805950012342414503419243233543486767170),(570,508957341333971006),(574,114852675792881974466060347),(581,9335137998015148195985),(583,111225898279992691584933935),(586,133048557641753),(587,139100771729565),(588,1012665177679282903948303024157),(590,2515266406971510306941989988876316),(595,1026922431410167975),(596,12987588770972836560928),(602,100061397123095),(608,194620672491619),(609,16242262243),(610,1040455772025577647),(612,15705358563),(613,16242229475),(614,16644489273),(617,4464634531778367258656),(624,1666456664482406450),(626,1121528813870227632),(629,1040456320774668455),(630,127558852821201),(632,129205234262155),(633,9150404801458388541468),(640,164715276911536210420766502787198669389858),(641,8523413677836462317741),(642,75264598474125554862129324),(643,111829881506892948957519927),(644,9150666050918639140896),(645,38689020784402751794970641),(646,13282196226605859799080),(648,6715177841166370914336),(652,9298240006267967234218),(654,1121528813870055600),(655,1540278906014588953),(656,1085492866535792815),(657,13691871379),(658,100616790794378),(660,85767813054497),(662,72846193171336169176514726),(663,1085468677548400809),(664,851275993326510126),(666,299615645461855750389538013198),(672,38689795484596856347287584),(673,132505110683753),(674,516151),(675,79170810601488),(678,138555109081181),(679,576511335207518240),(680,824254950418858126),(681,6973711533059362496566),(683,1116994966531817529),(685,103367400792108542871592982),(687,1540294300385411094),(688,76473450448206100000374941),(690,9187564032779745624237),(691,139101979648157),(692,1080994218401956011),(693,1135037413930401964),(694,1135039063399170220),(696,125355869667495),(697,36574175403855696391241760),(702,3529523067207544139358644556120096),(703,69822365957758153963716671),(704,1062978718233223341),(712,1139543211641249949),(716,41209597293359258526589069405590855702),(718,8670987639222433071242),(722,122407096840672632358789126),(724,1085464828720775232),(730,639039),(732,22482518078),(733,1139544862318100653),(734,4237315833064303522959802078134545244209348674),(735,13724936101522781667380),(736,13724936103172250435636),(739,916146356987535491015058538524),(741,9335169527061702738093),(742,136355885498580),(743,71031291808897980530016319),(744,9298276039463032807607),(747,1693423836756484184),(759,1121496924341788841),(761,4722762843071724068881),(764,70730573000523566093295788),(767,193521630494749),(769,34155991687204313848209440),(774,9335151509361906786461),(776,28992077886),(777,37783396492987540009615392),(778,4612208498113751253054),(780,11806479192865622130720),(781,8412562077157583814810),(782,1121499123901980838),(783,626464155262989642046774902816),(784,508955141706596384),(785,1058448728581857422),(787,14351864145614343323654),(788,1094472577530028200),(789,14499438098204019736582),(790,163425615864559321056148537350),(791,10469253144),(792,11544100950),(793,69822365953251805557276735),(794,15089733908562725388294),(795,15089887040847405711394),(796,1094477526070411414),(797,1139539910891806893),(798,1139536062601035915),(799,3547451),(800,316950432973831408656149200956),(801,12987084355170455969824),(802,1121523865061081256),(803,8634112156672665083962),(804,3350799),(805,516143),(806,1121528812326477993),(807,3514641),(808,15906201768),(809,76473745663680668939780263),(812,1094503917570801798),(814,3547417),(815,8634112154473641828406),(816,3350811),(817,11677671487),(818,3514653),(819,3547421),(820,14499591230488700059682),(821,792354169362632175548348235800),(822,14794739135668052885538),(823,14499591248083033849922),(824,3187043),(825,102814740168732),(826,102265051127866),(828,487301465229079083184048208329127470645254),(829,3350823),(830,1139547611231699154),(831,119311039004816),(832,3793251349085214679062460162637838),(833,11677458456),(834,1139547611231658168),(835,3547439),(836,75264303263144142135746731),(837,1139514621251878958),(838,11806425149670160719904),(839,463045192032726535539801505838),(840,76473450479740094089068732),(841,921139219441970303187357958226),(842,76473745654669618575777965),(844,3547447),(845,136350985945177),(846,576493741612089370),(847,41210814413745933865844880046157168666),(848,2609504369779041126043183555847792926294286382),(849,2515266397298923014271456770277404),(850,3350845),(851,3187015),(852,80273610948675),(858,3547457),(859,14647165200672710262850),(860,9335174031209743696040),(861,3285347),(862,136905573081177),(863,14942313105852063088706),(864,1139536064882999453),(865,15052993570294320398402),(866,80273610948709),(867,12064621030353373036610),(868,1094503917570900114),(869,1035908187906162790),(870,103367400792108542938767439),(871,100953866267494516076961806),(872,1058442681200779430),(873,12215238702),(874,3514703),(876,3187027),(877,1089951383434608754),(878,132502896615563),(879,9335115446472846041134),(881,990878239617589387),(883,3514711),(885,129206173704365),(886,37782916756028488824389661),(887,3416411),(890,3514715),(892,61816607172050968150277726847409750098),(893,824244503850336284),(895,4722911466258682069024),(898,132506990485680),(899,1116972981198831736),(901,1053922586415644778),(902,562999987106463776),(905,132506990543017),(907,122407428963142850071593026),(908,3481959),(910,91277847448039477437923375),(914,136351656296505),(915,3416427),(916,13355924648408021327914),(917,32342381650910976496189482),(920,132506990280809),(922,8412539552562175885462),(923,871585959133831136442225188896),(924,100949254004974105169363023),(926,1585329197147611168),(927,4464634540574997348384),(928,287236849531992826346637615142),(929,126455515504777),(930,1085464828720808000),(931,1040455770481967273),(932,1860111448459337810),(933,31133086873890826404233238),(934,8671005642625155195048),(940,1135009922381217946),(941,134156727894228),(943,12322934004626561294410),(944,8966203116541158228113),(945,125356339462312),(946,100617193595030),(947,96718788228419618752167965),(948,27808651527893742229381134),(950,3246942243583560917006),(951,8633913992245639692430),(952,5030468431992004746427539248390190),(953,69820078277728850099691580),(954,8486344547653704138899),(955,38689020824938449124016198),(956,9150666051479267565734),(957,1135035757279961163),(958,1094473127419191359),(959,28455206974),(960,8966176092744169758924),(961,38689574245281106435366974),(963,8458366497383761163933457907425306),(964,132505983885488),(973,113643639274792352479641625),(976,16107307089),(982,80273610948632),(1000,299615645461891783584133873686),(1015,16912711773),(1017,96718234826095207838384153),(1019,1058448729185837225),(1021,837749804301860922),(1023,80273610948672),(1024,599233709660911500678794788878),(1026,80273610948686),(1028,14315123807345938333762),(1030,11544100954),(1031,34155954829757058545614870),(1032,309519165923766794971811274812),(1034,56219515188052594310389774),(1035,73148498426729669506482344),(1037,95669055717439),(1039,626472924366164552817562976456),(1041,103366643826845),(1043,138550009200764),(1044,1085496716772614289),(1045,2332742054721546701964535277076506),(1048,562998336093945885),(1063,792351447360743394244156686368),(1076,12482977850),(1105,1932092074401251350),(1106,125356876357771),(1115,6490985146439458115534816635379744),(1117,6457139636504540332166),(1131,56523739179593322934091839),(1132,75264598429064819509657769),(1134,1121524965713928361),(1138,133052451061874),(1156,8486322025807343861928),(1157,1504264403250921542),(1158,12323542065895017365574),(1159,1117018064195780776),(1160,3383655),(1161,4612082370932885618717),(1162,9297978716664468258848),(1163,3449209),(1164,3088705),(1165,344402311548263275997368441055444105166870),(1166,3088753),(1167,8892389116999019921579),(1168,4464634533977860276256),(1169,1139535512979595432),(1170,12215238719),(1171,316947410068982056475947171862),(1172,9335151504415446753448),(1173,1612345298226266150),(1174,4169432583401338306577),(1175,130304678666394),(1176,27717009470),(1177,206724829970522),(1178,15771992232),(1179,4722911482202137542712),(1180,1540278906819895321),(1181,576509136184262688),(1182,13423141001),(1183,856711332602670283501880361034),(1184,38689869460746876463071270),(1185,100617260703894),(1186,4722911475605067776056),(1187,9187527987487635800118),(1188,1121499123901980711),(1189,2031705),(1190,576493741612023834),(1191,74959857870169621215584289),(1192,3023183),(1193,72541304957388949941387292),(1194,4722875446807511941168),(1195,1139543211641364653),(1196,1058470169796780170),(1197,34088149114895),(1198,1058448728514674830),(1199,1139547611231649965),(1200,1094478076094898346),(1201,11806425149669892284448),(1202,131951865233501),(1203,1116993324848578710),(1204,28723642430),(1205,109411734719758510718410799),(1206,127008760971398),(1207,12483674175),(1208,102266795728959),(1209,4722888963653842223154),(1210,102266258858047),(1211,991321),(1212,123617277192009961460531234),(1213,96718788228417418722279441),(1214,1094477525801844870),(1215,96218610016391),(1216,9187573048223659843753),(1217,3210093795282921119769),(1218,5756032739718371721248),(1219,1135043450774208544),(1220,139104596893867),(1221,108202661326189092844003375),(1222,76473450479742294387392700),(1223,1044962122311065775),(1224,68308736531263476317208622),(1225,1139547611231568050),(1226,102816552181823),(1227,3121505),(1228,1040455770549117063),(1229,80273610948694),(1230,264948790447315183715521740814),(1231,9298280541960329830545),(1232,3514721),(1233,34155401386890355515187232),(1234,16912195662),(1235,3481935),(1236,3449143),(1237,8633913992245169733770),(1238,3383643),(1239,38689020838453646253965344),(1240,3416379),(1241,6899884020518647644294),(1242,1134987379708313724),(1243,594245071879327059109264850984),(1244,28186771518),(1245,1040432131049119914),(1246,3481903),(1247,316932297315451575566598406158),(1248,3383607),(1249,4722645736836559061014),(1250,11843088949288446083094),(1251,316932297130984129881297854486),(1252,16980418780),(1253,3449175),(1254,3383639),(1255,4722830383871055749134),(1256,26599578134329822517215302),(1257,1135009371148263485),(1258,1040432131183337622),(1259,136351656386614),(1260,2892119),(1261,3416445),(1262,1121515066820493479),(1263,24832262245),(1264,2810177),(1265,68460353465163825183235663553064583200),(1266,1040455771018895529),(1267,9187573055923462799573),(1268,1139539910891774106),(1269,111834013960417611940257874),(1270,103371643899028217363316815),(1271,16309330098),(1272,16107044953),(1273,1121528813870096557),(1274,12987588762177012170831),(1275,102814740168794),(1276,4169450606598625550368),(1277,16106790976),(1278,95660598894617),(1279,837758051913515024),(1280,1139547611231699122),(1281,1094504467595583658),(1282,3383631),(1283,13023865234634687766542),(1284,9335174031210683383981),(1285,2842967),(1286,34760011924706101771681818),(1287,1139547611231748312),(1288,1121524407836917846),(1289,1139543210634641553),(1290,8356949506672030891834229574074393),(1291,2040037),(1292,1139547611231117459),(1293,129204361674891),(1294,1044962120432017583),(1295,1040432130981970062),(1296,34155954829757059821068320),(1297,1121528813870055541),(1298,4722659250934311682080),(1299,9297942725251046023214),(1300,886401642377635721902182555727),(1301,783706608773414958),(1302,14832722063),(1303,1139547611231617193),(1304,27918336062),(1305,6040264759),(1306,102816686727315),(1307,132505715417264),(1308,3481969),(1309,8966176069101918019757),(1310,37783211903933668177215517),(1311,129206173802669),(1312,3383659),(1313,96718788228417968880746513),(1314,3449203),(1315,6494024117452704669832),(1316,3383667),(1317,9335174031210213736620),(1318,132506721845357),(1319,599232496971514741699633463320),(1320,1035927975893524519),(1321,594281945740300933165140656170),(1322,8966158060200966676649),(1323,2373205349243847972272472986828806),(1324,8633918497494601515146),(1325,1085492868750647441),(1326,140212951860149181358312424294993061101578),(1327,15704342617),(1328,113643749955256794804297784),(1329,2028466290842674116885172300431366),(1330,3416435),(1331,91277847263391892178780174),(1332,284758551601733291994249576486),(1333,1049439330035351702),(1334,1932092624492707862),(1335,2028466291749516060052333485178886),(1336,1085496716369961130),(1337,16643465271),(1338,9150639005139001606187),(1339,9187564043226448232616),(1340,91276186988859717694111755),(1341,124806851911818),(1342,129207784136843),(1343,1121528812863619241),(1344,69822181400217934113759295),(1345,1139543212648317098),(1347,139100838338653),(1348,3481963),(1350,96218677321870),(1351,11585073225236054728730),(1353,9187582063123052830896),(1354,139102986403949),(1355,87971265175567),(1356,1085497268072218825),(1357,1121523314097250473),(1359,1135043461780512846),(1360,10469711900),(1361,6040526935),(1362,1080959577744744497),(1363,544971292731113504),(1364,16106864721),(1365,127008760971407),(1366,9150404794861318774800),(1367,9335169526511208620205),(1368,3449191),(1369,1040432681274458250),(1371,4722659250934043246624),(1372,103916332523676),(1373,16644513965),(1374,76171477310755572818632760),(1375,1026942225236975816),(1376,96718788228419618550841369),(1377,113643749955257344492765209),(1379,41210936217145906969877612866856222776),(1383,8486326530506415587462),(1384,103375480398456633684475911),(1385,9298280542513307254996),(1386,1094477526070509718),(1387,1094477526070542490),(1388,139104059367485),(1389,139104060383445),(1392,9187527987483609186358),(1394,14564253830),(1395,4169432585602442068000),(1396,108211921663782136048042022),(1397,136905573990569),(1398,8892393620597372199057),(1400,4612231017210124419128),(1401,576511335744389152),(1402,136347495669789),(1403,4722780864068645896254),(1404,562999986703908926),(1405,133603012305043),(1406,127007620407462),(1407,13577312602188029632529),(1408,1558357077675171922),(1409,96718677547956825762299933),(1410,14832705692),(1411,15235121320),(1412,100063276326966),(1414,1121528813870252208),(1415,38688873246482259215908886),(1416,9335174016363987919017),(1417,132502963167313),(1419,32342381650910976496230442),(1421,38689020838453646253621274),(1422,35063091961364546388115530),(1423,1099011914909311159),(1428,123616834470152191827386402),(1429,1121528812594897041),(1430,38688873214956512337248288),(1431,4722929482856214806560),(1432,1121523315976364201),(1433,1121529913046376658),(1435,8458366497383761163934009743867930),(1437,9335137998015148269772),(1440,1085494518957400233),(1442,4722929496601989447742),(1444,12483674158),(1445,139104597278893),(1446,856755455849084218238610710554),(1447,4722645736836559159318),(1448,38690090731581227435180057),(1449,414379548592291865),(1450,1855553421395558480),(1451,1121528812326428817),(1453,1089974476467519658),(1455,76471494642922089731309600),(1456,136905574031544),(1458,109413756493959),(1459,1121523865061089449),(1460,1094503917638443208),(1461,127558852821192),(1462,1121530463808970968),(1465,842269349196734606),(1466,1026921882392559784),(1467,284758551638698843234070356047),(1468,4722659250934311747616),(1469,38689020824942297481789462),(1470,824254399454986286),(1471,1139544860908806301),(1474,1094504467595583690),(1475,16617195862012337906097615151594356742),(1476,2028466291749552967052931537059858),(1477,9150675031733708955702),(1479,1139543212648317132),(1482,284758853980834210783664201807),(1484,1630397080533745738),(1485,100067102228534),(1486,14027415690),(1487,1121528813870399688),(1489,940909693458729988909940834361),(1490,562985691509030944),(1491,1094478076094660755),(1492,136351656190009),(1494,11437499272096421175318),(1495,69822365953250156289835071),(1496,122105197364106410166902818),(1497,11806208975238779568153),(1498,783706608773414975),(1500,12618036865563303231567),(1501,103372086837106047573483566),(1502,138548129538064),(1503,14295900304),(1504,9335142504913780211913),(1505,1094477526137757862),(1507,13282196222757367775281),(1508,1121523315305275561),(1510,1540364119575298115),(1512,75264524642109965081100456),(1513,8929061901822569136274),(1514,1089998115900416135),(1518,132503030603862),(1519,127558852821209),(1521,38688983931451399874019357),(1524,9335079425928473149594),(1525,1139539913106481325),(1526,4722888963654916128830),(1527,1139543212648112304),(1528,842273746773524627),(1532,1139539913106366621),(1534,136128068501605072126751667837006543773702),(1535,1777869),(1536,11677646911),(1537,1094478076094898330),(1538,12618090910408166268950),(1539,12618090910408166268998),(1540,34760011924705551143452694),(1543,264950301641537240492568870991),(1545,1089973376754573478),(1546,8412557572458444800142),(1548,100061531529270),(1549,138554169442397),(1550,6973711533054328791094),(1551,8929264565456276480169),(1552,6936818045462168944774),(1554,1058448728716075162),(1555,100059182276637),(1556,1094503917571096746),(1557,129205167079563),(1558,8928769129908672118816),(1559,940931148534558564588705980448),(1561,102264245534753),(1563,122105197422654854925770786),(1564,96768768532615),(1565,1121528813870317752),(1567,133605831155925),(1568,1040432681274704047),(1569,11142603570144864419854),(1570,1085463728873414798),(1571,1058449279075868826),(1574,14564352146),(1575,1085463728604979342),(1577,129207784259722),(1578,837755300987248698),(1579,8597218666330316988586),(1580,1040428282691272873),(1581,103366643761299),(1582,1139543210836074669),(1583,12215050379),(1587,544755278406032920444406988938),(1588,76169041660440417046806560),(1590,103371643597287042329468950),(1591,8965959894120512241802),(1593,6899906535768877908119),(1594,98416425255046),(1595,8966135548799832473746),(1596,1040432681274695830),(1597,788210208669253766),(1598,8523413684433464967302),(1599,737313),(1600,1035913683047768091),(1601,1040450824424702118),(1602,1058470169796780186),(1603,111829918476942290041921591),(1604,6936818041062713122950),(1605,111829881547431942942285874),(1607,4722645732437975711782),(1608,11437499272096421175334),(1609,32342566145363964701524006),(1610,127008760782983),(1612,100615448510550),(1613,842273747645841542),(1614,101167352037514),(1615,601694174053664785228046057536),(1618,1053905541636317274),(1619,703177750965524787600633831443),(1621,1121528814205796553),(1622,1139547611231699156),(1623,9335174031210683621558),(1624,9187577560622870315190),(1625,1085468127255666827),(1626,12322888959833724805134),(1628,111225898279992691517685777),(1632,1504264403250921486),(1633,435806581606069046592622649478),(1635,837764099966386239),(1636,1026917483809177768),(1637,3039585),(1638,79169132437529),(1639,96217066496033),(1640,1094477526137757831),(1641,102266125484090),(1645,56524108186547236784939142),(1646,1139547061408858300),(1647,11544100928),(1649,96217066496064),(1652,1085463729074913426),(1655,102816283992218),(1657,12482723873),(1658,8412544060559849750678),(1660,1094503917638443174),(1661,806240550365814922),(1663,101716571013289),(1665,12765628834750780792858),(1669,133605495578802),(1670,6862977020473640075402),(1672,1139539913509134509),(1673,1139539913509036205),(1675,842269349196808334),(1677,833262149740863630),(1678,102265050841121),(1679,284753715345052500817749450778),(1680,131953073193023),(1682,16175112368),(1685,316947410032075056976199131158),(1686,1139543212648366256),(1687,12322906976431257542726),(1688,96217066496016),(1690,454633859402228370675813027716574434410502),(1691,128655075131455),(1692,9335174031210683146397),(1694,9298280541963685331113),(1695,9335079438573729325213),(1696,127008761127081),(1698,1139547611231781052),(1700,35737819283481),(1701,2028466291749516073564784185065478),(1703,15435620416),(1704,1892581),(1705,130303873360038),(1706,1058470169796796554),(1707,126456051843135),(1708,100067102228543),(1709,100066027626524),(1710,12322816898391328538631),(1711,12214550591),(1712,138550679928895),(1713,100065222320144),(1715,1053944579802652841),(1716,1612413472376414278),(1717,8634098644228005576842),(1720,1121523315976298665),(1722,139104060145757),(1723,8412544060559849742471),(1725,16643727447),(1726,729152),(1727,18777373889419200718953653516160606242),(1729,729166),(1730,108202698242195238399959087),(1731,128649974718551),(1732,133048558100567),(1733,96768768655499),(1734,792729753094504463),(1735,128104850071694),(1736,13872496536164938293303),(1738,792729752423284875),(1739,15570763865),(1741,102815545647238),(1742,95667175956526),(1743,13208332681419566997542),(1744,138548129792081),(1745,85771571306524),(1747,15637733513),(1748,1094498968359329939),(1749,13208337187767973437478),(1751,1135033558256771143),(1752,614091105974070521880817033383),(1753,85766202204185),(1754,134156727894237),(1755,96768768565387),(1756,133602945056915),(1757,8965941874773059559488),(1758,1121530463137497257),(1760,1179681),(1761,828762948495360138),(1762,824254949210833034),(1766,129204495949899),(1770,136350985945208),(1772,136903225057464),(1775,9297807599670978273295),(1776,10469621793),(1777,1040432681274720431),(1778,8523422683936205406358),(1779,1040455771018829958),(1780,4929066279031579836464804787617818),(1782,75264561580636857687212205),(1785,1022418831984132266),(1786,1121521114201645228),(1787,1932087675817869326),(1788,4722722307926835838990),(1789,100066296061976),(1791,100615448510488),(1792,11544100888),(1793,1058470169930997930),(1794,846779546028318867),(1796,11544100942),(1798,1139547611231748280),(1799,2434166482744992868098160277864488),(1800,8670811988390866796691),(1802,1116993322700849286),(1803,96218677297287),(1806,125356205236392),(1807,16711983320),(1809,1099011913835569335),(1810,842274297670393994),(1811,842274297670402223),(1812,132502896590993),(1813,1067480117562171565),(1815,792729753027199111),(1819,10469744704),(1822,837770698042949747),(1823,133605965004968),(1824,282280555275775397087943393307),(1827,13208337187768711438383),(1828,56523739197617067829280831),(1829,27717009467),(1830,1121530463808970936),(1831,1139547611298496696),(1832,132503030849622),(1833,1116995522328051832),(1835,16107044897),(1836,133605830836370),(1838,4722884429816101527578),(1839,4722659247634904252433),(1841,203417369329699),(1842,9335137998015349260457),(1844,1085468127255675049),(1846,9664208929),(1847,109412029908202684592807978),(1850,842270998598467723),(1852,114852565058373786924490781),(1853,6530723898583773806624),(1855,1139547611231649980),(1856,1121528813870399705),(1857,623997044324487282064853745838),(1858,837755296960430113),(1862,85767947296801),(1863,15704342561),(1864,16913244361),(1866,132503030603866),(1867,1085496717645291693),(1868,1121528812863414441),(1869,792320314938127972792055300143),(1871,264948790484262719457119920175),(1874,792356585258650822265140543520),(1876,174242352154171129044871674471803426930705),(1877,73450877460084016599351430),(1878,100954161428869262558674958),(1880,6490834115640004345507510917464096),(1882,8855473083357954695207),(1883,13356212883732445225039),(1885,9335147005211651268781),(1887,8633895931661332865078),(1889,15052993573043099418649),(1891,316939249376860688774806634513),(1893,8929264559408224190609),(1894,16241279065),(1895,12987084338676909056032),(1897,1121528813870252205),(1899,133048557641745),(1900,96768768655495),(1903,1058448728514699406),(1904,4722848400468722704410),(1912,797233348828725264),(1914,1121496924475957398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048420 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec2ab8a2310e9 0x1dac1a28e790bf6 0x1ca43978a410d6a 0x21cc3eb8c551d0a) (w 0x8d450f81c503c2 0x57c6c5808300a6 0x16d4307806b01ba 0x64c2618db9097a)) (q (w 0x1dcc43a40538be2 0x21cc4e98e3f19d2 0x14c63c8ad51ace 0x16d403584c31b72) (w 0x64c26b81270be2 0x8b466d8df280a7 0x32744ae81e3010a 0x14c2638a1b10ee))) (q (q (w 0x14e540806b0326 0x2df42fdc1090eb1 0x25bc13c864b15aa 0x17ee13c85fa8e5f) (w 0x17ec51581071d55 0x2104263872f032e 0x192c2f8805312de 0x2d442040539502)) (q (w 0xa8a2fdc64b12de 0x140c5b283e5076e 0x1364262819312da 0x3874118472f931e) (w 0xf9401483b70ee7 0x263c26c896d16ca 0x17ec014c193098a 0x29aa029ca8100a6)))) (q (q (q (w 0x1a84001802d12b2 0x16d427b84ef12da 0x20cc203896f024e 0x136602980290c96) (w 0x20fc1aa894b0ee1 0x1a844088bdf16d6 0x20cc203858f107a 0x17c451387d30922)) (q (w 0x28ac083875886ab 0xaa41aa86a19856 0x49c4b784d9032e 0x192c2f880530052) (w 0x2df434744d98b6a 0x79c70187628d1f 0x65c3478c2b09e2 0x25b23b8c839031a))) (q (q (w 0xd5241cc4f716ca 0x16d426c88390ee2 0x14c014896f024e 0x1bd458043558c96) (w 0x166c2788751147e 0x37940cb82630d1e 0x1a8226cc2b7056a 0x25bc32581970552)) (q (w 0x14f42c08df48d1f 0x1e6c2fe83991086 0x1bd43ae876b08f2 0x98c2cd87511492) (w 0xaec3d7868f0572 0x135c25e860f09b2 0x1f4c2488127144e 0x25bc41984070986))))) (q (q (q (q (w 0x192c2f8858f06aa 0x2442cc44d780a6 0x2df43d78c2b04c6 0x25bc41984d7018e) (w 0xd5426184bd0c96 0x8b226bc0530b1e 0x1e6c11a88790d12 0x292435a875d068a)) (q (w 0x1ecc20389eb0ea6 0x1ac4e980171d0a 0x286c53d82bb0c1e 0x13662f8858f0986) (w 0x2fc42c0c08502bd 0x327453d84d912ba 0x130c26b81931436 0x14c2c7812706aa))) (q (q (w 0x4b4095863286ab 0x265419644d783c6 0x275c1f044d986aa 0x2c24408801315c2) (w 0x2ebc27b84ef06be 0xc4c24884df09b2 0x14c2c784c31ab6 0x249426b8859073a)) (q (w 0x49c194832d0166 0x25b2029c5b506aa 0x4ac02944d9805a 0x14e1aa832d0166) (w 0x135c2438ea910b1 0x212c09c814b1ac6 0xcb405989250fea 0xca42da860f00d6)))) (q (q (q (w 0xd56029810b024e 0x2572277c4c30051 0x30947088a1b19f6 0x27bc452852489ef) (w 0x13bc56a827915ae 0x16660c9810109ee 0x18ce0af80851355 0x1bc43a8c4f0f1d)) (q (w 0xda41ea83db048a 0x340c07d862d0cc2 0x102439686d50dea 0x71458b87290802) (w 0x18cc01e8083143e 0xe746dc872f097a 0x64c2da887309de 0x1ac432886d0ff2))) (q (q (w 0x131c397406f802e 0xda4067844a848b 0x11e423d839f0c5a 0x2743a886e70dea) (w 0x101c53d815f13d6 0x91443b802917aa 0x5c0378a1b0f66 0x64c2cc87f910ca)) (q (w 0xa608585b500d6 0x32c067839f0c59 0x101c49389af1636 0x210426385fa80df) (w 0x3004331814700de 0x49c2da860f00d6 0x192c3d787f1105e 0x26840a384b68b33)))))) (q (q (q (q (q (w 0x12f4394872d0cc6 0x163c56b85fb038a 0x1ebc09385b50c1e 0x192c41e896f0202) (w 0x183c33189ae8d13 0x49c4198407028e 0x16d41ce864b0f5e 0x166441e86891082)) (q (w 0xa6014810b0c96 0x183c035866300dd 0x1ebc3f8882f0b6a 0x14a2ccc64b1066) (w 0xa624383550052 0x8ca029c7651c39 0xd5606e85510ee6 0x3f43fd8191010a))) (q (q (w 0x1a26035886f01fe 0x21bc3fd819106a9 0x1c440b88ae886ab 0x21dc48886351b72) (w 0x1bc37e839f019e 0x21a425c8b2d16f6 0x1e3c2438ea907d2 0x1ecc09b81390296)) (q (w 0xd9c1aa809d01b6 0x42c2da860f002e 0x1a2403588650ff2 0x52450384b886ab) (w 0x16d4307848707d2 0x1b4040878f002e 0x1ac014887106aa 0x35a20a4c12712e2)))) (q (q (q (w 0x286c0f2853b1222 0x2cb443986fd0732 0x21a41f48ea9096e 0x42c09c814b0f1e) (w 0x5c1b388650ff2 0x33cc434821e86ab 0x121c1aa8137018e 0x524041801706ce)) (q (w 0x1ac43889710d12 0xa409385b50c1e 0x8cc15788d68293 0x784041800305fa) (w 0x1ba1aac101043f 0x51c36d806f88ae 0x53c35480b5090e 0x37453d8dff1932))) (q (q (w 0x16d4307806b01b6 0x36432480768a77 0xf7c1f48041002a 0x30243b483e10e56) (w 0x1c2c1ce84bf181e 0x16d41b386a90d8a 0x285c16f4077880e 0x2146e18551182a)) (q (w 0xbf2324c0050322 0x9dc5f886899c92 0x1b6c24380768d1f 0x3554324868f1336) (w 0xd5429d86390996 0x42c014864b024e 0x2a3203bc1490202 0x78c6238553025a))))) (q (q (q (q (w 0x358c2438ea91a6e 0x1fd442581390296 0x16d4307806b0166 0x40408581270652) (w 0x1a3c36546a18292 0x42c093853b0c92 0xa40a483550202 0x26ba03bc6a100ee)) (q (w 0x91c1a2414988ae 0x3c46538273076a 0x1ad43338719148a 0x1bdc37986f11c52) (w 0x19040ae81c503ea 0x183c408872b08f2 0x4ec18984910652 0x16d41ce84bf024e))) (q (q (w 0xae40c88d9a81e3 0x1b6c20380f083eb 0x1b146aa80b50e16 0x29ec64c8dff029e) (w 0x37406d80290d96 0xbf4157822a81e3 0x20c0f081091842 0x3c437d422b81ba)) (q (w 0x3c603b85f10456 0xe743a886f508f1 0x1b6c3858c8b080e 0x98c13b86cb1336) (w 0x132c6aa87590457 0x7d2123c5b50c72 0x57c56a8d550456 0x16d412381071b36)))) (q (q (q (w 0x3c42f880770052 0x8ae07886490922 0xf82123c109043d 0x1f9c1ce87ef1542) (w 0x18e426587eb1aaa 0x17c43ef8367048e 0x28a139c5b50fca 0x16542cd80410b6e)) (q (w 0x29141ed87290896 0x1bc44d38a891396 0xe7425f847f0de6 0x173c3f587e7080e) (w 0x440c8808515aa 0xd9c13980ef0ce6 0x1f943e787db0fbe 0x1ac07882470456))) (q (q (w 0xa409383290b6a 0x3c60e880a380ee 0x94c6b183c310b5 0x38fc4be8e2f12fe) (w 0x16d40968d170eb2 0x21546ad80b30be2 0xc9442c81270652 0xca42f8812d1a2e)) (q (w 0x2e2a0e8c0b3024e 0x26bc5bb85ad0d7a 0x183c5848013163a 0xca442e802910ae) (w 0x197c2da839d024e 0x21742658d5510b2 0xca401480f103a2 0x12440598139024e))))))) (q (q (q (q (q (q (w 0x3c603b80a31ab6 0x20c0f088d70465 0x2cc09580f10006 0x1b741df40a38146) (w 0x21bc4b880831966 0xf742a140f180d6 0x1dac39c84e70bfa 0x1bcc4d689a70e32)) (q (w 0x7462da83670c1e 0xffc2038da910ed 0x1fec00b81d108f2 0x21c44d581710322) (w 0x13242da839d00d6 0xb2471f41d18a4e 0x1ac43783370b46 0x742115c12712e2))) (q (q (w 0xe7407883db00da 0x28f42d6822b10e6 0xffc4e987d7140a 0x273436688771772) (w 0x315474284b70dfa 0x5c1b3860f00ee 0x21a42da802910e2 0x28c4b885f100d6)) (q (w 0x76466940f1824e 0x1b41cc85510a72 0x14fc124875f10e6 0x1bb429e80f110ea) (w 0x31c50289d30fae 0x12dc37e89cd0892 0x183c03b8c551d0a 0xa4438801706ce)))) (q (q (q (w 0x17c403588690b6a 0x1de09380a312e2 0x272c08880e10895 0x11ec37b86f10cce) (w 0x1492051c407141a 0x2b5c31c84c903ce 0x192c36988410bf6 0x276436640e192de)) (q (w 0x3846008663096e 0xa441d85b50c1e 0x49c3d7813b0922 0x3c603b864b0fa6) (w 0x5c441987151b3d 0x1df456a84bd0f0e 0x16d430788410bf6 0x289c3e980291076))) (q (q (w 0x4245be80ef024e 0x1b4c2f8896f01e2 0x28a088c64b00ee 0x44441985b506ce) (w 0x1ebc09d80f101de 0x17c43e98a270922 0xa4325883b024e 0x51c2cc40a380ee)) (q (w 0x40407087af090e 0x1dc4b780a30216 0xa6093864b0052 0x1de03682270d9d) (w 0xefa051c9511971 0x185c59740f19b1e 0x315a0e8c0290223 0x20411742098412))))) (q (q (q (q (w 0x25041b38016844f 0x2de415d8afb1206 0x64404188f10e0e 0x8b411781710326) (w 0x23e4035825f1122 0x8d4457887905ce 0x17ca115ca75038a 0xa7c15387cb01ce)) (q (w 0x8d4457822d02e2 0x1ac308869910be 0x71411340e790f2 0x11e0358046844f) (w 0x23c40c9840d10bd 0x5c0b883e7021e 0x22bc063823311a2 0x89c11a8047026e))) (q (q (w 0x1e94714808111fe 0x3bc0e288f900d6 0x29d443c82e705d2 0x1f2a023c89104be) (w 0x89e0358a250286 0x36c4a74273846a 0x9c041822b0e0e 0x89c116822f01ce)) (q (w 0x97c448804704e6 0xba40778a75038a 0x385a013c87905ce 0x3743244047832a) (w 0x3084113c00301cf 0x8ae447832910ba 0x91c46b8bf10db5 0xb5c22d87d084e7)))) (q (q (q (w 0x241401488ce8593 0x61429282b885cf 0xca4420885d03c2 0x814151888f0c96) (w 0x21dc47082f905fa 0x8ac42042e980d6 0xbcc03588770c96 0xc96174806b10ee)) (q (w 0xd5604280830db5 0x31c48182c90f91 0x89c68d82730c3a 0x13dc27788ef06aa) (w 0x217413b8185117e 0x192c47283291082 0xc9417d8319111e 0xb9c174806b10ee))) (q (q (w 0x217407386da84e7 0x192c19481091082 0x1ac43b80b7111e 0x7d2173c27301cf) (w 0x210442e86db01ba 0x192c1948109020e 0x9cc0358877111e 0x3054158427385ce)) (q (w 0x41c1aa86db0322 0x210442e82e90212 0x2384447864b0652 0x39c158c06b10ee) (w 0x8ac179822e81cf 0x238413b83550a42 0x39c158806b10ee 0x223a073c27311fa)))))) (q (q (q (q (q (w 0x39e073885d0652 0x39e073864b1081 0xf7c280422b8c22 0xa4c0fb842306fa) (w 0x2adc49b89451276 0x226c40e8b79185a 0xb5c0a3825f01ce 0x9ce3e48465111e)) (q (w 0xa7c456821900c1 0x8dc11d86a3050e 0x8ac34c8d4916f2 0x182c29e855511ee) (w 0x237c40e82e10636 0x241424487eb0902 0xb0c2a088fd090e 0x223c0a380e71082))) (q (q (w 0xf8c49d422b84be 0x30dc31b86bf1d86 0x2de411b823b0602 0x22b416181471a92) (w 0x120c242822b10ee 0x210446f889b103a 0x8ae12f888f01ce 0x18dc0bd8287053d)) (q (w 0x8ec58686c311de 0xf741ef8235046e 0x240c22f84631352 0x26e42a78d4916f2) (w 0x226c40e827315e6 0xb0c2a088fd11be 0x1f240a380e71082 0x8ac456825f111e)))) (q (q (q (w 0x107a115c7c9119e 0xc0c0f988771292 0x26f435583b902c6 0x1dfc49882bb059a) (w 0x207411f85410486 0x210407388df1136 0x117c447814704be 0x58e232890308c6)) (q (w 0x51c0d589791d85 0x158c34a858c8563 0x153c2e482ce85cf 0x241417383dd14b6) (w 0x8d411d82ff0562 0xb6c1a18bb311ca 0x237c44d881d0576 0x223c0a3884111c2))) (q (q (w 0x24c435589691342 0x3902158c25f01ce 0x340c22f8d8908c6 0x120447b84b70f06) (w 0x132c40b860b04d6 0x237c4728ded0ac6 0x9cc48182b10dea 0x25a44d08ecf0ade)) (q (w 0x97c447814701ce 0x233c115885d115a 0x8646d5426b8f92 0x1c7c03088bf0a1a) (w 0x23bc2c6866f0a7a 0x2d0452d848307c6 0x23dc2e48af31276 0x34b42f3844d0986))))) (q (q (q (q (w 0x237c44d851b1d32 0x3b3c4dc8ab111c2 0x97c07389691342 0x8ec11a89030ade) (w 0xbfc135888f1082 0x15bc13989030562 0x39c4b489a11d9e 0x2174456825f028e)) (q (w 0x24143e488cf0456 0x1c5a10cc88f046a 0x3b0c579893b0906 0xcfc1668c370c6e) (w 0x207411b823b0432 0x24c435588df1136 0x21044b489a11d9e 0x223c3e4814701ce))) (q (q (w 0x86612f88ad119e 0x7cc43b89490439 0x223c42080e70606 0x120c1f186c2843b) (w 0x3b3c7618af31276 0x2892135c9691342 0x223c4208237043a 0x97c073877f137a)) (q (w 0x2ecc4bc8218843b 0x207431b82cd0686 0x237c13589310d56 0x3b3c158821d1136) (w 0x97c07389691342 0x15bc1398903119e 0x51c115885d115a 0x2ada10cc88f0f92)))) (q (q (q (w 0x58a10ec23b05a6 0x86447e86211b12 0x8ac42e88ad043a 0x51c12f884101ce) (w 0x3b1a0b1c88f0f92 0x8660a382d708ca 0x25a4074864f0119 0x8f40a385f31cbe)) (q (w 0x39c046c07107d2 0x1e8c447825f1082 0x3a63e48163115a 0xa3c5bc8665034d) (w 0x58e24d89691062 0x6b41c085d51c1d 0x6b65f78690834f 0xce38280330b11))) (q (q (w 0x187a115c47107a9 0x144c48f42738902 0x13b2147c3f50852 0xa3a158ced30a1e) (w 0x3b3449d428f84a6 0x22b41f4825f01ce 0x125431042cf9dae 0x36243e488ad01ce)) (q (w 0x18447b42d3917e 0x24142c482650a7a 0x39c49d870d07ba 0x362412f88cf115a) (w 0x38a40e28255117e 0x51c16787a301d2 0x1f2416988fd111e 0x3a60a0840e81cf)))))))) (q (q (q (q (q (q (q (w 0x992167c0810461 0xf7458641ad835a 0xb4e1058df284cb 0xb9e16b845b0c3d) (w 0x8b46f182d305ed 0x9dc67142d38326 0x1ffa13bc19312ba 0xb4c058802514fa)) (q (w 0x78c13b89d5184a 0x1de27c8076804b 0x275406d8ce3143d 0x2c40f285248163) (w 0x16e41fb40b193aa 0xe1c2c3888d04ef 0x2041af83710f22 0x14cc1188a1d00da))) (q (q (w 0x1d940df8cff10fe 0x31d464e82df076e 0x97c2e98bd51436 0x940588193024e) (w 0x269c03b857a85d3 0xfac725877f0e76 0x22343c8887f046a 0x34341168521049a)) (q (w 0x304c16d8cdf03b2 0x221c093825f0012 0x9405888630326 0x2c414182e91122) (w 0x327a012c82d004a 0x31041168999037e 0x83c50140778326 0x1dc0dd8e1d19be)))) (q (q (q (w 0x64c4438cf9098e 0x9641680250162 0x3254416819312d9 0x25b203bc0250986) (w 0x64c03b89ab0006 0x1de41680250986 0x29ac64489e51871 0x75417982f50ec6)) (q (w 0x263c0c9888700ee 0x1de41680250986 0x131403b84d913a9 0x20b40c980250986) (w 0x8b42d4830880ef 0x9426187470326 0xfda058c82d00ee 0x28e43f87910146))) (q (q (w 0x264406d87ff00f6 0x97c14a80b10ba6 0xd7c4c784f909be 0x9426183e5098a) (w 0x8b411a8a1f00da 0x1ee416819300ee 0x148412680a31119 0x8d403d89d519be)) (q (w 0x287c116874700da 0x131427c835f00ee 0x221c12f84c3131e 0x1de012882d0326) (w 0x20b40c9807b9b76 0x378c2908c408147 0x49c12f82768163 0x6ec50e887f06be))))) (q (q (q (q (w 0x80c3c8888d04c2 0x64c0518231143e 0x8c41018745105a 0x20b40c980a3143e) (w 0x26ac2928ad48147 0xf4c224420f80da 0x25a425e86e7003e 0x1ed422d887f12da)) (q (w 0x222c093825f018e 0x1dc1078003038a 0x28c0368a1f0326 0x9de4408025105a) (w 0x1dc4ea8765193d 0x20b40c98231143e 0x337c4c089e48507 0xc14182771122))) (q (q (w 0x80c03b8025041e 0x28c0368231143e 0x337a03bc82d0326 0x1dc416824d04a2) (w 0x64c03d823080ef 0x1f6203bc82d00ee 0x115c39e407b81ea 0x1de00e80768147)) (q (w 0x80e3e680290f79 0x1862107c5b91a5d 0x2a5213bc3071746 0x194417d42838636) (w 0x95c12c8e0085d3 0x62470042f39a5a 0x313c1fc893d079a 0x37ea17bc2550102)))) (q (q (q (w 0x7b408784a71c4e 0x11f2184c7c10f8a 0x16143e6853d090e 0x1c6427384f905e6) (w 0x1ac498877f0ed6 0xd9c18481e319e6 0xf3452382f70f86 0x18941ee83f9127a)) (q (w 0x1eec63f81390c5e 0x5c412a8e290f72 0xbce7368081189e 0xbcc2c58da70131) (w 0x20409c8255189e 0x29cc4e142f39cda 0x36c3d88dfb0c8a 0x70407e8137018e))) (q (q (w 0x8c03187ad0076 0x26404b8171036a 0x4e431786250462 0x3802011ce6d0102) (w 0x25e126803b84a2 0x1d7c27e8d4b0895 0x13e427a87c306ce 0x1cec36a86e70af6)) (q (w 0x1efc3d5893112d2 0x11343228d7a8383 0x39b404b802285ef 0x1f0c6cb829a8047) (w 0x37c1c58e00812f 0x39b404081391176 0x4e445d8e008613 0x25a192ce6d0102)))))) (q (q (q (q (q (w 0xc946c781890366 0x2043dc87bb0c4a 0x36c6fd80c71cda 0x8c204bc1390612) (w 0x4e445d80970076 0x1eb201dce6d0102 0xec09b80ff01fa 0x39b4040862f0272)) (q (w 0x39c1e38b848077 0xe1c20e83fb06de 0x23c02980310f62 0x8cc11889ab038a) (w 0xc5ce80810f82 0x18d406c83bc80a7 0x139c021839b09fa 0x1c641988cb50ebe))) (q (q (w 0x1dfc34c86d50dce 0x1f0c1b3861112d2 0x5c40c881950f62 0x404679806b00a6) (w 0x1edc3d5813701de 0x4e431786250f7e 0x2043dc87bb18fe 0xbcc3e383a71cda)) (q (w 0x8e01d80110046 0xb46fd82350381 0x31c06e8c390056 0xe9c01d80110046) (w 0x4e431282f30f8e 0x8e3dc87bb18fe 0x114c2588d4b07a9 0x1b541b3829b0896)))) (q (q (q (w 0x123a01dc9690dce 0x1f2c28787c7074e 0x10e27a84f91b22 0xec39d875d0f86) (w 0xac01687b11262 0x1efc3d580c701ba 0x1ee43dd8c7f0c4a 0x4401186830f5e)) (q (w 0xb631280428057 0xbdc14f8275149d 0x189c25e84f90192 0x3cc4c584e70662) (w 0xb43e1836702f6 0x1a6439d875d0e32 0x1844498877f0d0e 0x1efc3db87ab052a))) (q (q (w 0x1ebc3dc87bb0c4a 0x4400280230d06 0x4e409b810119e6 0x1f401880350c5e) (w 0x1f32021ce6d0056 0x1a743e283071a72 0x98c71f82df1dc2 0x1ec415b82b917a6)) (q (w 0x1f0401880350086 0x1401187af0c4a 0x4dc0808cf301de 0x39b403e81390056) (w 0x7141e440318c5e 0xd677082f10f8a 0x131c021c96b0f89 0xd41318e59097a))))) (q (q (q (q (w 0x12b40c340358f72 0xd40738c0700a7 0x25a43bf86e71512 0x1eec63f86250f86) (w 0x23e09c813701de 0x14e0738053149d 0x25e256843d08f5 0x25c5dc8d4b1699)) (q (w 0xdcc36a86e70dea 0x137c01d836f12d2 0x1eac018835f011e 0x1eec63f86250f7e) (w 0x8c34187af0f72 0x3bc00880050006 0xac09b810119e6 0x18bc736807d0272))) (q (q (w 0x195c35d834c8063 0xa5413180d71dc2 0xffc2048c771cb2 0x25c2748bb9097a) (w 0x163c37386f50e32 0xec02989690efe 0x1efc3d584df06ce 0xce454740538f76)) (q (w 0x2a2401a80e71922 0x18443bf86990c7e 0x14c3e181970f62 0x404679803102e2) (w 0x1f4015813701de 0x189400180050022 0x31fc09c8e6d0c5e 0x8c34187af0f72)))) (q (q (q (w 0xccc36480e68057 0x73402c87c50732 0xe4411a8c8f038a 0x4dc06f818d055e) (w 0x1eb407f807900c6 0x5c44b486f50f76 0x7341e487c48063 0xcec6474035838a)) (q (w 0x35c6024053929a 0x61c25e84ad0a0e 0x18ac0738c530caa 0x7340e580350f8a) (w 0x2404e8053038a 0x4e43db87ab0062 0x25a437387bb18fe 0x5c431289b9148a))) (q (q (w 0xf4c62184208063 0x12b42438c070f9a 0x4da01ac333030e 0x2b5c4be8c5f00f2) (w 0x291c755405385fa 0x8d420c8761127a 0x71420f8c8f0f8e 0x40401a80e700a6)) (q (w 0x4e40b8803119e6 0x1ebc3dc87bb18fe 0x1bd437386110d0e 0xc6312868312d2) (w 0x19640298eb70f89 0x125c3e640358f72 0x61c2cd848704c6 0x40401a80e7080e))))))) (q (q (q (q (q (q (w 0x29143bf8a890f76 0x2e1c60340599372 0x166c256848304e2 0x1b9c2038333030e) (w 0x26e452289690dea 0x39c32c804280c7 0x12f402c8cf300c6 0x1efc3d5803112da)) (q (w 0x1ebc3dc87bb18fe 0x1a0c3bf8a890056 0x4e4736862f0046 0x310c61440318c4a) (w 0x61c22480e70036 0xe7425784b10f8a 0xda41ed83d90732 0x1b54373803100ea))) (q (q (w 0x189430889690d0e 0x1ebc3dc87bb18fe 0x38fa018c0230d06 0x10e13c83a319de) (w 0xd64b684bd0069 0x6c40d985050f8d 0x66420f8169036e 0x1a1c544803502e2)) (q (w 0x1f0402186110efe 0x14c0e286830f5e 0x31c20484468087 0x1d403981370c5a) (w 0xd40b8822300da 0x1dfc34386e71512 0x10c6bd861112d2 0x1edc3d58053038a)))) (q (q (q (w 0x1ebc3dc87bb0c4a 0xd617080ef0d06 0x4dc316806d14f1 0x30141b480c70142) (w 0x166a021c0ef180e 0x19c407d84c1014e 0xe7c06c88090cc2 0x12b43c184790736)) (q (w 0x5043128453089e 0x2fc43d64053880e 0x4dc01680790f62 0x10c1af80c702e2) (w 0x29140298c07180a 0x1cec3ae86e70dea 0x24c44b489b90d0e 0xb8401a80e70c22))) (q (q (w 0x18943df87b70f56 0x31fc09c8e6d0282 0x1a0c3d787b90f76 0xc4077802b0046) (w 0x86c69a402d8f86 0x114c258844f06d2 0xaec602844b067a 0x1ec415c82b3018e)) (q (w 0x166c283826305ca 0x1eac0b8896d097a 0x101c07b87b90f7e 0x1b540738e4b0d56) (w 0x26e452289690dce 0x357201ac6250f76 0x12b423c8a6300ea 0x10e22984b1089e))))) (q (q (q (q (w 0x195406b80c91921 0x30141b486270c56 0x1bd401a8043180e 0x1a1c34c86d50dce) (w 0x39c203861112d2 0x18943df87b70f56 0x3e407b87b90f76 0x120c2428808806b)) (q (w 0x2bdc1cc846680b3 0x1f142638c7d1bce 0x1a0c3d787b91d3e 0xf7c5aa406386be) (w 0x1640318a6f1262 0x1694313870f02de 0x1edc3d5836106d2 0x1a0c3dc87bb0f7e))) (q (q (w 0x163c07c80f70f86 0x29bc03a8df880c7 0x11cc3bb83e307be 0x18943df87ab08ee) (w 0x1ce3dc87bb18fe 0x272c1ed8a970889 0x11e437986f1134e 0x4dc1578c5e811f)) (q (w 0x167400480791cb2 0xe743e28659098e 0x2742004c7b90732 0x18c039808f095e) (w 0x3e43dc87bb0c4a 0x1ebc34180350012 0x4e463f87c301de 0xf5421d8af680c7)))) (q (q (q (w 0x18c25884ad0b72 0xb467980350012 0x18943e1803101de 0x1eec63f81391cda) (w 0x8c34187af0f72 0x28404b40098056 0xd9c5dc80430896 0x32d403a803a8057)) (q (w 0x1bd401584b1087a 0xb64b486d50dce 0x352a018c22b0965 0xf3c1ed839d02fa) (w 0xf7c25788090ce2 0x1004016803107c6 0x1bd438c802b080e 0x1dfc37e86d50dce))) (q (q (w 0x241b3893112d2 0x1ee401187af0d06 0x1edc3d58c7f0f76 0x312004c6250f7e) (w 0x12ca011c6e30866 0x216a015c48507be 0x2c3a016c7c701a2 0x1092018c36707d2)) (q (w 0x110453180c30b62 0xd61b483610196 0x1d8a021c9c10cb5 0x167c261406389ba) (w 0x19f2039ce831c9a 0x39a03ace0d11ba 0x163c66e408f8b56 0x2761ff8a6c812f)))))) (q (q (q (q (q (w 0x39a053c99301cd 0x97c30840c582e6 0x29da06bc6990193 0x76428c40df9da6) (w 0x3ee35c892881e7 0x50606880090969 0x1ca0b7c0090f69 0x2d3c4448e570576)) (q (w 0x212425a829b08ea 0x115c449887f090e 0x22c63f816f028e 0x4e413c80b304c6) (w 0x2dcc71f407384be 0x5143ff879112fe 0x5bc4528ccf028e 0x1ce13e8073142e))) (q (q (w 0xbf412a8d3d0c51 0x4040408b731cae 0x1f643c8848708ea 0x21fc44181271126) (w 0x51c22b813d028a 0x516039808b02de 0x2964568803d0151 0x4044e586d50dea)) (q (w 0x1f641ce89b912d2 0x49c3fe889310fa 0x115c09e887f1106 0x22c747816f028e) (w 0x1cc0a2825f05c2 0xf8c07c8a6e80e7 0x12cc0158ad11a06 0x1bf44e586d50dea)))) (q (q (q (w 0xe7449889b912d2 0x221444984870f06 0x1ac43f88830ffa 0x5bc679814708ae) (w 0x2a612f808b1d1e 0x2a209ec02910f5 0x9341df407380e6 0x97c74d40a984a2)) (q (w 0xe0c2ac84c2828b 0x97c4b44173973e 0x65612f895482fb 0x66600b80b50025) (w 0x97c246854b1689 0x72e5c483d68383 0x18820e6c24f0da1 0x280c073421b889a))) (q (q (w 0x227c06887b88447 0x2a7c4d281768457 0x11945af820082ef 0x168c073427184be) (w 0x9f62d380e684eb 0x173214fc4c701cd 0x25f407342e58b1e 0xc262c784c285e7)) (q (w 0x39a192c59f01cd 0x97c1a143298b42 0xce612f83448663 0x12ea140c58f0501) (w 0x97c25b433b84be 0xd0e2e180e6867b 0x17721a2c25f0bb5 0x97c2ec435584be))))) (q (q (q (q (w 0xdce12f857886df 0x17da1c0c25f0ae9 0x97c2bb438784be 0xe8e12f84b8873f) (w 0x39a13cc27901cd 0x9ec07343a78b8a 0xcfe12f833e84f7 0x132a1dac25f0af5)) (q (w 0x97c53043b98b1e 0xf0e12f8b0e877b 0x2bca1e4c58f15a5 0x97c59643cd84be) (w 0xf4e12f8b4e879f 0x2d421ebcad501cd 0x97c58d43e584be 0x10064f380e687f7))) (q (q (w 0x24da206c25f1261 0x97c4dc440f84be 0x109612f8a30883f 0x1e0a214c25f0efd) (w 0x2bec073443384be 0xbc612f82f08883 0x16f214ec29d01cd 0x1d6c073444584be)) (q (w 0x11ce2c78bc088cb 0x392a0efc25f03bd 0x30fc073447784be 0x123612f8ac088fb) (w 0x24ea247ccb101cd 0x97c4e3449184be 0x11be12f846e892b 0x2fb224dcba701cd)))) (q (q (q (w 0x280407344a784be 0x12c62e880e6895f 0x39a259cb6901cd 0x97c2a741f183e2) (w 0x12e62c785ca896f 0x39a25dccd101cd 0x258407344c1963e 0x13165e180e68987)) (q (w 0x2b0a263cd4501cd 0x388c07344cb84be 0x13de70680e689b3 0x200227ecc7701cd) (w 0x37a407345018b1e 0x28ec073450584be 0x146612f8a248a1b 0x39a293ce7f01cd))) (q (q (w 0x39a29dc25f166e 0x97c0524543995e 0x152e12f8c8e814b 0x175a2a7cc6f01cd) (w 0x97c521455984be 0x15de2c78bba8aeb 0x25ea2bcc25f139d 0x97c493457b84be)) (q (w 0x167612f87368b0f 0x2d6a2cfc25f137d 0x97c72e45a18b1e 0x169671f80e68b47) (w 0x2b1a2d3c58f1579 0x97c5f145a984be 0xb4612f82d08b57 0x39a2dbc58f1799))))))))) (q (q (q (q (q (q (q (q (w 0x194c0734125824a 0x170e12f89448b7b 0xb8a2e2c58f183d 0x97c72f42e38b1e) (w 0x173612f86808b97 0x26ba2e8c25f1a55 0x97c28545d584be 0x175e12f8ea48a17)) (q (w 0x39a2ecc25f1d61 0x3aec07345db9a72 0x7ee0fd80e68bbb 0x3b3a2fbc8d901cd) (w 0x97c0c345fb84be 0x17f656b80e6830f 0x882307c25f156d 0x32b4073422184be))) (q (q (w 0x185e33e80e68c23 0x3b2a312ca0f01cd 0x97c20e46298b1e 0x97c2c78436883b) (w 0x18b612f8766886f 0x39a317c25f116d 0x97c134463599f2 0xa6e12f829a84d3)) (q (w 0x7a1d7c25f075d 0x300c073401f84be 0x18612f80608c83 0x43a0d0c58f0341) (w 0x97c321410f84be 0x47612f811c8c87 0x5d2324cdb501cd 0x18e407341758b1e)))) (q (q (q (w 0x193e12f89728c73 0x39a11cc23901cd 0x257c07346539666 0x195e50c80e68cab) (w 0x261232cca5501cd 0x97c4fa466184be 0x199e50480e68ccb 0x39a339ca4b01cd)) (q (w 0x97c5bc41eb83d6 0x1a0612f8a528cfb 0x39a100c25f0401 0x97c00c468f945e) (w 0x81e10380e68033 0x39ea017c02f01cd 0x71c073469184be 0x87612f821c838f))) (q (q (w 0x39a342c68501cd 0x1e040734245848a 0x13be2c784ee8d2b 0x150210cc25f0431) (w 0x97c046454184be 0x1a762c789de811b 0x9aa037c25f00dd 0x84073426b84be)) (q (w 0x52612f81488043 0x58a2f9c25f0be5 0x2d4073416384be 0x1a866dc80e6816b) (w 0x1bfa074c25f01d1 0x342c07346a984be 0x83e12f820e8d73 0xea13bc25f04ed))))) (q (q (q (q (w 0x97c2dc403b84be 0xae12f802a8b73 0x39a018c25f0061 0x3ec073407580ea) (w 0x1ce03980e681f7 0x39a0b9c58f02e5 0x163c0bb40e78332 0x666556879082ef)) (q (w 0x14e402885810a6d 0x64c0ec82331aa6 0x1acc4d083a284bf 0x274c09f87ef0672) (w 0x2b409687a10236 0x83412f8e05016e 0x8b411a824d0416 0x64c0e681d90466))) (q (q (w 0x31e415d8217004a 0x1acc4d0859c804b 0x2dc2d3833e816f 0xd447488c6713a6) (w 0x4b400b83711cda 0x46e0ec8062816f 0x35820e6c1471999 0x2182106cd5f0052)) (q (w 0x19f212fc8510052 0x1c343e643518586 0x14de1f484b686e3 0xc04181e506ed) (w 0x14de29b887e86ef 0x65206bc0d71921 0xc244b6419587ce 0xc50f819303ca)))) (q (q (q (w 0x94c6ac41e58106 0x211c09681d50462 0x324a2c0c0cd00d6 0x2ebc32f885706ce) (w 0x21641ce858102e2 0x78c009812b025a 0x1ac2da80cd108e 0x8145cd4581838a)) (q (w 0x14f424083f50c16 0x294030843310ae 0x714584884d073a 0x29618488590b02) (w 0x211404480291069 0x1ac09e886a8b1f 0x167620686aa827b 0x115432189d9180d))) (q (q (w 0x10c07545a78912 0x190e24083cc8087 0x337c35dc1470011 0x212413681748d7b) (w 0x1b1633a83cc82eb 0xe74364c3e7079d 0x1ac2da887310ea 0x21d431088668d9f)) (q (w 0x1b6e61383cc8da3 0x1752371c0f5030d 0xefc76f84891d7e 0x101c094812d1a2e) (w 0x2154009892510a2 0x33409c85b5089a 0x1bb63ea806b108e 0x214237bc62110b5)))))) (q (q (q (q (q (w 0x1bf237dc7d50912 0x113436d46ff881a 0x1b6e37d86ed0faa 0x3014376c9cb083d) (w 0x62412882ce8df7 0x1ec40a38848859f 0x1c46131827c8e0f 0x19f238ac2bb0c1d)) (q (w 0xa240004717860e 0xd042bd84988003 0x1fb444887a501b2 0x115444e88e31042) (w 0x4fc20683cd0d56 0x1c941f481988683 0x13e422a89210e7e 0x27142eb41998b06))) (q (q (w 0x175e2b18caa8933 0x93c36980710af1 0x2bb22bcc295046a 0xc7425c43f987f2) (w 0x1cae18c80968e3f 0x1cb618e894b0a51 0x1cbe2b182570065 0x252c73682011121)) (q (w 0x181c2d6872f02de 0x8062b185450e5a 0x14a2396c5630065 0xc740b7801308ae) (w 0x3762294c545052a 0x159c1ae8cab05ba 0x181c2e4816d02d2 0x95c509472f8ac6)))) (q (q (q (w 0x1724397813f094a 0x158c14a860b0c0e 0x2f4209fc5290402 0x8060b48383049e) (w 0x16440b685d70d81 0x175e24084b68a53 0x151409f852907ba 0x101c32745298b22)) (q (w 0x1c7e294871e8e5f 0x4fc18e82710f69 0x1a4439642718a8a 0x4fc13882c50e5b) (w 0x4a138c545063a 0xfe445784f91b0a 0x1c7435143f9852a 0x15d411e857b057a))) (q (q (w 0x2ac41fc862f0f4a 0x32420f86b50d0e 0x224447c88f10ac2 0x1b4c13888e31042) (w 0x5b414a85f1155e 0x14a4085813f03de 0xc742b1871f038e 0xf7425b42718a8a)) (q (w 0x5b42b08a9907f3 0x158c3058481038e 0x1c7c09f8271063a 0x14dc3c841c78a8a) (w 0x10a2138c545154e 0x142c45745378e32 0xe6436982710f4a 0x1bac11a8257049e))))) (q (q (q (q (w 0x5b414a81c7035a 0x182c2408529027e 0x106a0e3c563063a 0x18dc3aa872306f2) (w 0x9c615e82c10cda 0x1a4433e82ff0065 0x15bc43687f904e2 0x4fc2b181ef0be2)) (q (w 0x151420f8a451562 0x5ec11d81c8857b 0x5a40ea89088393 0x5ec49581c88477) (w 0x183c348823b0da6 0x2ac40f782950ade 0x24aa0bdc545083e 0x99c0bd8271052e))) (q (q (w 0x181c2d6859702aa 0x17c42b782bd0632 0x2ac409f856303de 0x5ee2a2841f148a) (w 0x1e7a0e4c3b1171d 0x158c0198b2b0af2 0xc6430385c91152 0x158c0bd84bf0c8e)) (q (w 0x5ee1dc81c90ba6 0x222c39481c50b41 0x222c18c84bf10fe 0x7240bd888310c6) (w 0x10a454483b9052a 0x19f4431417b8a8a 0x12e4395840b05fe 0xc64396423b8ac6)))) (q (q (q (w 0xa5c16187c2852f 0x8ec0bd88711112 0x5ee2a2813f052a 0x1f9444483050b45) (w 0x3294138423b9902 0x54c0e288c51506 0x2a3c17582c501ea 0x17c42b783050c5a)) (q (w 0x9b41dc813f03de 0x2ac4064863f0d6a 0x8ec2a2841f148a 0x5d20a9c1c702f6) (w 0xbfc54186070b5a 0x3d420e85a3038a 0x158c14a81531106 0x1f9a0a9c17b0772))) (q (q (w 0x7242e34175897e 0x7262b186070b5a 0x2a0c162817504e1 0x72417f82050cfa) (w 0x54c3e787d90fc6 0x107c5588a450476 0x15bc1dc817b04da 0x71c09f81ef0be2)) (q (w 0x8d41c141538a8a 0x5d633e851909e6 0x12e42d684e10401 0x18120bdc5630c0e) (w 0x12f42cb85ad0bae 0x7261ee841f148a 0x220a11dc5450bad 0xdbc162807b80f6))))))) (q (q (q (q (q (q (w 0x9c11d8b4b0b5a 0xf7427c81c91506 0x317454782eb0b0a 0xbfc4f9820b040a) (w 0xa54170826d02f6 0x54c0e3813f0ac6 0x291448b80c90c7e 0x182a013c545083e)) (q (w 0x27cc184898d160a 0x158c0b682010a1e 0x181424083a282f7 0x245c4d0836f0b5a) (w 0x218c19f86af0d66 0x161427c88790816 0x3d607a88d08393 0x8061b78919067d))) (q (q (w 0x81639288af10fe 0x31741ee80270391 0x12e439582ff0416 0x158c14a815302f6) (w 0x9e2a281c7027e 0x1fb20a9c2c50401 0x162207ac15301ea 0x158c32a848107f2)) (q (w 0x54c57a817482f7 0x151414a84b71c6e 0x161427c81c7027e 0x158c20b858907ba) (w 0x158c62e84c682eb 0x199c291827e8393 0x31425284c90d72 0x19541a181c9078a)))) (q (q (q (w 0x158c14a81750706 0x3161708027038e 0x81402681990d3d 0x160c27c86d305c2) (w 0x93c12b8545027e 0xf140098e970902 0x10d42528027098e 0x314105860b0c0e)) (q (w 0x13614a81c70ac6 0x13e402680f500f5 0x131c2a2813f0b06 0x10d425283c5004e) (w 0x82c30581c70c0e 0x1462026c563018a 0x1cc40a9407b846a 0x255c30588790416))) (q (q (w 0x3162a2813f0ac6 0x102c0a986910e61 0x3d62a2829510f2 0x10d4252807b0f11) (w 0x158c07a83190c0e 0x3142a281c7027e 0xd04009407b809a 0x95c25283ab018b)) (q (w 0x181c0198435046a 0x218c71b83190c16 0x158c0f7829500f6 0xce0268545038e) (w 0xcc263820b02f5 0x9c2a2813f0ac6 0x16241ee823a8067 0x16ec2b186050416))))) (q (q (q (q (w 0xce09f80330b5a 0x12042a281ef0189 0x95c14a82350756 0x10d425283c50b12) (w 0x131c0e3860b0c0e 0x9c2b1803305fe 0xce1c48c82804f 0xf4c37d826d10d5)) (q (w 0x51c2af404d88ae 0x222c52d847280f7 0x21fc23a84331cae 0x115c0e6888718fe) (w 0x1aec093888706ba 0x22c0b78c7f080e 0x316250849f0902 0x3d60b781471b65))) (q (q (w 0x28e41cf40c5818a 0x4fe346823f0d62 0x12420a9c5ad0e21 0x1c1c288417587ba) (w 0x100c24e417b889a 0x214c42b89ed0d9a 0x2cec1848e811096 0x11341f383e310b6)) (q (w 0x4c1d986db0216 0x5ec426886110aa 0x11343838491079a 0xdaa0bdc41f1396) (w 0x15a46ba4199880e 0x10840378c470b02 0x4c3d889250202 0x16d412f88470636)))) (q (q (q (w 0x1c1c42587f500d6 0x1be42886db0216 0x2ffc037817b08d9 0x47c056828080df) (w 0x27e4193411f85f2 0x145c226853d1c12 0x17a43028b4b09f2 0x1f520bdcb610bce)) (q (w 0x71e4288b090b56 0x72625b83630799 0x1b420e6c94b0799 0x1bdc42642019866) (w 0xb2c57842058e0e 0x34437d88d311a2 0x2bc414c864e8477 0x1f2c20386fb0b5e))) (q (q (w 0x9c63d887bd0f9a 0x9c411d87071229 0x218211dc0131296 0x9c638388510226) (w 0x1ef43d984890dc5 0x1bbc029427f8f52 0x107c2128187148a 0x121c1f384750222)) (q (w 0x301c5c3847880a7 0x1bbc07b80d50b62 0x61c1e9864f1396 0x101c035841f084a) (w 0x1c5c3e6428184da 0x1ac15d816f0f6a 0xc2427642958f66 0xa5e28781ad161a)))))) (q (q (q (q (q (w 0x1f1c3108b2901b1 0xc0411a85fb052e 0x19f430786fd05fe 0x1edc3d587bf081a) (w 0x5bc3da87c10f7a 0xa6603580170576 0x8b455581d90611 0x27cc53b42bd8462)) (q (w 0x1eca14bcd25052e 0x332214cc2950532 0x187a160c193057a 0x1ed44a587cb0c86) (w 0x1ac15d829902de 0xf3214ac2950f66 0x1ee214cc45500d6 0x16742ec4295852a))) (q (q (w 0xc22162c5b503aa 0x6e46a08c5903c6 0xc5c6f082c4864f 0x4cc50f42c590fe) (w 0x75416285a105f6 0x12241fd42c59c12 0x275417a8a1e8683 0xde61ac8be886df)) (q (w 0x7f437e83dd0239 0x15043e3840d1cca 0xc9c18487af0d06 0x1ed415d81b91a82) (w 0x7745ce8a70873f 0xac44f9830909e2 0x38ac56c43ab9da6 0x22433e87cd096e)))) (q (q (q (w 0xb8426f854100a6 0xec61f387bf0f6e 0x13bc18c863b065d 0x1f1c1d882030d06) (w 0xb7470082df0756 0x1ed43de87bb073e 0xaec14a87b902de 0x22947028dc2852b)) (q (w 0x1f042a286830f62 0x2fac2b3881e865f 0x365c24087a90a2a 0x12dc07487cd1296) (w 0xb8426f80530c42 0x1eec3df87b70f82 0xcba1cfc7c707ce 0x184a197c2030632))) (q (q (w 0xc6418b87cd0fde 0x12e41b8431785fe 0xeac4a587cb062e 0x5bc14a832f073e) (w 0xc5e3de87b90f6a 0x1c342268c3b1295 0x80c3e680530f8e 0x1efc3db87bd09be)) (q (w 0x145c70040538f76 0x17b2197cd970407 0x1a0c31042038406 0x68401987c70312) (w 0x177c700846b17be 0xcbc1018e4f0b92 0x2aca0d0c7b902de 0x14cc27885a118b6))))) (q (q (q (q (w 0xb941a98b6b0612 0xd043d442e5812e 0xd0617c849701de 0x13342aa85450cd5) (w 0x379435a87c50f62 0x17540638709073a 0x101c3e08587067a 0x144c4fc87c686e3)) (q (w 0x18243b182e509f2 0x25c29e83710902 0x1f040d0894b0682 0xc5c3dd87bd080e) (w 0x5bc3da87b900a6 0xef20d0c29505c2 0x379448b8b87099a 0x31c050870106d2))) (q (q (w 0xfec19e85d50b4e 0x5bc4a587cb0ba2 0x101c3df87ab0f82 0x1d22172c4890f76) (w 0x179c5ef86fd0b5a 0xcbc1018517067a 0x1ea4700848905ca 0xc5c02981a10636)) (q (w 0x1ee43de87bb080e 0xb8414a816f0f6a 0xa3c18483f480a7 0x15cc45582c50343) (w 0x21fc39288af08aa 0x141a101c0130b6a 0x10743fd428f9996 0xcb468e86c4858b)))) (q (q (q (w 0x16ac4a987dc85cb 0x13941ae4317865a 0x12240e4434188d2 0x101c19683171542) (w 0x21a436841c98026 0x28cc068804c862f 0xc5c0e488510f7a 0x2eca026c32d0026)) (q (w 0x9b40688305138a 0x220c3de8a330fc2 0x34413441c990a2 0x16ac3d487d51b46) (w 0x4c6e081c9080e 0x2efc21683c88393 0x252c2878b0d05ee 0xfa421b42f78026))) (q (q (w 0x72443388470f1e 0x3704196804d05ee 0x370433041c98026 0x115c0a680b3060b) (w 0x53600981c900a6 0x2c345df82970791 0x365a0e4cbc90a1e 0x2bfc30784f90576)) (q (w 0x92e206873b0496 0x151c12582c10cc5 0x2f240e489f11b06 0x1dc6e08d511296) (w 0xb066a882c0852f 0x15f40a489e90809 0x163c41a8489080e 0x206c5a487af0fa6)))))))) (q (q (q (q (q (w 0xd7632585b50582 0xd40a443699792 0x12242d384070e02 0x1fc441b833b04d2) (w 0x1ebc3e98843106a 0x28741af876c806b 0x310411881bf00da 0xfac1ae818d006a)) (q (w 0x21d20a4c64b0b6a 0x78c664813d03f2 0x31044dd84ef057a 0xd760358d510326) (w 0x5241ae83e90069 0xb0201ac64b0b6a 0xd43c7878b001e 0x3704035864b06d2))) (q (q (w 0x2da007c14d052e 0x2b450e831f012e 0xc2429981bf064e 0x2aac66489431c2a) (w 0xaec29280850266 0x26ec6c58231057a 0x1dc6a881931882 0x53414b8304806b)) (q (w 0x258c419400f801e 0x13e42f682bb0582 0x2f240e488bd15fe 0x20ca04bc89f0f2e) (w 0x25c01a88c10432 0x1c2438186b51472 0x227c24483e90746 0x1f7c45987bb0f2e)))) (q (q (q (w 0x37040a68077001e 0x310419382c0801f 0x16e02d8cc0806b 0x72411088bd0dae) (w 0x8642e688c10122 0x20cc6008071047a 0x227c08083e9006a 0x22cc3dd80170f2e)) (q (w 0xd603b800f1b82 0xb440fe8591121d 0x1bf41ee87a10902 0x37042068491079a) (w 0x1e8424840918c96 0x25c0e48090812f 0xa5c6e08d510c96 0x7f41608d9c8123))) (q (q (w 0x2a1c26940b787ba 0x210c2cc831b05ae 0x25d4341858f106a 0x1dc085835d0293) (w 0x2240d082c0829b 0x37042b780b7029a 0x101c1ec88a0816f 0x1b450e89eb06be)) (q (w 0xb043bc81bf0a4a 0x31044dd8d8b0462 0x524044414d8326 0x1bf45028a49029a) (w 0x370405b87a10676 0x1b7a05bc0770216 0x2d242cc84210ca2 0xb04044858f106a))))) (q (q (q (q (w 0xa5c04880b71792 0x3c0858dc1006a 0x4b4095857e801f 0x2aaa01ac32d0166) (w 0x8b411881e30612 0x191428780968123 0x370404880b38312 0x2ca048c00f006a)) (q (w 0xa3c19d40b39b82 0xe0c3d08201040a 0x7b45558533097a 0xaf46c5822d0462) (w 0x2ce0098dc10166 0xfa45d6818f0675 0x28cc435879901a2 0x2cc42888a10f7a))) (q (q (w 0xd40098dc10122 0x92c3da4091801e 0x360c2a3845713e2 0x2ce0098dc105ee) (w 0x2de3c283e90921 0x161c085c4811235 0x101c38680d10f4e 0x1e643d2878d0f22)) (q (w 0x133400980b70be6 0xa640858176816f 0x22bc433840701a2 0x21fc3dc884d0406) (w 0x24426680b71142 0xd40098dc10166 0xb9c3c84091801e 0x2ef458687850f4a)))) (q (q (q (w 0xf743d083e90902 0x2de6e08491079a 0xb0c60289e10ae9 0x1ee442687950456) (w 0x2cc05b88a110fe 0x4c04886d3124a 0x1e82007cdc1001e 0x1242048c3dd161a)) (q (w 0x370403780b38a8a 0x3c2368091089a 0x2c345df8340816f 0xb6c160410b946e) (w 0x27a42b841499882 0x2f7c27a8309031a 0x15f4496835f09f2 0x20d43c5883f180e))) (q (w 0x25c32589750b1e 0x35440858149154a 0x1bf44e680b700ee 0x2442268dc10676) (w 0x4bc00f08da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2373205349243847972272472651284486),(3,125355869667463),(4,4362346520),(5,125355869667467),(6,1040456873416163496),(7,1040450272990724211),(9,1491030),(11,1523798),(12,1193215107154006483862901444967605701615788048),(14,12281446447),(15,481939041164967978),(16,1139547609688113266),(17,990911225570402443),(18,623992812714954037216830398614),(19,139104395567159),(20,8389353535),(21,1585317102519705677),(22,1080963973643952151),(23,900829339431919730),(24,31133086873890274567962641),(25,127008157278374),(26,1040431581293305919),(27,954875282531164297),(28,9187564020133751349421),(29,17115838912022541232059544359347077126),(33,93997229354213564211183636),(35,127005338452103),(37,138555109113945),(38,8855274924977303740448),(41,127006143307800),(43,1139547611097399374),(44,14315123812294747291714),(45,6774604609574772009572459543142414),(47,9187523493234663153830),(48,3984978655114472964138),(49,134702188298408),(50,3506223),(52,5973401664),(53,516155),(55,119309226369078),(57,1135044010999431201),(58,76473745623131776531898482),(59,15503646784),(61,12618090908755207331862),(63,1040428282691068039),(68,11677450286),(69,704545),(70,2914878331709903020049),(71,124258908258418),(72,1121523312620601425),(73,129758144053323),(75,1040428280610447447),(78,1932160244524965910),(79,2312442300355490579888528234397717),(81,12987016782483474874393),(82,5132046387551684021073743702614070),(83,1139547609016713330),(84,1026918033564770446),(85,136351924822074),(88,8892371100398601560239),(89,48383880781856),(90,124257364795506),(91,1040431581293052019),(92,8892172917275381571719),(98,139103052914721),(100,3539006),(102,100066296062006),(107,4243030392569445408806),(108,15052993573043837698114),(111,9187564043226448527528),(112,1035923582142529599),(115,15167537238),(116,409871550918410269),(120,1049464069248352398),(121,9298240006267967234221),(122,1277985),(125,626472924513706957667308994674),(129,842259452384034902),(130,9298280512273448853643),(133,75264524642111066941554832),(134,1121523865060974759),(135,32342566113845914806902846),(136,562999986569592864),(137,4612095893826395439129),(141,9039963040448148496552),(142,1585405613138640928),(143,544750443698991235197847158899),(144,1058470169796796585),(145,1058470169796796589),(146,9335174021861411725426),(147,524351),(158,16912957503),(159,34156139369243294849949728),(160,819702964628496407),(162,96718234826099057001693231),(164,9187518980838405824627),(167,80273610948643),(169,115456573587507),(172,6899911046515867697290),(173,94018043199622),(174,1080966727188471920),(175,124804368777350),(177,170157800149216527966779982731066021748762),(178,92918531571846),(179,56826413437437686706446470),(183,270360),(185,75264524642095671027277939),(186,114904871190560),(189,76473745668184268634259488),(190,3506238),(192,10846928735012546469894),(193,10847144912192706764806),(195,4243165518152533000218),(197,1121499123834757255),(202,508963937799618608),(204,6937391256114866212516770131591240),(205,1035923583082487942),(206,1035927981128999046),(210,7302553858654636807934968194465862),(211,277330306792439746886575341625),(213,1585335794418778144),(214,9335137998015148032176),(224,4612208498112677388350),(227,55011880694578964448329760),(229,454633859402235799525011484646539853447182),(230,136345616367648),(231,1504253408134668358),(232,68725584298016),(233,8356949506672030896337829201444889),(239,34760417753075723381891134),(242,1040432130981716083),(244,837765199746654346),(245,70729097265501268822294642),(248,69520134538887693547716722),(250,6899906540167461298326),(252,9335137971074227364009),(253,76473745650164368942637170),(258,1080963972033134646),(259,842273747243212914),(260,5030634339232965133009376467329192),(262,16912924735),(263,3948013103325702045758),(264,9150665990447110275104),(266,76171514141193877023252652),(269,977343246848475168),(270,2398355978600413659161),(271,6899906538516784439359),(272,1072111387911702669827462397966),(273,1062978720179241074),(274,27506309356490795795062810),(275,102816619552903),(277,5234941975),(284,842273745229897842),(285,1135043457753964606),(288,7584030801),(289,508942496047685664),(290,8671010148424275583090),(291,842273747377414207),(292,4169360520860974448654),(293,34155438280378503336820753),(302,131953275027600),(303,138550679429174),(306,1121528813869989969),(308,34759975013199154105229334),(309,1010189298560023912120798412825),(312,9297978716114712444953),(313,626434233315936511846966034464),(314,134155586912370),(315,7708108006276379231926934898696224),(316,102816619585650),(317,100617327632498),(318,134154512908402),(319,6862891420189580574744),(320,1349351631017102486082775200851253393971666978),(321,1139531664554434669),(322,8539466439743022005193428015923222),(326,819741454247182390),(330,127006009090072),(333,3800425643785434152982),(334,8670915580528077717550),(335,129208120270962),(337,125355869692072),(344,1121528813870399661),(351,9187564045974153863337),(354,460557825498482306146864807962),(355,1121530463808782505),(356,299615645461887267889878343702),(359,127005338443921),(361,69823841746828046554751146),(362,9298212957725321977899),(364,126450683027543),(369,6863017558368448749683),(370,837769596718743610),(371,626464155262985138447147335705),(372,1067456478330552474),(373,1414163272303001642),(374,15827824379233628250182),(375,76171514199765411257778348),(376,32438948806682),(377,842271545871089778),(388,15705333875),(395,1080966169311526944),(400,76170444040871572367687828),(401,1085496718316552367),(402,134705409581170),(404,124808731189362),(406,12483739711),(407,9187518981387892498456),(408,11806208975238511067168),(409,12765664862997775466522),(411,132506923163821),(412,11806208974138999439392),(413,193519952724000),(414,193520221224992),(415,11806208975238779568160),(417,139104933027954),(418,1693419988130136120),(422,194621209395299),(423,14794739153262386675778),(424,2398355985748178763801),(426,1693419987324829752),(428,16980418716),(429,9335169496821240537242),(433,16106856529),(437,846849518089030855946956030024),(438,827042477460455760500823244872),(439,69822365989283351690920078),(441,1657386792527724592),(443,1058472368484507787),(444,9334903784442218905754),(448,1657386792527921232),(449,1121528814205984944),(451,1711436585663037532),(453,824254950418817166),(455,1062978719508152458),(456,53198934889708114599313542),(459,1139514620849135674),(465,193520221159456),(466,7383693401798483610300883088785451),(467,136905641074802),(469,9187564043223696777331),(470,1630361895557537869),(471,264950301641537241042660229199),(474,1657386792259289136),(475,1040455771153162409),(476,15436898419),(477,126941195970631135958482956),(479,1026916933852004494),(480,1139543212648333538),(481,3247018814125625311254),(485,563013731203137596),(486,50583440965664),(487,3246987288378746650656),(489,279253966913945622),(491,842273746773524594),(496,34760011924706101771714630),(498,4464503913093844582425),(504,277330306866150144393750085666),(507,12322933991431280402446),(512,9187564043225643262066),(518,3383358),(519,544999332492329016),(520,846853145309220565352855535686),(522,16912449625),(524,1085494517279621265),(527,3440702),(528,139100771664029),(530,3407934),(532,3473470),(533,75264524628593670587252920),(534,9335174030110903435433),(537,3948017612972844769342),(540,74054823865568014175019162),(544,101167351881842),(546,517249969341432039186687935647780430217282),(558,1134955488904462368),(560,102816619479187),(562,134155586928754),(563,129207784521896),(566,2031833),(567,62476231120297846563851675032787419202),(570,508957341333971006),(571,3383355),(574,124259378307186),(581,9335137998015148195985),(582,11806208973589042167833),(583,9187577556224219463794),(584,48383880839200),(586,19647073926779507122053142),(587,139100771729565),(588,41209759428831202187621701483506171926),(589,846779544618819698),(595,522480785270915134),(596,12987588770972836560928),(599,1139547610090455154),(600,9298276030114566692978),(601,1058473471284674674),(602,100061397123095),(603,50582904094752),(604,9335169526508390031475),(605,842274297670066290),(608,1099002566443196530),(609,846779546565165170),(610,842274297670320242),(612,15705358563),(613,13872496542762007986201),(614,16644489273),(619,8671010148973494411327),(620,1098993770350174322),(629,1040456320774668455),(631,1053969318680060019),(632,129205234262155),(635,1139547610493157490),(638,8338874179505261527154),(640,579425458482892567591250247694),(641,8523413677836462317741),(642,440744437123730365029233950746),(643,111829881506892948957519927),(644,9150666050918639140896),(646,8670816494190054449266),(652,292768064666468384),(654,1121528813870055600),(655,1540278906014588953),(656,1085492866535792815),(658,100616790794378),(659,1139547609687883890),(662,72846193171336169176514726),(663,1085468677548400809),(664,851275993326510126),(666,299615645461855750389538013198),(667,2940990),(669,1032495794575179479632694444058),(672,4169256928722756689952),(673,9335174026812368273522),(674,516151),(675,79170810601488),(677,279249568330498086),(678,138555109081181),(679,6899911046513921441906),(680,824254950418858126),(681,6973711533059362496566),(683,1116994966531817529),(684,206716307021912),(685,103367400792108542871592982),(690,9187564032779745624237),(693,1135037413930401964),(694,1135039063399170220),(696,125355869667495),(697,36574175403855696391241760),(699,103371643863014263818477614),(702,3529523067207544139358644556120096),(707,34760011924706101771370518),(711,16912859182),(712,1139543211641249949),(716,52592516318754520021860380),(719,19647258394225192422604814),(720,846779546498056307),(722,125355869667442),(724,5030631862444568721908888289083448),(730,639039),(731,1540294300586934339),(732,2744382),(733,1139544862318100653),(734,76473745650164369412382834),(735,13724936101522781667380),(736,13724936103172250435636),(737,544992735422562360),(738,8523233532751855820915),(741,292764765259038737),(743,71031291808897980530016319),(744,34759975017706602023329814),(749,9335174026808475754610),(750,9335110950026084720754),(759,1121496924341788841),(761,396360202078855185),(763,75264155509046467114639474),(764,70730573000523566093295788),(765,1585317101915709472),(766,842273747041992818),(767,193521630494749),(769,34155991687204313848209440),(774,9335151509361906786461),(775,292768064398032928),(776,1139547610090733682),(778,4612208498113751253054),(779,1139547610090717298),(780,11806479192865622130720),(781,8412562077157583814810),(782,1121499123901980838),(783,626464155262989642046774902816),(784,508955141706596384),(785,1058448728581857422),(786,1139547610493419634),(787,14351864145614343323654),(788,8523183987107499745395),(789,14499438098204019736582),(792,11544100950),(793,70730536107031019956355210),(794,1058473471284396146),(795,15089887040847405711394),(796,842273745968218226),(797,1139539910891806893),(798,1139536062601035915),(800,846779546565034098),(801,121501940957216),(802,1121523865061081256),(803,8634112156672665083962),(804,134155587002482),(805,516143),(806,1121528812326477993),(807,522480784197009458),(808,15906201768),(809,1121520566325100658),(810,1139547609687761010),(811,1139547605325471858),(812,8523287577596651708530),(814,3547417),(815,8634112154473641828406),(817,11677671487),(818,1585399016404484175),(819,9335174026810422042738),(820,14499591230488700059682),(823,14499591248083033849922),(824,3187043),(825,9335174022963070861426),(826,102265051127866),(828,487301465229079083184048208329127470645254),(829,3350823),(830,292768064666533920),(831,119311039004816),(832,72544182757566783748030506),(833,11677458456),(834,1139547609754959986),(836,463043378348817685419123589183),(837,1139514621251878958),(839,1139547609419292786),(841,921139219441970303187357958226),(842,8671010171516301705330),(844,3547447),(845,136350985945177),(846,24831221861),(848,100616455217266),(850,3350845),(851,3187015),(852,544983389036855328),(858,3547457),(859,14647165200672710262850),(861,532513),(862,11544100897),(863,14942313105852063088706),(864,1139536064882999453),(865,15052993570294320398402),(867,12064621030353373036610),(868,4169360520861243195424),(869,1035908187906162790),(870,103367400792108542938767439),(871,594281947880028659127553613856),(873,12215238702),(874,3514703),(876,3187027),(878,132502896615563),(879,9335115446472846041134),(883,3514711),(885,129206173704365),(886,2809918),(887,3416411),(890,3514715),(892,61816607172050968150277726847409750098),(893,4243161012903638188054),(895,2891838),(898,132506990485680),(899,12214255649),(901,1053922586415644778),(902,562999987106463776),(905,132506990543017),(906,833201669352587296),(908,3481959),(915,3416427),(916,13355924648408021327914),(919,4280162589091381624882),(922,8412539552562175885462),(926,1585329197147611168),(928,287236849531992826346637615142),(929,126455515504777),(933,31133086873890826404233238),(934,8671005642625155195048),(945,125356339462312),(946,100617193595030),(951,8633913992245639692430),(954,8486344547653704138899),(956,9150666051479267565734),(957,1135035757279961163),(973,113643639274792352479641625),(976,16107307089),(982,80273610948632),(1000,299615645461891783584133873686),(1015,16912711773),(1017,96718234826095207838384153),(1019,1058448729185837225),(1026,80273610948686),(1028,14315123807345938333762),(1030,11544100954),(1031,34155954829757058545614870),(1034,56219515188052594310389774),(1037,95669055717439),(1039,626472924366164552817562976456),(1041,103366643826845),(1043,138550009200764),(1044,1085496716772614289),(1045,2332742054721546701964535277076506),(1052,1040455771086053542),(1063,792351447360743394244156686368),(1076,12482977850),(1105,1932092074401251350),(1117,6457139636504540332166),(1131,56523739179593322934091839),(1134,1121524965713928361),(1156,8486322025807343861928),(1157,1504264403250921542),(1158,12323542065895017365574),(1160,3383655),(1161,4612082370932885618717),(1163,3449209),(1166,3088753),(1169,1139535512979595432),(1170,12215238719),(1175,130304678666394),(1177,206724829970522),(1178,15771992232),(1180,1540278906819895321),(1183,856711332602670283501880361034),(1185,100617260703894),(1187,9187527987487635800118),(1189,2031705),(1195,1139543211641364653),(1197,34088149114895),(1198,1058448728514674830),(1201,11806425149669892284448),(1202,131951865233501),(1203,1116993324848578710),(1206,127008760971398),(1210,102266258858047),(1211,991321),(1212,123617277192009961460531234),(1215,96218610016391),(1217,3210093795282921119769),(1219,1135043450774208544),(1220,139104596893867),(1227,3121505),(1229,80273610948694),(1230,264948790447315183715521740814),(1231,9298280541960329830545),(1232,3514721),(1233,34155401386890355515187232),(1234,16912195662),(1235,3481935),(1236,3449143),(1237,8633913992245169733770),(1240,3416379),(1241,6899884020518647644294),(1242,1134987379708313724),(1243,594245071879327059109264850984),(1245,1040432131049119914),(1246,3481903),(1248,3383607),(1252,16980418780),(1253,3449175),(1254,3383639),(1256,26599578134329822517215302),(1258,1040432131183337622),(1259,136351656386614),(1261,3416445),(1262,1121515066820493479),(1265,68460353465163825183235663553064583200),(1266,1040455771018895529),(1268,1139539910891774106),(1269,111834013960417611940257874),(1272,16107044953),(1273,1121528813870096557),(1275,102814740168794),(1277,16106790976),(1278,95660598894617),(1279,837758051913515024),(1282,3383631),(1285,2842967),(1288,1121524407836917846),(1290,8356949506672030891834229574074393),(1293,129204361674891),(1295,1040432130981970062),(1296,34155954829757059821068320),(1300,886401642377635721902182555727),(1301,783706608773414958),(1302,14832722063),(1305,6040264759),(1306,102816686727315),(1307,132505715417264),(1308,3481969),(1314,3449203),(1318,132506721845357),(1320,1035927975893524519),(1323,2373205349243847972272472986828806),(1326,140212951860149181358312424294993061101578),(1327,15704342617),(1329,2028466290842674116885172300431366),(1330,3416435),(1331,91277847263391892178780174),(1332,284758551601733291994249576486),(1333,1049439330035351702),(1337,16643465271),(1338,9150639005139001606187),(1339,9187564043226448232616),(1341,124806851911818),(1343,1121528812863619241),(1345,1139543212648317098),(1348,3481963),(1353,9187582063123052830896),(1357,1121523314097250473),(1360,10469711900),(1361,6040526935),(1362,1080959577744744497),(1364,16106864721),(1367,9335169526511208620205),(1368,3449191),(1372,103916332523676),(1373,16644513965),(1375,1026942225236975816),(1383,8486326530506415587462),(1384,103375480398456633684475911),(1389,139104060383445),(1394,14564253830),(1395,4169432585602442068000),(1397,136905573990569),(1400,4612231017210124419128),(1402,136347495669789),(1404,562999986703908926),(1406,127007620407462),(1407,13577312602188029632529),(1409,96718677547956825762299933),(1410,14832705692),(1411,15235121320),(1416,9335174016363987919017),(1417,132502963167313),(1429,1121528812594897041),(1432,1121523315976364201),(1437,9335137998015148269772),(1440,1085494518957400233),(1445,139104597278893),(1449,414379548592291865),(1451,1121528812326428817),(1456,136905574031544),(1458,109413756493959),(1459,1121523865061089449),(1462,1121530463808970968),(1465,842269349196734606),(1466,1026921882392559784),(1470,824254399454986286),(1471,1139544860908806301),(1482,284758853980834210783664201807),(1484,1630397080533745738),(1490,562985691509030944),(1492,136351656190009),(1495,69822365953250156289835071),(1496,122105197364106410166902818),(1497,11806208975238779568153),(1498,783706608773414975),(1500,12618036865563303231567),(1507,13282196222757367775281),(1508,1121523315305275561),(1518,132503030603862),(1524,9335079425928473149594),(1525,1139539913106481325),(1528,842273746773524627),(1532,1139539913106366621),(1534,136128068501605072126751667837006543773702),(1535,1777869),(1536,11677646911),(1538,12618090910408166268950),(1539,12618090910408166268998),(1540,34760011924705551143452694),(1546,8412557572458444800142),(1548,100061531529270),(1549,138554169442397),(1550,6973711533054328791094),(1557,129205167079563),(1559,940931148534558564588705980448),(1563,122105197422654854925770786),(1565,1121528813870317752),(1568,1040432681274704047),(1570,1085463728873414798),(1574,14564352146),(1575,1085463728604979342),(1577,129207784259722),(1588,76169041660440417046806560),(1590,103371643597287042329468950),(1593,6899906535768877908119),(1596,1040432681274695830),(1597,788210208669253766),(1599,737313),(1602,1058470169796780186),(1603,111829918476942290041921591),(1605,111829881547431942942285874),(1612,100615448510550),(1613,842273747645841542),(1614,101167352037514),(1621,1121528814205796553),(1625,1085468127255666827),(1626,12322888959833724805134),(1633,435806581606069046592622649478),(1635,837764099966386239),(1636,1026917483809177768),(1641,102266125484090),(1647,11544100928),(1652,1085463729074913426),(1655,102816283992218),(1657,12482723873),(1658,8412544060559849750678),(1663,101716571013289),(1670,6862977020473640075402),(1672,1139539913509134509),(1673,1139539913509036205),(1675,842269349196808334),(1678,102265050841121),(1679,284753715345052500817749450778),(1680,131953073193023),(1686,1139543212648366256),(1688,96217066496016),(1691,128655075131455),(1695,9335079438573729325213),(1696,127008761127081),(1700,35737819283481),(1703,15435620416),(1704,1892581),(1705,130303873360038),(1706,1058470169796796554),(1707,126456051843135),(1711,12214550591),(1713,100065222320144),(1715,1053944579802652841),(1717,8634098644228005576842),(1720,1121523315976298665),(1723,8412544060559849742471),(1725,16643727447),(1726,729152),(1727,18777373889419200718953653516160606242),(1729,729166),(1730,108202698242195238399959087),(1731,128649974718551),(1733,96768768655499),(1734,792729753094504463),(1735,128104850071694),(1738,792729752423284875),(1739,15570763865),(1743,13208332681419566997542),(1744,138548129792081),(1751,1135033558256771143),(1752,614091105974070521880817033383),(1755,96768768565387),(1758,1121530463137497257),(1760,1179681),(1761,828762948495360138),(1762,824254949210833034),(1766,129204495949899),(1770,136350985945208),(1772,136903225057464),(1775,9297807599670978273295),(1777,1040432681274720431),(1778,8523422683936205406358),(1786,1121521114201645228),(1787,1932087675817869326),(1791,100615448510488),(1792,11544100888),(1796,11544100942),(1806,125356205236392),(1807,16711983320),(1810,842274297670393994),(1812,132502896590993),(1813,1067480117562171565),(1822,837770698042949747),(1827,13208337187768711438383),(1830,1121530463808970936),(1831,1139547611298496696),(1832,132503030849622),(1833,1116995522328051832),(1835,16107044897),(1841,203417369329699),(1844,1085468127255675049),(1847,109412029908202684592807978),(1850,842270998598467723),(1862,85767947296801),(1863,15704342561),(1866,132503030603866),(1868,1121528812863414441),(1878,100954161428869262558674958),(1882,8855473083357954695207),(1897,1121528813870252205),(1900,96768768655495),(1903,1058448728514699406),(1912,797233348828725264),(1914,1121496924475957398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048420 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5c44f807100b5 0x22f44198c011166 0xcec37e8a05012e 0x2a94048844d1b82) (w 0x3c236810b0292 0x3e05b80771aa2 0x16dc34e86c70331 0xfa41f983ef0906)) (q (w 0x12441e686e7148a 0x88202dc065083e 0x31c3ca8c0707a2 0x124437d805b0dce) (w 0x1dc26f80650192 0x1ef404687988123 0x370403b80911142 0x220c6a487bc8123))) (q (q (w 0x24e43c6409790a2 0x19402d86e70f0a 0x137c0488097080e 0x23444f405b9b82) (w 0x24644087bb0f2e 0x6e42e5801d0c89 0x151c61d850f0576 0x24402d844d1296)) (q (w 0x8d46e0821704ba 0x93c53b405b801e 0x92c034409184a6 0x59a034cdc10a8e) (w 0x387430e820b008e 0x5c5e4819304c2 0x2444f880690026 0x3544226894b1b06)))) (q (q (q (w 0x11e02d8089001e 0x370444f86211179 0x37043104069808e 0x31e415d83308123) (w 0x31c01680b78d6a 0x223419d82690e12 0x2132085c8cd0f8e 0x2cc38480c7016e)) (q (w 0x21fc3dc833b04d2 0x1a408580911142 0x3c11a8dc10f42 0x11e023805b0112) (w 0x11c12782531c11 0x1a6007805b0112 0x2463078a770999 0x1e4425a83e904d1))) (q (q (w 0x354404888830f6a 0x79464e40919b82 0x24403b87150326 0x94c11a8dc100d2) (w 0x16c0448047049e 0x2240238e51001e 0x1cd2023c00f00b6 0x286c0f1863b1932)) (q (w 0x64c01484ef1186 0x4c45980171066 0x11c325800f1aa2 0x37453d896c80b7) (w 0x94516860a80d3 0x287c715820b0dd6 0x1a44ea8e1d0ec6 0x64c50d8c9d0372))))) (q (q (q (q (w 0x960078d5109de 0x1d9412d83ab06b5 0x15f41f48269018e 0x1a0c2c788350f16) (w 0x9412e866312ea 0x192c2da800f1b82 0x9602d8047024e 0x2943bc8d7104c1)) (q (w 0x2ebc1198d170612 0x4b4094812b09ae 0xcb41068d5f019a 0x151432580250da6) (w 0xd2007c00f008e 0x3c0408d510152 0x11e07a804c804b 0x3c0408d510151))) (q (q (w 0x16e6798316809b 0x11c048cb730545 0xa32023c081045e 0x3bc08080fd058a) (w 0x7140a581371b2a 0xb92052c081045e 0x2a64a584cd01ae 0x2ce11786510705)) (q (w 0x252c05481c705c9 0x3d4040823102e2 0x94026807f014a 0x11c0598091001e) (w 0x13403f822f014a 0x3c16780811aa2 0x1ec422b8204804b 0x8bc45d82a2808f)))) (q (q (q (w 0x94095804d00fe 0x3c6a88081059e 0x8ac10d802c804b 0x16b414285e90282) (w 0x101c2838c87097a 0x107c52282bb1466 0x16c009804704da 0xb2026c025124a)) (q (w 0xf4c0a084b50a82 0x16c136804d00ff 0x9449280470da6 0x101c49c404d8026) (w 0x220a048ca3300b7 0x120408f405b80b6 0x4e407a82ff01de 0x1fcc0a2833308f2))) (q (q (w 0x116422889f114c6 0x1bd420386fb1b06 0x55406486b500ca 0xa940bc83d304de) (w 0x11c20f89a901a2 0x28c46640a58026 0x16c05288a118fe 0x11c02680530122)) (q (w 0x1b9c4d08a450d3a 0x1b4c0098065083e 0x1242023c025124a 0x25c22b823504ca) (w 0x1bea026c01318fe 0x344026801308ae 0x193a026c9250026 0x3934203826d0b5a)))))) (q (q (q (q (q (w 0xa5402987bd0f66 0x944928013009a 0x10b4322404d808e 0x1343d8806f04e2) (w 0x249400980470a1e 0x190c1734047804a 0x2124383885f009b 0x24cc2c9893880b7)) (q (w 0x1bec1e986e7122e 0x3444a58065083e 0x9cc140405b80b6 0x1efc3d887b30f96) (w 0x1ed43dc87bd0f56 0x252c009805302de 0x2494023823b099a 0x133411d805b004a))) (q (q (w 0x1b4c49280471296 0x132012c013004a 0x3752023c8af028e 0x12e40d683091682) (w 0x183c17382ff046a 0xf32026c1470cfa 0x13402dc481018a 0x51c1738210809b)) (q (w 0x882026c04d00b6 0xd841e886bf186e 0x12440158483018e 0x1bec603814716a6) (w 0xb344688821113a 0x1a74023804d05ae 0x32437389a1148a 0x252c6a88065083e)))) (q (q (q (w 0x15040ba89e28057 0xb5c3cd8147081a 0x2d4a026c41f122e 0x252c015804d0a9a) (w 0x12441ee81d28057 0x230431088bd081a 0x252c015808b113e 0xf745ee858a8057)) (q (w 0x188424888bd1422 0x37c1b1404d8116 0xe7437c405b87ba 0x12dc088836d08e2) (w 0x1d5433886a700b6 0x117c5e4834f1012 0x17ec026844d08c6 0x107c36a89a1148a))) (q (q (w 0x174c6a884df00ca 0x227c04588b5112e 0x15741c78bea809b 0x5c31e863103ba) (w 0xac02688b280df 0x136007802500ee 0x18842d6817b1201 0x1a9c131836b0c9e)) (q (w 0xdd40638809056a 0x30142db84850906 0xf34248870d180e 0x101c26f8457028e) (w 0xf747698aa88123 0x25e22b81470922 0x242051c2570a39 0x107c3738a450d3a))))) (q (q (q (q (w 0xac04b80a300ca 0x1340128077001e 0x19c531893e8123 0x33c06582ff0296) (w 0x1bd4241896507c6 0xf3424886fb0cfa 0x22ac40c88db00ca 0x51c2a08457080e)) (q (w 0x29420c8172814b 0x3c015804d012e 0x24415d802500ee 0x2a412b80a48153) (w 0xac04b80910576 0x134007802500ee 0x24630e85c4809b 0x354416d8df50019))) (q (q (w 0x35445988b74801b 0x1dc015804d001a 0x6340484097804a 0x3404b8309126a) (w 0x9403b802b009a 0xb3c31483be8057 0x3c6a881930102 0x164467a404d804a)) (q (w 0x12043e687c7018e 0xcf4386873d0df6 0x172469f832e8123 0x365c2f4811d0a2a) (w 0x244226894b00b6 0x171423b827f0dfa 0x1ee43de87bb0f66 0xac14a805302de)))) (q (q (q (w 0x1340128d510112 0xf9c00c85988057 0x27a441f86df107a 0x3c04383ab125e) (w 0x20bc2c785b512ea 0x300441a857d0fe2 0x1a0c0a386630c96 0x9403b802b009a)) (q (w 0x63431e8b7c801f 0x3c006861d1bca 0x9403b89751aa2 0x134015864b0b1e) (w 0x1f4c21c8b7e801f 0x161c2e884810a62 0x20d42c780c70256 0xd7c17687508033))) (q (q (w 0x12f427a82630b36 0x6346a081bf1286 0xd6c00c8de51036 0x20d4203857d001e) (w 0x1a0c32581470b1e 0xac3318c0112ea 0x35440128077009a 0x1c2c1ce8804801f)) (q (w 0x3bc08389f70666 0x96451817c8033 0x181a015c1470f81 0xa44748359072e) (w 0x136c26e816b118e 0x121c463404d80d6 0x5ac24089c9104e 0x387c34d408782da))))))) (q (q (q (q (q (q (w 0xf340b6816b089a 0x337c0158087009a 0x2c015c16d02d6 0x1e01580068017) (w 0x2cea026c02b103d 0xac36040878056 0x25e0158abe8123 0x36c2052c02b1991)) (q (w 0xac6bb40a98056 0x2de0158be88167 0xa8a06bc02b0915 0xac5ba410b8056) (w 0x51601585a4823f 0x186a0a4c02b1829 0xac1df414d8056 0x59e015842a82ab))) (q (q (w 0x8520b5c02b1c39 0xac2fc416d8056 0x5d6015857082e7 0x19ca0bbc02b0a59) (w 0xac29041798056 0x66601583c0831f 0x2c20d0c02b0d29 0xac06f40b18056)) (q (w 0x3c601580f081bf 0x1ba02dc02b00b5 0xffc053402b8056 0xf4c3738263088e) (w 0xf62037c0d102fa 0x115c3db41ad8396 0x72606887b6838f 0x225c1a583470049)))) (q (q (q (w 0x7262a288970392 0xd2c1a386ed0885 0x74e12982308397 0xb4c4ea81e100d1) (w 0x11f423240698326 0x18941a180870992 0x71c0e5889683c7 0x75405241cb912e)) (q (w 0x38a412a80810716 0xf9c1f488990f26 0x219441781c713a2 0x22540e5806b0656) (w 0xd2c1a48347112e 0x71e0e4884b10fa 0x1a0c4c18903a5 0x57443a418b8316))) (q (q (w 0xd142d983f082bb 0x2cc0ad41c986aa 0x1b220e5c1e703ba 0x345c0aa41d386be) (w 0x252c5a941e59dbe 0x120435d81cc83db 0x2bc444941cd9122 0x5bc03d81ed01c6)) (q (w 0x5f406286e7039a 0x1ee240894b079a 0x20d416d81850989 0x1ac435864b1abe) (w 0x1a3c22688a10c42 0x11040e58c7281c7 0x131415a89f70992 0x17dc0c580b505b6))))) (q (q (q (q (w 0x4f46af816902da 0x5b4551862082db 0x38e07188b31142 0xcea0b6c5170c69) (w 0x8d44d0858b07ba 0x34415284950d2e 0x220c4288a511466 0x62e3de84570c96)) (q (w 0x8d40f88ba510d5 0xb6c27b88d305de 0x146c45981690316 0x20d407188cd1106) (w 0x72e1d3846a8317 0x29fc16381b10066 0x12420e6c51b0b16 0x62c0e683dd1546))) (q (q (w 0x233445988350c96 0xc4404f418b81c6 0xa844698307061a 0x1a640f18bb301d6) (w 0x1c2454d86b50cba 0x260c068833b06be 0xf1c3de8a3308ae 0x16144288d5f07ba)) (q (w 0x62c12985ef0c9a 0x38c466851b1106 0x22cc462880b033e 0x1b9c032409f98fe) (w 0x2f406883ff088e 0xc8431c82f30e0e 0x3a3a05ec08b0272 0x14e40b889bd14ce)))) (q (q (q (w 0x33cc0f481c30852 0x45c13e849b0bc6 0x128c05e80af015a 0x5bc07a81690ada) (w 0x1b404d8393089a 0x5941d48133026a 0xdc04c807d00f2 0x37041c6813917fe)) (q (w 0xde2358a370c96 0xaec16d806f0e0d 0x22c325803709ee 0x11ac1c9844d02de) (w 0x36f201bc16f13fa 0xa6c1e988890576 0x7443f84b50e0e 0x10c413e8263028e))) (q (q (w 0x22c2268037084e 0xde0b789fd0c96 0x199428b84190965 0xa6c24389a11112) (w 0x224c22b807300ca 0x22c00e887f096a 0x1aec325816f1b82 0x27c01b816902f2)) (q (w 0x353a01bc16f13fa 0x19437384490d76 0xcc64e870701a2 0xe9c251846b0046) (w 0x365c2f384f717fe 0x6c40dc81bb0bda 0x37040b789fd006e 0x72a011c08b01ea)))))) (q (q (q (q (q (w 0x6cc04c85e71bb2 0x2046c78231036a 0x8c09c8dc104a2 0x363c0868230806f) (w 0xdc6e082510102 0x17c27a40238046 0xde28b82db031a 0x17e09288dd09ed)) (q (w 0xff416789250921 0x10bc02682c707ba 0x1134011803308d6 0xb6c1a1868f17fe) (w 0x1842019c05f0366 0xcc264404d88fa 0x2122019c68f009a 0x2494032c67d00fe))) (q (q (w 0xb6c67f8013053a 0x2ffc04380230576 0xcc56d853306a6 0x10bc29382ff009a) (w 0x1a3c21380a704c6 0x2224723884880df 0x1f1c161894680fb 0x107c558807d0486)) (q (w 0x13e40b4801300ca 0xa6c45540658c96 0x5c063813f11da 0x19426c82b7003a) (w 0x13e4116829d0c96 0x98c03784f70b7a 0x29c29e853305fe 0x10bc2138adb0a4e)))) (q (q (q (w 0x12f4226802306a6 0x21c0d081fb009a 0x1a3c1a18bff0066 0x216c01682a480cb) (w 0x107c2a089a91d6a 0xffc13180a680df 0x27344e084470542 0x1be037801280fb)) (q (w 0x1f437e89fb0675 0x192c03784b51092 0xcfc254406f8026 0x26c20686ab0dfa) (w 0xbfc18f8119022a 0x14cc19686070c0a 0x1bc3698cff0fee 0xe5427b82bb05b6))) (q (q (w 0x194235838d0726 0xcc04381a103f6 0xd0c2268bff009a 0xce01181690d1e) (w 0x136019820d0819 0xdfc1488d7f1201 0xf7407680eb058e 0x2ecc19884850906)) (q (w 0x224c19e833b01a2 0x71c41288e70f9a 0x4c011809f0356 0x19615d8033041a) (w 0x1bf403281ab10c1 0x178c02686ab0cb6 0x11340198023013e 0x1962268c68809b))))) (q (q (q (q (w 0xcc106844d0e19 0x163a037c09f0046 0xe244808a9b0a82 0xe9c235838d1956) (w 0x145c0d085e70ad6 0x1f341618bff02d2 0x134032806f1126 0x27c0118033041a)) (q (w 0x1f614d88b0809b 0x1f34068804d11e6 0x4c106806500de 0x11340198023013e) (w 0x1e9c046858e809b 0x1884480899f0a5e 0xb6c22680231162 0xcc44987cd009a))) (q (q (w 0x153c61584c880cb 0x1be22080b504f2 0xb6c0198065027a 0xde0268037009a) (w 0x1134014c0290e19 0xde04f8023006e 0x27c411f8ba510d1 0x1362c7801d0052)) (q (w 0x134479841500f9 0x5c09e80c70bde 0x27740dd84c5056e 0xb6c5e48e990bda) (w 0xcc011809f02d2 0xf1c15f404d806e 0x265c1c3406594fe 0x260c0b68dae80fb)))) (q (q (q (w 0x17b41ee856b0366 0x5a428d8a7f00ca 0x22c2032caeb074e 0x19403fc9010c42) (w 0x19643088930026 0x19403f82bf14fd 0x1f3420a8aeb074e 0xcc01b804d041a)) (q (w 0x44c00940658046 0x25e40e080d880ff 0x1ed43e383cd0796 0x67c03f87bf0f56) (w 0x121c0098aeb0b5a 0x14f403e407f838e 0x29fc1ee82bf023a 0xe9c2d6848700fe))) (q (q (w 0x134106801315d6 0x1940118033006e 0x4840a24023813e 0x77c47640338246) (w 0xde45588cd001e 0xcac135821d0c6d 0x206446d804d838e 0x1262032ce570f8e)) (q (w 0x216c016854314e6 0x19ec0c1407d8c82 0x9ac6a4854b019e 0x125c131807d0df6) (w 0x21d43f486810202 0xc3c0f981ff1202 0x5841888303046e 0x1f1c45e88db0656)))))))) (q (q (q (q (q (q (q (w 0x71c4f882ff09be 0xb402182a080fb 0x404397864110b6 0xa4414987e910ea) (w 0xb341858301050e 0xcac4f8807d00ca 0xb617f87c7117a 0x10e035815d1a41)) (q (w 0x1960358cf3101d 0xf3c0ec855d0125 0x33cc1f388690d9e 0x49c4ba856f10d6) (w 0x16d4035801706ce 0x21cc43483ae80fb 0x1ac43583370cea 0x49c4ba80170b6a))) (q (q (w 0x16141ee85e10c1a 0x93c2b187050b12 0x49c4ba807d10ea 0x20c3b7407d80d6) (w 0x3c12286a10c66 0x49c4ba85030326 0x1fe2a2806b108e 0x2d2a043c6850ca9)) (q (w 0x191c3a085ad16c2 0x38f41dc81711a26 0x49c4ba886b010e 0x21c42a28847002e) (w 0x21c403e806b00fe 0x1f60358cd300fe 0x155462782550151 0x9241ce887510e6)))) (q (q (q (w 0x16d43eb8d1d044a 0x2040358545108e 0x370a043c12712ea 0x21c07f80fd05be) (w 0x21ac093897501de 0x211c09e807d0156 0x330a043c06b0a8a 0x19443a8e2904aa)) (q (w 0x4dc06380dd1b8a 0x20543c78081010e 0x2ac43c812712ea 0x5c1b3813d00fa) (w 0x16d42a2806b108e 0x21d45578cc6810f 0x25d406380db00ca 0x4f403e80ab024e))) (q (q (w 0x1ac423801710e2 0x2abc66940658a8a 0x49c4ba806b011b 0x1b3a049c13d00fa) (w 0x1546db8d1d0dd6 0x9ec55d8dc301fe 0x4dc0498cd312ce 0xd9c043806d00ca)) (q (w 0x49c4ba85b510e2 0x1f4055886b002e 0x1ac2a28847027a 0x1dbc09a82b680ab) (w 0x151403588471576 0x914669812712ea 0x49c4ba80550326 0x1f42a2806b108e))))) (q (q (q (q (w 0xcd45104055827a 0x49c1f384fb076a 0x16d45dc86e51472 0x194046887480cb) (w 0x154007840710e2 0x4f403e88790156 0x25d4035801710d6 0x27fc33a4055824e)) (q (w 0x1bf419d833d07d2 0x4e42da86cd139a 0x196035887100aa 0x13ec1aa891d15fd) (w 0x16d403588790aae 0x194435407d824e 0x1ac00b886900d6 0x92411a8d8c80cb))) (q (q (w 0x21a40218ae706ce 0x33a44c48481002e 0x5e41a1802109f2 0x49c4ba85b50c4a) (w 0x151403588470d42 0x33a46694087827a 0x211c350812712ea 0x8ca046c54500d6)) (q (w 0x924669806d1312 0x4f41a1808d0086 0x25d42da801706ce 0x11342a28847024e) (w 0x1ac4388065010e 0x4f2043c0550272 0x370c66986dd0b7a 0x1ac42380650882)))) (q (q (q (w 0x23609389750a8a 0x176c3338b05012d 0x12bc32a84c9014e 0x234154813d19a6) (w 0x15144238065010e 0x3734364408780d6 0x75c02186cf045e 0x11046e18cd3155e)) (q (w 0x21ac09e836705be 0x16d409680170156 0x15409c812712ea 0x1514423806510e2) (w 0x334a02ac06b010e 0x15602a806b00fe 0x50c1f5835f0785 0x10c00b80ab09ea))) (q (q (w 0x2c40dd80c70f66 0x16d46b3817318f2 0x1514423818502d2 0x49c4ba82cf0f1e) (w 0xa7a032c06b00aa 0x286c64e83b7001e 0x25d402a818500ca 0x15140358847024e)) (q (w 0x2b9419285ea80ff 0x2a6c1718de316ca 0x1fc6b882db0a2e 0x25d42a2806b108e) (w 0x4f203fc055024e 0xb8c64e8a1b00ea 0x211c02a818505b6 0x1ac09389750a8a)))))) (q (q (q (q (q (w 0x2ac3e8804280eb 0x31c6598557002e 0x1540c282b7193a 0x49c4ba8545108e) (w 0x21c4043c06b10f2 0x101c435408d80d6 0x56a049c01700d6 0x6147348cb31db2)) (q (w 0x1514035884700aa 0x154204bc12712ea 0x1f4403e80c71a62 0x24c35080970086) (w 0xaec0dc80ab002e 0x21c403a8879011a 0x211c02a818500fe 0x49c4ba854500d6))) (q (q (w 0x1a8431a85a880ff 0xb6c05581bf0576 0x8c40428d8b1ace 0x211c02a81850372) (w 0x49c4ba854500d6 0x1d3c4d383f6811b 0x25b427a89eb06be 0x14943c7807d10e2)) (q (w 0x1b40428081011a 0x2ac67f82311b16 0x16d416d81b9037e 0x49c4ba8055030a) (w 0x151403588470086 0x19457285ea80fb 0x6ec122832509ea 0x31042e280dd13ca)))) (q (q (q (w 0x1540c28c791bc6 0x25d42a2806b108e 0x1d40434065824e 0x1f4032c06510e2) (w 0x19203ac07f00d6 0x7e409e406580d6 0x49c4ba807500ca 0x2ec15c406580aa)) (q (w 0x32cc12980970a4a 0x211c02a81851cd2 0x49c4ba854500d6 0x1f4043407580ca) (w 0x1fe03283ff00ea 0x327450d805f0279 0x614438807f05c6 0x211c093897500aa))) (q (q (w 0x1d403e854500d6 0x20e202fc06507fe 0x17c6f185c50652 0x1941ff807500fa) (w 0x211c4ba8055030a 0x156093854500d6 0x42463981db02e9 0xad46f1818d1456)) (q (w 0x9e426284410976 0x17e02a864b001e 0x18042f385351085 0x1443c5853907d6) (w 0x192c2da806d00f2 0x14602a84f103ce 0x4dc09c86631441 0x79c541804300a2))))) (q (q (q (q (w 0x20d42038a69107a 0x192c41d883306ce 0x15408483b90b6a 0xc02f8acf04c6) (w 0x1122028c64b0b1e 0x13a438d86e70cc6 0xabc615883d097e 0x66c0db8051018e)) (q (w 0x20cc1b380550006 0x16d402f864b1076 0x344441e405182e2 0x163c41a840714d2) (w 0x2ed415a80b304c6 0x16d40b8805116fa 0x192c41d883300aa 0x2a0a028c05f0772))) (q (q (w 0x322c41a406583ce 0x1e6c4228065107a 0x1b844e68a650eba 0xb5c22d80430892) (w 0x31c13186830592 0xadc64e82b31086 0x49c1dc80510c3a 0x20ec419836700aa)) (q (w 0x1462da805f0c96 0x12ec515810901c1 0x19602f80550c96 0x1b9441a8a890e51) (w 0x146028806480eb 0x15402880db0ee9 0x91c0ac405180be 0x142032c05500a2)))) (q (q (q (w 0x39d403cc0551c4a 0x194157805100aa 0x1f40848dc280fb 0x1f602a8051146a) (w 0x1b2c0bb82c90085 0xbd47298c991bfe 0x28d402f81270212 0x19406e80c700a2)) (q (w 0x1f415980550c3a 0x17c10f807880bf 0x62028c05100aa 0x257405a855b1416) (w 0xab40978a7b13ee 0x1442da80c701ba 0x202fc0550212 0x165400a80410196))) (q (q (w 0xf6c394844b1916 0x269c54489cb148a 0xe7425f86f30de2 0x1eb43858019080e) (w 0x151403589f7029e 0xd9c02a81070212 0x295a000c1c70b6a 0x322c1ed85950082)) (q (w 0x1ac1ce84bf0e52 0x101c2da83670a8a 0x269c5448a45038e 0xccc0a886f30de2) (w 0x16d41b3839d1056 0x4ec68f4015880e 0x1f143f38a5f0033 0x4040778127002a))))))) (q (q (q (q (q (q (w 0xee46aa80010022 0x5602a810909be 0x11ec1ce84890fcd 0x156c37086ef08fe) (w 0x4040778407002a 0x42426f83b91aaa 0xeea00ac5b500aa 0xe840e783ad0a92)) (q (w 0x18ac337866900ba 0x2fc1c281810cee 0x138c0d780c10186 0x2a2407680eb09d2) (w 0x272c32e89a70e32 0x151463686e90dca 0x16d41b384df0c96 0x19e2020c1c7097e))) (q (q (w 0xf3c37e83a11222 0x192c2a285b50676 0x232c25f880b0022 0x313c3cc405d838e) (w 0x1742da83e91552 0x1040658191010a 0x1ef474688cb1546 0x5440588c50fc2)) (q (w 0xee46aa80010022 0x42402882bb024e 0xd9c26f80550202 0x9e40fa40018b6a) (w 0x602a805f0002 0x6cc26485dd160d 0x14426f83d7016a 0x4602a864b0b1e)))) (q (q (q (w 0x198c09380190d05 0x2df441a87d30022 0x424077864b0002 0x20ea000c0550202) (w 0x46000864b001e 0x1f941ce813b0449 0xdbc47587c31192 0x16d406e80850b9e)) (q (w 0x15408080ef024e 0x42400786ca802b 0xb6200cc055020e 0x374042801506de) (w 0x402a80110032 0x7d40cb883a8023 0x2d40af8a7b07ae 0x192c000801104f2))) (q (q (w 0x602a81070212 0x2140c8814900a9 0x41c00088331336 0x14402a864b0212) (w 0x4611380548003 0x235c00acbf11335 0x20cc0088055048e 0xaac4d940198c96)) (q (w 0x402a801901b6 0x14432588330022 0x20c64c80148033 0x192c41980110032) (w 0x417e401580aa 0x15400c80831936 0x10632588330022 0x6402082290029))))) (q (q (q (q (w 0x267200ac64b1066 0x56a00cc5b5073a 0x1540f0801108c2 0xce42c68aa48083) (w 0x1e2c29581430a7a 0x1b9404a86b51512 0xbc2248afd0dd2 0x6fc0de865906be)) (q (w 0x31c17f800b0372 0x25b431c8641097a 0x415d8127001e 0x14434181c5002a) (w 0x20f402481db0006 0x104325805503ce 0x1d744888a28805f 0x13ec06383550c72))) (q (q (w 0x15409385b50592 0x116c00080510576 0x12fc03a4049802a 0x1542da86390aee) (w 0x192c41d80150002 0x12fc394883480bb 0x1d7426585ad0982 0x112437289cd1512)) (q (w 0x13241b3805d018e 0x16d422d802f1076 0x1a0c0e280150576 0x1540f3883d00a2) (w 0x2a017c0410c96 0x76c017884305b6 0x10402880550c96 0x10c0cc883c8017)))) (q (q (q (w 0x20ec1dc8a2100ba 0x3c09c84070cc6 0x18e409b858f106a 0x192c2da800b16fa) (w 0x71400a800100aa 0x13ec1aa400b8082 0x34b44e680430eba 0x14415d858f0aee)) (q (w 0xbe325883b002a 0xb6c0dc81bf1086 0x18e402881dd1036 0x176325800100aa) (w 0x20f425f80191069 0x2df431c806d038a 0x104325800b009e 0x541b3800100aa))) (q (q (w 0xb6c42140198b6a 0x77402e881b08b6 0x5402a883b0032 0x13c5be80510d06) (w 0x66020864b0016 0x13c5be800f0c71 0x154020864b0016 0xba005c0190002)) (q (w 0xb6c0dc884308b6 0x1a0c2fe881b14d6 0xbf415580150c96 0x14402a80010016) (w 0x2c2fe83b9190a 0x163a00cc00100aa 0x15432582fb0632 0x29345ca402f8002)))))) (q (q (q (q (q (w 0x116c0248043106a 0x29ac16d81b91086 0x542da802f1036 0x154000800b0bfa) (w 0x20f441d80510d06 0x15200ac64b0032 0x3c00a401985fa 0x2c2fe80190556)) (q (w 0x5602a80510002 0x2c17e82471935 0x54008800100aa 0xaa400886888017) (w 0x154028800b055a 0x1a2c17c40118002 0x6cc00080550c96 0x44028800b0552))) (q (q (w 0x632580110b1e 0x332005c2c90f61 0x462a280010256 0x217c093800b10b5) (w 0x2e00080130a8a 0xf7412a80f10b15 0x275c018874b1ac6 0x355c0058aaf025a)) (q (w 0x4c06687070b6a 0x1514000825f124a 0x5342a983788017 0x15412f89250252) (w 0x562a28001019a 0x363c42d81d309e9 0x2ebc1ce801504a6 0x275c09680351a6e)))) (q (q (q (w 0x1c1c2da800b09ae 0x44288925019a 0x2e00880550a8a 0x2c008c0230029) (w 0x2a245cc85a08017 0xe7460486e5183a 0x197c69b83670ab6 0x4a400781e51aae)) (q (w 0x4c06685b5025a 0x15140008851124a 0x275a005c00b00aa 0x1a00cc0010a8a) (w 0x358c62788d712fe 0x1b241e7885b07d2 0x4c3838d5706ce 0x345c00c800b018e))) (q (q (w 0x4b40f28d37073a 0x15449280cd0252 0x42a288510b6a 0x1e841af83ce800f) (w 0x363c128818909ea 0x1c00a8035175e 0x4a40f28d37073a 0x1c1c2da8019025a)) (q (w 0x44288925019a 0x2c06380550a8a 0x120460e860a800f 0x2e541b383e10a7a) (w 0x3c69b8d57073a 0x4b4094801103ca 0x249400980cd0b6a 0x1514000825f10a2))))) (q (q (q (q (w 0x4c60c800700aa 0x1f0a000c5450002 0x12ac1ea4007801e 0x398c531400b88f2) (w 0x29944d3869d0016 0x10a406980d50dde 0x1c1b38025084a 0x101c227845708a6)) (q (w 0x115c3d880010026 0x2ff40c040118026 0x69427f81510036 0x1c841a684e309d2) (w 0x1b0c35f867b0e1e 0x71c1cd839d06ce 0x134426784e2802b 0x2ac44d3800b002a))) (q (q (w 0x107c21480250dde 0x113c2298455084a 0x4c10b800106ce 0x1b40d640158022) (w 0x93c12682330f42 0x544583874d02d6 0x138c27484d102e2 0x4c1b384df097a)) (q (w 0x23c08d8c528033 0x137c1bb8019091e 0xf742b240198046 0x26ac0368cb51d5a) (w 0x5ac27e8005033a 0x194c1b381d503ae 0x132413a808f00c6 0x44447d402f89be)))) (q (q (q (w 0x63c12687a1041e 0x1cc031802f1212 0x132430b808f04ea 0xd9c26f80230032) (w 0x10a44d3841f1562 0x29200cc0010026 0x63c2c58d8f0412 0xf6c48683dd00da)) (q (w 0x13241ce810f011e 0x4c1b384df11f2 0x68c52e402f8002 0xa9c145830301f2) (w 0x71417582f10542 0x23c62980ab04c6 0x26a421289b10066 0xc600081c7083e))) (q (q (w 0x17ec0d3895b0c1d 0x298c01d890b07b6 0x12f427184e902fe 0x208401783770062) (w 0x6442f889111c6 0x103455889a70dfa 0x102421e841f0852 0x137c1b3801507fe)) (q (w 0x4c227845308aa 0x560e380010022 0x27c200ccd7b0025 0x242c1ea83dd01be) (w 0xbe009843b0046 0xf741f380df11e9 0x8428a80908063 0x1cc3f380338c4a))))))))) (q (q (q (q (q (q (q (w 0x11c401884b701d2 0x11340178001073a 0x421489a70046 0xee00085b8806b) (w 0x12b425580210239 0x1bf422684330902 0x306a020c001081a 0x1ca021c4810042)) (q (w 0x1f9c02183a30066 0x1bf4020803101d2 0x4c2268035081a 0x102018c0010046) (w 0x222c01d839d005e 0x4400c80130062 0x5400984570f86 0xc8c0798144805f))) (q (q (w 0x1f0c0118543053e 0x4400a8019005e 0x652008c01308ae 0x361200ac001047e) (w 0x27c428782d90a6e 0x1ec44a584f9002a 0x56000801308ae 0x1bf461b85fb0d7d)) (q (w 0x1cbc133840d0c1e 0x19142d682bb0046 0x1eac00a85e50bda 0x5bc3da87b10f7e) (w 0x252c2298457089e 0x4c22680110da6 0x2a8c6c18001038e 0x367c40940118026)))) (q (q (q (w 0x1bfa00ac15102ae 0x135422240198002 0xfb4212861513b6 0x8c06f89f10a7e) (w 0x25dc4a583dd06f6 0x6419e83a314be 0x71c24380770d76 0x1ad413b40198002)) (q (w 0x1ed421280c913b6 0x2d4073886908ae 0x44a5844d0992 0xbfc0778504805f) (w 0x21a413c850d19de 0x3244ed86b504ee 0x8c0a28487084a 0xc6000894b089a))) (q (q (w 0x33bc17f80ef0a75 0x22e2019c2790a1a 0xc46be403585b2 0x5f2017c487005e) (w 0x4064403b8002 0x10e22b833a8083 0x182024c0010921 0x3e402285010506)) (q (w 0x23cc3f28627007e 0x204c57c848900b2 0x101c219848111aa 0x1b5456886f50666) (w 0x23246038361073a 0x22e4475817d0dce 0x2a01fc1c70002 0x101c050803f087e))))) (q (q (q (q (w 0x5f437a83330daa 0x23ac46488b9073a 0xd4636400b8002 0x22e40be86e70016) (w 0x1872005c001114e 0xfe16d8b67036e 0xf4a022c0010819 0x41a8404f8002)) (q (w 0x156246804c80a3 0x445e89f1006d 0xe741d2872880bb 0x18e000833080bf) (w 0xcfa032c0010549 0x41e6406b8002 0x1d60008af880e7 0xf9203cc0011605))) (q (q (w 0x4207407d8002 0x20e000847480ff 0x1092042c001083d 0x421440878002) (w 0x23e0008432811b 0x1afa048c1c70d6d 0x71c4044093838e 0x2660e38626812f)) (q (w 0x22204dc00103bd 0x461740898002 0x2860e3846e813f 0x2d4a052c001094d) (w 0x425b40a98002 0x2b600085188157 0x256a057c0011225 0x42e140b18002)))) (q (q (q (w 0x2ee00086208167 0x187a05ec0010ae5 0x422e40bf8002 0x30e00081868183) (w 0x183a064c001109d 0x414d40cd8002 0x7e000801e81a7 0x842030c00100c1)) (q (w 0x433e40d58002 0x36e000898681b3 0x37e0e3800104d5 0x58a070c0010be5) (w 0xb9a071c1c70002 0x71c02c40e98002 0x3ae00086a880b3 0x92076c0011429))) (q (q (w 0x437d40258002 0x11e000804681e3 0xda03dc00100f5 0x439740378002) (w 0x3ce24080728003 0x13a07cc1010bf9 0x5a086c07f02a6 0x2ec48041038206)) (q (w 0x8c6748826821f 0xf6a088c0050322 0x194c6d78b2b1bbe 0x44e46188b10562) (w 0x27cc0e284c305a9 0x44c25e84c9003e 0x1dec413808d134e 0x22447d88b10046)))))) (q (q (q (q (q (w 0x2c4066401f8222 0xf6c01284e701ca 0xaec3e684f91772 0x59c2f288f31b5e) (w 0x272c1ab83a70802 0x104c62689a70e32 0x1dec046808507fe 0x22c40028893003e)) (q (w 0x1c6404640059186 0x1f3402580a8803f 0x18e444981010fde 0xbfc06c402590f6) (w 0xaec44981eb0097 0x132413c80691576 0x92034c87b0962 0x12c40348c2b14f6))) (q (q (w 0xe8a012c87b04f2 0x1a604a83dd0fde 0x1e9c11e80710b3d 0x2243a1817100d2) (w 0x374458862307ae 0x30ac08389b50472 0x3e42fe889304f2 0x1ac11186b31342)) (q (w 0x143417f82130416 0x1a6103889303ba 0x1bc0988cef09d5 0x2d413c84c5056a) (w 0x4c46b583d680e3 0x33bc0348109020e 0x1c415d80251bea 0x9613c82e1016a)))) (q (q (q (w 0x9444981470f99 0x1a6373803a804b 0x1c600880bb1161 0x644686855102a9) (w 0x38c05640038006 0x37dc01d40958626 0xc6455c40a986ce 0x262430686071376)) (q (w 0x2fa056c1931aa6 0xa4c03540b18902 0x2c4205fc5c1059a 0x1aac02a40dd807e) (w 0x2c4c0594055808a 0x122403940e38092 0x3e60498bb081cb 0x44612b82590289))) (q (q (w 0x90424080c50155 0xe02062c94b0686 0x1cec25f8373178e 0x182c29e8045014a) (w 0x2fe418e87211b0e 0x122424287a90126 0x25dc3de84070156 0x1eec229844f0f7e)) (q (w 0x16b44a583430482 0x29620a80c502de 0xfa40b784810155 0x1eec2e48b2b0a8e) (w 0x15e226894b00ae 0x255c55c8a930071 0x1ec402b860b0b22 0x2944f880270ac6))))) (q (q (q (q (w 0x42013c4151296 0x3804226894b01ba 0x156a013c415004e 0x298c1b384e70036) (w 0x3dc00787b9006a 0x114c22787ab0f7e 0x181a00dc7bb0186 0x6c43480b705d2)) (q (w 0x1b9c37a8ab108f2 0x30c01d808501de 0x179427c8aeb082a 0x101c226894b004e) (w 0x380200dc7bb0f7a 0x6a01ccaeb1696 0x105401380390902 0x22200dc44d1296))) (q (q (w 0x16c05689f10c06 0x13e45758b6d0a2a 0x19246fa82bb0bca 0x17a420a80390036) (w 0x5bc226894b004e 0x7c27140578f6a 0x1ee402b803506ce 0x12f42f284f90f76)) (q (w 0x9c01c801b0c92 0x444a5844d082a 0x7e32884c28037 0x1924491860701f6) (w 0x29fc2338a5e804f 0x1ee41b183b9011e 0x9dc1ee886900a6 0x11340b787b503a2)))) (q (q (q (w 0x101c03a83991296 0x1dac35587bd090e 0xe63dd801b008a 0xba029c1051935) (w 0x1ef43da80310032 0x5bc00880390036 0x6e04a8aa08023 0x17c21085ff1541)) (q (w 0x12fc7378733038a 0x17ec01a8a5f0122 0x1c9c44f800f0056 0x105401d80871342) (w 0x22d400b845f08c6 0xae00884571166 0x33bc07781030035 0x22d4403801700a6))) (q (q (w 0x6e2f880131102 0xd8c02680b90111 0x1dac04f801b113e 0x121c02281d10d56) (w 0x5c31881ef0056 0x4c44088b5100e 0x4422b88b31296 0x115c0098017007e)) (q (w 0x6e008894b089a 0x6c04584570021 0x9e1a180268037 0x5c01f86310caa) (w 0x1ab403c402b8026 0x2a846b582bb0066 0x40408483d7056a 0x2d424381070262))))))) (q (q (q (q (q (q (w 0x33bc440808b1166 0x4c13c803f0c62 0x115c0158415002e 0x6c226894b0022) (w 0x6e01380208023 0x18c03581f70391 0x353c47882d7017a 0x86603809b06c2)) (q (w 0x353a013c04701b5 0x31fc0078c07028e 0x2c4461402b8022 0x2204014807305ae) (w 0x82017c8c11166 0x1aac01d86e7002a 0x21455880450eba 0x1b9c6038d4f004e))) (q (q (w 0x44017800f0076 0x1ec07488d2802b 0x24cc46888830b5e 0x1d74008802f002a) (w 0x26c42b4015808a 0x22a010c84d10a2 0xec37380150056 0x9e0588072802b)) (q (w 0x182017c3dd01d9 0x5cc47c853d14ea 0x375408880d70e26 0xf743d287ed0b22) (w 0x38448384810912 0x22bc01480730092 0x42a018c8d101aa 0x1e446228cb3155e)))) (q (q (q (w 0x3846988dc3111a 0x1dc43f80890176 0xaec16b8441003a 0x3bc407140338062) (w 0x22428480bb01c2 0x9c00e807710fe 0x4400a80310066 0x6a407189b68067)) (q (w 0xa4c1d9842307c6 0x2cc03f823503ee 0x36405e80730092 0x30406d82d7019a) (w 0x5400880310066 0x1bc4a182de8063 0xce615829f14f6 0x9424b80e50fd9))) (q (q (w 0x9e400888d10052 0xb5c03b806e806b 0x9e401940398576 0x9c03b4033816a) (w 0x2d400880330992 0x12c3204033806a 0xa405787e10202 0xe401980c1004a)) (q (w 0x540088031006a 0x3ac022802e8063 0x1fc2fa80d8805f 0x31ea019c2d700e6) (w 0x4dc00180fd01fe 0x4e400880d3018e 0x222443f80f50116 0x74044808100ee))))) (q (q (q (q (w 0x2dcc58340039b82 0x2041c58003016a 0xe6e0801d0112 0xa00ec1110b15) (w 0x540188003828e 0xbc05e89008063 0x2122013c033004e 0x302017c28900fa)) (q (w 0x1d5c01785bf0be2 0x1fc1be84230126 0x1d742ac84cd0166 0x1cc02480450766) (w 0xc400980150022 0xdd407c402f9122 0x34428f8065091a 0x208442f88790906))) (q (q (w 0x9c0fb88d111c6 0x1a645d480cd01b2 0xbc1d986e70d56 0x12401d80450082) (w 0xc4009801100e6 0x2bd435283148067 0x1cc06f81f7050e 0x3440288d49009e)) (q (w 0x238c42f88af0052 0x4c008802711a2 0xc45d4803305c2 0x2740864027805e) (w 0x2242017c2cb0076 0x440178027028e 0x4c38380d1002a 0x222200ac0270062)))) (q (q (q (w 0x1a013c87f01a6 0x1ee43dd80110136 0xbe00a80078f7a 0x1e1405084f90039) (w 0xfa41f1875d0906 0x1cc3e383dd07be 0x1ef405d8049008a 0x17c401787cb0022)) (q (w 0x1ee400a87b50012 0xa43de4009802a 0x5400487cd0022 0x222004c01502de) (w 0x195c626401592c6 0x47a00dc01b014e 0x376433f400d801a 0x2476980a31876))) (q (q (w 0x2d5c4ab8630803b 0x1e5c24083dd00ba 0x1cc02480bb1186 0x227c459802901c2) (w 0xbe0048011002e 0xf7401b80d71b5d 0x12405d80290f3a 0x301c04d800b01c2)) (q (w 0x306a005c03b0dce 0x158c41481a5097e 0x24c2c4880d0e42 0xf8c2018e9516ae) (w 0x1e640e783dd1552 0x12405d83671772 0x2c46480e100e6 0x1b5400485d30022)))))) (q (q (q (q (q (w 0x214558803b0dce 0xbc0438a650d3a 0x24e477a80208017 0x98c6298bf90216) (w 0x2fc25f80011152 0x2643ab803d0d26 0x122402c80930fba 0x12044d28483090a)) (q (w 0x31c06580cf06ca 0x3c460380730052 0x21fc45088a7080e 0x1a74017800b1006) (w 0x21c37386ab14ca 0x174c008803b008a 0x600783b90012 0x33bc00c801b1185))) (q (q (w 0x39c0068279053e 0x8c00980171166 0x258c016400b8012 0x8d42dd89bb0112) (w 0x1ad4035806305fe 0x2d8419e82bb0e12 0xd0c32a89890902 0x22aa006c0090022)) (q (w 0x8d42dd89bb002a 0x1ad4035806305fe 0x2d8419e82bb0e12 0xd0c32a89890902) (w 0x5ea00ac0090022 0x240200bc0090686 0x12405d83dd1da6 0xa403b8009001a)))) (q (q (q (w 0x54458400d8022 0x1dc0088029001a 0x360048023028a 0x5c01480711201) (w 0x4400682dd003a 0x240008023028a 0x23344d18088801b 0xbfc11a85bb1376)) (q (w 0x1c2435a806b00c6 0x12045b0833d0576 0x441a186551312 0x7c1c140158012) (w 0x18c30c823510d6 0xaec02187090d6a 0x3b4c00e89f307ba 0x2e00580090046))) (q (q (w 0x1f8443582791045 0x32417f8313060e 0x233439e87090d6a 0x4400a88d30016) (w 0x2ec466400b9142 0x220c00582dd003a 0x8c0a2800d1142 0x2e00080090022)) (q (w 0x2400880f30ca9 0x239c02a887a801b 0xa44588025104a 0x7bc00883370112) (w 0x560048023028a 0x52c088806d0721 0x1fbc6d080a900ce 0x23cc45880050ef6))))) (q (q (q (q (w 0x39c01480730092 0x51400880150992 0x22c2002c0090046 0x440028029021e) (w 0x104436c8096800b 0x269c0e7849307c6 0x23403980491396 0x234c00ac367010a)) (q (w 0x22cc45088c51192 0x340608011000a 0x8c0a2800b0022 0x34a002c0010012) (w 0x23cc43088b101a2 0x5446440178026 0x5c01488a1118a 0x140098011001a))) (q (q (w 0x2401181450016 0x51c03b40018002 0xc7472740058002 0x20a005c0090686) (w 0x395c43f8893090e 0xb7400e800b028e 0x8c07a80050d7a 0x240088c7f001e)) (q (w 0x1a401540058002 0x400180010116 0x5040a380268007 0x22c00880030e0e) (w 0x1c000c0050002 0x1f340068e008007 0x443de80230052 0xc000816f0012)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h48 h55 h59 h61 h76 h79 h90 h95 h96 h97 h111 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2048420 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1095 18),Z2065,Z3221⟩,⟨⟨(R u79 Z334 79),(R (R Z4068 u96 96) u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1285 u90 90),Z2329,Z3536⟩,⟨⟨(R u79 Z647 79),Z4164,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1501,Z2655,Z3760⟩,⟨Z938,(R u34 Z1813 34),Z2901,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u55 55),(R u34 Z2132 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u1 Z417 1),(R (R Z4104 u103 103) u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1364 u59 59),Z2375,Z3596⟩,⟨Z721,(R (R Z1548 u90 90) u96 96),Z2696,Z3799⟩,⟨(R u18 Z971 18),Z1868,Z2958,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,Z2185,Z3341⟩,⟨⟨Z471,(R Z4122 u107 107),Z471,Z471⟩,Z1399,Z2511,Z3639⟩,⟨(R u48 Z793 48),Z1630,Z2756,Z3829⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2991,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4049,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1234 u96 96),(R u48 Z2240 48),Z3449⟩,⟨⟨Z569,Z4148,Z569,Z569⟩,Z1447,Z2597,Z3718⟩,⟨(R u18 Z890 18),Z1751,Z2793,Z3860⟩,⟨Z1063,Z2014,Z3112,(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3996 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2077,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z361,(R Z4073 u96 96),Z361,Z361⟩,(R u18 Z1297 18),(R u48 Z2333 48),Z3553⟩,⟨(R u79 Z658 79),Z1510,Z2670,Z3764⟩,⟨Z950,(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,(R u98 Z2148 98),Z3318⟩,⟨⟨(R u1 Z424 1),(R Z4109 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,(R (R Z2379 u109 109) u112 112),Z3613⟩,⟨(R u111 (R u79 Z754 79) 111),(R u63 Z1560 63),(R (R Z2721 u55 55) u61 61),Z3805⟩,⟨(R u18 Z983 18),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z2962 u123 123),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4035 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,(R (R Z2195 u47 47) u59 59),Z3390⟩,⟨⟨Z515,(R Z4127 u109 109),Z515,Z515⟩,Z1403,(R Z2537 u97 97),Z3651⟩,⟨(R u48 Z797 48),(R u34 (R u1 Z1666 1) 34),Z2763,Z3833⟩,⟨Z1032,(R u98 Z1948 98),Z3003,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4054 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,(R (R Z2270 u107 107) u112 112),Z3488⟩,⟨⟨Z585,Z4152,Z585,Z585⟩,Z1464,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨(R u82 Z906 82),Z1764,Z2802,Z3868⟩,⟨Z1070,(R u48 Z2020 48),(R (R Z3120 u123 123) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R u82 Z1119 82),Z2089,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z400,(R Z4077 u96 96),Z400,Z400⟩,(R u18 Z1305 18),Z2339,Z3574⟩,⟨Z694,Z1515,Z2679,Z3774⟩,⟨Z960,(R u98 Z1838 98),Z2920,(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4022 u103 103),Z139,Z139⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3324⟩,⟨⟨(R u65 Z443 65),(R Z4113 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1388 u95 95),(R u48 Z2453 48),Z3617⟩,⟨(R u111 (R u79 Z763 79) 111),(R u63 Z1571 63),Z2732,Z3810⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z2968,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4040 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,Z2227,Z3399⟩,⟨⟨Z522,(R Z4131 u109 109),Z522,Z522⟩,Z1410,(R u34 (R u18 Z2557 18) 34),Z3683⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2778,Z3840⟩,⟨Z1044,Z1965,(R Z3017 u90 90),Z3942⟩⟩,⟨⟨⟨Z310,Z4059,Z310,Z310⟩,Z1254,Z2281,Z3495⟩,⟨⟨Z625,Z4156,Z625,Z625⟩,(R Z1473 u61 61),(R Z2643 u119 119),Z3737⟩,⟨Z917,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2875,Z3876⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),Z3177,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4009,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1130,(R u34 Z2122 34),(R u63 Z3268 63)⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,Z1344,(R u48 Z2344 48),Z3579⟩,⟨Z717,Z1535,Z2690,Z3789⟩,⟨Z964,Z1852,(R (R Z2935 u59 59) u61 61),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4027,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1186,(R u98 Z2163 98),Z3333⟩,⟨⟨(R u65 Z450 65),(R Z4118 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1393 u95 95) u123 123),(R u48 (R Z2459 u47 47) 48),Z3632⟩,⟨Z777,Z1618,(R (R Z2750 u119 119) u125 125),Z3823⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2977,(R (R Z3928 u76 76) u103 103)⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z1227,Z2232,Z3428⟩,⟨⟨(R Z534 u15 15),Z4144,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1414,(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2783,Z3849⟩,⟨Z1053,(R (R Z1983 u47 47) u55 55),(R Z3093 u59 59),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4063,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1274,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨⟨Z638,Z4160,Z638,Z638⟩,(R (R Z1496 u95 95) u125 125),Z2647,Z3745⟩,⟨Z934,(R u34 Z1802 34),(R Z2883 u55 55),Z3881⟩,⟨(R u18 Z1088 18),Z2056,(R Z3199 u61 61),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3993 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2067,Z3223⟩,⟨⟨(R u79 Z340 79),(R (R Z4069 u96 96) u109 109),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1286 u90 90),(R u48 Z2330 48),Z3540⟩,⟨⟨Z650,Z4165,Z650,Z650⟩,Z1502,Z2656,Z3761⟩,⟨Z941,(R u34 Z1814 34),(R (R Z2906 u119 119) u128 128),Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1155 u55 55),(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨⟨(R u1 Z420 1),(R Z4106 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1365 u59 59),(R (R Z2376 u109 109) u112 112),Z3602⟩,⟨Z722,(R (R Z1549 u90 90) u96 96),Z2697,Z3800⟩,⟨(R u18 Z972 18),Z1872,(R (R Z2959 u123 123) u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1196,(R (R Z2191 u47 47) u59 59),Z3359⟩,⟨⟨Z472,(R Z4123 u107 107),Z472,Z472⟩,Z1400,Z2512,Z3641⟩,⟨Z794,Z1631,Z2757,Z3830⟩,⟨Z1021,(R u98 Z1938 98),Z2992,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z275,(R Z4050 u96 96),Z275,Z275⟩,Z1235,(R u48 Z2241 48),Z3451⟩,⟨⟨Z571,Z4149,Z571,Z571⟩,Z1452,(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,Z2794,Z3861⟩,⟨Z1064,(R u48 Z2016 48),Z3113,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3997 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z377,(R Z4074 u96 96),Z377,Z377⟩,(R u18 Z1299 18),Z2336,Z3559⟩,⟨Z671,Z1512,Z2671,Z3765⟩,⟨Z951,(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z3319⟩,⟨⟨(R u65 Z437 65),(R Z4110 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1370,(R u48 Z2446 48),Z3614⟩,⟨(R u111 (R u79 Z757 79) 111),(R u63 Z1562 63),(R (R Z2722 u55 55) u61 61),Z3806⟩,⟨(R u18 Z984 18),Z1905,(R (R Z2964 u123 123) u125 125),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1202,(R (R Z2196 u47 47) u59 59),Z3392⟩,⟨⟨Z516,(R Z4128 u109 109),Z516,Z516⟩,Z1404,(R Z2538 u97 97),Z3674⟩,⟨(R u79 Z805 79),(R u34 (R u1 Z1668 1) 34),Z2767,Z3835⟩,⟨Z1037,(R u98 Z1950 98),(R Z3013 u90 90),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4055 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3489⟩,⟨⟨Z588,Z4153,Z588,Z588⟩,(R Z1469 u61 61),Z2624,Z3726⟩,⟨(R u82 Z909 82),Z1769,Z2804,Z3873⟩,⟨Z1072,Z2021,(R Z3121 u123 123),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4005,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1120 82),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u63 Z3265 63)⟩,⟨⟨Z401,(R Z4078 u96 96),Z401,Z401⟩,(R u18 Z1306 18),(R u48 Z2341 48),Z3575⟩,⟨Z695,Z1516,Z2680,Z3784⟩,⟨Z961,(R u98 Z1839 98),Z2922,Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4023 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3325⟩,⟨⟨(R u65 Z446 65),(R (R Z4114 u107 107) u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1389 u95 95) u123 123),(R u48 (R Z2456 u47 47) 48),Z3618⟩,⟨(R u111 (R u79 Z765 79) 111),(R Z1574 u15 15),Z2733,Z3813⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2969,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u48 Z2228 48),Z3422⟩,⟨⟨Z528,(R Z4132 u109 109),Z528,Z528⟩,Z1411,(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2779,Z3841⟩,⟨Z1048,Z1971,Z3071,Z3943⟩⟩,⟨⟨⟨Z316,Z4060,Z316,Z316⟩,Z1256,Z2283,Z3496⟩,⟨⟨Z627,Z4157,Z627,Z627⟩,Z1478,(R Z2644 u123 123),Z3738⟩,⟨Z922,Z1799,Z2878,Z3877⟩,⟨(R u18 Z1081 18),(R u48 Z2029 48),Z3194,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4010,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1135,(R u34 Z2125 34),(R u63 Z3269 63)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1347,(R u48 Z2345 48),Z3589⟩,⟨Z718,Z1536,Z2691,Z3791⟩,⟨Z966,Z1854,(R (R Z2938 u59 59) u61 61),Z3911⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4028,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1187,Z2172,Z3335⟩,⟨⟨(R u65 Z452 65),(R Z4119 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1394,(R u48 (R Z2460 u47 47) 48),Z3633⟩,⟨Z789,Z1620,(R (R Z2752 u119 119) u125 125),Z3826⟩,⟨(R u82 Z1009 82),Z1929,Z2978,(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨Z249,Z4046,Z249,Z249⟩,(R Z1229 u96 96),Z2233,Z3432⟩,⟨⟨(R u79 Z550 79),Z4145,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1429,(R u98 (R u82 Z2586 82) 98),Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2787,Z3854⟩,⟨Z1057,(R (R Z1984 u47 47) u55 55),(R Z3094 u59 59),Z3947⟩⟩,⟨⟨⟨Z329,Z4064,Z329,Z329⟩,Z1277,(R (R Z2299 u47 47) u61 61),Z3506⟩,⟨⟨(R Z639 u15 15),Z4161,(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R Z1497 u95 95) u125 125),Z2652,Z3756⟩,⟨Z935,(R u34 Z1810 34),(R Z2884 u55 55),Z3882⟩,⟨(R u18 Z1089 18),(R (R Z2058 u103 103) u112 112),(R Z3200 u61 61),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3994 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2070,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z343 79),(R Z4071 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1290 18),(R u48 Z2331 48),Z3542⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,Z1503,Z2664,Z3762⟩,⟨Z948,(R u34 Z1815 34),(R (R Z2907 u119 119) u128 128),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,Z2140,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u1 Z421 1),(R Z4107 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1366 u59 59),(R (R Z2377 u109 109) u112 112),Z3604⟩,⟨Z723,(R (R Z1552 u90 90) u96 96),Z2699,Z3801⟩,⟨(R u18 Z974 18),Z1888,(R (R Z2960 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4033,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,(R Z2192 u47 47),Z3378⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z4125 u109 109),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,Z1401,Z2513,Z3642⟩,⟨(R u48 Z795 48),Z1632,Z2761,Z3831⟩,⟨Z1023,(R u98 Z1942 98),Z2994,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z276,Z4051,Z276,Z276⟩,Z1236,(R u48 Z2242 48),Z3456⟩,⟨⟨Z572,Z4150,Z572,Z572⟩,Z1453,(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨(R u82 Z901 82),Z1754,Z2795,Z3863⟩,⟨Z1065,Z2017,(R (R Z3118 u123 123) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3998 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2086,(R Z3229 u128 128)⟩,⟨⟨Z378,(R Z4075 u96 96),Z378,Z378⟩,(R u18 Z1302 18),Z2337,Z3560⟩,⟨Z674,Z1513,Z2673,Z3771⟩,⟨Z952,(R u98 Z1836 98),(R Z2911 u128 128),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4019 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3321⟩,⟨⟨(R u65 Z440 65),(R Z4111 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1375,(R u48 Z2448 48),Z3615⟩,⟨(R u111 (R u79 Z759 79) 111),(R u63 Z1566 63),(R (R Z2724 u55 55) u61 61),Z3808⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2965,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4038 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1211,Z2223,Z3395⟩,⟨⟨Z520,(R Z4129 u109 109),Z520,Z520⟩,Z1406,(R Z2539 u97 97),Z3680⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u34 (R u1 Z1669 1) 34),Z2768,Z3837⟩,⟨Z1038,Z1959,(R Z3015 u90 90),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z300,Z4057,Z300,Z300⟩,Z1248,(R (R (R Z2272 u76 76) u107 107) u112 112),Z3491⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,(R Z1470 u61 61),(R (R Z2641 u119 119) u123 123),Z3733⟩,⟨(R u82 Z912 82),Z1770,Z2805,Z3874⟩,⟨Z1074,(R u48 Z2025 48),(R (R Z3122 u123 123) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),Z2117,(R u63 Z3266 63)⟩,⟨⟨Z402,(R Z4079 u103 103),Z402,Z402⟩,Z1341,(R u48 Z2342 48),Z3577⟩,⟨Z713,Z1525,Z2681,Z3786⟩,⟨Z962,(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z173,(R Z4024 u109 109),Z173,Z173⟩,Z1182,(R u98 Z2160 98),Z3327⟩,⟨⟨(R u65 Z447 65),(R Z4116 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1390 u95 95) u123 123),(R u48 (R Z2457 u47 47) 48),Z3619⟩,⟨(R u111 (R u79 Z768 79) 111),Z1614,(R (R Z2747 u119 119) u125 125),Z3816⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),Z2971,(R (R Z3925 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4043,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R u48 Z2229 48),Z3424⟩,⟨⟨Z532,Z4141,Z532,Z532⟩,Z1412,(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2781,Z3847⟩,⟨Z1051,(R (R Z1979 u47 47) u55 55),Z3091,Z3944⟩⟩,⟨⟨⟨Z319,Z4061,Z319,Z319⟩,Z1260,Z2285,Z3498⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,Z1490,(R (R Z2645 u119 119) u123 123),Z3739⟩,⟨Z924,(R u34 Z1800 34),(R Z2880 u55 55),Z3878⟩,⟨(R u18 Z1083 18),(R u48 Z2031 48),Z3196,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4011,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1151 u55 55),(R u34 Z2128 34),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,Z1358,Z2354,Z3591⟩,⟨Z719,Z1546,Z2692,Z3793⟩,⟨Z967,Z1866,Z2946,Z3912⟩⟩,⟨⟨⟨Z194,Z4029,Z194,Z194⟩,Z1190,Z2174,Z3337⟩,⟨⟨Z455,(R Z4120 u107 107),Z455,Z455⟩,Z1395,Z2488,Z3635⟩,⟨(R u48 Z790 48),Z1628,Z2753,Z3827⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),Z2989,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨Z255,Z4047,Z255,Z255⟩,(R Z1232 u96 96),(R u48 Z2235 48),Z3439⟩,⟨⟨(R u79 Z555 79),Z4146,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R (R Z1441 u76 76) u90 90) u96 96),(R u98 (R u82 Z2587 82) 98),Z3710⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2788,Z3858⟩,⟨Z1058,Z2011,(R Z3096 u59 59),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4065 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1280,(R (R Z2300 u47 47) u61 61),Z3517⟩,⟨⟨(R u79 Z645 79),Z4162,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1499 u95 95) u125 125),Z2653,Z3758⟩,⟨Z936,(R u34 Z1811 34),Z2897,Z3883⟩,⟨(R u18 Z1093 18),(R (R Z2059 u103 103) u112 112),(R Z3201 u61 61),(R Z3987 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3995 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1108 82),Z2076,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z353,(R Z4072 u96 96),Z353,Z353⟩,(R u18 Z1293 18),(R u48 Z2332 48),Z3543⟩,⟨⟨(R u79 Z656 79),Z4167,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1504,Z2665,Z3763⟩,⟨Z949,(R u98 Z1826 98),(R Z2908 u119 119),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1161,(R u98 Z2145 98),Z3317⟩,⟨⟨(R u1 Z423 1),(R Z4108 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1367 u59 59),(R (R Z2378 u109 109) u112 112),Z3611⟩,⟨(R u79 Z752 79),(R u63 Z1557 63),Z2700,Z3803⟩,⟨(R u18 Z981 18),(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R Z2961 u123 123) u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,(R (R Z2193 u47 47) u59 59),Z3384⟩,⟨⟨Z512,(R Z4126 u109 109),Z512,Z512⟩,Z1402,Z2525,Z3644⟩,⟨(R u48 Z796 48),(R u34 (R u1 Z1663 1) 34),Z2762,Z3832⟩,⟨Z1025,(R u98 Z1943 98),Z2997,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4053 u103 103),Z287,Z287⟩,Z1239,Z2247,Z3458⟩,⟨⟨Z575,Z4151,Z575,Z575⟩,Z1455,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨(R u82 Z902 82),Z1763,Z2799,Z3866⟩,⟨Z1069,(R u48 Z2019 48),(R (R Z3119 u123 123) u128 128),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4003,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),Z2088,(R u63 Z3236 63)⟩,⟨⟨Z398,(R Z4076 u96 96),Z398,Z398⟩,(R u18 Z1303 18),Z2338,Z3572⟩,⟨Z691,Z1514,Z2678,Z3773⟩,⟨Z953,(R u98 Z1837 98),Z2912,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3323⟩,⟨⟨(R u65 Z441 65),(R Z4112 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1381,(R u48 Z2450 48),Z3616⟩,⟨(R u79 Z761 79),(R u63 Z1568 63),(R (R Z2726 u55 55) u61 61),Z3809⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),Z2966,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4039 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1212,(R u48 Z2224 48),Z3397⟩,⟨⟨Z521,(R Z4130 u109 109),Z521,Z521⟩,Z1407,(R u34 (R u18 Z2551 18) 34),Z3682⟩,⟨Z830,(R u34 (R Z1729 u2 2) 34),Z2776,Z3839⟩,⟨Z1043,Z1962,(R Z3016 u90 90),Z3941⟩⟩,⟨⟨⟨Z307,Z4058,Z307,Z307⟩,Z1251,(R (R (R Z2274 u76 76) u107 107) u112 112),Z3493⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,(R Z1471 u61 61),(R (R Z2642 u119 119) u123 123),Z3735⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2859,Z3875⟩,⟨Z1076,(R u48 Z2026 48),(R Z3123 u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,(R u34 Z2119 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z403,(R Z4081 u107 107),Z403,Z403⟩,Z1343,(R u48 Z2343 48),Z3578⟩,⟨Z714,Z1534,Z2682,Z3787⟩,⟨Z963,(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z186,Z4026,Z186,Z186⟩,Z1184,(R u98 Z2161 98),Z3328⟩,⟨⟨(R u65 Z449 65),(R Z4117 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1392 u95 95) u123 123),(R u48 (R Z2458 u47 47) 48),Z3620⟩,⟨(R (R u79 Z771 79) u95 95),Z1617,(R (R Z2748 u119 119) u125 125),Z3817⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),Z2972,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,(R u48 Z2230 48),Z3427⟩,⟨⟨(R Z533 u15 15),Z4142,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1413,(R u98 (R u82 Z2577 82) 98),Z3688⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2782,Z3848⟩,⟨Z1052,(R (R Z1982 u47 47) u55 55),(R Z3092 u59 59),Z3945⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4062,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1273,Z2294,Z3500⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3741⟩,⟨Z926,(R u34 Z1801 34),(R Z2881 u55 55),Z3880⟩,⟨(R u18 Z1087 18),Z2053,(R Z3198 u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1153 u55 55),(R u34 Z2131 34),(R u63 Z3271 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4103 u103 103) u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1363 u59 59),Z2374,Z3595⟩,⟨Z720,(R (R Z1547 u90 90) u96 96),Z2693,Z3794⟩,⟨Z970,Z1867,Z2947,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1191,Z2179,Z3339⟩,⟨⟨Z460,(R Z4121 u107 107),Z460,Z460⟩,Z1397,Z2499,Z3637⟩,⟨(R u48 Z792 48),Z1629,Z2755,Z3828⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z2990,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z262,Z4048,Z262,Z262⟩,(R Z1233 u96 96),(R u48 Z2236 48),Z3445⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4147,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R (R (R Z1446 u76 76) u90 90) u96 96),Z2594,Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2789,Z3859⟩,⟨Z1059,(R u48 Z2013 48),Z3111,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z332,(R (R Z4067 u96 96) u103 103),Z332,Z332⟩,(R Z1282 u90 90),(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨⟨(R u79 Z646 79),Z4163,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1500,Z2654,Z3759⟩,⟨Z937,(R u34 Z1812 34),Z2898,Z3884⟩,⟨(R u18 Z1094 18),Z2064,Z3220,(R Z3988 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
