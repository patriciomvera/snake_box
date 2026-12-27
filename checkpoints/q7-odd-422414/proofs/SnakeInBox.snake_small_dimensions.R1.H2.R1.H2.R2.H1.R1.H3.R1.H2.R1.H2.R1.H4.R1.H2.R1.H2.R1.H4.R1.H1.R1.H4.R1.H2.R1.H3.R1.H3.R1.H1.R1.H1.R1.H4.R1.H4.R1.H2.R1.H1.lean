import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 136349643374616) (lf 548875) (lf 548875)) (lf 6912663591) (lf 12322848423588720623686) (lf 132506990543024)) (node (node (lf 43432789794827) (lf 119858981978166) (lf 43432789794827) (lf 43432789794827)) (lf 11289920812058490978322) (lf 2007253) (lf 139104597409980)) (node (node (lf 47832446984199) (lf 16108003440) (lf 47832446984199) (lf 47832446984199)) (lf 103916399648939) (lf 139103053766813) (lf 3547567)) (node (lf 8117414157133615939732) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3482023))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 5436465169) (lf 134156727894194)) (node (node (lf 1187857) (lf 15704997994) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 16711868629) (lf 3482023)) (node (node (lf 1253401) (lf 133057014022256) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 6376054815) (lf 3539279)) (node (lf 720663361889681550) (lf 1646729) (lf 59930564976683) (lf 3539321))) (node (node (node (lf 2885804043) (lf 138549069316126) (lf 2885804043) (lf 2885804043)) (lf 1053936882281627786) (lf 1728595) (lf 139104664576213)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 51133398212635) (lf 3178789)) (node (lf 10404098780955983101962) (lf 21475295264) (lf 1089999767986790562) (lf 3375457)) (node (lf 270353) (lf 129207314800843) (lf 68727060930667) (lf 9663963152))) (node (node (node (lf 86321394720907) (lf 15435874339) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 133605361377491) (lf 16712114361)) (node (node (lf 86321931657363) (lf 133055269191766) (lf 86321931657363) (lf 86321931657363)) (lf 8120639541) (lf 6241869909) (lf 3309875)) (node (lf 120409073868947) (lf 1630279) (lf 1612345298024710182) (lf 3211625)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 132507057627309) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 114912858300615) (lf 64329148555347)) (node (node (lf 5301723143) (lf 128655075131446) (lf 5301723143) (lf 5301723143)) (lf 133603213631667) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 16644874360) (lf 118207768879251) (lf 118207768879251)) (lf 12550758555) (lf 995415378645057692) (lf 3260741)) (node (lf 1302559) (lf 1035945575462789254) (lf 132506789404873) (lf 3391859))) (node (node (node (lf 13355835527) (lf 12483543070) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 5436416017) (lf 2007157)) (node (node (lf 97316511015049) (lf 16912957564) (lf 97316511015049) (lf 97316511015049)) (lf 16443154611) (lf 16711868569) (lf 3211535)) (node (node (lf 10805780631) (lf 138554706460786) (lf 10805780631) (lf 10805780631)) (lf 139100905971869) (lf 193520355475488) (lf 3342675)) (node (lf 2214846493) (lf 58829979623499) (lf 1630362445917274154) (lf 3391869))) (node (node (node (lf 5033517067) (lf 1523875) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 63228026216531) (lf 139104933028021)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 12282388631) (lf 12765570287955624935450) (lf 3326245)) (node (lf 102815008792731) (lf 811075) (lf 893029) (lf 3490145)) (node (lf 88521290514584) (lf 1053962173398221003) (lf 68727060930605) (lf 9664225296))) (node (node (node (lf 112710479093899) (lf 16107044899) (lf 112710479093899) (lf 112710479093899)) (lf 20267221006) (lf 981902380739747986) (lf 68727329366109)) (node (node (lf 954862087250813074) (lf 15369715802) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107974297) (lf 68725718605901) (lf 3473719)) (node (lf 8043618172539877081226) (lf 47834057990151) (lf 1044962122311188646) (lf 3391851)) (node (lf 1417385) (lf 14832771277) (lf 9298226494919463764140) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 114363102478478) (lf 1666395641519816754)) (node (node (lf 113809185431691) (lf 138550679928886) (lf 113809185431691) (lf 113809185431691)) (lf 8929061901273753084066) (lf 1540282755446358038) (lf 3195139)) (node (node (lf 100615582834823) (lf 131956831289446) (lf 100615582834823) (lf 100615582834823)) (lf 4094074909) (lf 778331) (lf 3211591)) (node (lf 10551960966121102983190) (lf 7047094345) (lf 136905372803273) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 119857371365406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7181000715) (lf 114912858316945) (lf 68727329415253)) (node (node (lf 114910844690577) (lf 827459) (lf 114910844690577) (lf 114910844690577)) (lf 16443154581) (lf 117661972889752) (lf 3244315)) (node (lf 10805780617) (lf 1532087) (lf 1859683) (lf 3490135)) (node (lf 2214846481) (lf 99739700883462732043010058) (lf 130307900137643) (lf 3408255))) (node (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 102157552558725185994768402) (lf 9298262528114529304756)) (node (node (lf 14161191059) (lf 136353267253326) (lf 14161191059) (lf 14161191059)) (lf 3825655861) (lf 121510733373595) (lf 3309867)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 1941733) (lf 3309923)) (node (lf 352291) (lf 1053962173398212746) (lf 139104396091627) (lf 9664503824))) (node (node (node (lf 918828891648401546) (lf 16643981347) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 6241820755) (lf 1711436585663037532)) (node (node (lf 47830836387863) (lf 133055537627226) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 8389369933) (lf 3309885)) (node (lf 121506840682651) (lf 98531217785703672605851654) (lf 1908841) (lf 3178861)) (node (lf 1876141) (lf 14832738445) (lf 1657386792527921232) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 128653330300956) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 5436465229) (lf 134706483716275)) (node (node (lf 113810124955787) (lf 14631256154) (lf 113810124955787) (lf 113810124955787)) (lf 3825639475) (lf 14430134423) (lf 3293443)) (node (node (lf 118209782145171) (lf 131957099724906) (lf 118209782145171) (lf 118209782145171)) (lf 8389107741) (lf 6376087639) (lf 3342667)) (node (lf 10805829787) (lf 13490512009) (lf 8855486620552901755048) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 128653464518686) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 7674638256168252850316) (lf 16107044931) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772698647) (lf 136353670561944) (lf 3440927)) (node (lf 17044376608779) (lf 4094107681) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 2214830097) (lf 113813212455051) (lf 129758144315562) (lf 3539327))) (node (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 133605092925651) (lf 1693419988130267192)) (node (node (lf 12013756563) (lf 15369683030) (lf 12013756563) (lf 12013756563)) (lf 8120639543) (lf 120960977617050) (lf 3506479)) (node (lf 120407194820755) (lf 1745101) (lf 57731273252903) (lf 3457383)) (node (lf 1400995) (lf 7315497035) (lf 139104127639725) (lf 131951059927056))) (node (node (node (lf 2080514063) (lf 12483739702) (lf 2080514063) (lf 2080514063)) (lf 1466419) (lf 14832804051) (lf 139104664527069)) (node (node (lf 47832446984211) (lf 15436914790) (lf 47832446984211) (lf 47832446984211)) (lf 1116994424628740264) (lf 139103053766869) (lf 3440961)) (node (lf 103914386186381) (lf 127008023060679) (lf 66527500755017) (lf 3375473)) (node (lf 3691323431) (lf 44535523139655) (lf 132507057856689) (lf 126454038577176))))) (node (node (node (node (node (lf 548883) (lf 138548666662936) (lf 548883) (lf 548883)) (lf 6912532487) (lf 12322848423588720623630) (lf 132506722107568)) (node (node (lf 5301723147) (lf 12214640694) (lf 5301723147) (lf 5301723147)) (lf 133602945179827) (lf 1745045) (lf 139104597278908)) (node (node (lf 84023517438318590189256710) (lf 16241279077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399648923) (lf 139103053717661) (lf 3178821)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 108807751456828358694338600) (lf 3506545))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 62127843434513) (lf 134156727763122)) (node (node (lf 44532435656719) (lf 16107651184) (lf 44532435656719) (lf 44532435656719)) (lf 7852236853) (lf 14430150809) (lf 3514795)) (node (node (lf 10330428900450345598996) (lf 136355548954736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399599773) (lf 6375989279) (lf 3178833)) (node (lf 1318945) (lf 15638012041) (lf 58830516477995) (lf 3187075))) (node (node (node (lf 5033287691) (lf 12214255651) (lf 5033287691) (lf 5033287691)) (lf 1053944578863022218) (lf 50033618231379) (lf 139104664576181)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 50033349713947) (lf 3227941)) (node (lf 10404368996933625331722) (lf 581699) (lf 1876069) (lf 3408225)) (node (lf 88521357631633) (lf 120410416439435) (lf 62129722712109) (lf 10939924496))) (node (node (node (lf 95117487743115) (lf 15436374118) (lf 95117487743115) (lf 95117487743115)) (lf 8707709976289488486540) (lf 120410953375891) (lf 16712016057)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 3825541145) (lf 6241869901) (lf 3326259)) (node (lf 120409073868939) (lf 47834058006599) (lf 128108608643271) (lf 3309929)) (node (lf 1384611) (lf 14832738507) (lf 139104127393965) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 12483526684) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 113813078204559) (lf 64329148424243)) (node (node (lf 5301854223) (lf 131953610063926) (lf 5301854223) (lf 5301854223)) (lf 133602945163411) (lf 1761367) (lf 3129438)) (node (node (lf 87421443301511) (lf 16912449637) (lf 87421443301511) (lf 87421443301511)) (lf 102816351084699) (lf 1135028616763703452) (lf 3293509)) (node (lf 18144022454287) (lf 1646665) (lf 132506789404841) (lf 3424627))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 7583965201) (lf 68727597867123)) (node (node (lf 97317584773263) (lf 13825065027) (lf 97317584773263) (lf 97317584773263)) (lf 12685090997) (lf 16711852185) (lf 3244303)) (node (node (lf 10805780629) (lf 138555109113976) (lf 10805780629) (lf 10805780629)) (lf 139100905906333) (lf 1585318752055590944) (lf 3359063)) (node (lf 2214846489) (lf 58829979639883) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 9597722763) (lf 548899) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 50033618214931) (lf 139104664330421)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 12282290327) (lf 12765570287405265141786) (lf 3309863)) (node (lf 120407194837147) (lf 696387) (lf 958565) (lf 3514795)) (node (lf 88521290481808) (lf 981897982156300426) (lf 110016382146554406048989228) (lf 113259361976336))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 20267188238) (lf 1089988771796639890) (lf 68727329366077)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 68725718605853) (lf 3506487)) (node (lf 1286173) (lf 56630151012359) (lf 1044962122311188646) (lf 3457387)) (node (lf 1482921) (lf 15906513101) (lf 9298240007367613317292) (lf 12483493912)))) (node (node (node (node (lf 89070240874630) (lf 119857237147676) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 114363102445710) (lf 1666395641519685682)) (node (node (lf 87420906365063) (lf 1523779) (lf 87420906365063) (lf 87420906365063)) (lf 8929043885775664726162) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 118207768879239) (lf 133056342933606) (lf 118207768879239) (lf 118207768879239)) (lf 8389107765) (lf 778327) (lf 3342663)) (node (lf 10551960966121102983182) (lf 14027399367) (lf 136905372803241) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 10604027934) (lf 84122371432583) (lf 84122371432583)) (lf 10994736873683535806474) (lf 132505178595529) (lf 68727597867093)) (node (node (lf 6493974569610265067656) (lf 1876035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857885867424759956) (lf 136353804877976) (lf 3391773)) (node (lf 6789122479188201341064) (lf 1532063) (lf 63229100089443) (lf 3539287)) (node (lf 270367) (lf 99740291179273090748661770) (lf 129207851638955) (lf 3441023))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 102158438002440724053245970) (lf 9298276040562678857908)) (node (node (lf 10403111059) (lf 138552290541646) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 120410684874907) (lf 3359023)) (node (lf 120407060603019) (lf 1679561) (lf 2007269) (lf 3342691)) (node (lf 417827) (lf 1679437) (lf 132507057873101) (lf 15369109520))) (node (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318323159184) (lf 7852433491) (lf 1711436585663037500)) (node (node (lf 47832447000599) (lf 136354072559706) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 6241755165) (lf 3350935)) (node (lf 86322065875085) (lf 118211393167559) (lf 66528037642343) (lf 3244397)) (node (lf 1876149) (lf 15906480269) (lf 202317723697256) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 5436465225) (lf 134706483585203)) (node (node (lf 113810124955783) (lf 1523813) (lf 113810124955783) (lf 113810124955783)) (lf 4094074931) (lf 14430036119) (lf 3326211)) (node (node (lf 118208171532423) (lf 133056611369066) (lf 118208171532423) (lf 118208171532423)) (lf 68723570745373) (lf 6376087631) (lf 3359055)) (node (lf 10805829783) (lf 1712329) (lf 9150634525732254580904) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 131951999451166) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 132505178546321) (lf 139104933028083)) (node (node (lf 7674638256168252850312) (lf 16241279043) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 1794139) (lf 3473695)) (node (lf 50029859676187) (lf 21475328056) (lf 133606435250403) (lf 3490139)) (node (lf 270365) (lf 129207314784459) (lf 1062978719843958954) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 1876003) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 133605361361107) (lf 206716307144760)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 66524279136297) (lf 120960977551514) (lf 3522863)) (node (lf 102815008776331) (lf 1876173) (lf 1612345848116297798) (lf 3506535)) (node (lf 1466531) (lf 6241787981) (lf 130307900154029) (lf 133050571571216))) (node (node (node (lf 43432789811215) (lf 12214362166) (lf 43432789811215) (lf 43432789811215)) (lf 63225610018867) (lf 16443416787) (lf 139104664395965)) (node (node (lf 30238650327047) (lf 15704342629) (lf 30238650327047) (lf 30238650327047)) (lf 12685107379) (lf 121510733455517) (lf 3473729)) (node (lf 121506572230797) (lf 127007083520135) (lf 66527500754985) (lf 3408241)) (node (lf 6912548903) (lf 44535523139599) (lf 132506789224625) (lf 128653061865496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811120682653817520134) (lf 12322848423588720590862) (lf 1085497268139327664)) (node (node (lf 2080497671) (lf 15369420854) (lf 2080497671) (lf 2080497671)) (lf 133603213615283) (lf 16443482325) (lf 139104060407996)) (node (node (lf 87421443301523) (lf 16242221170) (lf 87421443301523) (lf 87421443301523)) (lf 12550824107) (lf 139103053652125) (lf 3195205)) (node (lf 8117414155484147122316) (lf 963883583378350214) (lf 108807751488355205353373736) (lf 3539313))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 7583965261) (lf 1099011914909499570)) (node (node (lf 97316511015053) (lf 16241868914) (lf 97316511015053) (lf 97316511015053)) (lf 12416622771) (lf 16711868617) (lf 3547567)) (node (node (lf 84122774184073) (lf 138554572243056) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021037) (lf 6241787937) (lf 3162451)) (node (lf 18144022470681) (lf 1663051) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 2885902347) (lf 12215148598) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 63227757764691) (lf 134706483601589)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 12416639155) (lf 12765570287955625001034) (lf 3260709)) (node (lf 87421711769747) (lf 614467) (lf 827491) (lf 3440993)) (node (lf 88521357598865) (lf 129206509461643) (lf 68726792478765) (lf 100065222246416))) (node (node (node (lf 112709673787531) (lf 15704342563) (lf 112709673787531) (lf 112709673787531)) (lf 2886000655) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 8120639529) (lf 8389369947) (lf 3359031)) (node (lf 6862900449933387776138) (lf 56630687899719) (lf 127558852821190) (lf 3342697)) (node (lf 1417379) (lf 15906480331) (lf 9298240007368016167084) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 81605370651179753903570950) (lf 133053121708086) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 133603213598867) (lf 47834326425623) (lf 3162371)) (node (node (lf 100615985504407) (lf 16913309820) (lf 100615985504407) (lf 100615985504407)) (lf 846779546229620890) (lf 1135028616763637916) (lf 3342661)) (node (lf 18144022421519) (lf 5436416071) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 13355901063) (lf 113260301500446) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 101553901283135817486237712) (lf 66528306159701)) (node (node (lf 114910844559503) (lf 14362001475) (lf 114910844559503) (lf 114910844559503)) (lf 16443187381) (lf 16711753881) (lf 3277079)) (node (lf 10268876937) (lf 851282596235411612) (lf 193520355377184) (lf 3408215)) (node (lf 2214846489) (lf 50033081278475) (lf 130307900334283) (lf 3359103))) (node (node (node (lf 10403029131) (lf 1335363) (lf 10403029131) (lf 10403029131)) (lf 7315234829) (lf 63227757748243) (lf 9298276040563618513076)) (node (node (lf 10403094675) (lf 131955220676686) (lf 10403094675) (lf 10403094675)) (lf 828762948696850582) (lf 121510733439179) (lf 3162411)) (node (lf 102814874558611) (lf 630857) (lf 1876195) (lf 3539297)) (node (lf 1335331) (lf 1053955576194228362) (lf 110016824868412175078228012) (lf 117657408552976))) (node (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 166029074677774) (lf 1089990970819895442) (lf 68727329235005)) (node (node (lf 17044108140551) (lf 128657491050586) (lf 17044108140551) (lf 17044108140551)) (lf 101717107875993) (lf 8389369941) (lf 3522871)) (node (lf 51131384569877) (lf 56630687883271) (lf 127558852591782) (lf 3506539)) (node (lf 1876137) (lf 14027432077) (lf 1974385) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 15369207836) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 113809185431687) (lf 13825949774) (lf 113809185431687) (lf 113809185431687)) (lf 8929061900174174208146) (lf 12617996332616565440534) (lf 3260675)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 4094009373) (lf 778319) (lf 3162443)) (node (lf 10551960966121102950414) (lf 1646791) (lf 132506789159081) (lf 3342709))) (node (node (node (lf 92919001325703) (lf 15369224222) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 114912858284177) (lf 68727597867061)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 1117010369560772760) (lf 3359007)) (node (lf 1269787) (lf 1499295) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 2214830105) (lf 120410416455883) (lf 129758144512202) (lf 3473791))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 3825655849) (lf 120960977617098) (lf 3440943)) (node (lf 120409073885339) (lf 1745097) (lf 1892455) (lf 3359079)) (node (lf 811043) (lf 5436448843) (lf 132507057873069) (lf 126453501706256))) (node (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 131953275011216) (lf 7852499029) (lf 1711436585662906428)) (node (node (lf 30238650327059) (lf 138553095848026) (lf 30238650327059) (lf 30238650327059)) (lf 136901614182553) (lf 8389369885) (lf 3375425)) (node (lf 103914386186389) (lf 127007486189767) (lf 62129454243913) (lf 3309933)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 202317723697232) (lf 10201374744)))) (node (node (node (node (lf 2617434119) (lf 133051376877596) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 62127843434569) (lf 133605898215603)) (node (node (lf 711647915559436422) (lf 1876154) (lf 711647915559436422) (lf 711647915559436422)) (lf 7852171315) (lf 118211661586583) (lf 3350935)) (node (node (lf 118209782145159) (lf 136355146301546) (lf 118209782145159) (lf 118209782145159)) (lf 11658900734476825231388) (lf 6376087583) (lf 3457359)) (node (lf 10805829775) (lf 15638077641) (lf 9150666052578913616040) (lf 3449251))) (node (node (node (lf 1138699) (lf 133051511095326) (lf 1138699) (lf 1138699)) (lf 837764100167843978) (lf 941365585509941392) (lf 136905641320661)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828646) (lf 51133398278219) (lf 3490079)) (node (lf 50029859659795) (lf 175925887434784) (lf 1053968771944571042) (lf 3244381)) (node (lf 2214797329) (lf 120410282221707) (lf 129207784521898) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 1335397) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 120410819158163) (lf 206716307046456)) (node (node (lf 14161436819) (lf 128657222615126) (lf 14161436819) (lf 14161436819)) (lf 66524279136281) (lf 120410617757850) (lf 3162419)) (node (lf 120407194820747) (lf 1876181) (lf 1612345848116297766) (lf 3539303)) (node (lf 1859747) (lf 7315529805) (lf 139104396091597) (lf 136349106503696))) (node (node (node (lf 5301739535) (lf 113261912113206) (lf 5301739535) (lf 5301739535)) (lf 63225610002451) (lf 14295916693) (lf 139104127525053)) (node (node (lf 47830836371463) (lf 15705350250) (lf 47830836371463) (lf 47830836371463)) (lf 12685107371) (lf 139103053766861) (lf 3506497)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 66528037642313) (lf 3441009)) (node (lf 56628540153895) (lf 44535523106831) (lf 132506990739664) (lf 131951596797976))))) (node (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 12322848423038629232654) (lf 1990771)) (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 133602810945683) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 100615582834835) (lf 16643981413) (lf 100615582834835) (lf 100615582834835)) (lf 12550824091) (lf 1135028616763703500) (lf 3227973)) (node (lf 8117414157133615890572) (lf 1035941177416278150) (lf 136905372803303) (lf 3359091))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 7583965257) (lf 133605831098546)) (node (node (lf 114908697059469) (lf 16644522104) (lf 114908697059469) (lf 114908697059469)) (lf 12685058227) (lf 14430052505) (lf 3383707)) (node (node (lf 10268893333) (lf 136355683172466) (lf 10268893333) (lf 10268893333)) (lf 139100906021021) (lf 193520355475536) (lf 3277139)) (node (lf 2214846493) (lf 50033081294923) (lf 1630362445917470762) (lf 3375485))) (node (node (node (lf 5033385995) (lf 1523747) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 63228026200147) (lf 139104933028053)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 12416639143) (lf 12765570287955625000986) (lf 3309861)) (node (lf 87421711769739) (lf 680003) (lf 860261) (lf 3473761)) (node (lf 88521223381137) (lf 129207314768011) (lf 68727060930637) (lf 12483428368))) (node (node (node (lf 95118293049483) (lf 15704809578) (lf 95118293049483) (lf 95118293049483)) (lf 20267221030) (lf 133605361344659) (lf 2072701)) (node (node (lf 117108525703317) (lf 14630559834) (lf 117108525703317) (lf 117108525703317)) (lf 8120639513) (lf 6241869853) (lf 3424567)) (node (lf 8043618171440365453450) (lf 56630687948871) (lf 127558852821158) (lf 3359083)) (node (lf 1482915) (lf 13758980237) (lf 8855504637150434525356) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 819747502366670982) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 87420906365067) (lf 136351656640566) (lf 87420906365067) (lf 87420906365067)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 3187075)) (node (node (lf 118208171548823) (lf 128658296356966) (lf 118208171548823) (lf 118208171548823)) (lf 1548349) (lf 1135028616360984732) (lf 3162439)) (node (lf 17044242358287) (lf 7047028807) (lf 136904835915945) (lf 3178869))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 7181017131) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 114910844559501) (lf 14630469699) (lf 114910844559501) (lf 114910844559501)) (lf 16443220149) (lf 136353804878024) (lf 3424537)) (node (lf 12416393365) (lf 1135011022429913260) (lf 193520221159456) (lf 3424599)) (node (lf 2214846481) (lf 58829979607051) (lf 130307900334251) (lf 3383707))) (node (node (node (lf 11476770955) (lf 13825064995) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 63228026183699) (lf 9150688575524852891828)) (node (node (lf 12013707411) (lf 133054732320846) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 121510733439131) (lf 3244331)) (node (lf 120407060603027) (lf 696393) (lf 1908965) (lf 3162467)) (node (lf 319523) (lf 1053962173263995018) (lf 110016824881924623227781164) (lf 119856431841296))) (node (node (node (lf 112711552966797) (lf 16241680498) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 1744981) (lf 68726792364093)) (node (node (lf 30238650343447) (lf 131956025983066) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 6241820701) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 98530627489893313900199942) (lf 127008761233574) (lf 3539307)) (node (lf 1482925) (lf 15906611405) (lf 62129722695761) (lf 113259898847256)))) (node (node (node (node (lf 1543626759) (lf 126454307012636) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 1712209) (lf 134706483716307)) (node (node (lf 113810124972175) (lf 14362820694) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 14430134471) (lf 3285391)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 8389107757) (lf 778271) (lf 3244363)) (node (lf 10551960965571011592206) (lf 15638012103) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 126454441230366) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 132505178595473) (lf 112434676543674628493180980)) (node (node (lf 7674638247921714299016) (lf 15704342595) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 136353804779672) (lf 3408159)) (node (lf 17044376608787) (lf 12483739806) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 2214830097) (lf 129206509478091) (lf 129758144512170) (lf 3506559))) (node (node (node (lf 13624270987) (lf 14630469667) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 120410953392339) (lf 206716307144808)) (node (node (lf 14161207443) (lf 14362124374) (lf 14161207443) (lf 14161207443)) (lf 3825655833) (lf 990912328639266970) (lf 3457327)) (node (lf 102815008776339) (lf 1876169) (lf 57731273482279) (lf 3424615)) (node (lf 1368227) (lf 6241755211) (lf 139104127639757) (lf 128652524994576))) (node (node (node (lf 1140973575) (lf 16912769148) (lf 1140973575) (lf 1140973575)) (lf 131953274978448) (lf 1745107) (lf 1711436585126035516)) (node (node (lf 47830836371475) (lf 15435874405) (lf 47830836371475) (lf 47830836371475)) (lf 833265998702641304) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 121506572230805) (lf 113812943986823) (lf 62129454243881) (lf 3285391)) (node (lf 1368103) (lf 1695823) (lf 202317723664464) (lf 15369175064)))) (node (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 7583965263) (lf 134156727894226)) (node (node (lf 927820697673220230) (lf 15436562534) (lf 927820697673220230) (lf 927820697673220230)) (lf 4094107701) (lf 118211594469526) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 138554169589866) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399665309) (lf 6376054863) (lf 3490127)) (node (lf 10671546511) (lf 1908937) (lf 1925227) (lf 3506553))) (node (node (node (lf 1812062219) (lf 136350046027806) (lf 1812062219) (lf 1812062219)) (lf 1053944578930204834) (lf 1080978823225868432) (lf 136905641320629)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 1396146674501828630) (lf 51133398278171) (lf 3522847)) (node (lf 50029859659787) (lf 21475328032) (lf 1089997568963535010) (lf 3318163)) (node (lf 270361) (lf 129206375243915) (lf 1941613) (lf 86871082516496))) (node (node (node (lf 7453250302387237781643) (lf 1876131) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 133604958691475) (lf 16712114409)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639449) (lf 1810525) (lf 3277107)) (node (lf 120409073901723) (lf 125358554317000) (lf 1612345848116068390) (lf 3178857)) (node (lf 368681) (lf 7315628109) (lf 139104396091565) (lf 138548129792016))) (node (node (node (lf 2080497675) (lf 117659958689846) (lf 2080497675) (lf 2080497675)) (lf 11289650596080848748562) (lf 1810645) (lf 139104597410012)) (node (node (lf 47832447049751) (lf 16107044965) (lf 47832447049751) (lf 47832447049751)) (lf 12685107355) (lf 121510733389981) (lf 3522881)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 66528037642281) (lf 3457393)) (node (lf 3691307015) (lf 43435743043599) (lf 132506990739632) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107c496c5150801 0xd0c1a4855a925f 0x73c0ea855c9263 0x24d61cd835e9267) (w 0x24de20a83930821 0x9a249cc3610ab5 0x1ebc3aa493b80f2 0x1ad249ec6f50eab)) (q (w 0x64437a86b58f5e 0x25063d786f4927f 0x10424a1c0550139 0x1a9437f49458862) (w 0x1bf24a3c3410dff 0x252635e83410d46 0x1be44a5c79d0f35 0x253e1a08659129b))) (q (q (w 0x25463cd879d0ef9 0xd7a4a9c53b0ac9 0x1ebc3694955894e 0x25663ce874492af) (w 0x2576296895b8f36 0x145c296495f8cb6 0x15cc32b49618366 0x259635a874092c7)) (q (w 0x1edc3454967832a 0x25ae35e86a312d3 0x1eb4345496d832a 0x25c63cc896f8d4e) (w 0x196a4b9c7af0f31 0x1eb23cdc69f0f36 0x25d634587410f5e 0x1d543cc49778a5a)))) (q (q (q (w 0x15cc4b1855b12f3 0x20ec21587be92f7 0x1c2c39f86c692fb 0x196a4bfc35103c2) (w 0x1a843ac498192e2 0x258a4c1c5610eb3 0x1e6432c498592e2 0x1b4e4a086d2930f)) (q (w 0x13524b9c9730dc9 0x8842ce49898782 0x26361f089349317 0x1ebc3bc498f8826) (w 0x1a2c2fb87ad1323 0x10d41af49938ae6 0x1a9435f49958862 0x1b0c3cb87728d7f))) (q (q (w 0x99a2e6c1e10b9a 0x255c3bc49978402 0x23bc273881a9333 0x1a2c35287b89337) (w 0x1b5c3c086ba933b 0x26861b08412933f 0x268e21581bd0a59 0x20c24c7c98f0829)) (q (w 0x14b24d2c5110a2e 0xa3400949a78e82 0x1e8c36e49a983b6 0x26ae16c82bc8dbb) (w 0xd7a4d6c57f0be5 0x26be1c98387085e 0x26c60d680ef0329 0x1a024d9c2a5051d))))) (q (q (q (q (w 0x17f24dac25104aa 0x11dc4c649b78ba2 0x26ee31d86229373 0x26f63d487ab0e85) (w 0x4ca4dfc8550025 0x1d2c3a442ed85da 0x1c724e1c6fd1383 0x1d2c38f471d8f02)) (q (w 0x1b9a4e2c6d90e3f 0x2594295469f8d3e 0x1ea43d586f68dcf 0x272628c8830938f) (w 0x272e0a781530025 0x1d044e6c7af0e69 0x21244e58898939f 0x54442c80129397))) (q (q (w 0x21664e58155029a 0x4a4e5c8770025 0x5140a388499092 0x274e1be840c93a3) (w 0x1bb23d9c7b30d15 0xed426d499d933a 0x128c4aa49d589fa 0x275e4e1833e92ab)) (q (w 0x9ac4ecc6a10dad 0x26400949db8df6 0x145428988551182 0x20b429088c093bb) (w 0x148c28f882e93bf 0x217c00949df93be 0x27863d786e490bf 0x1bd24b9c9730581)))) (q (q (q (w 0x279616089e393c2 0x19fa375c6a30dd5 0x1cba4f3c5510aa6 0x27ae35c89e98f3a) (w 0x1ebc39549ed8926 0x27be34f86b88e57 0x1bae35e86eb0585 0x1ed2422c8450025)) (q (w 0x1b5e34586d70f02 0x1a9436d49f184d6 0x21fc16c88e28d4b 0x27ce27e835e8db7) (w 0x1ea24fac72b0e81 0x1a8c35e49f78f56 0xa0434b86de8d47 0x21540fa46978d8a))) (q (q (w 0x1c0c1a846bd91b2 0x15442a9868090ab 0x243443b81f493f3 0x78434e86c890ef) (w 0x15342a986208d3b 0x127624e84148d93 0x225a4fdc33310f1 0x18ec31049fd8a26)) (q (w 0x280629d85b693ff 0x1d04501c7af0e35 0x281e3d58736940b 0x236a504c71d0d75) (w 0x1802505c8df0b0e 0x15c04e4a0d8bba 0x20ba507c413081a 0x147446a49c99392)))))) (q (q (q (q (q (w 0x13524e4c9c90a42 0x11244754a118786 0xcfc4a087ac9427 0x250618c87ad8d16) (w 0x4a4a4c9490329 0x145c417485190a2 0x145c41b4a158a26 0x28662998838942f)) (q (w 0x20d250dc517107a 0x145c4124a1d8a2e 0x288627f817e943f 0x288e2a685530c3d) (w 0x2896135899f0329 0x289e282832b0309 0x180a108c1d70421 0x1eda514c21b0442))) (q (q (w 0x154c33247b78e96 0xe7c3014a2b8a9e 0xf8421f4a2d8736 0x10fe20984150736) (w 0x16e2517c6a10efd 0x17aa518c25104be 0x1d9a519c55107d6 0x28d63cc87678f5e)) (q (w 0x28de2f889510cb9 0xd0251cc3810825 0x26642f949db93b6 0x1e2e3ce878a9477) (w 0x28f602780550165 0x276a3c3c7af0f0d 0x80447547af8402 0x1d9c3d349db9102)))) (q (q (q (w 0x1e1c3bc47678b4a 0x28fe4ad852e8f0f 0x104a520c7990cb9 0x15442f44a43882e) (w 0x17042b98a36948b 0x291e3d1868c946f 0x29260f080050d82 0x1962525c22f0462)) (q (w 0x18b432d4a4d8ae2 0x20a404b87c68c5b 0x18ac41f4a4f912a 0x1e263d5878894a3) (w 0x2102529c2d91239 0x1b4c19f4a5194a2 0x1a3400246d384d2 0xe4c1c4468d8d1e))) (q (q (w 0x1a9c37282be8d1f 0x1dea372c79904f2 0xb4209477b93ee 0x295e315861294ab) (w 0x1a3e20a868f0821 0x296616b82d91001 0xd7a52dc15f09b1 0x18ac33a4a5d8866)) (q (w 0x298616e865a94bf 0x8042b04a3f947e 0x7742a6853e94c7 0x16402d85bc8a7f) (w 0x299e1e0841494cb 0x29a602a80570b79 0x2902535c2d90681 0x10ac2fb4a418ae6))))) (q (q (q (q (w 0x29be2b9865c94db 0x1c6a538c5d10b6d 0x26462fb871b9322 0x20b2350c6a10df5) (w 0xf04539c5150a2e 0x18a433f4a75934a 0x1a86350877e94ef 0x18a453cc30f0d05)) (q (w 0x29f62e8867e94f7 0x209a53fc5170fc5 0x13e44f94a818a2e 0x1372541c4d513e7) (w 0x4a542c16108c6 0x12043274a1f943e 0x183c2df8a76950f 0x2a2e0b084d89513))) (q (q (w 0x1daa546c5171071 0x1eac3b4476b8f02 0x2a3e23d846a8ed3 0x17f2548c4330825) (w 0x28bc5364a938b12 0x26664cc8268952b 0x80415e4a6d94da 0x2a662df85a4952f)) (q (w 0x1a1254dc51111d5 0x1e8c3924a9d890a 0x1c5254fc7030e4b 0xf0426e47158f46) (w 0x2a8e2b8865c9543 0x19da552c6470d05 0x1cac3bc4aa78b82 0x127c1ca83869553)))) (q (q (q (w 0x2ab623084dc9557 0x1d5a557c5c10be9 0x28ec13547578f3a 0x2ac61be84149477) (w 0x127a559c0530821 0xd7a55ac02b005e 0xfa41cd8ab788fe 0x2aee1b9840c9573)) (q (w 0x166a55ec3e309b1 0x2afe2fe8601044e 0x127a560c48106bd 0x11fc26c4ac386fe) (w 0xd7a563c35f158b 0x11e41af4ac9872a 0x9dc0f482749597 0x9de55c84da84eb))) (q (q (w 0x19da544ca890b49 0x26642fa47678ece 0x2b364ec82689333 0x19da3f3c7e70025) (w 0x1c0a353c6a70f4e 0x1c0e1a88005148e 0x291e33d82af0ca5 0x18820f1c1e30025)) (q (w 0x120433f4acf8a62 0x14f62a6853c95a3 0x14a2569c3950709 0xd6428649d793ae) (w 0x10ac296450b8a16 0x1e0e3a587828a1b 0x2b5627e83bb09b5 0x136456bc4850c3d))))))) (q (q (q (q (q (q (w 0xf042064ad988b6 0x2b761ca849e95b7 0x2b7e15f89e30681 0x782570c0790f89) (w 0x2af426e46978d2e 0x1ade3d586b6957b 0x14a2571c62b1301 0x281c3d84ae592ea)) (q (w 0x2ba634584c515cf 0x1c0a575c51109ca 0x15b2576c3a7075a 0xf32577c39d0726) (w 0x2bc626c84d500b6 0x27be15f89ef0329 0x193a579c3190679 0x17a257ac2a90c36))) (q (q (w 0x1a9c39a45e987de 0x18a432b46a7898a 0x17042d247358ae2 0x8c1cc803a95ef) (w 0x2bee2c3860295f3 0x27d624989f50a59 0x1c0a35bc6b70e6d 0x1a2a39bc44b0886)) (q (w 0x1e063c087b58f6a 0x17a257ec2e70681 0x17a630185fd04b6 0x197257fc9650a59) (w 0x127a4aec57312ba 0x13942644b0186fa 0x104c0138a0e9607 0x2ace02d8ab2960b)))) (q (q (q (w 0x1c623d8c7b10d15 0x141d9869b0de6 0x2c262eb85b4960f 0x1e0c3a44b0b876e) (w 0x1e0e14486208e93 0x2c362ba84270be1 0x10024cec99d057d 0x642587c52d140a)) (q (w 0x2564294496b92d6 0x2bfc0c8472f8e5e 0x3fc4f6819092b3 0x2bfe2c5856693db) (w 0x106c2964b118412 0x2c5626f8ae49627 0x1ede34587b70e61 0x1eac3d84b178926))) (q (q (w 0x2c6e3388b198f52 0xd4258ec4e515c9 0xcc099470d8e1a 0x17ac1058afe963f) (w 0x271c33b4aff83ea 0x1dfe3c0877e9643 0x2c5a398c74b0e61 0x8ec4d4478181fe)) (q (w 0x1d3437f8af2962f 0x1bb638086ec9647 0x1c0620880290819 0x1052592c9750a4d) (w 0x2c9e561837f004a 0xe22594c47f09a9 0x17d2595c40d0e02 0x2aa42474b2d883e))))) (q (q (q (q (w 0x3fc0c84aa98be2 0x2cc63db848e965f 0x1242599c5730ab5 0x159a59ac74513d2) (w 0x188259bc58f0412 0x11a259cc63f0506 0x1c1c1a84b3b88ee 0x2c9620f8b248e0f)) (q (w 0x2cf62b3802f0709 0xe042b74b3f8aca 0x15944c5856e9683 0x1eac396848e9317) (w 0x18ec33f472d8f52 0x2d0e1db8b2a8f53 0x188a5a2c2210b31 0x12c25a3c63f0506))) (q (q (w 0x45425c4b4985e2 0x1c2c1a84b4b893e 0x2d361dd84d48e17 0x194a5a7c5310c3d) (w 0x2d4630f86270552 0x16125a9c95b0cad 0x85e2ad8561042e 0x1cea54fca9f06a1)) (q (w 0x58c26e473b8e96 0x2d5627c867e8e97 0xf2a591cb230a51 0x2d5e2db85b500ba) (w 0x131a4bac9750a55 0x24ba573c68b15ce 0x161c2fe4b5986ce 0x2d7616b834096b7)))) (q (q (q (w 0xa5229ec1dd0a79 0x75c107429583b6 0x193e2a9864e841f 0x1502328c5530ca1) (w 0x76c149454183ba 0x8f60ec823c8527 0x90211fc1d9047d 0x154c326424183b2)) (q (w 0xa460ed82908c9b 0x194a147c1db051d 0x76412146538aa6 0x179e2a885e68487) (w 0x16722ccc54f0b31 0x15442f5459d8a9e 0x17962a885e48bd7 0x26ca2cdc54f0b35))) (q (q (w 0x154c54349b383b6 0x2bd62a98af4950f 0x1602523c485148d 0x152c31b45818a8e) (w 0xece1a283b28c6f 0x8ca1d8c3450761 0x151c2c1423383a2 0x16162a385848b07)) (q (w 0xa0231cc54b0c71 0x74c13f428183a6 0x173e2a485ce84ff 0x11522e5c5490b95) (w 0xd1c2284455868e 0x114e1a3845288a3 0xdc2102c1cf0409 0xd0c1b743718686)))))) (q (q (q (q (q (w 0x14de0ea853686df 0x14e229ac1d50a69 0x145c4d8453983aa 0x27764ee8a149363) (w 0x2c0a037c06f144d 0xd145834a278a22 0x292e0e88a4a9607 0x2bb24fac51313e9)) (q (w 0x14545874aed868a 0x2c3e2888b1c960f 0x256239bc3470e6d 0x2c57f49598a2e) (w 0x1a6634c800495ff 0x1234dc69b0009 0x1a4c00246918d22 0x1634a80048d27))) (q (q (w 0x78234ac6c103c1 0x1b140f046c18d86 0x78636381e08d87 0xd42362c70506a1) (w 0x1ee434543518e12 0x1ace3d586b28d17 0x1d3a357c79d0d5d 0x1e8c38746c78f46)) (q (w 0x1b363d186cc8e0b 0x1b12348c7a50d21 0x1e5c34946c58f4a 0x1b063cb86c08d27) (w 0x12383c7970e0d 0x1ddc36140058eee 0xd463bb83508d87 0x1c2a34cc73f0d31)))) (q (q (q (w 0x1bcc37147098e7e 0x1a6e379869a8dc7 0x4a0ebc1d70025 0x77400941e783ce) (w 0x7360e6801283bb 0x4a0ecc1d90025 0x79400941db83b6 0x1bce426801283cb)) (q (w 0x4a385c85d0025 0x218c009470f904a 0x1d3e43780128e7f 0x4a3bbc86b0025) (w 0x21cc0094797900e 0x1e8e43380128f3b 0x7d2009c7c30025 0x3c0fa400b8016))) (q (q (w 0x4600881f4801f 0x14d20fac3490a6d 0xd2429c45358692 0x7d62a281f48a6f) (w 0x14da29ac5450a69 0x15342a045378a8a 0x150623d8af48a73 0x2cba3d2c553148d)) (q (w 0x14843c047ab8a42 0x1ee62a88afe8f03 0xa3a3e1c9fd12ed 0xe0c2344807841a) (w 0x180a412c0dd03b6 0x291412d81e90b36 0x3c00581da8b37 0x11a406e8620909b))))) (q (q (q (q (w 0x218e1f7860090bb 0x1bd2433c5dd157d 0x1dfc2fa486b92de 0x21be34c86e08eff) (w 0x2caa439c3bd09b5 0x1bb415f4a47876a 0x2bfe09d87aa95eb 0x189a56bc47915ad)) (q (w 0x64a58ec62108f6 0xf3a504c4071412 0x104c2068b2f80ae 0x180c12d8a4496bf) (w 0x97c2f34b618bfa 0xc5c34e4b638d06 0xda41b1870296cb 0x2d3e2208b4e96cf))) (q (q (w 0xcfa5b4c86b0681 0x35c2344b219642 0xd044a6865c81af 0x2dae2fe8571129b) (w 0x2b3a5b6c0eb0341 0x161c2f44acf84f2 0x17f42df8b2096df 0x17043bf4b218b0e)) (q (w 0x2dc61f286848eff 0x127a024c0490761 0xeac3534b738706 0x21ac19e46a78b82) (w 0x2dde18787ac96eb 0x17aa5bcc3270d05 0x2df62de8b7b84aa 0xd8c5764b7f8b6a)))) (q (q (q (w 0x1c243b14aed86d2 0x2e0e2e88b569703 0x2bda5c2c3c109b5 0x18ac2998963146a) (w 0x28d603a89a092c7 0x25fe2e485c712fd 0x191c5b1cb630cfd 0x2e2609a84da970f)) (q (w 0x2dfa5c5c6470cfd 0x1a842fb4b8d8782 0x13ac2634b8f8682 0xabc3424b918276) (w 0x2e56157864e9727 0x61c0c180cd01d1 0x2e66014849e972f 0x1a12574c3ab15d1))) (q (q (w 0x16d25cac67f172a 0x9242e74b9b87c6 0x2a7c22945cf8b4a 0x2a7e4e0852688a7) (w 0xd7a5cec2190b01 0x1a145cfc5030a0a 0x2e8e29886149743 0x14a2568c47f15a1)) (q (w 0x2b445ca4ba5837e 0x1dce3b985ca974f 0x2ea61bc85890ac9 0x2eae1cb83930bf9) (w 0x2eb6300839d0bfd 0x2d425d7c39f0bf9 0x5c2034bb18a76 0x16d21b4c3690926)))))))) (q (q (q (q (q (q (q (w 0xa8431b4bb38a76 0x116430f4bb58cba 0x2ed432b4bb78c82 0x2ee63218620976b) (w 0x2eee1ed83d70801 0x100402180170d35 0x31422a4401880a 0x1ca25dec48f0926)) (q (w 0x124c06284550802 0xf941e64401891e 0x1ca60a584d888ab 0x2e7632b8b9d0cb5) (w 0x13de383873d09ed 0x184430780cb08a1 0x174c1dd85b488a3 0x1cf6089849e8e0f))) (q (q (w 0x2dca5dfc3e70169 0x1a743b24bc1823a 0x2f1633c85fc9787 0x14a25e3c9bd0a51) (w 0xb2c2b64bc99386 0xb2e1bc858915ba 0x100a5e5c3c709b5 0xe5c2b34bcd874a)) (q (w 0xbfc3424bcf8ade 0x2cd659a852897a3 0x194a5e9c05d0481 0xf8c5ab4bd5855e) (w 0x6425ebc53b1766 0xe7c4db4bd98dce 0x38406f4bdb8736 0x136c06d846a97bb)))) (q (q (q (w 0x2f861cf8b6097bf 0x11a25f1c39512a5 0x123a5f2c3cb001a 0x11042474be786ce) (w 0x16d411b85ea97d3 0x16245b04beb8b7a 0xf3426d4bed86a6 0x2bc4235800d01b6)) (q (w 0x260453d833c97df 0x1a2c37f82e714f7 0x2fce255835e97e3 0xd7a5fac41f12ed) (w 0x2dea5fbc4ff09f6 0x2dee2da85bd07de 0x19d416786290cc9 0x1d0c37f89f7067a))) (q (q (w 0x2c8420b852b0e9a 0x2e042c14b218b0e 0x2fe633485a49703 0x19fa5fdc02f041d) (w 0xe945444bfd8bba 0x2a2626c84db0882 0x2fee2b38bfb0ac9 0x2ffe2e984390bf9)) (q (w 0x300622680f70929 0xd7a601c5d30b69 0x12841af4c058b22 0x16411e4c07894a) (w 0x30262da85bd0bb6 0x149a605c58d0ac9 0xe5459f4c0d89da 0x12b45f94c0f8aca))))) (q (q (q (q (w 0x3046078895897e7 0xd7a5efcbdf09a9 0x53c26c4c138bae 0xfe45fc8450982b) (w 0x19925fcc21706ce 0x2c2260bc64905d6 0xc843414b098776 0x2f4260dc6491833)) (q (w 0x183a56acad50bae 0x157a60ec7b30f16 0xcac3424c1f8ae2 0x9ca611c5d91843) (w 0x14c42db4c25849e 0x30a61d285ba984f 0x1edc5f3c44917cd 0x30ae23386268f6f))) (q (q (w 0x1812616c9f30f51 0xe6c5f64c2f84de 0x30c612f868297db 0x642619c5bf0d01) (w 0xf9426a4c3581de 0x13f43d44c3787de 0x118461b8c069873 0x30f61f4835e9877)) (q (w 0x30e25c4c4df1711 0x2ca61ccc071876 0x177c3404c3b80d6 0xd7c2ee87a8987f) (w 0x187a620c45b13e6 0x174c1af485d90ba 0x31161be85649887 0x311e20683951655)))) (q (q (q (w 0x2f7a624c4771311 0xedc1af4c4b876a 0x1c4c1a68370989b 0x11c060869b1606) (w 0x123c26284c7003e 0x95411e4c4f8922 0x314e155832c98a3 0x315642a87150765)) (q (w 0x183c30a829d0c71 0x121423d898898af 0x2e1e5c3835e98b3 0xd7a625c3591895) (w 0x136a5c5c9f31716 0x7c1b84c5b97ee 0x313a1b8c491091e 0x1542084c4f8892))) (q (q (w 0x317e1e285bd18bb 0x17445ed8ad1095d 0x312623f8c4898c3 0x1352601c3b71805) (w 0x256c2944c638812 0x31961da895492b7 0x1572633c3550a11 0x652634c57b03fa)) (q (w 0xe942084c6b81fe 0x31be22f835e98db 0x2ada638c027041d 0xe7c4c54c7387c6) (w 0x31de06c84d898eb 0x104263cc45b0c46 0x18f430f4c7b878a 0x137263fc45918fb)))))) (q (q (q (q (q (w 0x2512640c46702c2 0xf942fe4945876e 0x10bc2c389d31907 0x321e1db840c990b) (w 0x10bc52e4c89885e 0x10cc2c88b6094bb 0x10cc55d4c8b86be 0x2d0e1a98b429577)) (q (w 0x17445ed8ad106bd 0x323e4a3874c991b 0x180a5d2c1bf174a 0x2cbc2094c918446) (w 0x12ba597c37d13a6 0x12ba649c35306b2 0xf942cd4c95873e 0x325e153828e8b37))) (q (q (w 0x2afa641cc8316c1 0xf8c565459b8b36 0x25c64b8865c9597 0x1a0c312830309b1) (w 0x313a312c64108b6 0x14a43a0872b139a 0x1b7e36f827e989f 0x14b264cc7090f25)) (q (w 0x15c45b04c9b8e92 0x10441b083b50ab6 0x31241af4c9d8826 0x2d0264fc42f0866) (w 0x119c60a4b41841a 0x8341c0856c982b 0x328e23b846c9943 0x2c02652c21b0ad9)))) (q (q (q (w 0x1592653c0db01a6 0x1e6432b4c7598ea 0x2d4e5a9852c9953 0x2e52655c30f067d) (w 0x302a5cac3590bba 0x86c1074c0b86ea 0x32be1f5835e995b 0x32c62c782ef0cc9)) (q (w 0x179a659c3e50819 0x1d242fb4cb586b2 0x104a65bc42b0a1a 0x11242484cb986ee) (w 0x32f60a281a09977 0x290265fc449091d 0x2f6c5af4a4192de 0x1c32660c353072a))) (q (q (w 0x330e14e827f0dc6 0x19fa662c3ef0d01 0x190c3404cc79572 0x332e38f876c9993) (w 0x17f2666c6ed0581 0x19fa667c35f07de 0x33462ee85fd0cbe 0x1672669c4810ca1)) (q (w 0x25fa66ac39f044e 0x262a66bc6350c66 0x1b34119498b8a76 0x202266dc69519b3) (w 0x13942738891064e 0x337e0a2884499bb 0x1372591c4f51645 0x3386231849f0816))))) (q (q (q (q (w 0x16f2671c2e7111d 0x10c41e74ce58a76 0x134c20a4ce7882a 0x263a674cac306fe) (w 0x33ae561837f08ee 0xcf266fc14719bd 0x19d2676c2e10626 0xa86189833d0542)) (q (w 0x33be09e813f0d31 0x2832552c5031549 0x3c4224a0d8872 0x32b2678c8850022) (w 0x120463c4cad804e 0x2c0263ccb5f08fe 0x12e4257810908ca 0x31e61ac8c7899e7))) (q (q (w 0x2c6784cf399e6 0x120423b861e99e3 0x1a0a67bc53b19eb 0x10c5814cf9854e) (w 0x136c06d84d49607 0x35e23b80d699f7 0x273e29489cf0989 0x12ce2598355096d)) (q (w 0x33c225bcc991769 0x5340c04c99910a 0x2be267ec32719e3 0x89605a80b9044a) (w 0x2532071c0e319e1 0x25e42af494d8ae6 0x3340c349798cba 0x24442240cd8306)))) (q (q (q (w 0x14ec5be4af9812a 0xe7c1af4b7d9766 0x14ec67b8c0f19e3 0x21144d48c2a99ff) (w 0xa1431f86209a03 0x2d3e5a78af69a07 0x64a682c2570c01 0xd7a683c13b0a3a)) (q (w 0x290c51f4d0986ea 0x20fc4208a5109ea 0x8041604a3f836a 0x16fc2d2876f0dda) (w 0x3ac0128a3f174e 0x201450f837f1586 0x14cc41481551516 0x13441e183a50c0e))) (q (q (w 0xb7453a8a8d09a6 0x255453f8c07107e 0x28544d28a73076a 0x2bd23b7c517143a) (w 0x298456187a101d6 0x9e406c8629143e 0x1dbc41e86270c3e 0xf0c53a85550a7a)) (q (w 0x301c41f82dd09a6 0x29cc1da895514fe 0x145c50e8a15134a 0x197437286228edf) (w 0x263c29c85710902 0x2ad4012856f0ada 0x329c1be80eb143e 0xb743b788371602))))))) (q (q (q (q (q (q (w 0x301c4aa883f14fe 0x29d41da83c309a6 0x26945398a15143a 0x8b453646e58a2e) (w 0x10bc1f585b91076 0x1efc1af85390ae2 0x115c1cd856f0ada 0x2c9c013809508c2)) (q (w 0x105403a8053143e 0x287465389d306fa 0x145c4d28a73142a 0x28fe1cd8cae8edf) (w 0x2a02536cadb0b6a 0x20a413582010662 0x285c20a807515eb 0x29cc28b837f0ede))) (q (q (w 0x29dc4204ca7942a 0x1e143c68aaf0c1e 0x29de0dc88048f1b 0x29b45468a1b0f19) (w 0x20ec50b853f0d4a 0x10bc1f5876f194e 0xe6c55c835f09b6 0x115c41e8701082e)) (q (w 0xdfc561844108c2 0x26945398a15143a 0x127c55c8c628f1b 0xd7c22b8b2898c7) (w 0x2ca650e8a15134a 0x1b9450f811d1501 0xf0c55c84d901a6 0x115c5398c631652)))) (q (q (q (w 0x269450a8a1d06be 0x2ca65398431086a 0x329e26b80d3143d 0x20fc2998a5112f5) (w 0x342e26a89a492f7 0x2ca453980910821 0xdfc04a840e9a1b 0x344626e89a49a1f)) (q (w 0x3444689c1611051 0x345650a89a508c6 0x343c68a8d0d143d 0x34365948a73142a) (w 0xdfc68ac0950825 0x1cc0e482249a2f 0x166c3418abf04be 0x13440a78c070902))) (q (q (w 0xd7c2518a7506fa 0x28741da841306e6 0x28545948d17143e 0x29cc4d28d0d0786) (w 0x8964f984d880e7 0x1cc68cc3b5158d 0x287c231841306e6 0x34341e18b291a2e)) (q (w 0x28744d28a1514e6 0x188c0f5865280e7 0x15942b68539041e 0x29863cc8a609a37) (w 0x34c53a8be11a31 0x102c24f8a1d076a 0x345c50f846300e6 0x34341e18a151652))))) (q (q (q (q (w 0xc3268cca73134a 0x17f419b82410cfa 0x1364516839f04de 0x35408c8d19044a) (w 0x1cc205849f01a6 0x287468b8a1f08c6 0xf0c53a8b29142a 0x1ce53989a51a1a)) (q (w 0x255c2b681f704d5 0xd044a686f5106e 0x20ec594841300ea 0x2854603883f00e6) (w 0x26945398d0d076a 0x140440281b5143a 0x20fc37282dd09b2 0x34341da8a15180e))) (q (q (w 0x102e50e89a514e6 0x285408c811d143d 0x34642058a809a33 0x127c253839f14fe) (w 0xdcc4d28d0d0786 0x2a22205ca1514e6 0x20fa68ec7690f12 0x2a0268fc573180e)) (q (w 0x345c50f4d219a32 0x285420584631a47 0x29cc4d283c31652 0x1b94690440b9a1a) (w 0x26941e18a15093e 0x2a2c4144d2194e6 0x1364690837f143e 0x102c1af89f308ae)))) (q (q (q (w 0xf0c1da8a15143a 0x102e53989a51a1a 0x189c603897b1079 0x20124bdc46301b2) (w 0x137c5fb87670632 0x25ec56c8a1b09b2 0x14f450f835f08c6 0xdf41bf8373142e)) (q (w 0xe9450a8a1d06c2 0x29cc4d283c3076a 0x20ec20588410b82 0x343453a8a8d00e6) (w 0x258c313883c8ecf 0x127c60380d5107e 0x155429e8d2308c6 0xe945948a15143a))) (q (q (w 0x29cc4d283c3076a 0x20ec6868a75151a 0x1d9c205884100e6 0x33cc1cf8d1a92c7) (w 0x35463a853918f2 0x118c24f8c071a32 0x285450e8d17143e 0x285a63cc9a514e6)) (q (w 0x102c3b38c7912c6 0x29d41da83c300e6 0x26945398b291a1a 0x102e2158a3680e7) (w 0x301c3b3cbe10b35 0x29cc2068a1d142a 0x28545938ca692c7 0x136250bc9a514e6)))))) (q (q (q (q (q (w 0x258c55c8a171a42 0x2a0416e840b1076 0x1cc3df89a51a32 0x127c2aa8a8d1082) (w 0x255453f8c07107e 0x135a205ca1d142a 0x103420a8ab900a6 0x287420589638786)) (q (w 0x285a205c9a514e6 0xed420689631572 0x285450e849f0816 0x1042205c9a514e6) (w 0x28746858ab9013a 0x2854205837f00e6 0x2ae45594a1794e6 0x285c5398a1d1a22))) (q (q (w 0x26945398a171422 0xdcc1da8ab69423 0x102c4d28a11143a 0x166a50bca73142a) (w 0x13644bd883b180e 0x155429e8a8d142e 0xdcc1da840906c2 0x28441e18a1f143a)) (q (w 0x2854205837f134a 0x1e1c2f8440b94e6 0x20fc52885730c1e 0x1e1e219840c8be3) (w 0x156c3ae86a515e9 0x136c03a85e90ae2 0xd7c1dc8ab30822 0xdfc1b98a1f135e)))) (q (q (q (w 0x118c2aa8a1d06c2 0x102c2308a1b08ae 0x25ee5398a15134a 0x10341da8c8b0ecd) (w 0x297453989a5143a 0x15545398a1d12f6 0x28544d2840b08ae 0x25ee012878c8ecf)) (q (w 0x287c4d7c1631051 0x136c24c878d1423 0x287460383b507d2 0x28544d2846314e6) (w 0x29cc1da840c8f1b 0x28743c68c07134a 0x1cc3df842b0be2 0x20ec54688410b82))) (q (q (w 0x118441e8a1b0ece 0x102c2208a15134a 0x102e50a840b092e 0x287c1af83eb18bd) (w 0x285450e837f06e6 0x17c653a8a730b6a 0xfac5198abb06bd 0x16f412a85f115b6)) (q (w 0x118422b853f0b6a 0x29cc50a8a1d08c6 0x2b6a3b3ca75134a 0x28423c6c9891572) (w 0x13745938c6301a6 0x26945398a1514ea 0x344c50f4a11943a 0x2c9c26e8a111566))))) (q (q (q (q (w 0x28542058a750ece 0x102e2aa89a514e6 0x1d9e3c683731505 0x115c29f85f114d9) (w 0x29d43b3846308c2 0x26945398a15143a 0x1d9e18786808be3 0x25ec50f805304ed)) (q (w 0x29cc50e840d082a 0x284650a89a508c6 0x136a50bc5bf0be9 0x118c1bf8a1f135e) (w 0x28441b9840b13e6 0x28744d28a1514e6 0x28de1cd84129423 0x1bdc2528afd107d))) (q (q (w 0x255453f81bd1a3a 0xed426984cd06be 0x115c41e8a1b1422 0x29cc50a8a1d08c2) (w 0x2a344d280730f7e 0x17c62aa840b0be2 0x269426a86e509b1 0x104c0128a0e8dcb)) (q (w 0x283e1b9843315ba 0x1b9454083311051 0x287450789f31423 0x26940398a73142a) (w 0x2842507c5f10816 0x2a543a345f18be2 0x20140dc852f1a3e 0x17c426f84fd0a02)))) (q (q (q (w 0x2874507883b0856 0x1cc3df89a5142a 0x2c142b6440b8816 0x1b944f98ab9073e) (w 0x2c044b18d191502 0x20dc1be8073143a 0x269450a8a730816 0xd7c5d48c7480e7)) (q (w 0x29d41da8539180e 0x102c41b837d143a 0x285422b846114e6 0x1dbc13b452f934a) (w 0x285450e852f13a6 0x2694205883714e6 0x1de450b407380e6 0x9ac29c89570b72))) (q (q (w 0x333213bc83b188a 0x195c54087a105ba 0x294453f80eb1a32 0x301c4aa8b01107e) (w 0x15bc2b881f70a5e 0x287441e85390aca 0x2854205883706fa 0xf0c1da8a7500e6)) (q (w 0x2982297ca73134a 0xb0431189e10c52 0x15b450f81f701aa 0x263c16e839f004a) (w 0x29fc23f8a8106be 0x13640758d19107e 0x2c046908c0712aa 0xed41e1852f08c2))))))))) (q (q (q (q (q (q (q (q (w 0x20dc1be89a5143a 0x14be50a8a730816 0x2ae450f846309ad 0x274c4d28a1d004e) (w 0x29cc50a837d082a 0x102c41b852f0ede 0x25ec2318a1e8be3 0x17c42b785390f1a)) (q (w 0x29cc1be8415143a 0x102c41b876f155a 0x17c650a89a50a5e 0x115c1f78bf70a1d) (w 0x14e43c685b909b6 0x1cc50e8aef0ade 0x26943b78aad13a6 0x14bc20a85f100aa))) (q (q (w 0x102c41b8a1506fa 0xe7413b407394e6 0x136c1f4835f1576 0x105403a89d3082e) (w 0x1dbc50e8aad06fa 0x10542f88055134a 0x20dc50a837d0a5e 0x1cc0fb8a730816)) (q (w 0x1cc22b896280e7 0x102c41b837d0be2 0x26945398a15143a 0xf8421e40738a2e) (w 0x102e4f2834084ef 0x30f2297c0d503b5 0x17c626e84db08f2 0x189c30f82a9051d)))) (q (q (q (w 0x1dbe4dc84128dcb 0x189a3c6c4610c4d 0x258e230861f0552 0x189a4bdc2471491) (w 0x258e2308963051e 0x102a4d2cabd158d 0x884107440b85ae 0x22624f2c5650ade)) (q (w 0x2b0a507c0730666 0x14445074a1188ee 0x285604d8a38941f 0x9ac160807516d9) (w 0x286e56e89a4942f 0xcea50ec37913c9 0x31442da4a1f8dfe 0xe7c2b64a618b7a))) (q (q (w 0x29ce199889494db 0x15ba53ac51500e6 0x1ebc39f8a7f86fa 0x1d44ee81dd03ae) (w 0x1ebe039809b0132 0x1e720cfc19f00e5 0x7043d782d90952 0x26c4ee80970026)) (q (w 0x26442280730132 0xcd40398a750136 0x29d404d80990fce 0x33844fe49dd80e6) (w 0x2774540c1590666 0x67c0398a75141e 0x2a3619989fc93bb 0x1cc53a8a81141d))))) (q (q (q (q (w 0xb5c3d7419f833e 0x26c04c8335108a 0x67c00981bd00e6 0x26404b809b13ba) (w 0x22520cfc07314ea 0xccc28a884919d2 0x67c50781a102ba 0x1cc19989fd00e6)) (q (w 0x277654680728f5f 0x105420883930be1 0x2a361e1815d1503 0x46c54683331091) (w 0x57424e84dc951b 0x217c546449d8786 0xd7a24ec11b093a 0x12745394a8d86f2))) (q (q (w 0x283c03987af13ba 0x27f224ec19f0a2a 0x5640d08333022e 0x283c039819f093a) (w 0x12761be89e4833f 0x29223d7c3c10b79 0x1ca0fdc20303f6 0x14220ccc19f0332)) (q (w 0x27f6341868107de 0x29ce039819b033d 0x125c44e8a1b1131 0x66c1998199087e) (w 0x14442f68073033e 0xd0c1a48560887f 0x5c04686ab0d26 0xaf40e880410186)))) (q (q (q (w 0x804133826b0582 0x1bd44ab89e10eaa 0x10fc05083f70682 0x1cc0cf81a30312) (w 0x1f9c1e18a80887f 0x1fdc50d846319d6 0x319454046ab8fe6 0x1f9e51589088eab)) (q (w 0x1f9c3aa84a911e5 0xb3c16b82d90d56 0x67c039819b087e 0x1a5221fc5110332) (w 0xf0c42246ab8d9a 0x286c6758a8108c6 0x10fc442888114e6 0x1cc0cc83350a22))) (q (q (w 0x184e3c48612887f 0x2f3a3aac6a504cd 0x14e41af873f03ae 0x118c1e083b50786) (w 0x286c540846108ae 0x311447c47f799d6 0x1fda54ac54d0a9e 0x6640cf8a950336)) (q (w 0x2c020cdc43f00e6 0x2ac42098a731372 0x2a540cd8a9b06fa 0x1dbc580419b887e) (w 0x263a21fc37d1562 0x29223b7c477092e 0x286a3fbc3490a8a 0x240242fc85f0ede)))))) (q (q (q (q (q (w 0x10242a785510bfa 0x17fa4dcc49f1436 0x1544480843704e6 0x29260f681f10a9e) (w 0x2a6e1bf8ceb0826 0x2a024dcc9b909b9 0x217c1e184111492 0x29cc54d89b908c6)) (q (w 0x29d40cc819b141e 0x9c014856e8333 0x127c1bc89a48337 0x1cc0ce819890bf) (w 0x105c2fa4073833e 0x67620b8c6c8333 0x2a420cfc47908d5 0x1cc4ee49a586ee))) (q (q (w 0xd7c22d822480e7 0x27762c385669373 0x310a507c37514d9 0xcc44404a49945a) (w 0x29ce1ca838894db 0x217253ac5910bf9 0x1a0c2a884cd180e 0xc1417d85b70b7a)) (q (w 0x2a4631d861f0c42 0x26cc0f98cf10cc9 0x3745488a9b851e 0x2a4631d86210c3e) (w 0xa9c2dd8301051d 0x175c33f868107c6 0x16ec67a8a908b77 0x18ec310861f01ba)))) (q (q (q (w 0x88c30185ea8b77 0xe7c33282f703d2 0x15445f9835f131a 0xc1468185b70b7a) (w 0x187c06e85bb1536 0x16f2548ccf50c42 0xe1254dc5b707ca 0x1c62f89e5092e)) (q (w 0xa3c0f7823c9577 0x166455d80dd060a 0x7ac1a983eb0ba6 0x37454d8305051e) (w 0x16d41df823c9577 0x26cc0f786651576 0x2a4454d8305051e 0x2a46310861f01ba))) (q (q (w 0x2aee03e808b0f7d 0x2aec41680790f95 0x2bd61b38404958f 0x25b236bc6d704d9) (w 0x3fc2484b058116 0x2db627a85289653 0x100a5f0c5d50b6d 0xd6442e4c3d883e)) (q (w 0x2dec2da84db0bd6 0x1d3a621c05d00b2 0x3146482800f0016 0x2274007800b1091) (w 0x11e42364c638022 0x3c3874c65899e 0x20d400888350016 0x29161f58a4498f3))))) (q (q (q (q (w 0x196a653c5ff0c06 0xe04018495b92b6 0x33865e78384999b 0x159a674c53b0add) (w 0x11e42344cf38a76 0x2a7654e864e9a17 0x133c618cc310cfd 0x17642db4d0d8a82)) (q (w 0x193654e864c9a23 0x2a76210842b1199 0x208627284e71041 0x6f60de842b12b9) (w 0x17fa4aec4e71015 0x1d4c0fa4d138ba2 0x11945554d198d3a 0x204c27a88f49a37))) (q (q (w 0x18ec34048139042 0x34761b3887c9043 0x221a397c72f1975 0xe9c39b4d1f8a66) (w 0xfbc2f343a7875a 0x34862e088388bcf 0x179e34085e70d05 0x8b41d585b91071)) (q (w 0x348e03e82690806 0x1422692c25518f1 0x12145cf83e913e6 0x19941cf8b449a4f) (w 0x34a60a984da968b 0x10f2695c32b0d01 0xd9c10b4d2d86b2 0x24404a870e9a5f)))) (q (q (q (w 0x34ce20f852a9a63 0x28a269ac5730be5 0x16542b385650726 0x9bc1388c789a6f) (w 0x17445c98a7c9a73 0x1a0469386849727 0x34ee2c385fe9a4f 0x1a945018bcd1a45)) (q (w 0x704295874d0e82 0x20b40398417158e 0x137c21d87bf0866 0x25d25e6c5df0d0a) (w 0x20140dc8d2380e6 0x2f3441885010f7e 0x105c2ef868509be 0x95c5d641b98876))) (q (q (w 0x25da0dcc5df0372 0x34f620b8bcd80e6 0xcac40287bf036e 0x20d42ef81b91a4e) (w 0x34fe2738ae4836f 0x16c0b24d418376 0x17fc2b88b529a87 0x13e433f8629107e)) (q (w 0x6ec6a088311716 0x6dc21c807306be 0x349c1958257100a 0x177c41a84170372) (w 0x19241908680836f 0x12ec23f85088373 0x2e7c418880502d6 0x20d4301859113e6))))))) (q (q (q (q (q (q (w 0x2d4e0dc8c1b07de 0x1f8a6a0c8351571 0x19945f982cf174a 0x137c324883500e6) (w 0xfbc6a08b530bf2 0x32425a9cc1b0372 0x20d455c8ba58b26 0x32445e286649923)) (q (w 0x2f162c988351572 0x324616b81bf16d1 0x20d42ee8bf30fc6 0x21aa6a0c82700e6) (w 0x351619f886b80e6 0xc3c19388050376 0x2f141988d410d0a 0x1a025a9cb5318f2))) (q (q (w 0x2d4c4144bc58ba2 0x35061d584c896a7 0x13626a3c43b06bd 0xca43414d4982aa) (w 0x35366038b3a9a97 0x16b41f2862101ba 0x8a41cf859c9a9f 0x139441846638cc6)) (q (w 0x2f8e1cf8be29aa3 0x824147800d14c1 0x18fc58b8c791aa7 0x355629d861f0c4e) (w 0x37430d8c430e1d 0x2cc60398b309887 0x14ec54d8d550882 0xedc5d985db105e)))) (q (q (q (w 0x355e41a8cf706be 0x310e30f8c430c41 0x310c32f8d570acd 0x300c1db8bb30bae) (w 0x14ec41a8cf706be 0xdd41c0837d06c2 0x1c3c1db8c6e9887 0x310c12a82391766)) (q (w 0x310e1ba8381106a 0xf141af845f0e1d 0x20d462185bd1536 0x310e1ba83810a76) (w 0x355463c858f0acd 0x2a6c1db8bb30bb6 0x187c31e863f06be 0xe0429d88351886))) (q (q (w 0x1cb43384c4386ea 0x27240c2880509d6 0x20bc23380db1062 0x317c387472d8882) (w 0x194c157872c98df 0x119c068885d0c52 0x175c4208b5118de 0x16fc1f783f307d6)) (q (w 0x20d41ac83b71766 0xc3c0c2472d8a76 0x354c2b34c6f900a 0x95458b8c790b16) (w 0x14ec5d985bd16fa 0x7a42ce8bfa9aa7 0x1cb467b835e9aab 0xdf41c083751886))))) (q (q (q (q (w 0x8f2396c361106a 0x2b641af4c4380ba 0x355e29d88350776 0xd64412868516a1) (w 0xdec6ab8bd70796 0x20a418089a90616 0x16c4396853b106a 0x24234430180ba)) (q (w 0x1194387430b870a 0xeec18548258706 0x119c3874d5786be 0x355c1a9837b16ae) (w 0xc043138b1d104a 0x14ec41a85b100ba 0xf1c38743018e5a 0x9aa5f2cbe508ce))) (q (q (w 0x2aec2038d59938a 0xe945348051016e 0xf2c63b870e9ab7 0x19e463c821b1ab6) (w 0x189c5a882a90bb2 0x277c0fb8be50c3e 0xde41bd8399179e 0xd8441a83550726)) (q (w 0x2a6c2db872d105a 0xe1233cc53b0602 0x2406c80d510be 0x7a45f0859c90bf) (w 0x1c3c1c187b9167e 0x187c322864110be 0x16dc39683c708b6 0x2a6c33c835f163a)))) (q (q (q (w 0x217e29d88350602 0x19c433984eb18dd 0x18a4244896f0f4e 0x11645db861f1082) (w 0x1c028805b070a 0x217c41883cb0a36 0x16fc33c835f15ae 0x20d418085b71536)) (q (w 0xc06396882d0a76 0x2edc30f86451aa5 0x14ec1ac8b1d08b2 0x175c24b8b508913) (w 0x1c1c2848906be 0xc045d9872d106a 0x304c5a846798a76 0x20d41c188250912))) (q (q (w 0x12261808bb30a76 0xd7c18585d716a1 0x19e42448cf70a76 0xc045d9872d106a) (w 0x191432087b88cf3 0x1ee61ac845b0c3e 0x2dc3df84231551 0x16745a882270882)) (q (w 0xfcc1f585d71076 0x8c3dc835f0e0e 0x2cfc1c285710336 0xd8441a882f13be) (w 0x9542df872d105a 0x14ec18085bd1766 0x16424447b98cf2 0x16f433c87b9155a)))))) (q (q (q (q (q (w 0x20ea180c53b0602 0x2aec20284230c06 0xc02211c0b70f7e 0x163c6924301872a) (w 0x355c59f8a9b1766 0x20d4412839506be 0x18fc31e872d0a76 0x2c5c11e44898602)) (q (w 0x31e42c78567005e 0x1c3a33cc3010a76 0x159c5fd802f0516 0x2a6c33c81e90cbe) (w 0x18fc31e883506be 0xe5429d86270602 0xa0c54844898912 0x33dc6ab46798c42))) (q (q (w 0x1ee629d861f14c2 0xdec3dc82891521 0x188441280dd0e1e 0x14ec41a84890c3e) (w 0x28021bdc3010e5a 0x2cdc63c85d9136a 0x18ec2dd86210506 0x353c30f44898a76)) (q (w 0x16dc2de83c7106a 0x14ec180837b0472 0x1ee431e8ac88f73 0x2cdc63c82391536) (w 0xc041bd88350506 0x2a6c56447b98a76 0x18f431f828f162e 0x34003853b106a)))) (q (q (q (w 0x2a443dc830106f6 0x1ee6180853b0f72 0x87c21189c504cd 0x13c63c8a330436) (w 0x7dc416822d04aa 0xd7c1bc8be48847 0x1cb441a85bd1536 0x2c74313837b000e)) (q (w 0x108a412c53b0f72 0x29a4396836100e6 0x163c2b3805d1766 0xdec412823918f2) (w 0x1ee4310863f0912 0x86c524853b0602 0x2ecc63c858f0ace 0x18fc412805d0472))) (q (q (w 0xdec3dc8621163a 0xc0629d88350602 0xdee2e9858906bd 0xdec2ce835316f9) (w 0x2c7431f84238c86 0x279463c82830c42 0x1c02e82391766 0x14ec2b78221106a)) (q (w 0x8f2396c30112a6 0xa1411e47b99a06 0x191421148258c42 0x16c463c87b9104a) (w 0x15bc110883504aa 0x1cb418089530a76 0x1916198823c8847 0xb6432c87550f41))))) (q (q (q (q (w 0x7dc4a9857110bf 0x209c41f8629045a 0x7bc3dc88250c8a 0x14ec180856f0e5a) (w 0x1ee6403870e8c8b 0x197c329480781ba 0x1cb44038621163a 0x191463c8667046e)) (q (w 0x254c29d856f0442 0xa2c4f248078602 0x1ee62b787b90012 0x1cec26284df0d09) (w 0x108c5d983a512d2 0x11944e4844104a2 0x119c41888071082 0x8dc39687b90c4e))) (q (q (w 0x15bc110864518f2 0x108e18089530a76 0x1c3c106885f104d 0x210431d883f0846) (w 0x18843138629100e 0x191463c82370f72 0x7dc2b8822d0e5a 0x254c29d856f0442)) (q (w 0x174463a44238602 0x16dc18088350912 0x28ea244c53b0846 0x29a41e280b7158e) (w 0x7dc4a985710f72 0x16fc2de83010ade 0x191629d84230b6e 0x8cc16982db0d55)))) (q (q (q (w 0x99c13582bd0082 0x17cc3c286a50dda 0x9e43228289104e 0xe741d186530c42) (w 0x208c41f859d06aa 0x7dc2b8859f1066 0xc044a9856f0442 0x9140f7883b0b7e)) (q (w 0x2a6c2f5826104b6 0x14ec21185b70912 0xd7c31e8a908913 0x2a6c18089530b1a) (w 0x191641a853b0846 0x2c7432282891051 0x20d4244858d06be 0x108c54d830112a6))) (q (q (w 0x33dc1bd42898a76 0xc044a988350512 0xa2629d84230b6e 0x1ed2180c3c10821) (w 0x16721bdc5331306 0x37414a439d873a 0x20ba211c2a90c36 0xa2441e4489822a)) (q (w 0x19942408a488513 0x164c6534645994e 0x6960d28c348e5b 0x1e161ab835d0961) (w 0x151c1a183631701 0x1ee619a882886c7 0x7043df48078662 0x107c43e48258366)))))))) (q (q (q (q (q (q (q (w 0xfac2dc485f9116 0x22c43e498387c2 0x277e325835e9393 0x349c34183eb1581) (w 0x211251dc39b1572 0x12c2524c1050216 0x35a554c35306b2 0x36c63240d78932)) (q (w 0x2b0604b8d309577 0x2d52086c10d1491 0xc7c0714a498c82 0x2136008884c81c7) (w 0x2ca258bc43314e9 0x146465d4b298a42 0x2e0628e8b9096ab 0x2f9a289c5131819))) (q (q (w 0x14846004b918a36 0x2f9e1cd8cc097cb 0x25a2600c52118d5 0x7543fb4c0d8a2e) (w 0x2d465118b508fef 0x3152229c34708a5 0x146c3db4c35868a 0x2d165158b448f6f)) (q (w 0x1cb262ac1bb1281 0xd9c1b1472d83d2 0x31960f98bf286c7 0x291a1b4c51f06d1) (w 0x15244bf4a4786a6 0x189627c862492ff 0x7ea635c54919ad 0x144462741fb839e)))) (q (q (q (w 0x146628c8cbe989f 0x34ca61ec5151879 0x14545924c6f8a2a 0x2ba628d8ae8964b) (w 0xf3a56ac4fd15a9 0x318a268c05b09a2 0x194c3104c63913a 0x945cc4653963a)) (q (w 0x1c00481649733 0x31de26f84d882cb 0x2cf64a9853b1679 0x157265dc5731115) (w 0xf045404cbf8a66 0x335e1b3855e9983 0x34962a785510bfd 0x34c64698367122d))) (q (q (w 0x34ce2b38bcf0b39 0x353e48b85731255 0x21ce4dc89f310e5 0x310e2db8c430b69) (w 0x26925e1cbc30b05 0xabc3324d538136 0x16dc54d85ea9aaf 0x243c2b9891c9ab7)) (q (w 0xcb619686829abb 0x2c00780110f39 0x33842b74d5f9212 0x1c1e2868e99c3) (w 0x238431588e49ac3 0x35961d585aa9ac7 0x1f8a01dc3a30075 0x112430744898912))))) (q (q (q (q (w 0x177c3268c3e9acf 0x3c00881dc9ad3 0x75a6b5c54d0016 0x1b0c3774d6d8022) (w 0x35be315888e8ddf 0x187a6b8c5730cb1 0x55426d4d7388c2 0x2ec01b8c789aeb)) (q (w 0x1d2e1e3874a9aef 0x1dee553877b155d 0x1a0a6bcc64d0d01 0x2ada55dc5411576) (w 0x193a6bdc49f072a 0x32d62f38d79196a 0x31da6bec3a509b9 0x2c6452f4c778882))) (q (q (w 0x14a44de8a5e9633 0x297e1b3882c937b 0x35aa200c3670801 0x2ab2177c2eb05de) (w 0x1e8a6bfc05900ba 0x23f4008800f0016 0x4400581d88f47 0x3c005885091fb)) (q (w 0x21f2428c8c70022 0x2fea463c8c90402 0x18ec3324d818b0e 0x3fc07787f09b07) (w 0x361e0398ae49b0b 0x61c0c0804d00e1 0x20a40788896809b 0x3c443f40718fd6)))) (q (q (q (w 0x1fe26c2cd850fd2 0x1cfa6c4c20101de 0x23e400780110016 0x31460088c5091f3) (w 0x271613489c50805 0x24523aac7550d15 0x180a6c5c88f0402 0x118450d4d8d886e)) (q (w 0x2ab41cf8c729b1f 0x259a6c8c46109b2 0x28224b3cc6f0116 0x22c2034a098a46) (w 0x3fc1604d9386ce 0x99c020897a9b2b 0x18a45674d9784d6 0x1d5c32c89ab0aba))) (q (q (w 0x2ee2567c94b0d3e 0x8dc6884285850a 0x366611682669a23 0xcf616b81ab0679) (w 0x2e026cdc08b1449 0x1e44a446b78d6e 0x367e006828e9b3b 0x2e26d0c2d916d1)) (q (w 0x60a6d1c26104b6 0x1e44174da589be 0x36a637689aa9b4f 0x1c222e5c7750b95) (w 0xc4c5b2477589da 0x114e319845296cb 0x1c326d5c0410465 0x356a6d6c4f109da)))))) (q (q (q (q (q (w 0x36ac1354daf845a 0x13c43ba4dab84ce 0x18ac31a8d1889e3 0xb6c169869c8eeb) (w 0x34660a689be85a7 0x183a5c2c1551709 0xc8435e4db18882 0x1d42094db3864a)) (q (w 0x36de2338a8a9b6b 0x31b26dcc0951471 0x1dac2d34c6d80ea 0x36f6272852a9b77) (w 0x1c026dfc3c119f5 0xf043804dc1882e 0x2441e184109b87 0x371e2c386649b8b))) (q (q (w 0x329a360c6c10ee5 0x16e23b9cd3b04aa 0x37262e98ca7876e 0x372e2e983bb0b71) (w 0x373616b8bf30fe1 0x373e3138b1d08d1 0x1a326dec42b1b79 0x162c6894dd181f6)) (q (w 0x374e1f78bf29a27 0x18e26eacbad13e5 0x120c0c3447388e6 0x375e24086828c73) (w 0x307a6ecc63b0d05 0xe3c2c24ddb86c2 0x2fca2c2c55d0ac2 0x10e45ad4ddd928a)))) (q (q (q (w 0x1c1c67f4ddf8ba6 0xfbc1af4cff8a76 0x29326f0c601145a 0x7e415e4a4d9296) (w 0x63c1614de385b6 0x3d46e84de584da 0x1cc50f868a9ba3 0x379e3238a5c943f)) (q (w 0x11ce30884730c29 0x1a7436387950a6a 0x14ec2dd47958d2a 0x37ae5778a929bd3) (w 0x37b6042807f0d31 0x1a0a6f7c0dd051d 0xe442c14df18c82 0x160e12585f50be6))) (q (q (w 0xd7a6f9c5d10c01 0x36144174df597c6 0x378623f8de09bef 0x16f453480591501) (w 0x93c12d85b89bf3 0x180c2f08c049bf7 0x10e46a345e18c02 0x1af22f0c5e1180b)) (q (w 0x2e26a3c27104de 0x14cc30a4dfd80d6 0x37641cf8b9e9bff 0x1cc5bb4e019b06) (w 0x38161418bb89c07 0x180a703c43b1525 0x103a704c5890876 0xe6c6934e0b874a))))) (q (q (q (q (w 0x383e1ca856c9c1b 0x2e82708c6490bcd 0x1da42d54ba19c0e 0x1612709c5330f62) (w 0x16a270ac69d0eca 0x302c5c34c6d98da 0x191632285fe9c2f 0xa0270cc2d91011)) (q (w 0x1394479486f90de 0xd842b64e1b9256 0x387e2c58d8c9c3b 0x50e34986b10285) (w 0x38861a183470929 0x21be0e980c710dd 0xc72711c361081d 0x13c0c246ef8dde))) (q (q (w 0x19d62728674830b 0x298a2edc5db0b71 0x21c0a14e2586ce 0x95c69d40878102) (w 0x8dc2ed4e2784be 0x1f2c20f87d88bb7 0x2146774a9d953a 0x11fc1cf84b09c53)) (q (w 0x9c43014e2b8cca 0x209a716c4370b26 0x338c3f449c99392 0x7dc70e4ce394b2) (w 0x38be42b81429c3b 0x122c6c280f30fc5 0x38ce04581949c63 0x217247ec00f11f9)))) (q (q (q (w 0x175c653485d8c76 0x313662685b4994f 0x8044f84c139826 0x38d610d8bfa93e3) (w 0x124271bc3610a31 0x2b944b58731097e 0xd9c1bd44bf92d2 0x24146284e398402)) (q (w 0x1b4e03e86d298a3 0x38ee3ee82d90f89 0x115271ec2d916e9 0x344a22ac05d0b62) (w 0x1d2463745b184e2 0xeac5134749965a 0x1f7c27287ce9c7f 0x390e1f4843c9c83))) (q (q (w 0x1c326a8cd511081 0x20fa722c4f309de 0x1a3271ec8271c7a 0xfec26484c50192) (w 0x2bd21fdc0890106 0x195a6acc2011ab2 0x2202723c54b0a8e 0x3652724c8d501fe)) (q (w 0x9bc6fe49e393c6 0x10c403680b49bfb 0x278c1a04e4b97e6 0xf5426449e38366) (w 0x138c3d88975140e 0x2541068ccc9c9b 0x3462666c0330222 0x1ac0c14d1982a2))))))) (q (q (q (q (q (q (w 0x39465b28dac9c9f 0x394e003800902d1 0x393a72acb0f1121 0x39c0bf4e4f8656) (w 0x3940994e5789f6 0x39419481809cb3 0x387e1388e1e9cb7 0x397613885951b19)) (q (w 0x50272fc0610169 0x1ef20a0c6930d62 0x149a358c1bb0382 0x80466b4e618836) (w 0x398e16c865c99af 0x399646585c11199 0x1af2733cab902fd 0x386440f4e69863e))) (q (q (w 0x21f416c88d09c33 0x326416c8d5e9cd7 0xbd42c786649cdb 0xcac1948c629cdf) (w 0x39ce07381869ce3 0x25da73ac5d316b5 0x443bb4e778836 0x397a73cc00f0016)) (q (w 0x9740bf4e7b8072 0x96c0594e7d865e 0x3a0603a840e9cff 0x2ed2741c4450e05) (w 0x297473a4e858af2 0x132a73ac4ab17e6 0x23f21d7c13f075e 0x32fa743c227049e)))) (q (q (q (w 0x1b9c6834e898402 0x6c43de46e789ce 0x83c69947bd8352 0x3a364268dce9d17) (w 0x1ef63de8a770f7d 0x29de44a808b1051 0x266611685bf1331 0x1f8a747c1bf0ff9)) (q (w 0x12fa748c1b3037e 0x35ac74644bf81e2 0x240473c4e8d8022 0x3a4e1b389109cf3) (w 0x3a5640784f511a5 0x1f3e461807d0f9d 0x298274bce6511a5 0x21344ff4e998782))) (q (q (w 0x33d42cb84b09d37 0x11d425b45979b06 0x3a7e2e88c429d3b 0x136c26e861d16f5) (w 0x3a8e67a8b509d43 0x3902752c3e300bd 0xd6425c4ea780f2 0x46408e81dc9d53)) (q (w 0xdf454a8c748233 0x1140c94eab8aaa 0x1a2c35186a504da 0x1592756c07f12d2) (w 0x8ec2de4eaf8a9e 0x3c0058d6c9d63 0x3ace2b889709adb 0x3ad624f83950971))))) (q (q (q (q (w 0x263a5a2c63b1689 0x257444c4eb786fa 0x2d2e1b08b4a92bb 0x274c30083e516bd) (w 0x109c74e4eb986fa 0x2b944c28799084a 0x3a762b9896f12ee 0x3aee405813b1131)) (q (w 0x2c6a544c5331511 0x89c2b34ebd8b82 0x7642de4ebf8412 0xeec5bd8bde9d83) (w 0x18ac4c24ec386b2 0x5745118d8e9d8b 0xf8c2684a2388c2 0xee115803a89a3))) (q (q (w 0x38c26c8c54f1b21 0xc9c7384e31856a 0x2bd628f8af49ce3 0x364a1d7c51d075d) (w 0x148c6cd451d8a3e 0x2c4e28a8b129b27 0x2f0a6cdc5111b79 0x7bc6b44bc38a8e)) (q (w 0x1dd60ea87749ad3 0x27b2360c5490d81 0x22bc71745218a42 0x36760d78d9c93db) (w 0x259a28bc51717b1 0x77c2c149678a2a 0x160e0f885e083bf 0x1cba291c5231609)))) (q (q (q (w 0x147c71c45e18a22 0x1b9e28886e68e5f 0xfea322cd250c89 0xc0464e43fb8a36) (w 0x12de72384b6960b 0x3982288c5111a7d 0x146c6a045158a2a 0x1dd62a587748a37)) (q (w 0x160a5eccd251bc1 0x6ec591458384de 0x1b9e0d486e69647 0x100264ec7071d85) (w 0x6a428844018a3e 0x34b61aa8d2c8a3f 0xd0c45d85191159 0x35066518b989a7f))) (q (q (w 0x277a6dec25511f9 0x7cc4f98683172a 0x38be12782409bc3 0x22b252fca5f106d) (w 0x1436f4e219c42 0x22a44a0880a8dbf 0x398674e89169c73 0x1352761c71306dd)) (q (w 0x1e46834ec788c2 0x3b2644c880b0f8e 0x34d2765cad716a1 0x1d45334c339866) (w 0x3b2676488289d9b 0x2292767c1b10a19 0x22a4451889f1d8a 0x3b460ec8d5a9d8b)))))) (q (q (q (q (q (w 0x3982769c1bf0fd5 0x2d943d64e61917e 0x3b1276acae51b5a 0xb3c1664ec58662) (w 0x13945e386749daf 0x19bc69a889e8ceb 0x1de43cc8e471cc2 0x181c4b787ad15ca)) (q (w 0x17dc2138c6a978f 0x24c449989851a6a 0x1d5c4b787790ae6 0xcd441b49318f66) (w 0x24c419a88409267 0x6cc4998a4105ca 0x24c61988ec5178e 0x228a499c15318b5))) (q (q (w 0x1a1a498c3311262 0x137c1878d350b7e 0x2b943d687790c52 0x23aa343c96f130a) (w 0x2f1e41b88170a3e 0x31ae1b989d506bd 0x5260ab81490f2d 0x136c22084df1669)) (q (w 0x326c2fb415789ba 0x326e0488c7a966b 0x24c41988687113d 0x24c620f89928d0f) (w 0x398607081c70265 0xcc434381b30f71 0x1ee624888968d0f 0x1a1e34383311145)))) (q (q (q (w 0x1226075896b0911 0x5f222cc4590c45 0x6cc4024ec5838e 0x6cc4164ed98376) (w 0x3b7628084d89db7 0x1c3a76fc1b3106d 0x3b640a68ee18366 0x3b9601c80b49dc7)) (q (w 0x3b9e3438331114d 0x1852615c28b1855 0x1c3434d81d303aa 0x146407e80f706ca) (w 0x3172774c44916aa 0x11246ff4c5d80ba 0xb942bc8ed49bff 0x252c3158ae30cae))) (q (q (w 0x3ba44164ed58f66 0x2d7c44f8ee99722 0x2e54452851906c2 0x138c20b88a9066a) (w 0x34fc72384df09c2 0x225c5878ae512ee 0x252c4b48731007a 0x3b9c19887b30f16)) (q (w 0x3bb658788a89dd7 0x1bd408a8afd0fd5 0x25543f54eef92de 0x1bd45ca8afd13ce) (w 0x3bb457284df12de 0x3bae1988eeb1dce 0x2074778cc231d3d 0x3bc45e34ef39252))))) (q (q (q (q (w 0x3bcc28c8ee91a62 0x34fc723833518be 0x138427384e3082e 0x1cc44a5878b09be) (w 0x1ecc5878ae512ee 0x225c29f803d12d2 0x2aae6518aaa978f 0x25dc20b8c5f1dde)) (q (w 0x3bac5e3853f001a 0x227a5e3cee70662 0xe34423873706da 0x34fe44b84930922) (w 0x1a343c78e8510a9 0x211c40380fd01ee 0x2c3c3c7ce471126 0x138c27087b31296))) (q (q (w 0x34fe69f889f15ca 0x2b944bb8e4709c6 0x25a43d987311296 0x3a16303803d112e) (w 0x129c433c86706bd 0x22744548afd0fd6 0x2c3c4bb84171dd3 0x33d44b786f51dce)) (q (w 0x2f1c742853d1dd7 0x16540074bc78662 0x2e4c4db8c23157e 0x137c4ae84170ba2) (w 0x2c3c57289771152 0xcc45e38ee7113a 0x29f439a89b68b2b 0x25dc4a584df082e)))) (q (q (q (w 0x330a39ac7b315ca 0x146430a8c1d071a 0x1e2c4b487310892 0x128c7744bc78f66) (w 0x2f1c57e88970fd6 0x2c3c27084e3082e 0x1bd415a85290a5a 0x224c44d896f0e82)) (q (w 0x227c4508533017e 0x2f1e7738849114a 0x2f1a611c2cf0681 0x1e3a5e3c3310b2a) (w 0x225c4038491075e 0xa2c313844108ca 0x14f444f88491142 0x2c3c27084e30c0e))) (q (q (w 0x1d045e385950a52 0x1cec398896f0f32 0x35a21d7c33112d2 0x165674f8a7104a2) (w 0x194a39ac7351dd9 0x7640f381db14e2 0x1cd4773478f83ba 0x2afa1d7c3af0662)) (q (w 0x10341a9835b07ca 0x1bd453d473596be 0xebc44c4a7b92de 0x94474f43af8662) (w 0x3b543a74cc394e2 0x1c2c39f81cd0de6 0x19f633e8dd4839b 0x11ac1aa835d0b35)))))))))) (q (q (q (q (q (w 0x33c22cdc977082e 0x115c5b0870b8a9e 0xebc00683bd0b36 0x166e4bb84171dce) (w 0x1cfe52b81d31da9 0xd0c44f88a51152 0x25a43988897091e 0x1e6472387b30f16)) (q (w 0x7344e54cf192de 0x166c6788463039b 0x137c26c84db0882 0x166e1d7833115ca) (w 0x227c1b3873f119d 0xf042478d310686 0x391c26c84db0882 0x1e64398878b09be))) (q (q (w 0x25bc4b487b315ca 0xf1c0e6473f912e 0x2c5426c84db08c6 0xebc198859b0e7e) (w 0x1ffc54487fa839b 0x4543dc459b8ff2 0x28a4108411581d6 0x1ee61548cf88e7f)) (q (w 0x1cfc16680dd052a 0xb3c173859b022a 0x105c26c8a7b0882 0xebc572897709be) (w 0x1ecc3c589690e62 0x14fc2ca87b10ed2 0x4561988ee7039a 0x73644b8367113d)))) (q (q (q (w 0x73444a83c31091 0x225c4b48731091e 0x110423384610662 0xebc08a84d909b6) (w 0x2ddc3414115962a 0x2a2652e840c8b37 0x23ac4788ed511e9 0x1e647768e47115e)) (q (w 0x2dde198884712de 0x272c18c84f51631 0x5840b187970e9e 0x54c71c49cb82aa) (w 0x21240a78e3899e3 0x4545bb89cb19e2 0x2dde39f82cc9397 0x2f1c44c4cf9859e))) (q (q (w 0x272c29f85950662 0x166a5e3c3311dce 0x212402d84d5151e 0x2f1c08a8ae509be) (w 0x29ea2cdc3311396 0x105c06980d919f2 0x166c572897709be 0x166e4e58ee7022a)) (q (w 0x2a3e02d80530d1d 0x29ec57e84891dad 0x2acc19a81db03ae 0x25bc37a848b026a) (w 0x12265f884889a63 0xb3c1878abb0599 0x122439f8a7b0f5a 0x34c4578848b026a))))) (q (q (q (q (w 0x1a0a244cb95066a 0x3ad4166848118a6 0x2e9c4aa873f0bbe 0x36406980db029e) (w 0x105c5ca89e70912 0x454572897709be 0x272c5e3859b0662 0x272c19885951dce)) (q (w 0x34fa244cee70a7e 0x39343038849007a 0x22644bb89e9026a 0x225c3d9894b1c8e) (w 0x36406d86268b37 0x45429e859b0f5b 0x22622cdc3310912 0x166c24483311dd6))) (q (q (w 0x33c4424459b8a7a 0x1504686832c9397 0x3ac53d82cf059a 0x54c26a84410922) (w 0x137c39f884900b6 0x25dc57289e9082e 0x272c29e8e050f66 0x12242cd8331112e)) (q (w 0x1352196cee7022a 0x1e340ed805b162a 0x166c3d6832d08c2 0xcb608a84890a7a) (w 0x33e22a0ceed1131 0x166e4bb8981082e 0x3a5426a81cd17d1 0x1ecc57289e909be)))) (q (q (q (w 0x188a0e6cd61112e 0x143c6bd84850592 0x174c0e6846109aa 0x29942dc854d0ba2) (w 0x16c029805902a6 0x3b9c08a83310f1e 0x7361d78489065a 0x36c31186290b35)) (q (w 0x3b9c0e680d901a6 0x1eea08ac489022a 0x20b20e6c1c1037e 0x20a2196c8390a36) (w 0x122619883af8366 0x52208ac115066a 0x3b8a0a4c15b0376 0xebc0adced902a2))) (w 0xb37 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(29,128103306305670),(36,12175256455500821782571),(38,544755279439118145865691332752),(55,9334975834338937225364),(56,963872585443115031),(57,95),(67,1825612478803387970104063732891663),(102,8117414157133615882380),(107,14631461015),(113,8117409665079062012051),(134,716156463526002742),(138,9150620989088540336222),(140,1022435325195247754),(160,163418362162067680691423887366),(161,222849155601896803509655912454),(164,842260551895662625),(171,66196141802112751474311190),(173,842260002139848737),(178,837756402579759239),(194,66497856824778177679360139),(204,202324166189164),(205,127008760782983),(206,113808983597131),(207,1089992620221554834),(210,86441664338046867269173273),(219,9335137983717805637662),(220,1139547610761617589),(222,36574175471425633317494801),(230,10201727009),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194621209362531),(253,255045873673483131460744527882),(258,10847144912192706764806),(263,100066833784966),(264,126455112851590),(267,7302553858654636807934968194465862),(274,9335079442422691332250),(281,1342130966025822218),(286,102266125508746),(287,128655344107691),(288,128654404575370),(289,128655344099466),(314,16107577488),(315,941365585442832528),(319,1378131176279400466),(320,1378164161628233746),(322,1139544311555645621),(324,1058472916629209118),(327,837769598330101906),(328,1089973376620331187),(329,1089971177462849682),(330,1089973376486105234),(336,14020966716625668972576),(357,8892371093253520957623),(361,123617129618052973334986786),(374,55314591967526261657600136),(375,1121521114201645228),(384,1058466322915647630),(389,65894353330339971014918343),(406,856725236946700783730016108570),(414,1441184869798633497),(424,14794739153262386675778),(433,297137346941367964621597106216),(436,12619077196526933065735),(439,12027664488512367419398),(440,846849518089057877544720253000),(445,4243233078744483151910),(462,1117024664621293736),(467,2028466291749516073564784185065478),(471,12483543073),(472,12175256455500821782538),(473,12175328513094859710474),(509,7890714018136336801458602056630287),(512,465561775529117575924014466722377843097634),(517,247718872373993494),(529,134704335896755),(543,8523422700980246069390),(552,916177787583101432530488442964),(553,20771641895413779634617454136857788434),(554,130305953980587),(556,1099011914171326642),(569,921139219441970303187357696050),(580,12282216481),(590,8523413693780991590534),(601,16644751512),(603,7626493056676983223124225614741570),(607,3468397761254389964825),(616,128657693171867),(632,14942425704639981224002),(635,2515266406971510306941989988876316),(645,138553297944732),(646,1585329197549879313),(648,6107168797),(649,1585335794150318160),(650,193520221151305),(651,3394561215127013769238),(652,1540294300586926150),(653,12765628834750780792858),(654,12322888959833657655327),(655,6107160605),(656,3210048751038095417370),(657,43432857034774),(663,98416425255046),(666,194620672491619),(667,194621209395299),(668,16242262243),(670,15705358563),(671,16242229475),(672,138553096355872),(704,13282160193960348811304),(705,1121528812594897041),(706,891425031574052344718489354278),(714,76473708765689471985008826),(715,626472924476808980763803721880),(716,1080992019110232232),(717,86871821565985),(718,1117024664621220008),(728,9335137998015349203089),(733,9335174031210683580598),(741,14905473674646081077292),(742,2515288693821595256373964144181282),(743,7383693401798483610300883088785451),(749,1058458625931436205),(752,4243165518152532754454),(754,1135039063399415980),(755,9335151511563211866284),(756,76171219020335037466517712),(757,1135039063399170220),(760,8412701700842472407194),(777,1878064824006098994),(786,9335147000265996673211),(790,1693419988063002680),(795,13724936101522781667380),(796,8117526762517664342156),(802,76171514199765411257778348),(806,9150688575525389566132),(807,1117027414004367540),(808,1135041812513849524),(809,9298276039463032750258),(817,16108036281),(826,4612208487667316785184),(828,9187577560622870315189),(830,76473450448211049077776560),(835,1080990366688026718),(837,3539038),(838,14351864145614343323654),(839,8486466158039661658246),(840,14499438098204019736582),(841,14647012050793696149510),(842,14315123789751604543522),(843,282280554021248159845097685010),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,3023169),(849,3514655),(850,3547439),(851,2535581007247571375893920432644156),(853,11031603344631304355874),(855,3449113),(856,10470162465),(857,3416349),(858,3383583),(859,10588994098295986184221),(862,963869287847886934),(863,3547423),(864,277331515939561726010775109666),(865,14794739135668052885538),(866,14499591248083033849922),(867,3187043),(868,16309330098),(870,3186987),(873,355817358729936913),(875,51679865389070),(877,1117010367546572857),(878,3186995),(879,163424407602926079720237907974),(881,3350835),(882,8966135548799832473746),(883,409871548636438542),(885,1292563332980850710),(886,3547447),(887,307039355139001662269479469084),(889,80273610948675),(895,3547457),(896,114363102478471),(897,2028448957264014187361744988487686),(898,3187015),(899,1085496717980950733),(900,14942313105852063088706),(901,15638102220),(902,15052993570294320398402),(903,711649014735487006),(906,3187019),(909,3023183),(910,3481935),(911,3514703),(914,3187027),(916,990912328638914717),(917,3383639),(918,9298280541963685331113),(919,4243233078744013463607),(920,3514711),(922,614091105900292572028834799814),(923,2028466291749516060052333485178886),(925,3514715),(926,968389381894381703),(932,508966137695428640),(933,1058466323049701515),(935,1089951383434608754),(938,6308577318),(939,3449191),(940,3481959),(947,139104597409853),(948,3416427),(949,3481963),(951,1026938926702125198),(953,623997044324487282614945054891),(954,37783396502000237560561704),(955,1080944184179867760),(957,4612194984015327526972),(959,563012083009699920),(960,47833453879327),(961,1099011914909311159),(962,15369683096),(963,1085481323207401670),(964,3416435),(965,3449203),(966,1094498968963571890),(967,74962367019223544285446278),(970,4125806661722910743014263376384913609589063714),(971,702641815480746012),(973,231455318769720),(974,1116972981198831736),(977,1053941280395296874),(978,136355885326525),(980,1139547611231781084),(981,10551929453568162258970),(982,133605830647955),(983,1058470171944542378),(984,3407966),(985,3440734),(986,3473502),(987,517970588104056911),(988,139102986346675),(990,86871888756769),(993,117660227076128),(999,981897978128842767),(1011,15369437304),(1019,29922832695026112912244742),(1027,1499166),(1033,138553096110173),(1040,1139547611231781052),(1042,10604380193),(1058,819735405792378934),(1060,102264380407942),(1062,1026919683100868776),(1064,927840490828922958),(1066,14315123807345938333762),(1068,86322065752154),(1070,76473745663672971553325268),(1071,1080977172481056822),(1073,1085489020191482032),(1075,626472622171585122908642083016),(1077,321),(1079,34456821063449881121734662),(1081,76473524235186243129000075),(1083,1135006073687965820),(1123,1035941176207327271),(1148,1035926881885814886),(1150,1026919682631098536),(1174,1504246261309063238),(1175,1504264403250921542),(1176,544997684231782479),(1177,8412701696994047139979),(1178,125358554357964),(1179,113813011112078),(1180,1612398074985767010),(1181,166029074620433),(1182,2941249),(1183,11843233051280771596310),(1184,68725785231389),(1185,770202407363797126),(1186,1058459725644046478),(1187,29058596896),(1188,3468240105030795051022),(1189,3449209),(1190,544997684231471136),(1191,544999333566021664),(1192,3088753),(1193,1094503917638443206),(1194,125358755643545),(1195,3383599),(1196,360305564456271894),(1197,4464634535077707448352),(1198,119859250954333),(1199,4464634535076902141984),(1200,23622975519),(1201,73450582456316567458594962),(1202,2892063),(1203,4169378535256933785622),(1204,3506270),(1205,423355959239458838),(1206,423355959239426062),(1207,3383390),(1208,66527433572408),(1209,1697887849535553558),(1210,51683221176352),(1212,4464580496828504932390),(1213,16616688737389691836617105506075492358),(1214,1080950781651853342),(1215,2535581007851665260734022372622370),(1216,66528238878776),(1217,129206643695786),(1218,544999334170386526),(1219,1855549574715605048),(1220,1058466873409683663),(1221,614091710584585833374241325254),(1222,125358554357963),(1223,1026937277166174350),(1224,184175781806160),(1225,544997684231782480),(1226,1026937277300465809),(1227,166033168457770),(1228,1067447127514939406),(1229,1080983767806247005),(1230,423369154989801494),(1231,2482463),(1232,114363101986887),(1233,1585329197549821969),(1234,1085481323139809415),(1235,226505704210464),(1236,1094477525801844870),(1237,1396182408629731366),(1238,1657391190910009385),(1239,986375190215745566),(1240,1288059732078305294),(1241,837771247731761298),(1242,139104596893867),(1243,1139543212648366288),(1244,76473524235186243397812378),(1245,1139547611231568050),(1246,37783396492988639789678624),(1247,963850593868234838),(1248,3514721),(1249,2892097),(1250,3468348217263261040654),(1251,3121473),(1252,927841589400092687),(1254,3383643),(1255,3468402267056396386336),(1256,837756952402681990),(1257,1040449725382910154),(1258,1139531116141191322),(1259,51683221012512),(1260,3481903),(1261,1035947773277192231),(1262,1121528813870399654),(1263,9335156008563756302517),(1264,3383607),(1265,391843957598109727),(1266,1040455772025569414),(1268,3449175),(1269,2810143),(1270,65889777709046191922167814),(1271,232749654376493142173167042574),(1272,56631157514254),(1273,1139536064883155144),(1274,391857152744226838),(1275,3416445),(1276,16980418748),(1277,12215115830),(1278,9335151499467107565724),(1279,1139547611231699122),(1280,1094504467595583658),(1281,3383631),(1282,2892111),(1283,3416411),(1284,23879015370781403396653070),(1285,9187528005075795230806),(1286,1139543210634641553),(1287,127007486189734),(1288,968391031765778567),(1289,8486484121853924925523),(1290,1040445877024710791),(1291,767614104159990935534109646886),(1292,8633787858466026315806),(1293,8412701704141543784598),(1294,8523413693780588937350),(1295,491576),(1296,66196252509633430609363084),(1297,8966104026349407748235),(1298,3468159040237502382094),(1299,1558314196654440474),(1300,132505111175335),(1301,16711983288),(1302,16174882992),(1303,3481969),(1304,129206173802669),(1305,1135039063399211180),(1306,114363101405199),(1307,113812943978638),(1308,1040445877024571527),(1309,139103523446972),(1310,6494024117452704669832),(1311,130307430449361),(1312,544997684231782456),(1313,113812742193233),(1314,1135037413930442924),(1315,8486488679886492393677),(1316,1139544312226996437),(1317,264949393987766173110248816646),(1318,1896143544348737592),(1319,837748151007035408),(1320,9298275992726473170974),(1321,1117021357562339383),(1322,936862532081139847),(1323,13651153631026661179442),(1324,136349642858551),(1325,990912328639144095),(1326,1085492868750647503),(1327,8486430102296889712670),(1328,1058470170803519626),(1329,1612345298024710199),(1330,129207784136843),(1331,1058466322848465038),(1332,129207784038539),(1333,175929981067296),(1334,119859317522486),(1335,1693419987928932408),(1336,1139543212648317098),(1337,126458200121478),(1338,1121528814205796553),(1339,113262181203983),(1340,139104597278781),(1341,9335043359741816799264),(1342,1139544862318485724),(1343,1040455773166624934),(1344,8412701699742960402574),(1345,9335079442422691348680),(1346,986406529451647123),(1347,136355885498548),(1348,8892357580805170086086),(1349,990912328639144083),(1350,8523422700980582056135),(1351,8486466158036507517062),(1352,9187577560622870315190),(1353,1085497268072218825),(1354,125908511481958),(1355,1396172513092231218),(1356,1630433364417462346),(1357,129207784546474),(1358,131955220938833),(1359,235851553144912),(1360,1058466323049865370),(1361,206723823378488),(1362,1139547609218121885),(1363,14020088508102268911676),(1364,14362976408),(1365,599232500292500697545736077446),(1366,1094495120404332698),(1367,1657393389933256784),(1368,1040449725315760270),(1369,114363102093451),(1370,118211594215559),(1371,125359158296776),(1372,15302631633),(1374,120410617782426),(1375,74962293209726508034818248),(1376,932325396946477086),(1377,968389382498336903),(1378,120410819149978),(1379,113260302041103),(1380,125358554316999),(1381,1026942225236975816),(1382,28521611278),(1383,1042418959786412277014991396902),(1384,16980476117),(1385,117661570228358),(1386,1139539913039519931),(1387,133605831188693),(1388,1094498968963555482),(1389,1058466322915647686),(1390,118211594494102),(1391,252231819058216982),(1392,819734300642762767),(1393,563016481593081912),(1394,6308986912),(1395,423388948615282714),(1396,481935743771099215),(1397,68725584314442),(1398,2028466291749552967052931537059858),(1399,127007620407462),(1400,8634067138824709456076),(1401,1441220603993653277),(1402,12322888959833724805134),(1403,13356005721448725102666),(1404,7637771781922016583734),(1405,1121528813870252208),(1406,175929980878873),(1407,86441553801710807428620317),(1408,1040449725517127830),(1409,262466865186225991416331493382),(1410,7261726632732959085979889155498082),(1411,360331405865566240),(1412,1139539913509396685),(1413,1139539913509298381),(1414,1657386792527913033),(1415,8389353504),(1416,1085494518957400233),(1417,193519348686880),(1419,1121528814205788361),(1420,4612231017210527318076),(1421,563013732344250460),(1422,133605831123122),(1423,55616491349509745386070151),(1424,616566985867709921997995081760),(1425,68725785427997),(1426,7584055375),(1427,968389382498762887),(1428,1540278906819895327),(1429,8486466158589753508040),(1430,202317723697231),(1431,70730683825120790760251596),(1432,5839142982),(1433,13208413754460270772294),(1434,508963938806399008),(1435,1121523315976364201),(1436,1121529913046130869),(1437,119861130453138),(1438,73450914556265487358607560),(1439,8560329705974331457736),(1440,1040455772629557383),(1441,8671005660219488985293),(1442,76473745663680668939780263),(1443,1121529911972389045),(1444,9187442435589269823671),(1445,74961333870937287085711431),(1446,1058466873409683661),(1447,896342341883292443312474710090),(1448,9298276039463033012434),(1449,9335174030106943537182),(1450,1540294300586926102),(1451,8707921672962785788108),(1452,12322934004626561294410),(1453,1121528814205984976),(1454,175925551693849),(1455,8634058125577939419334),(1456,9298244509318241714380),(1457,9335151511563212128460),(1458,15089999657227509891106),(1459,16617114724944771795730637837180223498),(1460,6308692000),(1461,8892393607397393236000),(1462,1585335794619645981),(1463,623997044324487282064988283088),(1464,1139531665762771132),(1465,1040449725516660871),(1466,51681073496096),(1467,596756619844855431290793672838),(1468,1139544860908806301),(1469,9298240006267967611082),(1470,76171292834334579537576138),(1471,9298240006267967471818),(1472,12765709898993713274909),(1473,76473450479738995181469900),(1474,8670960626971927077021),(1475,626472924366164552817562976456),(1476,120410079993883),(1477,76473745632148873740386504),(1478,76171182131347190535807180),(1479,508963937866678304),(1480,12618090917005437362255),(1481,1139543212648267957),(1482,9335169527061703000269),(1483,544757697290793403921059741836),(1484,118211594018951),(1485,1062978719844114637),(1486,113652309244507547402813512),(1487,1139536064882999453),(1488,626470506366937860168507170961),(1489,1666456664415027250),(1490,1121528812326559913),(1491,1139547061408858332),(1492,1085494518957662409),(1493,132506990485703),(1494,132506990485680),(1495,132506990543049),(1496,623996742166823858302160109778),(1497,1094504467595583690),(1498,113652751979878864227467348),(1499,1139544311555875029),(1500,1139544311555596466),(1501,12322848430735546228806),(1502,846853145309238580850876645446),(1503,62871706699349633019265160),(1504,1040449725516931207),(1505,297137347494716228791800496162),(1506,1139544862318485692),(1508,176477925244960),(1509,1058466873409224843),(1510,655392),(1511,127008761258150),(1512,1139540462862295195),(1513,128656484958379),(1514,1135043461982617789),(1515,73450951463264434129682638),(1516,132505983910064),(1517,139104396075209),(1518,63475173277808086433841299),(1519,8929215044004330766538),(1520,1085496717980573866),(1521,133606435250377),(1522,12618090908207934595091),(1523,1139543211507310793),(1525,76171182131347189529133243),(1526,1135039612953878729),(1527,599233709292125307270466224332),(1529,136904500150425),(1530,62128715849760),(1531,1026942225773822109),(1532,10215804678950112822160356924273177021203743819307332139276236253135757384),(1533,1044962122311057576),(1534,1139544862318362829),(1535,1085496718383489169),(1536,10551929453568162258958),(1537,1085496717980852429),(1538,1085492868750647441),(1539,136904500240588),(1540,8670987640872774353051),(1541,1121523315976560841),(1542,3506207),(1543,1044962122311319758),(1544,3210093774389918253081),(1545,76473229087284912872612040),(1546,1094495670428213395),(1547,1139547610493149365),(1548,1139544860908806325),(1549,1139547609687875765),(1550,522480785271013458),(1551,1612416766616059942),(1552,1139540462862180509),(1553,21476352032),(1554,97318256050320),(1555,129758144053347),(1556,1062978719843696715),(1557,1094498968963309715),(1558,76473745663678469782593736),(1559,8892393620597372199057),(1560,139104597278893),(1561,111230510556028852398596199),(1562,262473514573395310948597170186),(1563,130306826453197),(1564,9335174031210213761239),(1565,53199119357155448965939336),(1566,1504264403250921486),(1567,1139544862318100653),(1568,626472924476876542457144828104),(1569,1062978719843827884),(1570,1044962122311327951),(1571,1035945575999725770),(1572,129207314849999),(1573,8929215044004330725581),(1574,71335294353922738880110792),(1575,19109802627393729415825154918708428832),(1576,1089970077414260850),(1578,8389378077),(1579,921139219441970303187357958226),(1580,1103511116020621519),(1581,8412701696994047139994),(1582,114363102224523),(1583,1058470171206344843),(1584,1139547061341741270),(1585,102266662387880),(1586,136902889349273),(1587,995415378108162204),(1588,13208413748962376736809),(1589,626466576730762747728709083290),(1590,109415461452963107158966287),(1591,1585329197416046624),(1592,100066833784975),(1593,125359158288584),(1594,9150666051479402201286),(1595,120406858768467),(1596,810742502202261534),(1597,1058460275534053515),(1598,1121529913046376658),(1599,1121529913046393045),(1600,1094495119531794579),(1601,9298244509318241714379),(1602,9187564043225576104141),(1603,1058460275534569670),(1604,1085496716705767622),(1605,623997044324487280414646984908),(1606,1139543212648333516),(1607,23689887776),(1608,6308683801),(1609,16644751565),(1610,136355079962836),(1611,851282596369686674),(1612,819754099772031030),(1613,1058460275534078091),(1614,76171255918323485374070989),(1615,8892389114799460065487),(1616,1044962121035997319),(1617,133055538421906),(1618,1044962120431968425),(1619,1139539912234213546),(1620,226507516444776),(1621,21476384800),(1622,100067437764751),(1623,1067478470241165512),(1624,1121530463137489065),(1625,1067467474789310662),(1626,626472622208523650349258932396),(1627,508963938806005777),(1628,936862535436583047),(1629,8855256877040266960950),(1630,5903674262249538740366),(1631,13208386729564038815782),(1632,8670996655768945770638),(1633,9335137998015013822650),(1634,1139544860976062652),(1635,1139544861982884049),(1636,1139544312226742453),(1637,2974031),(1638,8523328107792261324935),(1639,72846340947973834312122568),(1640,9335174030110165172429),(1641,138554908754100),(1642,136355549880497),(1643,13208337187767973437495),(1644,1751958532116537354),(1645,262473513392650549699564290058),(1646,6973711533054328791094),(1647,6715331001493094449206),(1648,8523413693231168536710),(1649,136351656902713),(1650,1094503917571096746),(1651,579421832554398342737652990090),(1652,1094503917571063974),(1653,8412683685340961161351),(1654,1441220608355901472),(1655,122407096840658888262115334),(1657,1094503917638443174),(1658,16309305557),(1659,133606435250389),(1661,120960977551507),(1662,76472675500278829288685715),(1663,601711705544336766525186425038),(1664,601707171482019217629267410998),(1665,1121529913046163637),(1666,1085497266528559277),(1667,10551947455322220896270),(1668,8523422699330979070151),(1669,995415378779332754),(1671,7933036814230610911367),(1672,1139539913509134509),(1673,9335137998015349260457),(1674,936862535235281031),(1675,968388282986668167),(1676,7896048723000072126550),(1677,73450730012249808406995078),(1678,7600878270131204579382),(1679,8486321992267675230262),(1680,8633787863964255625246),(1681,6174670880),(1682,16175112368),(1683,9335115476167445512380),(1684,990912328102027403),(1685,1139544861982433437),(1686,117112015798416),(1687,59822521210098784730603259450071048264),(1689,9150666051479267508390),(1690,1657391190910009447),(1691,1085494518957547689),(1692,8892141388778314014750),(1693,1121528814205984944),(1694,1712160),(1696,8929206034601488801927),(1697,7490215850328657715346),(1698,491552),(1699,8892294512816187121750),(1700,990912328639144093),(1701,1139544860908757149),(1702,9187505489283326247058),(1703,9298276032309361516649),(1704,1135026963468754974),(1705,1085481323139948679),(1706,74962256293718161576345773),(1707,1121523863249158325),(1708,31133308234819711992782862),(1709,9298240006267967209642),(1710,9150639029324163661929),(1711,1116991675178483832),(1713,9298249001915302977622),(1714,13355924648408021327914),(1715,13651113095330339184727),(1716,9335169527061702738093),(1717,124806650757288),(1718,1026919682631073959),(1719,9150404784419448447030),(1720,13872496542763753201720),(1721,1099011914909573335),(1722,990912328102273181),(1723,34563579159943353538542336342077063198),(1724,9335169527061367193780),(1725,8412710711340798935190),(1726,120410617364555),(1727,1094495120404078731),(1728,9187564043226314096808),(1729,1139547611231748280),(1730,963870386016215063),(1731,753696),(1732,8486186851288941322263),(1733,1117019163639873575),(1734,1085495067438088337),(1735,8966144560948835467414),(1736,1094502817254269082),(1737,355805263430934550),(1738,11437373169657520111647),(1739,50180385245267462592221979176201240582),(1740,20268277798),(1741,12987070839973459787793),(1742,423369153378959377),(1743,837769598330101899),(1744,66526762164256),(1745,8744693534779314937998),(1746,6936696433977169379421),(1747,963857187447382031),(1748,1950125162796302374),(1749,1360250921812328486),(1750,15053106169082238533698),(1751,9298240006267967209515),(1752,1666447868389384290),(1753,9335016375533689962582),(1754,114363102445583),(1755,1094495670428459155),(1756,1040445877024596103),(1757,1914089222441812010),(1758,1067478468093370536),(1759,1058466873409659027),(1760,113813010571345),(1761,1058466322915647623),(1762,986402681496150155),(1763,1121530463808970936),(1764,1085496716705767594),(1765,1085496717511073962),(1766,75264044950190753896144951),(1767,8966135553199758000274),(1768,117570471175457090184601610),(1769,1121526614645776537),(1771,139102986608828),(1772,1139547611231649980),(1773,1612416773058781222),(1774,75264303267659834377511054),(1775,9187564045425673085073),(1776,626472622208528145703354466485),(1777,1396182408629731369),(1778,767614100285683726121861111835),(1779,76473745672688417816322255),(1780,9335174031210683621558),(1781,1085497268072161446),(1782,14942159955973921456143),(1783,950361788171845811),(1784,1139544311153205436),(1785,1139543212648169648),(1786,8966176092744169717964),(1787,7896026205551489368087),(1788,71032804635591001771688075),(1789,129206173704365),(1790,72845455256526777952116878),(1791,111829881547431942942285874),(1792,76473745663674069051441309),(1793,1548320),(1795,1085497268072161425),(1796,1085494517279621265),(1797,936862535235256395),(1798,1139540463399346364),(1799,127558852616358),(1800,76473745650166568704188588),(1801,4243233078744483184682),(1802,487304290122605574901487157182466651111458),(1803,42041886280971223287371155933668958412),(1804,1116992773615460380),(1805,1135043460169924701),(1806,127558851551271),(1807,1085494517682217105),(1808,1540348726613663766),(1809,936862535503691847),(1810,13208332681419566997559),(1811,1121528813870096557),(1812,122407096840658888262115343),(1813,9187577548526832779416),(1814,1121528812259319953),(1815,128654740119690),(1816,711652309847171095),(1817,10551960991959693385750),(1818,8560329705972183736487),(1819,1540340481685938263),(1821,1116992772810154000),(1822,74960116142570261306408990),(1823,12765709907790410670106),(1824,1135026962529230864),(1825,995410430440046736),(1826,15052993575241854238749),(1827,25233924197),(1828,8043744286519219970071),(1829,5050884554534994899278130287067272),(1830,423388397919535130),(1831,76472675437228434505547921),(1832,309515236398254127625273671714),(1833,981886983952621703),(1834,1135007167762841632),(1835,66196547657538609962229900),(1836,55617266144289887205113992),(1837,76472675473257231524511897),(1838,1085481323140030609),(1839,62870046285209169762017416),(1840,55616380669045303061651592),(1841,206716307046455),(1842,8855491110951476633678),(1843,68916483177718935928864908),(1844,64684505060910222651138134),(1845,1117005969499996217),(1846,9150404814659709632569),(1847,1121530463137374361),(1848,139100905865373),(1849,66498779238544706291048588),(1850,75264524660127115456929945),(1851,51682348703776),(1852,1080962878159519856),(1853,515043810768819082324989821067),(1854,5111711970866114490478215791067284),(1855,71635238106271946609098888),(1856,936862535504150543),(1857,156546505898354161178027518096747805097990),(1859,1049464069583937707),(1860,13208386729564038815799),(1861,74962256293718160368271494),(1862,73450656238788712510881960),(1863,131951596797985),(1864,10604445729),(1865,8855473044873370263623),(1867,9298240005716868702286),(1868,8670987648569691291786),(1869,626472924476817994559859818664),(1870,2515318406800869481699318094643232),(1871,9335137998015013798060),(1872,623995230898868868974619549850),(1873,1135043461848514770),(1874,66800715464475091397607563),(1875,9298140877039459360783),(1876,136353200799896),(1877,9150666051479267893455),(1878,423359257841491979),(1879,127008962789574),(1880,1058470170803527819),(1881,128101225578552),(1882,9150553451042148909206),(1883,8523422700980582080654),(1884,596757829619378413292138127536),(1885,981886983817388059),(1886,4612208498113751269468),(1887,1040455771018895529),(1888,8670987639219748421766),(1889,15052930516600733884422),(1890,56825306493165181198278796),(1891,1094495670428688586),(1892,86446239720618525935665184),(1893,9298276039463033086162),(1894,1058466322848464911),(1895,1585329197549871121),(1896,623994324019996159026714984582),(1897,12483493921),(1900,10604478497),(1901,113260301500449),(1902,1139531116342124698),(1903,126454441230369),(1904,711649014735487009),(1906,62871558931738411075223692),(1907,1117024664419754078),(1910,138550948093984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b8239fc1bb0f2d 0x141a3cbc153029e 0x6cc41a497795ae 0x272e2268e82906b) (w 0x9a24f3c4371b89 0x17c456d4abb80ea 0x37ec11e4b158782 0x2b0a5e3c6010b72)) (q (w 0x2fa60048a1108da 0xb325f8c0091a81 0x29fc30e856d0cc6 0x1166320845898a7) (w 0x33c614584650c4d 0x33e61ac83e517bd 0x34362a785510bf9 0x34c61de816309b5))) (q (q (w 0x31ea63aceaf18e9 0x118c5454c7b8132 0x295e2208a569a7f 0x2cba6a0ce311bed) (w 0x26aa6b0c9d307c6 0x116c5784dc584f6 0x2640d04dd586b2 0x38160f28ed09bef)) (q (w 0xf3a718c333112d 0x78c6994e39800e 0x7747024e8383ae 0x2f2e0ae8bca9c0b) (w 0x7cc0f682f71455 0x3a562d6840c9d0b 0x322a757c587181d 0x86c3964ed19a1a)))) (q (q (q (w 0x1cb66c085870ace 0x3a276ac90106bd 0xe045334ed781a2 0x3ba61f585b49dc7) (w 0x38f2775c07312dd 0x2ba441c4e3d80e6 0x27c2777c831105a 0x20e4444890f0116)) (q (w 0x7043e54ef180e6 0x3bce0d988308f97 0x24fa77ac1b31071 0x24fe039833d01de) (w 0x3bde1a983550a0d 0x1b5e03982010dad 0x2f5c29d83ef12ed 0x218e1f4886292ef))) (q (q (w 0x2afa5ebc5311d95 0x218a765c3e907de 0x1a9a77cc3e31bf6 0x7f416046a780e6) (w 0x348441d41fd85b6 0x348611e85b885b7 0x2b9277dcb251245 0x6b441d4efd9d22)) (q (w 0x1cc5728b250ffa 0x3c061d58af69dff 0x15340f6854f17f5 0x3c162e88bac9e07) (w 0x20ea633c35318cd 0x206a783c82d083e 0x338c1a04f098376 0x2dd60398b749e17))))) (q (q (q (q (w 0x2ba43b48629169d 0x1cc1d587b11d7a 0x223c09d81a4969f 0x1cc400881f107e) (w 0x20a435b8ec89e1b 0x1ade44c88a91016 0x1f124e3c9c7067d 0x2dba764c7d50402)) (q (w 0x11fc25c850706b6 0x9c46314b6f9dee 0x137c6c34f0f84de 0x141c1f48b6e9e23) (w 0x17a25b7c47f0952 0x21e416c8ab91d66 0x229c0d98829066a 0x3b6a759c073113a))) (q (q (w 0xf4c2294f138666 0x145406489551302 0x2ba450387410a36 0x209c16c87b112de) (w 0x210441c883f1066 0x1cc748848b0366 0x137c781833308a7 0x3c447598f130c0e)) (q (w 0x14567888eb30662 0x145444c83331de5 0x228228acf1116de 0x2dbe44a851b95d2) (w 0x361c19981b31ddd 0x137c5a8844116de 0x3ace28a853d15ae 0x361c781c4a91da5)))) (q (q (q (w 0x3c4e1998eb309be 0x3acc78884a91d21 0x3ec0a14eb39e26 0x3ab4291819301ea) (w 0xccc4188ef30116 0x5ac10089690d46 0x1cc44c8857115e 0x22644758a6d10af)) (q (w 0x142c28a8eb31186 0x19c44d687748a2b 0x28bc3b587a71e02 0x131418b8739139a) (w 0x1cc2e083ab0d4e 0x107c54f876c8d4f 0x2f5c780473980e6 0x229c35384410e72))) (q (q (w 0x225445088a91146 0x772353c55509be 0x3b6c6c34739829a 0x1db42298ae48edb) (w 0x1a9c30384df0666 0xcc4039854d0a2a 0x24623bac5150d4e 0x114c4ba8ae9083e)) (q (w 0xccc03986070eda 0x141c220835b0662 0x1a9c3ba8ad716a2 0x2d72229c51509be) (w 0x21f43f781bf1792 0x54439c46a780e6 0x1db610e856c8e73 0x228c2e08f030e91)))))) (q (q (q (q (q (w 0x1dd644a88a11152 0x3bfa4bac9c7154d 0x137c19886a70666 0x114c3ba86a78952) (w 0x2c92229c51509be 0x230c477877589be 0x1eea229c51508a6 0x2dba3ddc7c501de)) (q (w 0x34d446449c789be 0x234c4688e65119a 0x29b45748ef094db 0x137c198896f0ef2) (w 0x2d4422089c70666 0x1454229853d15ae 0x27c4440496f80e6 0xccc41883310116))) (q (q (w 0x230c44c807311d6 0x25be229896f138f 0x225445084df169d 0x25bc35388a91146) (w 0x114e22989c70a2a 0x145623f8ecb0a0d 0x114c4bb8ef7113a 0x25be7698d868d4f)) (q (w 0x227c35389311145 0x2254453845312ee 0x6cc63746a780e6 0x271e16c8ace9263) (w 0x114c4bb8ef70a29 0x2a5c76f8b688a2b 0x24c44134a6d80e6 0x21ba498c87d1116)))) (q (q (q (w 0x38141a28047002a 0x110423284c5098e 0x181c314829d0c46 0x3bec46844c780e6) (w 0x26042638a6c953f 0x8ec1828a9f05b2 0xccc26f89310b72 0x25a44e087b1140e)) (q (w 0xf8c03987b30d3e 0x1a9c23f850707de 0x131e28a845312ee 0xd6e1ad835d0a0d) (w 0x1a9c1ad8331098d 0xfbc6cc85b886b7 0x1a9444f820107c6 0x11fc28388790d16))) (q (q (w 0x131e039845312ee 0xccc03984a91df9 0x804445451589be 0x14541ad46a79222) (w 0x35c5bb44c7898e 0x8f41418b47000e 0x37ec2c982ef18c6 0x218c2fe85b50b72)) (q (w 0x141c1f483ef07c6 0x131c4bb835b08fe 0x1dd445140d788a6 0x131c19880d7112a) (w 0x25dc42b88ea81af 0x220446184530a16 0x35c44c833101ae 0xbbe0dd8d8681af))))) (q (q (q (q (w 0xbbc405850512a9 0x35c44e84df12de 0x114e03987b286b7 0x3c42263c0731b41) (w 0x142e1ad83331db2 0x3a4228ac3331db1 0x6cc41f4775894e 0x215e0d988268f67)) (q (w 0xccc4fc8775173d 0x142c788835b064e 0x1cc57340d781ae 0x17446938abe86b7) (w 0x35ac74d450b93f2 0x25be2c985fc9263 0x6424adc07312b5 0x1cc0ca419180e6))) (q (q (w 0x123e039848e832b 0x14a2296c0730a59 0x1cc0c9452980e6 0x65e03981968327) (w 0x13224bbc0731345 0x1cc26244c980e6 0x14ae039852a898b 0x124a293c0730a4d)) (q (w 0x1cc24a449380e6 0x12460398490892b 0x269a265c0730995 0x1cc20149a380e6) (w 0x101603984048807 0x25b2203c073080d 0x1cc512496d80e6 0x25260398948934f)))) (q (q (q (w 0x27ba4a0c0731281 0x1cc4eb49ef80e6 0x1436039850c93af 0x2672512c07315c5) (w 0x1cc4c0499d80e6 0x1a2e039868a9303 0x25a23d8c0730f61 0x1cc3da496980e6)) (q (w 0x29b60398bbc8f6b 0x2eea4b5c07312d5 0x1cc5904a9f80e6 0xdc60398370959f) (w 0xdea571c07318a9 0x1cc60e437b80e6 0x257e039895e95cb 0x32420dec0730379))) (q (q (w 0x1cc4c24ae780e6 0x69603981a4930b 0x2c6a4e2c0731389 0x1cc58c4b1b80e6) (w 0x2c860398cb69633 0x384a3bfc0730efd 0x1cc3aa4b2580e6 0x27c603989f08eab)) (q (w 0x2c8a5a7c0731ab1 0x1cc7264b2380e6 0x2dde0398d9c96df 0x39da25fc073097d) (w 0x1cc74e4bbb80e6 0x29060398a40977b 0x2db25e4c0731d79 0x1cc4b84b6d80e6))))))) (q (q (q (q (q (q (w 0x2f5e0398e2092e3 0x26f259ac0731669 0x1cc08a49bd80e6 0x2da60398b68822b) (w 0x3b9a33ac0730ce9 0x1cc3434c1d80e6 0x2fd60398bf48d0f 0x38ca4c9c0731325)) (q (w 0x1cc0ab4c5580e6 0x32460398ece82af 0x273a53dc07314f5 0x1cc4249407380e6) (w 0x36146a08826939f 0x26ce16289b2996f 0x35062ea8dfb0c01 0xd7a4f5c9eb0929))) (q (q (w 0x369c3e6486390c6 0x366603c81949ab3 0x301a6cec3b513a5 0x5fa6d0c9d30862) (w 0x2442094da780c2 0x14ac1ef85f49bf7 0x384e21287410ef2 0x388620c84e30a55)) (q (w 0x4a41f983ef030d 0x268a094c4b106be 0x268e62a841f0d6a 0x1c0e23880c90e05) (w 0x11400e821512f5 0x64c13582690182 0xa7c35f86a5032a 0x74022869a92f7)))) (q (q (q (w 0x64c13582690182 0x22c35a895718aa 0x38ce2ef8c50803b 0x14aa726c5df1a09) (w 0x96c57d4a05940a 0x175469d4e6596b6 0x31461378c508bab 0xcfa73bc2191785)) (q (w 0x25ee37f834112f6 0x1d0274dcab90169 0x3ab62938e9d9dd6 0x2292759cc050169) (w 0x6cc41ec83d0666 0x4940738eb29d7b 0x3ace55c80bc824b 0x61a765c17b0169))) (q (q (w 0x1afc3454ecf815e 0x3bc60488e5e9dcf 0x2f277bc9f70f61 0x3bee036817f025a) (w 0x3bf6030814702fd 0xac432784ad01d1 0x3c060f5859c9dff 0xcfa53cca791a89)) (q (w 0xe5456d4f038632 0x1c6c2014f138736 0x11241ad471b955e 0x3c5e4f581969e2b) (w 0x132a78cc7310a31 0x97405e4f1b8892 0x2d4c41f425d84ae 0x3c7e299891c9e3b))))) (q (q (q (q (w 0x64a790c3e30795 0x2d0a390c7210d7e 0x2c5c52e835f16b6 0x3c8e03a8e0a962f) (w 0x301c5398e39188d 0x27c0d04e3996be 0x3c9609d881e813f 0x2822390c7210805)) (q (w 0x135411283a5026a 0x30862ef8c209e4f 0x21e2794c0790325 0x1c02795c89f13e2) (w 0x27cc3414f2d87c6 0x3cc622484949e5f 0x379a799c9c30a55 0x17446934de78aa6))) (q (q (w 0x16d41f08b569e6b 0x3be412886849e6f 0x14aa77cc5df14e2 0x6ac2054f3989be) (w 0x37440c8440b81de 0x24fa0d3c1a700fe 0x3bac3bc493f8356 0xe4c2b24f3b8bee)) (q (w 0xd942ad4393967e 0x3cf6398849486cb 0x25a279fcef70ce5 0x184c3d84f418e62) (w 0x1c6e1d5871a8c27 0x20ba7a1c71d0f69 0x10dc3004f458666 0x20bc6ac81929e8f)))) (q (q (q (w 0x3d2e7a288969e93 0x4441764f4d8366 0x139429442ed806a 0x3d34075896a9e9f) (w 0x3d4609a8e31105e 0x3d4e3a08f4d1e9d 0x225c0aa88d50d6a 0x78418b833e9eab)) (q (w 0x1bfc4fb86990542 0x289c3a687430086 0x3d4c4e68f4f09ca 0x3d540c9819101ea) (w 0x3d34456885311ae 0x5409a8e31105e 0x235468c821310fe 0x12ba150c89702aa))) (q (q (w 0x375e1ca8b9f1bae 0xc27a4cf4d1e91 0x23640c980751bae 0xbfc09a882f1e9a) (w 0x225c68c80351c62 0x3d4477382f5043a 0x2f26ebc2a111ca 0x105c7aac8df1a8e)) (q (w 0x2544608961165a 0x237a7abce31105e 0x23645f985dd0a1a 0x1b6c32d450d9e9a) (w 0x1f34286c50d11c6 0x252c51787411eae 0x64c35c86bb0d6a 0x4d44178f4d00ea)))))) (q (q (q (q (q (w 0x1a0c314817303d6 0x4cc0bb86850b7e 0x346401a8f511bae 0x38c417f82a111ca) (w 0x1e6428646bb912e 0x1ad47a4450d8e82 0x1a1409a87cd0a1a 0x4cc0bb86830c52)) (q (w 0x346401a8f511bae 0xa844728e3105fe 0x28fc05a450d912e 0x5dc34286bb0a1a) (w 0x375c09980e702e6 0xd47a882a111ca 0x225c17f8d1911b2 0x5cc73f86bc806b))) (q (q (w 0xab417c42a181ca 0x24d405e42ad8cc2 0x5cc35e825b0bc6 0x1e6a286c8d901ca) (w 0x12b435c88e30db6 0x4cc07581290322 0x18a424082ad0a1a 0x4a609a8f4d11b2)) (q (w 0x2fcc3a686db128d 0x1a0c26f85050a52 0xcc7a688d90252 0x308c09941299a32) (w 0x1bfc03a80eb0542 0x1ad43a681930322 0x4a44728f531e9e 0x235409a882f1e9a)))) (q (q (q (w 0xd471882ff02aa 0x4a644b8d190066 0x1bf447289c11e9d 0xb3c15683410d02) (w 0x5ec34242a19e9a 0x105c7a980b511ca 0x940c889590d6a 0x4d44178f4d01d6)) (q (w 0x38c417f815511aa 0x4a444b8d190066 0x374416a869482f7 0x1bfc02183410a1b) (w 0xc4c0c98191144e 0x275c35a89cd0e9a 0x23942728f531e9e 0x5dc35e8685048a))) (q (q (w 0xa840bd813301ca 0x3d34456885311ae 0x55446a8135105e 0xd443f8e3105fe) (w 0x4a444b8d190066 0x4a64bd868a806b 0xd20bbc3231cd1 0x74386417b838e)) (q (w 0xd0432d86f508ea 0x3bec5f988e30db6 0x106426f88df1a8e 0x14a420b841b083e) (w 0x25ec3a687a10a5a 0x2364456885311ae 0x5ec0f581c71e9a 0xa862c58602803b))))) (q (q (q (q (w 0x1d404a801d1181 0x1b421c80bc8bc7 0x1aee7a68b688cc3 0x1b45f9879b8db6) (w 0x1bfc19f493591b2 0x25840c1874d061e 0x24d405e84171572 0xdc0e38f4d11b2)) (q (w 0x5fa49ac82f02f6 0x137c0f1894781c2 0x1d3446085291de2 0x294056897b003a) (w 0x235c03a85e3126a 0x71c7a688ad10a6 0x76417817b006e 0x2fcc052c6db16d1))) (q (q (w 0x14b420b80b500da 0xdc0e38f4d11b2 0x392c46040ad803a 0x25ec1a0808b0db6) (w 0x235c056874d0dfe 0x3d3446c88ad10a6 0x744178037038e 0xe474d401d9c62)) (q (w 0x8d402f83e306be 0x60c07380e1137e 0x5dc46c806b02fa 0x71c01a8897003a) (w 0x137c6478528815b 0x3d3463280a48bc7 0x3940be818107e2 0x5dc0e380350d7a)))) (q (q (q (w 0x2960568897003a 0x1af463286db0bc5 0x6040be83f100d6 0x225c00e81771e9a) (w 0x2302056c1c7006a 0x137c4ca88df12ce 0x1ac0c180b5024a 0x2b407380e50d7a)) (q (w 0x20bc7a688d901d6 0x225c00e81771c62 0x29401981c7006a 0x1ac74d8182815b) (w 0x71c46c80e50d7a 0x4cc16785e2824b 0xcc05681250302 0x740bb8f4d014a))) (q (q (w 0xd60e38035112e 0x71c7a68f110301 0x29644b801d02ee 0x2b620b841f1ea9) (w 0x1d32092cf4d1a45 0x2304056852b12f6 0x214c46b8033012a 0x178e03a8f4d115a)) (q (w 0x237c054803910c5 0x2304092841f015a 0x137c2f189bf0122 0x39435e806b0306) (w 0x5ec05280e701c2 0x5dc718882f006a 0x225c46c81c7003a 0xd61558d56803b)))))))) (q (q (q (q (q (q (q (w 0x1ed2052c01d0fe1 0x170479f40a98ed6 0x4963ac87b4815b 0x2da418a83110a19) (w 0x4ec0bbcd4512d6 0x5ee3f8801d1022 0x292a188c8d91bb9 0x23743aa8177026e)) (q (w 0x22b442988d70622 0x80420587f11e9a 0x1aec36d82d505a2 0x102c3f8801d1022) (w 0x356403a887f0402 0x22c460808500fe 0x21fa00ece31105e 0x238a00ec01d13e2))) (q (q (w 0xb5c0524177898e 0x25045b480a59022 0x3422188c87f1e9a 0x26542088413076a) (w 0x2da416b817a8817 0x3d34456885311ae 0x5ee718882f10fe 0xd641aa8c49170d)) (q (w 0x2354205817709f2 0x22c03f88c102f6 0x236443f8f4d00ea 0x20bc00e88db0bda) (w 0x7618888e51c62 0x1fc465b82d71291 0x5ee417887f1e9a 0x214c46b801d0251)))) (q (q (q (w 0x38c44178f4d115a 0x37606e8292803b 0x4a2286c42b0a55 0x38c4417801d1ab2) (w 0x3d34456885311ae 0x4a614d8696803b 0x38422f1c41f0a59 0x11fc25846bb83de)) (q (w 0x1b6c775898690c7 0xadc2c249358caa 0xd7c2048d2c92c3 0x26dc6a38aef0ada) (w 0x1af42c58d130436 0x1a041f18321064a 0x10262e888d914fa 0x3c124b3c3e11919))) (q (q (w 0x261e6938c0504e6 0x259e29c88d912cd 0x1b6c4a7c571129d 0x259c5ad85fd11c6) (w 0x3d342dc84090c52 0x14e42e888970a7e 0x17f2204c01d11be 0x1b6c4c3894f929e)) (q (w 0x3d3435e864911c6 0x1a14242862911b2 0x7446f85d10d02 0x26dc2e88e0c92cf) (w 0x261e29c853f0b16 0x139c53e8c5911a9 0x270452e852b09be 0x1b4c40886fd1182))))) (q (q (q (q (w 0x261c1878327067e 0x9c44db87cd082e 0x14e446c8f4d0b16 0xc844b346d38a7e) (w 0x344a4b3c8970d7a 0x7446f89670da6 0x102411b822d0a7e 0x371a204c539112e)) (q (w 0xb645ba46d399a6 0xb647a6895e937f 0x105c2048d6310fe 0x21fc7a684c692bf) (w 0x2bbe1678b68947f 0x3d3451f88e30da6 0x102429f801d11be 0xccc6ac817a8da7))) (q (q (w 0x237c2c3864505e6 0x102444b853f003a 0x1b4c0f781eb04e6 0x180c52686f882f7) (w 0x1b6c6b1895f14d6 0x3d34139817b11c6 0x102400e88df10fe 0x5ee36981ef03d6)) (q (w 0x5ec204831111c9 0xd0418c80a482f7 0x29643f8f4d067e 0x102620b8f4d1799) (w 0x259a369cbf71709 0x37cc4db8237044e 0x7446f889714e2 0x358c49a495f82f6)))) (q (q (q (w 0x1f44bd8f4a92cf 0x235c51fc3110f9a 0x23947a688ad10a6 0x1024460868b12be) (w 0x306c6e981b892bf 0x236c5058566949b 0x1f413589f103ee 0x1fc45268d470f9a)) (q (w 0x131c5b488e305ae 0x1a9446f88d91e9a 0x18242d247f18d16 0x235426f83ab15d2) (w 0xc843258de10d06 0x238c35e835f126a 0x236c50582a10b12 0x16fc2ee85df1d12))) (q (q (w 0x1fc430186010ae2 0x237c46c887f112e 0x10240bd88e1003a 0x1ed43b5875911ba) (w 0x2392304c8c112be 0x23043458609147e 0x3d34456885311ae 0x19446e38c468c13)) (q (w 0x238c167827303d6 0x3d342638b690622 0x17f412d860910fe 0x102400e88df0c06) (w 0x2d84641835911ca 0x167c204801d11be 0x1fc665684128623 0x373447145698ad2)))))) (q (q (q (q (q (w 0xc442ee84c716d2 0x17f446c887f1e9a 0xc46204801d11be 0x21fc7a68dcd16d1) (w 0x18240bd8c0311b2 0xc4446e801d11be 0x5de43f8f4d02ee 0x18a46b18db30d01)) (q (w 0x3d120bdcf4d129e 0x1a0c5cf88110a3e 0xc846f0864b11aa 0x259c46c85df0d7a) (w 0x102444b86db02f6 0x238c2c4858b0ae2 0x7446f81770b0e 0x5ec2ee89668623))) (q (q (w 0x238c188835f0db6 0x225c2c585890b0e 0x102400e88df11b2 0x27c20bdc1770ae2) (w 0x104a188c87f1b6a 0xd84188458b812e 0x18243da87590abe 0x21fc10081770ae2)) (q (w 0x5de204817b11b6 0x137c20b8f3314d5 0x5ee7a68685129e 0xb3c36d85931b05) (w 0xc460bb801d11be 0x18a447186db02f5 0xc942ef8c3f1042 0x5dc00e88df10fe)))) (q (q (q (w 0xc1c26c401d912e 0x2f4c26d417b8c36 0x18ec3cd4409861a 0x3d346c3417782ee) (w 0x5de0bb868309be 0xc8435e831116e9 0x5dc187801d112e 0x3b9c0c9401d9e9a)) (q (w 0xc461dd8d7482ef 0x361c296842909e1 0xb54168831703c2 0x2945b48d450f9a) (w 0x3d34456885311ae 0x3bac3a086f510fe 0x103200ec01d11ca 0xf541d840a587c6))) (q (q (w 0x223c53788868c13 0x1af637a8afc8c37 0x186a36dc4f51a45 0x273c4b4461b99c6) (w 0x2c6a3e6c3670f37 0x1cdc24748118c56 0x104c1ca8c7290a7 0x80c2b0487f8822)) (q (w 0x350c26c48c18a6e 0x2a42d548d589aa 0x124c72488308153 0xb6445348d98a32) (w 0xd242d288b691b7 0xb644b848dd868a 0x2396100875491c7 0x26da49ac5d3162d))))) (q (q (q (q (w 0x1a84596495f9a7a 0x1a1412885b68d43 0x259e2df8b2c84a3 0x29744f98c5914f9) (w 0xf046fc4a0b8866 0x29361f08bbe947f 0x26da350c6a1067d 0x24da537cdf3044e)) (q (w 0x3bc4a44afd8782 0xe8455b4b1785ae 0x5340be4ab78266 0x2e1620b8a3896c3) (w 0x3b3a0b8c1711d95 0x191c5644bbf8162 0x22c2034ac98cca 0x30fe03c89a697a7))) (q (q (w 0x31660dc85d717e5 0x2e22669c1af1b31 0x27ac6004b89874a 0x2ae45ec4d0981fe) (w 0x344e20f877e97b3 0x27a46c38c770921 0xd9c7984c7788a6 0x2dc12982409a33)) (q (w 0x350e1df85b884a7 0x19d646986751185 0x3b6441281511b4d 0x22c41b4d478346) (w 0x35666a88d229aaf 0x1e1651582f10f09 0x18f46e384ab05ed 0x358e0f481ef0b06)))) (q (q (q (w 0x371a6ccc3911ced 0x12c2175c2eb0c7e 0x369e6e38481145a 0x2a3a6d9c0d903b1) (w 0xf842094a8f800e 0x11042474db5882a 0x374e27e8c4a9b9b 0x375e1aa86471e5d)) (q (w 0x8961aa84570449 0x26926e6c3671b99 0x15446de49a5812a 0x190422d86229b7b) (w 0x37e676e8ed89bbb 0x2f82706c63b0c3d 0x13f45ca4be1846e 0x38c62418efe9c23))) (q (q (w 0x375a724c1c31df9 0xfbc67c4dd786ba 0x392e1a9895499f3 0x2f620d5c1ab162d) (w 0xd741124b179a4a 0xd7668685e8844b 0x349a2f4cd0d157d 0x2c2464e4abf93f2)) (q (w 0x31660f98c5897b3 0x1a1225fc1ad097d 0xd1c3814c9d8bba 0x236624588d88e07) (w 0x261a4e5c3471395 0x314c58049878a9a 0x45632a811498a7 0x314a1abc3571c95))))))) (q (q (q (q (q (q (w 0x69c0c94c5386fa 0x50c01f8c00834f 0x2bec6b18a449a4f 0x163c29e4a459a76) (w 0xc941908d6a9ac7 0x1a0c1f788209c97 0x39de16c88269cd3 0x77273fce4b0d05)) (q (w 0x363c24f81590706 0x2e7a511c4611446 0x345a74dc0d7126e 0x19ec26c4ecb932a) (w 0x338c4ad42ff85fe 0x12740cd8eb68cf7 0x24dc65784109d9f 0x131409a8da4995f))) (q (q (w 0xeac44c4da58996 0xf261f083c89de3 0x17f25abc5eb16ad 0x174c79b86011d0e) (w 0x3bc4404e879536 0x39f40c04efb8fe6 0x1fac17388a69cfb 0x367e6cf823c9dfb)) (q (w 0x189a77fcebb0325 0x148a797c465051a 0x6cc41d4f3181de 0x1ea412f884c9e67) (w 0x3b6279fc9ff1bb2 0x20fa7a2c1a30306 0x236c43c4f499cee 0x222c16c892291b7)))) (q (q (q (w 0x20dc6b8883e9e97 0x3d467438b829ae3 0x20ec3df82dd0379 0x20dc413883f0fc6) (w 0x23445fa8922837b 0x376412f87a885bb 0x169466584029ea7 0x3d560848e609997)) (q (w 0x3d5e41d808b1199 0x22a206fc10901bd 0x352a7acc80b0632 0xd9c2474f5b8c86) (w 0x136c0cf84dc9ebb 0xdc4382875e833f 0x114c3ab85609ebf 0x16d46de85bc9ec3))) (q (q (w 0x24ce1e189329ec7 0x23327b2c3351049 0x3fc41b4e939d26 0x2ae46674f67910e) (w 0x3cc3fc4ccf88fe 0x3da67ae8491110e 0x3d8c33cc63f0cf1 0x2ca468e8f669ed7)) (q (w 0x123c52f8491091e 0x14b420d8dac9a3b 0x32741af4f6d8a52 0x3845b04c9d973e) (w 0x3d067a08b5496c3 0x2bd27b7c587199d 0x24724c8c5731322 0x223257ac88914d6))))) (q (q (q (q (w 0x177c5494f718662 0x148674985209527 0x3dce3ee85730fa9 0xa5406c80cf02fd) (w 0x1f640d7897a819f 0x6be43488ff1172 0x9d612c80b504e9 0x1f727bacaad01ad)) (q (w 0x2468d4f778382 0xf541ee85a49a37 0x86410a855c87ab 0x9462ec82509ef3) (w 0x3dee69d83eb15f5 0x1eb249ac3591269 0x140c6f84f7d8a76 0xf8c4e980d69be3))) (q (q (w 0x3dfe2ee868509fa 0x83a7c0cb2f01ad 0x3e042308ab50596 0x28a46b586430d06) (w 0x16245d48a930ada 0x3dfc1af8c8d06f2 0x3a1a2c4c9f91476 0x6ec3f04a938e0e)) (q (w 0x14cc44f41bf837e 0x347c44447e19142 0x3a1e7088c8c9a3f 0x3dfe6248f1306bd) (w 0x114c2d187571c49 0xd9c7a184070dae 0x3e0609a81768b47 0x65a7c1c4611731)))) (q (q (q (w 0x2e6c5c141979dce 0x86c6c04b838ba2 0x3a225cdc9dd1a76 0xe9454c4ee78ae6) (w 0x18ec5f98e2a9f0b 0x3e260dd89d69f0f 0x16d62da89990b79 0x13524ccccf71be9)) (q (w 0x118421e827707d2 0x13947564df58736 0x24c08581a09f17 0x5945fb89889f1b) (w 0x3e3e1aa8cc108b6 0x25ea49cc5711271 0x38bc1294f9180f2 0x245c18c881684a7))) (q (q (w 0x240c6b388d69f27 0x235e2a5854511ce 0x20ea473ca511ae1 0x3b7a6b3c7d900f2) (w 0x2bc0be4f959326 0x33145f940af8162 0x2c615482a70f72 0x3cb2662c63b1cd1)) (q (w 0xf943804e699572 0x18ec734867f07d6 0x24058829517e6 0x97419740b19456) (w 0x68c4128f450066 0xed41f38e530a82 0xcc405883350e02 0x44417882cd0506)))))) (q (q (q (q (q (w 0xcd44128d3c84bb 0x298212ec25d0862 0x3e443454431876e 0xf9c7a285409cd3) (w 0x2d042cc842f0e02 0xcc472983530a72 0xedc4c187008b33 0xa9c11e86650b32)) (q (w 0x312c0f581ef0552 0xcd4004825d052a 0x44416680b1000e 0x28ac5f9833105e2) (w 0xfa479640b185e2 0x28ac0588bf304bb 0x1e145f940b185e2 0x2c401780271b6a))) (q (q (w 0x124c0788806805f 0x254058c41306c2 0x2f344bb84170f8e 0xbc44b88a30fd6) (w 0xcc44b489c10e62 0xa562c38ca081e3 0x303420b87310161 0x20a40ca8075179a)) (q (w 0xcc444b87eb00e2 0x2e1459a40b1805e 0x188a154cca10ae2 0x36d41af845b0c7a) (w 0x16341c080250592 0x1ff2164cca10a9e 0xaa4178c83b1822 0x2ae474884d9026a)))) (q (q (q (w 0x105c1af845b0956 0x10fc51c8db5112e 0x328419a854f0b1a 0xb2414a83310702) (w 0x228c59087c68553 0xd7c2558e910b33 0x2e3c17847858662 0xbc74882cd059e)) (q (w 0x135420b81350c3a 0x9741da870109b6 0x2547c188970f0a 0x16345a082c90552) (w 0x8342a78571052a 0x9766508331066a 0x5945fb8c4b1efd 0xe04533809b162a))) (q (q (w 0x32842a7858d0662 0xaa65a0825d0a72 0xb3411e81ef019d 0x12a40e5898307da) (w 0xaa422b835f0cc6 0x940b28bf71312 0xcc456d80950136 0x97429c8a67162a)) (q (w 0x2d041c0820d000e 0x32842a782950b1a 0x4646298be8819f 0x4665a0820d000e) (w 0x2c20b2c3351d21 0xbc74889690d46 0x33c08c80b1866a 0x9452a40cf852a))))) (q (q (q (q (w 0x3a40bf86b6804b 0x1ea41988b391ca6 0xf9c0b28ca30a7a 0x72c1da8c8707ca) (w 0x12942208acb0136 0x345c3808c070952 0xdfc5618a1119d6 0x2468680b1023a)) (q (w 0xb3c64740b1819e 0x12a451581650a5a 0x2c42178417180e 0x59469e80b08233) (w 0x1662058c119005e 0xb3421186650ae2 0x2d14753826a8233 0x361c08c86a503ee))) (q (q (w 0xcd4230897d0d16 0x3c408e8ac30662 0x1f4a067c0cf0162 0xed41af8ed50856) (w 0x105c38080cf17d2 0x3c4252811d1422 0x33e5778bcd0162 0x3c404a811d19d5)) (q (w 0x3c45778a2a81e3 0xba058c0b1019e 0xbe05881650952 0x25544ca8a4d1a1d) (w 0xcd441a8033012a 0x2c60888a110346 0x2efa067c2e91cb1 0x2d44ca80e708fe)))) (q (q (q (w 0x3c661d806b04ae 0xc40738377095d 0x3c4005820705da 0xcd476c8835019e) (w 0x3d9404a80330162 0x2c6088802f0346 0x3482078ca5d0e69 0x47456141119462)) (q (w 0x2c605881648233 0x5961e28c5d0b71 0xee40328c5d00bd 0x1672032c0911566) (w 0x26020e5c3a30456 0xcec5b2870d0c66 0x17cc2be8eeb0dea 0x258a103ceeb0ef2))) (q (q (w 0x363c511815902be 0x325c3d2862284bb 0x51c04781a0852b 0x35b46b589dc8553) (w 0x29fc2fd87f08593 0x33aa174c37d188a 0x29fc24e8c710056 0xbc66da835e85db)) (q (w 0x10346b08be318e5 0xdde55c80d706fa 0x77423281171601 0x153475b809b0132) (w 0xaa60e182a88137 0xbc61be8a9505e1 0x188c2b180d5093d 0x3a621d1c65f0c3e))))))))) (q (q (q (q (q (q (q (q (w 0x1dac6364423947e 0x35d22ccc7b512da 0x2af460346638a02 0x38b47198f468d6f) (w 0xc942ef86848e6b 0x22945738f708f0b 0xb5c5b447a58ffe 0x38b462887348fa7)) (q (w 0x138420d870c8e6b 0x27047108d87179a 0xb8c5b447f192d2 0x1024198829285c7) (w 0x60403580e101ca 0x3c440e381550306 0x1a32204c1551982 0xb5434a81a7026e))) (q (q (w 0x102440e83151ee2 0x25a435187a5120a 0x2da46a2829f061e 0x233c042807f00ea) (w 0x22ec345897b0116 0x2294481886d1d7a 0x78410a8daa834f 0x31426544098da2)) (q (w 0x33bc34c87ff92d6 0x167c20883a50812 0x1ed44ec89690e76 0x10fc2548c1c8813) (w 0x3d407b888d11c2 0x241409e896b01d6 0x1e9647887a51d7a 0x99c2f985a10991)))) (q (q (q (w 0x85410c84e70276 0x102448d81e1063a 0x276451789690e76 0x2da46a2829f0f6a) (w 0x233c042807f00ea 0x22ec345897b0116 0x1bc4481886d1d7a 0x1c342708d86842b)) (q (w 0x22ec12585f5084e 0x1ed45178d451206 0xc7675e8eeb1c26 0x270418e8f4f0429) (w 0x1fc34d88f112d2 0x69c3d28ded010a 0x17b403a808b119e 0x3af445d868b12f6))) (q (q (w 0x3af469e886d1206 0x1cec09e87fe834f 0x3af45e6421592d2 0x1cd460d88a4863b) (w 0x13944948bb5124e 0x1cc40d3892114da 0x14a426f84531296 0x102675e89691382)) (q (w 0x7ec29b824b0b51 0x244c2af855b04ca 0xe4420488e106fa 0x14a41ed842d069e) (w 0x1d443c987230e4e 0x2846f6868d000a 0x114c3ab89691382 0xe941fb87b50ed6))))) (q (q (q (q (w 0x10dc20983610822 0x351414f81a71242 0x25ec042807f16d2 0x21b475e868b1176) (w 0x124a18ec31d1206 0x1d3c68b88e101ee 0x2fc10a88f113ce 0x25a43988ebd063a)) (q (w 0x104c1b08411074a 0x69e0d38921086e 0x21b40d3807512f5 0x1a2c75e89031176) (w 0xc7678884da834f 0x69c467808b12f5 0x240c45d886d0d16 0x281420141a79d7a))) (q (q (w 0x137426c83a509be 0x1d0479c84d4869f 0x64c39086b5074a 0x39a21a7c34f026a) (w 0x3af448188bb10da 0x289a0d3c1a70fb6 0x69c41e4409874a 0xf761ee85cc834f)) (q (w 0x1b6a216c4550d09 0xbcc1594455883e 0x156e7828f348567 0x29ea2afc4bd1259) (w 0x161c3b945a189be 0x1bc65b289be8b9b 0x1e1a2adc55b1be5 0x89c652472186ea)))) (q (q (q (w 0xd4c2ee85e88e47 0x1d3e69381908e6b 0x2b23b9c53118e9 0x1e4c62b40ad8c56) (w 0x1e961878c328f0f 0x17445ed8ad10969 0x1f6e67481a6896b 0x138e27084e310a9)) (q (w 0xe9a2afc55f0a4d 0xfec20383ab1182 0x106429288550d8e 0x27043ac855f0836) (w 0x11244b487b50e76 0x3b4a1d3c3670886 0x69a1fdce910666 0x16ec0d3455f998a))) (q (q (w 0x1e363c681a68b77 0x1ee3e2807b10f9 0x1ffe3fe80f31115 0x69a40ec3611c15) (w 0x2eb455f46278c4e 0x1834313483d8c02 0x159a436c4410a62 0x26ec0d3488d9c6a)) (q (w 0x22ee06b87a8914b 0xe72460c58d1c1d 0xe762b284130bf6 0x17da2fdcd1b034d) (w 0x3bac3bc857d083a 0x5de0458176883b 0x228a009c1c10025 0x22a445088951a26)))))) (q (q (q (q (q (w 0x23866ae8918919f 0x2c6a478c62b15c9 0x100a274c4e90b8e 0x1f43e3490395da) (w 0x244e50081a6920b 0x69a48dc53b0cf1 0xa0c0d3446188c2 0xa1e14381a68507)) (q (w 0x69a31fc63f034d 0x18840d346438c86 0x187e30f81a68c43 0x69a311c623034d) (w 0x181c327453b8a76 0x194630386508c9f 0x14e2490c9a9034d 0x18640d345398c0e))) (q (q (w 0x187630e81a68c33 0xa4a30bc617034d 0x181c23642938c0e 0x18ee31d81a688db) (w 0x69a320c641034d 0x117c0d3445b88b6 0x11ae303846a88bf 0x69a233c467034d)) (q (w 0x181c148446588ca 0x18f631e81a68523 0x69a146c28d034d 0x2ab40d3428b8516) (w 0x14fe303853e924f 0x69a494c607150d 0x2d440d3492d95b2 0x1ea63d481a692ef)))) (q (q (q (w 0x69a4d4cb47034d 0x2edc0d349bb9762 0x254e4a981a6937f 0x69a500cad7034d) (w 0x29240d34a05963a 0x288e63f81a69423 0x2fba518cbb3034d 0x30e40d34a3f8c0e)) (q (w 0x29563038bde9493 0x69a543cc41034d 0x181c5d34a959902 0x2b2e3038b94955b) (w 0x69a4c5c98b034d 0x33dc0d34ad199ea 0x189631281a695af 0x69a56ccc15034d))) (q (q (w 0x2a440d3496392c6 0x2bb65be81a69523 0x69a58acd03034d 0x34040d349b99372) (w 0x1936303864c963b 0x69a590cbe3034d 0x194c0d349ff93fe 0x2cf659e81a68ca7)) (q (w 0x69a5a2cd73034d 0x181c6b4487390e6 0x1e0e3c181a6968f 0x69a410c821034d) (w 0x181c6bc4b519772 0x2e163038cb496fb 0x69a5c7cd83034d 0x35fc0d346e58dca))))) (q (q (q (q (w 0x2e9e61681a6972b 0x69a5d8cd91034d 0xa140d34bb39b1e 0x2ede6ec81a6850b) (w 0x69a5dcce01034d 0x373c0d34b399672 0x2f8e6f481a697bf 0x69a5f7cce5034d)) (q (w 0x181c6f04c119b6e 0x307675081a6982b 0x2f622cbc597034d 0x33c40d34bd98c0e) (w 0x30ae61581a6985b 0x165222cc459034d 0x181c67c45958c0e 0x30e63038e109867))) (q (q (w 0x69a5f8c60717e1 0x181c5f4478f8f1e 0x2aae3038aaa97d3 0x69a3d6c7ad034d) (w 0x37540d340d781ae 0x314676381a69883 0x38c24e3c9c7034d 0x3a340d34c538c0e)) (q (w 0x217642e81a698bb 0x69a636ce0d034d 0x5ec0d34c7199e6 0x261e303898682f7) (w 0x69a625c6071895 0x29140d342eb85d6 0x31ce3038dd2948b 0x69a63ac6071945)))) (q (q (q (w 0x1b240d34c7f9bba 0x320674d81a68d93 0x67a63ecc7d034d 0x3d4c0d3419f8c0e) (w 0x24c649881a6992f 0x69a650cf75034d 0x19e40d34ca39eb6 0x329679f81a68cf3)) (q (w 0x69a65acf2f034d 0xddc0d34cc59ed6 0x16262c481a686ef 0x69a672cdf1034d) (w 0x9740d34ce99f0e 0x33c67be81a684bb 0x69a4ccc999034d 0xa540d3409b8136))) (q (q (w 0x235e30388d6852b 0x372679cdf5034d 0x3a8c0d340dd8c0e 0x33de7c781a699eb) (w 0x69a303c6071d0d 0x3e0c0d343a38746 0x33fe67f81a699f3 0x69a664ccc9034d)) (q (w 0x246c0d348bb9176 0x246e0e38a20834f 0x2da2510c62b0cb1 0x1640c24d0199c6) (w 0x1a0c2ee89de830b 0x36ea4efc1f30d0a 0x1a2a681c7b50a66 0xdec44f4d0d9b52))))))) (q (q (q (q (q (q (w 0x5a40c14d0f9142 0x15cc65f4d1b819a 0x17d46cc85f29a4f 0x290e03a8a429abb) (w 0x228444f8e8910f1 0x25764ae8d869ad3 0x2c1a6b9c79108e5 0x2fd444a4b07883e)) (q (w 0x2fd443e4d799146 0x20640d488389aff 0x360e31489809033 0x22446c7cce31449) (w 0x20240dd8f109b23 0x36a64a088089b33 0x35fa6dbcce314f5 0x30dc4458497081a))) (q (q (w 0x1a142ee83eb07ca 0x36ee7018885180e 0x36ec6e7c5111101 0x12a43f481b51b32) (w 0x25044484dd39012 0x12a43f481b51ba6 0x2be420941b59012 0x10ac43e87c506fa)) (q (w 0x1fa26e9c41717ea 0x222c61c89550d7a 0x34fc7758bcd1ba6 0x13d427388911102) (w 0x366440488851b0e 0x20240dd81b5111e 0x22144aa8db68d7b 0x18a43d24d3f911e)))) (q (q (q (w 0x3bac4c28d450ef2 0x224469f8acb1116 0x1af444381bb1b52 0x20246cc81b5111e) (w 0x6ec5ba41b590f2 0x1e9657188088d7b 0x28fa69fc3531d51 0x1a0a6cccaf108ee)) (q (w 0x36a626f84811956 0x28b42d285691a3d 0xd7c64a83a5072a 0x1dac6cc8da914aa) (w 0x14e434587b50dfe 0x2ab463085bf1112 0x137c0da88851926 0x105c40484e71102))) (q (q (w 0x347c54c45698a5a 0xd7c1d28c0b14ea 0x2224625888514aa 0x32ac6eb4a758a72) (w 0x1ed437a876b14ea 0x22146258f7f1dd6 0x347c6974a75836a 0x30cc3ab8b5b110e)) (q (w 0x744418d9908a6 0x21f432a888b036a 0x2ab66688c8c9533 0x106c38487631531) (w 0x21ec4418a7510fa 0x15a455684ef09e6 0x220429684171116 0x221426f880909ce))))) (q (q (q (q (w 0x15a6701868489e7 0x347c1d285a50b7e 0x2e1c1aa8c0b14aa 0x222462585ed110a) (w 0x29d63da876b0a72 0xb8434e83151a89 0x29d44478b6905ca 0x21f47228c4b1efe)) (q (w 0x14b427985e3084e 0x221443d88431106 0x139c44084df036a 0x20240dd8e9d1012) (w 0xeec27e8a54836b 0xbbc40444f386b2 0x11dc52a41b5836a 0x1e9444842ef89aa))) (q (q (w 0x363c44741b5836a 0x223c6a58d908f4b 0x314c23580e9180e 0x6041f380d106be) (w 0x6d40aa88850306 0x361463b40d188ee 0xf9c60340e9803a 0x224476b817f0f4a)) (q (w 0x11dc0688327063e 0x5544428d751a92 0x6b40748f11036a 0x3460da81550fd2) (w 0x60c18781b31a89 0x129c27f8c5b07ce 0x6d40aa888512aa 0xb3c51240e981a2)))) (q (q (q (w 0xe8467e81331122 0x11dc23584af01c2 0x31dc26f80eb1a92 0x740da81551b0e) (w 0x3440d984af911e 0xf9c4a34a7581d2 0x2af427f8c5b08d6 0x29d45f984ad0956)) (q (w 0x22140aa80d101d2 0x10c78d40d1836a 0x138c346813f0326 0x3f45e68d87071a) (w 0x1cec3518f4101ee 0x23640d980e992d2 0x220c00e89690e62 0x2204413887b1086))) (q (q (w 0x2be409680b494eb 0x1f1403680cd030e 0x222c2f18c9110fa 0x105c26f8cdd1596) (w 0x2c3c5e68d871122 0x12a44b489c10366 0x6d44428a7512aa 0x2e5a066c881104e)) (q (w 0xd6469f806d1836 0x314c6a5412d864e 0x25ac0758eb49533 0x31d454c8181026a) (w 0x344259832701c6 0x22141af87e9035a 0x120449481b5025a 0x137c0da83270d06)))))) (q (q (q (q (q (w 0x2a640968c069533 0x740da888509be 0x34444087e9097e 0x4b63f481ad1b0e) (w 0x1a1460d83f3172d 0xc9c60384a10a0a 0xac40f7804c87e7 0x34fc78886831252)) (q (w 0x2214193812d07e6 0x12fc00e81ad036a 0x395406888810fd2 0x220406687e9035a) (w 0x3c42026c82701a2 0x13443c40cd8366 0x2d4030810c809b 0x27ec42b40d18342))) (q (q (w 0x337c4a38844825b 0x29e053808f0126 0x49e05381270341 0x221409381751475) (w 0x32641118132824f 0x3924194832b021a 0x29c0598127030e 0x6840bc8a3a824f)) (q (w 0x29c0938061021a 0x88c15640a7910a 0x5e408681330d06 0x2d4068806102e6) (w 0x2642068c0a70176 0x15b44458887083e 0x2b4c301888f003a 0x874114806d12aa)))) (q (q (q (w 0x32640bf822305ea 0x393c72d80e11cc2 0x21f40868cdf108a 0x1d404b808f0126) (w 0x29e44280a701a2 0x337c7278e5b1931 0x29e0538033006e 0x3461ac8487156d)) (q (w 0xbe2086c257065d 0x139469141278556 0x5ce3348d228267 0xe440bac2191ca1) (w 0x2da42f98d870bea 0x5e677587791a8a 0x325c41082570cf9 0x8a62ef81f1035b))) (q (q (w 0x229c1998e69107d 0x22f448388710fba 0x140413786b1098e 0x7c44f985df175a) (w 0x30843588caa8557 0x1a140f88e4d180a 0x1bfc2ef8a110556 0x177c0f881ad0d16)) (q (w 0xaae21d8c2e835b 0xaac156c6b11e21 0x177c0f889f30b22 0xadc30842f58a02) (w 0xbd432f8c3087e7 0xbd434282570bfe 0x236c35e42f58bbe 0xc9418782b51016))))) (q (q (q (q (w 0x6b417a8b470656 0xbd60dd881e835b 0x2d1a243c32b168d 0xd7c1cf860504ae) (w 0x7c455c847f1926 0x7bc4948c310bbe 0x1af603a89f08cfb 0x3ddc2ef8d830d01)) (q (w 0x9bc2ef883c90af 0x6fa42bc857107b 0xa5431180d501a2 0x3014320867f08f2) (w 0xcac17c86b11a0a 0xad433e8857064a 0x177c0f881e903de 0x25540df40d18346))) (q (q (w 0x7c43588d050872 0x17a214ac32b0bbe 0xddc3208a5d175e 0x2d1c342868101ae) (w 0xa5417cc5df03e2 0x14f2068c1ad01a2 0x37ac5a38bdf0b72 0x6845cf805500ae)) (q (w 0x51c033828f0306 0x177c0f881ef0666 0x19c41e86b080cf 0xbe40f481e5041e) (w 0x19e15a81a3035a 0x1ac14ac2d905e9 0x9bc2ad824304c6 0xccc00685df03e2)))) (q (q (q (w 0x2adc0c0424381a2 0x1ac4070814500de 0x296416781f10486 0x3ab2037c1a301a2) (w 0x2e7c6a987cb0842 0x38ec3588c2109be 0x90e06882b503e2 0xcc61d833302cd)) (q (w 0x90c1378f8d0126 0x6b40378067000e 0x19e06881a314b2 0x2cc05c8039157d) (w 0x177c137808f00c6 0x18c0e08e3a80c7 0x19c085810503ca 0xad40d180d114b2))) (q (q (w 0x3440d98f4880c7 0xa52031c063056a 0x18e03180d10656 0xccc033c1bb1015) (w 0x1644155406f9db2 0x2e45cf8c208173 0x2fca05cc5df03e2 0x2e40e68c210a0a)) (q (w 0x18e03181f100de 0x1be0318f111841 0x25aa068c4490c25 0x2584239410b81fe) (w 0x1b0c34e87910eca 0x2da40f2c2d105aa 0x98e254801c8487 0x1a1214ac4df1a45)))))))) (q (q (q (q (q (q (q (w 0x18c6a242ab98ce 0xbd646d8b6880c7 0x9bc15642f9856a 0x121428483e90c02) (w 0x1bc34281ad0d02 0x18e2ef8063061e 0x1be137806b0179 0x1d843c986371739)) (q (w 0x110c1d386c50e12 0x3bbc3cc84190892 0x3bac756871f1db6 0x34e414b896917ce) (w 0x20ac41985ed0cce 0x20941c588311046 0x3a442538f4d17b6 0x3c7428084df145a))) (q (q (w 0xd7c748803900de 0x20942818c050a0a 0x20d40d981a31db2 0x1c54689e4835b) (w 0xdde0dd8816855b 0x222c4cc89550c35 0x22144f984fd17b6 0x137c29487451296)) (q (w 0x3545d943a7825a 0x10e64b1878d0f5a 0x2554603867b111d 0x22145a28629025a) (w 0x136426f8abd0a7a 0x5ec5a2444388c2 0x5ee44284390f1a 0x140e44284610d6d)))) (q (q (q (w 0x8c03d81c90169 0x3ac03a849f1586 0x209c09681910326 0x14a43a0815f0d6a) (w 0x2c741f483f10952 0x4d40aa81630a1e 0x118409689770a06 0x280426f88850872)) (q (w 0x1afc075819080f7 0x14a427e874d1af6 0x4b40af882700f6 0x137c442843908c2) (w 0x15ac1d3844280f7 0x2ecc5d88ab5005a 0x28042818977110a 0xab4221402d88c2))) (q (q (w 0x2af401688450e96 0x10e43c6828d08c2 0x1ea016ca01110a 0xb60bd802d026a) (w 0x222c27a841f0a2d 0x12e43d48b5b1122 0x3ac0898827025a 0x21f429e8383093e)) (q (w 0x30dc1da83bb07c2 0x3144016835306b2 0x352440484d9026a 0x256203dc46114b6) (w 0x14ec5788a39082e 0x22420afc4d9026a 0x222c3a08c8d16da 0x21f462a89a30d6a))))) (q (q (q (q (w 0x3ac0af853d0782 0x33e4628802d025a 0x296c4138d491012 0x1ee442807b08c2) (w 0xd8443e89c91411 0x209c03d849f1586 0x31441d2812d14b6 0x21e423084d9026a)) (q (w 0x17f4583888a80f7 0xed443e83870ac6 0x12044c6835f186e 0x127c3118361072a) (w 0x1ec42280d301b2 0x314426c83a500b6 0xb42308885025a 0x137c0968d86805b))) (q (q (w 0x11c47ae402d805a 0x24cc67d884480f7 0x35d443c415f910a 0x5ee1da81b509fe) (w 0xed4217870102bd 0x57e0da835309fe 0x221460389550f49 0x19a46d88d488393)) (q (w 0x311c1d285a510f2 0x137c3c587690392 0x347c6c384530f62 0x3dfc44481b5025a) (w 0x2e720e4c88502be 0xe4438482ad8ec6 0xf6c276894b0cae 0x35bc6c38453179a)))) (q (q (q (w 0x220c2aa872d111e 0x222c333812d10f6 0x34f40e443878a72 0x222c0af8f7f070e) (w 0x34f20afc885025a 0x352443c41c9825a 0x22140da835f08ee 0xe560968d8709be)) (q (w 0x347c68180490b49 0x1c542e08889110e 0x302c76888551116 0x21ec44183550716) (w 0x14e4444887d0cce 0x72443e8f7f072a 0x1ec43b48bcd07b6 0x22046c384ed110a))) (q (q (w 0x3942024c12d161e 0x210c441833f05c6 0x3bac37a812d10f6 0x2f346c380490836) (w 0x22145f987e9025a 0x2e4422284f68093 0x21ec44188871ed2 0x222c64685391d5e)) (q (w 0x5ac1fb841f0836 0x745f983db036a 0xe564488885180e 0x2bec2c385391119) (w 0x22440e48885191a 0x14e470b43a78092 0x10be1b0858a87c3 0x220425f8519104e)))))) (q (q (q (q (q (w 0x1f141f084439efe 0x7241d3888b0856 0x1fa4603801d09be 0x21f4448888517e6) (w 0x114c4f48049072a 0xe9e0968d87179a 0x301c00e81c90885 0x21f44428bf30fd2)) (q (w 0x114c4f48049072a 0xf860968d87179a 0x110e44284bb1c71 0x1116222847515c9) (w 0x13dc38484490f0d 0x1f141f08d1f088a 0x21ec44184270856 0x361c1ed81b502d6))) (q (q (w 0x114c3c5812d179a 0x2214603801d0caa 0xd921f0c3a70092 0x111427b83658722) (w 0x222c64684431a3e 0x21f41d3888707c2 0x740248891072a 0x221443d8883180e)) (q (w 0xf6c0e481b502d6 0x27a40968bcd1b0e 0x9fa024c4530eae 0x2b943088299089a) (w 0x1c246b78a250dc2 0x347c222836509ee 0x5ac43d8883110e 0x2f346c383db036a)))) (q (q (q (w 0x114c3c58757025a 0x39440564365911e 0x8643848763173a 0x35bc51286570722) (w 0x21ec421888309da 0xdc21cac88f07b6 0x2cbc00e83718892 0xe9e25d855510fa)) (q (w 0x22421f0ccd11871 0x361c26f83e1070e 0x2fd44458bcd082e 0x35bc15643e1825a) (w 0x223c43d888309e2 0x11165d48d988887 0x110c27b846f06be 0x155429c83e10092))) (q (q (w 0x221443d888307ee 0x137c0da816b1102 0x361c1ed84531296 0x4b45e68bf51116) (w 0x29fc11082ec87c3 0x3d7c5ce4481988a 0xe9a23ac47508e2 0x11d427b88550e0a)) (q (w 0x27a41ed8481003a 0x114c5e681c91296 0x199c64685391b0e 0x4b443d88830aaa) (w 0x21f40da816b110a 0x252c22143a78bda 0xe9c4488d8708a6 0x223c09685550bda))))) (q (q (q (q (w 0x3dfc1ca8888874f 0x22142aa8b0f1102 0x4b45e68d8710fa 0x11d602484531296) (w 0x71c44084af10f1 0x2f3421587c50966 0x12be096888b036a 0x12bc271870506e1)) (q (w 0x361c43d8883003a 0x2f34213845313d2 0x138a257c88b025a 0x2204076813f0d1a) (w 0x209c7bf896d0326 0x1fa429c80bf00ea 0x3aac6e984130b16 0x1f14257837d12aa))) (q (q (w 0x124351842b084e 0x361c4b48bcd0392 0x21ec42188830aaa 0x222c43e8885025a) (w 0xca460a888081db 0x387c00e8c990a32 0x14e424387c50902 0x32341c58429071a)) (q (w 0x3b44f48891074e 0x114c5e6804908ea 0x6d4442812d10fa 0x4b45dd83e081db) (w 0x110c44841c981da 0x7244a5841b191a 0x361c2298bcd0092 0x221409685550976)))) (q (q (q (w 0x23620e4c5ed01da 0x255478543a781d2 0x27ec41383a7003a 0x3bac02489e90dea) (w 0x210c441888108a6 0xe9e442812d10f6 0x18b44b8839109ed 0x21ec44187a519c6)) (q (w 0x114c4a581b502d6 0x4b46c38bcd07b6 0x22144aa83e1911e 0x10a602483a70976) (w 0x3b60768f7f06c9 0x71c3e2842110fa 0x10a400e84b3009a 0xe9c25d81b5110a))) (q (q (w 0xd96024812d179a 0x12ec44283f701d9 0x1362076c049074e 0x222c0e488871b9a) (w 0x74076887d17ea 0x361c26f888512aa 0x52c22989e9025a 0xf841d38365036a)) (q (w 0x1261d384bb0092 0x92c10c829f0ddd 0x2cb41a0833f166a 0x28bc3a686ff083e) (w 0x29d2076c5e30e8e 0xc9c3428c330666 0x21e402481b50a0a 0x29c02641c99122))))))) (q (q (q (q (q (w 0x34fc0da8505038e 0x220c076404d8092 0x1692053c12d1086 0x1ec43b48ae5097a) (w 0x4b46dd88811b0e 0x347c44485bf0c52 0x2de4053887d13a6 0xd4c1ac8c9d1116)) (q (w 0xf940e4816b110a 0xc9c34285d707d6 0x22440da850510f2 0x1343e240a78092) (w 0x222c0538bcd0856 0x224443c8327193a 0xd4c0da8885025a 0xe52026c04906b2))) (q (q (w 0xd4439384510a66 0x223c4a586570722 0x21ec1e98883179a 0x361c27684530f16) (w 0x122c0968b0f1ade 0x32ea053c0491926 0x29c44485350e0e 0x1d4439384510a62)) (q (w 0x195c1c884f106a2 0x2204276894b0f16 0x2c3c6c38453179a 0x223c6498d6f0916) (w 0xf4c096887b1106 0x35fa053c04d0092 0x2c3c440804902f6 0x347a0bdc12d009a)))) (q (q (q (w 0x1242988707070e 0x4b40268b0f1102 0x221a0e4c17b1116 0x1954444838717f2) (w 0x114c3c58757014e 0x1d8c0e487b10ed2 0x106c1a8872709e2 0x22040bd815f10fa)) (q (w 0x13b44418bcd161e 0xf4c026812d1b0e 0xfd2053c87b0092 0x1b405383bb0ba6) (w 0x57c43e84210f8a 0x137c20b817b1116 0x2c3c6c38bcd1102 0x13402481b5025a))) (q (q (w 0x13615382908093 0x25a2053ced31af1 0x3bdc553415f9e7a 0x6d64e1852882f7) (w 0x19620e4c5c11a05 0x92411942918af6 0x23e41008d0c86a3 0x7b42a7854d17f6)) (q (w 0xd9644281f103e6 0x20d41b28aef0fcd 0x1e0c36482790666 0x28921b2c54d0aa6) (w 0xd9419889091cda 0x7cc0f881ed10ee 0xe1e1878a1e86cb 0x7c40f68273015e))))) (q (q (w 0xb3c591881502aa 0x28ac2fe8d25025e 0x153c19883651d0a 0x7c40f688770aa2) (w 0xccc41a40af83e6 0x17f420b813306cb 0x7b443b85510a9e 0x2bc47481f303e2)) (w 0x6ec70140af913a 0x22744fc8327102a 0xaf815e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413281),(14,14362787926),(18,114363102060679),(22,986406528108871734),(23,136903090692231),(26,136904768463029),(29,128103306305670),(36,12214755382),(38,851282596369686643),(49,139104395567159),(50,936862535705043083),(51,12483526689),(55,72845455256526777952116872),(56,963872585443115031),(57,414381199000682528),(61,12618036868312082325583),(67,1825612478803387970104063732891663),(77,69823841872944780985753714),(79,510079659085119510680716787846),(82,995409880751382726),(83,131955221282968),(84,58830449360938),(86,4612231017211802509372),(87,1974501),(88,113811735502881),(92,9335174030107010637969),(102,1810463),(103,55315034689386229911437448),(104,522480784801194034),(107,995415378846400626),(110,950359589014364275),(111,64987511238522682488291475),(113,8117409665079062012051),(116,2332724719934071624302412618268703),(118,37480869822617558502866972),(120,5030634339535196795101708847538374),(133,391843406298734618),(134,1135011022429913265),(136,8707921659766699933834),(138,126456119214201),(140,968389382498607239),(146,359),(147,1116996623853338792),(148,282280554353289553171869614098),(150,12214255649),(153,68725584298016),(160,163418362162067680691423887366),(161,222849155601896803509655912454),(164,842260551895662625),(171,8080583716077746520086),(173,842260002139848737),(175,47834259308566),(178,1062978718636040331),(184,66800826086393288456257672),(185,563014282167058464),(186,2535561198091285641910035719594018),(187,43432857034778),(188,37783101313561559835099168),(189,563012083009683516),(194,8117414163180929843339),(200,1288047087694594070),(201,1288047087694594062),(202,1288047087694561294),(203,17044175241230),(204,202324166189164),(205,127008760782983),(206,113808983597131),(207,8080637785666051260531),(210,10551785325185745502233),(211,1121525515335147634),(213,30238650343438),(214,1139543211708235809),(215,15975961310915394265102),(218,21542699040),(219,9335137983717805637662),(220,1139547610761617589),(222,614090803521047510010643480606),(223,10470228001),(228,4612203994514123972650),(229,136355549880457),(230,10201727009),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,92918531571846),(242,33801217365467661710479232388333880489371964375074),(243,99515601338502),(250,194621209362531),(253,255045873673483131460744527882),(254,11437526317883373985814),(258,10847144912192706764806),(259,20771641885508445931559944650437754914),(263,100066833784966),(264,126455112851590),(266,409868250168680467),(267,7302553858654636807934968194465862),(274,1139531116678127770),(276,9335174030110097776754),(281,1342130966025822218),(286,102266125508746),(287,128655344107691),(288,128654404575370),(289,33801217365467661710479232388333880488271714467872),(296,1139539913509404845),(297,70729835063185730297741448),(302,571997215002205999137251573874),(305,136901412724822),(314,72543223819644666194804872),(315,941365585442832528),(319,1378131176279400466),(320,1378164161628233746),(321,100617462112370),(322,1139534963089514610),(323,99517816004722),(324,1058472916629209118),(325,100617327632498),(326,102816350888050),(327,837769598330101906),(328,13872496542763081728041),(329,819754100241612915),(330,14831714336),(336,1085494517749383337),(340,716158662482206859),(341,9335115470669350404252),(342,122115380277620310331408456),(345,75264635128894884081246356),(356,75264524642111064458494120),(357,8892371093253520957623),(361,123617129618052973334986786),(365,8855491084563197567006),(366,1117024662808625184),(369,2751725593),(372,72846304045475188767637681),(373,9187564043223428407410),(374,69823878815974173573562536),(375,990912328907702387),(376,69823399137573463825432678),(378,136351925583904),(380,136351924543520),(383,9335156003616356540603),(384,1058466322915647630),(389,65894353330339971014918343),(392,8670960626971792859293),(398,120410080493600),(406,856725236946700783730016108570),(414,1441184869798633497),(423,66196436616743308373516302),(424,1342132619454013450),(427,14430052505),(429,50583642456090),(430,9298244509318241820880),(433,297137346941367964621597106216),(434,15369461793),(436,12619077196526933065735),(439,12027664488512367419398),(440,846849518568709254457546358856),(443,126454307012641),(445,517972787932479526),(451,1548344),(457,8560329705974331482318),(462,614088083290492036487918715022),(465,75264229494198740293148786),(471,12483543073),(472,12175256455500821782538),(473,12175328513094859710474),(484,1053962173599563979),(490,1630361895557537869),(494,2515288693821595278891962281033762),(505,111829918476946136319320103),(509,1245217),(512,465561775529117575924014466722377843097634),(513,1504246261309063182),(514,1504246261309030414),(515,1504245711217672206),(516,1558357079889764378),(517,69823878784447326914224270),(526,66528037429321),(529,8670996659618042208442),(534,9335043406478376927403),(535,936862532618035271),(536,8670987641972487307402),(540,68917110632761708053446770),(543,8523422700980246069390),(546,40047740028864455738314098913498964083),(553,420),(554,563012081130143773),(556,1139528917520367730),(557,120410819158130),(559,117112149532786),(560,120410953375858),(562,118211661160562),(563,120410684416114),(565,963886882650996851),(566,981901281160478835),(569,921139219441970303187357696050),(580,12282216481),(583,188022327492678),(584,188022327492630),(585,188022327394326),(586,1540278906820018198),(590,8523413693780991590534),(601,16644751512),(602,9335169526511544483992),(603,7626493056676983223124225614741570),(607,50033617788953),(610,1558296054712647754),(611,8120623136),(612,1558296054712582170),(613,1558295504352788506),(616,128657693171867),(625,14315123812294747291714),(628,563013732679770189),(632,14942425704639981224002),(633,9335110967620351402099),(635,2515266406971510306941989988876316),(645,76473708761182573486997692),(646,1585329197415661585),(648,6107168797),(649,1585335794150318160),(650,12550635553),(652,1540294300586926150),(653,8633913946610403524687),(654,12322888959833657655327),(655,6107160605),(656,4868347819558284349343113641451546),(657,43432857034774),(659,23623073872),(660,23623073824),(661,193520221159456),(662,23622975520),(663,98416425255046),(667,194621209395299),(668,15705333875),(669,129208120270962),(670,15705358563),(671,15436898419),(672,138553096355872),(685,9335137998015148032176),(687,1139547608681250930),(692,139104060407840),(704,13282160193960348811304),(705,1121528812594897041),(706,891425031574052344718489354278),(708,76473450461718548955234418),(709,936862535235395729),(714,76473708761182573218447475),(715,626472923849565622568469332082),(716,515045622238861879591110434838),(717,86871821565985),(718,1117024664621220008),(720,1139477232419799072),(721,3948067150369521065998),(728,9335137998015349203089),(730,8670987639217533353998),(733,9335174026812032729202),(741,14905473674646081077292),(742,76171514199766513923522731),(743,7383693401798483610300883088785451),(746,9187564045425672847533),(749,1058458625931436205),(752,4243165518152532754454),(753,193521630437408),(754,1135039063399415980),(755,9335151511563211866284),(756,9150670557827942711496),(757,1135039063399170220),(760,8412701700842472407194),(765,8486470661086043594866),(771,76473708761182573352935539),(772,12175256457150223441930),(777,63779392602162),(779,134705409843314),(780,134705409581170),(782,124808731189362),(783,134155586912370),(784,134155586650226),(785,134154512908402),(786,9335070435223637811314),(787,124258908258418),(790,1693419988063002680),(796,8117526762517664342156),(797,139104933027954),(798,136905641074802),(799,136905640812658),(800,139104664330354),(801,139104664068210),(802,76171514199765411257778348),(806,9150688572223633391731),(807,1117027411990839411),(808,1135041810500321395),(809,9298276030114096889970),(816,72845344589573134576918664),(817,1139531115805499549),(826,76170370343943075518709792),(828,1121525514999603314),(835,131956831871097),(837,432),(838,14351864145614343323654),(839,8486466158039661658246),(840,14499438098204019736582),(841,14647012050793696149510),(842,14315123789751604543522),(843,282280554021248159845097685010),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,508966136822857760),(849,3514655),(850,3547439),(851,1080990366620844071),(853,11031603344631304355874),(855,3449113),(856,10470162465),(857,3416349),(858,3383583),(861,9335174029561348718773),(862,9597411383),(863,3547423),(864,277331515939561726010775109666),(865,14794739135668052885538),(866,14499591248083033849922),(867,3187043),(870,3186987),(873,71032804604059206840443037),(875,56628540162062),(877,68724845707293),(878,3186995),(879,163424407602926079720237907974),(881,3350835),(882,8338874179505261527154),(883,409871548636438542),(885,1292563332980850710),(886,3547447),(887,307039355139001662269479469084),(888,1012672735531866478068896120864),(889,80273610948675),(895,3547457),(896,114363102478471),(897,2028471242300489109506482273075206),(898,3187015),(899,1085496717980950733),(900,14942313105852063088706),(901,15638102220),(902,15052993570294320398402),(903,711649014735487006),(909,37783101309053013345296398),(910,3481935),(911,3514703),(912,1085494517682487497),(913,127006882013353),(914,3187027),(916,990912328638914717),(917,3383639),(918,76171514199766513923932342),(919,4243233078744013463607),(920,3514711),(922,9335169526511208890573),(923,2028466291749516060052333485178886),(924,1022419930287661190),(925,3514715),(926,968389381894381703),(927,702641815480746017),(932,508966137695428640),(933,1058466323049701515),(935,3189129079498663876464937027514075718432735238),(938,344102),(939,3449191),(940,3481959),(947,139104597409853),(948,3416427),(949,3481963),(950,1044962120432033961),(951,1026938926702125198),(953,1117024664486985827),(954,118210990161953),(955,1080944184179867760),(957,4612194984015327526972),(959,68727060914256),(960,47833453879327),(962,1139543211641364653),(964,3416435),(965,3449203),(966,1017933926738837618),(967,74962293205176722878677106),(970,4125806661722910743014263376384913609589063714),(971,8080385559347973898273),(973,5839044630),(974,1116972981198831736),(977,1053941280395296874),(980,1139547610761887858),(981,10551929453568162258970),(983,1058470171944542378),(984,416),(985,136350046027809),(986,424),(987,517970588104056911),(988,139102986346675),(989,6715299469140554866704),(990,86871888756769),(993,117660227076128),(997,113259361976353),(998,56630687948822),(999,981897978128842767),(1001,3691249689),(1005,1058472919313989746),(1008,1053968769125081187),(1016,15052993574142812373024),(1019,29922832695026112912244742),(1023,8855256894083166822423),(1027,1499166),(1032,563016481593196636),(1033,138553096110173),(1036,1053929184693141537),(1038,936862531476611143),(1040,1139547610761625714),(1042,10604380193),(1058,819735405792378934),(1060,102264380407942),(1062,1026919683100868776),(1064,927840490828922958),(1065,56826525286096902824425371630515077126),(1066,14315123807345938333762),(1068,86322065752154),(1070,76473745587107379573063794),(1071,1080977172481056822),(1073,121510397804696),(1075,626472622171585122908642083016),(1077,321),(1078,97863179329587),(1079,34456821063449881121734662),(1081,76472970792321186748522610),(1087,1026942225035681934),(1094,1044962122311057585),(1106,1139547609016713330),(1117,76473745632143375913828466),(1120,136904701452454),(1123,1035941176207327271),(1127,1135039063197860026),(1130,66499000698567076326113426),(1131,1666451723256750181),(1132,103371201177208933120139334),(1133,136351925583929),(1134,199027308986435),(1136,9150666053128802877545),(1137,8121024567),(1138,6912663594),(1139,7626810007714714941075601494573086),(1144,563016481593114706),(1148,1035926881885814886),(1150,1026919682631098536),(1153,454633859402235799525011484646539853447182),(1154,102264245706767),(1161,1062978720179241074),(1165,542279700448223087761007190156),(1168,842271545871089778),(1171,986406529451376754),(1172,136355884990579),(1174,1017933926604423282),(1175,1504264403250921542),(1176,76473745596093685287944306),(1177,8412701699742826209419),(1178,75264524660125465249964237),(1179,113813011112078),(1180,1612416773058781282),(1181,166029074620433),(1182,2941249),(1183,270246216292581401),(1184,8388870173),(1185,770202407363797126),(1186,1058459725644046478),(1187,66496823744058005826723980),(1188,252219173399347214),(1189,3449209),(1190,544997684231471136),(1191,72846488431799449416040480),(1192,3088753),(1193,1058473471284658290),(1194,125358755643545),(1195,3383599),(1197,544999332760715296),(1198,119859250954272),(1199,1139543212648366112),(1202,2892063),(1203,202326045237327),(1204,428),(1205,17594266632214),(1206,17594266599438),(1207,1121528814205796521),(1208,8121024568),(1209,1697887849535553558),(1210,4612194984015327363104),(1212,4464580496828504932390),(1213,130869909619354619324129294),(1214,1080950781651853342),(1215,2535581007851665260734022372622370),(1216,8121122872),(1217,129206643695786),(1218,66528239034471),(1219,9335137993614417010803),(1220,1058466873409683663),(1221,614090803705735665615608791154),(1222,125358554357963),(1223,1026937277166174350),(1224,36574175471421786637852686),(1225,66528037625936),(1226,1026937277300465809),(1227,166033168457770),(1228,1058472921327566962),(1229,1080983767806247005),(1230,30790016974870),(1231,2482463),(1232,114363101986887),(1233,508950190749900822),(1234,1085481323139833991),(1235,171154380106678286),(1236,1121511768218574962),(1237,1396182408629731366),(1238,1657391190910009385),(1239,986375190215745566),(1240,1288059732078305294),(1241,102266997989522),(1242,139104596893867),(1243,1139543212648366288),(1244,76472970792323388858908786),(1245,623996741871657937073956601970),(1246,4612231017210392838176),(1247,1139534964968824946),(1248,3514721),(1249,2892097),(1250,360331405865336846),(1251,127243907139973097386860582),(1252,927841589400092687),(1253,2332724718724998253256490438705158),(1254,3383643),(1255,235851083202582),(1256,837756952402681990),(1257,1040449725382910154),(1258,1139531116141191322),(1259,6174507040),(1260,3481903),(1261,1035947773277192231),(1262,1121528813870399654),(1263,9335137989766931775669),(1264,3383607),(1265,391843957598109727),(1266,1040455772025569414),(1267,1085487920612253835),(1268,3449175),(1269,1292580927314640918),(1270,65889777709046191922167814),(1271,16926990841650492131688462),(1272,6912663566),(1273,1139536064883155144),(1274,391857152744226838),(1275,3416445),(1278,9335151499467107565724),(1279,1139547610090455154),(1281,3383631),(1282,124259109585010),(1283,3416411),(1285,76473450479740094760231119),(1286,1139543210634641553),(1287,127007486189734),(1288,1139540462795399282),(1289,8486484121853924925523),(1290,1040445877024710791),(1291,767614104159990935534109646886),(1292,8633787858466026315806),(1293,8412701704141543784598),(1294,8523413693780588937350),(1295,491576),(1296,13872514559911175979064),(1297,1121520566459342962),(1298,68727597850680),(1299,1558314196654440474),(1300,132505111175335),(1303,3481969),(1304,1062978720179503218),(1305,1135039063399211180),(1306,114363101405199),(1307,113812943978638),(1309,139103523446972),(1310,6494024117452704669832),(1311,579422437386274564424498511987),(1312,66528037625912),(1313,113812741693455),(1314,5111783787106199814651092227203186),(1315,8486488679886492393677),(1316,9335174022963272540274),(1317,264949393987766173110248816646),(1318,7564079388915934544008),(1319,837748151007035408),(1320,9298275992726473170974),(1321,1117021357562339383),(1322,8117553798412569755763),(1323,13651540942794041221170),(1324,136349642858551),(1326,1085492868750647503),(1327,8486430102296889712670),(1328,1058470170803519626),(1329,1612345298024710199),(1330,129207784136843),(1331,1058466322848465038),(1332,129207784038539),(1333,175929981067296),(1334,103375628089504463476916294),(1335,1139543212648169641),(1336,1139543212648317098),(1337,126458200121478),(1339,113262181203983),(1340,139104597278752),(1341,1139531660124422176),(1342,1139544862318485724),(1343,1040455773166624934),(1344,8412701699742960402574),(1345,9335079442422691348680),(1346,986406529451647123),(1347,626472924403031014418811519090),(1348,8892357580805170086086),(1349,990912328639144083),(1351,1035945575932190859),(1352,9187577556224219463794),(1353,72846451628441024945823924),(1354,986399381619105906),(1355,1396172513092231218),(1357,129207784546474),(1358,131955220938833),(1359,1504253408134668358),(1360,1058466323049865370),(1361,206723823378488),(1362,1139547609218121885),(1364,14362976408),(1365,569518312461471699435135221875),(1367,1657393389933256784),(1368,1040449725315760270),(1369,114363102093451),(1372,15302631633),(1373,20268048426),(1374,120410617782426),(1375,1139540462124204220),(1376,932325396946477086),(1377,968389382498336903),(1378,120410819149978),(1379,113260302041103),(1380,76473745614134474224230584),(1382,28521611278),(1383,75264524642054433703165984),(1384,15168348274),(1385,117661570228358),(1386,1139539913039519931),(1387,129208120156274),(1388,990912325082046578),(1389,1058466322915647686),(1390,118211594494102),(1391,252231819058216982),(1392,819734300642762767),(1393,1024029),(1394,63779392733266),(1395,450585),(1396,481935743771099215),(1397,68725584314442),(1398,76171182131349938308202610),(1399,1515552),(1400,8634067138824709456076),(1401,1441220603993653277),(1402,11807033228536776048672),(1403,13356005721448725102666),(1404,7637771781922016583734),(1406,1058466322848489614),(1407,86441553801710807428620317),(1408,1040449725517127830),(1409,262466865186225991416331493382),(1410,7261726632732959085979889155498082),(1412,1139539913509396685),(1413,1139539913509298381),(1414,1657386792527913033),(1415,8389353504),(1416,1085494518957400233),(1417,193519348686880),(1418,1121520564580032626),(1419,16175046832),(1420,563016481593065532),(1421,68727262249052),(1423,55616491349509745386070151),(1424,129208120057970),(1425,8389066781),(1426,517972787932512298),(1427,968389382498762887),(1428,1540278906819895327),(1429,8486466158589753508040),(1430,202317723697231),(1431,70730683825120790760251596),(1432,5839142982),(1433,13208413754460270772294),(1434,62129386946592),(1435,1121523315976364201),(1436,1121520564311597170),(1437,119861130453138),(1438,71032952232058840738758770),(1439,8560329705974331457736),(1440,1040455772629557383),(1441,8671005660219488985293),(1442,1099002568590942322),(1443,9335169526508390031475),(1444,9187442435589269823671),(1445,74961333870937287085711431),(1446,1058466873409683661),(1447,3800421136337516027918),(1448,1139534962686836850),(1449,9335174030106943537182),(1450,1540294300586926102),(1451,623994324019996184319509495980),(1452,12322934004626561294410),(1453,1121528814205984976),(1454,175925551693849),(1455,8634058125577939419334),(1456,56826413324833400894414988),(1457,9335151511563212128460),(1458,15089999657227509891106),(1459,16617114724944771795730637837180223498),(1460,458784),(1461,8892393607397393236000),(1463,50032946708506),(1464,1139531665762771132),(1465,1040449725516660871),(1466,4026990624),(1467,30788406132753),(1468,1139544860908806301),(1469,9298240006267967611082),(1470,9335169523759611019379),(1471,9298240006267967471818),(1472,12765709898993713274909),(1473,76473450479738995382894798),(1474,626472622134709627167352127603),(1475,626472924366164552817562976456),(1476,120402764980251),(1477,76473745632148873740386504),(1478,76171182131347190535807180),(1479,1139547610493157490),(1481,1139543212648267957),(1482,986406527370879090),(1484,118211594018951),(1485,9187564045975429071030),(1486,113652309244507547402813512),(1487,1139536064882999453),(1488,626470506366937860168507170961),(1489,1666456664415027250),(1490,1121528812326559913),(1491,76473745632148873740353650),(1492,1085494518957662409),(1493,132506990485703),(1497,8412701704137785655410),(1498,113652751979878864227467348),(1499,1139547609687883890),(1500,76473745596098084139671666),(1502,307045703955184262902748561440),(1503,66498631664601462463430801),(1504,1040449725516931207),(1505,297137347494716228791800496162),(1506,1139544862318485692),(1507,72846488553444473883279498),(1508,563013732679901276),(1509,1058466873409265803),(1510,655392),(1511,127008761258150),(1512,1139540462862295195),(1513,1504245711217672223),(1514,1135043461982617789),(1515,188030850195478),(1516,8670987648570161209459),(1517,139104396075209),(1518,63475173277808086433841299),(1519,8338910223695174844530),(1520,1085496717980688557),(1521,9335174026812368273522),(1522,12618090908207934595091),(1523,1139543211507310793),(1524,8043748803866770071667),(1525,76171182131347189529133243),(1526,1135039612953878729),(1527,1058472919582457970),(1528,981902925864427635),(1529,136904500150425),(1530,7583948832),(1531,1026942225773822109),(1533,1044962122311057576),(1534,1139544862318362829),(1535,1085496718383489169),(1536,10551929453568162258958),(1537,1085496717980852429),(1538,1085492868750647441),(1539,136904500240588),(1540,8670987640872774353051),(1541,1121523315976560841),(1542,3506207),(1543,1044962122311319758),(1544,990912327095312498),(1545,76473229087284912872612040),(1547,1139547610493149365),(1548,1139544860908806325),(1549,1139547609687875765),(1550,623994324019964650324212531314),(1551,1612416766616059942),(1552,1139543211641249949),(1553,21476352032),(1554,97318256050320),(1555,129758144053347),(1556,1062978719843696715),(1557,1017933924591100018),(1558,1017931725567844466),(1561,1067473522573025395),(1562,262473514573395310948597170186),(1563,130306826453197),(1564,9335169526510470668403),(1566,1504264403250921486),(1567,171154380106678289),(1568,8634067138824910782578),(1569,1062978719843827884),(1570,1044962122311327951),(1571,1035945575999725770),(1572,129207314849999),(1574,71335294353922738880110792),(1575,19109802627393729415825154918708428832),(1576,990912328974811250),(1578,1288072926284996630),(1579,921139219441970303187357958226),(1580,9335174026809415475353),(1581,8412701696994047139994),(1582,68916815462319288170643570),(1583,1058470171206344843),(1584,1139547061341741270),(1585,102266662387880),(1586,136902889349273),(1588,13208413748962376736809),(1589,626466576730762747728709083290),(1590,1139547610090717298),(1591,1585329197416046624),(1592,1058473471284396146),(1593,9335038907277064642675),(1594,119860928594035),(1595,986372986628210710),(1596,810742502202261534),(1597,1058460275534192779),(1598,1121520566325100658),(1599,1139531116543623282),(1600,5132014197182982033173388939346034),(1601,9298244509318241714379),(1602,9187564043225576104141),(1603,1058460275534569670),(1604,1085496716705767622),(1605,623997044324487280414646984908),(1606,1139543212648333516),(1607,23689887776),(1609,16644751565),(1611,1139547609687761010),(1612,819754099772031030),(1613,1058460275534078091),(1615,8892389114799460065487),(1616,8154429267762761384050),(1617,1139531664151781490),(1618,626472923923406661850783613042),(1619,1139539912234213546),(1620,226507516444776),(1621,21476384800),(1622,100067437764751),(1623,8744783628215493673102),(1624,1121530463137489065),(1625,1067467474789310662),(1626,1017931725836279922),(1627,963870386419859479),(1628,936862535436583047),(1630,5903674262249538740366),(1631,13208386729564038815782),(1632,8670996655768945770638),(1633,9335137998015013822650),(1634,9187537018878160076914),(1635,1139544861982884049),(1636,1139540460714762354),(1637,32644945174223510810738702),(1638,8523328107792261324935),(1639,1085495068847743176),(1640,9335174030110165172429),(1641,157232243326993),(1642,136355549880497),(1643,13208337187767973437495),(1644,1751958532116537354),(1645,262473513392650549699564290058),(1648,8523413693231168536710),(1649,136351656902713),(1650,1139527816330846322),(1651,579421832554398342737652990090),(1652,626472923923384140555722621042),(1653,8412683685340961161351),(1654,1441220608355901472),(1655,122407096840658888262115334),(1656,1058472916428152946),(1657,8080642293117458972786),(1658,1135043460707532914),(1659,39050697307853656492086834695792287858),(1660,986406525491798130),(1661,120960977551507),(1663,596758131850878355145131409522),(1664,136351656902688),(1665,517973337956999210),(1667,10551947455322220896270),(1668,26297162157928485549760526),(1669,995415378779332754),(1671,8634112156672664846374),(1672,1139539913509134509),(1673,68727060914255),(1674,936862535235281031),(1675,968388282986668167),(1676,103367400792108542871592982),(1677,4462669911486872350414054800588938),(1678,103371644007166290231484498),(1679,8634112154473641828406),(1680,8707921659766498492554),(1681,6174670880),(1683,108203325485551235583762470),(1684,990912328102027403),(1685,1139544861982433437),(1686,117112015798416),(1688,990912328303599755),(1689,9150666051479267508390),(1690,1657391190910009447),(1691,1085494518957547689),(1692,8892141388778314014750),(1693,1121528814205984944),(1694,1712160),(1696,1085496716772851885),(1697,1062978718434410635),(1698,491552),(1699,8117409652433872838689),(1700,990912328639144093),(1701,1139544860908757149),(1702,9187505489283326247058),(1703,9298276032309361516649),(1704,1135026963468754974),(1706,74962256293718161576345773),(1707,1035914782559559695),(1708,9298140884735168348190),(1709,9298240006267967209642),(1710,7464223873909382567510261274869794),(1711,1116991675178483832),(1712,70730683838633239379574991),(1713,1121524965713928361),(1714,13355924648408021327914),(1715,1080950781652107279),(1716,108207494967665988297711720),(1717,124806650757288),(1718,1026919682631073959),(1719,9150404784419448447030),(1720,931005871429635980159749652510),(1721,990463861641951598581708652594),(1722,990912328102273181),(1723,34563579159943353538542336342077063198),(1724,131955221282848),(1725,8412710711340798935190),(1726,120410617364555),(1728,9187564043226314096808),(1731,753696),(1732,8486186851288941322263),(1733,1117019163639873575),(1734,1085495067438088337),(1737,355805263430934550),(1738,11437373169657520111647),(1739,50180385245267462592221979176201240582),(1740,70730278001254218887430259),(1741,12987070839973459787793),(1742,8523382168583667310797),(1743,6863008549520195027115),(1744,75264155693711646371954833),(1745,8744693534779314937998),(1746,856711332602670283501880361034),(1747,75264524642103368145567896),(1749,1360250921812328486),(1750,15053106169082238533698),(1751,9298240006267967209515),(1753,806238351946498182),(1754,113813212414094),(1756,1040445877024596103),(1758,130304208887976),(1759,1058466873409659027),(1760,113813010571345),(1761,1058466322915647623),(1762,11437526324480443850790),(1763,1121530463808970936),(1764,1085496716705767594),(1765,1085496717511073962),(1767,981884777949036573),(1768,117570471175457090184601610),(1773,1612416773058781222),(1775,9187564045425673085073),(1777,1396182408629731369),(1778,767614100285683726121861111835),(1779,9335174032310597722319),(1782,14942159955973921456143),(1783,950361788171845811),(1787,7637672709877644050571),(1788,9335038905074752634913),(1789,936862535235281035),(1790,72845455256526777952116878),(1791,111829881547431942942285874),(1793,1548320),(1794,9298240006262598221958),(1795,1085497268072161425),(1796,1085494517279621265),(1797,936862535235256395),(1801,226506979254304),(1802,487304290122605574901487157182466651111458),(1804,1116992773615460380),(1805,1135043460169924701),(1806,127558851551271),(1807,1085494517682217105),(1808,1585317101915709472),(1809,936862535503691847),(1810,13208332681419566997559),(1811,1121528813870096557),(1812,122407096840658888262115343),(1813,9187577548526832779416),(1814,1121528812259319953),(1815,128654740119690),(1819,1540340481685938263),(1820,616564870211096047188646158540),(1821,1116992772810154000),(1822,9150404802557564420126),(1823,12765709907790410670106),(1824,1135026962529230864),(1825,995410430440046736),(1827,25233924197),(1829,1139535512979595432),(1831,76472675437228434505547921),(1832,309515236398254127625273671714),(1834,1135007167762841632),(1835,66196547657538609962229900),(1836,55617266144289887205113992),(1837,76472675473257231524511897),(1838,1085481323140030609),(1839,62870046285209169762017416),(1840,55616380669045303061651592),(1841,206716307046455),(1842,1121528813870252205),(1843,68916483177718935928864908),(1844,3689646071011162185745),(1845,1117005969499996217),(1846,9150404814659709632569),(1847,1121530463137374361),(1848,139100905865373),(1849,66498779238544706291048588),(1850,75264524660127115456929945),(1851,819742001720664094),(1852,1080962878159519856),(1853,515043810768819082324989821067),(1854,623988277582909994478114914452),(1855,9335151504415446753448),(1856,936862535504150543),(1857,74962256293718157952106630),(1860,13208386729564038815799),(1861,74962256293718160368271494),(1863,131951596797985),(1864,10604445729),(1865,8855473096552094556231),(1866,8744815161659289624774),(1867,9298240005716868702286),(1871,9335137998015013798060),(1874,66800715464475091397607563),(1877,9150666051479267893455),(1878,753744),(1879,9187564043226314358990),(1880,1058470170803527819),(1881,68916925971635947659427976),(1882,9150553451042148909206),(1883,8523422700980582080654),(1884,596757829619378413292138127536),(1885,981886983817388059),(1887,1040455771018895529),(1888,8670987639219748421766),(1889,15052930516600733884422),(1890,56825306493165181198278796),(1892,1035927979517337616),(1893,8412683688093565460615),(1894,1058466322848464911),(1895,69823878815974173909311670),(1897,12483493921),(1900,10604478497),(1901,113260301500449),(1902,1139531116342124698),(1903,126454441230369),(1904,711649014735487009),(1905,8671010166567827783815),(1906,62871558931738411075223692),(1907,108203325485551235583762487),(1908,1058470171273437386),(1909,413),(1910,138550948093984),(1911,70730204155700334916419614),(1912,981886980529446987),(1913,119857371365409),(1914,128653464518689),(1916,9335137998015013953709),(1917,8043600154838469697559),(1918,136351925338169),(1919,86446239720617418101612558),(1920,1117024664621220021),(1921,175930249314333),(1923,1080977170870444062),(1924,131951865233441),(1925,1441288232415461408),(1926,708176662587380121594640662619),(1927,1085469776858718353),(1928,1810464),(1929,129207314800841),(1930,517964540790104090),(1931,26297162157915291007500302),(1932,1932107468168159302),(1933,12765664862997775466522),(1934,9335137963375833579550),(1935,9150638968851158327395),(1936,995415378242396298),(1937,936862535234707471),(1938,9150287688078612226075),(1939,344403642784541989143871934271339628847118),(1940,1288047087694594065),(1941,126456320933902),(1944,355814609279770649),(1945,131951999451169),(1946,76473450479740094089068732),(1947,8707921672962785812686),(1949,7584153680),(1952,63228026216470),(1953,335),(1954,8117414156033902870561),(1955,1085497266461343889),(1956,1116992773749678110),(1957,1117024661197946937),(1958,14362001441),(1959,193522435842080),(1960,626470506330030860124707995828),(1962,64986551913254707258335368),(1963,1080977170870697999),(1964,138550948626493),(1966,1540287703248683087),(1968,56631426072614),(1969,1058470170803470504),(1971,8486322015906839584791),(1974,123323420671525001649209376),(1975,9187564043226448634056),(1977,9150620967646654177296),(1979,136349106503713),(1980,1612345298024603689),(1981,1121528813870227632),(1983,1058471271456170188),(1984,85214298890254),(1986,1630433370859987042),(1988,6174507037),(1989,8389353552),(1990,5903674260600472608903),(1992,130869909619354619324129297),(1993,1135033560404377661),(1994,8486213909175555719201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22720f6c4df18dd 0x7ce6c381f186ca 0x17d42f9842702e9 0x22cc42d85430cde) (w 0x1de40f88b691a8a 0x7cc05789011dd6 0x2bc344890c815f 0x351418781f309be)) (q (w 0x2be2a8855303e2 0x3b820bac42b0be9 0x12420f8c8250122 0x20bc0f9c45313d2) (w 0x2444ca840e86cb 0xe9e0d7868a872b 0x3ac19881f3112d 0xe521e9c4990882))) (q (q (w 0xb6c0bc4395815e 0x20ac411883b1082 0x7cc00e41799066 0x7ce1e9844101d6) (w 0x21021f0ce410a55 0xd7a210cd511792 0xe541dc80511dca 0x14605789950122)) (q (w 0x7ca1dccf4916d1 0xd840af41f38932 0x110e2668d0a8853 0x2bc24d84a3131d) (w 0x11d623680d688a3 0x1a60348ea50305 0x11d2240c0af180d 0x2a4a243c35909fe)))) (q (q (q (w 0x295224ccc03015e 0xd7a24dc3590776 0x2bc4c6435f815e 0x12e60578954895f) (w 0x27ca25ec0af1571 0x2bc4dd4503815e 0x4605780108a2f 0x2a007c0af001d)) (q (w 0x2bc645400b815e 0x150e0578b8a8a6b 0x32322a6c0af170d 0x2bc524454f815e) (w 0x154e0578a868aa3 0x331a2c8c0af17ed 0x2bc5f9461b815e 0x19a6057898a8c6f))) (q (q (w 0x2e7a33dc0af1435 0x2bc675467d815e 0x10fe057843e8d6f 0x2a022f8c0af0be1) (w 0x2bc42646c9815e 0x1c9e05789b88e2b 0x1dba3a3c0af1505 0x2bc52e4751815e)) (q (w 0x1dbe0578d4c8ec3 0x28ea3c1c0af10e5 0x2bc6bd4787815e 0x1eb60578ba68f4b) (w 0x2ee23f3c0af1765 0x2bc5d04815815e 0x20f60578c4c906b 0x39d2426c0af11f9))))) (q (q (q (q (w 0x2bc75b4857815e 0x21ce0578c5a90b7 0x2a22433c0af10cd 0x2bc6354877815e) (w 0x22760578c04910b 0x3aca459c0af1b41 0x2bc79348e9815e 0x24060578c5c91fb)) (q (w 0x399a484c0af1e69 0x2bc71c490d815e 0x1b4e05786d292ab 0x265243fc0af10fd) (w 0x2bc2054959815e 0x25860578a0a8817 0x3b2a4b1c0af1825 0x2bc6b64977815e))) (q (q (w 0x26360578ac89317 0x32024c7c0af1d9d 0x2bc6574995815e 0x24c605789309373) (w 0x333a4ddc0af1949 0x2bc49949f3815e 0x24d605789349267 0x33024fcc0af193d)) (q (w 0x2bc7a849fb815e 0x28260578ce89403 0x972505c0af1edd 0x2bc4cc425d815e) (w 0xbb605782ec9333 0x3c2164c0af0591 0x2bc21140f1815e 0x286e0578cf68847)))) (q (q (q (w 0x181a515c0af1efd 0x2bc2ad4607815e 0x28b60578cfe8ab7 0x2822057c0af0871) (w 0x240c202443989fa 0x14347c8874c9207 0x219445b84db09be 0x2da20d8c1b111f6)) (q (w 0x12a43f6450d8572 0x22b426381ab117a 0x21961a383431a12 0x28e645680ff17ad) (w 0x2f4c51dc3331055 0xd0c4b488930e3e 0x2192524c8ab068a 0x10dc3e4882500f2))) (q (q (w 0x1202432c82b0bfa 0x161c4324a5b990a 0x1ec43b488dd0b7e 0x25c252ec59f1492) (w 0x22f416c88650ae2 0x1da446e85bf14ba 0xccc2cf8a490f62 0x3fc0af48659126)) (q (w 0x14ec601899891bb 0xf0462488769493 0x3d0c5e94a5d86fa 0x34240d4880c94eb) (w 0x274c1ba88ad0b22 0x1d423c876110ee 0xf044fd8aa109b6 0x219445b83470686)))))) (q (q (q (q (q (w 0xd141a18a748353 0xe047668f16901b 0x58445686f301fe 0x6a409a816314ba) (w 0xd1c1a1880d1156 0x6a64498865116e 0x1bce1a3834311b9 0x22fc74884e500e5)) (q (w 0xd1c1a2854f0972 0x1bcc456837d1912 0x22bc0c48865116e 0x203445541a98352) (w 0xccc44941a98352 0x23c20d4c1a91056 0x101a379c3470692 0x8047b0480d9e86))) (q (q (w 0x219645a83490686 0x14546a241a98352 0x22ae410830f064e 0x9ac160818d1475) (w 0x6cc41548ad85b2 0x22ac45e84c70666 0x169457b85bf117e 0xd241a287b50ed6)) (q (w 0x2e3a455c1a91172 0x22942c784970eda 0xc9419082fb1262 0x1b0c16a8a1e8edb) (w 0x315c3408791061e 0xd2c42588b10caa 0x185413d8ae50c52 0xd1c1a484530f16)))) (q (q (q (w 0x1d9c50f434b917e 0x22fc1a588bd05b2 0x8bc2d28af70b7e 0x1ed405486290ed6) (w 0xd241a288ab15ca 0xd2e0d488b9068e 0x131445785010a29 0x18a439d868309be)) (q (w 0xd145728969098e 0xe1c45e83470692 0x22f416c86f3117e 0x1fb47488b5c868b) (w 0x114c4f48a390952 0xccc4158eeb0dea 0x91c66d4345868a 0x1bb44568340868f))) (q (q (w 0x2ccc3ae86ff0d4a 0x22e41a483430402 0x19621a1c2d90352 0x15c415185f312a2) (w 0x7dc0fc8c710d2a 0x6a445c884b1162 0x86c10f80ba8693 0x15c43e48c7117f6)) (q (w 0x17d42f984170146 0x9ac3748075145e 0x6a445c82b5115a 0x244c2df81a30a76) (w 0x4a210dc343116a 0x1a7c3bc82bd135a 0xd2410d86d512ae 0x244c11985bf0d9a))))) (q (q (q (q (w 0x212c458822d048e 0x6a445c80030002 0x22dc1a188b505b2 0x1884314865a8003) (w 0x252c29d82bd04f2 0x2a8c63840038d3e 0xe4a5800303ee 0x252c32e421b8daa)) (q (w 0x28c05d87c8843f 0x87c3be85f7082e 0x34cc2b881cb044e 0x9a40fb807518e2) (w 0x22e4000821b04ce 0x22d429d82d90352 0x68c45b88bd0686 0xcec00186f88003))) (q (q (w 0xd0c45a82d90002 0x195426388b7117a 0x244c11b884c8003 0x15c42c785f30b7e) (w 0x1d52001c53b162a 0x2fec0fb81e91b5e 0x22f45f1800318e2 0xad477587790002)) (q (w 0x22dc29d81a91172 0xe10587da8003 0xd2c1a2800110c9 0x14ec21140019126) (w 0x14ec568898e8147 0xf0478987468353 0xcc444941cb88c2 0x1532000c00110f6)))) (q (q (q (w 0x2924516421b89f2 0x18ec5fe8480843f 0xb3657782cc844f 0x14ec51883eb17d5) (w 0xd1632f8a908687 0xc2a1a4c45f18f9 0xa0c5fd430b892e 0xa3a1a5c53b03d6)) (q (w 0x31c41a58f630412 0x4fc0c942098a76 0x89a22fc0810697 0x3ba46e1422781ae) (w 0xd7a27ccb8d0782 0x115c56245158776 0x1bce231867a8dd3 0x1e923aec45706bd))) (q (q (w 0x355c46344cd899a 0x1df61e089268ecf 0x1e923e4c4371a2d 0x3ad223cc50708f2) (w 0x18f4258450788fe 0x165c6b18b8e8fdb 0x1f640e084c68b2f 0x72415c9231116)) (q (w 0x1e061b0837d0f02 0x212e29d8b091331 0x139470d88e31121 0x238c440407380e6) (w 0x1802039c07311e6 0x1cc0d18a4d184a 0x174c5188f37074a 0x15c429d8a9b0cd2))))))) (q (q (q (q (q (q (w 0xbf4661407392a6 0x19a403985d10d0a 0x11042308475068a 0x2a6c10680210416) (w 0x216c4a987db093e 0x66c5908ad71332 0x8629d80090706 0x310c1a98ef91aa9)) (q (w 0x22ec0ec8cb5185a 0x175c51883b7077e 0x14ec42589991536 0x2b4428b40738042) (w 0x8221a2c53b08ca 0x3a2a23ac28f1e02 0xf9423a865303d6 0xd1429d899906a6))) (q (q (w 0x38141f28eb10042 0xd144cc853b0ba6 0x16d445144758042 0x8ac05b8a9d158e) (w 0x194c00782091d7e 0x3bfa104c53b14d2 0x19d4045826d133e 0xac47a281851eb2)) (q (w 0x18840fb862917aa 0x8240f582831a66 0x174c23a83350512 0xfac62f804f1942) (w 0x17411c823b1462 0x841a281d900b2 0x266454d822d06b2 0x2ce4007404f8a76)))) (q (q (q (w 0x1b9202ec53b166e 0x8ec02e89e5092e 0x2a6c010800d0472 0x1cc027853b1332) (w 0x83c0f48d9e80bb 0xe8c3138c71050e 0x7642328cb5185a 0x2a6c010804f00ba)) (q (w 0x13e039853b1332 0x2e543f38db30f19 0x844cc8a9b009e 0x39ac5b4404f8a76) (w 0x1434441897a80bb 0x148c045826b039e 0x43da89d90d16 0x221c20f899280e7))) (q (q (w 0x131c16e4185911e 0x1a320c2c05d030a 0x82600080890106 0x248a115c3331075) (w 0xa0e4458239898e 0x3ac21f4185830a 0x70c65e4287803a 0x65471481908387)) (q (w 0x3fc7a042dd8002 0xe8e2bc8656868b 0x138a23acb831725 0x1a8c20d845f1ba2) (w 0x44b48bcd1b0e 0x11d623a8a008a2f 0x326a2dac00116cd 0xe0c3ed466992b2))))) (q (q (q (q (w 0x1dda010c0210056 0x172a015c16102c6 0xf64021824d0d32 0x5bc33b80c5002e) (w 0x27dc0c88b810992 0x1bdc35a89cd0d66 0x5be00084eb0dea 0xc020b0c1611145)) (q (w 0x14f4515898907d2 0x364069878d0bf6 0x3c4426c40d381b6 0x8aa06cc46702c2) (w 0x228c06c80db8366 0x9363b2858081b3 0x2f32275c06d1d89 0xff64b6879b07fa))) (q (q (w 0x25b2297c52f0cf5 0x20ec7ab85cb81fe 0x14ac5218c008ceb 0x20ec4e086a31e66) (w 0x3fc4e7452b89be 0x1ace46f888b1076 0x2a2c35983610a55 0x2ca2295c88b11be)) (q (w 0x20ec398852b0882 0x14ae19988df1116 0xccc41d8d67074d 0x25b451a815e874f) (w 0x20ec799844101fe 0x237c22e89590666 0xe9c198888b08c6 0x4243d243a79146)))) (q (q (q (w 0x228c198852a8d67 0xcf441d452b92d2 0x1bd4445830f0666 0xcc425c87fd1dd6) (w 0xe9c0b088a3157a 0x14bc186433d8a56 0x14cc054822d067a 0xe94295849d1222)) (q (w 0x14e4451833109ba 0x241d38aa11232 0x36606c8161001a 0x222c06c8f330ce9) (w 0xcf646f83330662 0x19ec79980eb0a45 0xccc41d833d08c6 0x36606c88cd02c2))) (q (q (w 0xd7a0b0c5331231 0x164426c849b08ba 0xe9e06c88a2867b 0x7160e280970341) (w 0x2e8a22ec7410a51 0x4734452b8882 0xeac2e78d648a5f 0x19d623280de8b9f)) (q (w 0x1a4a33dc0011495 0x400246938002 0x1a660008698800b 0x13da34dc0010d35) (w 0x438444f78002 0x1c2600088548def 0x1b12386c0010e19 0x434646c58002)))))) (q (q (q (q (q (w 0x1a4600086908d1b 0x33ba3d2c00112fd 0x462747db8002 0x12de00084b69097) (w 0x13c20fdc00103f5 0x46cb44f18002 0x1006000840090ab 0x37b242dc0011b59)) (q (w 0x46e848658002 0x50e000814290f7 0x21a437c00110dd 0x40a040878002) (w 0x224e0008bbc8283 0x3db2455c00112f5 0x43f848ad8002 0x22be0008f908fe3))) (q (q (w 0x1b7a103c001040d 0x43a746df8002 0x22c60008e508e9f 0x3a2271c00109c5) (w 0x266c7c440018002 0x3a618783271036 0x24940748f11176d 0x1f9a074cb0f0976)) (q (w 0x296464748b58056 0x137c240888b0a52 0x136455e811d0226 0x22de0d984610fce) (w 0x1d04091816d0a51 0x69435c86b50d5e 0x6cc16b80ef127e 0x13f47ab88fc8247)))) (q (q (q (w 0x2c8c4668361124a 0x12e47a58ac3093e 0x1ff41ab84a90226 0x4d40aa881b0246) (w 0x222c0c481b3116e 0x48e11584610662 0xcc419984b9023d 0x48c01588b5157a)) (q (w 0xa0a015c3a708c2 0xac47780e90662 0x5240ad402b81b6 0x48e2f6868681d3) (w 0x10540a4c361091d 0x14c44b84410786 0x1184198845313d2 0xcc4598889682b7))) (q (q (w 0x21dc1b08441124e 0x5b61e184dd08b6 0x1f1c44d88470a5d 0x8ae76c8829034b) (w 0x3a440f889591cf5 0x68c76c8933104a 0x8fa343c00d000e 0xe6402f80b7049e)) (q (w 0x2564334839500c2 0x1b221cac3c30122 0x10ac3e343998786 0x1a2c0bc8d23035e) (w 0x84416641798662 0x2bb460e85eb03d2 0x1d402a81790b72 0x1c28083950732))))) (q (q (q (q (w 0x5b426f83d30662 0x136c26e845b0d0e 0x5e61a983350786 0xe6404883310455) (w 0x1f5a0bcc33502f2 0x22a44ba88290362 0x136c26f80911146 0xfbc0b286c90786)) (q (w 0x17c4499835f1eb2 0x5b419881790f06 0x136c26e845b0d0e 0x10420b2c3350786) (w 0x14c0ad88d5097a 0xcc419a816502a6 0x35120adc3c3001a 0xcd476c41659eb2))) (q (q (w 0xe6c206416d82ca 0xf0c499837302f3 0x56c1e1800d033e 0x5b6198816d02a6) (w 0x894281888502f1 0xf0c006819f09b6 0x28da0bcc16d02b6 0x2afa0d7c50306e6)) (q (w 0x2acc49b89b91c06 0x6bc26a84571db2 0x54c0b683350786 0x56c177817900a6) (w 0x24dc281415b8786 0xf0c0bc805302b6 0x27ac3d5415b82da 0x3c0c402416d81fe)))) (q (q (q (w 0x1c0f841799082 0x361c1cc8099001a 0x2661e184db09be 0xf0c2dc8c491371) (w 0x16604c805300b2 0x6be40286db1081 0x1f5c764837b0fa9 0x25a435181af1e52)) (q (w 0x1d8405784570e8e 0x10443478361082e 0x279c20a87bd126e 0x4d40ad83c3000e) (w 0x5740b1805302a6 0x6c602c853d0132 0x16429e80af151d 0x8460ad809902c6))) (q (q (w 0x21e2115c0ff10f1 0xb360ad809902c6 0x1a6c2ba8ec306f5 0x227c4238d690402) (w 0x3d445083959146 0x64c00b822b059a 0x114c4b586a30eae 0xf41fb821112d2)) (q (w 0x58c02c81b1026a 0x3b62115c15b0132 0x2a3c04c42cd82a6 0xf4e13e82c28733) (w 0x22840428201072a 0x1a2c3768197113e 0x3caa0cbc4530eae 0xe642458197031a)))))))) (q (q (q (q (q (q (q (w 0x20a4115812d0422 0xf41fb80590362 0x5740b1813502b6 0x574166403d8132) (w 0x5744d740598132 0x42c43c418d8132 0x63402c8163026a 0xf0c01e8ab1003a)) (q (w 0xf60ad809900a6 0x77401e8dbf1d81 0x2102029ccfb007a 0x118426c40598366) (w 0x56e34687088133 0x21ca092c125197d 0x22ac345415382a6 0xe341ed870282c7))) (q (q (w 0x196c30582be831b 0x12f4643419785b2 0x1de42ab85f28363 0x1a52108ceeb0eaa) (w 0x35145b4831705ca 0x8ae77586f519da 0x1a5215fc4ad0cf9 0xf0402942cd8d1a)) (q (w 0x14ec37243959b86 0x41608281c28733 0x17820e1cd6b1ec5 0x107c1a743c389ca) (w 0x13761b3880c89ab 0x1f8a261c4c302bd 0x1d042f145578952 0x182e4e085288bc3)))) (q (q (q (w 0x1a1e194867d13bd 0x106420183d71a45 0xa821ebc9690e3e 0x22ac3a642a184e2) (w 0x106627288108807 0x2fea347c86503c1 0x1a4438846af8a76 0x1b260898b1e8d73)) (q (w 0x21ca228c451087d 0x76c32946e5877a 0x7043ef465383ba 0x15c42b68f2a8f07) (w 0x9c03a82d912e2 0xccc7bb812d0052 0x1ef604984a9066a 0x1a0a3efcc75093d))) (q (q (w 0x18a43c1867d070e 0x3ddc16c8981144a 0xd5c19a812d0952 0x396414743878d62) (w 0xb644c0480d9366 0x188c25486291eee 0x39041ad4811825a 0x204240dc7cf00fa)) (q (w 0x68c011880d0616 0xd5c25186b10012 0x219c40d8f2a8047 0x20aa185c417153a) (w 0x206c3ea8bfd1482 0xd7c185840500fa 0x1c7c16c89810c52 0x3ddc3e5812d12d2))))) (q (q (q (q (w 0x7dc482826a80fb 0x25c42b8807d0ada 0x110406b812d05b2 0x1f2c34586a5093e) (w 0x206c135407d9eee 0xc3c2b6868303ee 0x260450f85710c52 0x110406b82d912e2)) (q (w 0x1f2c34586a5093e 0x20360e087d48617 0x27c43e783ff0995 0x1cec03e830b101a) (w 0x12a42208f7712d2 0xe1c2518023093e 0x4b43e586b10296 0x68409a8333066a))) (q (q (w 0x46c3de86b706ae 0x1ab408140238346 0x2a5c16080c3000a 0x10446d82010916) (w 0x1a944f8899703a2 0x1f6096868b0dda 0x2ce05d83ed0165 0x12a400a807d113d)) (q (w 0xccc19a81210312 0x30c2bf885480fb 0x228c1608a1f0536 0x391c16c89ab12e2) (w 0x1bb40e888a7113a 0x1d5405a87990d4a 0x59c0368eeb0d16 0x54004800704ba)))) (q (q (q (w 0x4b425484a30342 0xe0c01881f7066a 0x1f425c80230066 0x46c0d187bd0666) (w 0x1f7c0a580668047 0xccc03e83830046 0x240d187bd0342 0x157c24040238236)) (q (w 0x8e01183fa8063 0x164203ec7750b21 0x3a4476c810386ae 0x259c1fa411b8046) (w 0x2a090cb9909a6 0x3ccc1388f2b019e 0x9c089856d0242 0x96c77587790052))) (q (q (w 0x3b6c5cc84d307ea 0x2d403a8155012a 0x12e403680bd0236 0x3a4401981a31db2) (w 0x3352090c023104a 0x134c1fa81210bf2 0x2f4254811b1732 0x3b6425c806d016a)) (q (w 0x209474880330346 0x30f479941218046 0x25a438f8873074a 0x39412b800b04e2) (w 0x3b6c090891b0306 0x2d405e8075012a 0x68c25384b900da 0x20940198ed90236)))))) (q (q (q (q (q (w 0x61a08dc0231d22 0x39406786c9024e 0x44c03782710016 0x68c01980bd0952) (w 0x209476c84b900da 0x2de41d7406f8046 0x185c1fa825b0bca 0x3b7c027856b07a2)) (q (w 0x3354244812d0d7a 0x2e645f8848700de 0x44c08d8009000e 0x2f401480270952) (w 0x68c01980b5012a 0x209476c84b900da 0xa60118e910046 0x3a42037c0231049))) (q (q (w 0x1be011806f0066 0x1ecc20b83831f29 0x128c44e8f330952 0x8c01488251d22) (w 0x8c39e8e90819f 0x1ecc20b89928237 0x128c44e8f330952 0x8c01488251d22)) (q (w 0x332c1d58ef28243 0x9c2ce856b0a62 0xcbc05981e900ea 0x3bd407285c1021a) (w 0x11b40b4804f02fe 0x3b6403784170346 0x3b6c1f684a90736 0x128c44e8f3312b2)))) (q (q (q (w 0x3b7c0038059104a 0x12f41f5867f0242 0x33c08d80090052 0x8c74881130972) (w 0x18ac3b98ae4804f 0x48476f802718a2 0x46c220867f00b2 0x12a43d984bd019e)) (q (w 0x227425c83eb095e 0xa44128e910946 0x3bac65440278046 0x1ecc105856b0ae2) (w 0x185c0118e910952 0x261476f8383093e 0x2f54327832b0016 0x3b640138629055e))) (q (q (w 0x3ccc25487b30226 0x209474884a3113a 0x3bd2013c0230052 0x264c76f83430efe) (w 0x3ccc25487b3082e 0x128c2578825113a 0x3a4419380590052 0x13e0118ed9004e)) (q (w 0x13c76f8c7516e5 0x240138d751326 0x12f40898ed9082e 0x3ccc25784a90f66) (w 0x209474884a3113a 0x3692013c0230052 0x3bd41d589690e76 0x127c220846d0686))))) (q (q (q (q (w 0x3bcc4c98edf0706 0x105c00486851aea 0x12bc25487b30226 0x3b6c44e8f3307d6) (w 0x9c41284a312b2 0x12e41f681a3097a 0x8c7488ed90052 0x15b410688da809f)) (q (w 0x195c76f85710706 0x1e64512862b1326 0x24a43448eeb00b2 0x3940278d1b18a2) (w 0xfac7998027030e 0x1ecc44e84af07da 0x12f425484a30972 0x105c7488ed9104a))) (q (q (w 0x68c00380230052 0x118c0a784d68047 0x9c6948ee0804f 0x3b6403e8ed90046) (w 0x53c6fc8058804f 0x12e2014ced908c6 0xa4770804f877a 0xa60138e910046)) (q (w 0x39f2027c04f1d21 0x37c0818181054e 0x13c77080e108c6 0x3b6474880230346) (w 0x9c01487970cce 0x1bca013c0231db2 0x2122014c11702b2 0x13e01380290046)))) (q (q (q (w 0x68402b84a710e5 0x13c76981a3021e 0x23c39f404f804e 0x6fc358810f0342) (w 0x68c0148023009e 0x52c39f404f804e 0x9c014804f02ba 0x256420840278046)) (q (w 0x13e08783fa8053 0x8c0d189d10341 0x251a037c04f012e 0x68c424807d828a) (w 0x2ce03682a90046 0x44444a851b1131 0x3b1402680df0882 0xfbc424814501c2))) (q (q (w 0x2cc26f8f2101ae 0xaa419a802307f6 0x1b4013806f009e 0x1f4769404d80ce) (w 0xd7a027c1a31092 0x12e41fd406f95ba 0x51c6fb404d809a 0x14e40d884b88167)) (q (w 0x2c0424e837d08ca 0x8c15a89f1101a 0x5140d08075039a 0x2cc19a812d0026) (w 0x73408780230346 0x68c0a2809e819f 0x43c01180130046 0xb64512409f839a))))))) (q (q (q (q (q (q (w 0x2a745ad8f7701bf 0x1e0c23c840507de 0x25a4721867d0e3e 0x2aac3ef836106f2) (w 0xcd40d0812d00ea 0x1f2c04f800d028e 0x8c0d180cf01ae 0x287a067c1cd021e)) (q (w 0x4b42548f7705b2 0x12c0c1830f066a 0x33c0e6810f0342 0x13404f8147004e) (w 0x1042025c0670346 0xfb44e9880d0d7a 0x12e4009807d07ce 0x12c0598335025a))) (q (q (w 0x1340e6810f019e 0x9c01181a300ce 0x4242fd4013875e 0xe6c02b8e5e804f) (w 0x1acc2c88ee10072 0x118404c8927157a 0x3a4401181a302aa 0x12e00988251db2)) (q (w 0x24840a680e10ce9 0x3a4400980231dc2 0x12e4748404d9db2 0x1d44f88ede813f) (w 0x27c1df805f17de 0xcc4096823b00c2 0x4c76c804d02a2 0xfd425c409f904a)))) (q (q (q (w 0x8c02f81f101ae 0x1840a8804b001a 0x3a440098ed9009a 0x105c38d40b3904a) (w 0x3bcc06d85e50166 0x3b6c03a809f1dea 0x3d1419380590646 0x8c02f81f101ae)) (q (w 0x1840a8804b001a 0x3b640098825009a 0x227413880bc8167 0x39c00780370166) (w 0x3d146a38323063e 0x68c02f81f101ae 0x340258e910046 0x134030801302a2))) (q (q (w 0x5f2059c8251db2 0x16205ec0e5063e 0xc3c1938d510ef6 0xeac4e28f450116) (w 0x39c4ac8edb01ae 0x9c420b80db121a 0x3c01b8a3d016a 0x3bcc116823500aa)) (q (w 0x2f404f8ef50096 0x1340a8882500c2 0x68c0098e911db2 0x2564073890c819f) (w 0x40e01b80b50792 0x39c028837306bd 0x60c0be806901ae 0x15c081800f0646))))) (q (q (q (q (w 0x27c05e80cf0166 0x12c026815100c2 0x3b6474880130346 0xa4c186404b904a) (w 0x8d4028c331009b 0xc8c5b08ee102a2 0x8c0d181ef00d6 0x209476c8e910026)) (q (w 0x2f402840618096 0x1982028c1a30026 0x16fc20c406984e2 0x3bd43728d431de6) (w 0x1ecc03480db015a 0x68c25384a90972 0x3c01b81510096 0xc3c4128e9100c2))) (q (q (w 0x3b64009832700b2 0x2f4006804b00a2 0x4c7488ed902a2 0x1dfc02c404b8346) (w 0xd7c1f48f45064e 0x243406d80e70736 0x3bd405a8271082e 0x12c11d8055147a)) (q (w 0x54405e800f006e 0x3b6474880130346 0x23a2007c061104a 0x4401b8f550446) (w 0x53407080bd02fe 0x8c0d1800f1dc2 0x209476c8e910026 0x1b425c400f80c2)))) (q (q (q (w 0x3a4476c8825001e 0x194a007c0130666 0x3c1a0401183ce 0x2fd43fe401390d6) (w 0x8e00784a90fde 0x127a025c5d70f51 0x134c1e740518ea2 0xe04673405580b6)) (q (w 0x2282030c0071b72 0x2b0a034cef50666 0xe34296409f8226 0x1602056c85b0926) (w 0x25aa059c6f70ec6 0x6c1bd40bd827a 0x11c05440198032 0x9e44364045808a))) (q (q (w 0x33e1008e250586 0x361a06dcb5511e5 0x1afc62a40e78b42 0x43e20b8b6a821b) (w 0x361c4c0866d16e9 0x14ec23a411785ce 0x297c78389f48237 0x49e58788028243)) (q (w 0x1a7c4f481970921 0x478c41459296 0x213c0c64001981a 0xff46c38bcd118a) (w 0x25ac4b6803f0036 0x1e6c4b487310922 0x51e22d8c7c8037 0x56644c83c31151)))))) (q (q (q (q (q (w 0xe341b8870509c5 0x361c5e687310a32 0x1edc418416792d2 0x5a64178837105a) (w 0x106c53687250e11 0x27a438e8a9f09da 0x114c3da8d87179a 0x389c23f863882fb)) (q (w 0x13720bfc06b0b06 0x272c0408193008e 0x1c7454f841b1eba 0x2f3407e86bf13d2) (w 0x1a2c22987b51b0e 0x2262040c3670f9a 0x64a0c1c60f0892 0x1a8c5b78f1b1606))) (q (q (w 0x36a0c6c9690e76 0x20206dc9e9028a 0x20644a889b108e 0x20a20cbc3a70eed) (w 0x3d02040c8970102 0x7c647581b19ece 0x8360e881cf04d9 0x1ec43c488d702cd)) (q (w 0x224c4474223803a 0xe1211ac8871106 0xca45e2425786a6 0x2bfc40f425b8c86) (w 0x41c0a78bdc84bb 0x1eb2083c4670516 0x53e25686370bae 0x9b629b869b0ea5)))) (q (q (q (w 0x9ca154c2790579 0x2f1441a864d03d6 0xabe2e88b470ab6 0x226c45542e79956) (w 0x1a2c352808b041a 0x2282185c189075e 0x854346432b9c7e 0x1a2c04588aa865f)) (q (w 0xd5e0c48ef28687 0xabc3e38e1f1ce1 0x211c28f880b0a5e 0xde618588951136) (w 0x346a1c1c30b1129 0xe746fd806d0156 0xdf45978eb91ac2 0x444b40ab886e))) (q (q (w 0x202c3e38e710156 0x226c423851f0a5e 0x14e41c18b110312 0x29ac43e400186f2) (w 0x34f475c40ab91a2 0x14e42aa822305d2 0xc2c000837900ba 0x289445440019dda)) (q (w 0x1032174c8a711b6 0x1d84643430b9c6e 0xde640184a30972 0xe1e6108ca318c5) (w 0x387c4ae852909be 0x25a429789c10f8e 0x19f21c6c8471136 0x41c6439d97ce))))) (q (q (q (q (w 0x75c53f40018706 0x2960528b5e8707 0x3bb21c6c189066d 0x3b6a000c8990002) (w 0x6cc00043bd8312 0xece1d982148003 0x1a521dfc0011af1 0x63c0b143c390f6)) (q (w 0x211c1a188948793 0x3bf41a043d19136 0x3d0403a889708a2 0xf2434586ff12da) (w 0x225a1f3c8471136 0x3ac03a843f02ce 0x1a8c1f3896b0326 0x226c1fb855512d2))) (q (q (w 0xfb629787c687cf 0x6cc1df83e71131 0xfd634c86e087cf 0x13842718c35065d) (w 0x21403f8425084e 0x211c0b18bcd1b0e 0xcbe2cf83f71136 0x17bc0fa82470b4d)) (q (w 0x12dc19f86c70d3a 0x1e643b487090e1a 0x109421384e10dfe 0x1ec458782e105ca) (w 0x2f346c3868b1dd6 0x211c45388a116d2 0x228c19785551136 0x61df83e70002)))) (q (q (q (w 0xcbe2a385490be5 0x60d980011131 0x1ac6fe8e571139 0x1a64368406b838e) (w 0x17444b08bc6877f 0xe521f3c03d0782 0xe5220cc9610a06 0x41e88f111a7a)) (q (w 0x116c678839888c7 0x118a22dc53b125a 0x10d420644638366 0x11ec53c443586ea) (w 0x28fc5d4835e88db 0x461c8af108da 0x3340b284630a72 0x2c22b8ce088db))) (q (q (w 0x1114343835f1316 0x14e461c8c2115e2 0x361c27882ac888b 0x1e64315889b0aaa) (w 0x270458988a71dd6 0x17b444a88a9181a 0x11b429c8b11088a 0xab60008463019a)) (q (w 0x2ea461c875d15e1 0x33400082e90a72 0x3662222c463055a 0xab422282e91872) (w 0x35e406684630002 0xc5434740cd8366 0x812156cd451156 0x21443288550d96))))))))) (q (q (q (q (q (q (q (q (w 0xb941708d451156 0xad4352855514f6 0xe440594205817e 0x2894276865705ca) (w 0xf6c10288a90c56 0x21246c38bcd09be 0xf42aa889b108e 0x3bac3cc868b0bda)) (q (w 0x33445385391682 0x21e2059c00108c6 0x229c0598315898e 0x102c23784f68167) (w 0x2fc03a88b1055a 0x21240b18e13084e 0x211c0d287c30a52 0x3bac3a084bb1136))) (q (q (w 0x351445382e5053e 0x2d040cb8b690d16 0x3347558001007a 0x2ce23185390166) (w 0xbd2066c13518ed 0x23f2059c1b30166 0x140c0458c411696 0x2620d2c4610596)) (q (w 0x361c4b584df026a 0xab62308b0101d6 0x3fc066c0cd12d5 0x106c277815a8597) (w 0xf5c09b813901fa 0x5dc2918bcd1b0e 0x5940d288970116 0x226c05980011016)))) (q (q (q (w 0x4e62318895108e 0x137c294810d0e99 0x21643f3809901d6 0x225425d84611782) (w 0x5dc1e483fc821b 0x2cc09c810d112e 0x2254423889b0002 0x118453b834e821b)) (q (w 0x107c3e188950312 0x2cc44a810d1146 0x4361c681b30002 0x21242978db90f8d) (w 0x211c44d803d040a 0x33341f641398d16 0x45c56c87eb1092 0x137c09c88a902ca))) (q (q (w 0xf45e68d87082e 0x43400088471136 0x99a08bc0b3114e 0x41c7704139839e) (w 0x45c7488ed90162 0x43401e80b30312 0x236c07340018002 0x41e16c80e68167)) (q (w 0x1a0c2ef86431cd9 0x41c6410d8d0a 0x5434687708003 0x117c08a85cf042a) (w 0x21e43f08e210756 0x211c44a88a71142 0x1a8c77587411132 0x11d43d8876912d2))))) (q (q (q (q (w 0x17b433380010a7e 0x429f8594822f 0x5dc09a831c82b7 0x21e408a8007079a) (w 0x30e40ad8895114e 0x229a08bc001022e 0x45a0adc2b50166 0x300c2a7411785f2)) (q (w 0x59608b80010a7e 0x26945958735079d 0x14bc3e384370f92 0x211c44d8115000e) (w 0x17a20d2c315114e 0x1f244d28b2b1f0a 0x45429787c7086e 0x228445388471136))) (q (q (w 0x1f843d887690166 0x59408b8001114e 0x228c09182f4822f 0x45e08b8001114e) (w 0x108a091c0f70319 0x111c38441658a7e 0x22620c6c2150d1a 0x2c3c4954205961e)) (q (w 0x45c2a0431591e6 0x136413f8a56863b 0x148c0bb81350182 0x1c08e8a61099a) (w 0xd3e29f82b5022a 0x21e446d82910de1 0x22b467686e3069e 0x227c44a80810c56)))) (q (q (q (w 0x226c42388a71152 0x1e643a086f50312 0x45c229878b1dd6 0x14fc18e87070002) (w 0x59444c40818002 0x45c00088a9161e 0x18ac4c240818102 0x229c45188a9113e)) (q (w 0x20608b80810002 0xba20b2c6dd0455 0x59413f8291856a 0x1e2c67686110196) (w 0x18ac57284530dfe 0x229c45487e10d16 0x45c000889b108e 0x92c1ee40818102))) (q (q (w 0xb841728d350bee 0xf2c08841178ae6 0x3c3c506855b1e8e 0x454003852f0f8e) (w 0x1744535825b10f2 0x3bac37a88471136 0x59644988a2800f 0x226c75d88a9000e)) (q (w 0x1fc2003c89f114e 0x45400a827f8d36 0x211c44d889505ea 0x226409e813f114e) (w 0x445381a50002 0x229c44d88a902ca 0x40408007113e 0x22541b08d14800f)))))) (q (q (q (q (q (w 0xe9444b851d091e 0x136426d80990882 0x14bc26f84170f8e 0x226c08a8529179a) (w 0x3bac3a0889f108e 0x2cc4b487310e3e 0x22a400088a70102 0x6963b084128167)) (q (w 0x2ca17aca6b0059 0x1f32003c007026a 0x45218ec4dd031e 0x138a08ec7e7023a) (w 0x11c43c88bb50af2 0x132426580050d1a 0x10dc20883a5042a 0x3ca453b807f0f8e))) (q (q (w 0x1e64423889b0312 0x5c03a873b1dd6 0x25ac4b486a30326 0x226c4494005913e) (w 0x226400288a3113e 0x40038081114e 0x3c41b98866800b 0x3c629e89bf0ec2)) (q (w 0x17444db83970bd1 0x190465c8866869f 0x134c615861f1092 0x10dc1f384110a7a) (w 0x3ca453b87c7007a 0xe360c980750312 0x118406981191091 0xe340b240d3807a)))) (q (q (q (w 0x227c05989690d46 0x444d88a71152 0x2ce0408005000e 0x4662e88bdb0bd1) (w 0x225a0b2ca411145 0x229c43c80ff05ea 0x3bac37a80050102 0x1600380b312d6)) (q (w 0xe52003ccf30231 0x14a429684df082e 0xbd610280048167 0x229a1c6c3171a89) (w 0x63c455411d823a 0x1a2c423889b18ee 0x50a1cac897026a 0x11c06080fd1e06))) (q (q (w 0x1bd425d831d0f9a 0x4741ca40479dd6 0x404082f5026a 0x1f9c0698a7681fb) (w 0x1a3411540d380ea 0x225c07b811d80fe 0x64c075801701a6 0x25a435180fd12d6)) (q (w 0x62417a8081000a 0x445388471136 0x25b4063808681a7 0x199c287816b133a) (w 0x22540758879108e 0x2af429e877d0dd2 0x118405787e70132 0xbd425d80050002))))) (q (q (q (q (w 0x4d406988db0102 0x31c0fe8128810f 0x2dd44ce869f062e 0x21c44b80ff08a6) (w 0x211c44d8081000a 0x21e4000889f114e 0x25ac043c0d311b6 0x314427f880a8133)) (q (w 0x1fac25c83bb1646 0x2bc29e809901de 0xbd400280810002 0x606988db10f2) (w 0x21c000810b112d 0x55a000c0d310f2 0x1372002c191026a 0x6cc00040818756))) (q (q (w 0x186c323889c8003 0x1faa043c5d1136e 0x128444e40998c6e 0xb2460b8d80815f) (w 0x34e2c38e650542 0x34c44e84a10725 0x12644cc40d38b0e 0x42e0d3853b01fb)) (q (w 0x4a631f82f30cc9 0x22aa0a1c64706bd 0x22520fec6a5041a 0xd02106c8a3083e) (w 0xdac5e9422b85aa 0xbd6025848085e7 0x18ec1148cb10591 0x2dec26d422985d6)))) (q (q (q (w 0xc7604584d485d7 0x29c474f824f0ab5 0x14e4069424f9986 0x1faa069c587010e) (w 0x16341af436b8952 0x82e105898a872b 0x2f321c1c1dd0705 0xe5e3c0896d1486)) (q (w 0x225a002c9650009 0xf2607f80ef06d6 0xbc62aa84a105e1 0x2ca1e4c3c912d9) (w 0xe0a002c3c1000a 0x2662084c1090226 0x24d451543839926 0x3c4c2c843cd94ba))) (q (q (w 0x3d1c6598b5e87af 0xe9459243db886e 0x9b60ea826c87bb 0x299c1af8a1b0711) (w 0x1ae41b7438995fa 0x3ee07f80fb01ea 0x21413e827b0cf5 0x114c34f896d0586)) (q (w 0xfb614c886e87cf 0x2c341d4873706b5 0x1de42e08a2709ca 0xd6e4b4873b1dd6) (w 0x9ec3aa836d0cf5 0x343c1d4c57704fa 0x226c1008d690586 0x1a7c4508879113e))))))) (q (q (q (q (q (q (w 0xb021fec4530eae 0x80404282c307da 0x63c4f843ed807e 0x107e58584b88837) (w 0x1bb40c883ed0329 0x346444a41958d7e 0x1aa2222c89f1132 0x5c046c08d0d22)) (q (w 0xfe01f80c1088f 0x36fa22bc4850c45 0x2b6c5608417052a 0x1124575429594ce) (w 0x22a46cd88a288bf 0x3142236c8990f8e 0x11be6ce83b507d2 0x10642e88bab15b5))) (q (q (w 0xf1c0cf441992c2 0x5f2238c00d02ba 0x1294178417d961e 0x27fc6f78c6c85e3) (w 0x11046be80a888f3 0x11ee229878b0c2a 0x30a2242ce9314c5 0x77474144878b7e)) (q (w 0x122e0078f4c8913 0x123e211852b1311 0x123c1e084350b21 0x12be0218446891f) (w 0x29844f282570795 0x122c03d840084af 0x1cac4e085e30a4e 0x19743cc879f1406)))) (q (q (q (w 0x4414407b8ae6 0xb640b2889e8803 0x14fc2ca8165914e 0x132e4e386f8896f) (w 0x462087c10f0a59 0x17445088007113a 0x3514187850a800f 0x15742b889b70866)) (q (w 0x133648a84530eae 0x7400380d70ad1 0xad422987571c4a 0x1334269c8d10ba2) (w 0xad426389151b16 0x5941278531096e 0x29f425e89b6896f 0x26044b886290ae2))) (q (q (w 0xd3e1a78412899b 0x59425b800f18c1 0x1a5c18b8a1e896f 0x18d44d582c10186) (w 0x260437684d58af6 0x8043458971144a 0xb64423889b113e 0x229c25b88a909af)) (q (w 0x14fc5858480896f 0x2d0c1f4804a89c3 0x13b64a2863687d3 0x13be31b85050095) (w 0xcda27bc08510a9 0x1041a34519856a 0x211c44f89f1132e 0x35141158b69053e))))) (q (q (q (q (w 0x1a9477586f5068f 0x120446b851b8d16 0x167c29f84231616 0x147625b84530f16) (w 0xc3c167881513f9 0x147e31d8d4516d2 0x2eda295c1cb0942 0x2da418782cf1412)) (q (w 0x14ac1f4852d9a8a 0x184228ec4b70a3a 0x231229bc54b0a8a 0x146c2a388f719ae) (w 0xad45ae8023003a 0x114c3ab8eeb0dea 0xc3c2eb88208047 0x244228dcd450a5a))) (q (q (w 0x14740114485890a 0xefa011c4b70b3e 0x74412382330186 0xaf41608041002e) (w 0xefe10089f1132e 0x104a28ec33b113e 0x17cc20b8571131a 0x8b42db85bf0bea)) (q (w 0x2c2c4f8899700ea 0x1474167889f0a97 0x3bac3bc86f50b3e 0x14fc34586ed0d4a) (w 0xfea28ec8a3096e 0x14741f485698c6e 0xfa6011800f096e 0x2d6228ec3bf0675)))) (q (q (q (w 0x8b444a8b2d090e 0x122c44f853f132e 0x1a9477587791146 0x8c4b4871f0d16) (w 0x389444a448787d2 0x122c22987570ad7 0x16fc15f87a88af3 0xddc4648b2d07f6)) (q (w 0x14c477587790af2 0x121425b82b50b76 0xfa424385bb0a62 0x114c3ab80230916) (w 0xd1a011c4b7056a 0x1a9477586f51136 0x2dec02942bf8d16 0xafa1a3c3c109f2))) (q (q (w 0xdde1d782bf8b3e 0x2cb428985750f49 0x13b444a820d19ae 0xb5416889f100ea) (w 0x228c0e0851d0f8e 0x211c44f88a91da6 0xafc24580230b3e 0x3bac3bc87410dea)) (q (w 0x1d5c34586ed0d4a 0x12e2011c4b708a6 0x293c27643e9928a 0x12dc76981c10f8e) (w 0xafc1bb83f70312 0x1216272852686ef 0x743f580f302b1 0x117c44c40f3856a)))))) (q (q (q (q (q (w 0x10dc217445f9152 0x121e5878830885f 0x2ffc31b44ed9082 0x15e634d88ac89f3) (w 0x212420380750209 0x52c5308f8d074a 0x22543e3847106ce 0x14fc1d7889f00ce)) (q (w 0x1c7c245800f0346 0xddc1fd81c112d2 0x50478a4407857e 0x13941d6810101f2) (w 0x2264454845f088a 0x6cc2038847112a 0x122c4b487310376 0xddc29f824f057e))) (q (q (w 0x15ac44f424f8046 0x3c3c44e8602875b 0x15c454886790c7a 0x70466b85310f8e) (w 0x8c44f8895075a 0xad425b84530eae 0xddc12782bf0916 0x93e1eb8dbe8047)) (q (w 0x43e53589c3021d 0x226215fca251081 0x149401f848f1e2a 0x2cb42fa8269112a) (w 0x215412582470576 0x15fc08080f90dde 0x1a943c581450546 0x1f1c4c089710ef2)))) (q (q (q (w 0x3bac3458453143e 0x19c51281c10376 0x118c423889b1146 0xb6417c848b0046) (w 0xdde1e0819e807f 0x21ca01fc03f114d 0x133417443d78296 0xfc15a88a711b6)) (q (w 0xbe40078382807f 0x1f8a01fc023007e 0x1d417842e98c6e 0xfc01183d10792) (w 0x101e2828d4a8793 0xca431b85d70d01 0x2f2c08844458c92 0x175c27e83bb0d0a))) (q (q (w 0x118e2c78c0e8223 0x1bd401f8b5d0131 0x123e28c81111dd6 0x23bc31b87ff1e81) (w 0xad45fd85710be6 0x263225bceeb0ef2 0x163c2b38565043a 0x13342df84b6899b)) (q (w 0x26d225bcc430bae 0x16dc1f1858d0286 0x17641288f6317f6 0xdaa0a1c1ef03d2) (w 0x3bac37a803f16ba 0x22642f0816686d7 0x114c3c588d71146 0x7401185551dd6))))) (q (q (q (q (w 0xdae247836b056a 0xfc1b5858712bd 0x18dc748436b8046 0x3a3c2228e7887c7) (w 0x9442df85f31e12 0x3bac28185430ef2 0x13345fd85710b1a 0x122a128c00f17b2)) (q (w 0x50c01f8023096e 0x8c01f82b504a2 0x15a401f414386d6 0x9461b5800f09e6) (w 0x101e32484070ad1 0x60e229878b0305 0x39bc6b585d91a55 0x101c1fd81830c52))) (q (q (w 0x50c298825100ce 0xdac2458023007e 0x18dc08881828287 0x18a46f38eaf0a62) (w 0x21c30d8825039a 0x50c2c385d1136e 0xfc1b5800f0916 0x120400e40878046)) (q (w 0x50e2f58c428223 0x12047574183810e 0x8c01f8183079a 0xeec60482ea8307) (w 0x60e04381830e0e 0x3482128c3d11051 0x29a1b5c03d0782 0x17ac1b5803f0c6e)))) (q (q (q (w 0x6fc6a240a7810e 0x18dc2418bbf1eb2 0x282c1af8d6b006a 0x34ec1cd843d04e2) (w 0x29c1e6858716b6 0x8c01f80870306 0x5c4004819e806b 0x9cc656850f041e)) (q (w 0x11fc46083a11452 0xbbc4f984bd162e 0x161c24080350b5a 0x21c01f82b5014e) (w 0x202a01ac1830046 0x2254128845507ae 0x19c04388a31152 0x16e41b5823d02a6))) (q (q (w 0x29e01a83bb06a6 0x1de44518b2d1129 0x30cc5198d9d1dd6 0x21c01180a70b7e) (w 0x125c39140a7806a 0x282c6128b4d14aa 0x161c6e58f7b17fe 0xd4c1ac83bb014e)) (q (w 0xd6011803f006a 0x226441483c90445 0xfdc0118555056a 0x293c0828848814f) (w 0x1fac63d8a150f8e 0xb5c7ac84170856 0x22645b48d450266 0x21c01188a31152)))))))) (q (q (q (q (q (q (w 0x29e053818907ee 0x68420a80eb0851 0x3c5422f8135074a 0x7042728449149e) (w 0x68c1fb88a91132 0xebc0a9c1890916 0x1212053c087014e 0x1d044548899041a)) (q (w 0x21c05381719dd6 0x18dc0794183806a 0x81404388a881e7 0x377c3e34035806a) (w 0xd476981c10c6e 0xd601f80230306 0x35746d5866b07e5 0x1de4352878b0d9a))) (q (q (w 0x3bac34584530d2a 0x2da46a282d105aa 0x211c44d88a31152 0x195401185550b3e) (w 0x108c2988087007e 0x60e01a8245014e 0x24d404383cd01e5 0x8c01f818314b6)) (q (w 0x371a0c1cd7901e7 0x34b432881a195de 0x60c73285d504de 0x21c011803f01e6) (w 0xcf2079c03503de 0x3e3410788491182 0x704238814b0f8e 0x7a41d78ed300ce)))) (q (q (q (w 0xfc15a800f0346 0x60e01180f3006a 0x282c0e68e730d61 0xe6c3b0843704b2) (w 0x29c73285d51c4e 0x68c01a8023007e 0x5c2053c18301e6 0x5c60538183010e)) (q (w 0x61c328812f1b8d 0x282c0e686b11a5a 0x389c1cd826f04b2 0x29c0b88e650baa) (w 0xd40f780f30346 0xd60438023007e 0xfc01a8be30a81 0x2f8c1a382b50046))) (q (q (w 0xad4011803f0a76 0xd7a043cd79006a 0x29e00683490862 0x11a40f783590285) (w 0x29c1cc8bdf051e 0x14ec5f183471816 0xf1c0ae82ea81e7 0x1abc0f48142825f)) (q (w 0x29841dd835f0b1a 0x14ec5f1845b025e 0xd640f78b56825f 0xe645ef8469051e) (w 0x3412b41438a76 0x3629d81430012 0x3cc006812f066d 0xfc5f18087001e))))) (q (q (q (q (w 0x3601a82b50046 0x14ec00681a701f9 0x36011803f006a 0x2442011c3550435) (w 0x9f46b9403582c2 0x6401fc67b0d86 0xb441358267048e 0x8042b98577067e)) (q (w 0x35a445088a316d2 0x211c44d889f0fc2 0x1a9477586f5056a 0x114c3c587570d16) (w 0x2b92043c667001a 0x123433d8615053a 0x15dc08080f904ce 0x228c1fe820114c6))) (q (q (w 0x227c3f08d691142 0x1a2c35282b51136 0x34229878b0eae 0x2252043c0870916) (w 0xffc20b8075081e 0x2abc1358361074a 0x22a41008a6315ee 0x227c3f088a11146)) (q (w 0x1a2c3528eeb0ef2 0x1ec43b484530eae 0x1532043c087001a 0xe5a079cc730a06) (w 0x74409c40fd81fe 0x4e60b38898825f 0xfdc4c7801d18e6 0xd6444d85551af2)))) (q (q (q (w 0x1bd41a088db0c6e 0xc5c6ae41439dd6 0x50c454815d8b82 0x131c5ae82d10fd6) (w 0x228445183411a8a 0x155429c82b5108e 0x3bac3bc86f5010e 0x27542a64143801a)) (q (w 0x38423541618a06 0x140476e818108fa 0x16a459684ae82cf 0x1bbc33d85c304d2) (w 0x15fc317810101f2 0x398c19d865b028a 0x114c15a88a711b6 0x3bac3cc87790dea))) (q (q (w 0x1ec43b4868b0d4a 0x5c600688a11136 0x23c02f8edd0205 0x13c631823f08d6) (w 0x1b472d8e4f00fa 0x19c00783590a0a 0x68c1d78ed31f1a 0x1841d58894809f)) (q (w 0x52c04988991e36 0x17e450813513a2 0x5c402f804f0c6d 0x6240dd81c10f8e) (w 0x1cec1d78ed300ce 0x34333848b12d2 0x4bc0a180871146 0x75a027c68b0d4a)))))) (q (q (q (q (w 0x54c2b38105007a 0x233c3e38097142a 0xebc76980670382 0x105c0a180870a72) (w 0x17042f98571155e 0x1de4450804f1152 0x13e451800d1dd6 0x27fc23c82a70d75)) (q (w 0x1f6027800d056a 0x2edc25584fd13f9 0xc3c3f588150c6e 0x2da46a28ae7059e) (w 0x7b43d440878c76 0x1a8437e85bf1382 0x16fc3a4408f867e 0xc3c5db882109be))) (q (q (w 0x21c17c408f811e 0x3d442a4087809e 0xc5c3bc8d5c8127 0x2da46a28eeb05a2) (w 0x22c46c34103898e 0x2da46a2842705aa 0x26c4c741058efe 0x22a204dc48106b2)) (q (w 0x226c4238087020a 0x21e451800d1142 0xb0415e80c3088d 0x344c292817b0672) (w 0x1f44548231155e 0x8040b289f10eaa 0x228c423853d113e 0x3bac3bc81c10312)))) (q (q (q (w 0x22841d7868b0dda 0x179a03ec087001a 0xc3c33386ef048a 0x54e21282068287) (w 0x50c45485c10efe 0x26042bf86290546 0x229c46d8e63143e 0x228c44d8847056a)) (q (w 0x228477587990376 0x15a20b2c087001a 0x39bc7388bb70a0a 0x3ac0e241718c76) (w 0x28541b089d10926 0x233c3bf84170b16 0x1f40b281711152 0x7043e389690e62))) (q (q (w 0x13c1d78ed300ce 0x21c245800d1142 0xc3c2af404f9146 0x20b203ec52d1a8a) (w 0x6aa043c83b011e 0x200c4208db500ea 0x12a404d848106fa 0x14041ce409b856a)) (w 0xeb421787c682cb 0x227c3f081c114c6 0x34245804f0303 0x307)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,8671010155020405497970),(2,71032472508556702566834198),(3,5132063720829809803319381054832754),(5,98967590600839),(6,15772106807),(7,1761313),(8,9298275986130812846194),(9,1761336),(12,517972787932028935),(13,927789354141868054),(14,14362787926),(16,1058472920454586482),(17,76473745650166570784825548),(18,114363102060679),(19,8486470661086244921458),(20,954876934013198478),(21,1080982120619196528),(22,986406528108871734),(23,136903090692231),(24,1139547609352339570),(26,8855491124144945102947),(29,128103306305670),(30,14698537099),(31,276878198151856822903196080689049770859957377495744518),(34,58830448975883),(35,4442157219342587112261763931037723),(36,12214755382),(37,9335174026811630264434),(38,465521978768795551508016021619),(39,16107651127),(40,968387732626915470),(41,8670960626971927199878),(42,1053958324973297819),(44,138549069316129),(46,1117005969499996192),(47,57493857473529385061198392076962521175),(48,70730683825116388485349511),(49,139104395567159),(50,936862535705043083),(51,12483526689),(52,15704342561),(53,596753294007457792766359249038),(55,968390482211733654),(56,963872585443115031),(57,100060859990047),(61,2454453846526764026760704989528098),(62,1139547609284624416),(64,3948067152569081389070),(67,626472924366038413537974681630),(70,193128923104871765245213884422),(71,9335173960283995103264),(73,411077715827804150256752676728406389481478),(76,136902889390104),(77,623997043955466818996757479479),(79,968389382498361479),(81,8671010166567828144242),(82,8634071641874446803142),(83,616565172294882412767007105138),(84,58830449360938),(85,11807033213143613030432),(86,8276094731445308154164325199904790),(87,1121528812796518545),(88,113811735502881),(89,1585396276149215264),(92,9335174030107010637969),(94,409845160357314579),(102,986336149297684502),(103,886458763679773548575596142614),(104,522480784801194034),(105,76473745654668520271782003),(107,995415378846400626),(108,1080984319642722416),(109,127248593081348227099713558),(110,950359589014364275),(111,68727597850679),(113,8117409665079062012051),(115,139096341544992),(116,102814740168737),(118,37480869822617558502866972),(120,5132063720829772909830683879923826),(121,5132066196407619976145780923236467),(125,193140409412957761349448032266),(126,69823103854494315222138911),(129,37783101313562658608529440),(130,37783101309057959469531168),(131,139096341536800),(132,8523364149783419871370),(133,1121528814138876018),(134,5132063720829256211825641298739257),(135,8892393559564275343392),(136,136902889357398),(138,126456119214201),(139,61147003124512628533347503399548428322),(140,9335169526511544615120),(141,76473450479741743960539250),(142,2535600812170365878114905330147334),(144,594280739692380548069488574486),(145,156547502900490542402913964823707813863430),(146,517972787999858726),(147,1134990675088244760),(148,1121523862712033394),(150,12214255649),(151,2474019),(153,68725584298016),(156,539798076422248439209251160096),(160,10276976397484404739489798),(161,42041784868923200195219892078146502684),(162,15532703508846111809558),(163,1121520566727778418),(164,188029843726418),(167,9335174026811562729586),(169,2535600816102105216257624163811362),(171,8080583716077746520086),(172,76170370253870533819236374),(173,1139547057649279008),(174,61147023404446352143336129904047980578),(175,47834259308566),(176,626472924366164547868888203418),(177,450378656582459406),(178,1139543211708637341),(179,5131991912145547659635698408038515),(180,69521278372140895469199390),(182,26297162157928485549760538),(183,3579439764158967585178246059538173872339894287),(184,76473745609591838510825505),(185,563014282167058464),(186,202317723697169),(187,43432857034778),(188,11807051201152098238494),(189,563012083009683516),(190,37783138171013764282368032),(191,75264524642080826546430097),(192,59487841451514923848108278053903720481),(193,108207347195540167113236513),(194,9150666050928169631776),(198,1282428976983931286263464048971205446595592198),(200,1288047087694594070),(201,1288047087694594062),(202,130870426294833414276374550),(203,1080984316354281584),(204,202324166189164),(205,127008760782983),(206,113808983597131),(207,8080637785666051260531),(208,1121530463808970784),(210,1085484072321990798),(212,8671010164368804855922),(213,30238650343438),(214,1139543211708235809),(215,9297870667658014490654),(216,69519949954315977711378519),(218,21542699040),(219,9335137983717805637662),(220,1139547610761617589),(222,614090803521047510010643480606),(225,1058456975187476648),(226,7637668203529170501777),(228,4612203994514123972650),(229,9335110967620418527346),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,92918531571846),(242,33801217365467661710479232388333880489371964375074),(243,99515601338502),(248,69521278227999316228489303),(249,1728663),(250,194621209362531),(253,31133529438102815655477258),(254,1950113616380551182),(260,1751943688038268943),(261,1040430481513177223),(263,100066833784966),(264,508966138433789994),(266,409868250168680467),(267,7302553858654636807934968194465862),(271,8892389116448727548018),(274,1139531116678127770),(275,76473745654661374050680946),(276,76473745654668521144508530),(277,175925551767584),(281,1342130966025822218),(282,614087779435349809391328477216),(284,1117024656499859488),(288,128654404575370),(289,33801217365467661710479232388333880488271714467872),(294,15053047625036465766440),(295,1058466322848129171),(297,70729835063185730297741448),(301,9335137998011993661554),(302,5801383212056397883288890477117471),(305,136901412724822),(310,4206335084793312657414),(314,72543223819644666194804872),(315,941365585442832528),(319,247615513834210991420383248390),(320,1378164161628233746),(321,1117024661197946912),(322,1139534963089514610),(323,8523328107241766830103),(324,1058472916629209118),(325,100617327632498),(326,102816350888050),(328,1135043458022400055),(329,819754100241612915),(330,71032472508617733045485598),(336,1085494517749325969),(340,1396214294534086694),(341,9335115470669350404252),(342,69823546725036846611693599),(343,626472622171607642554435346547),(345,75264635128894884081246356),(351,9297870648418910011422),(356,9187564043223227007144),(357,986336150841196575),(358,247603725516224686323537100806),(361,123617129618052973334986786),(365,8855491084563197567006),(366,122414291183437625738649622),(369,2751725593),(371,6490997545790706143305672766152736),(372,1121508468004732952),(374,8523413693780991590568),(376,1121523315238363278),(377,12322888955435275247623),(378,9335174026811630346354),(380,136351924543520),(383,9335156003616356540603),(384,1058466322915647630),(389,103370832354941638869213271),(392,8670960626971792859293),(394,1135043460169924640),(398,8080619722334240243743),(405,104580717310630175957442586),(406,856725236946700783730016108570),(407,24696987749),(414,581898015048859899945064489075),(417,450403395728310303),(418,517963990765592607),(419,9298240006267967594703),(421,10551947455322220773387),(423,626472622171607642006022119566),(424,1342132619454013450),(427,119852807495711),(429,170159960976382567133716783308601202655238),(430,9298244509318241820880),(431,14228750536),(433,297137346941367964621597106216),(434,963857187179053078),(436,12619077196526933065735),(439,12027664488512367419398),(440,846849518568709254457546358856),(443,71032472540147878844317811),(444,623994626251401542333050617880),(445,517972787932479526),(449,1117021915708047474),(451,76473450412163007182512242),(452,39050737872673166026963666435117793394),(454,8388976672),(457,8560329705974331482318),(458,1121524415823773900),(465,1693419988130259017),(467,131956093378672),(468,156548666299549981262365346657071635259430),(471,12483543073),(472,12175256455500821782538),(473,6693457639999320171120349900070922),(476,1116992773749473310),(478,113254932422687),(479,93702893330992471053107255),(481,2028377149487147582856308617043978),(486,9187564045425673199823),(488,113262180171807),(489,11437499269896189689875),(490,1630361895557537869),(493,72846414689906435355443345),(494,914293953456300074),(496,106394770266964405961097232),(497,136902889160737),(499,19109822904840388575423500195379535894),(500,8670938102373096235150),(502,767557282543071781576851505167),(506,1382623778508455942),(512,16644522142),(513,13023851694695525900302),(514,1504246261309030414),(516,1558357079889764378),(517,8523382166934332252302),(524,1139543212648259791),(525,463901000269520919),(526,66528037429321),(527,9335110971468709224601),(528,76170370127770295754121246),(529,1058470171944542394),(532,109407246106646),(534,9335043406478376927403),(538,1040445326933696657),(540,76473745564589931191795826),(543,1040449725315334286),(545,995413179554685074),(547,193128923104894284342929514506),(552,1040449725315358862),(553,420),(555,995412629731557490),(556,1139528917520367730),(558,27649605664),(560,120410953375858),(561,9187519004480456212649),(562,118211661160562),(563,120410684416114),(566,106394770366084286807932960),(567,8523382168583600185458),(569,921139219441970303187357696050),(570,9335137998015014060238),(572,76473745587089785239273586),(573,66194370739048437453832234),(576,16711868620),(579,981871588574232606),(580,9150666051473898553478),(581,704545),(584,188022327492630),(586,1540278906820018198),(588,1085496717980836020),(589,8670960626972396986483),(590,8523413693780991590534),(601,16644751512),(602,9335169526511544483992),(604,14430077081),(606,1810641),(607,50033617788953),(609,3357699275819103510550),(610,1558296054712647754),(611,8120623136),(612,1558296054712582170),(613,97020761649607368019206182),(616,128657693171867),(617,2821381867769869707152155021594529874902966304),(618,3456785667062653816622314902985152162431287330),(619,1035930177266196535),(622,463918595677175822),(624,76473745627646373356232819),(625,1747451637243011144),(628,563013732679770189),(629,61964384938171274156474513),(630,1135026963468255262),(631,9335174026807401980018),(632,1824026575273435208),(635,50180385232885341673543176344058347535),(636,9187564045425739767953),(641,139103053766856),(643,9150580474289180573846),(645,76473708761182573486997692),(646,30239187271703),(648,6107168797),(649,1585335794150318160),(650,1058466323184050376),(651,247615513834305568113009352727),(652,12483543095),(653,9335174026811226865696),(654,96725503910641402393329719),(655,9335174017465243811872),(656,4868347819558284349343113641451546),(657,43432857034774),(659,23623073872),(660,23623073824),(661,76473745627638126481391648),(662,9335174015265683685408),(663,450378656582459409),(666,76171514199766512648708300),(667,203417369485362),(668,15705333875),(669,129208120270962),(670,15705358563),(671,15436898419),(672,138553096355872),(677,500945827596528493688457040518708980408375),(678,76473745650166570851860680),(679,139104396075212),(680,1139547609620996210),(681,76473745654661923538010226),(683,1121514515318685720),(685,1139543212648005808),(687,1139547608681250930),(692,16711778337),(700,7139717695721269563367513435226118),(705,1121528812594897041),(706,891425031574052344718489354278),(708,76473450461718548955234418),(712,121510733349021),(715,626472924144713527747822157938),(716,515045622238861879591110434838),(717,86871821565985),(721,3948067150369521065998),(728,9335137998015349203089),(730,2028456387322359838346022978994186),(733,9335174026812032729202),(741,391843406298734606),(742,76171514199766513923522731),(749,1058458625931436205),(760,986403230916870298),(771,9335169526511544524915),(772,12175256457150223441930),(773,28790456352),(777,63779392602162),(779,134705409843314),(780,134705409581170),(781,139104597410001),(782,124808731189362),(784,134155586650226),(785,134154512908402),(786,9335070435223637811314),(787,124258908258418),(790,1693419988063002680),(795,16711778457),(797,139104933027954),(798,136905641074802),(800,139104664330354),(802,76171514199765411257778348),(817,1139531115805499549),(820,1058462474557333643),(829,32342455257716895141478406),(830,139103053611165),(837,432),(841,1787947744971800582),(842,14315123789751604543522),(843,282280554021248159845097685010),(844,1823976541990764550),(845,1841990940500246534),(846,15089887040847405711394),(847,3449143),(849,3514655),(850,3547439),(851,1080990366620844071),(853,11031603344631304355874),(855,8671014676762847412338),(858,3383583),(861,9335174029561348718773),(863,3547423),(864,277331515939561726010775109666),(866,1769969634775760968),(873,8670956116774760177821),(875,56628540162062),(877,68724845707293),(879,16322417255883433553510406),(883,409871548636438542),(885,1292563332980850710),(886,3547447),(887,307039355139001662269479469084),(891,1824012830304206920),(895,3547457),(896,114363102478471),(897,2028471242300489109506482273075206),(899,1085496717980950733),(900,1747451636638908488),(901,15638102220),(903,711649014735487006),(906,98968060395688),(910,3481935),(911,3514703),(912,1085494517682487497),(913,127006882013353),(915,9335038901779036323954),(916,990912328638914717),(918,76171514199766513923932342),(919,4243233078744013463607),(920,3514711),(924,1022419930287661190),(925,3514715),(931,1139531116342493384),(933,1058466323049701515),(935,389297983337212001704737635417069237452806),(938,344102),(939,3449191),(940,3481959),(944,132505379938511),(947,69520835506141546326319119),(948,3416427),(949,3481963),(950,76473745609623726764548210),(951,1121516168144322706),(955,1080944184179867760),(958,8670956121173276180594),(959,68727060914256),(962,1139543211641364653),(963,16980254908),(964,3416435),(965,3449203),(966,1017933926738837618),(967,74962293205176722878677106),(970,4125806661722910743014263376384913609589063714),(974,1116972981198831736),(977,1053941280395296874),(980,1139547610761887858),(981,10551929453568162258970),(983,1058470171944542378),(984,416),(985,136350046027809),(986,424),(988,139102986346675),(989,6715299469140554866704),(996,1085485721588998279),(998,56630687948822),(1001,3691249689),(1005,14942272545964605792262),(1008,1053968769125081187),(1011,986406526230118514),(1014,9187582048277229666418),(1019,29922832695026112912244742),(1027,1499166),(1033,138553096110173),(1036,1053929184693141537),(1038,936862531476611143),(1040,1139547610761625714),(1042,10604380193),(1054,8707921672962383143112),(1058,819735405792378934),(1060,102264380407942),(1061,2332739578539273610330219106025504),(1062,98967590625448),(1064,927840490828922958),(1065,56826525286096902824425371630515077126),(1066,6125535306748698934758688518455302),(1067,9187564045425673101465),(1068,86322065752154),(1069,1837537374155546696),(1070,76473745587107379573063794),(1071,1080977172481056822),(1073,121510397804696),(1074,1823976542863245327),(1075,76473708761179823500034248),(1081,986399382491603098),(1085,14351814606019314769930),(1087,121509995208846),(1094,1044962122311057585),(1097,37481165033591828967620640),(1102,132505379938449),(1106,1139547609016713330),(1109,15975330746489054158862),(1110,15054128499942016802848),(1111,15975330746489054158865),(1112,37782621630646255477915682),(1113,9187518998432672465041),(1123,1035941176207327271),(1131,1666451723256750181),(1132,103371201177208933120139334),(1136,9150666053128802877545),(1138,6912663594),(1139,7626810007714714941075601494573086),(1148,1035926881885814886),(1152,8043744285425212391538),(1153,55497297290311987246705503494408912910),(1156,9335137998013873062076),(1168,842271545871089778),(1175,1504264403250921542),(1176,9335173996571838972018),(1178,9187564045424532250829),(1179,113813011112078),(1180,1612416773058781282),(1181,166029074620433),(1182,2941249),(1184,8388870173),(1185,770202407363797126),(1186,1058459725644046478),(1188,252219173399347214),(1189,3449209),(1190,544997684231471136),(1191,72846488431799449416040480),(1194,75264266383184937218597068),(1195,3383599),(1196,116562259992721),(1197,544999332760715296),(1198,119859250954272),(1201,9335110971468507898056),(1204,428),(1205,17594266632214),(1206,17594266599438),(1207,1121528814205796521),(1208,8121024568),(1209,1697887849535553558),(1210,4612194984015327363104),(1211,968390482009923719),(1212,4464580496828504932390),(1214,1080950781651853342),(1216,8121122872),(1217,129206643695786),(1219,9335137993614417010803),(1221,98967590600871),(1222,9335174025161289031864),(1224,36574175471421786637852686),(1225,66528037625936),(1226,626464461073684928479320195186),(1227,166033168457770),(1230,30790016974870),(1232,114363101986887),(1233,508950190749900822),(1234,1085481323139833991),(1235,171154380106678286),(1236,1121511768218574962),(1237,1396182408629731366),(1240,1288059732078305294),(1244,1067469673812541582),(1245,76473745587108476802629746),(1246,4612231017210392838176),(1247,1139534964968824946),(1248,3514721),(1252,927841589400092687),(1257,1040449725382910154),(1258,1139531116141191322),(1259,6174507040),(1260,3481903),(1261,1035947773277192231),(1262,1121528813870399654),(1264,3383607),(1265,391843957598109727),(1266,1040455772025569414),(1268,3449175),(1270,65889777709046191922167814),(1271,16926990841650492131688462),(1272,6912663566),(1273,132506722214088),(1275,3416445),(1276,1085496717511106767),(1277,1058466322848104590),(1278,9335151499467107565724),(1279,1139547610090455154),(1282,124259109585010),(1283,3416411),(1286,1139543210634641553),(1287,127007486189734),(1289,8486484121853924925523),(1291,767614104159990935534109646886),(1292,8633787858466026315806),(1294,8523413693780588937350),(1295,491576),(1296,13872514559911175979064),(1297,1121520566459342962),(1298,68727597850680),(1299,1558314196654440474),(1303,3481969),(1314,5111783787106199814651092227203186),(1315,8486488679886492393677),(1316,1085496718316396658),(1318,7564079388915934544008),(1320,9298275992726473170974),(1321,1117021357562339383),(1324,136349642858551),(1325,1121528813870309583),(1326,8892389116448727556303),(1327,8486430102296889712670),(1329,1612345298024710199),(1330,129207784136843),(1333,175929981067296),(1335,1139543212648169641),(1336,1139543212648317098),(1337,126458200121478),(1342,1139544862318485724),(1343,1040455773166624934),(1346,986406529451647123),(1352,9187577556224219463794),(1354,986399381619105906),(1357,129207784546474),(1362,1139547609218121885),(1364,14362976408),(1367,1657393389933256784),(1373,20268048426),(1374,120410617782426),(1376,932325396946477086),(1379,113260302041103),(1382,28521611278),(1383,75264524642054433703165984),(1384,15168348274),(1385,117661570228358),(1386,1139539913039519931),(1390,118211594494102),(1391,252231819058216982),(1392,819734300642762767),(1393,1024029),(1394,63779392733266),(1396,481935743771099215),(1397,68725584314442),(1399,1515552),(1401,1441220603993653277),(1402,11807033228536776048672),(1403,13356005721448725102666),(1404,7637771781922016583734),(1406,1058466322848489614),(1408,1040449725517127830),(1410,7261726632732959085979889155498082),(1413,1139539913509298381),(1414,1657386792527913033),(1415,8389353504),(1418,1121520564580032626),(1420,563016481593065532),(1421,68727262249052),(1427,968389382498762887),(1428,1540278906819895327),(1430,202317723697231),(1433,13208413754460270772294),(1434,62129386946592),(1435,1121523315976364201),(1436,1121520564311597170),(1437,119861130453138),(1438,71032952232058840738758770),(1439,8560329705974331457736),(1442,1099002568590942322),(1444,9187442435589269823671),(1446,1058466873409683661),(1447,3800421136337516027918),(1448,1139534962686836850),(1449,9335174030106943537182),(1450,1540294300586926102),(1451,623994324019996184319509495980),(1453,1121528814205984976),(1454,175925551693849),(1457,9335151511563212128460),(1458,15089999657227509891106),(1460,458784),(1461,8892393607397393236000),(1464,1139531665762771132),(1467,30788406132753),(1468,1139544860908806301),(1470,9335169523759611019379),(1471,9298240006267967471818),(1474,626472622134709627167352127603),(1476,120402764980251),(1479,1139547610493157490),(1481,1139543212648267957),(1485,9187564045975429071030),(1486,113652309244507547402813512),(1490,1121528812326559913),(1493,132506990485703),(1499,1139547609687883890),(1505,297137347494716228791800496162),(1506,1139544862318485692),(1508,563013732679901276),(1510,655392),(1511,127008761258150),(1512,1139540462862295195),(1517,139104396075209),(1519,8338910223695174844530),(1520,1085496717980688557),(1521,9335174026812368273522),(1522,12618090908207934595091),(1523,1139543211507310793),(1524,8043748803866770071667),(1526,1135039612953878729),(1528,981902925864427635),(1530,7583948832),(1533,1044962122311057576),(1534,1139544862318362829),(1535,1085496718383489169),(1536,10551929453568162258958),(1537,1085496717980852429),(1541,1121523315976560841),(1544,990912327095312498),(1547,1139547610493149365),(1548,1139544860908806325),(1549,1139547609687875765),(1551,1612416766616059942),(1552,1139543211641249949),(1553,21476352032),(1554,97318256050320),(1555,129758144053347),(1557,1017933924591100018),(1563,130306826453197),(1567,171154380106678289),(1568,8634067138824910782578),(1570,1044962122311327951),(1571,1035945575999725770),(1576,990912328974811250),(1578,1288072926284996630),(1580,9335174026809415475353),(1585,102266662387880),(1586,136902889349273),(1588,13208413748962376736809),(1590,1139547610090717298),(1593,9335038907277064642675),(1596,810742502202261534),(1599,1139531116543623282),(1601,9298244509318241714379),(1603,1058460275534569670),(1611,1139547609687761010),(1612,819754099772031030),(1617,1139531664151781490),(1619,1139539912234213546),(1621,21476384800),(1624,1121530463137489065),(1626,1017931725836279922),(1627,963870386419859479),(1634,9187537018878160076914),(1636,1139540460714762354),(1640,9335174030110165172429),(1641,157232243326993),(1643,13208337187767973437495),(1644,1751958532116537354),(1645,262473513392650549699564290058),(1649,136351656902713),(1650,1139527816330846322),(1658,1135043460707532914),(1660,986406525491798130),(1664,136351656902688),(1665,517973337956999210),(1667,10551947455322220896270),(1668,26297162157928485549760526),(1672,1139539913509134509),(1673,68727060914255),(1676,103367400792108542871592982),(1678,103371644007166290231484498),(1679,8634112154473641828406),(1681,6174670880),(1683,108203325485551235583762470),(1688,990912328303599755),(1691,1085494518957547689),(1692,8892141388778314014750),(1693,1121528814205984944),(1694,1712160),(1696,1085496716772851885),(1698,491552),(1699,8117409652433872838689),(1700,990912328639144093),(1703,9298276032309361516649),(1704,1135026963468754974),(1708,9298140884735168348190),(1709,9298240006267967209642),(1710,7464223873909382567510261274869794),(1711,1116991675178483832),(1715,1080950781652107279),(1717,124806650757288),(1719,9150404784419448447030),(1720,931005871429635980159749652510),(1723,34563579159943353538542336342077063198),(1728,9187564043226314096808),(1731,753696),(1732,8486186851288941322263),(1733,1117019163639873575),(1734,1085495067438088337),(1737,355805263430934550),(1738,11437373169657520111647),(1745,8744693534779314937998),(1747,75264524642103368145567896),(1749,1360250921812328486),(1754,113813212414094),(1756,1040445877024596103),(1758,130304208887976),(1760,113813010571345),(1761,1058466322915647623),(1762,11437526324480443850790),(1763,1121530463808970936),(1764,1085496716705767594),(1765,1085496717511073962),(1767,981884777949036573),(1773,1612416773058781222),(1777,1396182408629731369),(1778,767614100285683726121861111835),(1779,9335174032310597722319),(1788,9335038905074752634913),(1791,111829881547431942942285874),(1793,1548320),(1794,9298240006262598221958),(1795,1085497268072161425),(1796,1085494517279621265),(1797,936862535235256395),(1802,487304290122605574901487157182466651111458),(1804,1116992773615460380),(1806,127558851551271),(1807,1085494517682217105),(1809,936862535503691847),(1810,13208332681419566997559),(1811,1121528813870096557),(1813,9187577548526832779416),(1814,1121528812259319953),(1815,128654740119690),(1821,1116992772810154000),(1822,9150404802557564420126),(1829,1139535512979595432),(1834,1135007167762841632),(1838,1085481323140030609),(1840,55616380669045303061651592),(1841,206716307046455),(1842,1121528813870252205),(1845,1117005969499996217),(1846,9150404814659709632569),(1847,1121530463137374361),(1848,139100905865373),(1851,819742001720664094),(1852,1080962878159519856),(1855,9335151504415446753448),(1856,936862535504150543),(1860,13208386729564038815799),(1864,10604445729),(1866,8744815161659289624774),(1867,9298240005716868702286),(1877,9150666051479267893455),(1878,753744),(1879,9187564043226314358990),(1880,1058470170803527819),(1892,1035927979517337616),(1897,12483493921),(1900,10604478497),(1901,113260301500449),(1903,126454441230369),(1905,8671010166567827783815),(1907,108203325485551235583762487),(1909,413),(1911,70730204155700334916419614),(1912,981886980529446987),(1913,119857371365409),(1914,128653464518689),(1917,8043600154838469697559),(1923,1080977170870444062),(1925,1441288232415461408),(1926,708176662587380121594640662619),(1927,1085469776858718353),(1928,1810464),(1930,517964540790104090),(1933,12765664862997775466522),(1934,9335137963375833579550),(1935,9150638968851158327395),(1937,936862535234707471),(1938,9150287688078612226075),(1940,1288047087694594065),(1941,126456320933902),(1944,355814609279770649),(1945,131951999451169),(1949,7584153680),(1952,63228026216470),(1956,1116992773749678110),(1957,1117024661197946937),(1959,193522435842080),(1963,1080977170870697999),(1964,138550948626493),(1969,1058470170803470504),(1971,8486322015906839584791),(1977,9150620967646654177296),(1980,1612345298024603689),(1984,85214298890254),(1988,6174507037),(1989,8389353552),(1990,5903674260600472608903),(1993,1135033560404377661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4040c3c67b0ea9 0x26ac160829d0186 0x398c10089810af6 0x1e6416c889b113e) (w 0x122c34586ed1dd6 0x69e006815b00d2 0x27941c28d3717f5 0x17c0758f8d038a)) (q (w 0x3415a8539028a 0x5941c3405f809e 0x16920a2c04f1c3e 0x14c462081bf9de2) (w 0x19f459f835f0b7e 0x3470485ff141a 0x7160a28895009e 0x14042df8531037d))) (q (q (w 0x328c1948cc917f6 0x22540e28f0f04e2 0x1f1c2b8805f028a 0x3b4c03381c11cc6) (w 0x3c0d18519056a 0x1cec22980690916 0x1da4775879912d2 0x69c006804f0f62)) (q (w 0x328c6af405f82b6 0x229a0a2c1651c3e 0x8bc4cb405f80be 0x17b43f0824282b7) (w 0x211c32a8667009e 0x114c3c587571136 0x17c34586a502b6 0x59600688a1113e)))) (q (q (q (w 0x27fc23c8f110f71 0x3415a853d02ca 0x12046d3416580be 0x22342ee821d0c6e) (w 0x161c2b38b9b1b02 0x296c2a88226834f 0x14e45778b8e837f 0xad40b28587034e)) (q (w 0x59602f804f001a 0x3415a8539034d 0xeba0e2c04f00be 0x59422987570306) (w 0x1ee421c885c8307 0x27fc23c8477054a 0xad429e818318da 0x594007805f001a))) (q (q (w 0x2ff20e2c1c50307 0x15a40e6c35313e6 0x60c2c381c50c76 0x17e027805f02ca) (w 0xb5470a41658522 0x56c5b482d10307 0x22843f0889f0402 0x13c2f688471136)) (q (w 0x114c3ab868b0d4a 0x5960b28655001a 0x122c0278181075d 0x34229875702ca) (w 0x22a426b88a682cb 0x22b444a418180be 0xd8460f8c82838b 0x7a63b081a50822))))) (q (q (q (q (w 0x12ac7958075038a 0x1d0402782b50302 0x1fac22987571dd6 0xb4416a869d05ae) (w 0x226c454820116d2 0x17c34586a502b6 0x211c00688a1113e 0x1d845238534838b)) (q (w 0x7a41ac863683db 0x17c2298757012e 0x25e44f804f001a 0x22741ae8c8309b5) (w 0x502102c1470296 0x1f341958ae9018a 0x15c4102889909ca 0x168c66b80830112))) (q (q (w 0x6ec3e38097112a 0x19c10081b30382 0x227c45483af1da6 0x59429e804f108e) (w 0x114c3ab89690e76 0x34034848b00be 0x1d5204bc181038a 0x2d94126416583f2)) (q (w 0x6040fc8a168303 0x287c3368ead0722 0x1a2c37686a50296 0x1e6416c865b1cc6) (w 0x16d4046414b9dd6 0x40407c83d510a6 0xb0413582310a62 0x84c0fc816517f6)))) (q (q (q (w 0x3e2c1c88a1f0302 0x15c4319814b1132 0x19c0e08e630cb6 0x211c44d88a9075e) (w 0x25c2aa85ed056a 0x1a9477587990002 0x25a4398868b0dda 0x17c02787b10ed2)) (q (w 0x34034848b0346 0x645382d905f2 0x202c44c8729066d 0x27cc30b8941161e) (w 0x2da41678dc717da 0x1cb429c85871152 0xad404b805f009e 0x2912033c00d0002))) (q (q (w 0x70409487c71e1e 0x1cb429c85871da6 0xad404b805f009e 0x6033800d0002) (w 0x360ee81d713b9 0x2202027c00110f1 0xd64011405f9caa 0x19e05881148047)) (q (w 0x2da47758779022d 0xcd420040979a8a 0x105c40e40b1809e 0x225c25f8098822b) (w 0x1f1c03a89450902 0x20a444c852f02c6 0x108c05888471136 0x14ac28d40998a7e)))))) (q (q (q (q (q (w 0x1df41c441178162 0x2514587889910b2 0x58c3e38f5900ea 0xcdc017852f1a8a) (w 0x20a444d88470162 0x1d34236414b9152 0x226c03a809103fa 0x45e08b814a8123)) (q (w 0x16b4623414b8132 0x2bf421a809c838b 0xf41e080530a06 0x329c459894283af) (w 0x81624082f1076e 0x3d04042818f0245 0x226c414889902c6 0x225c091c3f7108e))) (q (q (w 0xcdc01781d7040a 0x81e0a5859f0162 0xbc1e08f1100a5 0x272029c0b1066e) (w 0xbc41db80911166 0x20a409188970902 0x167c0588337005e 0x14e02982070296)) (q (w 0xf1424081db17bd 0x2ce40538f63076e 0x14ec0518b371816 0xcdc017814b00a6) (w 0x11ca029c3af0162 0x1fc43286df0f26 0x1e2414f8091810a 0x2fc3d88d4502c6)))) (q (q (q (w 0x226c3f08b691092 0x14c32a8001108e 0xf419b80b1005e 0x19ea04ec8290cce) (w 0x3de40e480bf010a 0x1f84454884902c6 0x1d5c44d88a1113e 0x2da46a2829f08a6)) (q (w 0x20a434586a5025e 0xbc0cb8053013a 0x27601e83370162 0x2f422780c30c29) (w 0x58c3c4829f0122 0x2da444c87b11a8a 0x211c44d88290fc2 0x14c05886550002))) (q (q (w 0x18c437b40a3813a 0x2c6c586842503c2 0xa7c7bc84e5045e 0x7242e08aaf1a8a) (w 0x227c3f08b691132 0x4bc44d88a11146 0x28c3bc86a50eae 0x14c775868b08a6)) (q (w 0x30ac424409d813a 0x14f4058802f007a 0x31b423b851e8147 0x28c29e80b10a82) (w 0x27402980a3866e 0x29e14f815c813b 0x29c45480f30271 0x2da403a82f1112e))))) (q (q (q (q (w 0x2284451833f02c6 0x155432a83f71136 0x4bc77587790dea 0x14e4605868b0d4a) (w 0x1f445441238162 0x2da403a80a705e2 0x22844518163067e 0x1bd42aa86551136)) (q (w 0x1a940978eeb0ef2 0x27409180b10d16 0x119c452405380a6 0x76c310409d8516) (w 0xbc01e809d03ba 0x12f4052409d8c76 0x1c545c78c970ac6 0x31b445289a9058a))) (q (q (w 0x27631d8cb1013a 0x20a40d980531051 0x225c03880cc80a7 0x137c66884810c6e) (w 0x192434440a59b0e 0x308473885dd18c6 0x38b4052895d12aa 0x14bc20b84df0f8e)) (q (w 0x211c44d8bcd1b0e 0x29605880530132 0x2c14091c07503f9 0x1f8429787c7086e) (w 0x14c423889b113e 0x114c3ab868b014a 0x26605285410132 0x27742b282c71319)))) (q (q (q (w 0x161c20c8c730a72 0x24d42a740a594b6 0x389c6f386888273 0x2cdc4c585df1cca) (w 0x27cc09c853913ba 0x161c60b80a517ce 0x48c20840a594b6 0x14bc3e384371906)) (q (w 0x161c423889b0d16 0xf340a5c0b10247 0xcdc0298099014a 0x1c40ac415d8162) (w 0x2940ae8857112e 0x14c04c8a5b066e 0x264052814b0162 0x1c602983370162))) (q (q (w 0x1c40514099822e 0x30dc5ad40998132 0x188c31e85350ec2 0x34114828b08ce) (w 0x2d22006c02f007a 0x2745c78be708ee 0x48c0068a5b0b0e 0x14c04c8a49066e)) (q (w 0x1042006c0710162 0x34414402f9906 0x201c43c400d875e 0x600681890002) (w 0x1012006c7ed1b8d 0xf42029c26b1c3a 0x6dc73240018002 0x4414407196a6))))))) (q (q (q (q (q (q (w 0x2e45a94001875e 0x619a80008133 0x276407894111a5 0x31b2000c001009d) (w 0x724495404f9676 0x294c51040a3922a 0x222448e891f11c2 0x248a052ceeb0f32)) (q (w 0xf740cf40a38146 0x2c600080d91222 0x205cc3210001 0x8dc00040d9863e) (w 0x48e11d8000822f 0x20a5c9210001 0xc0c000415582aa 0x5460a8800082b3))) (q (q (w 0x20a6c14d0001 0xc9c000415d861a 0x65e19880008313 0x20dbc3330001) (w 0xc1c00041db860a 0x8361848000840f 0x210dc2fb0001 0xa34000422385fa)) (q (w 0x8a61928000844f 0x211bc3230001 0x2a54000423b95aa 0x8fe60d8000847b) (w 0x2126cbd10001 0x38c00042518c4a 0x95e58a800081c7 0x20dcc1b90001)))) (q (q (q (w 0x1d2c00042599a92 0xa1614280008517 0x2146cc110001 0x34c4000428f8bb6) (w 0xa7639c80008523 0x2152ceb10001 0xbfc00042a78da6 0xb166a38000856b)) (q (w 0x2163ce4b0001 0x2f8400042eb9a22 0xbe662c800085df 0x217dce7f0001) (w 0x2de400042fd996a 0xc0e3c2800085ff 0x2074c0e90001 0x1db400043058622))) (q (q (w 0xc265428000860f 0x2186c6630001 0x3064000402b8056 0x602680008623) (w 0x62418685010859 0x31468f8614809b 0x33d2186c0f50186 0x2dc43a3431f88c2)) (q (w 0xc8656e806f0a06 0x20fc7838f4900f5 0x20ec411882d106e 0x5642678bb680f7) (w 0x22446b7860e8647 0x3c7c48a43259a3e 0x221c0e48890864f 0x624288881e8653))))) (q (q (q (q (w 0x3ec3af82168657 0x373c404421790f6 0x5440a681e68663 0xbc49c841282a3) (w 0x39ac07343338a66 0xca4445433591a2 0x2bcc40243299112 0xcde41f8e771082)) (q (w 0xc8e4ff832318d9 0x1a8c0c9801712d5 0x236400e434992d2 0x23ca1aec9690e62) (w 0x353c744436b9e1a 0xe164488917123e 0x362c16c8097110d 0x99c0978b69065e))) (q (q (w 0x1ed44ec8eeb0ef2 0x167c333822d070f 0x265c76f43898506 0x4b43da89d9045a) (w 0x3d2c6ca43898712 0x2e121cbc83b0d4e 0xe241118b7d04aa 0x9a44cb876684ab)) (q (w 0x2764096838984ce 0x14fc1a387b5030a 0x219427483b28733 0x78403f862b0e32) (w 0x9a46c589db0d3a 0x99c18b8313065e 0x1de46a2812f070e 0xa0c3da89d91dd6)))) (q (q (q (w 0xe761dc818507ee 0x99c4cb81b113b5 0x4b424587b513b2 0x84c1cc839d0363) (w 0x8b42cf8117109a 0x28c26383288733 0x72476f40a3814a 0x1d6405280b1070a)) (q (w 0x6c4051800f0f6a 0x95411683990146 0x6c620d81928163 0x167c33383870505) (w 0x6c60d8896c8393 0x58c14f826509ed 0x2fc109853716d2 0x417582790e2a))) (q (q (w 0x7446a2830f02ba 0xee43c489d90392 0x2c429f87b10f6a 0x95610c85f28393) (w 0xe1e12285bf03c2 0x2fc34c8b8516fa 0x58c000808500fe 0x4bc187829f065e)) (q (w 0x3bac3bc8d4516d2 0xee414187b513b2 0x14720e4c0b10392 0x6cc41b883f1cee) (w 0x114c37a89d90d3e 0xe660968eeb0f6a 0x3740ae81891db1 0x3fc06d40dd9bf2)))))) (q (q (q (q (q (w 0x3b9c41f40db8916 0xe5c1cc80db106e 0x1ed422987590d3e 0x724245812d01ba) (w 0xe1c6ad40db8162 0x19ea06ec32f0b6e 0x28c1c285c104aa 0x2fc43280dd014a)) (q (w 0xcbc4558001010a 0x2da4097830f053e 0x1de44ec87591a8a 0x3bac3da868b0772) (w 0xa0c06d80b10a7e 0x37613c815c8163 0xe5c0d98f4911cd 0x1a7c058848b025a))) (q (q (w 0x36c77584530f32 0x12040f8801c8163 0x265c1c48b0b13f6 0x2fc42a40db8a7e) (w 0x8b413281c98002 0x2c411580db04ab 0x2da414f830f0dea 0x22ac04280751a8a)) (q (w 0x1ed44ec812f0d16 0x36e7758779065e 0x8442ac8be50121 0x99c77587790be6) (w 0xb72108c7b513b2 0x92c0f081fb01ee 0x1ed44ec82670422 0x1fc6a28b69053e)))) (q (q (q (w 0x1de4197868b1156 0x7410982551dd6 0xbac24088811932 0x221c43e8b0b13f6) (w 0x22ac03a808501b6 0x2c432a853f00e6 0x1cc4351868b0cce 0x4bc3d8878912d2)) (q (w 0xa7c18787b513b2 0x1de41978d4516d2 0x1aac6d540db9dd6 0x8ac1c2c2470423) (w 0x20dc4138201132e 0x4bc37a859f01b6 0x2da414f87b513b2 0x3bac3bc832f1a8a))) (q (q (w 0x256401c825281b7 0x7c4011803d02c2 0x1fe43ea84a9003a 0x14bc11689970712) (w 0x4bc34588ab00ea 0x1de419787b513b2 0x8e77586f516ba 0x1d8c0f0820103bd)) (q (w 0x405f869910aa 0x2c432a822b0046 0x2da414f830f0dea 0x1fc04280db1a8a) (w 0x2764097868b1156 0x3bac3bc832f0f6a 0x8b4063847a8047 0x2f4000896b1102))))) (q (q (q (q (w 0x222404880bf061a 0x195445580231a3e 0x1e2434586670162 0x1ed44ec812f0f62) (w 0x35145b4829f061e 0x36c7758779065e 0x8b400c81c88047 0x8044cb89f10456)) (q (w 0x8c41b88271072 0xc3c14f832f01b6 0x27646a28b69025e 0x3bac3da86f50ef2) (w 0xe61758c788047 0x24612486ab06a1 0xb4406dc8551a89 0x84c07f8d95017a))) (q (q (w 0x23bc2408e79003a 0x21458589fb05d6 0x1a7c0d880751eae 0x1ed422986a313b2) (w 0x21a4058853f12d2 0x2444445883b11fe 0x90a0e4c0230d4e 0x1e244ec875902b6)) (q (w 0xd448c87b10f6a 0x23fc44589110392 0x1954333802310d2 0x1f6c0f040238162) (w 0x25ac18b81c991d6 0xe242868917068e 0x8ac6a28755132e 0x2145b482d10dea)))) (q (q (q (w 0x3bac3bc832f02c6 0x7c63da89d9025e 0xb440b1808504aa 0x4bc115832f061e) (w 0x1bd429f8d4516d2 0x1ed44ec8eeb0ef2 0xe940c684c48487 0x4cc2728427084a)) (q (w 0xd1c4a2888116fe 0x1d4042807f1392 0x224429781630f8a 0x14fc12188431106) (w 0x3362099c9690e76 0xc5c18986950082 0x3514115826704d6 0x20dc41388410402))) (q (q (w 0x276409988231066 0x167c77587b50dea 0x243c05389168267 0x8b405f8000831b) (w 0x8044cb824390aa 0xc3c1688085031a 0x4bc115832f1156 0x1bd43458d4516d2)) (q (w 0x1ed44ec8eeb0ef2 0x1d408a89c88493 0x2abc57b826506f6 0x347c194888902c6) (w 0x210c44188871122 0x1de43d887690492 0x3a0441641159dd6 0x105c1fc826b074a)))))))) (q (q (q (q (q (q (q (w 0xdec5578af706c2 0x20e442082011432 0x276408a8837104e 0x3bac3da87690ef2) (w 0x45632a81330f62 0x4ce13d82d10579 0x1b3c6a283171b55 0x2dfc1d282150d26)) (q (w 0x1fc1a3894511de 0x6c403a8f57010a 0x14bc3ec89250b3e 0x276447f883b10d2) (w 0x60c5b442498f6a 0x60e01a891902b6 0x1d6434f81330492 0x1ed422986a313b2))) (q (q (w 0x222c48886a712d2 0x8c08a886911fe 0x8e05886550a7e 0x3464167854b1db5) (w 0x122c29f80ff1b2a 0x1de44b487311e66 0x1a7c3da89d91dd6 0x3bcc76f820108a6)) (q (w 0x3c76c818902ce 0x398208ac1a31d22 0x574000803701aa 0x147411682cf0072) (w 0x14fc2cf811504ce 0x1ed44ec8eeb0dea 0x3a4441284530d3e 0x3b7c1008ed90312)))) (q (q (q (w 0xea46ff4039825a 0xe4034837b024a 0x59c10088d71de6 0x3b647488edf0312) (w 0x4b4245800f0346 0xe63d887891e66 0x2442fa85250ced 0x9ac19c82d50082)) (q (w 0x80428e813304ce 0x208c41988371082 0x3ccc096859f0366 0x1de437a87b113ee) (w 0x1a7c3da89d91dd6 0x105c791406988a6 0x2bdc135836114be 0x2864100837b155e))) (q (q (w 0x6cc41b88391082 0x1de44ec803900d2 0x1ec477587b50ed2 0x8c799812d0916) (w 0x6240b340238162 0x3c0d18ed91d22 0x17441118b7c8073 0x8c29f806994e2)) (q (w 0x241c19381e48163 0x2da46a284c7048e 0x1d642f688e503a2 0x356229878b0f6a) (w 0x35408ac4c71229 0x380c5be41258cce 0x7f2129cd030b7e 0x10dc209425584ca))))) (q (q (q (q (w 0x22ac43e807506a3 0x9542b0836100e6 0x222445787c504a6 0x210c44188871a3e) (w 0x1ed43ac868b024a 0x37611680dc824b 0x80412982bd061e 0x20fc41c8e771c7a)) (q (w 0x1a7c0928837104e 0x2c601180b108a6 0x232a092c4990a9d 0x94e3eb87a31c5a) (w 0x3a240ad854703c9 0x1e41298b690a66 0x265c0e889f10116 0x1d644ec86550bda))) (q (q (w 0x796229878b0f6a 0x3fc129c2630ff1 0x38b446485231e62 0x23dc47c88af0faa) (w 0x199c03181e510c2 0x3c720f2c0490d16 0x4940f2882700c6 0x8c29f80b10caa)) (q (w 0x496263892a8163 0x6c64b486a30361 0x8542b0838d0fed 0x104420983a506c2) (w 0x84c4fd843711e6 0x357c46887dd0266 0x22c03f8079098e 0x4940d88075010a)))) (q (q (q (w 0x14fc17780b10402 0x1a7c3da87590046 0x37c48b426388a6 0x2c41318387922a) (w 0xb643cc865a84c7 0x98e13183b88713 0xe36345888303f9 0x220420883a50429)) (q (w 0x272408e89fb086e 0x1f141c68075010a 0x209c448888f0a5e 0x8c13188431106) (w 0xf0c1f342638162 0x31a43aa8231045e 0x21d4485891f0a66 0x8046e287b50eb2))) (q (q (w 0x19621cec4530d3e 0xc3416c811d0a8e 0x114c3c58eeb0f32 0xe860d880850c56) (w 0xe821d4c4371341 0xb6416082bd03a6 0x804229869f073a 0x22c1a888d0857b)) (q (w 0x27c43ee836100ea 0x21c4193852f14c6 0x1ed43ac82bd120e 0x245c3158388857b) (w 0xc9e77582bd122a 0x642e280430599 0x10e36b8d030152 0x19ec00f8f490581)))))) (q (q (q (q (q (w 0x18446e2827d0086 0x28641008c6914c6 0x294441f88391082 0xc9c4118833106e) (w 0x1e2c34f87b50eb2 0xf7c38142cd88a6 0x1b7c14d8b190ce6 0x7c1bd43278196)) (q (w 0x64c02283270406 0x1e9c4b486a312da 0xe8c229878b0c22 0x2c6200fceeb0f32) (w 0x1b7c34d829b10b6 0x32c00f808500fe 0x35bc44486110746 0xc944488d1f111e))) (q (q (w 0x210c4418887104e 0x114c3cc878b059a 0x2c401182631dd6 0x11607f8110803f) (w 0x114c34f82010586 0xdbc10c8d948197 0x298c2ae8585071e 0x10dc1f042038402)) (q (w 0x57c0884263882e 0x27ec131841282bf 0xb5406d429b80ea 0x1d8c38982030a8a) (w 0x19542f688650d36 0x22c4ec807f010a 0x32c13d827d0362 0x1ed43ac80450582)))) (q (q (q (w 0x74c10084530d3e 0x3bc12940db8196 0x25a4351896d1802 0x232471687d484a7) (w 0x94c192c08b00f2 0x126417780db11f2 0x36e29f8023003e 0x90a193c9f1106d)) (q (w 0x4cc19f8755061e 0x1ed44ec8eeb0dea 0x20cc41184530d3e 0x31e400b82438426) (w 0x20dc193820105de 0xd4629f802301b6 0x38b412180770f7d 0x2b1c69c864480ef))) (q (q (w 0xd4416082cf00ee 0x164c229869f064e 0x36c41b8c790402 0x7c058853f05de) (w 0xea40af40778046 0x80c299860d0fae 0x219434d87630e26 0x11406581d304fa)) (q (w 0x19542f681e906b2 0x114c34f87b50eb2 0x22c04280750402 0x10a06dc07900fe) (w 0x31c14c8f790cf6 0x85c4b582c10586 0x14cc744837b071e 0x232c46988c5109e))))) (q (q (q (q (w 0x214045807f01b6 0x19542f682010362 0x114c34f87b50eb2 0xea0afc2530087) (w 0x405b80090262 0x97c6de82611b46 0x10dc137802f0c02 0xc9446487d511f2)) (q (w 0x57c03a808b00f2 0x110457240098086 0x169427d817309b2 0x105c1d28d59035e) (w 0x1d640f48333082a 0x210441c87b50ed6 0xee03a88371432 0x16942df80af0c09))) (q (q (w 0x297c69c83ff003a 0x27c401d8ac7105a 0x3a24531857106c2 0x20dc41c8a190402) (w 0x1ed43ac876b0012 0x8c00f80b100ee 0x1de4e4838c8013 0x326429787c51c5a)) (q (w 0x209c441884305de 0x2b8421b8332815f 0x22241c680751392 0x209c3da8759015e) (w 0x2c400f8009110e 0xd72004c0230a7e 0x10dc4fd841306c2 0x27c403a808b077a)))) (q (q (q (w 0x24096800f104a 0x7e0048edf0046 0x14cc16c8f790b09 0x29ca057c5ed14a6) (w 0x38b403184130016 0xef405780db086e 0x22c4328763104a 0x74c13e89f100ea)) (q (w 0x3c10082c10586 0x1d64245812d01fe 0x3b7c229869f0f6a 0x2e0048023003e) (w 0x20fc0348e77057d 0x12641f1401f8a7e 0x61a00fc53f003e 0x31a473b82c101f2))) (q (q (w 0x1ed43ac88331b8a 0xdec1b684530d3e 0x10dc41240698402 0xd844f880750826) (w 0x20e4397837b105a 0x2c41b8201003e 0x8c004848b025a 0x340454d84b88013)) (q (w 0x80429f8755045a 0x4bc48388548017 0xb0c0638d45003f 0x3fc3d584c70456) (w 0x804042800b003a 0x1a8c00482970362 0x276477586f512d2 0x454229869f0f6a))))))) (q (q (q (q (q (q (w 0x11fc38586648017 0x120400e8d95059e 0x8fc229869f0402 0xbe43fc40238c92) (w 0x6e42eb802316ba 0x3bac37a80090016 0x8e0f78d5a8017 0x922057c53f03e1)) (q (w 0x24444b486a30402 0x2c011822d015e 0x99a005c0090a7e 0x35141a082d5070a) (w 0x20cc41b82010047 0x2414b800b1046 0x1ed44ec8eeb0dea 0x3ea005c0490b3e))) (q (q (w 0xdec11880af871e 0xfdc19783e71d12 0x4bc16a8af504ce 0x1aec0c282830682) (w 0x3bac3bc86f50172 0x8043da875913b2 0xd0c07d83e68163 0x151c11881d10aee)) (q (w 0x1ed43ac8e89071e 0x8e405bc20106f6 0x336a051c0a50146 0xcbc12380b700fe) (w 0x4bc16a826713e2 0x1de437a8d450682 0x8043da89d91dd6 0x21a447f8182814b)))) (q (q (q (w 0x2c40518655014a 0x1d644ec82970402 0x1aec48a40a38f6a 0xd0416c830f031a) (w 0x28c43089111a8a 0x28e77587790dea 0x9f416180c50c29 0x99c4f880190cf6)) (q (w 0x28641008e890aee 0x20cc41b883b1072 0x1d644ec82970146 0x114c3c5869f0f6a) (w 0x105c70580a88147 0x2ccc4c9826506c2 0x1d43da87591a4e 0xe94711837a8163))) (q (q (w 0x2abc57b8255082e 0x223c35d88910652 0xc3c03a89c90162 0x347c4448d4502c6) (w 0x220c44388271116 0x1dac00580a31086 0x3bac3da868b0ef2 0x2b343da400b8012)) (q (w 0x6444fd81c88147 0x143403a83171192 0x1cc35181ff03f2 0x25a43aa80a31a8a) (w 0x23dc4308009052e 0x1fe2058c917106e 0x8b454d86370fa6 0x6e2058c53f0162))))) (q (q (q (q (w 0x2c00480b10ba2 0x253a05bc3870163 0x142c61286290876 0x29c42e8855b178a) (w 0x245416c80b70172 0x240f5853f0162 0x32ac0ae40b18016 0x8b454d80cb04f2)) (q (w 0x3bac37a853f11ca 0x241c10840b78162 0x351426382d5062e 0x80447281d116d2) (w 0x167c09287b513b2 0x32e07a83d2818b 0x2414b80b70189 0x2a6c17440b78162))) (q (q (w 0x23945b4822d05ae 0xee405b80b10a7e 0x8b447240b7816e 0x2c405b8a71018b) (w 0x36aa058c00b0a7e 0x1f6c0fd80b78da2 0x13941d284c9042a 0x27ec21b88810822)) (q (w 0x21403f89c9062e 0x7f46a287c500ea 0x210c2cf82970a5e 0x1cec34588271106) (w 0x22443da89d912d2 0x4c66ed8d8c81b7 0x221c00580db0011 0x2eac0d240db8162)))) (q (q (q (w 0x9a428580751392 0x2f1411681b90c96 0x36c05c8a710ba2 0x14fc05887b513b2) (w 0xf0a058c00b0012 0x25b4117823103f2 0x1ed44ec80a304d6 0x13ac5f2811081b7)) (q (w 0x1fe40f080e510ca 0xb5440b830f062e 0x2da44a08d4505ae 0x1f5421b841306c2) (w 0x1d404580791192 0x25a4398829701b6 0xb3448b88f710c2 0x243c41b800b0012))) (q (q (w 0x21fc11f40e58162 0x1f5421b81150223 0x1d404580791192 0x23dc430829701b6) (w 0x2441b890f01ca 0xcfa06dc0b10016 0x14cc072c233048e 0x1b3c38987650406)) (q (w 0x21404586930d36 0x195410085ed0196 0x155a08ac04103a2 0x740afcb6905ae) (w 0xdec1b0803b14be 0x23944f881151072 0x1ed43ac8eeb0dea 0x36c10084530d3e)))))) (q (q (q (q (q (w 0xee00580b1059a 0x3540f7811516a5 0x3bac37a88e513e2 0x114c34f87b50eb2) (w 0x2406d803b0cce 0x7ea01dc0b10016 0x25b4118822f061a 0x1ed44ec80a304d6)) (q (w 0xdea06dc4530f16 0xe941b085ab04aa 0x2b8421b84110826 0xa5c06d80751392) (w 0x220c3da876b0d16 0x222468f8827110e 0x2400580b10076 0x27ec78d83568017))) (q (q (w 0x1cec2de83bd074a 0x8b403a818b0116 0x3b7c47289f112d2 0x287a01dc48b0a7e) (w 0x2a6c1f18f49077e 0x114c11689d90d3e 0xec41b88e50f6a 0x2c2cf812d0a7e)) (q (w 0x36419988188077 0x9e41de815d086e 0xb0c11680750116 0x3b7c10088e513e2) (w 0x1d6424580ff104a 0x2c6229869f0f6a 0xd8441f8db507c5 0xdec0348075105a)))) (q (q (q (w 0x286410089f10e5e 0x122c05888371072 0x24005812d0076 0x2c6275863680d3) (w 0x57415882c50481 0x6b45c987b90622 0x240f780690172 0x3b7c00540698016)) (q (w 0x36e0d9800a81b3 0x2bdc557819d1059 0x20e450c88410e5e 0x3bac3bc8f3301b6) (w 0x122c03487b50ed6 0xec06c89f100ea 0x1a6206cc00b025a 0x7841b6883f0196))) (q (q (w 0x349c09785470aee 0x3a240ad837b0462 0x8041cb839904ce 0x36405c8edf0d76) (w 0x114c4ec87590d3e 0x4b4034803b0f6a 0x2414b800b0916 0x5b2005cf810013)) (q (w 0x5bc19f403b9426 0x1f240a888171f26 0x23ac1b0803b003a 0x1f5421b83010826) (w 0x167c005807500f2 0x232448b88610bda 0x2e004813502ee 0x3e0419280df1229))))) (q (q (q (q (w 0xbbc48b800b11f2 0x1f72005c0090a7e 0x1e43e087d1023a 0x47451388f28077) (w 0xe9453181d50a8a 0xc04209841106c2 0x114092803b086e 0x6c403a83491806)) (q (w 0x1ed43ac89690e76 0x234201dc96b01ea 0x1fbc427811d0952 0x7401d88d3118a) (w 0xd2407f80ef01ea 0x5dc00581b112d6 0x2e29f8009026a 0xe944188d510991))) (q (q (w 0x2409a85bd0f5e 0xee41b80c50a7e 0x55400e8481066d 0x16f41d283cb09ba) (w 0x299436b822d1536 0x3bac37a853f0012 0x25a439d803b105a 0x1252022c00b106e)) (q (w 0x3e42bc40c5819e 0x314067c8331046 0x366416883714be 0x14fc1068a9b0901) (w 0x22406c801d0772 0xec41680450106 0x1cec4e087590d3e 0x25a43da84530e62)))) (q (q (q (w 0x2e004800b1082 0xc0420884091101 0x1cec21b819300ea 0x25a443e87c50d46) (w 0x209c44881770a5e 0x4d400588431106 0xc4c048400b8012 0x351408181f10456)) (q (w 0x218447b89171222 0x11677586f50b3e 0x12841db89b91079 0x2da06cc4a50902) (w 0x4bc6a28865062e 0x27642cf80d9024a 0x1d44b580f50f6a 0x1a8c3d5801d0326))) (q (q (w 0x2de100813512d2 0x4cc19f822b10a9 0x80405b88c5109e 0x64c07a807f008a) (w 0x14fc0bb896b0692 0x25a43518009026a 0x1ed44ec8eeb0dea 0x11600584530d3e)) (q (w 0xcfc11583170421 0x20dc42082010266 0x167c02288231066 0x1ed44ec8eeb0dea) (w 0x2dfa022c4530d3e 0xd1c4a288810812 0x58c03a89c915c2 0x210c44188271122))))))))) (q (q (q (q (q (q (q (q (w 0x2c4b4873b008a 0x2e00481350a7e 0x8ac16882b910a9 0x23dc022c341067e) (w 0x8ac00f40b790c2 0x13846a28133098e 0x1bd41a480b70402 0x1a7c3da89d91dd6)) (q (w 0x3fc00e80f508a6 0x2409a800b12d6 0x1b4407282668017 0x2c463884f10ca) (w 0x276407a819300fe 0x1ed44b586a30dea 0x4d40bb89691dd6 0x8a005c59f0012))) (q (q (w 0x276434f801f8266 0x3bac3da84530dea 0x80441988230b3e 0x2e024800b106e) (w 0x3a241bd857501f5 0x298c057855c81b3 0x1ed43ac8869006a 0x2bc1bd40358402)) (q (w 0x2be465884f1d12 0x276477586f5016d 0x4d44b583490f6a 0x36c02182bc81b7) (w 0x1e2c09a896b061a 0x10e004800b08a6 0x10c01a81330149 0xc3403f80db0402)))) (q (q (q (w 0x4d40bb896b0326 0x1a7c4b486a30012 0x10e00584530f16 0x1541e78259035d) (w 0x104c20b805b09a2 0xee202ac4151b6a 0x15452f801d02be 0xdec1b089f100ea)) (q (w 0x10c41b82011072 0x792021c00b0012 0x1f5c21b80d50222 0x10dc3e040558cce) (w 0xd841c7841301f6 0x1d6402a8e8906f6 0x2ba02ac2010f6a 0x80406c405b8402))) (q (q (w 0x29447d801e814b 0x16c02a8035025e 0x1d403f80b70402 0x5dc1a48193061a) (w 0x1bd409a896b1e52 0x1bb435f86a51dd6 0x114c3c587570d16 0x2da410c803e803f)) (q (w 0x3a243c58019098e 0x1d5411784530eae 0x1a2c37682010266 0x80434586a504d6) (w 0x208c41988391432 0x10c333801f106e 0x2e024800b0012 0x7421f88c50089))))) (q (q (q (q (w 0x25ac3d580eb01ea 0x1bd4045808500ea 0x1a9409786bf1dd6 0xcbc42a40198d16) (w 0x1de437a8d450456 0x7e34586a51dd6 0x7a01ac2f11d55 0x32c16182c10532)) (q (w 0x1a9409786ed010a 0xd84261403f8d16 0xe941ec84150762 0x1ec43b480a90b4e) (w 0x1de40cc85988087 0xb444ce40459dd6 0x1c5c02187f704f6 0x21403f80750d26))) (q (q (w 0x7e4132818f0116 0x10c06484908087 0xfc13280450b86 0x1a9409789690e62) (w 0x23ba01fc18f0d16 0x302c07980459e82 0xd400e803f0506 0x640c780750a72)) (q (w 0x77c0f0403f8016 0x13440740558ec6 0x2fc09b88c30002 0x1aec02a886505ba) (w 0x351411582d1061e 0x233402e8341098e 0x1de437a808b118a 0x1a9409786bf1dd6)))) (q (q (q (w 0x60c781350d16 0x23b4026c7db00a9 0x8ac60580f305a2 0x2bd41a084c71a8a) (w 0xd401f891911f6 0x155409780190002 0x21403a85390016 0x1a9477587790dea)) (q (w 0x19ec13340018d16 0x4cc16c82d5120e 0x92c2cc403f8582 0x743ee8043086e) (w 0x99453f84c71a8a 0x1e4042803f03ee 0x69c34586ed0d4a 0x23ca01fc18f0a72))) (q (q (w 0x6240e38a7f02ce 0x7dc16c8a591c76 0x4dc065899d1c32 0x63c01f80c7027a) (w 0x1a2c3768079026a 0xa1a01fc539034e 0x1a2c35f896b0f56 0x74c0e78de48087)) (q (w 0x1d4021803f03a2 0xfe34586ed0d4a 0x22c02dc4c711a1 0x29401f8af4814b) (w 0x3bac37a8001034e 0x1272000c5390016 0x9aa01ac0350336 0x7f201fc68b0d4a)))))) (q (q (q (q (q (w 0x1e2c01f82bb0a6e 0xfe4b6868b08a6 0xfa054c50d04d5 0x2fd441d40018002) (w 0x20c2057c001007f 0x302c07980a91e82 0x20b401a882f0772 0x1a9429c800b015e)) (q (w 0x39a057c0010d16 0x3c7429c81a71e92 0x2de005800100c6 0xfc41640af815e) (w 0x31e00080b7007f 0x5c15c80f9003d 0x11246da8361092a 0x1f8c16888310c6e))) (q (q (w 0x2d741a08c0b01e6 0x31c01a882f0772 0x2bc03a80b71076 0x3bac4b486f50e62) (w 0x14e400580011046 0x131c78e40018092 0xadc3ca401780c6 0x1a943c582470046)) (q (w 0x28c16a82d10dea 0x3bac3458d4508a6 0x7e2aa84c716d2 0x20cc411859f0cce) (w 0xfa057c00b0002 0x3b8c0eb4017802e 0x20bc2868f40816f 0x1bd435282f10046)))) (q (q (q (w 0x3bac34583b905a2 0x5c05b883116d2 0x208c41980af00ea 0x5e00580010b3e) (w 0x341c4078189055d 0x2ac46186f50d6a 0x16e2055c60700e6 0x2a057c3c70246)) (q (w 0x2ae00080170156 0x2f144848629129d 0x16c442840c78ba2 0x39ac70380c70172) (w 0x2ac0458ac711a2 0x174403180170016 0x88c4c140ab8002 0x191c4c3839b06be))) (q (q (w 0x2d6c069861b04e6 0x174405581a71a76 0x2ae005800100c6 0x1a2c4b686a50151) (w 0x72069c017018f 0x29406940d58b96 0x8ec46140d9802e 0x1543f782dd0c6e)) (q (w 0x63c16a82d705a2 0x2da46a287790d7e 0x1554775868b0032 0x22c42788c50caa) (w 0x2ac06c80d31eae 0x2ae00b800b0002 0x1204102823b17e1 0x113459440d985e2))))) (q (q (q (q (w 0x4bc197805510ca 0xb4439886a50ef2 0x25a43458eeb05aa 0x23ba06dcb691a8a) (w 0x1d405b80db068a 0x36400e813901aa 0x2c00085550caa 0x2da205bc0ab002e)) (q (w 0x31c03a845114b2 0x2dc05580170016 0x36626380da81ab 0x2c2aa80d30506) (w 0x35400e80b7002e 0x23cc1738f2481a7 0x1a2c4b586ff14d6 0x7407f80d30832))) (q (q (w 0x5c05580b701aa 0x6024800b0002 0xadc1168c270c21 0x16fc33580a304d6) (w 0x1a940818b691a8a 0x5e229878b0d16 0x31c41188411076 0x28e00580010aaa)) (q (w 0x18dc25689f30935 0x2de3e987e28157 0x161c3e980ab0fc5 0x2ac5aa88308157) (w 0x2ae41789690e62 0x1a94051815f0152 0x28e063800b0d16 0x28c054c0df107d)))) (q (q (q (w 0x28e00080c71082 0x219415b80c90c25 0xb4433581e10046 0x1bfc35285c905aa) (w 0x640818b691a8a 0x23142aa8f570d16 0x1202064c08b109e 0x2b1c005858717fe)) (q (w 0x7407f801a81a7 0x22c46980c901a6 0x2c2cf80a30002 0x2aa00dc0a3014a) (w 0x20c0af882f019e 0x20b44b489c10112 0xfc00580011082 0x210405480a30036))) (q (q (w 0x40a00dc0010036 0x3d5c42788d31d2e 0x2c2aa80c70116 0x31a01fc01b0002) (w 0x2c01f872d014a 0xfe00d85390002 0x155441d82db0205 0x6c051c8230016)) (q (w 0x29601f80011082 0x294054c72d0151 0x210400d85390016 0x7a00dc03f0002) (w 0x7e2cf890b10ea 0x2da40ef82d10ddd 0x1bfc263822b067e 0x1d8c77587790d16))))))) (q (q (q (q (q (q (w 0x27ec47a813b05ba 0x1d40218135031e 0x242c43a8555003e 0x7e49289690d46) (w 0x25a435180d91801 0x14e401a801d124a 0x9aa00fc555003e 0x14c422086150576)) (q (w 0x3fc00e80351602 0x25b4352878b01d6 0x340201fc68b08a6 0x2c00d82f108a2) (w 0x36402240a580ea 0x63c4fd80a5003a 0x1d42aa8019026a 0x116005801b007e))) (q (q (w 0x7dc36d80cb0e9d 0xe046dc856f082e 0x12ec01e83a70eee 0x1a2c37689690d46) (w 0x279422484288157 0x359c055806111de 0x1a940c7812f01b2 0xd43458019003a)) (q (w 0x1d404280450a72 0x6c00f8555007e 0x200200fc00b0002 0x321c57284b90c56) (w 0x11dc24e87610a62 0x2c045f483790882 0x7452e837d14b6 0x25b407580ef01fe)))) (q (q (q (w 0x2c000801b003e 0x23d44a089ec806b 0x745f284950892 0xa6c4fd80a506c2) (w 0x1cc44e08135031e 0x6c00f89690086 0x1fc03a800b0002 0x7e01a8079010a)) (q (w 0x1f743ce84371b71 0x311411082ec806b 0x3f400e403f94fe 0x116165801c8087) (w 0x7c29c803f0085 0x25f200fc00b0036 0x2c3c5e68831052a 0x1d449b403f86fa))) (q (q (w 0x15540bc8017054e 0x210434586ff1046 0xf0400f800b0002 0x5e00f883b0036) (w 0x19ac01182b701a1 0x40c19f8b690626 0x20c434586a50dfe 0x20ec01f882f002e)) (q (w 0x20cc411801b0aaa 0x7c00580011082 0xd345ce40178b3e 0x86416986c10eca) (w 0x19c432b829f0636 0x27dc4a589bd12b6 0x20143a1874509ea 0x294441f82a70166))))) (q (q (q (q (w 0x15541e083cd0e42 0x210441988230036 0x167c00f800b0002 0x256a01fc0170bda) (w 0x3544528883f1e92 0x6c000800b14b6 0x5e01f8017003e 0xfdc2aa8d511095)) (q (w 0x2c00088230036 0x20c400b882f0b3e 0x28c00bc01f007e 0x2a4000801f1082) (w 0x7c42080170a72 0x1f12000c0010016 0x4024400b8a5e 0x30409f827e8003))) (q (q (w 0x35143bc80a6802f 0x1aea00dceeb16d2 0x21408e401f8172 0x15242f988fe807f) (w 0x19bc6c340438a8e 0x351414f83171aba 0x3bac3bc865516d2 0xbe131802e8093)) (q (w 0x2051c3c50549 0x55476c4001832e 0x201cc0010072 0x13e429c40a58366) (w 0x21ca053c5871d5e 0x962054c155086a 0x3b642c8835f08ee 0x3060cb80088157)))) (q (q (q (w 0x4007824f06ed 0x8dc0ae40c782aa 0x25403040c9822e 0xfbc07181e680c3) (w 0x399431b82c900ca 0x10dc6dc8e2d16b6 0x8241c5870880cb 0x2560aa80bf067a)) (q (w 0x223413a87231ad5 0x84c4c540bb8176 0xd841b1856d0192 0x2934632892f0526) (w 0x1c3c0cf8033074a 0x19540298075012a 0x4245800f0346 0x55405288331046))) (q (q (w 0x3d2451240958ae2 0x171c0578095107e 0x1de42898b2d0b7e 0x20e438f89c10d4a) (w 0x25a43458eeb1e76 0x122c01c88411a26 0x47488ed9104a 0x5242b64095814a)) (q (w 0x25a43988449041e 0x68c56980ba815f 0x354478a40bb801e 0x18a413e861b0282) (w 0xe4c298860f0c2a 0x20c42248823001e 0x122c229878b014a 0xdc05d40bf8002)))))) (q (q (q (q (q (w 0x3a4441280af03d6 0x22405f80751062 0x1a2c35280530106 0x2cb42df89690e3e) (w 0x3cec2b88eeb0ef2 0x20b478380950916 0x40dd883b025a 0x1b431b4037814a)) (q (w 0x2fc01b8033016a 0x3a4476c88250346 0x2cb42df812d0376 0x20c03a8eeb0ef2) (w 0x1a2c35280530112 0x3cec2b889690e3e 0x20ec7838001012a 0x240a01bc0a5105a))) (q (q (w 0x18b407c84e30412 0x3d241b2841d1d5a 0x1c7c3cc8037107e 0x20c422489691dd6) (w 0x122c007812d012a 0x20ec41988230002 0x65c0528f07105a 0x3c0aa8168806f)) (q (w 0x14e460580aa80a7 0x209405480c7076a 0x2c2036c0011db2 0x36e42cd870f01c2) (w 0x62455289590cd2 0x47488ed9104a 0x105c1854095814a 0x354457583a50a4e)))) (q (q (q (w 0x270439880951082 0x1b4418844912d2 0x256000848b014a 0x1844f2836111b1) (w 0x1cc441280950a72 0x4245806d12d2 0x1094362406d832e 0xdc412587110bea)) (q (w 0xa8c01c8ef30dde 0x18b42bf857d1082 0x398c19d8a250cb6 0x20cc411812d1e92) (w 0x1bfc4b487310376 0x3bac3cc87790d16 0x4245883f07ee 0xdc0368197014a))) (q (q (w 0xde052883b0aaa 0xe676c80530181 0x14e01b80a50002 0x5404680f916a9) (w 0x5542cd80411062 0x4b400489f111ca 0x1cc40e08ed91046 0x20dc000848b12d2)) (q (w 0x14c1fb80a5006e 0x6b417f4009832e 0x196c4208629006f 0x65c73b4053944a) (w 0x1e64053883f00a6 0x14a036c00f1dd6 0x20fc7a48eeb0f32 0x3b64748806d00ca))))) (q (q (q (q (w 0x40d18009104a 0xe4032c197014a 0xcca01cc001014a 0xec0a688391582) (w 0x65c04c812d00d2 0x1d5c4b4873b1db2 0x294032883708a6 0x20940048039086e)) (q (w 0x3d24029403b8002 0xe401d883f00ce 0x240328eeb0f32 0x605280011db2) (w 0x2627a831912e9 0x1cb201ccbf500b9 0xd9c062403b834e 0x60db800080a7))) (q (q (w 0x2872032c3c10611 0x9da033c0010a76 0x29bc5ed85b9113a 0x1a146b586410446) (w 0x35c5c9830314fa 0x42e8800708ea 0x20dc4a6883e800f 0xb5c43e40699076)) (q (w 0x163428a406d8fde 0x25623186af198a 0x4144852300b9 0x2967488b688133) (w 0x209a036c07300d9 0x29403687e305ae 0x654345406d9d22 0x1bc1068dca80e7)))) (q (q (q (w 0x1b2037c4610fce 0xe4015406d832e 0x29e17d89ba814b 0x2a631d85971c56) (w 0x2cf2036c1b700d9 0x2d5c42683530b1e 0x2ae29d8257022e 0x1dba057c181143d)) (q (w 0x119425e8497190e 0x2c600082f50396 0x2c4452821b0061 0xdcc74a40318002) (w 0x14241af867f0736 0x18a44fe8223194e 0x65c0e5836b0cb6 0x2652058c00108b2))) (q (q (w 0x16cc134868500ea 0x6240ae822d0b5e 0x2ee00081cb0162 0x1d440089b1111d) (w 0x7cc0288d710cb6 0x188431383730c52 0x11640cb81a912c6 0x1eec0c840518002)) (q (w 0xa744bb81bd1e52 0x14405880bb026a 0x65c0d4802b08b2 0x92028c0310002) (w 0x1a0c283811f097a 0x89c0cb86190c3a 0x3dcc2f940258002 0x52c2df897702ea)))))))) (q (q (q (w 0x944df80a30b6e 0x1ad4028821b03b6 0x1be44a586f512ae 0x3c2c37d8a2f0352) (w 0x401581970062 0x1b40cb803119c6 0x1bfc6118b8e804b 0x12442588733073e)) (q (w 0x32dc00e844108ee 0x712018c001032e 0x229410d88210f0e 0x65c5f185bb0062) (w 0x96012806d0002 0xdd45e7820b13c9 0x2d4450282eb12c6 0xc600081970a76))) (q (w 0x52c38a83810005 0xc414280a305d6 0x3402001c0010a76 0x3722012c197004a) (w 0x174424088210446 0x86c22c40318002 0x46421987610a16 0xc600180010062)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,139103993389263),(2,71032472508556702566834198),(3,76473708761182573487120590),(4,563012083009191965),(5,55011437905148507632959519),(6,616566985868110800645122097266),(7,1761313),(8,9298275986130812846194),(9,1761336),(11,2028466289329856441722927537381382),(12,69822180945303238888079375),(13,37783359590500440612290592),(14,14362787926),(15,1139547611030438069),(16,1058472920454586482),(17,6491118820992486721678143880708128),(18,9335133494410822746144),(19,8486470661086244921458),(20,954876934013198478),(21,131955824672880),(22,986406528108871734),(23,58491143578514248284986242396739338256),(24,1139543212648227023),(26,614091105789508485208031035408),(27,9335151512107867152417),(28,1117005969500282912),(29,9187564044875917443254),(30,14698537099),(31,309521583516890365980823404559),(33,24698028133),(34,8080637774664290271263),(35,4442157219342587112261763931037723),(36,9187041560790030368800),(37,9335174026811630264434),(38,33615875857147258489749970348750086727150963220486),(39,76473745587107379572523122),(41,886468442723354571917809344534),(42,67133478011012160742839832920686133282),(44,138549069316129),(45,1117005962520485920),(46,1117005969499996192),(47,1135026965079048224),(48,8634116677870652891271),(49,139104395567159),(50,1058466323385409683),(51,8671010164368402202758),(52,74962256289177168888725534),(53,596753294007457792766359249038),(54,1687704),(55,72846451587902581387739250),(56,9335174030110902960158),(57,4206321549806114430998),(59,7600878300365559431199),(61,5030631862445306753812417030602782),(62,1139547609284624416),(64,3948067152569081389070),(67,626472924366038413537974681630),(70,193128923104871765245213884422),(71,9335173960283995103264),(72,269902968788015713165857013770),(73,411077715827804150256752676728406389481478),(74,41376988307058975225972327074143584370),(75,307045703918259249557937602592),(76,614089292400774579457192362006),(77,623997043955466818996757479479),(78,1135020366264647712),(79,968389382498361479),(82,74962256221649571213623328),(83,76473745668173270095298674),(84,626472924144713527748560355442),(85,41875732781498411034668041114144301170),(86,8276094731445308154164325199904790),(87,2535578530763325079249585313218594),(89,1585396276149215264),(91,711652307699499038),(92,16980091061),(94,409845160357314579),(102,986336149297684502),(110,103364428193835),(115,139096341544992),(116,10402971681),(118,37480869822617558502866972),(120,5132063720829772909830683879923826),(125,193140409412957761349448032266),(126,69823103854494315222138911),(129,37783101313562658608529440),(130,37783101309057959469531168),(131,139096341536800),(132,8523364149783419871370),(133,1121528814138876018),(134,5132063720829256211825641298739257),(135,8892393559564275343392),(141,76473450479741743960539250),(144,594280739692380548069488574486),(145,15771984011),(147,1134990675088244760),(148,1121523862712033394),(150,12214255649),(151,2474019),(152,886437913546812417843904962598),(156,9335174030111171854543),(160,10276976397484404739489798),(161,42041784868923200195219892078146502684),(162,42041866001036592134210826508958630002),(163,1121520566727778418),(165,98415552807026),(167,9335174026811562729586),(169,2535600816102105216257624163811362),(170,14698127515),(171,8080583716077746520086),(172,12685041819),(173,1360145918250639405),(174,103366039781530),(176,626472924366164547868888203418),(177,450378656582459406),(178,3691331625),(184,76473745609591838510825505),(187,43432857034778),(188,11807051201152098238494),(189,563012083009683516),(190,37783138171013764282368032),(191,75264524642080826546430097),(192,2535578530763325079249585648762914),(196,16980091037),(198,61149599552751706422435309837928046626),(201,1288047087694594062),(202,130870426294833414276374550),(203,183),(208,1121530463808970784),(210,1085484072321990798),(212,8671010164368804855922),(213,30238650343438),(214,1139543211708235809),(218,21542699040),(219,159),(223,9335174030110903427186),(225,1058456975187476648),(229,9335110967620418527346),(230,1139544862318461133),(236,94018043199622),(237,1466539),(238,124804368777350),(240,14905419600110310195234),(241,92918531571846),(243,99515601338502),(246,5111783787106199810167836115632335),(250,194621209362531),(253,31133529438102815655477258),(254,1950113616380551182),(259,1466523),(262,1400987),(269,1548467),(271,8892389116448727548018),(273,1548459),(274,1139531116678127770),(275,12013690994),(276,16980091053),(277,175925551767584),(282,614087779435349809391328477216),(286,120410080436338),(294,139104060407963),(296,1139534965237260402),(299,136904365744242),(301,9335137998011993661554),(302,5801383212056397883288890477117471),(310,4206335084793312657414),(320,1378164161628233746),(321,1117024661197946912),(324,1058472916629209118),(325,129207314825355),(326,120960977100914),(327,129206375235757),(328,120960977576075),(336,1085494517749325969),(340,1396214294534086694),(341,9335115470669350404252),(342,69823546725036846611693599),(345,75264635128894884081246356),(346,1139545410597699773),(355,139103456174248),(357,986336150841196575),(365,8855491084563197567006),(366,122414291183437625738649622),(369,2751725593),(376,1121523315238363278),(377,12322888955435275247623),(382,124259243548786),(385,139104395952301),(386,1058466873409642653),(387,9335174024612271333490),(394,1135043460169924640),(398,8080619722334240243743),(399,9298276030116714438770),(400,76472638732920062295376022),(401,9335174021863760420978),(402,75264524637575024002457615),(405,9335169497916523634720),(406,856725236946700783730016108570),(408,981884784794320928),(410,9335169507266533113888),(419,9298240006267967594703),(421,10551947455322220773387),(423,626472622171607642006022119566),(429,170159960976382567133716783308601202655238),(431,14228750536),(436,12619077196526933065735),(449,1117021915708047474),(458,1121524415823773900),(476,1116992773749473310),(481,2028377149487147582856308617043978),(493,72846414689906435355443345),(500,8670938102373096235150),(502,767557282543071781576851505167),(506,1382623778508455942),(513,13023851694695525900302),(517,8523382166934332252302),(527,9335110971468709224601),(528,76170370127770295754121246),(545,995413179554685074),(547,193128923104894284342929514506),(552,1040449725315358862),(553,420),(555,995412629731557490),(558,27649605664),(560,120410953375858),(561,9187519004480456212649),(562,118211661160562),(563,120410684416114),(567,8523382168583600185458),(570,9335137998015014060238),(576,16711868620),(579,981871588574232606),(580,9150666051473898553478),(581,704545),(601,16644751512),(602,9335169526511544483992),(604,14430077081),(606,1810641),(607,50033617788953),(611,8120623136),(613,97020761649607368019206182),(617,2821381867769869707152155021594529874902966304),(618,3456785667062653816622314902985152162431287330),(622,463918595677175822),(630,1135026963468255262),(631,9335174026807401980018),(632,1824026575273435208),(641,139103053766856),(645,76473708761182573486997692),(651,247615513834305568113009352727),(655,9335174017465243811872),(656,4868347819558284349343113641451546),(657,43432857034774),(660,23623073824),(662,9335174015265683685408),(663,450378656582459409),(669,129208120270962),(670,15705358563),(678,76473745650166570851860680),(681,76473745654661923538010226),(687,1139547608681250930),(705,1121528812594897041),(708,76473450461718548955234418),(717,86871821565985),(721,3948067150369521065998),(733,9335174026812032729202),(742,76171514199766513923522731),(760,986403230916870298),(772,12175256457150223441930),(773,28790456352),(782,124808731189362),(785,134154512908402),(787,124258908258418),(795,16711778457),(797,139104933027954),(798,136905641074802),(837,432),(843,282280554021248159845097685010),(847,3449143),(849,3514655),(850,3547439),(855,8671014676762847412338),(858,3383583),(863,3547423),(883,409871548636438542),(885,1292563332980850710),(887,307039355139001662269479469084),(896,114363102478471),(899,1085496717980950733),(903,711649014735487006),(910,3481935),(915,9335038901779036323954),(931,1139531116342493384),(939,3449191),(944,132505379938511),(948,3416427),(959,68727060914256),(966,1017933926738837618),(967,74962293205176722878677106),(980,1139547610761887858),(981,10551929453568162258970),(984,416),(985,136350046027809),(986,424),(1001,3691249689),(1005,14942272545964605792262),(1011,986406526230118514),(1033,138553096110173),(1040,1139547610761625714),(1042,10604380193),(1054,8707921672962383143112),(1058,819735405792378934),(1065,56826525286096902824425371630515077126),(1066,6125535306748698934758688518455302),(1070,76473745587107379573063794),(1071,1080977172481056822),(1073,121510397804696),(1075,76473708761179823500034248),(1097,37481165033591828967620640),(1102,132505379938449),(1109,15975330746489054158862),(1111,15975330746489054158865),(1112,37782621630646255477915682),(1123,1035941176207327271),(1148,1035926881885814886),(1152,8043744285425212391538),(1176,9335173996571838972018),(1178,9187564045424532250829),(1181,166029074620433),(1182,2941249),(1186,1058459725644046478),(1188,252219173399347214),(1195,3383599),(1204,428),(1205,17594266632214),(1206,17594266599438),(1207,1121528814205796521),(1208,8121024568),(1209,1697887849535553558),(1212,4464580496828504932390),(1216,8121122872),(1224,36574175471421786637852686),(1227,166033168457770),(1232,114363101986887),(1233,508950190749900822),(1234,1085481323139833991),(1235,171154380106678286),(1237,1396182408629731366),(1244,1067469673812541582),(1247,1139534964968824946),(1252,927841589400092687),(1257,1040449725382910154),(1258,1139531116141191322),(1259,6174507040),(1260,3481903),(1264,3383607),(1265,391843957598109727),(1268,3449175),(1271,16926990841650492131688462),(1272,6912663566),(1273,132506722214088),(1275,3416445),(1276,1085496717511106767),(1279,1139547610090455154),(1283,3416411),(1287,127007486189734),(1295,491576),(1297,1121520566459342962),(1314,5111783787106199814651092227203186),(1316,1085496718316396658),(1325,1121528813870309583),(1327,8486430102296889712670),(1329,1612345298024710199),(1335,1139543212648169641),(1352,9187577556224219463794),(1357,129207784546474),(1364,14362976408),(1367,1657393389933256784),(1373,20268048426),(1374,120410617782426),(1379,113260302041103),(1383,75264524642054433703165984),(1384,15168348274),(1391,252231819058216982),(1392,819734300642762767),(1393,1024029),(1399,1515552),(1402,11807033228536776048672),(1403,13356005721448725102666),(1404,7637771781922016583734),(1408,1040449725517127830),(1415,8389353504),(1427,968389382498762887),(1434,62129386946592),(1437,119861130453138),(1442,1099002568590942322),(1446,1058466873409683661),(1447,3800421136337516027918),(1449,9335174030106943537182),(1454,175925551693849),(1457,9335151511563212128460),(1458,15089999657227509891106),(1460,458784),(1461,8892393607397393236000),(1467,30788406132753),(1476,120402764980251),(1490,1121528812326559913),(1499,1139547609687883890),(1505,297137347494716228791800496162),(1508,563013732679901276),(1510,655392),(1521,9335174026812368273522),(1526,1135039612953878729),(1541,1121523315976560841),(1554,97318256050320),(1567,171154380106678289),(1576,990912328974811250),(1578,1288072926284996630),(1590,1139547610090717298),(1599,1139531116543623282),(1611,1139547609687761010),(1612,819754099772031030),(1617,1139531664151781490),(1619,1139539912234213546),(1627,963870386419859479),(1641,157232243326993),(1649,136351656902713),(1650,1139527816330846322),(1660,986406525491798130),(1664,136351656902688),(1668,26297162157928485549760526),(1678,103371644007166290231484498),(1681,6174670880),(1692,8892141388778314014750),(1694,1712160),(1696,1085496716772851885),(1698,491552),(1704,1135026963468754974),(1717,124806650757288),(1723,34563579159943353538542336342077063198),(1731,753696),(1732,8486186851288941322263),(1733,1117019163639873575),(1737,355805263430934550),(1754,113813212414094),(1756,1040445877024596103),(1760,113813010571345),(1761,1058466322915647623),(1765,1085496717511073962),(1777,1396182408629731369),(1794,9298240006262598221958),(1810,13208332681419566997559),(1814,1121528812259319953),(1815,128654740119690),(1821,1116992772810154000),(1834,1135007167762841632),(1838,1085481323140030609),(1841,206716307046455),(1845,1117005969499996217),(1846,9150404814659709632569),(1847,1121530463137374361),(1864,10604445729),(1878,753744),(1892,1035927979517337616),(1900,10604478497),(1901,113260301500449),(1903,126454441230369),(1909,413),(1911,70730204155700334916419614),(1913,119857371365409),(1914,128653464518689),(1917,8043600154838469697559),(1923,1080977170870444062),(1945,131951999451169),(1956,1116992773749678110),(1959,193522435842080),(1971,8486322015906839584791),(1988,6174507037),(1989,8389353552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1744413810f107d 0xc409c84b480a3 0x157a012c06d004a 0x28e0008481060e) (w 0x28c0cb8ce30025 0x18ec5a2851e8027 0x94009853d137e 0x4e0cb8d010002)) (q (w 0x283c55488630a99 0x65c05482f7043a 0x4c000801f00da 0x28e0cb8d01004a) (w 0x27545b1844302ad 0x31b41138b3b0646 0x32dc00e863b13fe 0x65c05180250a7a))) (q (q (w 0x3404009800100da 0x18ec0d040a3832e 0x31fa058c0a30002 0x41af8727040e) (w 0x177412689d48177 0x220205dc5030176 0x12ca05fc7e9097e 0x2e92058c0130162)) (q (w 0x2b4405482f70ec2 0x4036819704ae 0x2c429e80a30026 0x3a440cb8d01004a) (w 0x1de402181fc8027 0x3d3a012ceeb0d16 0x1f943f980a38806 0x11bc04d81ab0fea)))) (q (q (q (w 0xbc403a80010902 0x220405188908137 0x65c04d88431106 0x1d4000848108de) (w 0x6d45ae409b85e2 0x26c3f188271aa2 0x1b40cb848108de 0xd1a04dc0130002)) (q (w 0x33400e40a38a76 0x1f4c41340a9832e 0x32dc05480b18fc6 0x40a054c1970136) (w 0x200c3fd87fd0b82 0x1fca060c7d30fca 0x2fc3e98803161e 0x26c054801d0512))) (q (q (w 0x26e00081970026 0x30444580491121 0x26c34586a5025e 0x1262aa8013032e) (w 0x452d8aef0019 0x1240008a4917da 0x2c9a006c01300da 0x34f46e1404988c2)) (q (w 0xf0401e823d1c0a 0x26e03680130002 0xed420784bd18a1 0x52c240837f19f2) (w 0x2a601e80010f1a 0x30600080730181 0x7842ba84f11b0d 0x1de416f83170be6))))) (q (q (q (q (w 0x3bac5b482e31a8a 0x221c44488910b82 0x210c44187e91116 0x2a465b80b10182) (w 0x1b40cb809b0a7a 0x70a04dc00d0026 0x8f46e181e703c6 0xf41e089f91a82)) (q (w 0x2a40f640c18002 0x26c060853d028e 0x34009806d0002 0x1f4c03987f88137) (w 0x7ec42a40a98002 0x21403f82df062e 0x2da46a280bd0d4a 0x2244345896d05c6))) (q (q (w 0x220c3f488871102 0x120205ec0a91086 0x65c03a8ae1128a 0x31e0778126818b) (w 0x362407a82d510a9 0x10c0978e55053e 0x3bec3bc86a5010a 0x1a2c5b48d45004a)) (q (w 0x2c40cb80bd1dd6 0x26c0068013032e 0x2a40638efa817b 0x160c47c40c7832e) (w 0x65466983250faa 0x1a2c35f800112da 0x288c2c18c988193 0x22aa065c00104ae)))) (q (q (q (w 0x38b4065853d018a 0x220c345852f0f8a 0x4c0cb80c71086 0x1b400680bd0136) (w 0x2da009c1970162 0x1b60cb8cb70152 0x7403680bf104d 0x65c006809b0026)) (q (w 0x1e3a006c1971a02 0x3a4400640138092 0xc74464400d836e 0x654464406d906e) (w 0x26e000868b0a46 0xf0403280491c09 0x1ca024c001007a 0x12a400640658002))) (q (q (w 0x87c051809480e7 0x65c5f1814700e6 0x52a04ac0010a76 0x11843c680210516) (w 0x2541c180010a76 0x40a740958002 0x24f453140a3801a 0x3fc7b38a5f02f2)) (q (w 0x252404588c68153 0x2b8c46940b193c6 0x2d3a05bc9a3101e 0x20b4783826d0106) (w 0x3d9c07c81010152 0x1482054c00101fe 0x55c09a8121016e 0x3405486370776)))))) (q (q (q (q (q (w 0x28c039801d0b3e 0x1dc41340a9812a 0xc12054c0a9016f 0x2a405ec63709fe) (w 0x8342dc40a9801a 0x18dc25683eb0be2 0x77438080bf801a 0xd1c1e0803d047a)) (q (w 0x28e00080a30152 0x1ccc05a86a51575 0xcc1598d1d0256 0x309432f844107e2) (w 0x17f455e84db1ad6 0x88c0ec896f0c02 0x8b409181db041a 0x372c147823d017e))) (q (q (w 0x18dc38385d30776 0x740608001001a 0x65c051819700e6 0x182c3ad4033812a) (w 0x44c24f836114c6 0x137c18f80110a62 0x129c1dd8b4d0e8e 0x9c145806d0972)) (q (w 0x3400084610056 0x364a008c0950066 0x2c473582d91b16 0x4403d801d01fe) (w 0xcc04a84bb0002 0x217c4c8801c8023 0x222c43e88871392 0x4008802d111e)))) (q (q (q (w 0x122008c033012a 0x8a024c0010396 0x2764011c6f505a2 0x7407f800480db) (w 0x1a2024c049000b 0x370459a40699e92 0x222c44388450ae6 0x8f40348049111e)) (q (w 0x400883c1007a 0x1ba008c033012a 0xa2c3c781130946 0x340008461004e) (w 0x7407f809a804f 0xcc00880270093 0x2dc01983b9012a 0x8f401e8012804f))) (q (q (w 0xee400280010782 0x160198011004e 0x1d3421b88af0f89 0x220c42280b30e02) (w 0x8f400288271086 0x4401383c1007a 0x1eaa002c1970002 0x1ad44f0801187da)) (q (w 0x1aba009c0ff0002 0x2ac2318a9b072a 0x14ec548863d00e6 0x17a013c00117c6) (w 0xd8431384411a12 0x26e420681db00ea 0xd7c1f283eb1536 0x740138c0b107a))))) (q (q (q (q (w 0x2f8c548863d00e6 0x400282890a76 0x208418789d6804f 0x18dc02585d709be) (w 0xcfa019c00d0002 0x244404287db00aa 0xb4447b886111d6 0x25ac37a877905aa)) (q (w 0x3bac5b4806512da 0x17c00e865501fe 0x2da4100806c8097 0x209c41b8eeb0f6a) (w 0x1cc02588231066 0x142cf80270066 0x1a7c3518010804f 0x3fc00086d50db2))) (q (q (w 0xd7c0918a9a8023 0xbf44df80670912 0x86000853b0042 0xa24019c0ff0131) (w 0x8400e80030002 0x217c37380ec8097 0x220c43e88811392 0xa24002804b1086)) (q (w 0x9c00186670002 0x12c019888a8097 0x9c0018021003a 0x292010c0010512) (w 0xe2019c0010352 0xcc00e80fd004e 0x17c01380010512 0x9c14180050042)))) (q (q (q (w 0x362c6c988d08043 0x278446382c08067 0xd044a486f50116 0xfa2019c03305b2) (w 0x30fc4d387dd00ea 0x3b22025c00d1b16 0x1d44f082c107d2 0xd045bb89490dea)) (q (w 0x34019804b05b2 0x3ec03a834a8067 0x15741b085751b6a 0x1b643ab86a30ac2) (w 0x362c47989970daa 0x12e1fb891510e2 0x24ec03a80291d91 0x1bd44ab826704d2))) (q (q (w 0x8b402582d90682 0x12e42988ca7076e 0xcc2518039083e 0x840138005001a) (w 0x4c00880228053 0x21c46c589a713c6 0x131c07f8907122a 0x842cf8029003a)) (q (w 0x25c4474011804e 0x444218883110e 0x199c01380210b3e 0x8042b984ca8023) (w 0x3d2441b883f0682 0x9c0008011104e 0x131c18a40118042 0x44010c05f0027))))))) (q (q (q (q (q (q (w 0x65c00280270506 0xb1c25e8a6e8023 0x42dd88210f52 0xc08d40238ba2) (w 0x134c48a40038002 0x11d42988001111e 0x1372013c0030046 0x27246c381770982)) (q (w 0x131c440888710fa 0xc003801d004e 0x10dc1a740078046 0x30fc4d387dd00ea) (w 0x9e4478d8b01fe 0xb8473682450ddd 0x2dac53789d705ca 0x3394342876109be))) (q (q (w 0x4404825b0312 0x210c01185d10cce 0xaac28540299106 0x5ac2738f89061e) (w 0x220400185d10052 0x7401384c70046 0x1400180070062 0x142001c0110046)) (q (w 0x4401180031e92 0x1e000810a8007 0x4400380730091 0x1e002800300be) (w 0x3403989350c6d 0x142768011000e 0x1401040078006 0xe0cb80070006)))) (q (q (q (w 0x13ba002c2d91b15 0x1972003c00d0002 0x6b4342401192e6 0x6cc00140218ba2) (w 0x265c020808c8047 0x3e41b386a504d6 0x444bc87a10202 0x3d2410085731cc6)) (q (w 0x8c4118289106e 0x1c3d980211e66 0x2840008ed90312 0xc245812d104a) (w 0x3b6405e800c800f 0x3e413640118006 0x40298e250112 0xce404886768043))) (q (q (w 0x111a013c2d505a2 0x8401382c101f2 0x122c13389f10082 0x27a43ab89d90402) (w 0x114c3da89f70d3e 0x167c0088d510f62 0x16409688250142 0x20cc4118003000e)) (q (w 0x40118289106e 0x260434f84d48023 0x1ecc7a4845312e2 0xa2441b82010022) (w 0x16401188231066 0xc000812d000e 0x13f40534003832e 0x7c31d86371cde))))) (q (q (q (q (w 0x18da003c00d0002 0x34000863b039a 0x12b42a940118b0e 0x86000800d18da) (w 0x3ac07f87e70039 0x81c55e86368047 0x9e000800d0c3a 0x582014c0730089)) (q (w 0x6c4484031895a 0x195444580070037 0x1e2aa88891086 0xce27a8319159d) (w 0x71c0bf82711ad5 0x161c094803b148a 0x2c020c00d0002 0x4444880331012))) (q (q (w 0x220c42180070017 0x23c018887c800f 0x202400488910646 0xc29e8889001a) (w 0x2eda004c88b0002 0x22c2008c1890a02 0x109c2f9845d0aee 0x3514775877f0ef2)) (q (w 0x2400888910b82 0x222444188431116 0x2600088870006 0x7b443e804702ed) (w 0x51c00480211122 0x74003853d110e 0x40148843005a 0xfbc31b40078006)))) (q (q (q (w 0x24c464b82291042 0x3400f863b1cde 0x3f446940098002 0x2bda00fc0ff0a46) (w 0x348c47688ef0c12 0x1c6405682dd03ea 0xc5c5b281e10ea6 0x10c0978d45003e)) (q (w 0x27a44ec86a300fe 0xb443b487410ef2 0x25a4291896d05aa 0x1ec477584530f6a) (w 0x1cc00e80ff16d2 0xc00485550002 0x39bc480401f800e 0x4a431d81bf00c6))) (q (q (w 0x8600680010b0e 0x7c01088131b0d 0xbc5634029800e 0x25b43a0807500f2) (w 0x3fc01480411dd6 0x161c0108073003a 0x7e0038003003e 0x27fc11384a9009d)) (q (w 0x192010c00d0002 0x4bc0c682010126 0x1de44ec80850086 0x1ed401282d505a2) (w 0x965b48d451dd6 0x14f401080010056 0x19448840298caa 0xa400e80ff004a)))))) (q (q (q (q (q (w 0x7c29e86550042 0x322012c003000e 0x1cc00e80ff0956 0x7c29e8257004a) (w 0x7e0008003001a 0x195444580090035 0x155400188891086 0xc44188430016)) (q (w 0x22040108e548013 0x2724040887c8017 0x2429e800a8037 0x1e0018007003e) (w 0x400684a900f9 0x2e08288408013 0x20cc411883b0012 0xc0038839104e))) (q (q (w 0x12b44f982908013 0x57431b85cd1c5e 0x5540138d45061e 0x1c42c3803b001a) (w 0x21040198805090e 0xc003800900e2 0xc8c4ea852c8013 0x18ec0438021168a)) (q (w 0x2c00080030a7a 0x20e441988231076 0x18c5a9400b8006 0x297c0be882c803f) (w 0x20cc039801d03da 0x209c00f88410002 0x7c42084ab090e 0x1c41380090016)))) (q (q (q (w 0xe2003c003001a 0x26000802b055a 0x3fc29180fd00b9 0x62004c009003a) (w 0x23cc1688085009a 0x131c5b481630456 0x10c37a8d450aaa 0x27640978eeb0ef2)) (q (w 0x1c00482830f6a 0x36e414688448013 0x361c20b8e3b09be 0xf45e68b690a5e) (w 0x220c421800100ee 0x2c02005c009000e 0x15c57c810908ca 0x3400089d308a2))) (q (q (w 0x1fc4d088528033 0x58c4f48075010a 0x1f1400c801d08a6 0x217c2158427084a) (w 0x2c4408bcd082e 0x2442188831116 0x86c11285888013 0x1622005c001040e)) (q (w 0x2c63f8623056a 0x692005c00108c2 0xcd405d835506ea 0x3fc291896d00ea) (w 0x24003800b003a 0x66291805a8017 0x41c479832b0b11 0x1c000800d0946))))) (q (q (q (q (w 0x97200fc0090016 0xb6471d88f3028a 0x44b48b690d46 0x25b400c807900c6) (w 0x2c00f801d01fe 0x432005c009000e 0xc0c1508c990172 0x14bc26f84171c76)) (q (w 0x46c38bcd01ce 0x223c44188430012 0x272005c00b000e 0x8c09a815502ee) (w 0x2c00380010032 0x7c23784b8803f 0xa3200fc00d0002 0x102c113846708ae))) (q (q (w 0xf400087dd006a 0x1d403c8019098e 0x7c00e80ff12da 0x7f2004c009000e) (w 0x1a2c06680f7007e 0x2244016801d0033 0x244218883111e 0x2600580070002)) (q (w 0x2c00480070025 0x26005800900be 0xc82005c6eb18a9 0x7e075802302b2) (w 0x22c005800513dd 0x147358ade800b 0x14f4000878d04f2 0x26fc230801f0006)))) (q (q (q (w 0xc29e80010f1a 0x52a002c009000e 0x1e34002803d013e 0x14f4006800108c2) (w 0x1602280030012 0x361c26e8b8902ed 0x2444389c910fa 0x14000802d003a)) (q (w 0x219c4d288448017 0x222c26f828d04a2 0x224c6c387c5082e 0x2c01e852f179a) (w 0x210c441888f110e 0x14f40008667000a 0x1600380090006 0x2242005c2d91229))) (q (q (w 0x210c441888f0032 0x1418f801d0596 0x24001853d0002 0x145c4684005800e) (w 0x41c483887111e6 0x56c1e140198136 0x2454168807f00ca 0x131c5b481630456)) (q (w 0x3c457a8043025e 0x1de437a80010032 0x663da89d91dd6 0x3fc5b481950015) (w 0x43458019003a 0x1400380090006 0xeac17980168017 0x272443e819312da)))))))) (q (q (q (q (q (w 0x1ed438e88831086 0x3c411a802a802f 0x22243338001002e 0x326200bc8871102) (w 0x328c67288671cba 0x222c26f84170606 0x14a45e6801b0312 0x5c00e83311126)) (q (w 0x25a43e287410d46 0x2204443852f1dd6 0x210c4418889111e 0xc00086670016) (w 0x2600280070012 0x17c00380050026 0x1c1dc80050012 0x14f442e4005832e))) (q (q (w 0x440c48ce502e2 0x260d98004800f 0x3b6400780070019 0x1e00180050002) (w 0x52c31484670c45 0xf46dc8bc90e1e 0x2abc20b8f070a4a 0x209476c80411e66)) (q (w 0x16477587790002 0xc77a8009000e 0xaa40ae400b800a 0x8b40bd830f0672) (w 0x1de455782670a4a 0x1ac6bb40119dd6 0x34e476d85a300ea 0x4441d81ed113a)))) (q (q (q (w 0x3b7c12b81470402 0x340aa800b0a7a 0x476c800f0346 0x1a7c02c88251dea) (w 0x1c3da89d908a6 0x14245812d0012 0x3a4008400b8006 0xc5c5e1806103f2)) (q (w 0x17cc1518f07084e 0xb6c2108aaf02f6 0x3b642aa80411e66 0x1de44118655104a) (w 0x1a7c77a80591dd6 0xc3da89d908a6 0x4b4003800b1aa2 0xd6a006c009000a))) (q (q (w 0x4d42cd8231002a 0x1a7c77a801104ce 0x122c3da89d908a6 0x3e1008003000a) (w 0x112c1b480830281 0x3bbc19683ab0b46 0x3b640b58ef51db6 0x27a43d88a071046)) (q (w 0x122c3da871d08a6 0x35440028ef30006 0x4c41ed4011800e 0x3c41d8d390022) (w 0x14f476f82570402 0x1d5c0058ef3001a 0x20cc003805908a6 0x209400080091046))))) (q (q (q (q (w 0x1e002812d0006 0xcec2bf82a30285 0x208c76c816b1e66 0x18a477586f51066) (w 0xc7a489711302 0x1400387b30012 0x3b644c08629006e 0x1c3d980091e92)) (q (w 0x15fc0a9400b800a 0x208c79982db155e 0x3bac3bc89711066 0x3740b2400d9dea) (w 0x3ab41c881811bc6 0x55450f830f0cda 0x2604229869f12e2 0x8c408083f4801f))) (q (q (w 0x59416080c30502 0x1a7c00081f91bc6 0xe44057401188a6 0x3b640078ef31f16) (w 0x342f689711066 0x1644c086350022 0x244118f490016 0x3bd409680070f66)) (q (w 0x36002848b0006 0x26ac16080c30d2d 0x44006820102b6 0x260434f89d90c6a) (w 0x2c02c84530f6a 0x2441188331e92 0x409680070f66 0xc0028ef50916)))) (w 0x1b7032e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3938,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u23 Z935 23),(R Z1979 u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z315,Z4040,Z315,Z315⟩,(R Z1260 u29 29),(R u108 (R u98 Z2157 98) 108),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z532,Z4146,Z532,Z532⟩,Z1478,Z2365,Z3620⟩,⟨Z720,Z1791,Z2670,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R u48 Z2020 48),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z353,(R Z4060 u29 29),Z353,Z353⟩,(R u18 Z1303 18),(R u108 Z2252 108),Z3335⟩,⟨⟨Z565,Z4162,Z565,Z565⟩,Z1533,(R u63 Z2401 63),Z3688⟩,⟨(R Z772 u111 111),(R u108 (R u98 Z1840 98) 108),Z2710,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3980,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1072 u87 87),Z2064,Z2997⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3488⟩,⟨(R Z639 u29 29),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R Z2539 u97 97),Z3758⟩,⟨(R u48 (R u32 Z797 32) 48),Z1892,Z2755,Z3898⟩⟩,⟨⟨⟨Z275,Z4005,Z275,Z275⟩,(R u82 Z1121 82),Z2102,(R u108 Z3113 108)⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,(R u32 Z1407 32),(R u48 Z2330 48),Z3560⟩,⟨Z663,Z1746,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2795,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1985,Z2920⟩,⟨⟨(R u23 Z319 23),Z4045,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1274,(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨⟨Z542,Z4150,Z542,Z542⟩,(R u95 Z1487 95),(R Z2377 u112 112),Z3637⟩,⟨Z724,(R Z1796 u97 97),Z2679,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3965 u29 29),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u48 Z2029 48),Z2965⟩,⟨⟨Z385,(R Z4064 u29 29),Z385,Z385⟩,(R u82 Z1323 82),(R u108 Z2259 108),Z3384⟩,⟨⟨(R u108 Z598 108),Z4166,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1545,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3706⟩,⟨(R u48 Z781 48),Z1860,(R (R Z2724 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3986 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),Z2076,Z3004⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1379 95),(R Z2300 u61 61),Z3496⟩,⟨Z647,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1899 u97 97),Z2768,Z3904⟩⟩,⟨⟨⟨Z282,Z4009,Z282,Z282⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R Z2112 u97 97),Z3194⟩,⟨⟨(R Z509 u66 66),Z4126,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1423,Z2337,Z3577⟩,⟨Z670,Z1764,(R Z2643 u119 119),Z3803⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2804,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u87 87),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z330,Z4049,Z330,Z330⟩,Z1283,(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,(R u32 Z1512 32),(R u63 (R u48 Z2385 48) 63),Z3644⟩,⟨(R Z747 u31 31),(R u34 Z1811 34),Z2690,Z3847⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,(R u23 Z1039 23),Z2041,Z2971⟩,⟨⟨Z399,Z4087,Z399,Z399⟩,(R u82 Z1334 82),(R (R u108 Z2271 108) u112 112),Z3445⟩,⟨(R u108 Z609 108),(R u127 (R u95 Z1592 95) 127),Z2488,Z3722⟩,⟨(R u48 Z786 48),Z1874,Z2736,Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2086,Z3016⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1395 32),Z2311,Z3524⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1904 u97 97),Z2781,Z3910⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4013,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,Z1430,(R u48 Z2343 48),Z3603⟩,⟨Z701,Z1769,Z2647,Z3810⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R (R Z2880 u55 55) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3956,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R u48 Z2013 48),Z2947⟩,⟨⟨Z341,(R Z4055 u29 29),Z341,Z341⟩,(R u18 Z1290 18),(R u108 Z2200 108),Z3325⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,(R u32 Z1516 32),(R u63 Z2394 63),Z3670⟩,⟨(R u95 Z753 95),(R u98 Z1829 98),Z2696,Z3858⟩⟩,⟨⟨⟨Z185,Z3976,Z185,Z185⟩,Z1059,Z2053,Z2991⟩,⟨⟨Z403,Z4095,Z403,Z403⟩,Z1349,(R (R u108 Z2275 108) u112 112),Z3463⟩,⟨Z620,(R u32 Z1618 32),Z2513,Z3738⟩,⟨(R u48 Z792 48),Z1882,(R (R Z2750 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2093,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1401 32),(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨Z657,(R u98 Z1739 98),Z2604,Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z2788,Z3914⟩⟩,⟨⟨⟨(R u23 Z308 23),(R Z4034 u29 29),(R u23 Z308 23),(R u23 Z308 23)⟩,Z1235,(R u98 Z2148 98),Z3220⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,(R Z1442 u96 96),Z2361,Z3616⟩,⟨Z705,Z1780,Z2655,Z3826⟩,⟨(R u23 Z922 23),Z1959,Z2898,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3939,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u23 Z936 23),(R Z1982 u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u23 Z316 23),Z4042,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1265,(R u108 (R u98 Z2158 98) 108),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z534,Z4147,Z534,Z534⟩,Z1479,Z2374,Z3632⟩,⟨Z721,Z1792,Z2671,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),Z2021,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z362,(R Z4061 u29 29),Z362,Z362⟩,(R u18 Z1306 18),(R u108 Z2253 108),Z3337⟩,⟨⟨(R Z588 u44 44),Z4163,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1534,(R u63 Z2402 63),Z3689⟩,⟨Z777,(R u98 Z1841 98),Z2719,Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3983,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1075 u87 87),Z2065,Z2998⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),Z2294,Z3491⟩,⟨(R Z643 u29 29),(R u34 (R u1 Z1663 1) 34),Z2541,Z3759⟩,⟨Z805,Z1893,Z2757,Z3899⟩⟩,⟨⟨⟨Z276,Z4006,Z276,Z276⟩,Z1126,Z2103,(R u108 Z3117 108)⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R u32 Z1411 32),(R u48 Z2331 48),Z3561⟩,⟨Z664,Z1751,Z2623,Z3799⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2799,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3945 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z1997,Z2922⟩,⟨⟨(R u23 Z320 23),Z4046,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1277,Z2170,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z543,Z4151,Z543,Z543⟩,Z1490,(R Z2378 u112 112),Z3639⟩,⟨Z726,Z1799,Z2680,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),(R u48 Z2031 48),Z2966⟩,⟨⟨Z387,Z4079,Z387,Z387⟩,(R u82 Z1325 82),(R u108 Z2265 108),Z3385⟩,⟨⟨(R u108 Z604 108),Z4167,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1546,(R (R u48 Z2459 48) u64 64),Z3716⟩,⟨(R u32 Z783 32),Z1866,(R (R Z2726 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3989,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2077,Z3010⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1384 95),(R Z2302 u61 61),Z3505⟩,⟨Z648,(R u34 Z1716 34),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1900 u97 97),Z2776,Z3906⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R Z2114 u97 97),Z3195⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1424,Z2339,Z3578⟩,⟨Z671,Z1765,(R Z2644 u123 123),Z3806⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2805,(R Z3924 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3951,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z331,(R Z4051 u29 29),Z331,Z331⟩,Z1285,(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,(R u32 Z1513 32),(R u63 (R u48 Z2388 48) 63),Z3651⟩,⟨(R Z748 u31 31),(R u98 Z1826 98),Z2691,Z3848⟩⟩,⟨⟨⟨Z172,Z3973,Z172,Z172⟩,(R Z1048 u29 29),Z2043,Z2977⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,Z1337,(R (R u108 Z2272 108) u112 112),Z3452⟩,⟨Z612,(R u127 (R u95 Z1595 95) 127),Z2499,Z3724⟩,⟨(R u48 (R u32 Z787 32) 48),Z1875,Z2745,Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),Z2088,Z3017⟩,⟨⟨(R u65 Z443 65),Z4113,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1398,Z2320,Z3536⟩,⟨Z653,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z2782,Z3911⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4014,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1229 u87 87) u96 96),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,Z1436,(R u48 Z2344 48),Z3613⟩,⟨Z702,Z1777,Z2652,Z3813⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3957,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u48 Z2016 48),Z2948⟩,⟨⟨Z344,(R Z4057 u29 29),Z344,Z344⟩,(R u18 Z1293 18),(R u108 Z2205 108),Z3327⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,Z1520,(R u63 Z2396 63),Z3680⟩,⟨(R u95 Z756 95),(R u108 (R u98 Z1836 98) 108),Z2697,Z3860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3977,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,Z2056,Z2992⟩,⟨⟨Z404,Z4097,Z404,Z404⟩,Z1355,Z2276,Z3464⟩,⟨Z622,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2525,Z3739⟩,⟨(R u48 (R u32 Z793 32) 48),Z1886,(R Z2751 u125 125),Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2096,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1403,(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z658,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2789,Z3915⟩⟩,⟨⟨⟨Z309,Z4036,Z309,Z309⟩,Z1239,(R u98 Z2151 98),Z3222⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,(R u95 Z1474 95),Z2362,Z3617⟩,⟨Z706,Z1782,Z2656,Z3827⟩,⟨(R u23 Z924 23),Z1962,Z2904,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z941,(R Z1983 u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u23 Z317 23),Z4043,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1268,(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z539,Z4148,Z539,Z539⟩,(R u95 Z1484 95),Z2375,Z3633⟩,⟨Z722,(R Z1794 u97 97),Z2673,Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R u48 Z2025 48),(R Z2963 u125 125)⟩,⟨⟨Z382,(R Z4062 u29 29),Z382,Z382⟩,(R u82 Z1316 82),(R u108 Z2257 108),Z3339⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,Z1535,(R u48 Z2450 48),Z3697⟩,⟨Z778,Z1852,(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3984,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z2067,Z3001⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1368 95),(R Z2297 u61 61),Z3493⟩,⟨Z645,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨Z808,Z1894,Z2762,Z3901⟩⟩,⟨⟨⟨Z277,Z4007,Z277,Z277⟩,(R u23 Z1141 23),Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R u32 Z1412 32),(R u48 Z2332 48),Z3572⟩,⟨Z665,Z1754,(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z2801,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R (R Z2005 u111 111) u119 119),Z2932⟩,⟨⟨Z322,Z4047,Z322,Z322⟩,Z1280,Z2185,Z3317⟩,⟨⟨Z544,Z4152,Z544,Z544⟩,(R Z1498 u125 125),(R Z2379 u112 112),Z3641⟩,⟨Z729,(R u34 Z1800 34),Z2681,Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z2034,Z2968⟩,⟨⟨Z389,Z4081,Z389,Z389⟩,(R u82 Z1329 82),(R u108 Z2269 108),Z3427⟩,⟨(R u108 Z606 108),(R Z1547 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3718⟩,⟨(R u48 Z784 48),Z1867,Z2732,Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3991,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1095 18),Z2080,Z3013⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1391 u123 123),Z2307,Z3517⟩,⟨Z650,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨Z830,(R Z1901 u97 97),Z2778,Z3907⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2115 u97 97),Z3196⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,Z1428,(R u48 Z2341 48),Z3579⟩,⟨Z690,Z1766,(R (R Z2645 u119 119) u123 123),Z3808⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z2859,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z333,(R Z4053 u29 29),Z333,Z333⟩,Z1286,(R Z2196 u59 59),Z3323⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,(R u32 Z1514 32),(R u63 (R u48 Z2390 48) 63),Z3661⟩,⟨(R Z749 u31 31),(R u108 (R u98 Z1827 98) 108),Z2692,Z3849⟩⟩,⟨⟨⟨Z175,Z3974,Z175,Z175⟩,Z1057,Z2044,Z2978⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,Z1341,(R u108 Z2273 108),Z3460⟩,⟨Z618,(R u127 (R u95 Z1598 95) 127),Z2511,Z3733⟩,⟨(R u48 Z790 48),Z1880,(R (R Z2747 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2089,Z3071⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1399 32),(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨Z654,(R u98 Z1736 98),Z2594,Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z2783,Z3912⟩⟩,⟨⟨⟨Z300,Z4015,Z300,Z300⟩,(R (R Z1232 u87 87) u96 96),(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,Z1440,(R u48 Z2345 48),Z3614⟩,⟨Z703,Z1778,Z2653,Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,(R (R (R Z2883 u24 24) u55 55) u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z2017,Z2958⟩,⟨⟨(R Z347 u87 87),(R Z4058 u29 29),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u18 Z1297 18),Z2211,Z3328⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,(R Z1525 u29 29),(R u63 Z2398 63),Z3684⟩,⟨(R u95 Z758 95),(R u98 Z1837 98),Z2699,Z3861⟩⟩,⟨⟨⟨Z194,Z3978,Z194,Z194⟩,(R Z1070 u87 87),(R Z2059 u112 112),Z2994⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3465⟩,⟨Z631,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2537 u97 97),Z3745⟩,⟨(R u48 Z795 48),Z1887,(R (R Z2752 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4003,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2097,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4119,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1404,(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨Z659,(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z2793,Z3916⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4038,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1251,(R u98 Z2152 98),Z3223⟩,⟨⟨Z530,Z4144,Z530,Z530⟩,(R u95 Z1475 95),Z2363,Z3618⟩,⟨Z718,Z1789,Z2664,Z3828⟩,⟨Z926,Z1965,(R (R Z2906 u119 119) u128 128),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3942,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R Z1984 u55 55),Z2912⟩,⟨⟨Z318,Z4044,Z318,Z318⟩,Z1271,(R u98 Z2161 98),(R Z3228 u125 125)⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,(R u95 Z1485 95),(R Z2376 u112 112),Z3635⟩,⟨Z723,(R Z1795 u97 97),Z2678,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u48 Z2028 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z383,(R Z4063 u29 29),Z383,Z383⟩,(R u82 Z1319 82),(R u108 Z2258 108),Z3341⟩,⟨⟨(R u108 Z595 108),Z4165,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1536,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3703⟩,⟨(R u32 Z780 32),Z1854,(R (R Z2722 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3985 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z2070,Z3003⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1372 95),(R Z2299 u61 61),Z3495⟩,⟨Z646,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨Z814,Z1898,Z2767,(R Z3902 u29 29)⟩⟩,⟨⟨⟨Z281,Z4008,Z281,Z281⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2109,Z3177⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,(R u32 Z1413 32),(R u48 Z2333 48),Z3575⟩,⟨Z669,Z1763,(R (R Z2642 u119 119) u123 123),Z3801⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z2802,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z964 u87 87),(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z328,Z4048,Z328,Z328⟩,Z1282,(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨⟨Z545,Z4153,Z545,Z545⟩,Z1500,(R Z2381 u112 112),Z3642⟩,⟨Z735,(R u34 Z1802 34),Z2682,Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1027 23),Z2040,Z2969⟩,⟨⟨Z395,Z4083,Z395,Z395⟩,(R u82 Z1332 82),(R (R u108 Z2270 108) u112 112),Z3434⟩,⟨(R u108 Z607 108),(R Z1548 u96 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3719⟩,⟨(R u32 Z785 32),Z1872,Z2733,Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3993,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2083,Z3015⟩,⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,Z2309,Z3521⟩,⟨Z651,(R u34 Z1720 34),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u97 97),Z2779,Z3908⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,Z1224,Z2117,Z3197⟩,⟨⟨Z518,Z4129,Z518,Z518⟩,Z1429,(R u48 Z2342 48),Z3602⟩,⟨Z695,Z1768,(R (R Z2646 u119 119) u123 123),Z3809⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2871,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3955,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),Z2011,Z2946⟩,⟨⟨Z335,(R Z4054 u29 29),Z335,Z335⟩,Z1288,(R u108 Z2198 108),Z3324⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,(R u32 Z1515 32),(R u63 (R u48 Z2392 48) 63),Z3665⟩,⟨(R Z750 u31 31),(R u98 Z1828 98),Z2693,Z3854⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,Z1058,Z2047,Z2990⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,Z1343,(R (R u108 Z2274 108) u112 112),Z3462⟩,⟨Z619,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2512,Z3735⟩,⟨(R u32 Z791 32),Z1881,(R (R Z2748 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3997,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2091,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1400 32),(R Z2324 u111 111),Z3540⟩,⟨Z656,(R u98 Z1737 98),Z2598,Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z2787,Z3913⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4016,(R u23 Z306 23),(R u23 Z306 23)⟩,(R (R Z1233 u87 87) u96 96),(R u108 (R u98 Z2145 98) 108),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,(R Z1441 u96 96),Z2354,Z3615⟩,⟨Z704,Z1779,Z2654,Z3823⟩,⟨Z917,Z1958,(R (R (R Z2884 u24 24) u55 55) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R u48 Z2019 48),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z349 u87 87),(R Z4059 u29 29),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3333⟩,⟨⟨Z559,Z4161,Z559,Z559⟩,Z1532,(R u63 Z2399 63),Z3686⟩,⟨(R u95 Z767 95),(R u108 (R u98 Z1839 98) 108),Z2700,Z3863⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3979,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1071 u87 87),(R Z2063 u112 112),Z2995⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,(R (R Z1364 u31 31) u59 59),Z2283,Z3467⟩,⟨Z633,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R Z2538 u97 97),Z3756⟩,⟨(R u48 (R u32 Z796 32) 48),Z1888,Z2753,Z3897⟩⟩,⟨⟨⟨Z244,Z4004,Z244,Z244⟩,(R u82 Z1120 82),Z2100,(R u108 Z3111 108)⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,(R u32 Z1406 32),Z2329,Z3559⟩,⟨Z660,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨(R u18 Z890 18),(R u34 Z1922 34),Z2794,Z3917⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4039,(R u23 Z314 23),(R u23 Z314 23)⟩,(R Z1256 u29 29),(R u108 (R u98 Z2154 98) 108),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z531,Z4145,Z531,Z531⟩,(R u95 Z1476 95),Z2364,Z3619⟩,⟨Z719,Z1790,Z2665,Z3829⟩,⟨(R u23 Z934 23),Z1971,(R (R Z2907 u119 119) u128 128),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
