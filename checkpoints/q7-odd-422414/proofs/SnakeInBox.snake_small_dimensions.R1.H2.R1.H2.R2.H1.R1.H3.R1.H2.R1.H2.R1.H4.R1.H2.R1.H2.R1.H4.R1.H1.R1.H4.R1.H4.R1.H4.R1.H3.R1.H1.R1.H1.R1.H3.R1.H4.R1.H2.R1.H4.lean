import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2568070 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (lf 11342766217) (lf 1679563) (lf 134706483585203)) (node (node (lf 5301723143) (lf 123158187999296) (lf 5301723143) (lf 5301723143)) (lf 1080969475564863632) (lf 14430150867) (lf 3350935)) (node (lf 100615985504407) (lf 35737953542169) (lf 136904298930389) (lf 3522881)) (node (lf 10671562897) (lf 1499295) (lf 62129454243881) (lf 3506553))) (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 1941709) (lf 139104664576213)) (node (node (lf 10035389090457605750796) (lf 16912449603) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133602945163411) (lf 1745107) (lf 3522841)) (node (lf 10330428896601853558792) (lf 136902151184537) (lf 1843413) (lf 3539279)) (node (lf 1008911880251736216) (lf 696397) (lf 9150666052579048063144) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 53331750412365) (lf 1693419988130136120)) (node (node (lf 5570453523) (lf 136353804124246) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 118211661586583) (lf 3326245)) (node (lf 10537361547) (lf 12550758555) (lf 23623114840) (lf 3539297)) (node (lf 1417385) (lf 127007486189767) (lf 13429788191944442740780) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (lf 4362477585) (lf 123709085573265) (lf 8389566573)) (node (node (lf 30238247673875) (lf 16644874360) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957911) (lf 66526963769429) (lf 3359031)) (node (lf 1302559) (lf 139101174472891) (lf 2007269) (lf 3285391)) (node (lf 127005875314855) (lf 7047094345) (lf 1657386792259289136) (lf 105563585773596)))) (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 1663115) (lf 134156727763122)) (node (node (lf 87420906365063) (lf 131954281152576) (lf 87420906365063) (lf 87420906365063)) (lf 63225610018867) (lf 133604958691475) (lf 3547567)) (node (lf 118209782161559) (lf 66524816023577) (lf 136904298930329) (lf 3227973)) (node (lf 15100797073) (lf 1441187618913452080) (lf 108807456308923179341512744) (lf 3219847))) (node (node (node (lf 11208302727) (lf 13825761358) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 1504246261309063238) (lf 139104933028021)) (node (node (lf 14026940559) (lf 15369617486) (lf 14026940559) (lf 14026940559)) (lf 1482805) (lf 2007253) (lf 3522845)) (node (lf 12416393353) (lf 4094124083) (lf 2072789) (lf 3359063)) (node (lf 417827) (lf 1876169) (lf 15906660555) (lf 9664225296))) (node (node (node (lf 1006739467) (lf 102266795671606) (lf 1006739467) (lf 1006739467)) (lf 3288653839) (lf 53331750412305) (lf 136905641107641)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 972895731106496662) (lf 3309867)) (node (lf 12550660251) (lf 35738222026797) (lf 15101272273) (lf 3309923)) (node (lf 1876141) (lf 127007083520135) (lf 16980484301) (lf 113259898847256))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 132506252353737) (lf 16980549869)) (node (node (lf 30238247673863) (lf 133056342933606) (lf 30238247673863) (lf 30238247673863)) (lf 12282290327) (lf 53332287234073) (lf 3506487)) (node (lf 157232243359766) (lf 139100906021037) (lf 1612345848116068390) (lf 3482023)) (node (lf 1035927981128999074) (lf 14564270279) (lf 132506990739632) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 133051511095326) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 5167996941) (lf 66528306159701)) (node (node (lf 113810124955783) (lf 13825065027) (lf 113810124955783) (lf 113810124955783)) (lf 92487031301390908245950482) (lf 16309182611) (lf 3293449)) (node (lf 100615985488007) (lf 136901614297269) (lf 9150593986187843240088) (lf 3293511)) (node (lf 15100780697) (lf 12953526449) (lf 132506789404873) (lf 3342715))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 114912858300615) (lf 9298262528114529304756)) (node (node (lf 1812111379) (lf 136353267253326) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 48934106587159) (lf 3473695)) (node (lf 17044376608787) (lf 3959840795) (lf 2072733) (lf 3539287)) (node (lf 1466531) (lf 125358554317000) (lf 15839543498) (lf 126453501706256))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 166029477330958) (lf 62128917192721) (lf 1121530463204868280)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 53332287348821) (lf 3440943)) (node (lf 1286173) (lf 68723570860061) (lf 1089997568963535010) (lf 3457383)) (node (lf 3691323431) (lf 127008023044231) (lf 139104396091565) (lf 126454038577176))) (node (node (node (lf 2080514063) (lf 126456320278586) (lf 2080514063) (lf 2080514063)) (lf 106114751766673) (lf 8265082710607389065360) (lf 139104597409980)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813337) (lf 136903762043093) (lf 3391803)) (node (lf 10671579287) (lf 139100905971869) (lf 127558852821190) (lf 3277173)) (node (lf 3825606697) (lf 15638077641) (lf 1990771) (lf 133051376877596)))) (node (node (node (node (lf 1006706695) (lf 12215148598) (lf 1006706695) (lf 1006706695)) (lf 12550774955) (lf 1679563) (lf 112434676543674628493180980)) (node (node (lf 927828394321764486) (lf 15435874371) (lf 927828394321764486) (lf 927828394321764486)) (lf 133603213615283) (lf 7852433491) (lf 3391763)) (node (lf 6715326495144419672198) (lf 136902151184565) (lf 1728667) (lf 3359055)) (node (lf 15100747921) (lf 581699) (lf 136905372803273) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 114363102478478) (lf 66528305946681)) (node (node (lf 3422740499) (lf 15369683030) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 1540279456911376406) (lf 3195173)) (node (lf 32437673615371) (lf 12685107371) (lf 16980222109) (lf 3440993)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 15168258218) (lf 138548129792016))) (node (node (node (lf 11476770955) (lf 126456051843126) (lf 11476770955) (lf 11476770955)) (lf 3288702993) (lf 123709085573321) (lf 1024059)) (node (node (lf 99516071190675) (lf 16108003440) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501828630) (lf 66526963769431) (lf 3162419)) (node (lf 10537361557) (lf 68723839311917) (lf 958565) (lf 3211625)) (node (lf 6912663591) (lf 1035945575865442438) (lf 62129454063665) (lf 138548666662936))) (node (node (node (lf 43432789794827) (lf 138550948364346) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607913) (lf 47834460741651) (lf 3227907)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023607) (lf 123709622509721) (lf 3408193)) (node (lf 10671595673) (lf 1581239) (lf 127008761233574) (lf 3375481)) (node (lf 7046897705) (lf 1663051) (lf 7718330419) (lf 10940039198))))) (node (node (node (node (node (lf 155659) (lf 113260301500446) (lf 155659) (lf 155659)) (lf 15637749927) (lf 1695947) (lf 133605898215603)) (node (node (lf 5301854223) (lf 12885729344) (lf 5301854223) (lf 5301854223)) (lf 1080969475564830864) (lf 133605092925651) (lf 3449251)) (node (lf 118208171548823) (lf 66524816023605) (lf 136903762026649) (lf 3547567)) (node (lf 12953313433) (lf 105565600006302) (lf 66527500755017) (lf 3539321))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 1679501) (lf 139104664576181)) (node (node (lf 10035389090457605750792) (lf 117661569302606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133603213598867) (lf 16443416787) (lf 3162395)) (node (lf 10330573028832560988180) (lf 136901614182553) (lf 1843405) (lf 3162451)) (node (lf 1008911880251736208) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 100065222246416))) (node (node (node (lf 110512261243017) (lf 16644333688) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 62127843434573) (lf 1693419987324829752)) (node (node (lf 82814444134824463330082835) (lf 138552827412566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443154611) (lf 118761685926086) (lf 3162407)) (node (lf 12550643867) (lf 846779546229620890) (lf 23623114832) (lf 3162467)) (node (lf 1482921) (lf 113812943986823) (lf 16980517101) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 7583834161) (lf 132505178595473) (lf 8389566525)) (node (node (lf 17044108140551) (lf 16912449637) (lf 17044108140551) (lf 17044108140551)) (lf 12416639143) (lf 53332287332377) (lf 3408183)) (node (lf 17044242358287) (lf 103916399665309) (lf 1892455) (lf 3375473)) (node (lf 127004935774343) (lf 7047159881) (lf 132507057856721) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 1679437) (lf 1099011914909499570)) (node (node (lf 113809185431687) (lf 133053792796736) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 16309215443) (lf 3383707)) (node (lf 100615985488019) (lf 94298575369917379513745432) (lf 136903761928345) (lf 3293509)) (node (lf 15101075615) (lf 175926223011896) (lf 108807751456828358694338600) (lf 3244411))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 1504246261309063182) (lf 136905641074869)) (node (node (lf 11879456905) (lf 126457662455886) (lf 11879456905) (lf 11879456905)) (lf 3825639475) (lf 1745045) (lf 3359007)) (node (lf 14564139161) (lf 4094124075) (lf 1745053) (lf 3424599)) (node (lf 811043) (lf 1745101) (lf 15906660523) (lf 113259361976336))) (node (node (node (lf 1812045835) (lf 105565330604086) (lf 1812045835) (lf 1812045835)) (lf 2886000655) (lf 62127843434513) (lf 136905574121688)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 118761685827734) (lf 3326251)) (node (lf 12550627475) (lf 35738222026781) (lf 1859683) (lf 3342691)) (node (lf 1876149) (lf 127008023109831) (lf 16980484269) (lf 117657945423896))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 123709085524113) (lf 139104664527037)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 66526963769369) (lf 3522871)) (node (lf 157232243359758) (lf 139100906021021) (lf 1612345298024710182) (lf 3506545)) (node (lf 1035920284480454790) (lf 15638012103) (lf 132506990543024) (lf 15369207836)))) (node (node (node (node (lf 1335443) (lf 136350046027806) (lf 1335443) (lf 1335443)) (lf 3959791659) (lf 7315529805) (lf 68727597867061)) (node (node (lf 711647915559436422) (lf 14362001475) (lf 711647915559436422) (lf 711647915559436422)) (lf 92487031319405306755432466) (lf 1089988771796639890) (lf 3457297)) (node (lf 118208171532423) (lf 101717107875993) (lf 9150593986187843141784) (lf 3162443)) (node (lf 15100780689) (lf 1581241) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 11208417415) (lf 1876131) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 114912858300559) (lf 9298276040562678857908)) (node (node (lf 3422724115) (lf 138552290541646) (lf 3422724115) (lf 3422724115)) (lf 3825639445) (lf 48934106488855) (lf 3490079)) (node (lf 17044376608779) (lf 3959775259) (lf 16980386005) (lf 3293529)) (node (lf 1859747) (lf 1630279) (lf 15839543466) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 166029074677774) (lf 123709085573325) (lf 136904768684216)) (node (node (lf 14161240211) (lf 15435874405) (lf 14161240211) (lf 14161240211)) (lf 31339772796951) (lf 66526426882133) (lf 3457327)) (node (lf 33537051025429) (lf 35738221977629) (lf 827491) (lf 3506535)) (node (lf 6912548903) (lf 963883583378350214) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 43432789811215) (lf 131953878499386) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607917) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 30238650327047) (lf 138554572243056) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 119311441764505) (lf 3522875)) (node (lf 1302683) (lf 139100905906333) (lf 127558852821158) (lf 3309941)) (node (lf 3288670217) (lf 15638143177) (lf 7852679267) (lf 136349911810076)))) (node (node (node (node (lf 1543577607) (lf 12482723875) (lf 1543577607) (lf 1543577607)) (lf 11611234443) (lf 1712333) (lf 139104933028083)) (node (node (lf 927828394254614662) (lf 16107044931) (lf 927828394254614662) (lf 927828394254614662)) (lf 133602810945683) (lf 5973385237) (lf 3162391)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 1663131) (lf 3440975)) (node (lf 15101075609) (lf 614467) (lf 136905372803241) (lf 83572547584016))) (node (node (node (lf 9740205152083120300038) (lf 16107462768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12685025453) (lf 114363102445710) (lf 66527500640313)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 7852171285) (lf 1540278906820018198) (lf 3227941)) (node (lf 10404224881745549475850) (lf 103916399648939) (lf 1135030265628426396) (lf 3473761)) (node (lf 1384611) (lf 98530627489893313900199942) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 7583703085) (lf 132505178595529) (lf 942139)) (node (node (lf 954862087519248530) (lf 16241279077) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 53332287348761) (lf 3277107)) (node (lf 12684861581) (lf 68723839311901) (lf 1876195) (lf 3309929)) (node (lf 6912532487) (lf 1646665) (lf 1657386792527921232) (lf 86871887822876))) (node (node (node (lf 5301723147) (lf 12885450816) (lf 5301723147) (lf 5301723147)) (lf 132503030800529) (lf 63227757748243) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 31339772715033) (lf 136903762043081) (lf 3440961)) (node (lf 10671595665) (lf 1581215) (lf 1908841) (lf 3424633)) (node (lf 7046766601) (lf 1486229663507824650) (lf 7718199347) (lf 100066161770526))))) (node (node (node (node (node (lf 548875) (lf 117658348077086) (lf 548875) (lf 548875)) (lf 12416589993) (lf 13893197963) (lf 134156727894226)) (node (node (lf 87420906365067) (lf 15369502784) (lf 87420906365067) (lf 87420906365067)) (lf 1466419) (lf 16309199059) (lf 3482023)) (node (lf 100615582834823) (lf 35737953443865) (lf 136904298930377) (lf 3178821)) (node (lf 15100797081) (lf 1581121) (lf 66527500754985) (lf 3162491))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 15906480269) (lf 134706483601589)) (node (node (lf 9731956873) (lf 123159127523406) (lf 9731956873) (lf 9731956873)) (lf 6863008549520194945170) (lf 1777877) (lf 3244315)) (node (lf 10330573028832560988168) (lf 7084382990303170461848) (lf 2072801) (lf 3293523)) (node (lf 319523) (lf 1679561) (lf 9150634525732254580904) (lf 102264245534736))) (node (node (node (lf 756688309946753158) (lf 16912449571) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906218125) (lf 53331750412361) (lf 136905641238745)) (node (node (lf 10403094675) (lf 15033213024) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 972895731106496662) (lf 3162411)) (node (lf 10671579283) (lf 1548349) (lf 193520556769360) (lf 3228003)) (node (lf 1876137) (lf 127008023060679) (lf 16175177933) (lf 105563317338136))) (node (node (node (lf 13624500363) (lf 12482797626) (lf 13624500363) (lf 13624500363)) (lf 7583703057) (lf 132506252353741) (lf 8389500989)) (node (node (lf 30238650343447) (lf 16913309820) (lf 30238650343447) (lf 30238650343447)) (lf 12282388631) (lf 66526426865689) (lf 3424567)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 1612345848116297798) (lf 3441009)) (node (lf 127005875298439) (lf 7047028745) (lf 132507057856689) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 5436448843) (lf 133605831098546)) (node (node (lf 113810124972175) (lf 136352327729216) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 14430134419) (lf 3178761)) (node (lf 118208171532435) (lf 94300641405253634983526424) (lf 9150593986187843240136) (lf 3342661)) (node (lf 10537345169) (lf 175926223011888) (lf 108807751488355205353373736) (lf 3277179))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 3288702989) (lf 1504246261309030414) (lf 139104664330421)) (node (node (lf 7674638247921714299016) (lf 131955220676686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 16443416725) (lf 3408159)) (node (lf 7969822186296669536392) (lf 4094124059) (lf 2072781) (lf 3473751)) (node (lf 1368227) (lf 1876173) (lf 15906463915) (lf 117657408552976))) (node (node (node (lf 1812062219) (lf 12214362166) (lf 1812062219) (lf 1812062219)) (lf 166029477363750) (lf 62128917192781) (lf 136905574121656)) (node (node (lf 12013723795) (lf 133055940280416) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 118211594469526) (lf 3359023)) (node (lf 12550627467) (lf 68723839311931) (lf 13060808269526108487714) (lf 3359079)) (node (lf 1026919682631073954) (lf 118211393151111) (lf 15906480301) (lf 123155503644696))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446953) (lf 132505178546321) (lf 16980549821)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 103972048137830297449857048) (lf 3211577)) (node (lf 157232243326990) (lf 139101174472885) (lf 128108608643271) (lf 3539313)) (node (lf 1384489) (lf 13490512009) (lf 132506722107568) (lf 126454307012636)))) (node (node (node (node (lf 89070240874630) (lf 138549069316126) (lf 89070240874630) (lf 89070240874630)) (lf 3959775243) (lf 5436448781) (lf 66528305913909)) (node (node (lf 927820697673220230) (lf 15033172035) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602945179827) (lf 1744981) (lf 3490065)) (node (lf 118209782210711) (lf 136901614297257) (lf 9150593986187708924056) (lf 3244363)) (node (lf 15101075613) (lf 1581233) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 114363102478534) (lf 2039929)) (node (node (lf 5570207763) (lf 123159664394326) (lf 5570207763) (lf 5570207763)) (lf 7852204085) (lf 1540279456911474758) (lf 3522847)) (node (lf 32437673631771) (lf 11584825526706189451290) (lf 16980385997) (lf 3318163)) (node (lf 368681) (lf 47834058006599) (lf 15839346858) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 132505178595533) (lf 1121530463204868280)) (node (node (lf 14161436819) (lf 15436914790) (lf 14161436819) (lf 14161436819)) (lf 31339772698647) (lf 48934106603545) (lf 3506479)) (node (lf 1279055281468424212) (lf 68723839311925) (lf 860261) (lf 3539303)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 9298240007367613317292) (lf 133051108442136))) (node (node (node (lf 5301739535) (lf 133053390143546) (lf 5301739535) (lf 5301739535)) (lf 132503030833297) (lf 1728595) (lf 3187075)) (node (node (lf 47830836371463) (lf 136355683172466) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558569) (lf 123709622509769) (lf 3350935)) (node (lf 1302679) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 3342709)) (node (lf 7046832169) (lf 15638012041) (lf 7852679219) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 12550758539) (lf 15906513101) (lf 136905641320661)) (node (node (lf 1187857) (lf 16241279043) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 7852433429) (lf 3293463)) (node (lf 7896026205551422750854) (lf 106115288604825) (lf 14161633435) (lf 3457359)) (node (lf 15101075601) (lf 680003) (lf 132506789159081) (lf 85771570872336))) (node (node (node (lf 9740205152083657170950) (lf 16241279011) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686285) (lf 113813011087502) (lf 1693419988130267224)) (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 119311441748167) (lf 3260709)) (node (lf 10671595675) (lf 12550824107) (lf 1843297) (lf 3490145)) (node (lf 1417379) (lf 98531217821732469624815622) (lf 68727060930637) (lf 86871619387416))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 4362477609) (lf 114912858284177) (lf 207816020082746)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 66526426882121) (lf 3309875)) (node (lf 1548445) (lf 106115557187765) (lf 1908965) (lf 3342697)) (node (lf 56628540137479) (lf 7047028807) (lf 1657386792527921200) (lf 100066027552796))) (node (node (node (lf 2080497671) (lf 113262583201856) (lf 2080497671) (lf 2080497671)) (lf 132504104607889) (lf 12470512451469814947906) (lf 3293443)) (node (lf 100615582834835) (lf 66524279136297) (lf 119311441666201) (lf 3473729)) (node (lf 12953313437) (lf 1532087) (lf 66528037642343) (lf 3449251)) (node (lf 11879653543) (lf 13893214411) (lf 63228563054643) (lf 102265185058846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155906297886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 13893197963) (lf 134156727894194)) (node (node (lf 113809185431691) (lf 126456722931776) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 14295916691) (lf 3514795)) (node (lf 118207768879239) (lf 66524816023593) (lf 123709622395033) (lf 3195205)) (node (lf 12953313425) (lf 35738222010417) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 9597689991) (lf 13825064995) (lf 9597689991) (lf 9597689991)) (lf 3020251149) (lf 1695823) (lf 139104933028053)) (node (node (lf 11879456911) (lf 13825253454) (lf 11879456911) (lf 11879456911)) (lf 8929043885775664726162) (lf 16443449557) (lf 3391773)) (node (lf 14563877013) (lf 1531963) (lf 1843357) (lf 3342675)) (node (lf 352291) (lf 1745097) (lf 9150666052578913616040) (lf 105562780467216))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 62128917192783) (lf 136905641238713)) (node (node (lf 12013707411) (lf 15369764960) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 118761685926038) (lf 3244331)) (node (lf 10671579275) (lf 35738222026805) (lf 1843409) (lf 3260771)) (node (lf 1482925) (lf 118210990497927) (lf 16175177901) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 113262180548666) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605713) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 47830836387863) (lf 131956831289446) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 66526963769417) (lf 3473719)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 1612345848116297766) (lf 3457393)) (node (lf 819747502366670982) (lf 14027399367) (lf 132506990739664) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 7315497035) (lf 2007157)) (node (node (lf 113810124955787) (lf 138551351017536) (lf 113810124955787) (lf 113810124955787)) (lf 63225610002451) (lf 133605092909203) (lf 3211529)) (node (lf 118209782145171) (lf 101717107974297) (lf 8265118743802991411352) (lf 3211591)) (node (lf 12953297049) (lf 175926222979120) (lf 136905372803303) (lf 3309947))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 1504245711217672206) (lf 9150688575524852891828)) (node (node (lf 1204243) (lf 133054732320846) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 1761367) (lf 3440927)) (node (lf 1269787) (lf 3959840811) (lf 1679517) (lf 3490135)) (node (lf 1400995) (lf 1876181) (lf 15235375275) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 113261912113206) (lf 2885804043) (lf 2885804043)) (lf 166029477363726) (lf 62128917192777) (lf 136905573990584)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 1777753) (lf 3408175)) (node (lf 6862900449933387776138) (lf 33539064438813) (lf 16309346531) (lf 3424615)) (node (lf 1368103) (lf 127007486173319) (lf 139104396091597) (lf 15369175064))) (node (node (node (lf 1140973579) (lf 15369453626) (lf 1140973579) (lf 1140973579)) (lf 62126769446929) (lf 132506252353681) (lf 16980484285)) (node (node (lf 47830836371475) (lf 133057014022256) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558581) (lf 123709622509781) (lf 3359035)) (node (lf 1288046537603203086) (lf 139101174472877) (lf 127008828350631) (lf 3178869)) (node (lf 3825541159) (lf 14564335817) (lf 1085497268139327664) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 10994520700901422022666) (lf 14027432139) (lf 112434528969722038816768052)) (node (node (lf 927828394321764490) (lf 827459) (lf 927828394321764490) (lf 927828394321764490)) (lf 102816485367955) (lf 5973385299) (lf 3522833)) (node (lf 118209782145159) (lf 136901614297241) (lf 1728715) (lf 3342667)) (node (lf 12953264273) (lf 106115557171377) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 936862535504150670) (lf 66528306077785)) (node (node (lf 1812127763) (lf 14362124374) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 1540279456911474710) (lf 3178789)) (node (lf 32437673615379) (lf 12685107379) (lf 16980287645) (lf 3375457)) (node (lf 434221) (lf 56630687948871) (lf 129757540335786) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 15369420854) (lf 5033517067) (lf 5033517067)) (lf 4362477613) (lf 114912858316945) (lf 1024115)) (node (node (lf 7748434236364146507923) (lf 16107044965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 53332287348809) (lf 3522863)) (node (lf 1279055281468424204) (lf 35738221912093) (lf 893029) (lf 3178857)) (node (lf 3691307015) (lf 1035945575462789254) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 2080497675) (lf 136351925076026) (lf 2080497675) (lf 2080497675)) (lf 106114751733905) (lf 63227757764691) (lf 3195139)) (node (node (lf 47832447049751) (lf 138554706460786) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 136904298930391) (lf 3375425)) (node (lf 1302671) (lf 1581243) (lf 127558852591782) (lf 3252619)) (node (lf 3825541129) (lf 8560262142083443769480) (lf 64329148424243) (lf 10603487262)))) (node (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 837764100167843978) (lf 14027432077) (lf 136905641320629)) (node (node (lf 10035244958226898321416) (lf 16643981379) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 133603213631667) (lf 14564368595) (lf 3424537)) (node (lf 1253401) (lf 136902151184553) (lf 14094516378) (lf 3490127)) (node (lf 864778000343957648) (lf 811075) (lf 136904835670185) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 1712209) (lf 1693419988130267192)) (node (node (lf 5570256915) (lf 133055269191766) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 119311441649815) (lf 3309861)) (node (lf 10537361555) (lf 12550824091) (lf 193520556769360) (lf 3514795)) (node (lf 1482915) (lf 118211393167559) (lf 68727060930605) (lf 10939990040))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 7583703081) (lf 132506252353743) (lf 2072701)) (node (node (lf 17044108140563) (lf 16643981413) (lf 17044108140563) (lf 17044108140563)) (lf 12416639155) (lf 66526426882073) (lf 3326259)) (node (lf 12684861589) (lf 106115557187757) (lf 1941733) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 5973352521) (lf 1657386792527724592) (lf 102265050841116))) (node (node (node (lf 43432789794823) (lf 117660629778496) (lf 43432789794823) (lf 43432789794823)) (lf 864788446778294416) (lf 12470512450370236071954) (lf 3326211)) (node (lf 118207768879251) (lf 66524279136281) (lf 136903762043033) (lf 3506497)) (node (lf 15100797085) (lf 1532063) (lf 62129454243913) (lf 3473785)) (node (lf 12416524455) (lf 13893214411) (lf 134706483716307) (lf 105563719991326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eba47dc48b0985 0x155c2e048fd84ca 0x99413187a691ff 0x240e22384289203) (w 0x24161cc839f0ac9 0x241e0d281ab0acd 0x10e2484c3ef0761 0x1782485c43d07ce)) (q (w 0x1c4127490d9202 0x24463cc874c921f 0x1e6435549138dee 0x5a448bc6f7122b) (w 0x246e3be86d09233 0x15f4467491d8e9e 0x1e6437b491f9192 0x232c27587d29243))) (q (q (w 0x174049492391e2 0x249e22b8438924b 0x1d4431f86850efd 0x24a634487008eff) (w 0x1df4357492b871e 0x1a1c37f492d8e9e 0x1dea497c6b3071e 0x24ce37d89318efa)) (q (w 0x24de1c789358c7e 0x1d963bd877d0ec9 0x15c249cc3ef0a29 0x13f41d8493b8a9e) (w 0x24fe3cc86cc927b 0x1dec4a0c77d0e71 0x19044a2c5451287 0x25262be863c928f)))) (q (q (q (w 0x5b44a5c9150e6d 0x1de24a7c545129b 0x1dec32049518f32 0x1e6439b477b8d06) (w 0x25564a5854492a7 0x15944abc9110ef1 0x1bba4acc57d1292 0x11443d846ef8f32)) (q (w 0x11443cf495b91ce 0x1cd435f495d901e 0xe8c4afc1b90e16 0x1904499838e92c3) (w 0x2596342875092c7 0x1b324b3c95502d1 0x24861c786cd9242 0x5b24a8c9510dc1))) (q (q (w 0x80c2d3496980d6 0x25b6016843a92d7 0x10ec4b7c4171211 0x25ce3cc876292e3) (w 0x115e22b845d0761 0x1d7a35ac6890d69 0x6e42e086bb0eee 0x1a5639f86948b83)) (q (w 0x1d8a4bac1d90499 0x98c1c74977927e 0x1b4c3b486b092f3 0x9324bec16912f7) (w 0xd2c3f749219242 0x2606228854492ff 0x10f24c1c1070995 0x15f4486497192e2))))) (q (q (q (q (w 0x151431d85e0921b 0x1bdc39b8763071e 0x6c41518014930b 0x2626230843a930f) (w 0xb5a36cc7870db1 0xb1c319498b85f2 0x97c2c385dc931b 0xf9c1f784ca8b0f)) (q (w 0x26464b9874c931f 0xf9c1ea84550761 0x26564bd816a9327 0x265e195832d04a6) (w 0xa924ccc0e502d9 0x8e4338499b857a 0x1bbc37b499d846a 0x2204292888e8ddf))) (q (q (w 0x26862e185e6933f 0x16d24d1c4030fc9 0x1b4c12849a58b86 0x26a635889a78d0a) (w 0x13fc32949ab82da 0x26be30d8608935b 0x5b24d8c5c30b61 0x192a4d9c38d122e)) (q (w 0x20b400a49b58b32 0x26e639f873c936f 0x26f62a189bb8dfe 0x1da438e49bf871a) (w 0x1c7e39f871e9383 0x1a0c37249c38daa 0x27164a585428d07 0x271e09f81410029)))) (q (q (q (w 0x271a378c7970de1 0x524e3c143103a 0x208400a49c9908e 0x20c641880149043) (w 0x1ffa40ec81d0029 0x11641d849cb8336 0x273e1e58434939b 0xec24e6c5231399)) (q (w 0x24f2299c5350a66 0x26ec1c6453589e6 0x1b4e34286d2927b 0x19c24d3c9a70df9) (w 0x72c2af856106ea 0x20cc00a49d18392 0x1b824e9c3b11067 0x254416d49d58f32))) (q (q (w 0x2766499864093af 0xb6c4edc9d50ded 0x277e34386e893bb 0x1caa4f0c6b305b6) (w 0x279635789e38efa 0x1e6439449e78972 0x1aaa4f4c7790e53 0x1aba355c5e112e6)) (q (w 0x1a243b649eb8d06 0x1c0638089ed8bc2 0x27be35989df05b9 0x1b5a40cc8190029) (w 0x27ce12889f18d12 0x23024fac9e30e35 0x27de43f885105f2 0x217a4fcc52d0761)))))) (q (q (q (q (q (w 0x27ee429885109b2 0x12e44fec7290e6d 0x1e5c3ca49ff8a86 0x1a1e34386b28f2b) (w 0x214c44082f9119d 0x1bb43c486b88d67 0x19ec36d4a018372 0x73233dc6bd0526)) (q (w 0xe8a35ec8b9105a 0x1584338482d8e0a 0x211c0e64a038abe 0x1a04360484791ca) (w 0xacc4af46818372 0x1c6421642b38746 0x257e30d864e8d83 0x28162ad85610c0d))) (q (q (w 0x131a503c93f0e6d 0x23c4104a09891a 0x1a2c3604a0b90fa 0x28362a186c18e6e) (w 0x16ca507c61b0c0d 0x269c1c64a118a9e 0x28560a280149427 0x1cdc50bc7990e31)) (q (w 0x5964f581649433 0x286e476858f11e5 0x1ac250ec61b0c95 0x163c45d4a1f9382) (w 0x25943964a21917a 0x1b9648d86e49447 0xb24255815f01b5 0x10d402f809282bf)))) (q (q (q (w 0x279c0b6491b8876 0x289e3be871a944b 0x1964408829f0ff9 0x1fd2514c8150cae) (w 0x21d2515c34d0696 0x15a2516c7f10696 0x24bc0b64a2f8afa 0xc36500830c9463)) (q (w 0x314255815901b5 0x5664148014818b 0x12ae2ad85610c09 0x7aa414c9930bd9) (w 0x80c2f641eb835a 0xfc42d2499383fa 0x1fb2500c5eb0bd2 0x28ce438880d026a))) (q (q (w 0x28d62ae85610c99 0x28de1f783f30bd9 0x16d251cc6850ecd 0x175251dc2350486) (w 0x10ea51ec55f083a 0x9841c74a3f879e 0x290e23a851e9483 0x25dc2ee4a4587f2)) (q (w 0x29261068a00948f 0x1312525c20504fd 0x12041d84a4d8a6a 0x29461e6843c949f) (w 0x94a529c43f0875 0x1e1c3394a558dca 0x295e0dc80070d6e 0x190252cc57b0c7d))))) (q (q (q (q (w 0x13ac32046118c22 0x29760c187ca94b7 0x297e12786cd0719 0x19ce33a8673000d) (w 0xb6233ac3e707ad 0x190a345c68b0dc2 0x10e24a8c2db12a2 0x14ea33ac43d0cea)) (q (w 0xbe43eb4a618942 0x6b40f44a6385ee 0x299622d83b083d3 0x1902344c6890de5) (w 0x152c2d846f385fe 0x296e17f8a5a94cf 0x1542534c1d90ad5 0x1b9a2a8c1b30ab6))) (q (q (w 0x18c2dc4a6b8d0a 0x100c21e4a6d80c2 0x17402f85b894df 0x29ce17c838e94e3) (w 0x29d622882650bc1 0x16ca53bc57d0c85 0x25cc38c4a798b86 0x1d9c34286fc92e7)) (q (w 0x1ffa53dc38f0d0b 0x14a44fc4a7d85f2 0x2a06523824e94ff 0x2a0e0a5848d0a3d) (w 0xe2c542c9db05b1 0x3940b282d8950f 0xefc53f416585fe 0x1d4653587509513)))) (q (q (q (w 0xb444fb82ff14b9 0x29ae2c885e694bb 0x17b2545c977049d 0x1e1c3914a8d84aa) (w 0x2a3e2bd85648e47 0x2732389c7870e25 0x100c28f4a918a42 0xfb41f5820e9527)) (q (w 0x98c13087b2841f 0x2a5e17f888c952b 0x13d454cc3bf0995 0x2a76245851e9537) (w 0x94254fc77d0e9d 0xf2c21e4a47948e 0x2a8e29183b09543 0x18fa1a8c3510fc1))) (q (q (w 0x12941d849d793ae 0x106c4c784c7154b 0x2aa61df8434954f 0x282e43e80911415) (w 0x1692555c3fd0761 0x16962f385eb0412 0x13be27784f50761 0xec227ac3cd0999)) (q (w 0xfa41d84aad8a0a 0x194c1638630955f 0x14845514ab18c96 0xa0c0e082809547) (w 0x15a43a882da8503 0x193c10685a28507 0x102428f4ab38c96 0x2a2e54585de956b))))))) (q (q (q (q (q (q (w 0x1b5a55bc45f0869 0x1efc00a46d793da 0x27b634182d88f7f 0x2ae6143828b14ad) (w 0x2aee33682cb0c65 0xec20ddc1bb0029 0x152c3034abd88d2 0x2b060ec87d0957f)) (q (w 0x1daa49ec93d0a81 0x122c263476b8e7e 0x260e29a89829587 0x2b1624284a90c09) (w 0x1502563c4030869 0x8343274ac989b6 0xfa42634acb8c96 0x1c43d14acd899a))) (q (q (w 0x19ee33d81b8959f 0x23ba568c2af0bea 0x12da569c65b0916 0x150256ac16913ca) (w 0x106428f4ad79296 0x2b6e073816895b3 0x15da2b7c56f0aa1 0x181256ec3f107ce)) (q (w 0x27ac0b64adf8a9e 0xd6c1c54ae185b2 0x27664ec838a95c7 0x111c2158a190a7d) (w 0x2b9e2c785ec95cb 0x190c12a857b0bd9 0x2ab2574c309071e 0x119455e45018a02)))) (q (q (q (w 0x25564aa816a88cb 0x190a556c13502d1 0x25162be84eb128a 0x2b6c07384db13cd) (w 0x2bae1e584cc957b 0x2bb6031805b0871 0x1cf2577c5c90b61 0xa7c303476b8ed6)) (q (w 0x15fc22785da95e3 0x2bce20485b88aff 0x2bd62a28a190851 0xb624efc9df0e5d) (w 0x2be60b48af793d6 0x1cae39589410a81 0x250625b89e502d9 0x5a257dc4470bb5))) (q (q (w 0x2bf607b89e793ce 0x151257fc5930ae5 0x7f40f54b01888a 0x15043b585da9607) (w 0xe8a583c447160b 0x4bc0b4470d8e1a 0x17540f18afe9613 0x254c3704aff839a)) (q (w 0x2c2e07b816c8dc3 0x1cba586c0eb13fd 0x8744c3472f8e7e 0x1d044948ae2961f) (w 0x2bd62238af49623 0x131a375c7030dd5 0x10d2589c4c3006a 0xc421a4b15887e))))) (q (q (q (q (w 0xb421e4b178872 0x150258cc4f5079a 0x117c58b4b119622 0x2c4c1ea84c29637) (w 0x2c7e2238542963b 0x2c8621a8b1707ad 0x1502591c94b02d5 0x111c2ef4b25899e)) (q (w 0x2ca62288542964f 0x1d9c3b4873b0a85 0x2cae07b81688ecf 0xe8c3a187870e09) (w 0x2cb624283b08e0b 0x12da597c57d0ac9 0x194a598c73913c6 0x2cce2cb857303fe))) (q (q (w 0x15ca59ac2df0c0d 0x2ce62cb8b3783c2 0x2cee30f82950c0d 0x1502384c7090745) (w 0xdc1e94b3d8e6e 0x2d062b88b3f8ae6 0x25ae2b8896b0af1 0x16d25a1c58f0c95)) (q (w 0x2d1e1088b4587f2 0x18225a4c3ff1641 0x15925a5c61f052a 0x1c2c1d14b4d8a96) (w 0x183416186328e17 0xc241c54b4f8c0a 0x14fc4a1863c96a3 0x2d5650c854296a7)))) (q (q (q (w 0x11240398b578856 0x5aa5adc3f916b3 0x1c7638e87690d62 0x15125aec073085a) (w 0x1c6448146c18d82 0x140c32747198f32 0x2d7e0a6851e8f33 0xb625b0c0e713fd)) (q (w 0x289c3a74b6381ee 0x1d364a9874c8e9f 0x1cfc3c086611291 0x1986582853f0e7a) (w 0xec239ec3b71205 0xf2c261473f8802 0x289e2c785e692a7 0xe3a582c3b30859))) (q (q (w 0x6b40f34b6585ee 0x18be2b0862e83cf 0xa9a318c5610c61 0x6bc10f42a78362) (w 0xa960d882a4843f 0x18ca4c6c5611319 0x15742d046338ac2 0x168e2ae85a28b43)) (q (w 0x17522d3c55d0b4d 0x6c44cd45d58abe 0x2aee2548aba9337 0x18622c4c5550b11) (w 0xe641de46198ab2 0xfee1cd83fa877b 0x162a10bc1a7042d 0x15542c6458b8aaa)))))) (q (q (q (q (q (w 0x185e2ac86168b1b 0xa42149c1a90525 0xe7423f42918352 0x11f61ce847c88ff) (w 0xeea0efc1a503bd 0x6ac2a643bb8732 0x297652e88c08a9b 0x2b4250ac8431429)) (q (w 0x136c58645598ab2 0x2bfe0068afe95a3 0x1a33ec67d000d 0x19dc003467f8cfe) (w 0x1e33c80068cef 0x6e2061c6990185 0x1ae40dc46798d6e 0x1ade35d81b88d33))) (q (q (w 0xe8a0dcc6bf0371 0x1e2c32e43a38e0e 0x1aee3c6865c8d73 0x197235fc78f0cb9) (w 0x1e1432e47078f22 0x1a9e3cb86a68cbb 0x1a7a061c7970185 0x1da4349469f8efa)) (q (w 0x1a5e38186968d27 0x1aa2350c7030d41 0x1e1c3a146a98e06 0x1a6e3c3869a8e07) (w 0x1b0a351c7870d45 0x1e1c36246c38f0e 0x19763c3865c8d8b 0x1a6233bc7890ced)))) (q (q (q (w 0x1e241d146998f12 0x1d0e3bb87448747 0x1ada003c777000d 0x1ddc38446b78eee) (w 0x1d163b087468e13 0x1a72348c7350d21 0x1cd4388469d8e6a 0x1c9639a87248e23)) (q (w 0x19f2399c7350e65 0x1cd4385467d8e6a 0x1b2e37a86ca8e17 0x19fa36fc6f50dbd) (w 0x6b400a467f8dea 0x6fe0df8014835b 0x520d9c1b30029 0x6c400a41af835e))) (q (q (w 0x6f60de80148363 0x5237ac8250029 0x20dc00a47358ff2 0x1d8641f80148e8f) (w 0x523b4c83b0029 0x1e8400a47779086 0x3600681cc802b 0x732008c0110399)) (q (w 0xe7c2a640138026 0x158455d41cd8aa6 0x15660d485588a9b 0x15923bec55f15fd) (w 0x79415247859446 0xb86170899a8f0f 0x1e26008800d0361 0x17aa3c5c34b0715))))) (q (q (q (q (w 0x16144b0478d8842 0x1a142ef45838b06 0x1e3e33e86dc8b0b 0x1e4632089e9096d) (w 0x10ba3cbc6eb05b1 0x128c30647a193ea 0x1c7421747f98c0e 0x20de1ac8680904b)) (q (w 0x1d2a41dca390bbd 0x24cc321483f8cfe 0x9542bd8843871e 0x10aa499c5eb0bce) (w 0x1cc225871d8e3a 0x288e1428abe93d3 0x133255dc3950bd9 0x3ac3c84abf87a2))) (q (q (w 0x2bfe48b838a8f23 0x16e4586c2390ba9 0x132a5b4c5b116cf 0x3ac25b4b6b81ba) (w 0x1e4617f879096db 0x16223adc70b0eb5 0x18fa3acc6990eb2 0x1a0c49882d90bea)) (q (w 0x2dc61d98a6e96df 0x17de16c85f70c81 0x245449886f715d1 0x16f44b04b738d5e) (w 0x100c5b445bd8b7e 0x1c06380838e8b7f 0x13324b0c3b70ac9 0x26e42a24b698062)))) (q (q (q (w 0x27f425a4b758dfe 0x2de608184c696ef 0x14e629b85390761 0xf145bdc5910ae1) (w 0x2dfe1e2857096fb 0x179a5c0c54f16f9 0x17a25c1c3eb07ce 0x4b25c2c5eb07e2)) (q (w 0x9f42f642cd859a 0x2e262a78b4e970f 0x18625c5c54f0b61 0x18125c6c643056a) (w 0x18f25c7c6210906 0x188c3034b8d971a 0x14400e867e9723 0x1c9c5c9c42d0852))) (q (q (w 0x12d425c80bb08fe 0x2e561d9893a8177 0x17145cbc4010b61 0x10a402883fa9733) (w 0x111c2a24b9b885a 0x2afe08b8abe973b 0x12d25cfc6810eb9 0x1502395c4750e56)) (q (w 0x2e8e1c58ba19376 0x2b0a5d2c1411539 0x53455a4ba78212 0x2e6c5c98716956b) (w 0x2eae1fc842a9753 0x15ca5d6c6630715 0x5a25d7c57907d6 0x15025d8c0dd0d6a)))))))) (q (q (q (q (q (q (q (w 0xd2c49e4b319662 0x2ed621f89329767 0xecc5dbc0dd0999 0x2eee1e884ca9773) (w 0x5a25decb830985 0xfcc4d04bbf938a 0x170c5de8bc187de 0x2f0e17f8944977b)) (q (w 0x181a5e2c4091539 0x12d25e3c6230532 0x8642ea4bc9876e 0xec25e5c5b90b62) (w 0x2c325e6c52f0a56 0x2c362d885b90842 0x20b25e7c1131775 0x79a5e8cb9b0e26))) (q (q (w 0x2f4e2b98571006e 0x2f4a5eac49f12dd 0x15cc599865305c6 0x2f662e285b097af) (w 0xec25edc5990761 0x15c25eec4fb09e2 0x16545bf4bdf8b2a 0x2f8608b8bba96ff)) (q (w 0x2f8e2b883e91681 0x140e28585030761 0x2d0c5f2c4a91561 0x106c4844be78b1e) (w 0x16645584909894a 0x17142f34be9874e 0x2fb62e483b097d7 0xe2a5f7c3210ca5)))) (q (q (q (w 0xd341c64bf1869a 0x18a4188864c869b 0x2bbe2008aee97e7 0x1c5a5fac3390b65) (w 0x148c2804bf78cfe 0x2fee165863097f3 0x165c5fec3150ca5 0x17a4102865297ff)) (q (w 0x18c2600c5c30b36 0x2682601c5a30386 0x10fc2f64c0588ca 0x30265998bd2980f) (w 0x5a2605c4910c19 0x106c1d84c0d81ca 0x187c14c8608981f 0x304e2968bdc9823))) (q (q (w 0x73260ac3550715 0x2fdc1fd47058e0a 0x14400e83a108f2 0x240c21680bb096a) (w 0x27fc39b8a170e52 0x194a5fbc4470a7e 0x17443384c1785da 0x2dfe2a78b7e9833)) (q (w 0x19e25ebc54f17ad 0x30760e68c1b8e06 0x2c8260fc5c50761 0x29fa610c43507d2) (w 0x8e410f4c238a16 0xf344b684ca984b 0xe9c3138ab292db 0x2f965f2864a984f))))) (q (q (q (q (w 0x79a5b6c4db16d9 0x1dac2ef42e385c6 0x30ae02e84389853 0x1432616c4070b72) (w 0x10d2617cbc1094a 0xffc5ec4c318782 0x250e4a1854097b3 0x9a6134826d0d01)) (q (w 0x1812619c4890761 0x10645524c358916 0x30e62038438986f 0x30ee247810f098d) (w 0x147a61ec61d0c09 0x249a61fc4910296 0x2a2447d492787fe 0x31061ff84349513))) (q (q (w 0x2aa2532c45514c9 0x163c5eb4aa988b6 0x2d261d28b489887 0x2a92622c4850c09) (w 0x24ac3a04c479782 0x312610285ec9257 0xa92625c4031641 0x13642a24c4d857e)) (q (w 0x294e1d98a52989f 0xf2c26580cf12a5 0x314e203821e98a3 0x25ae2b883f312d5) (w 0x31562cb83230ca5 0xec25efc3c117bd 0xae431f4c57883a 0x316e3b585e098b3)))) (q (q (q (w 0x10ea4c0c4511302 0x15f42f043c38786 0xefc24784c298bb 0x122c1df84c298bf) (w 0x318e314864e98c3 0x194a632c9090c95 0x3945704c678726 0x31ae311867098d3)) (q (w 0x194a636cbeb0761 0x129c3184c6f863e 0x31ce62d854498e3 0x181a63ac1cd0ac9) (w 0x33c0d64c778a9e 0xf342654c798066 0x19e4362821698f7 0x105424d82b298fb))) (q (q (w 0x55c0aa81f1045a 0x100c248851e845b 0x10561ad893c8567 0x217a24dc1850f81) (w 0x1d042a14c7f8612 0x320e1a5838c9903 0x25c2642c54f0b71 0x13d41e684cb093e)) (q (w 0x322632c8848990f 0x10e2645c35b0719 0x118c21c4c8d8806 0x13ac1848ba2991f) (w 0x324e366824e9923 0x325609b81390cfd 0x19e260ac3031829 0x6e264bc25704ba)))))) (q (q (q (q (q (w 0x206264cc25704ba 0x326e42b80130022 0x326a64ec3070d01 0x127c3024c9b801a) (w 0x58c4ff4c9f894e 0x328e2a885b89943 0x2892652c54f193d 0xe9c2894a2581ce)) (q (w 0x215c64d45118a22 0x98c2be88428a27 0x190c4ab85689087 0x19862be866092af) (w 0x326e04580871031 0x2d9e5c5854f16cd 0x2f8c653c3f30761 0x302a654c54f194a))) (q (q (w 0x181a655c819130e 0x2062656c2990c3e 0xec2657c0cb15da 0x196430c4cb18782) (w 0xabc36e87730526 0x10a420785da8ee7 0x1d8c3a9871f0886 0x13fc3e6440f9222)) (q (w 0x10ea659c2f70d66 0x2aca65ac3cd0116 0x10d2558cab11806 0xb0c1534c0388b6) (w 0x130c63c84ca996f 0x15ec0e789509973 0x94265dc5710af2 0x2b6455246d78dae)))) (q (q (q (w 0x27764ee838e997b 0x303a65fc0cd0361 0xf9c607c51f0942 0x181416182a49983) (w 0x2f542654cc38c1a 0xfa41ea4bd58876 0x331e26684c7198b 0x122c3064cc9891a)) (q (w 0x1814161860c9997 0x89452b42c38916 0xb0c152860c999b 0xbdc4ee4ccf8916) (w 0x15e410181e693bb 0x32cc4294cd18ae2 0x334e23187ae9967 0x30962dc8c250b61))) (q (q (w 0x33562638acd1979 0x335e3e5810d0f7d 0x1f9a66cc3cb0af1 0x330421c4cdb8a62) (w 0xf141d84cc1887a 0x337e1e58cd099bb 0x295a670c4030b71 0x1e92671c1db03a6)) (q (w 0x16ec2da4ce584ca 0x33a651a88e099cf 0x11ca675c6c50cf1 0xa3416b44738836) (w 0x2d961318b64851b 0xf2c5508bd515d5 0x1b36366824c97ab 0x33b61f983eb0995))))) (q (q (q (q (w 0x33be37b89d505ad 0x33125fdc66d17f5 0x331626684c70062 0x33c620084210b6d) (w 0x15e2121c2430ba9 0x32f2679c02f0062 0x33d626684c7078a 0x132a67bc57b0bb9)) (q (w 0x133c2654cf9878a 0x339e1088ce699f7 0x2d7c67ec4a10925 0x84c10a8a5696bf) (w 0x340626f894899ff 0x15ca681c1d91191 0x129c3264d058b1e 0x15cc5e98c0903fe))) (q (q (w 0x34260488a3e9a0f 0x192a60fca37183d 0xfac1eb4a8f951e 0xf5e1f483d69a17) (w 0x179a686c60f13b1 0x172c3c44d0f8b32 0xaf42ae833d0b66 0x193c565864b1336)) (q (w 0xcf428b85b89a23 0x344e30d86050c0e 0x266c0e58ca70c99 0x34446898ca7854a) (w 0x186c303860501aa 0x16dc19d82a49a23 0x17243388419057e 0x172c1b48670857f)))) (q (q (q (w 0x266c15e855d0f12 0xcee3278acb0c96 0xafc19d8c9f1a21 0x186c303860501aa) (w 0x8142f685d4857f 0xfcc32683250382 0x157c28183b112de 0x32b41bb85b30b72)) (q (w 0x35415f8ca7067a 0xcee64f86070c0a 0x25be439865911e5 0x2d72653c6591165) (w 0x19644474b5d8896 0x334425e83d29a23 0x2e5a689c009185a 0x2a0219dc33b0842))) (q (q (w 0x20c3cf4a8184c6 0x1c43d54b9780ea 0x10b268acb971006 0x112c2f04d17876e) (w 0x340e68188529a33 0x12da68dc3b71449 0x7644ee4d1d81ee 0x4d43f24d1f84c6)) (q (w 0x1fba690c8671006 0x348e439880f026a 0x3496435865911a1 0x2b82693c5c70b65) (w 0x145c3024d2981ee 0x1e244cd82190b72 0x1574565864f057a 0x181406a833b0c96))))))) (q (q (q (q (q (q (w 0x111c215433b8c0e 0x34b6131887c9a57 0x34be2ed85dd088e 0x1ffa698c0651619) (w 0x1d82699c87d0106 0x34d646e8011001a 0x21bc008800d1039 0x4439a4d378026)) (q (w 0x202c009880b001a 0x18be254862e9a73 0x4c4104d3b8ce2 0x34f6442800d0022) (w 0x190269fc4490a85 0x2ebc1e949439286 0x350e2a785789a83 0x351644383b710fd))) (q (q (w 0x34ea6a3c54f0ae5 0x159a6a4c3690b96 0x172c2d94d4b9222 0x112422888ac9a9b) (w 0x354623285ec9a9f 0x18226a9c4511289 0x10aa324c4c70c92 0x170c2f44d55942e)) (q (w 0x35662478cc69aaf 0x13ba6adca17085d 0x186c3384d5d8a46 0x35861db884e9abf) (w 0x358e2638b130231 0x34e26b2ccef0711 0x8643fe4d678472 0xeac2384d698cb2)))) (q (q (q (w 0x21c04587349ad7 0x35be2be85dc9adb 0xf9c4c94d7184c6 0x35ce2ce85730ae2) (w 0x35d613a827b1a71 0x35de25a89f50851 0x17a26bcc7f90761 0x2d142154d7b8b1e)) (q (w 0x34542a18737142e 0x10fc2e88b850466 0x116c4018469100e 0x196c4084d7d88da) (w 0x202c6be8a7e9aff 0x119c29483b09afb 0x18a41b286709b03 0x36162cc8a7e9b07))) (q (q (w 0x31926c3c80b0bda 0x15022f1c80b0bc6 0xbb418c87ff1256 0x18a4325864d099e) (w 0x14cc282864a9257 0x9542f2892b100e 0x18a46c185e31b0e 0x24244d045e39016)) (q (w 0x166c4058c011257 0x35fa2f1c5e31a72 0x2b2c2f187fd0c36 0x361e314864a8bc7) (w 0x36262cc880b14fd 0x361a6c5c5c30ce1 0x178e2f18d391b12 0x36242f1880b1255))))) (q (q (q (q (w 0x361e23683b08bc7 0x2cd62a78b350675 0x24ea6c4c6590ff9 0x30926c6c3f307d2) (w 0x363e0f082a5001e 0x183430f8b0f1a72 0x1cd26c8c54f0c0a 0x1cd2698c0d51a62)) (q (w 0x34e40f084911a26 0x364469886070c3e 0x173420e854f19e2 0xec41ff8b8b0b92) (w 0x181a689c80b194a 0x15ca698c6051a62 0x172469886451a26 0xec45ec83ff1716))) (q (q (w 0xf3c2a7880b194a 0x2ccc69c4d138782 0x364e2a7861f1a63 0x2e2c2a7841d1859) (w 0x2ce469c4d95880e 0x36545b382bf052a 0x2d0c06a8735080e 0x153c6898d930c0e)) (q (w 0xffc6194d13879e 0x8e410d8b8b0e6a 0xf041e7880b1a26 0xec424487349867) (w 0x30cc2dc8cf1080e 0xf041e7854f1016 0x34e42cb85728913 0xffc5c585cd1b22)))) (q (q (q (w 0x187430f83b119e2 0x153c40584890c0a 0x1cd2244c3c1079e 0x17245a78491185a) (w 0xeac1ff8b8b083a 0x15ca616c54f1016 0x2c3c69c85931b1e 0x2e2c2dc8b670472)) (q (w 0x2b141d84c338a9e 0xf042448c2d1a27 0x12262a7880b079e 0x87a616ccf507a5) (w 0xfac6164d8f80ca 0x3346c781c117a6 0x2c06a82a101a2 0x364e244854f1016))) (q (q (w 0x18943108a290549 0x10041d884850c0a 0x202c6c987350792 0x344a514c0650a9e) (w 0xf242a7880b0802 0x28a60328a29130e 0x344e1e8848f0e69 0x1cfc1e484910e69)) (q (w 0x194514860d0ff2 0x1cd2514c54f1016 0x9426c9c4910812 0x19a45a74d959386) (w 0xf246c98d978c0a 0x28a42d9880b074e 0x3346164d998a9e 0x169a616c00b01a2)))))) (q (q (q (q (q (w 0x1df45a081c11a4e 0x1884616873507a2 0x102424286050c4a 0xec43fc85b30912) (w 0x202c5148cf11b32 0x18946194a298a9e 0x1fe42418b8f0c0a 0x2d3a616c54f0756)) (q (w 0xf446898c2d17da 0x28a45c5854f1016 0x1894310877c97db 0x30b61d584850c0a) (w 0x1c5426984dd0e11 0x285c3948b9b096a 0x1e7c22585db0ec6 0x2d3c1048475015a))) (q (q (w 0x10742e4880f0b4e 0xec42058b99084a 0x15ec679802b185a 0x202c4028b4107a6) (w 0x200c1d988091002 0x8e42dd88130912 0x153c51485b91716 0x2a740308bec8bb7)) (q (w 0x153c51485b90bb6 0x345412a80ac8bb7 0x203a384c253049a 0x2e5c216844b0bda) (w 0x20525cdc0ad0f3e 0x181c3118bed8cb2 0x7f469c8bd3052a 0x1c2436a871f1736)))) (q (q (q (w 0x29c410e80590ffa 0x2e2c11c88030766 0xf9c51485b90422 0x73c24483ed07d6) (w 0x30b62a785db175e 0x1e42619c4911b2d 0x30cc39a479189be 0x176c1d383c9185a)) (q (w 0x153c4058a291716 0x16e411c8d308bb7 0xfa41e48d931716 0x28a62ed861f0a9e) (w 0x33c45c585971acd 0x28a41d8873f1682 0x12242a7880b1a26 0x28a62ed861f0c3a))) (q (q (w 0x165c2b980371b21 0x153c5c582391a72 0xec467884010bb6 0x176c30f861d1016) (w 0x261c6c440378a9e 0x28a430680370792 0x362201bc8150a9e 0x1cfa514c54f195a)) (q (w 0xb7c3278c25194a 0x181430380d5054a 0xa7c19d473f8a9e 0x1cd41e48a290e7e) (w 0xdc302860701aa 0x176c2a7880b102a 0x172c4ce8a10806f 0x181c14a8b391a72))))) (q (q (q (q (w 0x1cfe2a7861b057e 0x1cfc01b821b15e5 0x2ce469c854f0bb6 0x28a62a785db052a) (w 0xec41f485951811 0x187c1528b0f19e2 0x242a7880b0c3a 0x176c39f8037001e)) (q (w 0x153c514833b1452 0x270c3844a298bb6 0x28f40fe82011736 0x84411c80591a72) (w 0x16e202cc1cf1006 0x1cfc01b80091b26 0x153c514860d0bb6 0x12241d980588403))) (q (q (w 0x15cc0328b8b14e2 0x80410d8d390b2e 0x181c30f873f006e 0x1662a785db1452) (w 0x17141d88a371665 0x165c2b981fd00b2 0x19410d8b8b1a72 0x181c3fc861f0402)) (q (w 0x176c39f80371452 0xec201bc54f1016 0x2d9a02cc5c50b22 0x188c02c85a7074a) (w 0x181c3fc861f0403 0x2e2c6688d39052a 0x202c00480650436 0x24ec2a785790406)))) (q (q (q (w 0x32b410f4489806e 0x181c14c821e8bb7 0x1c2431282008e13 0x8e42d68d390bb6) (w 0x153c2bc82031016 0x80624480371276 0x932312c37d043d 0x2e414986d9192e)) (q (w 0x27c437582db05ae 0x1ffc17c863f0f06 0xc9c40487f706ee 0x24ec2bd85f1043e) (w 0x183c1548211039e 0x1c2431287fb1026 0x15e424481c70bb6 0x201a2edc54f006e))) (q (q (w 0x1e1c39a46259396 0x176c6b48d388e13 0x24ec2a785790406 0xa846684787806e) (w 0x1c262bc87090016 0x34e410c84891816 0x153c2bc82030bb6 0x17aa4e5c0371276)) (q (w 0x18943de4a299afa 0x178417f82f908a2 0x24fc49887630c7e 0x1e7c132824d0da2) (w 0x33cc0f280ad0ff6 0x272c1f883f50e6a 0x204c514880f0b4e 0x183c3c388150c36))))))))) (q (q (q (q (q (q (q (q (w 0x8dc10c87090c0e 0x8042ed8d390466 0x73c2bd82110912 0x24ec2a785790406) (w 0x1dd430c41e5806e 0x18fc12d868109ca 0x1de42ee85870c86 0xb5c37389d51472)) (q (w 0xcc09687bd05fe 0x73c40487f719a2 0xaf416087fb0af2 0x188c3038285052a) (w 0x25ac69c83f50552 0x172c409880f0b4e 0x202c32f873f0b86 0x15e4101857b0be2))) (q (q (w 0x16cc2dd80371276 0x291a100c54f03ca 0x2b43cf8d1504ca 0x15ec3848a71080e) (w 0xdc2bc81cf1276 0x7942d985bb0b72 0xbf467544898a9e 0xb5c027821705e6)) (q (w 0x27c4375824d04a2 0x1e7c13285dd0eda 0x1fec6688cf3015a 0xa142448327053e) (w 0xfc41fa86330c0e 0x1fdc40985a7074e 0x80c0e7857b1012 0x16ec01b893b0af2)))) (q (q (q (w 0x8fc11081c7101e 0x80467885d5048a 0x8062a781e50b66 0x16541d8861d1889) (w 0x79467880371276 0x806100880b0a9e 0x202c1008ac500b1 0x7942d980371276)) (q (w 0xba426540378a9e 0x7965f687fc80b3 0x80643b84df0f85 0x91642f84df0f81) (w 0xa7e26c84df0f99 0xa7c3eb84db119d 0x22d427587ca853f 0x228a14fc29f1182))) (q (q (w 0x2c72174c7c909b6 0x2332244c4c307d6 0x2232272c7d509b6 0x2d1c215458789b2) (w 0x200c68a8449049e 0xdc40845db8f3e 0x130c1f586528c4b 0x1cfe35a816c8e13)) (q (w 0xebc2ae850f0c95 0x1ff23c3c3a90ac2 0x213a4e5c37d0702 0x144a514c85b088e) (w 0x213a138c27104ee 0xd2c4df42778106 0xe941d5850e937f 0x2d1e2548bfa948f))))) (q (q (q (q (w 0x1e225cdc08d1ad9 0x17d43b947898026 0x2fee22d8d0e8ee7 0x32ca5f4c3a917d1) (w 0x71c6a44c2d870a 0x1c2627d87089867 0x309a5a7c4ab169d 0x136c5b04c27875e)) (q (w 0x155e2ab85bc96c3 0x160a2dec1a519c5 0x2404c45838aaa 0x21bc69b4097812e) (w 0x1fe431986068133 0x2da60168b689967 0x338e004800b029d 0x2cfa689c1990f85))) (q (q (w 0x330259fc93b0a9e 0x11243dc4d318806 0xedc2b44d379166 0x15742af85e89a93) (w 0x22cc1db88ec9acf 0x15cc5d785a69ad3 0xedc223842c8b4f 0x23b42be88f89adb)) (q (w 0x36266c785b09afb 0x8cc10f4d8f8b66 0x36465088b8b00ca 0x162a6c9c3970ce1) (w 0x112c452458b973e 0x15f44094b9f8f5e 0x33c42ea4d97901a 0x35042bc4d998b66)))) (q (q (q (w 0x2420386749a83 0x367606581189b37 0x6ca317c62f1831 0x156c00680110026) (w 0x368600981ac9b3f 0x22ba251c4a30c61 0x21426d1c7b50896 0x12a45584245848a)) (q (w 0x36962be863e9563 0x19fa6d3c48b1625 0x2a926d4c1330262 0x2a9626384cd07d2) (w 0x12ea6d5cb9d100d 0xfbc3294dad876e 0x9943cf4daf87e2 0x36ce1fc851e9b63))) (q (q (w 0x2ea6dac3b71005 0x195c31240bb876e 0x137c07589509b6f 0xc546cf495185fe) (w 0x341c5574db98622 0x2a72557c58f1812 0x335a604c06100ca 0x1efa66bc4af0226)) (q (w 0x6ba085c10b0222 0x562088c013001a 0x22a40098011001a 0x22ac0ec884e9a0f) (w 0x194c48485ec9b77 0x71413c859b1b7b 0x18d46748dbc9b7f 0x36f631a8ce91b0a)))))) (q (q (q (q (q (w 0x370633885e50c99 0x36f248ec91d04a1 0x163c5e94dc19b82 0x37160d78a789b87) (w 0x367c0098011001a 0x36fc6e085610c52 0x2626decdbd04e6 0x34d41b08dbf8cb6)) (q (w 0x4c6cf8789141e 0xdb41b7863519d2 0x186c3264dbd9b7a 0x1d6e3ad858c9b83) (w 0x36f413c859b1aad 0x1d8432d881c9b7b 0xc7c6cf8dc49b8f 0x29e26e2cdbd0632))) (q (q (w 0xc7c6cf8327043e 0x19c26e4cdbd0632 0x3724437836186c2 0xc646e2800d0ac2) (w 0x37162e18dbd063e 0x15842ae8d931aad 0xc7c2e18dc50022 0x355a6c9cdbd0632)) (q (w 0x364c009855d072e 0x19c46de8319063e 0x170c6c980130ac2 0xe5e6de831f0632) (w 0x36f42f486471831 0x170c1cb836f04e6 0x364e03a88ae872f 0x21c46dec65b11d1)))) (q (q (q (w 0x212432d885c9b8b 0x3dc07287ca9b93 0xa0e0ec82829b97 0x1f0c3fe80e710d1) (w 0x1f0407388509b9b 0x281c1274dcf9b96 0x4c0068746940f 0x1f0a6e8c8d50022)) (q (w 0x4c69a4dd38336 0x37560ec89aa9a6b 0x21c43fe80e500e2 0x10aa6ebc7c30f4a) (w 0x23aa4e1c24f1386 0x17b26ecc85f03b2 0x122c66a4ddb88c6 0xfac1f988fa9bbb))) (q (q (w 0xf9c1f788fa9bbf 0x6c420284889bc3 0x23ec304856d019a 0x30dc2548ac51b4e) (w 0x377454e8ddf0762 0x25326f1c48b15b2 0x10ba6f2cb1f0106 0x37a61db8de78106)) (q (w 0x33326f5c0f705b5 0x37b6128824d009e 0x35c26f7c3490719 0x159a53dc26314f6) (w 0x288a2f9c63f0be6 0x18fc4c585670c1e 0x288e4988683153e 0x35326b8c3091085))))) (q (q (q (q (w 0x1d442b34df18432 0x37ce108824c8ea3 0xe2a6fac2630719 0xa2c16e4df785ee) (w 0x6ba6fdc0b71bf3 0x22926fec0ff020e 0x20c4d54dff8106 0x380e041816c9c03)) (q (w 0xe3a702c65b1199 0x1c451842498492 0x1b7c3ba4e0784c2 0x15842ae864a8dbf) (w 0x2a5448088889c13 0xc6c1918d069c17 0xbdc5428b649c1b 0x170c13e85ea950b))) (q (q (w 0x3846038816a9c1f 0x21a2709c0711009 0x100c4514e158cb2 0x386632b88be9c2f) (w 0x20da60ec6131839 0x6643e5483786aa 0x13e02782169c37 0x94270ece191185)) (q (w 0x2c02027c24d009e 0xd1c64e4b0189ce 0x98c1c689790692 0xbf41798680993b) (w 0x388658f8e169c3f 0xec2711c06b1919 0x100c6124e25975e 0x38a60ec85669c4f)))) (q (q (q (w 0x10fc2238ac71145 0x38b64dc85429c57 0x323404580870365 0x111c22888a30f5a) (w 0x22c51f4e2f887e 0x38c670a88c2947f 0x1f9a719c65b117d 0x61c4024e35831e)) (q (w 0x38e603a8e378f5a 0x30e271dc403162d 0x64445a4e3d810e 0x390609c86729c7f) (w 0x193258dc4031635 0x1840a74e438b1e 0x17141ff85b49c8b 0x3926309863e9c8f))) (q (q (w 0x1714725c4010b69 0x393e0e782dc9c9b 0x2c7a728c19b1169 0x395648a8e538e6e) (w 0x193a72bc1970f59 0x19ca72cc61f0632 0xdcc35e4e5b81e6 0x164c6ab4e5d86e2)) (q (w 0x39864dc8b289cbf 0x385670a85311185 0x22ea52cc60f14b1 0x13843864c7798ee) (w 0x39965c28a7e9cc7 0x1240ab4e678cde 0x245419881688093 0x1abc19489ec82af))))))) (q (q (q (q (q (q (w 0x1bdc6fb49ed82d2 0x19526fbcc0d122a 0x21a2734c3230b36 0x73c16b4e6b9c66) (w 0x39be2cc8d509cdb 0x10e2738c6690c95 0x2512239c90b08e6 0xdbc35e4945888e)) (q (w 0x37041f98a7e9ce7 0x172c6af4e7592be 0x1af473bc65b117e 0x51c5388cc09cf3) (w 0x15aa73dc403184a 0x1a6c07d8025039a 0xa1c1458c970e06 0x76416b82db051a))) (q (q (w 0x24ec5ec8aae851b 0xf742c64aaf8a9e 0x17aa1eec5670ad6 0x9f46ed458d983e) (w 0xbf40e882d6983f 0x7340fa85669cfb 0x19fc339874b0cf2 0x934129807700fa)) (q (w 0x4dc7204e7f83b2 0x38d609a8e349c83 0x3a06038819d0f59 0x159a72dc0ed1cb5) (w 0x7341ee4e83839a 0x3a16035825087bb 0xcbc73f82570499 0x24444c582870516)))) (q (q (q (w 0x196c37b893f13aa 0xa3273fc1d90716 0x2754488824d1922 0x39fc0ec86f7127e) (w 0x22dc41588b51126 0x2754197898a851b 0x27dc1c586f7051a 0x21440ec887f1182)) (q (w 0x29fc2cc8d56851b 0x22e412a8263117a 0x15ec1768dc09cff 0x2a7c37b85670716) (w 0x39fc12686d1127e 0x152c42881d9065e 0xa3432d88bf057e 0x3a1e4348e3110fe))) (q (q (w 0xbdc4af8c230f95 0x3a1c73f8d6505da 0x764146865b117e 0x38c442888691172) (w 0x1a6c07d428d90fe 0xb6c52d8c97003a 0x2754498824d04a6 0xe2c37b86fb127e)) (q (w 0x181c1c1860f02c2 0xa14143828b065e 0x22d4428882b116e 0x196c45f88bb0a9e) (w 0x21fc14688c113ee 0x2754428898b10d2 0x27dc460838b0dee 0x1884622469b90fe))))) (q (q (q (q (w 0x308e0e78baf0762 0x22fc2a78aef0d36 0x38c443488b90cb6 0xec234dc28d1176) (w 0x153c15f4c458b9e 0x1a6c32d88bf1acb 0x38c4434828d1176 0xd2c70a87e6851b)) (q (w 0xa3643f8869051a 0x201234dc1831009 0x39ca70ac16306f6 0x2b745354e7386da) (w 0x17ac5c28d809cff 0x22f43d68d818b86 0x95445c825b04b2 0x1dc0378e369d0f))) (q (q (w 0x22f42e18a0080df 0x1bc55c81ed04be 0x93400e82551d0e 0x22e445b889304a6) (w 0x38de0ec85631056 0x15f445e82791aad 0x9441f4e898af6 0x20fe2b38569039a)) (q (w 0x39cc35e85c318d5 0x3a262be8e89117a 0x13843a287710c31 0x159c31f8643039a) (w 0x22f41398d568ee3 0x3a262bd857d1d12 0x3a2e4988a9f0ee1 0x38de0ec8e3705b5)))) (q (q (q (w 0x27544b287790ee1 0x3a2c3688e370dce 0xa1c0ec88c10cbe 0x297652e88049c6f) (w 0x1bc7438ab900fa 0x22dc4498253049a 0x3a2e46082fd1056 0x5bc4518e7b1009)) (q (w 0xee645c80210772 0x19f4037816f14b9 0x152c0e687490772 0x2a7c34385670ad2) (w 0x224c74586d10daa 0xcc414581d91056 0x3a241978e3705a6 0x22d4146865b117e))) (q (q (w 0x214446088691c62 0xeec64a8e389c6f 0x224c19a82530042 0x3b434d40219056) (w 0x20ac449883f0d37 0x19f271cc85103b2 0xccc71c83b90186 0x1c9423e8021042a)) (q (w 0xaec3a4874b0e22 0x734273829f09c2 0x18fc32187710a96 0x1bc43bc85670ad2) (w 0x275436989650d0e 0xb5c37386e90dc6 0x22d432f882b1126 0x22fc744885103b2)))))) (q (q (q (q (q (w 0xa3446088690cb6 0xcd2010ce371c62 0x1bac34482dd1c2a 0x1d2c0e685670eaa) (w 0x94c1268e871c3e 0x30e0ec882b116e 0x1d2409c869d01f5 0x37ec01281cd107e)) (q (w 0xcd416e85670ad2 0x1b443788683153e 0x20ac44980c30d9e 0x2972061c2ff03b2) (w 0x1d5437582dd1cb6 0x19e43a581cd0ace 0x30c10a82131c3e 0x38dc01082f305fa))) (q (q (w 0x22dc44981d91d12 0xa3471888511056 0x21a432d88bf1182 0x2f4c2c888bc8043) (w 0x2ae2061c1ed04be 0x224c16d806f003a 0x395a07dc82b116e 0x296c2c487cb04ca)) (q (w 0x3ec4ea87790c7e 0x3a1c06186810eba 0x20ac45b8253049a 0x214414388bb0a9e) (w 0x63c06d40c387b6 0x2f4c1f6831d025a 0x15ec3e580dd1276 0x1a0c31f8a5b05b6)))) (q (q (q (w 0x214406186d11262 0xec46c682851722 0x22ec45c854f15de 0x33441e088a28187) (w 0x309207dc0170102 0x2ae4023807b1c2e 0x94c1268e8701f6 0x21a441588b71126)) (q (w 0xa143fc83b110a2 0x22e42a78e3115de 0x30c17e82d312fa 0x18343fc860f0922) (w 0xa14198832f0c0e 0x153c45a8e3110a2 0x22fc45d837b100a 0x30e14688690cb6))) (q (q (w 0x321466080611849 0x1ac04188a30806 0x19e207dc54f1172 0x5bc16b8e5b05e6) (w 0x34ac39086b50dd6 0x100c45e88a304be 0xccc6428a7907f2 0x94c7438211042a)) (q (w 0x20ac45b889304a2 0x196c45f854f116a 0x33fc71a8334842b 0xbcc0798dcf01da) (w 0x1a0c73e82d705ba 0x85436786d10de2 0x20ac45b88930186 0x3ec4608e3110a2))))) (q (q (q (q (w 0x22ec146837b100a 0x21a432d88bf0042 0x22ec2a78aef1846 0x22e432d88bf0042) (w 0x19f2010ce3110d2 0x39e2061c07d00ee 0x39d418c831f1ce6 0x8432d88bf042b)) (q (w 0xa3471888691172 0xa1e109824c8043 0xaee2f88e891d05 0x336a169c0d50549) (w 0x31643b8431d869e 0x1b9c4ea89650ef2 0x7433e434f85ae 0x94c16e806f0d36))) (q (q (w 0xaec3aa89f10dd6 0x387c3e581b90e96 0xd3c17f82f305fa 0x224c0ec8e89063a) (w 0x197c428882b116e 0x2ebc53f401d917e 0x201407d8997039e 0x7445d854f06f6)) (q (w 0xa3445a8e311172 0x22fc010832b0652 0x230200ec8690cb6 0x196c45f801d042a) (w 0x38c443488b9051a 0x862e185ea803b 0x2012037cdcf1009 0x163207dc18b1d02)))) (q (q (q (w 0x117c2f64215894a 0xaee4bd824e851b 0x7671885250039 0x330218ec54f1a81) (w 0xd3e2dc8a7100c2 0xee618883150d79 0x16d223ec18d0f95 0x2f6a273c233047e)) (q (w 0x16362f585ed0ba6 0x1634233c4671b0d 0x9ec13a86bc8ba7 0x1a6e69f88a28d13) (w 0x188c34ec2c50ce1 0x1a76163869c8d9f 0x26da371c255180d 0xfcc29c46f181fa))) (q (q (w 0x193a388c95f1b82 0x100c34d477187e6 0x1af413a84e70f5a 0x196c4dc88bf0d9e) (w 0x954102838f0dfe 0x355a34dc5c305da 0x170c45c869b1492 0x1af411d862e8d37)) (q (w 0x170c34e82051b22 0x22e42e1869b1cca 0x100c51d469b90d2 0x111c33886bd1146) (w 0x16ec307830f0626 0x29ec31f829f0bc2 0x7445d88430afa 0x1bec49882631182)))))))) (q (q (q (q (q (q (q (w 0x22f44bc86fd1472 0xc4e17688b50d36 0xc3e187829f0a81 0x2842367c20d166d) (w 0x169c2e581cf1be6 0x742a786cf0d7a 0x26e4189830f1c66 0x25e437b86ff127e)) (q (w 0xbb434d88bd04c6 0xc3e45a801d10d2 0x29fc06e80410259 0x1f2c37b8915155a) (w 0x2014648838d0fce 0xe041a28e5d0592 0x21a445c86230ce2 0x29e2164c1c3003a))) (q (q (w 0x95416485511b12 0x70c0e38a0104fe 0xc3c46088b51172 0x38c461785c310fe) (w 0xc4e03a842a8593 0x268421f89bf19b5 0x22d443486bd0412 0x1a6e12a8e3110fe)) (q (w 0x1f9c4518449137d 0x9d43d685310806 0x21a412a869b09ce 0x3994718887f116a) (w 0xb2471885c31172 0x153c14a8b908593 0x1b3e2368a6a8d37 0x170c45c8d911cc9)))) (q (q (q (w 0x38c443482c91c66 0x38bc3b385e08593 0x188c3048b910922 0xa56131801d052a) (w 0x323241fc53106e9 0x10fc22388a3014e 0x22d429887e7137e 0x265e0c687e692fb)) (q (w 0x22f4434826312f9 0xb24140887f1c62 0x24440e785688503 0x38ac37b83b3041e) (w 0x1f9c1a589bf071a 0x1af445c8a7f0a62 0x98c32d88bf052a 0x22d4718857d10d2))) (q (q (w 0x299c597420f90fe 0x228c1d989110806 0xe342238e2b0dee 0x14c43f3834b137e) (w 0x22ec140820f0b96 0xc3c46088b510d2 0xb2445e82631c62 0x314c5c5420f90fe)) (q (w 0x111c2dd88a31422 0x1bf451c89bd0bba 0xd2c29c87e68503 0x2ebc2bd8281071a) (w 0x22e435e81e10ae6 0x1a6c2a7826310d2 0x113c7314281803a 0x26142a08c9d089a))))) (q (q (q (q (w 0x1b5449f89b90dee 0x28440e78211049a 0xa040e085cb0b4e 0x20ac45b88930a9e) (w 0x22f413188c110d2 0x21a4164820f1c66 0x83e718887f116a 0x10fc140c23b0041)) (q (w 0x26e44af85430772 0xe3449e86ff099e 0x170c00e8d5f068a 0x399214ac8691c66) (w 0x22e42e1829504aa 0x133c49e4295916a 0x388451d42c992be 0x196c45f82c90772))) (q (q (w 0x1bfc4dc88bd003a 0x22d44348345071a 0x83c14a88bd04c6 0x22fa187ce3110fe) (w 0x38ca164c65b0592 0xb241a587e70e22 0x22d443488b90772 0x98c4348e77003a)) (q (w 0x83c1878295117a 0x302a107c87f1c62 0x149410742958542 0xbe41c5420f9c62) (w 0xc3e17c87dc8593 0x212a1dcc78f0525 0x984539444f9616 0x1e3e4f58dea8e23)))) (q (q (q (w 0x1a9600386a50275 0x104c33386570c2d 0x3264340870b0eea 0x185e12b82f505de) (w 0x5b43bac97b04a5 0x25f603889aa92f7 0x12ea4dbc91702d5 0xee24f5c399073a)) (q (w 0x2cf21dcc1a9017a 0xe3a524c915099e 0x299e17a8a5d84d6 0x29ce07b8af71655) (w 0x26ca345c0f70d15 0x17342da4a7b80e2 0x2cde1778c988b9b 0x29a259ec35b0fc9))) (q (q (w 0x1fc3524bdb876e 0x1ca468e4c0780f2 0x1804301833a9817 0x308e2cf86528c03) (w 0x11144ff4c538762 0x17321dac3b509ae 0x98453d45cd8432 0x1eac22387b294f7)) (q (w 0x136456b4c599a9e 0x272432b8760993b 0x1b8637082d899b7 0x33fe17b80eb150d) (w 0x193425283f30a1d 0x9ec2f64d878c9e 0x3646231859b1b13 0x1f0213bc2770ff5)))))) (q (q (q (q (q (w 0x1f1263fca6318fe 0x1ef254bca63152e 0x37ce2578dcf01d6 0x1f626fdc2191a4d) (w 0x195c3ea4e158cae 0x387e0738e029c2f 0x211a70bce170fb1 0x163c5574e218cae)) (q (w 0x4460088110955f 0x18a4715c31b0c9d 0xfc191812c9c5f 0x38c607b885a807f) (w 0x2f4a71acaab0b61 0x1a142ee4e3783fa 0x395e6a587369c73 0x397613a827b0f11))) (q (q (w 0x232a731c4ab11b9 0x237469a4e6584c6 0x98403a8a5e9a6b 0x1edc17c87a29ce7) (w 0x20ee41d86b09ceb 0x1e9a593c263164d 0x397a73bc87d00ea 0x1dac58f4e7984f6)) (q (w 0x1dac57d4e7b964e 0x98c6994afb963e 0x111c62d8b1e9cfb 0x1fbc1ad88f298b7) (w 0x2c7c4dd89789d03 0x20ee2dd883a9d07 0x1b9612986e51315 0x2182743c65711a1)))) (q (q (q (w 0x24742b44e898cb2 0x7646ca8d169d17 0x3a3648b8ae29b2b 0x3a3e26c82f91745) (w 0xc32748c0c10ab1 0x9441a9835703de 0x1b5437f838d071e 0x3a562c786529d27)) (q (w 0x7de33981f70cf1 0xfda4edc9db1bd5 0x276c1c74e978b2a 0xe2c4bc8e809d33) (w 0x3a761a282469d37 0xe2a74fc65b115d 0x295416e4b37966e 0x8642e3824694ab))) (q (q (w 0x187c327406980d2 0x1ca405d4ea18636 0x7646a440bb942e 0xbe426c86429a93) (w 0x3a963818c969d47 0xe34753c9bb163d 0xd8e1b186bc9d53 0x22c2187c30f0fe5)) (q (w 0x1da2755c84f05f2 0x3ab6008800d0026 0x2fde1db84d917ed 0x38d61d885c91c69) (w 0x1932629cc2718a5 0x196c4314eaf8c3e 0x3ace32c88629d63 0x203275ac2330221))))) (q (q (q (q (w 0x18ba75bc8031a2e 0x4d40b54eb986de 0x21cc6d288769d77 0xdb46cf4da590e2) (w 0x3adc402436d86de 0x1cdc35a8a1702d6 0x36c44074eb78e82 0x219c04187fc9b63)) (q (w 0x339667288729d7b 0x211a75fcca710cd 0x23da04cc0990cb2 0x3b0e32d8ec18cb2) (w 0x3b0c43c865710e9 0x8442dd8a8a9d8b 0x36de6db88149517 0x6ea763c5511731))) (q (q (w 0x23647564ec98812 0x21cc32d88ee9d5b 0x3b361db88e69d97 0x3b3e3e484eb1161) (w 0x21da6bfcd7f0ff9 0x15f44c04ed189d6 0x3b561888c629da7 0x221a76bc3b30aed)) (q (w 0x13ac47c4ed98afa 0x3b443e14edb8fb2 0x1f6470f88149da3 0x1ff470f87c29dbb) (w 0x1d0435a8edd0cb2 0x3b7e0738aac9dbb 0x1f52770c6590f49 0x230a771c7c30cb6)))) (q (q (q (w 0x2012772c7d909b6 0x248a708c7ad1c22 0x15042a18ecf088e 0x3acc44749238a7a) (w 0x283e3c48a0e9d67 0x363a75cc1c71d71 0x29c46cd4d8f8b86 0x346e0418d1a9dcf)) (q (w 0x3ba628f86031619 0x4bc0b4894b1245 0x20c69049238a3e 0x2d3a775c16d02d2) (w 0x12a44c64eed993e 0x3bbe2548632931b 0x2c22778c3ab0a29 0x10fc4e74b098d6a))) (q (q (w 0x22bc22487b49de7 0x3bde32c88f89deb 0x329c75e4ef990ee 0x20c5724ca78106) (w 0x3bf632b88b29df7 0x253a77fc4031619 0x3c06041894f888e 0x230a781c55d0ae1)) (q (w 0x11246aa4f058cae 0x132a783c7371aab 0x8742dc4f098796 0x440068da09e17) (w 0x3c3656988729b43 0x131c26683e90a29 0x3c3e1e589708a2b 0x23d2788cdbf1a69))))))) (q (q (q (q (q (q (w 0x19643ec4f138cb6 0x6ca78bc7c31e2b 0x3c6677f813f0282 0x23b253ac57d14e9) (w 0x23cc47c88b317ee 0x2fde32c88451142 0x21da4c0c2651301 0x33f455a4f139e26)) (q (w 0x26564ca824e9e37 0x3c763e984db1179 0x3c7e3e184db10d1 0x26044794f218cb2) (w 0x3c8e4798d7d0f72 0x122c0a384ab1bb9 0x1edc03a88b09e4b 0x364e6c987b49e4f))) (q (q (w 0x42a66bc10319ad 0x15746f141018202 0x378e1688df28217 0x1a26f9c3971d71) (w 0x3c78d406984ea 0x28066b38a009d73 0x18ba2c5c5550b15 0xe9c737462f838e)) (q (w 0x20a66b388289cdf 0x163255cc1a91571 0x7242e9458d8392 0x185e17c86168ba7) (w 0x3b12034c36700d1 0x359c10a4eb99d72 0x174e13a85d2842b 0x4426b5c3a71ad5)))) (q (q (q (w 0x99476942398472 0x21cc43888770f4a 0x3ca60e58a7e9e37 0x345a795c65b10d5) (w 0x2b1a4b9c5e112e6 0x36d44064f2d8766 0x21c41db88669b6b 0x3cc632d87fc9e5f)) (q (w 0x1ed4799c65b0f49 0x3cde32d87c29e6b 0x21a279cc9c11a2d 0x112c68b4f3b8402) (w 0x27ae4f588929e7b 0x22c44558d010f91 0x1d944a44d01915a 0x136443547659ade))) (q (q (w 0x137c3e84f3f90d2 0x13644614f419176 0x373425b4f4391a2 0x195c479486990d2) (w 0x3d1e32b88f89e8b 0x1ee27a4c3b316d5 0x11443cd4f4b833a 0x13bc58e4f4d89d6)) (q (w 0x26527a7c48b0a46 0x38144354f5180e2 0x3a7e74f88669c0b 0x1e7a7a9c06b14dd) (w 0x3b4e40988071da6 0x232a7aac65b10e5 0x3d5e47888bd09b2 0x3cfa7acc65b10ed))))) (q (q (q (q (w 0x381478984d91c66 0x3d6e79f88769c67 0x248a7aec0cb035d 0x3662491c48b0812) (w 0x129c28a4f5f835e 0x30ec150810f0c12 0x43c5044f61891e 0x1da46b887be9ec7)) (q (w 0x1efa7b2c7471042 0x2b27b3c8210612 0x39f4129415b82b6 0x3b643214e7d849a) (w 0x1ce4494893112f2 0x3b1276cc5450e82 0x196478d4f6986fa 0x5040d04f1b9e46))) (q (q (w 0x2052791c53d028e 0x21a478a865901ce 0x150439b8729096e 0xe04204851f08ea) (w 0x14f414f837d041e 0x21a61bc8f2306f2 0xe044988edd1a01 0x147c20185410e72)) (q (w 0xa8424886090c1e 0xbac0e181ea9a03 0x32c4c6c98d1dde 0xa8424886091a02) (w 0xde410788691eca 0x14f414f8f6906fa 0x3406254860890d3 0xb96552853b05ca)))) (q (q (q (w 0x2a742da81410842 0x122c2048c090956 0x14f41bc8f611eca 0x21a61be88691d8a) (w 0x21a476886591db5 0x198c49e486986fa 0x1d94332893c9dbb 0x1d9632c8edd10e2)) (q (w 0x2fdc76ec0871b35 0x42407e820f1392 0x182278ac87906f2 0x6cc1508491131a) (w 0x100c77f8675010e 0x17c41bc820f17ee 0x3c64515893c97ef 0x2fdc2458ddd198e))) (q (q (w 0x1d9447288791e2a 0x3acc13185f11e36 0xdf44348f6906f2 0x83a3b2c37d12de) (w 0x1d9426784d9174e 0xde4434837d1ed2 0x29fc22e84368ecb 0x21c202851f0982)) (q (w 0x2604184879a886f 0x3b62434c57d1086 0x21a43e8895b0612 0x20341848e0692b7) (w 0x21a643487d10f62 0x26145fbc91502d9 0x3c5613184470106 0x1ef478a84370f91)))))) (q (q (q (q (q (w 0x37442183090f9e 0x3c5421b88aa9e33 0x21a478c88d5101a 0x26140388bf690d3) (w 0x13ac1318f4d0f36 0x3b3c3e7843697ef 0x2fde3de8bf71e2a 0x1bc278ac3bf13f1)) (q (w 0x1b341c646f18212 0x5340a587688d9b 0x111c6a289fe9e33 0x1e9c0428d9b10fa) (w 0x374443857d1302 0x1eea78dc115041e 0x210c18487c31766 0x2ecc3f64f2384c6))) (q (q (w 0x5ec7918f4d90e2 0xa7c78d826312b6 0xdf429e8379022a 0x21f4699894e92b7) (w 0x13ac4c087a7086e 0x221c3e287ff0afa 0x2fda21bc0dd110a 0x10dc43480dd09d6)) (q (w 0x1d941bc895b0236 0x1e7208dc0dd001e 0x10de3d285311766 0x1e7628f84751661) (w 0x42410784d90812 0xdf41bc80dd0236 0x21a649489788237 0x1f8422381351d6d)))) (q (q (q (w 0x14c4699887d0a82 0x196c4458ddd1dba 0x1ffc44289810f4e 0x256e32d888a929f) (w 0x253c26c820f1bba 0x221444388630afa 0x2cc65d987e4929f 0x10dc71e88670a62)) (q (w 0x2604639843f088e 0x3a7a21bc57d04c6 0x16c42af8c5b1982 0x122c2a8840914e2) (w 0x133c26c820f098e 0x10de131857d086e 0x98c5fbc5311e99 0x131c2458dbc9d6f))) (q (q (w 0x3adc26784d9041e 0xe044a7843710e2 0xdf43b283790236 0x1f140848a088237) (w 0x133c26c84eb041e 0x196c159888a886f 0x147c248888a929f 0x21f457283f90cb6)) (q (w 0xe0421b894f1a66 0xdf41bc882110c6 0xacc77144378236 0x1e724a7cf670f92) (w 0x3f437881590806 0x6b41754dbd81ba 0x15447134eb78362 0xfda159c2b31e37))))) (q (q (q (q (w 0x1040f58203024e 0x29fc17583d901ae 0x22bc6ee82a10922 0x219c45487ab0cb6) (w 0x253c6de8eb70566 0xbb4184843f088e 0x98c421898118e6 0x377478840d78afa)) (q (w 0x6ec0de81bf0de2 0x83c7b187bf1066 0x35c26784d909d6 0x30ec10740d786f2) (w 0x23a45fb84cf09b2 0x35c43887470cb6 0x46c1be876506f2 0x21f206bc43704c6))) (q (q (w 0x46e21f84471c7a 0x30c37680df0615 0x1ad40dc869902d6 0x1d0415a825f04b6) (w 0x2d4c76c8c7312ce 0x26043d3811b0a8a 0x15f440f888310f6 0x2e9c3e2411b910e)) (q (w 0x133c26c84eb041e 0x222c0a387ff0236 0x218c09782d10cb6 0x1364263820e8237) (w 0x2b1c43e41eb899e 0x256421f84470766 0x18242a5860f16a6 0x7ac32d888b0c1a)))) (q (q (q (w 0x208406880cb01a6 0x221c2be88630236 0xace64688028237 0x10e415acb3110cd) (w 0x15f4639843f088e 0x16c0a0806304c6 0x35c1bc837d0236 0xdf408d826317ee)) (q (w 0xc2e06b83790eca 0x1ef47718a891245 0xf6606e81090f9e 0xf64263848b1945) (w 0x133c26c84eb041e 0x18c03081470616 0xde43b2837d01ae 0x404298814e8617))) (q (q (w 0x3cb44ac41018196 0x1834304854b0c1e 0x34406982b51e36 0x4fc75b42b5829e) (w 0x111c0808381056a 0x31cc1768309087e 0x2fdc131857d1086 0x1bc43df410184c6)) (q (w 0x122c6e342b58196 0x83c15a81eb01a6 0xc2c08084d909d6 0x1d941be80d70236) (w 0xedc45640d786f2 0x1ca454a84b51dba 0x15043f787371766 0x83c7ab84750a62)))))))))) (q (q (q (q (q (w 0x23bc2048a9d0a3e 0x22243b2853d0cb6 0x239c1be887306f2 0x378453f410181ae) (w 0x23bc46c8c8d1b36 0x5aa08dc8730cb6 0xc2e04182b595ae 0x3d5c1ec8f0d198d)) (q (w 0x1bdc5a8830b099e 0x22b4041816b122a 0x203c3f7834b0236 0x4bc02d81470282) (w 0x22243b2853d0202 0xdf406b887306f2 0xedc6ee820e8203 0x20c3e9882501fa))) (q (q (w 0xd2c4078d231922 0x14c445687ef0702 0x124428f83f90806 0xde4444865b11de) (w 0x3f63b4887311b2 0x326435a80c302d5 0xc0c2a08bb30e82 0x1fbc307834b13b2)) (q (w 0x51409f8609101e 0x34c0f5865b11de 0x3f409780d10196 0x1d940808769015e) (w 0x226c41c83791112 0x239c1be887311ae 0x196c43340d781ae 0x40629887f281fb)))) (q (q (q (w 0x1edc4808451137d 0x26fa08dc88d1dba 0x46c458844704c6 0x196447c85310fe6) (w 0x46e446837d10ee 0x1cf2185c4030ce9 0x100c4588b1f1432 0x3c4c248851f07f2)) (q (w 0x230408d877706fa 0xde406b88eb11e2 0xdf45e28f128237 0xdf46ee8f1287b3) (w 0x46c1ec8777021e 0x1dda08dc0d711c2 0x46c06b814b029a 0x345c38f8e9287b3))) (q (q (w 0xedc5b082630106 0x23046cd88b1088e 0x23ac46f884105a2 0x3740848922886f) (w 0xe946f08aa5191a 0x1fcc21b848b14fe 0x16c0a381411026 0xde444688f111c2)) (q (w 0x20c18588b0886f 0x1bdc48a816b00d6 0xde44468263071a 0x3d8429685348617) (w 0x1fcc1a5830b1876 0x1ddc50a813f1026 0x3c4c32c88f9086e 0x46c09783d910ee))))) (q (q (q (w 0x223447888e10a7a 0x30aa06bc37901ae 0x136445f406580ca 0xc2e1838a5c8237) (w 0x18ba1ecc18d0fb1 0x10de6c78a79046a 0x6fc0d88a791965 0x355a34cc1b3035e)) (q (w 0xbb42bd82eb1606 0x1ce449886410c7a 0x170c338860f0a82 0x80c10682ea8ddb) (w 0x1bc62e18d571402 0x399a175c2eb1606 0xd1449e82551ace 0x42420487be8ecb))) (q (q (w 0x3d8c27581eb0a3e 0x7ae26784d9041e 0x4b2419c18d0f55 0x21f21f6c3e907da) (w 0x34cc6ad89239a8a 0x15043b2873710fa 0x35c1be84368ecb 0x179a4a7cf690aa2)) (q (w 0x15ec500827f08da 0x18f41d881c3038e 0x16a430784a90c66 0xa84498860d0c12) (w 0x10242a086990e72 0x2b64255851f03d6 0x253c1be80d706f2 0xc67))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,117660227911766),(16,139104395854000),(27,133606166216734),(31,75263602025642968384438417),(36,10478020865789331103755),(39,11143175525098584375334),(44,972895730301067431),(50,114363102224523),(52,1085470326144606353),(55,7896026205551489368087),(75,113260302041231),(76,1135009372759752872),(93,68623707732133345900019043124610875426),(97,14942159955973921456143),(98,12080865429),(107,9150666050926625734753),(125,1013427576855248911),(126,113262180851790),(128,139104864895004),(133,133606300901530),(136,1026919682631098536),(141,8929187968523784953945),(171,1860019085119840278),(172,927821796849270862),(173,62871116281940435107168392),(175,12684796050),(178,36572035410387666129330190),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,23757471843),(239,10847144912192706764806),(242,138550948642846),(243,100066833784966),(244,126456052383911),(245,4259781441963739189093736368578649),(251,16616688727486171559200521059907477510),(256,9150422813659485626426),(263,117660630597718),(266,132505715474608),(267,1342104577746755594),(271,102266125508746),(278,3166841945927421368051857362902655245186474010),(284,1067478468093370536),(289,1135039063399170237),(290,9150548930945954291766),(292,1441187618644877327),(308,123616834470152191827386402),(312,7121262966551994310710),(315,927841589400092687),(320,1139543210836074669),(321,3837386676579871416342),(323,1360119526280503334),(326,1085495068646301872),(328,11289920813158069854226),(329,11289920815357093109778),(330,133605830877331),(335,1117015867252736089),(338,837769598330101906),(339,1089971177462849682),(345,936835593441755166),(346,436897544447148046),(349,157783140155406),(351,1139547611231699126),(353,133605831139509),(356,1441218405574606903),(358,74054676273597726984421512),(361,950361788171845811),(368,837771247530205330),(369,101716101226630),(370,5111768927896350469416575433105564),(372,7896134288640320413774),(373,5132063720829625128693267407487110),(389,1441218405574451217),(390,2434136757675242939008448914014232),(391,9150404801458388541468),(393,1504246261309063185),(398,8966158068998334627974),(413,1121530463943147702),(422,1441220604597854256),(423,1026944973747601547),(424,7084252354570109820987),(432,1139544861982597307),(433,64684505060910222651138134),(438,1139535513248047272),(459,139104932995265),(465,14499591248083033849922),(474,436896997912944662),(476,282270278373146871828672757766),(477,12027664488512367419398),(478,12027736550504451858438),(481,936862535436583047),(491,1035947225669755014),(492,1134993427491946520),(494,7302553929377092452842147573727270),(502,7416487435122425118868),(509,181424519471114),(519,13245271208861257801798),(522,4612122915974116933661),(539,9335169527061703049402),(551,86445280471873255691771918),(555,1026937277300465809),(562,1085492869623087313),(563,1085492868750647441),(569,8855446075510126411918),(574,963856641651556376),(575,1522279351851835410),(580,8597218685024632193230),(589,1013409982387240984),(593,1135041812513841332),(597,16309330130),(626,8929233021562488823895),(627,13557440685),(631,1026944424662982860),(634,968389382498336903),(640,1121521666642092236),(641,1121521666105114777),(648,1117015867454570648),(649,819754099772031030),(650,74961665925842512922214550),(665,139103523578056),(666,1026940026482163865),(668,139103523373213),(678,16645005501),(680,16242229475),(683,2535581007851665260734022372622370),(684,4316799350066922192914),(695,133056142303399),(703,13577312604388663763017),(705,2454431560583041301546289728946210),(706,1445717610041311280),(707,9150449805020680085568),(708,13282160193960348811304),(709,297137347494716228791800496162),(710,9187564032779745624237),(720,1117024664621465768),(721,1080992019110232232),(722,74962293209726508034818248),(723,9150666051479267508390),(734,255045873673483131460744527882),(735,1135039062660997324),(736,307042076661049923723839471650),(742,112713499369645),(745,1121528812594897041),(746,1135039063399170220),(749,6775072594737610418753823115182110),(753,9335174030106943537182),(761,931039112868091513011654033446),(763,7626953570371634206016490371997718),(768,1121529912039489715),(776,13872496542212319518776),(779,34712057819310757776668448972535864903856617300002),(780,13724936101522781667380),(786,127004197142558),(791,9335169527061702738093),(792,1135041812513849524),(793,5111781307900689580046596044693601),(804,75264598357019869989716118),(814,213863334035514),(816,37783396483986388673036368),(825,14351864145614343323654),(826,8486466158039661658246),(827,14499438098204019736582),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3449143),(834,3023169),(835,3514655),(836,8892294512816187121750),(837,15237402448841687842847),(840,3318025),(841,3481873),(842,3514641),(843,3547409),(844,9150679567770338803846),(845,1139544311891157173),(846,139104060121269),(847,3449113),(848,3547417),(849,3186971),(850,163425615864559321056148537350),(851,3416349),(852,3547421),(853,1292595222442278960),(857,9150593972441799458873),(858,3547423),(859,14647165183078376472610),(860,217711624732730),(861,219910647988282),(862,963869287847886934),(863,222109671243834),(864,3579064711052628901902),(865,3186983),(866,3186987),(869,3350827),(870,292766964349485094),(871,1085497268072161425),(873,3481903),(875,4169432579003291844622),(876,3186995),(879,3055923),(880,1589801458478759958),(881,132506721067057),(882,36572404367797584891527182),(885,3547447),(886,344405802982782475225185794273015090651224),(887,2629947),(888,626472622171585098167348494486),(889,13872496542762075086873),(890,80273610948675),(896,4169432579004432842800),(897,3187043),(898,34458075653734221088358466),(899,224308694499386),(900,1121514518809747640),(901,14942313105852063088706),(902,15052993570294320398402),(904,1441218405574565905),(905,3187019),(908,15237519564973598654534),(910,2951834876848101343246),(911,3514703),(913,3187027),(914,3318099),(916,3383639),(917,950312853595414598),(919,3514711),(921,3318105),(922,711649014735487006),(926,100949475365906288218857546),(927,238046347968526),(929,3252579),(930,3285347),(931,1035908187906162790),(934,2941281),(935,2941263),(936,1400676665629884454),(940,2271889873848535090615370251567138),(941,2434166482744992868098160277864488),(944,1089951383434608754),(946,344405802982846855059068781319069463412810),(947,24763965520),(948,1080944184179867760),(949,3023201),(952,1121530463271854264),(953,1819518576525467666),(954,157782737469454),(955,1116972981198831736),(957,1896081971361808440),(958,623993417178057513059625566343),(959,1616858794464968760),(962,1544791853705740358),(963,1121522216330772632),(964,1026919683100868776),(965,1441187618846343197),(966,132505111470256),(967,10588822942266880737311),(968,4464634531228745654297),(970,3416445),(971,1950089428668399638),(972,1121530461929537689),(974,7453178213453494149142),(976,1544778107864006670),(991,684627416971264024),(1020,133605831123122),(1036,819735405792378934),(1038,837749804301860922),(1040,864771402066083904),(1042,2914918868503522131982),(1044,72846340956976084891861126),(1046,14315123807345938333762),(1048,1008886590141939808),(1049,927827845169397776),(1051,123617277192009961460531234),(1053,1292663392767180848),(1055,9334917296341820801196),(1057,4464621029226359300152),(1059,1135006073687965820),(1076,238051851247672),(1149,133605160050886),(1150,1008885488952279089),(1151,1639378441399271468),(1152,105562780868657),(1153,12322934001327489499206),(1154,196819561537603),(1155,196819561537571),(1156,15302598865),(1157,113813011112078),(1158,111228259602855062919766096),(1159,1360113478563782673),(1160,3383655),(1161,2941249),(1162,3383583),(1163,2629919),(1164,176473696845846),(1165,7674777888648294695046),(1166,197365558722574),(1167,9150621011627119288416),(1168,292764765326229542),(1169,8486466157489234174016),(1170,770202407363797126),(1171,113813211979918),(1172,3547457),(1173,1139543212447006937),(1174,2941215),(1175,157784281120816),(1176,3449209),(1177,72846488431799447537066040),(1178,1445722008624889912),(1179,4464634540573453647920),(1180,9150593986187708997784),(1181,133606233923782),(1182,436897546729127984),(1183,3383599),(1184,3247018815222519611406),(1185,544999333096521784),(1186,36574175471427284128694297),(1187,4464634536726706651192),(1188,13872496542763753201752),(1189,2892063),(1190,194065882857486),(1191,9150675058125880475745),(1192,4464580488031405129753),(1193,1040450275608510671),(1194,3579064711049407315982),(1195,36573843430029008950460454),(1196,36574286196931022469922886),(1197,133053792387131),(1198,8855148803293056737310),(1199,1139547611231617208),(1200,13208337187768711700559),(1201,4464634531777360625712),(1202,3481959),(1203,3579064711049407315990),(1204,157239759593494),(1205,74962256293719262833090758),(1206,972895730972352647),(1207,138554572750960),(1208,8412692695292820635790),(1209,279805884750227058823260405774),(1210,1360143716006101034),(1211,3023151),(1212,175929444278328),(1213,189172077151043598),(1214,216193674915266577),(1215,8855139778499468304443),(1216,508963939007791121),(1217,8412683683694915035271),(1218,124523824041332732282282032),(1219,1094477525801844870),(1220,1013423728900579470),(1221,11437526296992653131814),(1222,623996742240588290207226445958),(1223,118211527385238),(1224,3023207),(1225,132505111175335),(1226,216195873938554894),(1227,963854442628300828),(1228,1288059732078305294),(1229,837771247731761298),(1230,139104596893867),(1231,105561438552128),(1232,139104396050640),(1233,111610899841052),(1234,139104395804842),(1235,176474837794830),(1236,157783140122638),(1237,216193674915266574),(1238,1121523864993988761),(1239,1139547611231568050),(1240,139104396001482),(1241,2398346971950243561486),(1242,1121530463808848073),(1243,176473696845838),(1244,3514721),(1245,2892097),(1246,21542740048),(1247,3579028674007930372125),(1248,3481935),(1249,2951834876849242325006),(1250,19261038672),(1251,86322065752122),(1252,1134987379708313724),(1253,12281397278),(1254,1026944424327389391),(1255,1040449725382910154),(1256,1139536612692541596),(1257,7822338331537795268742),(1258,3383607),(1259,36574286156372784414244886),(1260,4464634531777360658488),(1261,11843201539279130247199),(1262,2398324453952576495638),(1263,2810167),(1264,1292563883072208918),(1265,3449175),(1266,2810143),(1267,3247018808625449877526),(1268,4169319985712931749905),(1269,188030850195478),(1270,18438295717155610424459286),(1271,1292563332980850710),(1272,3547439),(1273,238047488950286),(1274,2810191),(1275,9150548936445525671993),(1276,139103523471560),(1277,9150593984536427307062),(1278,2892119),(1279,3579064714900986707990),(1280,9150670557827942449320),(1281,16980418748),(1282,16309330098),(1283,194067023872014),(1284,118761685434515),(1285,7084265876919165763648),(1286,436893149622222862),(1287,626472924476817994559859818664),(1288,133606502359210),(1289,292766964349452302),(1291,3383631),(1292,2892111),(1293,9298280537558256320614),(1294,1139547611231748312),(1295,2744607),(1296,9187528005075795230806),(1297,8539496118570289373311757392994342),(1298,3247018808625449869326),(1299,1121528814205984976),(1300,8855364996965891448886),(1301,1134992872366907451),(1302,8929061886975671803965),(1303,13208413754460270542886),(1304,2398328957551734079502),(1305,8486340030308973068315),(1306,16711983288),(1307,132505715417264),(1308,3481969),(1309,13557538989),(1310,1135039063399211180),(1311,1040445877024596103),(1312,175926222979089),(1313,13557252179),(1314,10335445067),(1315,1008925627905581208),(1316,19262021729),(1317,864792845160382608),(1318,68916704763853643288092822),(1319,1026938926702100680),(1320,968387732895285383),(1321,113808983597127),(1322,2029367051181713702926),(1323,2028404384168011861222355525255174),(1324,1693488165703065656),(1325,13872496542762679066649),(1327,292766964349485070),(1328,1135030265561317532),(1329,1116976274834137143),(1330,1085492868750647503),(1331,1441187618577784849),(1332,1612345298024710199),(1333,1085497268072218825),(1334,15167873163),(1335,13893157006),(1336,15167774859),(1337,3209985700644520189978),(1338,13577348635934461796369),(1339,13872496541113814548536),(1340,139104396001450),(1341,292766963208470545),(1342,7084261359569871495198),(1343,16980410568),(1344,4169450606597081743374),(1345,118211057508499),(1346,4169256924874063159318),(1347,2398346976349900914710),(1349,8744526868602383892494),(1350,132506722107441),(1351,108208048433055081740124230),(1352,125359426773199),(1353,14094557338),(1354,131951059542065),(1355,1116998270905163831),(1356,972895730905194646),(1357,1013428127551529110),(1358,133605092835482),(1359,3449191),(1360,1040449725315760270),(1361,15302664392),(1362,1026938926634991766),(1363,1026938926635032726),(1364,1085485721589465289),(1365,1026937277166215368),(1366,1288061931101593622),(1367,75264598474125008059359414),(1368,5111783788315420822729689170378952),(1369,75264635363109006095352008),(1370,14094393483),(1371,1085491219147604166),(1372,2028404386284037923462673126735878),(1373,132506722107585),(1374,3579060201952221806617),(1375,1040449725516931207),(1376,1035911480870232088),(1377,133605160050838),(1378,16309305557),(1379,13960339654),(1380,193520556761113),(1381,136905573990569),(1382,118211594494102),(1383,819734300642762767),(1384,3579060207452397428761),(1385,1080982122229792827),(1386,3247018815222519644182),(1387,19261038680),(1388,14094540954),(1389,1288077324264357913),(1390,127007620407462),(1391,134156727935186),(1392,2066283061724846407694),(1393,1441220604597829661),(1394,4169401058206027431950),(1395,1121528813870252208),(1396,931027632500442595834974445593),(1397,1040449725517127830),(1398,114363102093451),(1399,16980394189),(1400,1099011914909311159),(1401,15167996043),(1402,4169401058206027432006),(1403,1292563883072307222),(1404,2066283061724846440470),(1405,508966138500882511),(1406,3247018808627060531226),(1407,157784281153592),(1408,1585333595798102089),(1410,1504311682318065678),(1411,4169450606599229603919),(1412,238054669541398),(1413,1288077325875011598),(1414,138554573078730),(1415,1094477525802115206),(1416,4612122915974116999197),(1417,118761685926023),(1418,113813011087441),(1419,114363102478471),(1420,968389382498762887),(1421,132506252337287),(1422,8486475169637500305608),(1423,193521630584911),(1424,8486466158589753508040),(1425,194065882890254),(1426,23624097889),(1427,13577312604388260962369),(1428,193521630584849),(1429,1288077325875011610),(1430,1094500067938238664),(1431,13208413754460270772294),(1433,1121523315976634537),(1434,1121530463943188665),(1435,1000352269497798014159198494754),(1436,1121523315976364201),(1437,1121529913046130869),(1438,7600761188634916823101),(1439,8966162581944348033224),(1440,8560329705974331457736),(1441,1121530463808970968),(1442,15839084619),(1443,16443654333),(1444,1035945575999725773),(1445,1121529911972389045),(1446,1612413468148555846),(1447,9298276039463033012434),(1449,4464634540575601393744),(1450,22482264144),(1451,436893149622255630),(1452,436892599530545169),(1453,914284055972012049),(1454,4169319983513908494353),(1455,8929188013058905227403),(1457,11437373169657520209951),(1458,1441214007528054809),(1459,9298253519815964197066),(1460,118211594018951),(1461,118761685827607),(1462,12618009843415447429145),(1463,127243907144476693860114454),(1464,13892698183),(1465,86749319824808420141703193),(1466,176478126538832),(1467,1589819052812550214),(1468,972895731106177177),(1469,1085494518957547718),(1470,1085494518957662409),(1471,1121529913381937353),(1472,1094507216106086601),(1473,132506990485703),(1474,132506990485680),(1475,1085495067505336465),(1476,76171477315283916290687186),(1477,133606502359242),(1478,931043344219167655751412547668),(1479,1139544311555875029),(1480,1139544311555596466),(1481,8296332496021207130562548075782162),(1482,133606233923655),(1483,86871082917903),(1484,16175087821),(1485,932325396946477086),(1486,1585329197751664719),(1487,8265069165717538734161),(1488,21542740056),(1489,436897546729127992),(1490,1094492920508293259),(1492,6774522901905032740218755923238930),(1493,1504313881341321230),(1494,1441220608087564344),(1495,127008761258150),(1496,238054401105946),(1497,3579064702804949336093),(1498,72846488039968137544212536),(1499,118211594469399),(1500,118211593429015),(1501,1040450275608019079),(1502,1139543211306008777),(1503,436893146400636950),(1504,139104395927753),(1505,36574175471427284195794969),(1506,133605092442251),(1507,1139544311555645621),(1508,12618036865563303231567),(1509,9298240001318688735419),(1510,15302459549),(1511,1040450275608092807),(1512,6774572421017909044438524787998786),(1513,1044962122311057576),(1514,8523422700980246069390),(1515,1121529913449177304),(1516,132506319446221),(1517,13208332681419566997559),(1518,1121521666105204940),(1519,1121523315976560841),(1520,1040450275608289415),(1521,8560329705974532849870),(1522,9298280542513307353304),(1523,76171514204273961842016472),(1524,9298280542513911234761),(1525,132506722107597),(1526,138549068783646),(1527,1121523865061171353),(1528,1441220604597854264),(1529,1139547610493149365),(1530,129757540229307),(1532,136904500322521),(1533,1121528814205788361),(1534,1121523865061089449),(1535,1121523315305275561),(1536,1139547611097399465),(1537,1085481323207401670),(1538,9335137996365880893652),(1539,1602473784304346536324238242103311),(1540,133605092581515),(1541,15237406969485557424159),(1542,1288059732078313497),(1543,1026935627563204762),(1544,1121529911972421813),(1545,1139547610224992471),(1546,1441220608355999797),(1547,136904768684089),(1548,1139544862318100653),(1549,13097638680886774136866),(1550,2535600817311252396811032652480546),(1551,1085495067438227601),(1552,8486479672687237652682),(1553,1121515067961442473),(1554,124258371453066),(1555,9335174029561080512725),(1556,1589832798117167152),(1558,67707852753721205614714937),(1559,9335169526510806311126),(1560,1040445877025063113),(1561,1139547061408456877),(1562,134156727894231),(1563,125358889853128),(1564,114363101986955),(1565,1094493471136735379),(1566,1121529913046376658),(1567,133604220297363),(1568,114363102503110),(1569,1121529914053157080),(1570,9335137999114659856584),(1571,1139543212178481356),(1572,1085495067505270953),(1573,1035945575999725768),(1574,851282596369686674),(1575,1585333595798167632),(1576,1040450275608486035),(1577,5132066196407472442726687203328169),(1578,1121523315305160857),(1579,1067478470241165512),(1580,1080977169931051089),(1581,508963939007717424),(1582,13577348635934461657136),(1583,8966090515553747280019),(1584,1094493471136932041),(1585,1139547609419415733),(1586,1121530463204966609),(1587,136904768684225),(1588,2066283061724846432270),(1589,1139544312226742453),(1590,8892375604000108183752),(1591,1121523865061171369),(1592,1135041812513890484),(1593,4169432588351825379376),(1594,13209463093723271061574),(1595,9003105600339402604630),(1596,116009685147786),(1597,972895730904776839),(1598,247605539200120032794440384522),(1599,1116992773347090489),(1600,28991823952),(1601,1441187618846277661),(1602,133606166577322),(1603,8412683685340961161351),(1604,102266796220470),(1605,1441220604597764125),(1606,13960339598),(1607,1085481323206942862),(1608,544988885588344857),(1609,176474837827598),(1610,123615100291544634567647238),(1611,14315123796898967068706),(1612,14905419607257672720418),(1613,7637771781922016583734),(1614,157788039553111),(1615,133605831155925),(1616,240186967199489090452912824335),(1617,133056343654570),(1618,133606166700245),(1619,9298086856938037174287),(1620,73450766964290802591318220),(1621,73450582312183234219262006),(1622,1121529913046163637),(1623,62871780391747587306209334),(1624,8523422699330979070151),(1625,9298276039463032750258),(1626,968388282986668167),(1627,1103514961828012178),(1628,972895730300936330),(1629,571996609764109550677930729494),(1630,1026940026146586778),(1631,98416425255046),(1632,1026934528051200142),(1633,8966135548799832473746),(1634,8486470663288824971407),(1635,8486470663288824971398),(1636,8486470661086043594886),(1637,133605831139506),(1638,16616688737389691836617105506075492358),(1639,8966135551548611543186),(1640,1040455772025569414),(1641,8892339564757392293904),(1642,1026938926634582166),(1643,968361341193633816),(1644,1040455773166624934),(1645,1135040156803350662),(1646,8523422700980582056135),(1647,8523413693780991590534),(1648,15168299178),(1649,837756402579759239),(1650,1080966174814453809),(1651,13556883499),(1652,15369437304),(1653,11031603344631304355874),(1654,128107534688406),(1655,1445686270402904102),(1656,15168282794),(1657,127008760782983),(1658,8523422700980447428758),(1659,1657452763561164848),(1660,1040450275608436886),(1661,118210788769881),(1662,133055269986450),(1663,3210026235790281293849),(1664,133604958683314),(1665,1035951071812124711),(1666,1121528813870399654),(1667,927840490828922958),(1668,1040445877024710791),(1669,1049465171377447046),(1670,9039449580055466311736),(1671,1121528814205796553),(1672,138551350526011),(1673,1013412180471005208),(1674,113260302041103),(1675,12322888959833724805134),(1676,13577312602188029493265),(1677,3800425643785433899033),(1678,12617969311018801094687),(1679,4169428067157796921366),(1680,7600896314770914394139),(1681,8855274911783164182555),(1682,138553499009120),(1683,132506319167658),(1684,3209985700644520189966),(1685,12322934001327489499150),(1686,927847083938529329),(1687,111228776327857510518947937),(1688,125358218363022),(1689,927847086958313487),(1690,1089970077414260850),(1691,9298086833846011830353),(1692,810742502202261534),(1693,9335169527061367193780),(1694,864790096045736000),(1695,193520556695569),(1696,8523413693231168536710),(1697,133606166544550),(1699,133606233923750),(1700,13208337187767973437495),(1701,1860043827621675046),(1702,139103388934314),(1703,1080977166776803345),(1704,8892375604000980631728),(1705,36574175471427282584936465),(1706,15237447497483620065294),(1707,139104396050608),(1708,73450730012249808406995078),(1710,125359426838743),(1711,1139547611231781052),(1712,7600878270131204579382),(1713,65289927304997658451706002),(1714,1139547611231740086),(1715,16175112368),(1716,9298194954321929101383),(1717,1008923428546789520),(1718,100949475365906288218857486),(1719,13577348635934797389872),(1720,4464621029226359300121),(1721,1085494518957547689),(1722,8892141388778314014750),(1723,26599578134329822517215302),(1724,8966144564796388343986),(1725,1121528814205984944),(1726,9298276032309361516649),(1727,133053390503966),(1728,1139543212178145425),(1729,1139547610761617589),(1730,1139547611097538788),(1731,9187577550176100221080),(1732,1085495067505139857),(1733,139104597450940),(1734,133606166700233),(1735,1139543212044009644),(1736,1121528812259319953),(1737,1089984369185931279),(1738,31133049948876931300982798),(1739,9150620975343235571742),(1740,1135039062660710570),(1741,1035945575932084363),(1742,6715326496793754263686),(1743,124806650757288),(1744,1026919682631073959),(1745,8929151952371149840465),(1746,931005871798895159290219675704),(1747,133605160050823),(1748,123615100178952994481725446),(1749,106393736979063258691002398),(1750,12618036865013211848726),(1751,136903225057464),(1752,1080950781651591198),(1753,14094123083),(1754,8486430102296889712670),(1755,138553968541726),(1756,1121521114201645228),(1757,1035941176207327271),(1759,837768498281513075),(1760,1139547611231748280),(1761,9187564043226314096808),(1762,133056343523430),(1764,133053390700598),(1765,963853886832238615),(1766,7896044219949998620695),(1767,963870386016215063),(1768,1035926881885814886),(1769,1013416031513165848),(1770,3800277003554032631822),(1771,569508638951742760314529570864),(1772,1117019163639873575),(1773,1085495067438088337),(1774,1094500068206264470),(1775,133606300901577),(1776,133605092892873),(1777,711652309847171095),(1778,508960089508667414),(1779,1504245711217672223),(1780,12322888959833657655327),(1781,11437373169657520111647),(1782,411077715929231053555777610326019267510278),(1783,1441187618846277677),(1784,139103389049005),(1785,1139543762806513837),(1786,175929444278332),(1787,2398346975798534291481),(1788,11437247068317056942099),(1789,132506319282349),(1790,968367938397724810),(1791,1008919572671356943),(1792,355810761391726614),(1793,157235464626198),(1794,133055940870240),(1795,292764764185214993),(1796,16711983320),(1797,131954281414705),(1798,9187406391946964574286),(1799,1139543210836107409),(1800,10552501467353203785754),(1801,963857187447382031),(1802,138548666589208),(1803,138554706690072),(1804,133055269281878),(1805,1013427573634023448),(1806,138554707198038),(1807,1288077327485624345),(1808,1135006073687965811),(1809,13960339471),(1810,8523422707027896008870),(1811,124258706997386),(1812,1612345848116297783),(1813,1121530462130839705),(1814,28790497360),(1815,1139547609419391129),(1816,8855256872091256086551),(1817,9150675054829426393177),(1818,9335079446271116304584),(1819,8560329705972183736487),(1820,1445717610041507888),(1821,13960339591),(1822,114363102011531),(1823,963856642188509270),(1824,117570471193471488694116358),(1825,1121530463808970936),(1826,6862958997828122402962),(1827,132505044361386),(1828,13872514559910437388341),(1829,15839371434),(1830,16174915754),(1831,1396207697397170198),(1832,963876433397809238),(1833,226506979418191),(1834,157787502682191),(1835,1589827849979445286),(1836,1121529912375124149),(1837,117570471175457090184601610),(1838,8892357563211104788625),(1839,1139543212379472041),(1840,235852828254225),(1841,15369650290),(1842,1080987062314213425),(1843,1139543212178251952),(1844,9187577559522083152025),(1845,133055269781590),(1846,1396207697464320050),(1847,9187564041576979701936),(1848,1139547610829095128),(1849,355820108717047825),(1850,9150404794861318774800),(1851,927847086018789391),(1852,1139543212379414673),(1853,508966138030972993),(1854,91281500304240868482957350),(1855,1085497268072161446),(1856,9298239962829606625341),(1857,508960089508945976),(1858,166035852754982),(1859,138553498427488),(1860,138550679396406),(1861,3837386676579334406158),(1862,1292601816894603293),(1863,4464548962834684805175),(1864,4316911943906366947368),(1866,1121528813870317752),(1867,75264155639664602150125704),(1868,26296534905579585715617823),(1869,11807051246232075247672),(1870,8707655931444491026493),(1871,133054732910670),(1872,1121529912375025817),(1873,113643491624268673533354039),(1874,13097638688034136662050),(1875,176479200354383),(1876,4169401053257285468208),(1877,9150512902143969075257),(1878,1080962878159519856),(1879,1121529913448792245),(1880,105565599457344),(1881,138551351525440),(1882,1026919682966642856),(1884,138554707198091),(1885,1288061931101593614),(1886,927843788423381007),(1887,138552291049550),(1888,138554706378811),(1889,16913416251),(1890,16913416378),(1891,133057082081485),(1892,111611772813446),(1893,133057014612080),(1894,8855473044873370263623),(1895,9150512885652569923662),(1896,9150422813660022513722),(1897,5030592226601097161536542526013470),(1898,1139547609419407541),(1899,127558852329543),(1901,9298275989428407902297),(1902,1035945575932108939),(1903,10551929455767118389273),(1904,102264246083600),(1905,133053390454808),(1906,9298122867041077305433),(1907,1035952173472145547),(1908,9298253519814017835162),(1909,86445796998760756905500694),(1910,9298276039463033053394),(1911,138555110105268),(1912,9150593986187239162008),(1913,1040449725315760209),(1914,8929151952371149709393),(1915,138555109081147),(1916,138555109621880),(1917,4169401058206027431967),(1918,138552290467918),(1919,138554573078735),(1920,4169401058206027079702),(1921,127008962789574),(1922,138552827338838),(1923,13023838208638473871374),(1924,1040450275608486038),(1925,124258371461259),(1926,1080982122230399088),(1927,69823878775441777262977166),(1928,1089973376486047912),(1929,136355683713144),(1930,9335079440223802351815),(1931,138550948593688),(1932,1080966725309087856),(1934,8855401009271242760281),(1935,7896044216647773003834),(1936,7896044216649652117593),(1938,1094492917622554763),(1939,1117005966950203407),(1940,16980181173),(1941,123157785501792),(1943,8486430117690052501562),(1944,102265185525790),(1945,102264246001680),(1946,133053390389264),(1947,102264782872600),(1948,15680196381248863199246),(1949,9150548933144977547322),(1950,100949475365900790123339790),(1951,8265105217604838694970),(1952,8486466127797655748697),(1953,9298167937122211668057),(1954,138554572169328),(1955,138555109081203),(1956,118761684787223),(1957,1135030814108516368),(1959,73450730070807053285834952),(1960,216195873938554897),(1961,13893156879),(1962,131953878524016),(1963,9150666047630171045977),(1964,136351925076083),(1965,9150593984536695742522),(1966,770200758566076550),(1967,76171182090785102176010374),(1969,118761685704851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568070,get4 s2568070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cba50aca650869 0x285252ecd690cb2 0xecc52e8ee70ab6 0x150439b8729096a) (w 0x1a64107840909b2 0x11d4248848b090a 0x35c1bc837d0c66 0x35d42ed4633929e)) (q (w 0x1bb431180dd1dd6 0x27c435a8a170ce2 0x1cdc3b282550542 0x2ef45c286990e82) (w 0x29fc1fc84090a82 0x147c0f58a930a62 0xdf42e183790956 0x35c4a786330702))) (q (q (w 0x19c434e837483d7 0x17fc301821b05d6 0x16c42da853101ba 0x83c20484d90f3a) (w 0x7ac248848b0d32 0x253c31985c306fa 0x336a0f5c0d706f2 0x15440f58a6d0296)) (q (w 0x146c2d844ab9d8a 0x154425585db8b86 0x1832255c1eb01ae 0x792319c0d101a6) (w 0x79415a86ed994e 0x1d961078d9b09b2 0x17143b2848b05c9 0x29b42da855b0b86)))) (q (q (q (w 0x16c03081470282 0xde41be869900c6 0x35c0f5812f0a7a 0x146c27340638956) (w 0xbac37882051b3e 0x18cc304898d0c46 0x18c06880cb01a6 0x18e25581eb01ae)) (q (w 0x3772069c4631c79 0x303c5634141821e 0xf3c2a841eb8806 0x242018a6f184a) (w 0xbae1d2853285cb 0x2d7a255c05f0875 0x157c2f346f1801e 0x43c66447658aba))) (q (q (w 0x25e413189a6929f 0x25ae781896a9513 0x3362581c08f1871 0xf2c6288cb90366) (w 0x2d4613185dc9663 0x1bc25afc4811399 0x9bc38046f1880a 0x2e9e0c987da96c3)) (q (w 0x2cc2037cde300dd 0x2fde4b689cf080e 0xfdc4c9802903cd 0x2aca014c5910aee) (w 0x137c3e449939562 0x30ae0de8f5e9563 0x6b60d681bb0b4d 0x3232615c1b31855))))) (q (q (q (q (w 0x337447d4c3982ee 0x7141928a3498a3 0x8cc13f4ca78396 0x17ac2d985e70412) (w 0x336e1f384c29993 0x1d8266ec26f0f49 0x98c3804d45828e 0x36f61e78a6e9ab7)) (q (w 0x371e2ad855f0b61 0x212a6f1c41d0b61 0x37544254e93952e 0x3ade3ff8d33110e) (w 0x3b66018802d0995 0x3372773c0730f71 0xbfc65d4cdd82f6 0x3c0e78385429977))) (q (q (w 0x2d0a783c44900ea 0xc4c3dc4f1b8c3e 0x34e2189c8b31a6e 0x17b42f5859b0b8e) (w 0x1e3620d878c9e47 0x2ff2796c41909ce 0x3341704f2f8b36 0x2ace7048ab285c3)) (q (w 0x37927a6c9b9163d 0xf1c4c14f5f81ca 0x3d9620d85e69ec3 0x131c66180cd0c19) (w 0x3da64f081689ecf 0x203a7b5c5c31709 0x19e27b6c803088e 0x186c59a4f6f8606)))) (q (q (q (w 0x25e43428d2e9ee3 0x1e5e0ab87969a5f 0xe3a4bfc97f1111 0x2cf44594f7398fe) (w 0x1ec40ec87a2967b 0x3dde0838bba9eeb 0x2d92680c4a11a01 0x22b442787c91742)) (q (w 0x380a7bcc8a510fa 0x152c6124f7b81ca 0x288e17c8a229efb 0x3dfe25084a51639) (w 0x3e0642d8b1f10a5 0x216a7c1cd15049d 0x1b527c2c8e703b2 0x3944ee4f879e9a))) (q (q (w 0x3e2e2548ab29f13 0x380a7c6cceb009d 0x1d436b49e193c2 0x22243d38e0b0896) (w 0x3e4607289e09f1f 0x1d7a7c9c1d91445 0x3e560e688ff0e86 0x3e4272bc54b1cad)) (q (w 0xbfc4f04f9783b2 0x280c53f4f9981ca 0x283e6cf8a0e9f37 0x200a7cec59b0bcd) (w 0x37d27cfc87d1462 0x81469a4fa1922e 0x31be2cd8c6e9f47 0x1fea7d2cb0b1021)))))) (q (q (q (q (q (w 0x12d2037cdcf00de 0xb7c4cd47858f0a 0x3e9e0ec8a549337 0x17aa7d4c2730b19) (w 0x266a7d5c5c709ce 0x1ee27d6c0d1067e 0x279425d4faf8312 0x203469488589f63)) (q (w 0x7647004fb39176 0x21446ea88ba9f6b 0x384c3d64fb7900a 0x3ee6039816c9c27) (w 0x2d0c74a82c70945 0x138c274870c8947 0x3ef616383249f77 0x320a7dfc1cf1425))) (q (q (w 0x10ea641c135136e 0x45c63d4fc1810e 0x3f16041842c9f87 0x34aa7e3c4510145) (w 0x33b42d14fc9943e 0x3f364de838e9f97 0x5b27d1c2331f45 0x3f3e03882bb8576)) (q (w 0x12c117801b03ed 0x284051816b016e 0x6e158807102da 0x14c01181ef1999) (w 0x5ac128824f016e 0xac435a89f102da 0x8c029867e8097 0x5ac128824f016e)))) (q (q (q (w 0x20c48a893f1c06 0x8be3138b4283ef 0x3336513823f15cd 0x162a7e8cb751481) (w 0x12c1c6458b83f2 0x5a2025c929071e 0x2c606f81230162 0x2dd27e9c41d0b69)) (q (w 0xdf442e4b75888e 0x3f5e0c087d49fab 0xc247eb4fd989d6 0x33040a28d449faf) (w 0x2341bf82e50806 0x3f5c4bc42e591ba 0x111c2a287411252 0x3f6447a82e5115e))) (q (q (w 0x111c36042e591ea 0x186436f82928d83 0x1b7e0c488108c33 0x2d126a2c35b1be9) (w 0x177c21582110b76 0x368c1328b459f9e 0x3514445819d0f6a 0x28e44e086f70fe2)) (q (w 0x233435889150a4e 0x22bc0418de51c06 0xdf443a4da39022 0x3dc42e88f70cb2) (w 0x368c06e84cb117e 0x1ae26d1c81111ee 0x4cc09a8025000e 0x285c0b58fc5016e))))) (q (q (q (q (w 0x3f5e3a087370d6a 0x1fc458f84471bca 0x197c2928531119a 0x2b1c45780831b46) (w 0x368e408883d113a 0x20c58f84471fad 0x4d46d487069faf 0x204432f883d113a)) (q (w 0xc9c32e882c9fb3 0x22fc2a88e2709a2 0x1ed41df83c11c7a 0x10fc228844d1b46) (w 0x1cdc2a08543099e 0xf6c44e88db122a 0x22fc29a8a988cbb 0x3f6407180f50faa))) (q (q (w 0x242c035865d02d6 0x3747eb88af0806 0x204432f883d113a 0x38e29688dd14fe) (w 0x100c32e89691215 0x197c0718de5115e 0x38e46e8a7f1022 0x2b1a32ec4eb0a81)) (q (w 0x243a4b4c3ef07d2 0x18c446490f84ca 0x368e53f888e9533 0x208271ec4491e05) (w 0x5ba781c113021a 0x11b453f4fd79f62 0x3f6e09a8a729fb3 0x1eda7eec5e31025)))) (q (q (q (w 0x31c27efc7d70332 0xac0564c718386 0xc8c18d81109fc3 0x2fec2cc8e709fc7) (w 0x212a738ce0914fe 0x3a4a7f2c7c501d6 0x12243254e9398fe 0x3fa65c18a7e9fcf)) (q (w 0x8bc513856108c9 0x26f45204feb9686 0x10fc3d588a51fdb 0x174466685d31fd6) (w 0x3004117887d1a0e 0x3a541768b430c52 0x173c5ef89d29fdf 0x367c0098011001a))) (q (q (w 0x3fbc5328ccd144e 0x8bc60085610c52 0x1e2c3f440119686 0x29fa009c88110d6) (w 0x361432549d388b6 0x29e26c2c8a917bf 0x22bc32d88670432 0x341c6c2861b0aa2)) (q (w 0x29fa6c2cf2f1daa 0x39c46c24ed59152 0x38b436a4d858022 0x10fc4528dbb049a) (w 0x3dac6878c0504aa 0x3b5410883a70b32 0x38b62e188a914f2 0x38b42a8861b17bd))))))) (q (q (q (q (q (q (w 0x447388d851152 0x267428b85b68023 0xc441068d070b96 0x287430d8605057e) (w 0x98c490420d92be 0xbb42d982111b76 0x341c2cf8bfd0ca6 0x360c00888ad10fa)) (q (w 0x196c43388a914fe 0x16ca490c20d115e 0x196c43389210432 0x341a490c20d115e) (w 0x1f247178e0d1846 0xec46dd82631f12 0x200c1be8c27109e 0x2bbc45688a906fe))) (q (q (w 0x834457865b10ce 0x248443e80110b96 0x1d8c6dd8d4a9243 0x16ec2e585dd1b72) (w 0xba24cec54b1156 0x159c2a08dbb062e 0x24444dc8ddf114a 0xe2437b86ff0a4a)) (q (w 0x98c4ce8d5f068a 0x15442a588ab10fa 0x186c559857b05da 0x24842a8895f143a) (w 0x832174c011115a 0x165453f420d8a9e 0x228a490c6290c96 0x25e467a86f70d16)))) (q (q (q (w 0xa1465b82ed019a 0xdf41a18653109e 0x146c28b88030b2a 0x16d4338837f14fe) (w 0x21f42e583690432 0x219c00888ad1152 0xba410688af0cb6 0x3de426d88a4841b)) (q (w 0x1a2e45187c90a4a 0x15dc34583c513f1 0x2b2c329862703fe 0x341c2cb8bff18aa) (w 0x441748921041a 0xf9c2b8420d9152 0x3aac43e42e99682 0x1a2e13785de8ae3))) (q (q (w 0x1702490c08302dd 0xac41ab81ef00ce 0xe3412880a10bbe 0x1a5c3b18d4512f2) (w 0x1c8450b892913e2 0x83c1bc801c80cf 0x24be497816a933b 0x15121b1c36706c5)) (q (w 0x1cdc321838f0bb2 0x1abc48a89310dee 0x27e61768e828bb3 0x245437b8b371365) (w 0x14243e54b3782da 0x2d0617682f70ca6 0x1af25efc3191d5d 0x194a1aec35d06be))))) (q (q (q (q (w 0x324a1afc64b1f7a 0x2ff613189790106 0x725ffc2631f11 0x6dc1494c2386fe) (w 0x24fc4ea804f05ae 0x6de13189790dee 0xeee2b5857f0775 0x6dc20185f11945)) (q (w 0x3b406186c90dba 0x275412682db0422 0x20ac4bc86f7127e 0x228c0ec85631126) (w 0x29fa0dbc2630106 0x22e42bfc4031216 0x328e32b8c279186 0x244451c81cd0775))) (q (q (w 0x1b3437b86fd0452 0x6e438783571bea 0x20c06186770e92 0xeee131807d00ee) (w 0x245437b8d45184d 0xeec09880ed02d2 0x6dc17a82ef1946 0x2ffc3e5818d0fce)) (q (w 0x224c41588b710fe 0x1ac42881d9064e 0x201404188a31c26 0x741bb801d1846) (w 0xeee1bf8e12836f 0x6244028bff1c35 0x22d407d887f0776 0x21440ec801d036e)))) (q (q (q (w 0x5ac0998e5a81f7 0x224c41588051f6e 0x19e40c081b790a2 0x1a1c0c687e706ae) (w 0xbd417786d50f96 0x2a241288a1305ee 0x20ac45b887f04c6 0xddc42881d90ac6)) (q (w 0xf2613c0fb003a 0x3f1c36b81fb07ca 0x94436a869508a2 0xbbc54441fb84ca) (w 0x284c53383570372 0x1bdc41588b710fe 0x39441328251127e 0x4cc346867d03f6))) (q (q (w 0x2dc449882b036e 0x94436a86871c22 0x394079806f03b2 0x1eb413280fb1f6e) (w 0x20144288563184e 0x6c2288e3e836f 0x63c43f8a891426 0x3edc03781b70fce)) (q (w 0x224c41588b7100a 0x1b5434386950ac6 0x309c3d6826504a2 0x6e07d885103b2) (w 0x1f2c5b2818b10fd 0x398436a418f830a 0x7ee1328251036f 0x6c0fd818f1169)))))) (q (q (q (q (q (w 0x994128893f0dee 0x76407d8c270f5a 0xddc00e401b90a2 0x1f9c17b847c81f7) (w 0x228c0978d30831f 0x2454035808302d2 0x2d9417b86f71462 0x22e442887cb00de)) (q (w 0x21fc1318c23100a 0x249c2df43e581f6 0x11f603580831146 0x8445628cf11c49) (w 0x11f4128824f039e 0x351437b893f0a9e 0x38641f2818d0fce 0x22ec2eb88b90cbe))) (q (q (w 0x98c61188050036 0x32c21f2c0fb10fe 0x115c21c843b07fa 0x1ac04188a30a52) (w 0x201400d88bb1172 0xff61f288c31846 0x115c1d883c1158d 0x2c7c45a447d8a52)) (q (w 0xbdc518468d8a4a 0x21443e5806f0d2b 0x1a344514927900a 0x12c3a0852d08fa) (w 0x224c41588b707fa 0x201400d88bb1172 0x3ec43f82631846 0xa9a1f2c3e51186)))) (q (q (q (w 0x149470e43fd81aa 0x2ca429288b488fb 0x384c02587ad0e82 0x308c40288b707ca) (w 0x21fc131882b1126 0xd6c7df468d81f6 0x149c2a787e7175e 0x11f434688c31546)) (q (w 0x22ec45c8b29116a 0x12c3a087ad0036 0x201445b83e51c26 0x98c41588931846) (w 0x21fa00dc0fb10fe 0x1bc4f043e586ee 0x18fa23ec851100a 0x25943bc8567183a))) (q (q (w 0x34ea346c6e713aa 0x7d43ac4a678d3a 0x1d66281865483eb 0x21fc4fb893515c5) (w 0x10c46b549358c6a 0x2b742bb83b10a66 0x397c0fe89a10d12 0xd941b486bd0b26)) (q (w 0x170c45c86710832 0xf4c01a812c8a67 0x10c46238927095a 0x15dc20b8e130762) (w 0x268412a868915ba 0x397c0fe8207040a 0x14cc45c81c30b26 0x81e00e801b117a))))) (q (q (q (q (w 0x1b3c45a8b590f59 0x30cc53f80111fd6 0xf4e2e185511172 0x29fc233827f1ed5) (w 0xf4c35e862d095b 0xfe445c8417188e 0x9542bd893687a7 0x179c46089f70c5b)) (q (w 0x81c1e98a270bd6 0x201443f85330c1e 0x15442da837f06ee 0x6c45e85c3003a) (w 0x17ac31685e6840f 0x23044fb84ad07a7 0x21fc45c86bd0c52 0x170c33884a90c1e))) (q (q (w 0x15da256c01b117a 0x164c72f81fd1fd2 0x22e41bb8339095a 0x86400d88bd0b86) (w 0x24246004533803a 0x26840e185c31a76 0x12b2316c5510b26 0x12b600e86bd06ca)) (q (w 0x81e2a88533040d 0xe341c7835b031d 0x81c70e418f90a2 0x14ce41b838a840f) (w 0x119c45a8f070f59 0x100c45185290a4a 0x38742e185b107f2 0x81c00d88bd1172)))) (q (q (q (w 0x8241bb84ac924f 0x29e401089a10432 0x81c00d88bd1c3a 0x1d62103c927003a) (w 0x18a46c184210bca 0x22d44de8710895b 0x10fc23384650f5a 0x17b2493c8b907a6)) (q (w 0x166c6e0493788ce 0x6c45e82ed13ee 0x249a60ec0fb040e 0x183c31088c113ee) (w 0xda42e88c191abe 0x81c00d88bd10a2 0x306600e80fb10fe 0x23044fb85c3124d))) (q (q (w 0x2144307861b0c42 0x21fc103801b117a 0x6c45e8d8b01f6 0x17a451b8c448c43) (w 0x28743048205093e 0x249e30d859b1b82 0x355c34485250345 0xdac1bf801b117a)) (q (w 0x3ec310801d06ca 0x164c7c988ba9847 0x249c4608c230af6 0x1af460e838b0df6) (w 0x18841a28365066e 0x214407d887f1832 0x81c00d88bd1172 0x2cb43054621803a)))))))) (q (q (q (q (q (q (q (w 0x159c142854b1732 0x1bdc4ea891105ae 0x27dc45d838b03b2 0x21442cd85930b3a) (w 0x6c45e82071172 0x1b6a2cec87f0af6 0x2e414981cd0e8a 0x76416b82db0ace)) (q (w 0x27542f88c770c17 0x2e6459646db9222 0x249e2c8854f15be 0x152c35e82351a4d) (w 0x76430585670552 0x17c445c89271176 0x1bdc48889d50af6 0x21fc461832715c6))) (q (q (w 0x393211ac3630fce 0x193c3e585030672 0x8d417689f705ee 0x22e4428887f0b3a) (w 0x6c45e8621040e 0x182a11ac345003a 0x1a0c54f863f0c26 0x3ec11a459d9262)) (q (w 0xd8c49a87e6846b 0x28842c988c106ba 0x6c45e801d1176 0x183c2bd86211186) (w 0x167437d435d846a 0x214443f89f70716 0x230c10385f1064e 0xd8e460801d0c42)))) (q (q (q (w 0xd741a2857b01f6 0x28ec20b858c86bb 0x187435e83b10476 0x22e41ae859b0b32) (w 0xb2c103801b117a 0x1b6c37b4235846a 0x214449a8ae30c26 0x18844618207064e)) (q (w 0xb2e43f857b003a 0x1bec36d89311c91 0x6343d687110dee 0xc9c42882cb0fce) (w 0x7431088c3040e 0x1eb2165c87f0af6 0x1f9c494818d0e22 0x214431f89350f06))) (q (q (w 0x21fc2bd86211186 0x22ec2a78d2686bb 0x16762f886fb0b3a 0x1c4457189970f59) (w 0xcf414c86bd0b3a 0x21441ae860f0596 0x18844618207064e 0x21fc2bd801b117a)) (q (w 0x2f409d42cb803a 0x5a40b682d9009a 0x18fc3c186b50dd6 0x2b8c64b86a30cc6) (w 0x4ee1c58c151ee6 0x13400f86130771 0x5b416c82db0c7e 0x24544ea893102d2))))) (q (q (q (q (w 0x1bc09d86f70df6 0x22dc1bf88050596 0xc9c42888931056 0x188446182070be2) (w 0x21fc460857b003a 0x182a09dc0fb13ee 0xd54331868d0efe 0x27dc0ec836306b2)) (q (w 0x164c45d837710fe 0x22dc460813b03da 0x17c419388511056 0x22f431088c3040e) (w 0x4ee2bd801d0036 0x1b644948c97071d 0x2e430582930eaa 0x2e60ec82db05ae))) (q (q (w 0x349c37b854b1a95 0xd5435e838b0432 0x3a940e642cb8552 0x259437b8567071e) (w 0xb2c05c86e713aa 0x764193882b116e 0x193c3c685028173 0x1f2c00d88bd1172)) (q (w 0x288405c82ed05ee 0x230c2bd813b0b36 0x22f410385f10c42 0xb2e00e88510036) (w 0x171c2c6841f048d 0x187435e83b10432 0xf92123c8b90c3e 0x7410382470596)))) (q (q (q (w 0x22f42cc859b046a 0xd0a123c01b0276 0x93410885b50a3a 0x152c2b3875513e2) (w 0xb2e14c8cad1822 0xbd417789f11f19 0x152c2b380b90eaa 0x764193882b116e)) (q (w 0x884139887f1a4e 0x76416586bd1d6a 0x17c445c88511442 0x7431088c3040e) (w 0x82412a82350af6 0x6c45e82470bca 0x153c5e940b98276 0x2e410388bb0277))) (q (q (w 0x228c2018c8e846b 0x1ac1bf88050106 0x24fc11a81d904a2 0x71c13f818f0dee) (w 0x188446188510386 0x6c45e8255003a 0x38420c7c0fb10fe 0xdfc0978e131352)) (q (w 0x1c441ee42478686 0x2a7c37b874b0eba 0x7b4368893f106e 0x84475a89750d9a) (w 0x20ac45b81d9048e 0x1a243d682551172 0x7f42b94247917a 0x81c45d82350a9e)))))) (q (q (q (q (q (w 0xeec50942358172 0x230c3448247068a 0x76443f8255117a 0x188410385f1031e) (w 0x8d407d801d0036 0x2c9445a418f90a2 0x23041768b410ca6 0x1a0c4dc898b05ae)) (q (w 0xeec12886d10daa 0x63c14282991cba 0x3ec43f823503b2 0x81c45c885104aa) (w 0x2e400e801b117a 0x1f2c17b847c81f7 0x376c0c6837f1146 0x17b421f8542831f))) (q (q (w 0x2e400d88bd0e82 0x63c45e423581f6 0x3ec05c801d0036 0xeec128418f90a2) (w 0x740c787ad04c2 0x63e4f8885103b2 0x19343d6861d126d 0xe3417689f704c2)) (q (w 0x63c3f3835b15c6 0x230c10388b910fe 0x2e400d88bd0c42 0xddc11a892901f6) (w 0x151c2f6418f803a 0x6c45e818f116a 0x4ea0c7c0fb0172 0xf9c6bc413b8386)))) (q (q (q (w 0x107445c893b0a9e 0x17a211ac5ed0bd2 0x2e400d88bd0b8e 0x2c3c2dc424781f6) (w 0x153c174877d0862 0x7411a82471276 0x4ec2f685e9083a 0x2e407d818f1176)) (q (w 0x6c45e82070c42 0x760b687fa8037 0x2e626884d70e19 0x3ee42f8a7710b1) (w 0x4ee37b877915d1 0x2ea20c7c65b1091 0x2ec25a83a108f2 0x151439b8a170e52))) (q (q (w 0xadc52b40bb876e 0x48c0f980190456 0x5b4092838f0162 0x81e2348aa283e7) (w 0xe2c133826b1edd 0xfa461b422b871a 0x10ba11ac4390876 0x4a402242479e92)) (q (w 0x10ec0ff80a5004e 0xf0432983f70aee 0x3ab2022c5050b2a 0xe2a094c36506d2) (w 0x24641c541f383e6 0x43c08b876884cf 0xade097891884d7 0xb2e43b82f910c5))))) (q (q (q (q (w 0x25e21aecfa510b9 0x217444588f505f2 0x7042e88a0086c7 0xf96131824c8777) (w 0x11fa1f4cc470021 0x107e25c84bb092e 0x23da218c5251199 0xdfc43a86590a4a)) (q (w 0xb9459487b48877 0x1bfc4dc843b119a 0x222c1c088ef06c6 0x1502172c63506f6) (w 0x1f544dc8b790236 0x28b43c58c910dfe 0x21d429b84a10fe2 0xe0442e82f906fe))) (q (q (w 0xec208dc37b1116 0xd8e5c1856d1eca 0x14c43ea8a2d1921 0xdec44584cb0206) (w 0x10dc2a8811b06c6 0xb942e1837f0c6a 0x29043da436391ba 0x24cc3a084671252)) (q (w 0xd8c45f84d90a82 0xbe446e85c30236 0xdec445838110ba 0x46e1bf8ec505ca) (w 0xdfc1b1c5251d89 0x46e08d88cd0877 0x3b12234c8dd1211 0xdfc23489330b86)))) (q (q (q (w 0x222c1c0885d05f2 0x46c26782e506f6 0xb961bf8ec48237 0xb9446e858f1255) (w 0x363a234c11b11ea 0x15441bf8c471e5a 0x11a617288dd08d2 0x8cc23ccf6b14fd)) (q (w 0x23742a88a791b1e 0x355223ec2e506fe 0x1ed46c986f707f2 0x3e8c233838f0b6a) (w 0x179c17682c704aa 0x3a545a185c30bd2 0x109c23e822f0b1e 0x233417284690022))) (q (q (w 0xdec44588dd0876 0x2c9a008c11b11ea 0x2c7c466422f8d0a 0x37d437f83631372) (w 0x3a0c2c58c5a858f 0x5fc29c88cd07b6 0xb1c5168349068e 0x98c08d88dd107a)) (q (w 0x44477865911ee 0xdec445837f10ea 0x10fc4df411b8ac6 0x23341e087f1158e) (w 0x23741b18a7f0a62 0x46c45782e590ea 0x23bc32c88f704c6 0x222c1bf88750022))))))) (q (q (q (q (q (q (w 0xcac4ba411b86f6 0x10ee49489f1071a 0x22bc234c43f1c45 0x28b458f85431426) (w 0x10ec29888cd0e82 0x196447b826306c6 0xdfc43a801111de 0x23a40ec837b1116)) (q (w 0x461c0885d0236 0x6e208dcbd5117d 0x2684760447d868e 0x389c56385510ada) (w 0x14de069846310ea 0x237406e80f70235 0x323458b89248237 0x100c2da853713a6))) (q (q (w 0x3b142e1801111ba 0x26541968a5e8a6f 0x151e4db838c8a73 0x20c29c832b0666) (w 0x14c407187f08b1b 0x4443a8ec311de 0x11e443a8ec30862 0x21d476188dd072a)) (q (w 0x21d412a858c81c7 0x38c44580111afe 0x237423c8537115e 0x35fa218c8751d86) (w 0x38c44580110b1a 0x23bc13188af10ea 0x14de071888b0862 0x16322cec2d10705)))) (q (q (q (w 0x182e45785e584c6 0x30941a7c403069d 0x237429b86138806 0x5ac1958fa08a6f) (w 0xb92310c2630a72 0x222c43a8ec304c6 0x154421888ef01c6 0x10c4477860b0a6e)) (q (w 0x446bf80e31116 0xddc07142e590ea 0x10c656388ae81c7 0x37d229bc0111021) (w 0x8244d0422f845e 0x32409642098042 0xc8c4d68493019e 0xe9c1d280430a06))) (q (q (w 0x100c48540438b3e 0x1a1610889c28c17 0x98c58f804b0e81 0x39451846898106) (w 0xbdc634468d85ee 0x296052812c8d47 0xfea36dc2111329 0x11244de47118886)) (q (w 0x17d42fd87908efb 0x17ec3948b6c8eff 0x1e465b28a850dee 0x2ff438b805707f5) (w 0x1eb60fb8de70886 0x1d62388c7111bcd 0xc6c6c186290b92 0x20c48e8bda8eb3))))) (q (q (q (q (w 0xbdc16d47e783b2 0x2902428c0e51057 0x228e1308071134e 0x1bdc50b87ad1f89) (w 0x31f23d6c263071e 0x28c40f782250562 0x22d615d89ab1366 0x17ce3aa87830be5)) (q (w 0x22de07b8fb11615 0x111422087050ac9 0x1c164e08965085a 0x22ca45cca610a3d) (w 0x242410a48c19a2e 0x24666f28158842b 0x2e248ece0b1f05 0x105c7e949278cfe))) (q (q (w 0x203c13187fe882f 0x1ec41ad8a7a9257 0x24d644388ed0fda 0xe3249bcf1d1195) (w 0x21f24cbc8891d02 0x22b43f288b31a8a 0x23cc131888e934f 0x26de69688ac9353)) (q (w 0x27de7018a1f1bcd 0x232a500c0831019 0x223a50fcc59173e 0x3aec40a4a218cae) (w 0x234252bc8790fea 0x23b2530c6590a62 0x10b253bc8710cb2 0xf842c54ae98896)))) (q (q (q (w 0x28dc232850e87c3 0x390c74a8ae7094e 0x3ac25c44659ace 0x6ba287c4db094f) (w 0x26ac4034a3781a2 0x229247ec8cb11fa 0x260c3b04b0f8332 0x2cb60a68760964b)) (q (w 0x299c69d82cd0ce1 0x299e0a58b2c859b 0x29fa596ccef12f1 0x13642a04b41874e) (w 0x2db6041804a9687 0x8e25bcc08312f5 0x2b2400942398abe 0x206c43286a4973f))) (q (q (w 0xcb4026801902a6 0x5b405881250246 0x24a435a86a10716 0x39c56a84b70e62) (w 0x4967e0891a8033 0x1120a9c61b0c09 0xea4737404588b2 0x1816005894e88b3)) (q (w 0xbaa1d7c3af1681 0xe947b042eb875a 0x8566b382149237 0x2f922d2c7650b49) (w 0x58477547659c12 0x2b561d38f7e929f 0xfa20fac55503e9 0x71402143e9872e)))))) (q (q (q (q (q (w 0x1d660e587588087 0x34ba092c0090249 0x156c3164b41870a 0x264e70489928c5b) (w 0x18a30bc3870c2d 0xea448d40638c6a 0x12b618d84ac9237 0x151a5d4c4f91b4d)) (q (w 0x369a2a3c07104c2 0x66c3ec4be589fe 0x12dc74886409833 0x308e1bb888e983b) (w 0x1822613c2611f9d 0x2cc30c4c338a9a 0x48c16c82af093a 0x137c07582ff0de6))) (q (q (w 0x1de439886eb0d42 0x26e45ce40b38e52 0x7642be89508247 0x127626c8942855f) (w 0x367a00cc4df0031 0x5b230cc36906ca 0x29f43fd4c459f92 0x316612b81f494fb)) (q (w 0xe2c634c9bb1685 0x36b263bc7ff100e 0x7c1dc4c8f81ee 0x37ac5b18353009a) (w 0x1bac1c58b0b1656 0x25aa00fc9290d6a 0x32d21a9cbcf07a2 0xbfc4a1496b88ae)))) (q (q (q (w 0x247878cb89947 0x337c66c8cf30796 0x242c62b8438995b 0xbdc57f899898af) (w 0x3b9c40a4aff8106 0x32d61db89f69963 0x32de02d805f181d 0x33664888a5d0ac9)) (q (w 0x33be08b810f0379 0x349e403865d1025 0x34b63e1830910ed 0x28666958a19163d) (w 0x34be24782a30c19 0x330a6a5c2ab0771 0x29f44094d55815e 0xb2e16588489aaf))) (q (q (w 0x216c44482f911e1 0x1f144a288889acf 0x220443e8887111a 0x1e7c17f8d529ad7) (w 0x1fec40987bd101e 0x232a6a9c807101a 0x35e640388a517fa 0x361668a8e0b1329)) (q (w 0x1bfa6d6c2f917e1 0x36e6137838d1cc2 0x201a6edc6db0b69 0x3b3c6b84dff9bfe) (w 0x22ac45687c91162 0x203c04188ac9c1b 0x384e17f89449c23 0x28ac3ef835b10f1))))) (q (q (q (q (w 0x124415186089457 0x33f667e851e9c33 0x16d270dca91158d 0x8e42dc483b9076) (w 0x1d3c51742398b62 0x5144104e1d885a 0x3b344564e23828e 0x216407b880c9c4b)) (q (w 0x7140e48f109c5b 0x387c4e54e3f8396 0x1d0435a82e50cb6 0x39462968ec49c93) (w 0x39ac2678e491739 0x39442818ee317ba 0x381462388731c7e 0x38fc7628e510a02))) (q (q (w 0x1e42724c2e50cb6 0x38144398ee301d6 0x140462385031cd6 0x3b144318e5117ba) (w 0x3724172865b1c7e 0xdec6bf47919c92 0x3b141cb88731e02 0x39be2988ec49cc3)) (q (w 0x39ac77180eb1cc1 0x133c71f8bdd0a06 0x196c3c88e491b92 0x14b42808e0505ca) (w 0xec23c8ce3f1d8a 0x3a7c25289691ca2 0x3b2a3c8ce3f0f22 0xfac5638e9f15f6)))) (q (q (q (w 0x362c2dd8e0507e2 0x1a74292857b14fe 0x38fc631864b058a 0xb1676286290f22) (w 0x392671f8a7f1d89 0x15447628d4d1e21 0x3d7c0898d7e9a9b 0x33bc77181bd1b92)) (q (w 0x12247e58dfd091a 0x33be10d8e9f1d96 0x1ac03a80ad1e69 0x39845aa8d169cc3) (w 0x3ad411b8cef1cd6 0x3c4474f84471a9a 0xfd42cf8dc5158e 0x39242ca83f107d6))) (q (q (w 0x1e4471f83631c0a 0x3c0211bcecb058a 0x3c7c6bf837900de 0x3a0c431832106f6) (w 0x194c17282ed0cb6 0x2d5611b8ecb0f22 0xb1a677ce8310c5 0x33ba163c88b145a)) (q (w 0x381473782c70cb6 0x281a163cec50a4a 0x3cd4594807504ca 0x3b8c7af8d7f030e) (w 0xb1c1bc8bef1b92 0x3b2c3c8865305da 0x3b142928e05046e 0xb8a503c2111d3e))))))))) (q (q (q (q (q (q (q (q (w 0xf043298577005e 0x100c4858e270aa2 0x8dc3c8821b140e 0x3b141628f1114fe) (w 0x2d54702421b9c7e 0x29fc1e282e38a4a 0x16d42018e9f1c7e 0xb1478885cb0436)) (q (w 0xb8c7624a079d8a 0x1e4450385771972 0x100c74f8409046e 0x3c442e5821b0b6a) (w 0x3b2a171cec5058a 0x16d42018e9f058e 0xb1478885cb0436 0x111c5684a079d8a))) (q (q (w 0x2fbc77185251c0a 0x3b2c3c88e6b140e 0x16d42018e9f046e 0xb1478885cb0436) (w 0x281e1d98dc91d8a 0x35fc37389c11bcd 0x131c06e810d05b6 0x281c1e381bd091a)) (q (w 0x38fc53f87910766 0x100c74f840907f2 0x7642e5821b0b6a 0x37241628f111d8a) (w 0x130a0dec2e31b8a 0xd8c70246e78a2e 0x100c74f83f90e7a 0xc844bc888a940f)))) (q (q (q (w 0x2f6c07585f91dc6 0x1bac54f82db05ae 0x281c390871b1252 0x7640de86e71cd6) (w 0x1e446e482e31b8a 0x16d42018e9f1d96 0xb1478885cb0436 0x218a0dec2ed1d8a)) (q (w 0xde416342e392b6 0x100c74f8ecb037a 0x3c442e5821b0b6a 0x194c1768ec5058a) (w 0x3c7a0dec2370f22 0xfdc74f8541077e 0x1bfc21f84471372 0x1494702838f1f9a))) (q (q (w 0xb9432d82631d8a 0x8dc765879105c6 0x82c18f832305da 0x3b140de83af0762) (w 0x8dc3298e3f1ca2 0x305c1c741bd8f22 0x38142a187411252 0x2e14602843f04aa)) (q (w 0x29fc1d385991a1e 0x6f41cb85c305c6 0x6f67628e3f0f22 0x2872105c2550429) (w 0xea41d281bd188e 0x171c04c421b8b32 0x11643298d0f040a 0xea41d28501040e))))) (q (q (q (q (w 0x21aa11bc21b0b32 0x10a443e42c594c2 0x1cdc4948a17071e 0x2182163c5430e82) (w 0xb1c16244599912 0x10fc6f0820f14ba 0x28445fd85e707f2 0x26475a823f09ce)) (q (w 0xea40de82ed040a 0x29da11fc2550b32 0x1d468b842d172a 0xb162a18737142e) (w 0x1ee40de8d371166 0x17b411f8652858f 0xea41d3896914ca 0x8fc41446e78b32))) (q (q (w 0x2c4c5bf87090986 0xe940de848b17ba 0x8fe2cc83a9074e 0x174c2368d890131) (w 0xb123c8c599074e 0x19643d288670892 0x83c162c1bd058e 0x34942cc86e7047e)) (q (w 0xe44329423f8f22 0xe9c4b48a650bda 0x367a163c5990752 0x37847b38c6f1f52) (w 0xb1400d848b17ba 0x1e4411f8379058e 0xe9411b853b1a4a 0x86c2cc83a9074e)))) (q (q (q (w 0x29743954237837a 0xaf4692820f0c12 0x133c28284fb12d2 0x2f7c325864d166a) (w 0x166410d82370c3e 0x2fac29d421b837a 0x2a8c5e68909094a 0x8de0e5861f0c96)) (q (w 0x2640e48c3709cd 0x8dc3268215040a 0x24246364205837a 0x8142b08237894a) (w 0x14ec2108f64840b 0x192c5518bcd0c3a 0x8160de82051c12 0x187c1d88f2d0131))) (q (q (w 0x166c2ae81bd0c3a 0x2b243e2423f840a 0x336437b8737071e 0x9fc0698c09041e) (w 0xe442a5821f1fc6 0x3cb45cc8e4d04aa 0x29dc2cd857b0f1a 0x15745518d250b1e)) (q (w 0xbb410d81bd040a 0x218c52087a4841f 0xe4472e83130cb2 0x10fc2f582bd05da) (w 0x1cdc3a9871f0a86 0x33641fc85650dee 0x6c54988b914ba 0x1e2426380d10b8e)))))) (q (q (q (q (q (w 0xb8415e82df1336 0x121461e86090a96 0x15ec327820f0762 0x163c53b8bcd0b36) (w 0x8142ae8aa31a4a 0x83e10d81bd047e 0x267453b8a5d0f09 0x30240308ad908ea)) (q (w 0x39342a5821f00ca 0x24241d884e71732 0x133c2528215186e 0x15ec2ae858f041e) (w 0x81610d81bd040a 0x83e53f855b1869 0xe5c29889d114fd 0xdd2102c21b040a))) (q (q (w 0x1e1c5018ce90642 0x29fc10781cb0392 0x186c31a85250a62 0xaf46cf420f837a) (w 0x3f920a9c153135e 0x12d425d893716a2 0x1d4c488872f0ec6 0x232210dc3b70aca)) (q (w 0x152c10d88e715f6 0xc4418d820d057e 0x2b1c23a8a0f1cb2 0xfc41f58153133a) (w 0x2b2c2bd8ddf0b2a 0x6f430d8a1d12be 0x3ac3ce421b8752 0x8fe452884f0f92)))) (q (q (q (w 0x24a439b85410025 0x1f42162c7310e52 0x2f2425b885901d6 0x8fe28c823f058a) (w 0x2fcc0a984750a2e 0x14940de81c317be 0x3444cd415385da 0x8fa162c9af0a3e)) (q (w 0xafc2d482c508ea 0x54c5078315063e 0x25a44ce8d8705da 0x363428584fb07e6) (w 0x8142e5821b099e 0x83c1d481bd0c36 0x2a920a9c5250b76 0x54c6af421b8916))) (q (q (w 0xdd20a9c531037a 0x6f4507831f02ba 0x201a0aec66f0d3a 0x21ac3f48edf0702) (w 0x1bfc48a89b90a82 0x267428284cf0dee 0x2ec25c423f89f6 0x21f449182c5888e)) (q (w 0x3dc44b48729110e 0x222443d881f0e6e 0x8fc1c58013173e 0x133c17681bd0be2) (w 0x4e27d899d0a0a 0x4c3e28ba30f99 0x7041b9836f064a 0x133c285850502ba))))) (q (q (q (q (w 0xd1410783a9040a 0x54c337869d05da 0x2b1c741820c8027 0x5763e987c50f9a) (w 0x15942ee84431f29 0x8341db82631ab6 0x2b2446588c9158e 0x1bfc4888a391372)) (q (w 0x17c41c586f70dfa 0x6f450e857b0cbe 0x248c39482c4847f 0x136c5638737041a) (w 0x267c40f88871592 0x57411f888910f6 0xd1432f82050be2 0xfac1f8859505da))) (q (q (w 0x2b2c507836f0442 0xea4337869d0c36 0x377c4ce852502a6 0x6f40098a1d041e) (w 0x2c7c3a6856482bb 0x2b1c2a5820d1246 0x22244cf8887057e 0x6f450e857b0cbe)) (q (w 0x38940358704847f 0x2b446b889b11ce 0x2b1c1068a1f088e 0xb162a0854309a2) (w 0x26e416289611191 0x1bdc37e86ff1222 0x15ec2f8823f0716 0x152c4ce8525143a)))) (q (q (q (w 0x2b1c10681bd057e 0x8146ef815d062e 0xfc42ca82ed068a 0x8ec50e83f507d6) (w 0x2b2c507836f0482 0x19bc34e861b0026 0x54c0de820f0752 0x37041f9895e8027)) (q (w 0x4e0de820f0026 0x287c0c68f210fb1 0x26742a18ac90a82 0x216c481884e82a7) (w 0x4f428f838107f2 0x12d4073847503ca 0x285c394850f0972 0x136c29d8ac90e6e))) (q (q (w 0xe9c1d282050a7a 0xfac1f88ac714ba 0x6f42ca8ddf133a 0x35520aec0131e2e) (w 0x17c425d841f08ea 0x103c5a6420f837a 0x83e392870b041e 0x62405f8b2b03c9)) (q (w 0x112c39187a5083e 0x1ad438f8bd1105a 0x15943aa8753081e 0x219c1078749039a) (w 0x6f42f8886d10e6 0x8fe25d845907b6 0x2ab42258faf03c9 0x103c35a871f17a2))))))) (q (q (q (q (q (q (w 0x7342b287550ea6 0x22cc3fa820f0e92 0x8fc32c88e311e6 0x17c44f584b909aa) (w 0x116407583db037a 0x145c306420f933a 0xbc416c8b0d050a 0x7340ea874b0d02)) (q (w 0x15942b4854b0aa6 0x1cb43758965120e 0x1164075820f0e62 0x267410281bd0be2) (w 0x792107c0130a4e 0x1ad44a7823f8702 0xfac1f88ac70e62 0xac40aa87e08483))) (q (q (w 0x1a9c34f81210602 0x27435686af0076 0xe040f2819f129e 0x1c9420f80bf016a) (w 0x1d243a586810d22 0x154c0e681d303b6 0x17c448385650ad2 0xde478b83db037a)) (q (w 0x3b843dc403b8976 0x382c4cb8d19016b 0x269c4a781e50312 0x244449486b50ec6) (w 0x15ec120803b0eaa 0xfac5638a5d14ee 0x8842ca8ddf133a 0xfc42cf861f0132)))) (q (q (q (w 0x8fa01dc1bd06f2 0x83c01d80e781ce 0x3c5c0ae8d250a4e 0x297453b857b040a) (w 0x26741f583f1158e 0x26411085951bbe 0x4c0de87710c3e 0xccc3d2403b8b3e)) (q (w 0x265c48e816b15d2 0x27c435a871f134e 0x382c3aa87531252 0x13b2090cd1503ca) (w 0x12ec25c8155892e 0x1ccc09680dd0482 0x73414a874901b6 0x61409085650a96))) (q (q (w 0x18d429e85270332 0xf6c1d382050be2 0x29dc1fa83f30af6 0xfac1f88ac714ba) (w 0x187c2ca8ddf133a 0x1dc41bc803b023e 0x1e9a06dc1bd0026 0x1d0434b804b0146)) (q (w 0x63450f8e0b0a86 0x76c3a48691007a 0x15a42a981cd03a6 0x17c448289070aca) (w 0x28e1bc811f07b6 0x28c3a989b902a5 0x5e469281e50dda 0xe9410280db0a76))))) (q (q (q (q (w 0x297453b857b074e 0x26741f583f1158e 0x6f42ca80131bbe 0x290c25d40a38076) (w 0x6140bc853a81b7 0x19ea090c3a7074a 0xccc05f82ab10da 0x5bc16e84bb034e)) (q (w 0x1ad4375872f04a6 0x1d543a981f113e2 0x1bb414185691d16 0x2fe0f280f703b2) (w 0x54e471865910d9 0x28c22c8121017d 0x187c04c82210076 0x2b1c4ce8a5d0ee2))) (q (q (w 0xfac2cf8ddf14ee 0x17c42bd859507e2 0x29da01dc013037a 0x28e2a5854f0aca) (w 0x2fe444844710f9 0x29744ce84fb11f5 0x4860de83b31276 0x194a0aec4091749)) (q (w 0x111c4b741798076 0x3c5c692899d15a2 0x5e4285850509f6 0x3afc01d8121040a) (w 0x39c25c41798026 0x3c5c4ce87370e52 0x133c28584fb0a82 0xec0908d250ca6)))) (q (q (q (w 0x39e009817908b2 0x194a0bcc5010ca5 0xec0bc80e712d2 0x16d201dc3a50752) (w 0xa942ea83811c8a 0x168c06881c30382 0x121425486510c12 0x2f342a783b11172)) (q (w 0x39e2018b0d0ab6 0x122c54e8f5d098d 0x2d242da8b1700ca 0x153c07384210836) (w 0x792073c403161a 0x2bb46158145056a 0x2c5c0358a9d025e 0x133c48482351842))) (q (q (w 0x2c342ad854f01ce 0xec10281bd0806 0x3e2a073c0131a4a 0x26a44df41db894a) (w 0x395452b420f911e 0x111c107837b0dda 0x1fd475f8d2512de 0x19644728bcd0cb2)) (q (w 0x4c07382050076 0x160412f8c5a841f 0x9061bd8862847f 0x24a43ef88791a8a) (w 0xad64b78b1f0e82 0x2672120cae30481 0x2c2c06e812f1bba 0x116475e8de502d6)))))) (q (q (q (q (q (w 0x1ad443781bd06f2 0x3afc6928b1f0e82 0x1a2443142c583ca 0x219440d8153058a) (w 0xb1e0f28ebf1a4a 0x3afc692896f056a 0x39c107886f179a 0x39e01d8013040a)) (q (w 0x12942548adf1565 0x8140de853b090a 0x4c4728aa3179a 0x32c0688648841f) (w 0x122c6048a9d1856 0x2e2c6258b170b6a 0x2ae40248252856b 0x3a419783310652))) (q (q (w 0x8fc11082db05ae 0x116478b884703b2 0xde418c8321063e 0x1aa4375878b111e) (w 0x2c7c3a0892913e2 0xbb432c88a102a6 0x2e2c53b82b51d7e 0x83c20084210836)) (q (w 0x2a8c3fa8d2501ce 0x8144b781bd179a 0x126009865911ca 0x116406f83171e2d) (w 0x1e403f8e5b0cfa 0x79206fc16b177e 0x19e43dc80df02f6 0xd24137826d0372)))) (q (q (q (w 0xe2c1c7832d068e 0x196442288a102a6 0x1ad4494844705da 0x79206fcb1f0e82) (w 0x116478b8f5f02fa 0x37c44783790642 0x14ec692865912de 0xec1d383a5040a)) (q (w 0x37e0098ebf0092 0x14140de859517ad 0x3652107c0df0092 0x1ee448080750896) (w 0x79211fc1890316 0x2a944ce823f1fb6 0xe94472820512de 0x12475f803b05da))) (q (q (w 0x196406f85270fea 0x4c28b820f14ee 0x5d455681e4847f 0x37416c86e90d0e) (w 0x12401d82ed047e 0x196406f85270fea 0x66478b423f8026 0x27a44fb87b901ca)) (q (w 0x223a16fc3310cb2 0x6241bd87b91ce6 0x191c09082df03ca 0xa1419783290c12) (w 0x6f41fc8517047e 0x3afc01d820512de 0x196400980df0092 0x2a940b88a9c847f))))) (q (q (q (q (w 0x112c6ca899d0916 0x6243dc826500ea 0x2394102896f037a 0x37c75f83a50cb2) (w 0x4c1078a770092 0x23ec4ce4171847e 0x37da11fc3b314ba 0x6644478f171456)) (q (w 0x4d45ae87b9033a 0x8144b7817103ca 0x196429387f51d7e 0x37c282820f047e) (w 0x5c60de80130092 0x285c3dc807515d1 0x3a6c0f286f70312 0x11641bc888f0bca))) (q (q (w 0x1414107823f02e2 0x6f475f80df0a4e 0x1964102801312de 0x37e024803b05da) (w 0x295c44789170f15 0x27343fa8c390726 0xe9c32c88e50a4e 0x242c035803b05da)) (q (w 0x4c06f84030092 0x3d4226892682e3 0x150c2a081370272 0x24544dc816b02da) (w 0x1cda107c6f70dfe 0x1bc6948ac902ae 0xde419084591e2e 0x5841078979111e)))) (q (q (q (w 0x196442288a102a6 0x55e4ce806b05da 0x23c54984911391 0x55c0f2813d0122) (w 0x31840b88d250a76 0x37c20189691216 0x1241d283a70076 0x4c4b781bd0cb2)) (q (w 0x12446154049840a 0x37e0478a930122 0x10b44ce84fb047d 0x2c7c39b8a171a2e) (w 0x1ac06f8ebf088e 0x55e2b1896f037a 0x1d044948cdd071d 0x5c60be8863163e))) (q (q (w 0x5c60b8860b10cd 0x1cdc09083f90e31 0x29dc58f859516ce 0x5c406f81571d7e) (w 0x6f42978bcd027a 0x124437820512de 0x39c17680131a4a 0x1d04494824082af)) (q (w 0x5c643c8ebf163e 0x24406f81451855 0x25bc0de8171011e 0x115c2a781da81bf) (w 0x3234239890b161a 0x21bc10281bd0806 0x5c40bec0130092 0x25bc0ab87df01be)))))))) (q (q (q (q (q (w 0x4c6928049040a 0x2b2206fc0e705da 0x26740358b0b1296 0x100c4b48c611216) (w 0xc8422c82c51e2e 0x34940f281bd06f2 0x37344a68ac882af 0x36cc6224171933a)) (q (w 0x31845898ebf138e 0x37427d81bd0916 0x6f40b8848b154a 0x37c0f2820512de) (w 0x21bc5e6852f1a4a 0x5c60098f170092 0x1fc05786a5177d 0x207406e844700f2))) (q (q (w 0x5745528b131d7e 0x6f427d848b18c2 0x219440d820512de 0x54469280df03ca) (w 0x1244378bcd0a5e 0x1340f940798026 0x24a435a86a115b6 0x373478f8ac90e82)) (q (w 0x3c5c0b88079133a 0xbb4432881b02a6 0x55c4318d2503ca 0x39c06f886f179a) (w 0x124009820512de 0x9b405e867a82e3 0xe2c1c782d906aa 0x323205ec9290dd6)))) (q (q (q (w 0x2c7c2a18867087e 0x1ad405e816883b7 0x267407b81db0e82 0x6f42f8806b00f2) (w 0xbb443c881b02a6 0x55c4318d2503ca 0x25bc06f886f179a 0xc5c22c8049040a)) (q (w 0x4c19180990442 0x1e607381710636 0x5b44ce80dd0435 0x1bdc4bc40bd9616) (w 0x116403c80bd122a 0x55c4318171062e 0x25bc0de852f179a 0x794176886f040a))) (q (q (w 0x4c02480e701be 0x122c0658aa480f3 0x3c7c54e881d0842 0x100c0458087056a) (w 0x1e9421f832102ae 0x15040ed886310ce 0x2b8c58f8b290a86 0x25bc0de86f70e6e)) (q (w 0xbb443c886f040a 0x4c69280e701be 0x1e602480790fbe 0x2f44ce84011539) (w 0x55e0b5812f1616 0x377422c83171b99 0x4bc06e815702e3 0x21bc0de816b02da))))) (q (q (q (q (w 0x12407380df03ca 0x1e603c89150026 0x1e4035817d058d 0x124102896f01be) (w 0x182c37640798026 0x3740b840df80d6 0x5ac0b680bd025e 0xec06f81e5037a)) (q (w 0x1e44378aa30a46 0x48205ec0130092 0x3afc5748d190af6 0x33946eb804501cf) (w 0x67419084590f4a 0x1bdc571886306f2 0x1ac448a8a391382 0x8144b780df017a))) (q (q (w 0xbb429387df10f2 0x4c03c8aa30076 0x182a022c04910de 0x28e407340bd82ee) (w 0x218c57180670dfa 0x21e440d81530316 0x3afc22582650fbe 0x3afc03a81890f4a)) (q (w 0x1140c487a5017a 0xbb4293820512de 0x4c03c8aa30076 0x21ca009c04910de) (w 0x9545d9403b888e 0x7140e48098808b 0x2cec19d40498396 0x19643fa40798c3e)))) (q (q (q (w 0x60405a40bd8fbe 0x1e603c823881bf 0x12d468e8d611c59 0x39e25a8db5096e) (w 0x2cba090c26319ed 0x8b20abcd6f1322 0x12ac554417187be 0x365a0bbc3bf14ca)) (q (w 0x5f66bf8013006e 0x133c26c8da71339 0x3db404582b2837b 0x6f47698b53088e) (w 0xde43ff826300c6 0xdc40680131026 0x201c407817d1afe 0x163c11b8be6806f))) (w 0x76e2be897282fb 0x8161db80f70505 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,16241647730),(9,2039994),(10,657604719695413264),(12,460550267830307604527801688089),(13,14362787926),(14,10552357352159087607822),(15,71946777681974904421364665488796540957),(16,139104395854000),(20,72846304000435343800713398),(27,594278926377564255995145650206),(29,8855274878243026100282),(31,75263602025642968384438417),(33,9187568535829147361433),(34,6530584299639910391837),(36,16913309882),(37,1072086299601892661888010149902),(39,11143175525098584375334),(44,972895730301067431),(49,1035928528602734689),(50,114363102224523),(51,55663714483390753588366095309953179662),(52,1085470326144606353),(55,963870386419859479),(60,1121529913046286504),(75,113260302041231),(76,1135009372759752872),(81,108208159109021977254101062),(82,65288783350142316842197135),(88,86448526675474818955157523),(89,849264348114804446113095409689),(90,138550948528144),(92,123314123386405015691821122),(93,18943588268311194510422012578941386775),(94,138550948626460),(95,8855365002463449587776),(97,14942159955973921456143),(98,12080865429),(105,132505043869835),(107,9150666050926625734753),(109,12618482758210296528918),(111,1135009371350310928),(113,16241926258),(115,846820507706706249576388157522),(125,931005871429744064899861381174),(126,113262180851790),(128,139104864895004),(133,133606300901530),(136,1026919682631098536),(141,599232802117798418224710410263),(144,1657452763561164865),(145,1932106369059192911),(146,936862535235387531),(148,9335133469124001595504),(157,124528251687765581851271193),(160,8966144558747664728211),(169,16912957541),(170,103972048137830297382748184),(171,36574175493948582075613232),(172,927821796849270862),(173,62871116281940435107168392),(174,133605092466827),(175,12684796050),(178,36572035410387666129330190),(184,386577385977468426903657640628926820884506),(187,72846193315469501341966475),(188,9187523509180333392056),(190,76171514204273961842016456),(199,102266796138550),(214,74962256293718157952106630),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,166583595704337),(220,14905419600110310195234),(221,92918531571846),(222,8965955363578688839769),(223,99515601338502),(230,23757471843),(237,299615645461887276137289482254),(239,10847144912192706764806),(242,138550948642846),(243,100066833784966),(244,126456052383911),(245,1026934527917342874),(249,29233222134314316329596799643072931737703702249482),(250,277330306866150144393750085666),(251,124836680667683414369124383),(253,508960086757089294),(256,9150422813659485626426),(258,31435871731116144759070751),(259,132506453811409),(260,139104395853993),(261,16175013937),(262,9335174016365330169934),(266,16175014064),(267,1342104577746755594),(271,102266125508746),(277,960738189015586725194300145681),(279,4169450602749730758716),(282,1026940026012426382),(284,124258371403944),(289,1135039063399170237),(290,9150548930945954291766),(291,100953275899578734174461966),(292,1441187618644877327),(307,2398346976348290105366),(308,123616834470152191827386402),(309,8855405529915917942896),(312,7121262966551994310710),(315,927841589400092687),(320,1139543210836074669),(321,3837386676579871416342),(323,1360119526280503334),(326,1085495068646301872),(328,11289920813158069854226),(329,11289920815357093109778),(330,133605830877331),(335,1117015867252736089),(338,837769598330101906),(339,1089971177462849682),(343,4464621029226292109337),(347,176482018385942),(349,216195873938522126),(351,1139547611231699126),(353,133605831139509),(356,1441218405574606903),(357,9150449853955188408377),(358,5132063721132078088643744392986760),(361,950361788171845811),(369,133053793386560),(370,16241868914),(372,8560329705974331482318),(373,16980385997),(389,1441218405574451217),(390,2434136757675242939008448914014232),(391,9150404801458388541468),(398,8966158068998334627974),(413,1121530463943147702),(422,1441220604597854256),(423,125359493865611),(424,7084252354570109820987),(425,74962256293718162582790279),(430,86447125146319662665621518),(431,75264192533143952200892568),(432,1139544861982597307),(433,16242188474),(438,1139535513248047272),(465,14499591248083033849922),(471,2072789),(474,436896997912944662),(476,282270278373146871828672757766),(477,9335169526511208628397),(478,12027736550504451858438),(481,936862535436583047),(489,72846488431799449416114232),(491,1035947225669755014),(492,1134993427491946520),(494,7302553929377092452842147573727270),(496,297137347494756763937762803746),(498,1360149214235279398),(500,9335174030110702010446),(502,7416487435122425118868),(509,181424519471114),(510,1089987120515678387),(522,4612122915974116933661),(523,14027432106),(527,103375628089502813068115986),(536,1089985472321437774),(539,9335169527061703049402),(541,15975344274332178636848),(551,86445280471873255691771918),(555,1026937277300465809),(556,138550948839478),(562,75264524642103368145567896),(563,1085492868750647441),(564,13892198415),(569,8855446075510126411918),(572,139104396017840),(574,1000285777286429109445917474850),(575,1522279351851835410),(580,8597218685024632193230),(589,1013409982387240984),(590,544999333096513592),(593,76171514204273961841918163),(595,12617969311017995788313),(598,626472924403030996824612020377),(626,8929233021562488823895),(627,13557440685),(631,1026944424662982860),(634,968389382498336903),(640,1121521666642092236),(641,1121521666105114777),(647,12618009843414642122777),(648,1117015867454570648),(649,819754099772031030),(650,74961665925842512922214550),(665,1012731670813146649329471389730),(666,1026940026482163865),(667,16241279006),(668,2398342468351354462222),(675,292766963208503313),(678,16645005501),(680,16242229475),(683,2535581007851665260734022372622370),(684,4316799350066922192914),(695,133056142303399),(696,9150512907648506642489),(703,139103523430542),(705,2454431560583041301546289728946210),(706,1445717610041311280),(707,9150449805020680085568),(708,13282160193960348811304),(709,297137347494716231541116469282),(710,355820108649988127),(718,105565599809591),(720,1117024664621465768),(722,9150670557827942711496),(723,9150666051479267508390),(734,255045873673483131460744527882),(735,1135039062660997324),(736,307042076661049923723839471650),(742,112713499369645),(745,1121528812594897041),(746,1135039063399170220),(748,86744892178375571109584952),(749,139104396001435),(753,9335174030106943537182),(754,508950192964722719),(761,130568453148416927244681254),(763,7626953570371634206016490371997718),(768,1121529912039489715),(770,1035946125621125267),(773,13893181582),(776,13872496542212319518776),(777,125359493865658),(779,4237311745521332736409722774967755296869851170),(780,1139535512979595432),(784,4169256927071811354638),(786,127004197142558),(790,9335142504913243177129),(791,9335169527061702738093),(792,1135041812513849524),(793,133605830647955),(814,193522167455769),(816,37783396483986388673036368),(825,14351864145614343323654),(826,8486466158039661658246),(827,14499438098204019736582),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3449143),(834,6309146804614532038670),(835,3514655),(836,279804675603010478815031083039),(837,13577312604387119996945),(838,2398324453952106733582),(841,3481873),(842,19647073926775658361569294),(844,9150679567770338803846),(845,1139544311891157173),(847,3449113),(848,3547417),(849,2398324455051618361358),(851,3416349),(853,1292595222442278960),(857,9150593972441799458873),(858,3547423),(859,14647165183078376472610),(860,217711624732730),(861,219910647988282),(862,963869287847886934),(863,222109671243834),(864,4169401058206027399182),(865,3186983),(866,3186987),(869,3350827),(870,292766964349485094),(871,1085497268072161425),(873,3481903),(875,4169432579003291844622),(876,3186995),(877,770141926640009230),(879,1089994814613504030),(880,1589801458478759958),(881,132506721067057),(882,36572404367797584891527182),(885,3547447),(886,1135020368278568975),(887,2629947),(888,1089988771460898955),(889,13872496542762075086873),(890,80273610948675),(896,4169432579004432842800),(897,3187043),(899,224308694499386),(900,1121514518809747640),(901,14942313105852063088706),(902,15052993570294320398402),(904,827043686792081226203111088138),(905,3187019),(910,2951834876848101343246),(911,3514703),(913,3187027),(916,3383639),(919,3514711),(921,3318105),(922,711649014735487006),(926,100949475365906288218857546),(927,238046347968526),(929,3252579),(930,3285347),(931,1035908187906162790),(935,2941263),(936,1400676665629884454),(940,9335174025160148033689),(941,2434166482744992868098160277864488),(944,1089951383434608754),(946,1135044011537268952),(947,24763965520),(948,1080944184179867760),(949,3023201),(953,1819518576525467666),(954,157782737469454),(955,1116972981198831736),(957,1896081971361808440),(958,176478126465041),(959,4464630027627306311705),(964,1026919683100868776),(965,1441187618846343197),(967,10588822942266880737311),(970,3416445),(971,130881457249631660283256854),(972,1121530461929537689),(974,7453178213453494149142),(976,1544778107864006670),(982,279798327746274774686032478239),(991,684627416971264024),(1011,31133455808771750302711839),(1020,133605831123122),(1036,819735405792378934),(1038,837749804301860922),(1040,864771402066083904),(1042,2914918868503522131982),(1045,11437274089914821189654),(1046,14315123807345938333762),(1048,1008886590141939808),(1049,927827845169397776),(1051,123617277192009961460531234),(1053,10589340918900083785776),(1055,9334917296341820801196),(1057,4464621029226359300152),(1059,1135006073687965820),(1064,11437274089914821238809),(1076,238051851247672),(1105,292764764655050769),(1114,2028401910101469566813092402282506),(1115,3210102802481504575502),(1116,9298167931629888307354),(1120,827020116169886806623438635022),(1149,133605160050886),(1150,594278924532700649603031285774),(1151,1639378441399271468),(1152,105562780868657),(1153,12322934001327489499206),(1156,15302598865),(1157,113813011112078),(1158,111228259602855062919766096),(1159,1360149212691685393),(1160,3383655),(1161,2941249),(1162,3383583),(1163,2629919),(1164,510075427069897516046136631318),(1165,118210990121095),(1167,9150621011627119288416),(1168,1288072926217846806),(1169,8486466157489234174016),(1170,770202407363797126),(1172,3547457),(1173,1080969474288787486),(1174,2941215),(1175,2398328957551734112270),(1176,3449209),(1177,72846488431799447537066040),(1178,623991300118711864744724389910),(1179,8855446079355061403737),(1180,9150593986187708997784),(1181,133606233923782),(1182,436897546729127984),(1183,3383599),(1184,3247018815222519611406),(1185,544999333096521784),(1186,36574175471427284128694297),(1187,4464634536726706651192),(1188,13872496542763753201752),(1189,2892063),(1192,4464580488031405129753),(1193,1040450275608510671),(1194,3579064711049407315982),(1195,36573843430029008950460454),(1196,36574286196931022469922886),(1198,8855148803293056737310),(1199,1139547611231617208),(1201,4464634531777360625712),(1202,3481959),(1203,3579064711049407315990),(1204,14564319433),(1205,8412683688093565460615),(1206,972895730972352647),(1207,138554572750960),(1208,8412692695292820635790),(1210,1360143716006101034),(1211,3023151),(1212,175929444278328),(1213,189172077151043598),(1214,216193674915266577),(1215,8855301932278463569979),(1216,508963939007791121),(1217,8412683683694915035271),(1218,124523824041332732282282032),(1219,1094477525801844870),(1220,1013423728900579470),(1221,11437526296992653131814),(1222,623996742240588290207226445958),(1223,118211527385238),(1225,76171514204273412018995400),(1226,216195873938554894),(1227,96723363809152957745594416),(1228,1288059732078305294),(1230,14362820694),(1231,105561438552128),(1232,139104396050640),(1233,111610899841052),(1234,139104395804842),(1236,1135039060378615857),(1237,216193674915266574),(1238,1121523864993988761),(1239,1139547611231568050),(1240,139104396001482),(1241,2398346971950243561486),(1242,1121530463808848073),(1243,1080977173152120881),(1244,3514721),(1245,2892097),(1246,21542740048),(1248,3481935),(1249,2951834876849242325006),(1250,19261038672),(1252,1134987379708313724),(1253,12281397278),(1254,1026944424327389391),(1255,1040449725382910154),(1257,1139543212178415823),(1258,3383607),(1259,36574286156372784414244886),(1260,4464634531777360658488),(1261,11843201539279130247199),(1262,2398324453952576495638),(1263,2810167),(1264,2914837795464362057750),(1265,3449175),(1266,2810143),(1267,3247018808625449877526),(1269,188030850195478),(1270,18438295717155610424459286),(1271,1292563332980850710),(1272,3547439),(1273,238047488950286),(1274,2810191),(1275,355825057190371350),(1276,833228059980718145),(1277,9150593984536427307062),(1278,2892119),(1279,3579064714900986707990),(1280,1035914782559559695),(1281,16980418748),(1282,16309330098),(1284,118761685434515),(1285,7084265876919165763648),(1286,436893149622222862),(1287,76473745663674068514472104),(1288,133606502359210),(1289,292766964349452302),(1290,8892357580805170086086),(1291,3383631),(1292,508960089509019662),(1293,9298280537558256320614),(1294,1139547611231748312),(1295,1080987069696835665),(1296,138551350943808),(1297,1042418959786412277015595376678),(1298,3247018808625449869326),(1299,1121528814205984976),(1300,8855364996965891448886),(1301,1135009371148263485),(1303,13208413754460270542886),(1304,2398328957551734079502),(1305,8486340030308973068315),(1306,16711983288),(1307,806238351946498182),(1308,3481969),(1309,13557538989),(1310,1135039063399211180),(1311,1040445877024596103),(1312,175926222979089),(1314,10335445067),(1315,1008925627905581208),(1316,19262021729),(1317,864792845160382608),(1318,68916704763853643288092822),(1319,1026938926702100680),(1320,968387732895285383),(1321,113808983597127),(1322,2029367051181713702926),(1324,1693488165703065656),(1325,13872496542762679066649),(1326,9298194954326089850951),(1327,292766964349485070),(1329,1116976274834137143),(1330,1085492868750647503),(1331,1089973924563828850),(1332,1612345298024710199),(1333,1085497268072218825),(1334,15167873163),(1335,13893157006),(1336,15167774859),(1337,3209985700644520189978),(1338,13577348635934461796369),(1339,138553901662310),(1340,139104396001450),(1341,292766963208470545),(1342,7084369466306188484638),(1343,16980410568),(1344,4169450606597081743374),(1345,118211057508499),(1346,4169256924874063159318),(1347,2398346976349900914710),(1348,508942495779176462),(1349,8744526868602383892494),(1350,132506722107441),(1351,108208048433055081740124230),(1352,125359426773199),(1353,14094557338),(1354,131951059542065),(1355,1116998270905163831),(1356,74961887183172657987985472),(1357,1013428127551529110),(1358,133605092835482),(1359,3449191),(1360,1040449725315760270),(1361,15302664392),(1362,1026938926634991766),(1363,1026938926635032726),(1364,1085485721589465289),(1365,1026937277166215368),(1366,1288061931101593622),(1367,75264598474125008059359414),(1368,7600743172038122463310),(1369,9187577558973267247304),(1370,14094393483),(1371,1085491219147604166),(1372,2028404386284037923462673126735878),(1373,132506722107585),(1374,3579060201952221806617),(1375,1040449725516931207),(1376,1035911480870232088),(1377,133605160050838),(1378,16309305557),(1379,13960339654),(1380,193520556761113),(1381,136905573990569),(1382,118211594494102),(1383,819734300642762767),(1385,1080982122229792827),(1386,126458267345102),(1387,19261038680),(1388,14094540954),(1390,127007620407462),(1391,134156727935186),(1392,2066283061724846407694),(1393,1441220604597829661),(1394,4169401058206027431950),(1395,1121528813870252208),(1397,1040449725517127830),(1398,114363102093451),(1399,16980394189),(1400,1099011914909311159),(1401,15167996043),(1402,4169401058206027432006),(1403,1292563883072307222),(1404,2066283061724846440470),(1405,508966138500882511),(1406,3247018808627060531226),(1407,2914878330610928312345),(1408,1585333595798102089),(1409,114363102126219),(1410,1504311682318065678),(1411,4169450606599229603919),(1412,238054669541398),(1413,1288077325875011598),(1414,138554573078730),(1415,927825645609418830),(1416,4612122915974116999197),(1417,118761685926023),(1418,113813011087441),(1419,114363102478471),(1420,968389382498762887),(1421,132506252337287),(1422,8486475169637500305608),(1423,193521630584911),(1424,8486466158589753508040),(1425,194065882890254),(1426,4908907689728908343665829107286130),(1427,13577312604388260962369),(1428,193521630584849),(1429,1288077325875011610),(1430,4169256925424154722342),(1431,13208413754460270772294),(1432,8523368657784717525126),(1433,1121523315976634537),(1435,8194341087530390353072911863169038),(1436,1121523315976364201),(1438,9298086840439994327101),(1439,8966162581944348033224),(1440,62263849160760001726783544),(1441,193522167455831),(1442,61151262410712380121186711337651281934),(1443,16443654333),(1444,1035945575999725773),(1445,1121529911972389045),(1447,9298276039463033012434),(1448,1657386792527921217),(1449,4464634540575601393744),(1451,436893149622255630),(1452,436892599530545169),(1453,914284055972012049),(1454,4169319983513908494353),(1455,8412728725739375567055),(1456,4169432579004432842769),(1457,11437373169657520209951),(1458,1441214007528054809),(1459,9298253519815964197066),(1460,118211594018951),(1461,118761685827607),(1462,1072086300081512520750874247199),(1463,127243907144476693860114454),(1464,13892698183),(1465,86749319824808420141703193),(1466,1445717609303179343),(1467,1589819052812550214),(1468,355807462856843286),(1469,1085494518957547718),(1470,1085494518957662409),(1472,1094507216106086601),(1473,132506990485703),(1474,132506990485680),(1475,1085495067505336465),(1476,76171477315283916290687186),(1477,133606502359242),(1478,931043344219167655751412547668),(1479,1139544311555875029),(1480,1139544311555596466),(1481,8296332496021207130562548075782162),(1483,86871082917903),(1484,16175087821),(1485,932325396946477086),(1486,1585329197751664719),(1488,21542740056),(1491,1013396787307986972),(1492,1094498418938814599),(1493,1504313881341321230),(1494,1441220608087564344),(1495,127008761258150),(1496,238054401105946),(1497,3579064702804949336093),(1498,72846488039968137544212536),(1499,118211594469399),(1500,118211593429015),(1501,1040450275608019079),(1502,1139543211306008777),(1503,436893146400636950),(1504,139104395927753),(1505,36574175471427284195794969),(1506,133605092442251),(1507,1139544311555645621),(1508,12618036865563303231567),(1509,9298240001318688735419),(1510,15302459549),(1511,1040450275608092807),(1512,6774572421017909044438524787998786),(1513,1044962122311057576),(1514,8523422700980246069390),(1516,132506319446221),(1517,13208332681419566997559),(1518,1121521666105204940),(1520,1040450275608289415),(1521,8560329705974532849870),(1522,1121529912307687559),(1523,76171514204273961842016472),(1524,9298280542513911234761),(1526,138549068783646),(1527,1121523865061171353),(1528,1441220604597854264),(1530,129757540229307),(1531,1040450275608494287),(1532,136904500322521),(1534,4169319980766807277599),(1535,4169256924873257902105),(1536,1139547611097399465),(1537,1085481323207401670),(1539,1602473784304346536324238242103311),(1540,133605092581515),(1541,15237406969485557424159),(1542,1288059732078313497),(1543,1026935627563204762),(1544,1121529911972421813),(1545,1139547610224992471),(1546,1441220608355999797),(1547,136904768684089),(1548,1135030814108516376),(1549,13097638680886774136866),(1550,511841506800300719987525046715560516452374),(1551,1085495067438227601),(1553,138551015473216),(1554,124258371453066),(1555,292757067603820561),(1556,1589832798117167152),(1557,1135039057291722886),(1558,67707852753721205614714937),(1559,9335169526510806311126),(1560,1040445877025063113),(1561,1117026312345067698),(1562,134156727894231),(1563,125358889853128),(1565,1094493471136735379),(1566,1121529913046376658),(1567,133604220297363),(1568,114363102503110),(1569,1121529914053157080),(1570,34155733428288628411514894),(1571,1139543212178481356),(1572,1085495067505270953),(1574,851282596369686674),(1575,1585333595798167632),(1576,73450766964290252902662348),(1577,5132066196407472442726687203328169),(1578,1121523315305160857),(1579,8744783628215493673102),(1580,277330306866150151540777033762),(1582,13577348635934461657136),(1583,8966090515553747280019),(1584,1094493471136932041),(1585,1139547609419415733),(1586,1121530463204966609),(1587,136904768684225),(1588,176479737225303),(1589,1139544312226742453),(1592,1135041812513890473),(1593,4169432588351825379376),(1594,13209463093723271061574),(1595,554655171868907976035106488350),(1596,116009685147786),(1597,972895730904776839),(1598,247605539200120032794440384522),(1599,1116992773347090489),(1600,28991823952),(1601,2398342468350616248334),(1602,133606166577322),(1603,8412683685340961161351),(1605,1441220604597764125),(1606,13960339598),(1607,103366957998188231465033759),(1608,544988885588344857),(1609,176474837827598),(1610,123615100291544634567647238),(1611,14315123796898967068706),(1612,14905419607257672720418),(1613,7637771781922016583734),(1614,157788039553111),(1615,133605831155925),(1616,240186967199489090452912824335),(1617,4464634536726706446361),(1618,133606166700245),(1619,1121522214183026840),(1620,73450766964290802591318220),(1621,73450582312183234219262006),(1622,69823878815974173909311670),(1623,62871780391747587306209334),(1624,9297870661063897899023),(1625,9298276039463032750258),(1626,3800421135787424473110),(1627,1026935627428520075),(1628,972895730300936330),(1629,571996609764109550677863374870),(1630,1026940026146586778),(1631,98416425255046),(1632,1026934528051200142),(1633,8966135548799832473746),(1634,8486470663288824971407),(1635,8486470663288824971398),(1636,8892393617298837471376),(1637,133605831139506),(1638,1121528813870252205),(1639,8966135551548611543186),(1640,1040455772025569414),(1641,8892339564757392293904),(1642,1026938926634582166),(1643,968361341193633816),(1645,972895731106586825),(1647,8523413693780991590534),(1648,15168299178),(1649,837756402579759239),(1650,1080966174814453809),(1651,13556883499),(1652,15369437304),(1653,11031603344631304355874),(1654,128107534688406),(1656,15168282794),(1657,127008760782983),(1658,8523422700980447428758),(1659,1657452763561164848),(1660,1040450275608436886),(1661,118210788769881),(1662,1089988771125084306),(1663,3210026235790281293849),(1664,16309199026),(1665,1035951071812124711),(1666,1121528813870399654),(1667,927840490828922958),(1668,1040445877024710791),(1669,1049465171377447046),(1670,9039449580055466311736),(1672,138551350526011),(1673,1013412180471005208),(1674,113260302041103),(1675,12322888959833724805134),(1676,13577312602188029493265),(1677,3800425643785433899033),(1678,12617969311018801094687),(1679,4169428067157796921366),(1680,7600896314770914394139),(1681,8855274911783164182555),(1682,138553499009120),(1683,12987624843755017977881),(1684,3209985700644520189966),(1685,12322934001327489499150),(1686,9150422813657874776121),(1687,1094498968694907027),(1688,125358218363022),(1689,927847086958313487),(1690,1089970077414260850),(1692,810742502202261534),(1693,9335169527061367193780),(1694,864790096045736000),(1695,193520556695569),(1696,8523413693231168536710),(1697,133606166544550),(1698,1441220607819128861),(1699,133606233923750),(1700,13208337187767973437495),(1701,282270278373169389826809610246),(1703,1080977166776803345),(1704,8892375604000980631728),(1705,5030631862445970836599073125040158),(1707,9150449851754554531870),(1708,73450730012249808406995078),(1709,508963937866752056),(1710,125359426838743),(1711,1139547611231781052),(1713,65289927304997658451706002),(1714,1139547611231740086),(1715,9150666030035837517881),(1716,9298194954321929101383),(1717,5030631862445970944704155878948920),(1718,100949475365906288218857486),(1719,13577348635934797389872),(1720,4464621029226359300121),(1721,1085494518957547689),(1722,8892141388778314014750),(1723,26599578134329822517215302),(1724,594278926303651131075743645738),(1725,1121528814205984944),(1726,9298276032309361516649),(1728,1139543212178145425),(1729,1139547610761617589),(1730,594273485620954057567325380634),(1731,9187577550176100221080),(1733,139104597450940),(1734,133606166700233),(1735,1139543212044009644),(1736,1121528812259319953),(1737,1089984369185931279),(1738,31133049948876931300982798),(1740,1135039062660710570),(1741,1035945575932084363),(1742,6715326496793754263686),(1743,124806650757288),(1744,1026919682631073959),(1745,1026930679089168448),(1746,931005871798895159290219675704),(1747,133605160050823),(1748,123615100178952994481725446),(1749,106393736979063258691002398),(1750,11806479223652350386231),(1751,136903225057464),(1752,1080950781651591198),(1754,8486430102296889712670),(1755,138553968541726),(1756,508960088569380881),(1757,1035941176207327271),(1758,127007485706375),(1759,837768498281513075),(1761,9187564043226314096808),(1763,1876170),(1765,963853886832238615),(1766,7896044219949998620695),(1767,963870386016215063),(1768,1035926881885814886),(1769,1013416031513165848),(1770,3800277003554032631822),(1772,1117019163639873575),(1773,8707772956305996857358),(1774,1094500068206264470),(1775,133606300901577),(1776,133605092892873),(1777,124258841370826),(1778,508960089508667414),(1779,1504245711217672223),(1780,12322888959833657655327),(1781,11437373169657520111647),(1782,411077715929231053555777610326019267510278),(1783,1441187618846277677),(1784,139103389049005),(1785,1139543762806513837),(1786,175929444278332),(1788,11437247068317056942099),(1789,132506319282349),(1790,968367938397724810),(1791,1008919576832638991),(1792,355810761391726614),(1793,157235464626198),(1794,133055940870240),(1795,292764764185214993),(1796,16711983320),(1797,131954281414705),(1798,614090803521155593099473961025),(1799,1139543210836107409),(1800,1080977170870697999),(1801,36574175471427284128686105),(1802,138548666589208),(1803,138554706690072),(1804,134156727574675),(1805,125359426756806),(1806,299615645461855750389538013198),(1807,1288077327485624345),(1808,1135006073687965811),(1809,864778550032515136),(1810,8855473096552094556231),(1812,1612345848116297783),(1813,1121530462130839705),(1814,8486322015906839584791),(1815,1139547609419391129),(1816,8855256872091256086551),(1817,9150675054829426393177),(1818,9335079446271116304584),(1819,8560329705972183736487),(1820,1445717610041507888),(1821,13960339591),(1822,436892599530430478),(1823,16242221242),(1824,117570471193471488694116358),(1825,1121530463808970936),(1827,132505044361386),(1829,15839371434),(1830,16174915754),(1831,1396207697397170198),(1832,16242024634),(1833,226506979418191),(1835,1589895470011703334),(1837,117570471175457090184601610),(1838,8892357563211104788625),(1839,1139543212379472041),(1841,15369650290),(1842,1080987062314213425),(1843,1139543212178251952),(1844,9187577559522083152025),(1846,1396207697464320050),(1847,16241868957),(1849,355820108717047825),(1850,9150404794861318774800),(1851,927847086018789391),(1852,1139543212379414673),(1853,508966138030972993),(1854,91281500304240868482957350),(1855,1085497268072161446),(1857,508960089508945976),(1858,166035852754982),(1859,138553498427488),(1860,138550679396406),(1862,1292601816894603293),(1863,4464548962834684805175),(1865,1116998272919207993),(1866,1121528813870317752),(1867,75264155639664602150125704),(1868,26296534905579585715617823),(1869,11807051246232075247672),(1870,8707655931444491026493),(1872,1121529912375025817),(1873,113643491624268673533354039),(1874,13097638688034136662050),(1875,176479200354383),(1876,4169401053257285468208),(1877,9150512902143969075257),(1878,1080962878159519856),(1880,105565599457344),(1881,138551351525440),(1882,1026919682966642856),(1883,569514684835354546158457716758),(1884,138554707198091),(1885,1288061931101593614),(1886,927843788423381007),(1887,138552291049550),(1889,16913416251),(1890,16913416378),(1891,133057082081485),(1892,111611772813446),(1893,133057014612080),(1896,9150422813660022513722),(1899,127558852329543),(1900,118761685377159),(1901,9298275989428407902297),(1902,1035945575932108939),(1905,133053390454808),(1906,9298122867041077305433),(1908,9298253519814017835162),(1910,9298276039463033053394),(1911,138555110105268),(1912,9150593986187239162008),(1913,1040449725315760209),(1914,8929151952371149709393),(1915,138555109081147),(1916,138555109621880),(1917,4169401058206027431967),(1918,138552290467918),(1919,138554573078735),(1920,4169401058206027079702),(1921,7932964730244871307328),(1922,138552827338838),(1923,53331616153617),(1924,1040450275608486038),(1925,124258371461259),(1926,1080982122230399088),(1927,69823878775441777262977166),(1929,136355683713144),(1930,9335079440223802351815),(1931,138550948593688),(1932,1080966725309087856),(1933,9187573055923462799541),(1937,75264524538501884481355806),(1938,1094492917622554763),(1939,1117005966950203407),(1940,16980181173),(1941,123157785501792),(1944,102265185525790),(1945,102264246001680),(1946,133053390389264),(1947,102264782872600),(1948,15680196381248863199246),(1949,9150548933144977547322),(1950,100949475365900790123339790),(1951,8265105217604838694970),(1952,8486466127797655748697),(1953,9298167937122211668057),(1954,138554572169328),(1955,138555109081203),(1957,1135030814108516368),(1958,235852828254287),(1959,73450730070807053285834952),(1960,216195873938554897),(1961,13893156879),(1962,131953878524016),(1963,9150666047630171045977),(1964,136351925076083),(1965,9150593984536695742522),(1967,4169401053256614141977),(1969,118761685704851),(1972,2066283055127776673814),(1973,139104395796656),(1974,8855364983771751915550),(1977,11807033199947460124720),(1978,1035927979517337616),(1979,1040450275608043655),(1980,594278926303804300747912970318),(1981,1288072927828500505),(1982,111063157784675),(1984,12987588814959610028086),(1986,1080990366620844071),(1987,166583595704399),(1988,2398324453952576544793),(1991,72542633375177581198311462),(1992,2914837795464362057753),(1995,3800385094344746721305),(1996,4464467880447393914905),(1997,16980181180),(1998,1121528814205796521),(1999,510089330454440614311525269518),(2000,157787502420028),(2003,3800277004654282457102),(2005,132505111445677),(2006,12416606363),(2009,569517102317950776764696772622),(2010,3800385093794521145366),(2012,1288072926217814033),(2013,123314123386405014953541657),(2017,972895730905047175),(2018,1504246261309030431),(2024,3579064711051689263121),(2026,133053457252406),(2027,26297162157915291007500302),(2028,1139543212178415761),(2030,9335137963375833579550),(2031,1117016410699268112),(2032,62871485216815312027091079),(2033,9187505471138766872729),(2035,75264635318065312367788238),(2037,76473745654671270729228504),(2038,436893148682584081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3652107c24501f5 0x223210dc07504ca 0x886444888718ba 0x21f2116c61b1595) (w 0x4ea11bc7e50696 0x66c037413b89be 0x9067128afc847f 0x1a2a159c22d141d)) (q (w 0x98c2ef42b58896 0x204c26f87bc858b 0x150c0b88540858f 0x1bdc39b838d0716) (w 0xd2c35689150d4e 0xb860058d5885bf 0x19e2188c5f117d1 0xbbc17a8c97050e))) (q (q (w 0xc4e0788df8850f 0x12943048fad0c9d 0x2994607861d090a 0x18ca18ac40308b6) (w 0x3ce435843178a9e 0xc667dc844900e6 0xec218fc52d188d 0x1dca190c4a512d2)) (q (w 0xb6452d86110186 0x1bac49889990162 0x1d0439c86b50d42 0x207c43d80e50cba) (w 0x212c44687c509d6 0xffc50a436f9d26 0x3c241e5853509e6 0x3fc083882086e7)))) (q (q (q (w 0x84104827e86eb 0x12440a28a928723 0x1b3a1c9c87d1416 0x10bc44489230b86) (w 0x388a1cbc4271a56 0xfce54e848b16d2 0x153c02e8cf30129 0x109c1f98923190a)) (q (w 0x1e9c224806b141a 0xfe471e40959102 0x220403587a7012a 0x222472e8f6a812b) (w 0x377443f84d915ca 0xa6e442829b019a 0x21fc1cb874f17b5 0xe5c7818ddc872f))) (q (q (w 0x18342a5854f110e 0x29fc14d83811096 0x4c32c888d111e 0x147c1fc837f10c6) (w 0x2144108e230922 0x1ac44280950112 0x218a042c3931102 0x14f44cf865906fe)) (q (w 0xdf40094085810a 0x256425888d0113 0x7aa14dc37f0025 0x133c4b48955025e) (w 0x212a1c9cac7087e 0x28e458582210112 0x382c3a0873b0d6a 0x100c0f58c030a86))))) (q (q (q (q (w 0x23ec43f8ac7087e 0x221470d88810726 0x4bc4e2816a8443 0x220421f82210727) (w 0x1ac70d808b158e 0x350c04287ff110a 0x21fa1cbc02f0062 0x255468b84cf11f6)) (q (w 0xfce0b586b11382 0x32207c48b16d1 0x30447d580c5007e 0x150444684cf0026) (w 0x316442851f1686 0x2f2445b84d90129 0xfe43e280c508ea 0x11243d38de9157a))) (q (q (w 0x1cdc1f9843f017e 0x1ac448a89e31382 0xb4035816b0d5e 0x221c43f80850ffe) (w 0x350c207892310fa 0x2561cb802f0062 0x2e41fd87a11791 0x4c2c340b98e2e)) (q (w 0x345c38d89e31792 0x325409c80b90882 0x22dc425837d10c6 0x2e640f887b1106) (w 0x1cdc0b684b10a81 0x10bc3908a170d6a 0x31623a851f07f2 0x1ac04a812f0172)))) (q (q (q (w 0x21fc04287ff002e 0x103c491887d110e 0xe5c01780311a86 0x1ad41be844e812b) (w 0x10bc32c872110c6 0x1ac28f83f9133e 0x267a05cc40f10fe 0x212c1be88630cb2)) (q (w 0x149c67143f3916e 0x4bc57e884b06fa 0x1ac1f984750172 0x2204207887f0ffe) (w 0x15ec3818c748887 0xf7c55183f7105a 0x270468b843f081a 0x1abc3588825153e))) (q (q (w 0x125c05c816d025e 0x17c403584750962 0x9c43d8883110a 0x2204443887f0ffe) (w 0x248c04a8443099e 0x2141cb887d081e 0xfcc01780311a86 0x1ac1cb8923012a)) (q (w 0x103c43f80850ffe 0x9e01780311a86 0x25602d813f1041 0x21f401384270135) (w 0x147c02f80b99526 0xe5e0138095010a 0x2a621f9c06b116d 0xfcc221c84b0112)))))) (q (q (q (q (q (w 0x12bc3ff80271246 0x110a227c8810ac6 0x21c11083b3116e 0x20842938881089e) (w 0x2541cb84750922 0x2143ff802700d6 0x161c4cf40958ac6 0x278c32c84b50026)) (q (w 0xdf44318ebb0d5e 0x8841d988b71096 0x2143ff806b010e 0x11d404a87e10ac6) (w 0x345a110c05f0a3e 0x1ac41fd89c1081a 0x1c5c09a8ebb104a 0x3f5c07780f50cfe))) (q (q (w 0x1ffc40f887b026a 0x22dc42543978fc2 0xe5c431837d0887 0x11d4110887d1246) (w 0x1ac023805f0a3e 0x158c25780850ffe 0x124405c4221812a 0x21401382211042)) (q (w 0x267c5a1888c8173 0x245439b86590026 0x1ffc03588631d76 0x16c410814b0fc2) (w 0x21401380950172 0xc5c549809a812b 0x153c53888210922 0x2140138095110e)))) (q (q (q (w 0x33418b8ddc812b 0x153c5388ccb1042 0x25443f8027110a 0x19644b48da28173) (w 0x32c4318ac3198a 0x221402d88210296 0x25443f848b004e 0x17c04d40b98172)) (q (w 0x122c05c8a9d1526 0x9c042809510fe 0x21c4d28e0a810b 0x370a02fc05f00ba) (w 0x2566828d7b03fa 0x2e6230845f1c15 0x7f62d88a8b0b71 0x8866528d8d0761))) (q (q (w 0xe5e6f0841b08e1 0x115c1e18aab162d 0xf0e1bc808b110a 0xe9c6988bcd19c5) (w 0x22c44283c3089f 0x20841bc837d0702 0xdf417143c386f2 0x382c6ed447186f2)) (q (w 0x33045328c57025e 0x9c2018b17089e 0x1c41be888508e2 0xde41c087ff0f4e) (w 0x9e1bc88210786 0xf0e13080710095 0x11c6476835b0fd9 0x232224bc4d90969))))) (q (q (q (q (w 0x12ae45d88eb189e 0x3a72258c07703e5 0x13561c7838b04aa 0x69c43688650095) (w 0x27c449e824f065a 0x15043a086b502d6 0xccc195854689db 0x18822b4c5390aa7)) (q (w 0x21ac29c85818666 0x3d5a2c3c8cb100e 0x16062768f5b0b02 0x257440787671219) (w 0x161c2c08813101a 0x204a2c0c06b152a 0x26e45a188770a72 0x204a2d1c24f0daa))) (q (q (w 0x171e3db88770aa6 0x24f4276832b0ff9 0x13b62d185c709b2 0x201c3d7856910d5) (w 0x171e2078c868ad3 0x14ac308c38119c5 0x371c5328c0f06fa 0x116e2018b1708b6)) (q (w 0x187e32188690f05 0x1432323c26318e5 0x13d2286c4a50b8e 0x24e4288849f022e) (w 0x414286449f8112 0x2241f78549093e 0x24454a8568820b 0x29fc305845d00d6)))) (q (q (q (w 0x24454a84ec893f 0x29fc305845d00d6 0x9c22d8089093e 0x3f0c4ce80090016) (w 0x33f2082ca91020a 0x39bc201800b0c22 0x7ac0488ce2893f 0x45c1e68c87131e)) (q (w 0x4160828e6f093e 0x127e18484df0c3d 0x4161be81051c75 0x15a2286c1170b8d) (w 0xc454a8e1b09da 0xc6035808b0122 0x8441c08f5103c9 0x315c05a85b504de))) (q (q (w 0x38ec201896f08ae 0x26740188d31025e 0x2c762850d004e 0x116c1be80890012) (w 0xe042274511820a 0x9c4ce80310a22 0x4141be8ec50a1a 0x116c044800b0012)) (q (w 0xc62018dc6804f 0x9bc4f94027804e 0x14fc79a81cf0e82 0x3b2c21f845715ba) (w 0xf047198a15158e 0x25a4031806b1662 0xd8c53f8e050c16 0x3c4c17184030a52))))))) (q (q (q (q (q (q (w 0x9c1bc8ec51c7e 0x2652082c37d0026 0xeec01b80d71cca 0x1ac04284e708ae) (w 0x1494305821f124a 0x4c013837914fe 0x153c502821106fa 0x4bc20184a9052a)) (q (w 0x18243078a93028a 0xde08282a10922 0xdc77781c7043d 0xdf400984910c12) (w 0x9c0d781050542 0x4160d98ce0806f 0x153c2da86691319 0x124414a84030c12))) (q (q (w 0xdc08282a10026 0x24a137c02706fa 0x315c1c08ac708ae 0x15442948a7f0782) (w 0x38fc20185b50b72 0x9c01b826f1d8a 0x3c2467e403786fa 0x3c305896900b6)) (q (w 0x1ca425a426f880a 0x15441378a7e85c7 0xdf47628e3f069e 0x16042d1426f806e) (w 0x149402f85c30b0e 0x23c043806b0026 0x2674202805d0b6a 0x28c31b866680bf)))) (q (q (q (w 0x1ca44888795096a 0x21dc43c86f70df2 0x2f45158c83071a 0x349470d85270766) (w 0x79405a826109da 0x11d44ce85bb00be 0x21428f8ddd0b6a 0x21c047805b00ba)) (q (w 0x153c202801300d6 0x146455340a3869e 0x28c69884391b36 0xdf41bc834f0a9e) (w 0x371c1378037080a 0x16d201bc037080a 0x2a4a032c40700ca 0x3092051c0cf0196))) (q (q (w 0x100c1be80270366 0x17a013c0370146 0x182c4b4808518c2 0x371c1a7854f14fe) (w 0x154c45a405f8806 0x9840f28c27034e 0x2d4035808f010a 0x153c0238edd1b36)) (q (w 0x54c2018dc7069e 0xeee5df8d2484df 0x4bc576843f1522 0x9bc08a8a9d03ca) (w 0x3741be837900be 0x9c2018dc7006e 0xfbc02c8adc80bf 0xf2c4e7805b03d6))))) (q (q (q (q (w 0x15fa02cc4031542 0x154402c8cfd00b6 0x9c1a7805f1d8a 0xdf42018dc70146) (w 0xecc1f94027806e 0x1667768b12806f 0x17e3a089291759 0x250a137c49d0a82)) (q (w 0x25e202fc54100be 0xf0455143ef96ea 0x101e6268c3287e7 0x116e66884c11985) (w 0x391c1ff8fab043d 0x3124329421f88aa 0x120c58e43ff8b36 0x2c72273c3a709e2))) (q (q (w 0x254446744ed99b6 0x15d2278c8530f9a 0x6dc487450d8b52 0x303417f8af6836f) (w 0x10fc71d451181ca 0x152621f89c48a7f 0x1d822a9c2a91a69 0x3fc0838a6f010e)) (q (w 0x136445f83cb1e12 0x25e22b4c8f5099e 0x38c44583091742 0x362c47b457589d6) (w 0x15fe30783450cc6 0x15d447789431922 0x222c3ea830909d6 0x12c44cc457581c6)))) (q (q (q (w 0x21740bd881101ca 0x23dc58887f10112 0x222c46d889d107a 0xe3c12a8d8101c6) (w 0x12c6071888b11ba 0x222c25882f71fa9 0x1c1a258c01301c6 0x39ec33282310d02)) (q (w 0xc0442e8027115e 0x25e45b28df5060a 0x1ad435084b111de 0x20f42a087411252) (w 0xc9c071888b11b6 0x92442843058026 0x217440882f71332 0x1ad4375837d0022))) (q (q (w 0x4c071888b1252 0x27841d984308493 0x39447481d90506 0x204417b857b0b1e) (w 0xffc008885d06be 0x1f54071888b06fa 0x154432f8efe8023 0x22bc3858bf70d7e)) (q (w 0x444778b1f089a 0x9243a08543087e 0x138c27284e9117e 0x4c1938305099e) (w 0x1f5429e88db113a 0xb92008c57511ea 0x31c474a424986fa 0x2684525827f1c86)))))) (q (q (q (q (q (w 0xa0e573858f199a 0xb9618484eb1fa1 0x222c182c2f71fd9 0xf2c474435f81c6) (w 0x143c12888bf03b2 0x2b1c64683b300d6 0x24fc394835f087e 0x217417b8a410dee)) (q (w 0x9843ea88af004e 0x38c44580110f6a 0x222c224830486bf 0x23d40098fd501c6) (w 0x222c3da844905ca 0x1f54008835f01c6 0x32340ec8e848023 0xa0c474808910ba))) (q (q (w 0x290437b893f04c2 0xa0e3da80e31116 0xb962018aa91545 0x1f5446e84df117e) (w 0x2852182c011119a 0xd7e1d383c10a1a 0x21741d984a7117d 0xc140138ac705ca)) (q (w 0x1bdc394828311ea 0x1f543da88dd1482 0x233422f80e31116 0x9c42e42838022) (w 0x222c3ea828305ee 0x92442e428381c6 0x222c182c2f705cb 0x84448785368863)))) (q (q (q (w 0x100c16285bb0b6a 0x1bdc37e893f1472 0xa0c47784311482 0x38c44587d50f6a) (w 0x85c2e18ec28507 0x1c5c16286cb11de 0x89c2da83fb0b76 0x8441fc80570822)) (q (w 0x1a4c127842b0142 0x1bf449f8a171472 0x222c1308a410dee 0x22bc6c9830501c6) (w 0x222c3ea87b50506 0xc143ea40a181c6 0x23a2141c0e31116 0x1ac12881d907e6))) (q (q (w 0x9c6468ac710ba 0x98400888cd11ba 0x1bdc49f80a1087e 0x38c44582831482) (w 0x1a3429b40a18f6a 0x1ed4071888b04c2 0x1f540508d9305ca 0x21747bd86de8143)) (q (w 0xe3c37b89150492 0x23343ea80e31116 0xa32141c0a10022 0x2b1c55180a707d6) (w 0x233446e846f191a 0x22bc053c0a10022 0x3dec42e42838506 0x2b8c37b89150492))))) (q (q (q (q (w 0x6240c988110fe2 0x8447b80a7115e 0x2334237828304aa 0x38c44587d50022) (w 0x35745b540a78142 0x380c3d688bf0766 0x237444e883d1c3e 0x23bc4bc86f7122a)) (q (w 0x1f5400888cd014e 0x28436f80e31116 0x2042141c011119a 0x21740c4806b0d1a) (w 0x22bc2308027191a 0x29c47782630506 0x222c3ea8011119a 0x1f5418280a101c6))) (q (q (w 0x27a008c0e31116 0x85c0da8227007a 0x1c33b86c70d1e 0x8c05b81330d26) (w 0x297c2a38a130dfa 0x23dc1ad838d1366 0x320c551852507b6 0x20443da807104c2)) (q (w 0x6440c281990fe2 0x222c46e889d107a 0x8e008811f01c6 0x236c44e883d0d11) (w 0x38c4458023119a 0x23dc4948d44807b 0x11742a18a7f0e82 0x8c46688dd087e)))) (q (q (q (w 0x22fa04fc0e31116 0x123423a80a1916e 0x2ab2053c3b31526 0x15a403585d90236) (w 0x23d42a8862105f2 0x21d40098613026a 0x8c466801111ba 0x9c42e80e31116)) (q (w 0x10e208dc03d115e 0xf44578403013e 0x1d840538ac6813f 0x22c04380a914ce) (w 0x217408d809f00d6 0xf601e88af004e 0xf43f8818d0021 0x27e07f8372807b))) (q (q (w 0x29e0118b431199 0xd3417c8fd510e9 0x29c3a08929071e 0x27c45f80e31116) (w 0x34c2318a3f0ec2 0x4b2053c8dd0022 0x34d417680d90156 0x30bc2e182751266)) (q (w 0x29c47b80210412 0x23d426c80e31116 0x1d8404f88bf119a 0x8c0698463147e) (w 0x156204fc8dd0022 0x974694849d1d86 0x27c45f8a7f04ae 0x233446e89cf0782)))))))) (q (q (q (q (q (q (q (w 0x1ac56384030c6a 0x9c42e82f9191a 0x28c05780e31116 0x8c0698e3b0ec2) (w 0x22e204fc03d11de 0x299c2e180a7831a 0x15446128bd90b62 0x34c2018e3b013e)) (q (w 0xf447780110046 0x4401180a6813f 0xe2c31c8540814f 0x1e5437b87370cce) (w 0x1fc4356891506b6 0x29c097814302d6 0x8c46685b10b76 0x22bc04180e31116))) (q (q (w 0x23bc2a88b99013e 0x29e76288f7007a 0xecc1db8a4d117d 0x2374097851d104a) (w 0x2e6447480830022 0xfe401e88ef0aa2 0x4446e8b248157 0xf1c5278b1c81b3)) (q (w 0x4446e853501b2 0x27d45e440d98ec2 0xedc26c80c51bd2 0x160c2b240c58106) (w 0x150c0e684e10882 0x95c64b87030a82 0x24a45b68737182a 0x20f42178721142e)))) (q (q (q (w 0x8c46688db113a 0x46e04180e31116 0x46a06cc48d01b1 0x13141d9842f0e9e) (w 0x31445f853501b2 0x29c1fc84090156 0x8c46688dd11ee 0x27c45780830022)) (q (w 0x23bc2a88b9911d2 0xd9416640a7807a 0x29e475a85a507ea 0x311c2e189a1086e) (w 0x237405380210412 0x15445cc86350022 0xaea053c03d11de 0x8453c82550422))) (q (q (w 0xedc26c84b88157 0x3662048f0a818b 0x22fc08380ff0ec2 0x278c0558ec5018a) (w 0x29c06e8e030d5e 0x233400888e90aa2 0x20c01e88ef0046 0x18fa053c09f115e)) (q (w 0x15fc156825703ea 0xbe4570838b071e 0x20c01e88ef107a 0x1abc49880a70ac6) (w 0x245439b8b010dee 0x27c45788cd1c06 0xb94071888b0046 0x17a055c0dd013f))))) (q (q (q (q (w 0x874726405f85f2 0x12041e287610762 0x131c2658bbb091a 0x23dc762805f099e) (w 0x222c01188cd11ba 0x217407b88bf01c6 0xf447780ab0492 0x3ca202fc0a7013e)) (q (w 0x170c13a8d3514d6 0x29c02f80210412 0x33f202fc03d11de 0x1cdc0978a171756) (w 0x22fc26c854512aa 0x8c4668481090e 0x20c46e8467087e 0x23bc02f8463115e))) (q (q (w 0xfe45ab409f807a 0x2ae1c980a78a3e 0x118c4578083013e 0x8c466805f087e) (w 0x34d202fc03d11de 0x841048275095a 0x5c41c6409f91ba 0x1cdc2a0835b15c6)) (q (w 0x1ab448a86a70dee 0x4bc0a1816b0fe2 0x233446d889d107a 0x23dc071888b0046) (w 0x23d4009843f013e 0x4401e88ef00be 0x39a42a98c988237 0x12542548a130e16)))) (q (q (q (w 0x20f43f8853b06b6 0x222c01188db113a 0x4428188f701c6 0x7646fd818d11ba) (w 0x140c5f388e90aa2 0x111404f811b15b2 0x20c055843f0882 0xdf442e88cd11ba)) (q (w 0x23d400880230026 0x46e01e88ef00be 0x118c71d8a671525 0xf4477811b115e) (w 0x46e02f88f50026 0x1d841d9848d0141 0x323471d8ac700d6 0xdf442e846301a6))) (q (q (w 0x23bc02f88f50026 0x28608d8475007a 0x2fa42518ec70761 0x237445f84ff0902) (w 0x133c251412d91ea 0xedc4f188e91a3a 0x4b41ae88b70d5e 0x4c1be885d02c2)) (q (w 0x23bc02f88f50022 0x20c08d8475007a 0x27a050c0a1115e 0x23d400980a11fb2) (w 0x237401e88ef00be 0xf0c64040118022 0x236c44e883d007b 0x38c4458023119a)))))) (q (q (q (q (q (w 0x10fc02fc0110f6a 0xd7c5e688b8813f 0x15442b6856f0b86 0x39342dc85b515da) (w 0x38ec56389250126 0x17c77a8c8d0806 0xf0c3a08b2911de 0x237446d889d107a)) (q (w 0x8c071888b119a 0x27c00887b502c2 0xe44140862e8023 0x4600885368047) (w 0x7e41f1863b0eb5 0x27e20985c080bf 0x129a050c2ff05b5 0xc6c16740e389be))) (q (q (w 0x4b65c28f9a8237 0x5c6666858f05d1 0x6d601383fd1525 0x15120fcc3c11805) (w 0x278c39b84b914a6 0x3572104c6af122a 0x16a461f42278f9e 0x14845c18d63169e)) (q (w 0x4447d8aa30916 0x89c3e7837f0cae 0x1efa124c37d0fb2 0x5da140cc5f02ee) (w 0x92478b4177874e 0xa0e0ba87bc8493 0x89c04e8c67033d 0x380a156c1610a4e)))) (q (q (q (w 0x1e6c0ce87c51d1a 0x2b0c06e87c9055a 0xa0c29387bb044e 0x2fa40bc82ed1586) (w 0x1f3c55183a50b32 0xa0e12487d9044e 0x1f3c1d3828117d1 0xa0c22f896d1546)) (q (w 0x149411387cf0492 0xdfc5e28ee28493 0x2b0c7714281828e 0x89c1bf828119ae) (w 0xa0e2928f168503 0x2b0c06e8fa102d1 0x1f1412487d3044e 0x92670b82810f7a))) (q (q (w 0x3741fc89f70f91 0x2a8c54e83b3077e 0x1ef43e788fb1586 0x385c113812f0502) (w 0x149c3dd42278492 0x1f143ec822706b6 0xa0c113c3770a4a 0x153c5cc8ca88493)) (q (w 0xa0e6a180108503 0x42156c2bf0021 0x1cc42742bf9996 0xabc40642cd8f46) (w 0x1ef43fd880f1026 0x232c2be84f0859f 0xb964678d031192 0xba63e980eb10b5))))) (q (q (q (q (w 0xc161db844913fd 0x1ebc07b807111f9 0x94218dc8531a06 0x1a0c0e88deb03e2) (w 0x74635886d30d5e 0x22c47938d9511d5 0x39411341f190be 0x9946ea422780de)) (q (w 0xd3603888f311da 0x10e21aec0e50491 0x1834008435f88be 0xe462f88d3a86e7) (w 0x11d42a585fd06e5 0xfce0c587fa8727 0x2a8a1face370ae5 0xecc41244119bbe))) (q (q (w 0x16cc1fc86848863 0x26bc008444d8b62 0x28d45ee8c5288c3 0xd761ae8dca88df) (w 0x3cf224acbdd18c5 0x112c10d407380e6 0x129e4f78fb88437 0x2952170c2e10021)) (q (w 0x6a60d381a9034a 0x21c2256c0550cf9 0x42258c873165e 0xddc00944e59422) (w 0x122e245801089e3 0x4214cc2990021 0x181c008450d8c46 0x154e30480108a6f)))) (q (q (q (w 0x18c22a7c54f0021 0x261c00845598be2 0x15a630180108acb 0xa9a2b6c5ff0021) (w 0x186c00842a78be2 0x120e24180108adf 0x124a242c4850021 0x124400844938be2)) (q (w 0x123e24780108923 0x422bac61d0021 0xa8400842a38546 0x15fe54e80108543) (w 0x422a8c5f10aa1 0x2d3c0084581958a 0x161e5a580108b07 0x422d1cb890021))) (q (q (w 0x2e0400845c1971e 0x17f649d80108b8f 0x2f9a2ffc7f90021 0x310c00846038be2) (w 0x18265c580108c0f 0x42306c8fb0021 0x30fc00846119876 0x187664f80108c37)) (q (w 0x4230fcc5f0021 0x333c008462398c2 0xb0e16180108c63 0x4219dc33b0021) (w 0x32ac008463796ce 0x19262f887648c73 0x42326c5f1168d 0x2cfc00846519966))))))) (q (q (q (q (q (q (w 0x199e6d380108cbb 0x18ba33bcc350021 0x2bc4008462f8be2 0x1a2e6af80108d0b) (w 0x42347cb910021 0x330c00846919822 0x1a5e60480108d27 0x42085c10b0021)) (q (w 0x3774008469d9bc2 0x1a9e5e380108d4b 0x42354cddf0021 0x1a6c00846ad92be) (w 0x1afe6b280108d37 0x42365caaf0021 0x2b7c00846df990a 0x1be62f88ec48dcf))) (q (q (w 0x42381cf4f0021 0x17c46f947059dd2 0x1c662f88eb88e17 0x42392cf250021) (w 0x17c421b4295852a 0x1a6634c8010886f 0x38ca0a0c1410021 0x17c4378472b8be2)) (q (w 0x18ce31980108de3 0x423a4cf1b0021 0x288c008474d98a2 0x1d6e2f889928e9f) (w 0x128a300c6010021 0x287400844a38be2 0xd8e2f883628ec3 0x18b23b2cd470021)))) (q (q (q (w 0x17c4021462d8be2 0x1d9e5f280108087 0x423b8ca050021 0x17c467e4785987a) (w 0x1e362f88e508f0f 0x42159c2b30021 0x17c4737422d845a 0x6f60de80108f23)) (q (w 0x420aec15d0021 0x34bc0084315862a 0x1e6e70c80108f2b 0x5f203cc0790021) (w 0xc5c008417d8be2 0x8861108010862f 0x42042c0850021 0x17c40114407880e))) (q (q (w 0x116e22d80108047 0x423d0cba90021 0xe5c00847ad9586 0xff62f883fc872f) (w 0x4202cc0590021 0x103c00844e789ce 0x6d62f881b4881f 0x4218ec31d0021)) (q (w 0xa0400845f19a02 0x1ed663580108503 0x42208c4110021 0x240412840119d42) (w 0x1f5673a87a68f7f 0x23423f8c97f10e5 0x111c42947f99db6 0x201c4ae85de9023))))) (q (q (q (q (w 0x27bc0b74829901e 0xd760cd835c907b 0xf862ef83e10bb9 0x392a428c65710c1) (w 0xddc42545c98b92 0x21a61d28ef090bb 0x2db2437c377031d 0x213c1bf87fb04c6)) (q (w 0x14b4623832110b6 0x215c426881710aa 0x212c2a08741031e 0x214a437c4cf10de) (w 0x214443788758a4a 0x1ac305827690df 0x1a7409a89fb12aa 0x63c2988a7f0fba))) (q (q (w 0x10fc42b884908b2 0x1e8a442c7fb0a7a 0x1a241e1884f08ae 0x27ec2a2884b0e82) (w 0x14a453f869d06ee 0x215c426881710aa 0x2062445c53d087e 0x199c2bf814d0296)) (q (w 0x18dc42c866113f6 0x10fc42d888b10c2 0x106c42b89090a7a 0xf0c42e488b90be) (w 0x215423387a3113b 0x22be42b884d102e 0x213440b88551139 0x213c344885c913b)))) (q (q (q (w 0x216c44e87a308ae 0x14a42a18741115e 0x10fc426881710aa 0x22be44288570ff6) (w 0x12b245ac3771109 0x10ac64c80b7004a 0x30545b68e031f8a 0x212c49486b5142e)) (q (w 0x150c45a87410e6e 0x10fc426881710aa 0x20c457886110be 0x10fc2a18b230ff6) (w 0x212a012c7fb0106 0x118c3d188b5007a 0x9442784031116 0x221445788610cae))) (q (q (w 0x10fc426881710aa 0x22743a040258ff6 0x14a422b85430f46 0x215c5488853087e) (w 0x35143ee44ad8026 0x115c231852b10b6 0xf43a087a31252 0x21841bb884b0a86)) (q (w 0x214c0128013095a 0x213440b88551522 0x12b63fd843f10ae 0x1e8c23384a10155) (w 0x2154344803d10b6 0x1fec21f884d102e 0x12b413b884f10ae 0x96012801310ba)))))) (q (q (q (q (q (w 0x212c7018bef00dd 0x1c84033885f0d6a 0x6c42c8f3d03b6 0x195c132869d0bfa) (w 0x216c43087dd0f46 0x149c23583f107ce 0x214c55182070a4a 0x12b44278277004a)) (q (w 0x215c40b88551212 0x154a012c7fb087e 0x3a4c0f9403d81a2 0x15445e540679096) (w 0x34632483110b2a 0xf9e4258e9317e1 0x11ae345823b1ccd 0x12b6354869d0bcd))) (q (q (w 0x2d4c2b884490fa9 0xf4a295c4d9093a 0x15ec29588810d66 0x11240f843d38bce) (w 0xf4c46787b71162 0x9545c18a6b158e 0x153c0f843d3970a 0x29c0b981a283e3)) (q (w 0x127417c85711cee 0x153c255417385a2 0x1d437f8d951372 0x1acc3d788a509aa) (w 0x29940f881731102 0x12b400d83d3087e 0x8f4338860f0ada 0x9d41398eb50476)))) (q (q (q (w 0x71c1688b8504aa 0x14c42e885290382 0x5ce0e48a7f0a4a 0x7040e38eb514f1) (w 0x9846ca41f18392 0x17440f88b84847b 0x11ac0b981c914fe 0x17ba0b9c5d10392)) (q (w 0x68a0f8c46d04ea 0x29fc2cc81f10536 0x14c429285d10392 0x399a0d1c1730e16) (w 0x68c317823b0392 0x2e0c5bd417382e6 0x7c608388308347 0x38e211dca19133d))) (q (q (w 0x19da14dcdf504c6 0x2cbc4a4854b0c1e 0x18343a683b310b2 0x33420343d390ae) (w 0x16ec2a983610ce2 0x15f44a48b070c1e 0x216407d884f1d26 0xf4c11083210a6a)) (q (w 0x122c5528bbd10b6 0x215c53f85290a5a 0x1ce449887371222 0x1a9207dc85f0a82) (w 0x18c415f8633019a 0xf4e55a881886c3 0x122c56c8bdd0cce 0x215c1b082bf0546))))) (q (q (q (q (w 0x2b413881a0880f 0x133427a802b059a 0x5a40b580dd00d6 0x1cdc0a489150ff6) (w 0x199c3b384cf0a82 0x14ec31c841b0846 0x101c0978143029a 0xd84161848b0b06)) (q (w 0xae2c0853d10ae 0x14b43a08bb11549 0x3574429802b0a82 0x18e43fd8667099e) (w 0xd84245814d0292 0x133c07d402b90ae 0x160c29288530cce 0xf4c2458581080e))) (q (q (w 0xd8415f82a30916 0x4bc01540ad90ae 0x9dc360402b815a 0x2efc5db884f0766) (w 0x4bc22c81490ff6 0x122c53f8c370afe 0x215c6ae8853088e 0x14ea056c4cf109e)) (q (w 0x214c252815101f6 0xe9427d84cf1aba 0x216207dc857015a 0x14c443082210cc2) (w 0x214c22380fb0fba 0xe94267884f1aba 0x2b427d885f10ae 0x11442540ad90b6)))) (q (q (q (w 0x4f41bd87dd042a 0x215c6ae8853099e 0x2a942968458808b 0x1143fd816901ba) (w 0x1d0435a848b025e 0x215c6ae88530a82 0x2182022c849099e 0x1e8c2988b8707ce)) (q (w 0x3ee5568b590fba 0x85442582551ee5 0x14d407d87fb06f6 0x2b6406e83f917ba) (w 0x11408586a50afe 0x24a4484848b1092 0x214c2a087410d6a 0x213c26788571aba))) (q (q (w 0x2e1c0334045815a 0x2d640b6804d0f46 0x14d406e87c102d2 0x106408586a517ba) (w 0x205c42a83f90a36 0x1ad44948909109a 0x214c2a087410d42 0x213c26788571aba)) (q (w 0x2b4022837f0ff6 0x4bc13b816a80cf 0xdfc3fd80670afe 0x15043a086b5008a) (w 0x133c42b8d5d10a6 0x374086801c808b 0x146c20286a50366 0x15043a086b50056))))))))) (q (q (q (q (q (q (q (q (w 0x133c42b8d5d10a6 0x76207806b008a 0x5ac0d981450ff5 0x742bf812f15da) (w 0xac11a806b081e 0x15043a086b51212 0x133c42b8d5d10a6 0x2efc3fd401d808a)) (q (w 0x20646578147087e 0x214c54980a3025e 0x122c42b86231546 0x743d680dd0cce) (w 0x14944d08f80808b 0x245439b865910c2 0x21243fd87dd155a 0x206455a814702ba))) (q (q (w 0x1eb406e86670196 0x153c2768489109e 0x122c00e80450056 0x2b6298845880cf) (w 0x6cc08689f70ff5 0x19c2bf83f90812 0x18341d986670056 0x213c00e87ad01ba)) (q (w 0x4c4fd401d808a 0x213440b80bb0057 0x111c29e801d0036 0x1cdc4fd82e2808b) (w 0x18dc23f8b1f055a 0x1c9c1fd840b0742 0x2e4c1fc80510e2e 0x213440b8903085a)))) (q (q (q (w 0x175c29e801d0036 0x2e72028c54f088e 0x14450b87370056 0x14f400e804510b2) (w 0x3a540ff85128057 0x1163a48d0502e2 0x74028cb430035 0x14a40d183b080cf)) (q (w 0x3ee2a78b990b86 0x160c2bd83a70cb9 0x1b9c30780fb0c7a 0x1ca449884b508ea) (w 0x27ec03387370e72 0x153c140804510be 0x109c00e801b10ae 0x152c54740458a7a))) (q (q (w 0x15bc5e089b480cf 0x1634425415194fe 0x843d1825504fa 0x27ec05d843f0892) (w 0x11442c845902a2 0x205c29e802b10b6 0x3bc4248857109a 0x3a22015c01d0036)) (q (w 0x214c022c8490a4a 0x145c373402b8056 0x2d4c2dd860f0c12 0x14944298447160e) (w 0x216c22c86bf10be 0x21642fe857b0966 0xecc00e801b076e 0x2c66841518056))))) (q (q (q (q (w 0x16441d884850d26 0x153c2fe81511732 0xac1d983b710b2 0xae00e801b10ae) (w 0x54643e823b1111 0x5c60a281471039 0x68e5158351111d 0x3a3a10ac5251c41)) (q (w 0x8a410b42358cc6 0x329c2848e088477 0x7643b288d484e3 0x1dc4142898b039e) (w 0xb2437b8e2113aa 0x7240e28d3d0aba 0x149c3f542a38396 0x149442382a306b6))) (q (q (w 0x34f4168827111c2 0x9c60e281cb0392 0x15842ad82150d09 0x215c0e281cb0392) (w 0x149404c421584e2 0x7240e581c5042a 0x85619e85b28133 0x3654041837f1015)) (q (w 0x215c2238dd104c6 0x1a14454865d0d7a 0x388402485bf0cee 0xeb42b083a90ab6) (w 0x72c0e28d3d0aba 0x236404c88c70392 0x280c1a28ea884e3 0x7240e581c51a7a)))) (q (q (q (w 0x17ca151c099118e 0xb362be897513e2 0x98c01882a31151 0x7240e581c51a7a) (w 0x362a018c27111b2 0x72c6df8e2117ea 0x7242b081c50ab6 0x4ac3b042718abe)) (q (w 0x33fc4708ce90f9e 0x215c33b86bd1d1e 0x231c69e855d0d0a 0x72c0e281c90132) (w 0x280c1a28771050a 0x158401882710ab6 0x7240e58a03107e 0x26410a80488133))) (q (q (w 0x156c01882710ee2 0xb4c73140318abe 0xddc6df81cb0ee2 0x72c0e4803106f2) (w 0x6443ed4031838a 0x2667a188f88093 0x4ae0d18a2b10c5 0x474016803514dd)) (q (w 0x1a520d1c027019e 0x1ee4447807104c2 0x1ffa0e2c7d910c2 0x36c441441c986de) (w 0x1cec35a8a3902da 0x73c47e85430e82 0x15442da8add0b76 0x100c1a7805d196e)))))) (q (q (q (q (q (w 0x2b1c21f8a6f00d6 0x6cc2dc41cb8062 0x115c0e58215835e 0x100c563802d142a) (w 0x374245848114de 0xc40d184c1019e 0x68c2608ac68397 0x9c421985b884e3)) (q (w 0x33c01681af0366 0x9c60d184c114de 0x1304092803116bd 0x5d40d181cb04e2) (w 0x12fc279897082eb 0x2f746b141a38062 0xc41d841cb8062 0xa8e018853484e3))) (q (q (w 0x29fa169c031154d 0xc44e642e38062 0xdbe018898286a3 0x293a1d0c03109dd) (w 0xc44b843a98062 0xec60188500875b 0x321e9c0310b45 0xc4301400d8062)) (q (w 0x101e0188bdc87cf 0x304a207c031188d 0xc448444238062 0x11ae0188bcc8867) (w 0x140a23fc03118c9 0xc45fc44ab8062 0x12ce0188cd4895b 0x2f5225fc031190d)))) (q (q (q (w 0xc460744d58062 0x13be0188cc089db 0x32f2280c0310f11 0xc467a45038062) (w 0x14d60188a908a57 0x30da2adc03114c9 0xc46a8455d8062 0x15860188aa48abf)) (q (w 0x1b2a2c1c0310d49 0xc408845a38062 0x17460188f0e8223 0x28522f7c0310e05) (w 0xc40a046038062 0x7ae01881ea8283 0x1d32304c0311e29 0xc4551462f8062))) (q (q (w 0x18ce0188fe28c63 0x3ad2233c03108cd 0xc422b46378062 0x18e601889d288af) (w 0xd3a103c031040d 0xc41f4434f8062 0x19260188e3487d3 0x3682330c03112d5)) (q (w 0xc465646858062 0x1a760188c568d2b 0x5e2159c0310565 0xc418a41798062) (w 0x1a960188d30862b 0x8820bec03102f9 0xc423c42218062 0x184e018861288f3))))) (q (q (q (q (w 0xc82227c031089d 0xc418f43218062 0x10460188410863f 0x5da140c0310501) (w 0xc424a41778062 0xd860188360892b 0x3ea354c0311ab9 0x3ac05040318062)) (q (w 0x3ee17b8f908143 0x224a1ebc4bd07ad 0x3dc4f544bd916e 0x5d478446bd9126) (w 0x15342a946cb92a6 0x1c0e06e8bbe8a9b 0x11e2385c65910c9 0xbe41c7873b84aa))) (q (q (w 0x153c5ec82208e93 0x1d8625286028e9b 0x196445081731b1d 0x1dc632d83270a9e) (w 0x12842ad89cf0979 0x100c3528a9300d6 0x9c225ec39d0732 0x171c5cc86770952)) (q (w 0xf2c3b045c78a9e 0xb8a33bc4030d96 0x1b3c13f476196fa 0x70c1b282e3025a) (w 0x95417c8388825b 0x18b472f889f068a 0x1d840968d9f1802 0x5cc2e1852d081e)))) (q (q (q (w 0x24a42e386571142 0x19dc4488de70e42 0xe6c1cc837710f6 0x1bd2096c77110ca) (w 0x22840a586391c76 0x219432b84bd0de2 0x27046f388910ee2 0x224c07b89eb0e5a)) (q (w 0xe261cd8399025a 0x17fc25ecbaf04e1 0x2d8c6f58285039e 0x21ec5ec889f05f2) (w 0xe241bb854f0b46 0x1bac4e08de71122 0x3dc4f587310e5a 0x1dc4432812d1126))) (q (q (w 0x4b6168839b0732 0x4b41c4c37f1001 0x168e2a78360825b 0x4b63b8812d10c9) (w 0x19de3e381851129 0x1bc62018aa908d5 0xb4a3b0c12f0d49 0x32c2b042d38e06)) (q (w 0x2a4c576821f029e 0x227a378c48b0de2 0x196c43247038026 0x228439d824c8ee3) (w 0x9364328659065e 0x1ea40a480711001 0x10a444884630d4a 0x1ac1cd8399087e))))))) (q (q (q (q (q (q (w 0x1ede6f383888f13 0x1ac3c48c8d1122 0xe223e7c39b0732 0x15443d6889301ee) (w 0x100c72385b90642 0x10bc12988910422 0x1d4c38f839b0f9e 0xb5c12682db01ba)) (q (w 0x15ac3aa89f10dd6 0x22640ec8399073e 0x1e24646424d825a 0x27c438f825300d6) (w 0x7642b587550ea6 0x4b444c839f0732 0x1d4c38f87b68f13 0x1e2444881d90ad6))) (q (q (w 0x22641cf839b0732 0x61c43d4789825a 0x1ea40c087c705ee 0x10bc6f380751002) (w 0x15ac3a9871f0736 0x22641cc839f03b2 0x15d413847b7825a 0x194c32786570b32)) (q (w 0x1f1c1f484ab1142 0x21ec17c82f7113e 0x224472382ed06ee 0x9343db87890422) (w 0x1ede17c87028f13 0x10fc03a8e0f0f51 0xe6c1cc8429085e 0x180c5c185a48853)))) (q (q (q (w 0x10a444886390806 0x21ec45085c30a52 0x1c7c3db80130cb2 0x21940ec856b0ea6) (w 0xe7c1cc824d0f12 0x29a2096c12d1132 0x2242126c39f0732 0xc8436544298d96)) (q (w 0x93444888990a5a 0xe644e089651bce 0x1ca435e86fd0736 0x226c131838f0dee) (w 0xbe41c48789825a 0x10a435e4389913e 0x285c1cd83991bce 0x244412688990e52))) (q (q (w 0x195c1c488a08853 0x101c29688a08713 0x1ca421486bd0cae 0x2b1c22388908853) (w 0x14941f885e1112a 0x26b4138857b07d6 0xfc632b88a10a5a 0x27dc035860b1121)) (q (w 0x14b407b88b704e2 0x1f1c1d783f11126 0x22843c48b6505da 0xe741cd83990cae) (w 0x1bdc096889b04c6 0x21ec40084290ec6 0xe2643d838906fe 0xd041b9851d0dbd))))) (q (q (q (q (w 0x224a19fc54f067e 0x27dc45b80dd0b06 0xcfc35288910106 0xcfe1ce839b0732) (w 0x334404d83cb1125 0x1ac5388cf3116e 0xb441ce8399067e 0xdfc1c4854f1002)) (q (w 0xbd41128c7c867f 0x25d41c7838d05de 0x9343aa892913e2 0x208c44b833f1132) (w 0x21ec1318327000a 0xa0a002c12d1136 0x62444a433f83c6 0x10bc48180750f52))) (q (q (w 0x121c4cde71002 0x1c7c1c4400586ee 0x153c44c824d0ea6 0xb441cd839906c2) (w 0x196c002812d1136 0x1dc21f8c00510ca 0x19dc4004429800a 0x12d435e80e309b2)) (q (w 0x19de449839d0732 0x19dc39689c10711 0xe641f88013113e 0x14096889b0736) (w 0xfc62a786128713 0x14214824d1132 0x1cb44b283891122 0x196429288a08cef)))) (q (q (q (w 0x4a3b8c00510ca 0xe6424b4789800a 0xd4c66f4497873a 0x182c17143538a9e) (w 0x22843d4808d0f6f 0x24443b1865914ea 0x224c1a98899049a 0x19dc3c4889f092e)) (q (w 0x4b444d82d10852 0xe24448800510ca 0x1a52046c771112a 0x4b62a786cb0c3a) (w 0x93617189690c45 0x19dc35e86591142 0x224404688010852 0x1600288650712))) (q (q (w 0x1c2a046c4011849 0x213429288a106fa 0xdf44264353800a 0x13643814389800a) (w 0xe6c1cc84471aee 0x9c448439d873a 0x144268389073a 0x226c4498353112a)) (q (w 0x1bd420482388713 0x2afc2a782951672 0x14426848b0b0e 0x219455687e2873b) (w 0x4541be815d1002 0x122c66386f501ba 0x10a6002884d0c0a 0xe6433384cf15e9)))))) (q (q (q (q (q (w 0xe241a988950736 0x10a41c445879136 0x240c39086b5084e 0x226c1cd8353112a) (w 0xe241ce85870732 0x1a5c20486de873b 0x2afc2a782950dea 0xe7444f8b2f1132)) (q (w 0xe64481871b153e 0x14426839f0736 0x122c44d8353112a 0x10fc169439d8712) (w 0x5ac524861085a7 0x3234576806b0dea 0x4bc1c0880105a6 0x21342018a931632))) (q (q (w 0x122c1a98895000a 0xe261ce88910712 0xe0457682d31001 0x2134202857f025e) (w 0x122c1a98895000a 0x4bc0418824873b 0xe7e400839b0732 0xe7c2c180dd13ed)) (q (w 0x22441cd83991002 0x4543924399873a 0xe66002884d0732 0x21943f1820b1765) (w 0x5040a5813f099e 0x21341bc887b0c22 0xe241a98895000a 0x1584297814e827f)))) (q (q (q (w 0x1bd408b858306fa 0xe642458005109a 0x144268381027e 0x125c4fe8b42827f) (w 0xd4c44a813f1126 0x14044884c827f 0xa02044c13f113e 0x219209fc6070e9a)) (q (w 0x14426865b06fa 0x10cc4e740058112 0x119c2f540898d96 0xd1473f8f9a8283) (w 0x1cec128838d039e 0xa0631582708417 0x166c6fd8b99108e 0xc4432786530aa2))) (q (q (w 0xd4e32b86f91d2a 0x31e41d485910aed 0xe2658983d11776 0x3fc1e286310ff1) (w 0x52c246852b0986 0x148c3fc4399899e 0xef45e8439b8cae 0xe8c358870f1382)) (q (w 0x111c27484e31332 0xe6c50d852311a2 0x158c47184af0816 0x205426786cb1166) (w 0xe6e0028e150cae 0xbfc5b786af02d9 0xe6c13885951e8e 0x15dc70a857b0106))))) (q (q (q (q (w 0x205443080dd020e 0x2f845dd848118f2 0x5c58983d1179e 0x133c36588b31392) (w 0xff41a1439b8cae 0xdf42ea81c71476 0xe762da84210df2 0xbe41bf89e11029)) (q (w 0x195c44786f910c2 0xe7e2c88577039e 0xddc1be84a31e8e 0xf1426580dd073a) (w 0x16d4240842104e2 0x8740a68409156a 0x1b2c45986f90736 0x23421cdc657099e))) (q (q (w 0x385440a86311ebe 0x3fc08683c51e8a 0x14ac261886107ce 0x52c2468f630732) (w 0x1be436588b30736 0xf521ccc4cf0cae 0xe6e01a84c11526 0x234440a8f5f1c29)) (q (w 0x27242918113020e 0x195c240848d04e2 0x7ac45984c30747 0x3d1426786570736) (w 0x2ffc611439b8732 0x44c08388151c2a 0x195c43086f91392 0xfe44fb43bd9e8a)))) (q (q (q (w 0x130c28f88150766 0x22cc1de848d021a 0x3741cd83a50b7e 0x23b42a881d9099e) (w 0xe6e32b88610732 0x1be21dec4cf098d 0x3e1c12943d586fe 0x33c4291821111a2)) (q (w 0x20c26583c704e2 0x3d1426783d5102a 0x15440ec83bd0902 0x195c430839911da) (w 0x10a463d88b28853 0xe6c1de848d1392 0x38ea1cdc657099e 0xef62df84031bc6))) (q (q (w 0x10942658ed91fc1 0x9942db84170f72 0x94c128821104aa 0x133c0b586b10da6) (w 0xe6447681d90aa2 0xf1c13844258cae 0x109426384cb0902 0x22cc0418f45099e)) (q (w 0xe642a88657077a 0x147421884c4884b 0x133c212842987f2 0xef44598083025e) (w 0x52440a83990aa2 0x35f2212c6570df2 0x159c4f0857b182e 0x20f435785f9153e)))))))) (q (q (q (q (q (q (w 0x20c21280dd02de 0x272440a83bd1166 0xe6c097814b0292 0x133c37c8f4503b2) (w 0x21841cc88ed0aa2 0xbb41a9416f8cae 0x3e644f083539e8e 0x29bc70a81d91166)) (q (w 0x37401a802d020e 0x20541cc88ed099e 0xd632b86f90292 0x94c10884290b71) (w 0x20c0b586b10da6 0x180a1cdc12f03b2 0xf3420184c90902 0x205401a839b1166))) (q (q (w 0x23b426786f90292 0xe642a8865710c2 0x9c424084c6806b 0x15445cc8cfb078e) (w 0x27821cdc4cf0732 0x109661183bd85ee 0x1a9470a88151166 0x37401681070226)) (q (w 0x272401a81d90736 0x195c43088ed0df2 0x2052016c39902de 0x3fc0868e15084a) (w 0x123454988b301ba 0x158432b86f90296 0x2e6432b88ed03b2 0xb424683990aa2)))) (q (q (q (w 0x36432b886102de 0xdf41cc85510df2 0x974340402d8df2 0x3662008270806b) (w 0x380a0b7c37d0df1 0x20c48a8a17048e 0xe2c1648352848f 0xa8c1fc82470dee)) (q (w 0x100c4598aff0fb2 0x195c200816f10c2 0xddc1bf888f102a 0x308a1a9c6570df2) (w 0xe8412386f71bea 0x1be40418ae511a2 0x22cc20083f9005a 0xd4c7a286570806))) (q (q (w 0xdfc40a4247868a 0x1be432b824706a7 0x17d449886f2848f 0x3dec0b283998d5e) (w 0x101c70a8f470106 0x14744e48b130546 0x2184016812f0296 0x22cc204840102de)) (q (w 0x1be41bf88150806 0x246c1d441658cae 0x12ca212cb130737 0x10944e48cbf091a) (w 0x20c35187d90546 0xddc1a1888f050a 0x91c1bf881502ca 0x100420484031166))))) (q (q (q (q (w 0x195c0b788610df2 0xf145b5839e82cb 0xc442a888b31e8e 0x9c42dc839d02ee) (w 0x53455a83770902 0x1be40b2816f0cae 0x3d1c2368b7282ef 0x3441ce816d038a)) (q (w 0x1be432b8377111e 0xa474d41c59c2a 0x223c2a882f715ba 0x218437c83770b72) (w 0x248448a86f70cae 0x20c0e2812f0286 0x22cc06e8113102a 0x182c2658cb91c2a))) (q (q (w 0x120413883c71236 0x5dc4e48b131db2 0x2a0c32b816f005a 0x14420bbc6f902ca) (w 0x52440a8c0d0732 0x71637c8657025e 0xe7440a8b731ef5 0xddc219888f06fe)) (q (w 0x38547a381c50a3e 0xc8415184071166 0x5bc430802d02ee 0x5de37c81650cae) (w 0x5dc0b284210b69 0x15042fa86e082cb 0xbfc07281779286 0x3dec1cc8ae0838b)))) (q (q (q (w 0x3b6421e88b30106 0xbfc0e288d10742 0x385407283c7005a 0x147c24082711236) (w 0x1be410e8a83035e 0x20540b7886102ca 0x342123c65707aa 0x9c41238f4709f6)) (q (w 0xd0437c851f0902 0x1d6a068c1650df2 0x21847a283a31776 0x294445983a502de) (w 0x2a0c0d78b131db2 0x59437c821d0cae 0x128c2a8424781a2 0x6bc58982471732))) (q (q (w 0x59437c821d1506 0x5f42a8424781a2 0x22ca1ccc3a51732 0x93c5ce806b075a) (w 0x1bdc37f893f1372 0xddc44789a916ca 0x2184016855107a2 0x2a0c0d7821102de)) (q (w 0x23441d586f9043a 0x13fc70a8657095a 0x3441cc8f45048e 0x3441cc8b0d02ca) (w 0xe661bb86f8848f 0x1dea0dbc1b71029 0x94c37286d10bea 0x20c1a9439d85f2)))))) (w 0x2184016839d073f 0x1be40b2821102de 0xe6444782471e8e 0x39d8cae))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,14647012050793696149510),(6,98967590600839),(8,1121515066619011186),(9,2039994),(10,657604719695413264),(12,460550267830307604527801688089),(13,14362787926),(14,118209714733110),(15,71946777681974904421364665488796540957),(16,139104395854000),(17,76473708761167727529427059),(18,114911180210230),(19,1695927),(20,72846304000435343800713398),(21,56221765740376878754291735),(22,138552894447705),(24,139104396042354),(26,123616354697173141394128930),(27,7342448203917374709791),(29,8855274878243026100282),(30,1098993768202395762),(31,75263602025642968384438417),(33,9187428918740993122419),(34,123707541864502),(36,1013396787844857884),(37,1072086299601892661888010149902),(39,11143175525098584375334),(40,1585384728793391201),(44,76171477238713925323776114),(47,277330306792439746886575341625),(49,1035928528602734689),(50,129756332417163),(51,108208048433061136637419590),(52,1085470326144606353),(55,963870386419859479),(57,100949475365900790123454481),(60,1121520565586559090),(66,105562713768000),(68,127008023109834),(70,124258572779658),(74,9187564045975429071030),(75,113260302041231),(76,9298276029016866521177),(79,307042076661072441721976324130),(80,11437526309087280939033),(81,13892771987),(82,65288783350142316842197135),(83,7748326118632310038542),(85,7748069404107633582094),(86,102266796482614),(88,86448526675474818955157523),(89,849264348114804446113095409689),(90,138550948528144),(92,1013424829016571953),(93,18943588268311194510422012578941386775),(94,138550948626460),(95,8855365002463449587776),(97,14942159955973921456143),(98,103367622153040725921095702),(104,1135025317289214067),(105,132505043869835),(107,9150666050926625734753),(108,14228742344),(109,12618482758210296528918),(111,1135009371350310928),(113,12618117929805699014681),(115,846820507706706249576388157522),(125,2914878327861008392217),(126,113262180851790),(128,139104864895004),(130,932338591153078406),(133,128107534303346),(136,98967590625448),(141,75264635128894884081246356),(144,1657452763561164865),(145,1932106369059192911),(146,936862535235387531),(148,9335133469124001595504),(149,1135012671697158205),(150,1040449725315596402),(157,124528251687765581784162329),(159,1121528813870301298),(160,1085497266796888209),(168,72543150100195421960273934),(169,16912957541),(170,103972048137830297382748184),(171,36574175493948582075613232),(172,927821796849270862),(173,62871116281940435107168392),(174,118208037216370),(175,12684796050),(178,138552894898291),(183,16912932979),(184,837756952268292154),(185,139104395567159),(186,14161666199),(187,36574249231377031856840726),(188,1121523865665241272),(190,9298280541963484201075),(199,102266796138550),(209,8006855315719552426126),(212,30238918754318),(214,74962256293718157952106630),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,932344090925940851),(219,76168156365357412935614481),(220,14905419600110310195234),(221,92918531571846),(222,6862796847897752903769),(223,99515601338502),(226,36574249231377031789535257),(228,614076294640216613692354863168),(229,616559127075475008566062153874),(230,23757471843),(232,10588822941716185341966),(237,299615645461887276137289482254),(239,10847144912192706764806),(242,138550948642846),(243,100066833784966),(244,126456052383911),(245,113812876869786),(248,67707778687504694805348448),(249,29233222134314316329596799643072931737703702249482),(250,277330306866150144393750085666),(251,124836680667683414369124383),(252,1085494517682487497),(253,508960086757089294),(254,8338838110569222242318),(256,9150422813659485626426),(258,31435871731116144759070751),(259,16175079633),(260,86748065148960638346387478),(261,792372908377162279003233984526),(262,9335174016365330169934),(263,7626800098753644282063944331755574),(266,111060473430150),(267,1342104577746755594),(269,4169428079254035685393),(271,1085481323408605322),(272,127008157302898),(275,557129541675814602756499693591),(277,960738189015586725194300145681),(278,1139547609419292786),(279,4169450602749730758716),(282,37783396501997487976357943),(283,7600923335263932358715),(284,124258371403944),(285,1342132616232787978),(286,255041945181199826715679006734),(287,8301998709604642701335),(288,4868347819558284353864306998370330),(289,1135039063399170237),(290,9150548930945954291766),(291,1135044009725083763),(292,123709487775768),(294,139102651015282),(307,2398346976348290105366),(308,123616834470152191827386402),(309,8855405529915917942896),(311,37783396411920547626623032),(312,14228750536),(315,927841589400092687),(320,1121531011081502901),(321,127006881923186),(323,7870322672226120327016601966919714),(326,1085495068646301872),(328,11289920813158069854226),(329,11289920815357093109778),(330,124257096065138),(332,102816485367922),(333,508966138500620348),(335,1117015867252736089),(336,100617327632498),(337,119311441690777),(338,837769598330101906),(339,819754100241612915),(342,1139547610090487922),(343,4464621029226292109337),(345,9335174016363585175666),(346,13577312604387052888081),(347,176482018385942),(349,216195873938522126),(351,124259243802738),(353,124259243827314),(354,1657386792527724609),(355,9150296712869919252510),(356,1441218405574606903),(357,9150449853955188408377),(358,2454456322406842444385121481343014),(359,614090803521047510010643013662),(361,7933045822522329915418),(367,5821299173574772876366741745410074),(368,8486470661086043594866),(369,2072776),(370,614090803521236674389132181591),(372,8855256894083166822423),(373,16980385997),(386,31133418919791602167889937),(389,1441218405574451217),(390,2434136757675242939008448914014232),(391,9150404801458388541468),(392,9298280541962477576307),(393,11437373171306787553299),(394,1121528812393848946),(395,127003996086386),(396,31133418915283601272782865),(397,4868347825001033401583770371022879),(398,8523359645634908962930),(399,16980517081),(400,14564319436),(413,1121530462801936498),(415,1040440376916238450),(422,623994323835069286798478983185),(423,15168299147),(424,123709286916303),(425,138551015473182),(430,1013416022721683479),(431,1085491219147604110),(432,1017931725769457778),(433,15101018227),(438,1139535513248047272),(439,968386083359498375),(441,124258908258418),(442,7932964726946336424000),(452,72846304000439192292245639),(456,9335169523759611019379),(457,97863179329587),(459,8265109733854554488946),(460,16913014899),(461,968389932052848775),(462,9298127398127891243046),(463,1135009918756708367),(464,123709622509772),(468,118211661627592),(471,2072789),(472,136904298930380),(474,436896997912944662),(476,282270278373146871828672757766),(477,76170591614780173122224150),(478,23878683261837380749041686),(481,130869909619371661888577553),(489,9298276032865023705202),(491,1035947225468428422),(492,1134993427491946520),(494,7302553929377092452842147573727270),(496,61146921975065661993044060364001869858),(498,1360149214235279398),(499,9298280541963484332147),(500,1139547611097301070),(502,7416487435122425118868),(503,4169401058206027358264),(504,127007486066802),(505,1013416031244697630),(506,1044962122311057585),(509,181424519471114),(510,950359589014364275),(511,1121528812863619241),(515,136903762043084),(519,139104395927756),(520,128108205891698),(522,4612122915974116933661),(523,14027432106),(527,103375628089502813068115986),(529,139104932798679),(530,972895730703474823),(537,1777873),(539,9335169526510940274803),(541,15975344274332178636848),(545,475423984420481293670821388302),(550,8707881060292461199374),(551,7859245322788320428167),(555,116562259992721),(556,138550948839478),(557,4685796232327918672635962653196402),(560,1139547609016713330),(562,75264524642103368145567896),(563,132505379938449),(564,13892198415),(565,1638557),(567,626472924366146531271154008233),(568,9298194926832661831741),(569,8855446075510126411918),(572,16980517040),(574,1000285777286429109445917474850),(575,136905574121681),(577,118211795902578),(578,14295916658),(580,8597218685024632193230),(581,14430134386),(583,118211661160562),(584,14161174642),(585,963886882650996851),(586,9335174015815440072885),(589,1013409982387240984),(590,544999333096513592),(591,4464621029776048005145),(595,23878314304437908421132305),(597,136903761952921),(600,886437612163849164542370693178),(601,118211594109078),(606,1040455772965273766),(607,968387729405624455),(618,1040449725315334286),(626,129757875617906),(627,9187514494833447780466),(630,114912522731674),(631,113813010727054),(632,2040001),(634,968389382498336903),(640,98968060395688),(641,119311106113690),(646,139104664068210),(647,12618009843414642122777),(649,819754099772031030),(650,74961665925842512922214550),(665,1012731670813146649329471389730),(666,15101206735),(667,134155586650226),(668,2398342468351354462222),(671,13892640849),(675,292766963208503313),(676,19261956193),(678,1117008168993833074),(679,15504007282),(680,15436898419),(681,134154512908402),(683,2535581007851665260734022372622370),(684,1135041810500321395),(685,132505379938511),(686,14564286664),(687,1085495068646342832),(688,118211594518678),(690,842271545871089778),(692,124808731189362),(694,134705409843314),(695,139104933027954),(696,9150512907648506642489),(698,136905641074802),(703,118211057238130),(704,15168348274),(705,118207835979890),(706,1445717610041311280),(708,13282160193960348811304),(709,297137347494716231541116469282),(710,355820108649988127),(718,105565599809591),(720,1117024664621465768),(721,1040449723906310258),(722,9150670557827942711496),(723,9150666051479267508390),(734,255045873673483131460744527882),(736,1139534964968824946),(739,132506655055986),(740,16980222122),(742,112713499369645),(744,8523373161384681005198),(745,1121528812594897041),(748,86744892178375571109584952),(749,139104396001435),(753,9335174030106943537182),(754,508950192964722719),(759,8486515702033878155378),(760,14295646322),(761,130568453148416927244681254),(763,7626953570371634206016490371997718),(766,127558852591730),(767,124259109585010),(768,1121512317907263602),(769,1085484072322023622),(770,1035946125621125267),(771,1121528813870317682),(772,1139528917453496519),(773,13893181582),(774,118761685827698),(777,15168299194),(779,4237311745521332736409722774967755296869851170),(780,1139535512979595432),(781,111063224967282),(783,7969961827575354515570),(784,4169256927071811354638),(785,972895730905194610),(786,127004197142558),(790,9335137993614417010803),(791,8523368657785053610098),(792,1843400),(793,1121498023584948377),(795,98967926169768),(796,139104395862223),(803,4169432588351825379393),(804,1139534964767449288),(806,16443220083),(808,9298276030114096889970),(814,8560329699376724770930),(816,968390482009923719),(819,118761685311602),(825,14351864145614343323654),(826,8486466158039661658246),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3449143),(834,98967590600871),(835,3514655),(836,279804675603010478815031083039),(837,1139547610761625714),(838,2398324453952106733582),(839,1139534962686836850),(840,1121511768487010418),(841,8338874179505261527154),(843,118208976740466),(844,9150670508343744839794),(845,1139537711600148594),(846,1067469673812541582),(847,3449113),(848,3547417),(849,2398324455051618361358),(850,13892796558),(851,1139534963089514610),(852,15101272279),(853,1292595222442278960),(854,1139547609419415666),(857,9150593972441799458873),(858,3547423),(859,14647165183078376472610),(860,217711624732730),(861,219910647988282),(863,1139547610426032242),(864,4169401058206027399182),(865,3186983),(866,3186987),(869,127008090284239),(870,292766964349485094),(871,1085497268072161425),(873,3481903),(875,4169432579003291844622),(876,3186995),(877,770141926640009230),(879,127007150391410),(881,132506721067057),(883,134155922456690),(885,3547447),(886,1135020368278568975),(887,2629947),(888,72845713668595637313323122),(892,16912957555),(896,4169432579004432842800),(898,9298239988122871087218),(899,224308694499386),(900,1121514518809747640),(902,15052993570294320398402),(904,827043686792081226203111088138),(905,3187019),(908,138552827535475),(910,2951834876848101343246),(911,3514703),(913,3187027),(916,3383639),(917,9150593984536695955545),(919,3514711),(921,3318105),(922,711649014735487006),(925,16980516913),(926,100949475365906288218857546),(927,238046347968526),(929,3252579),(930,3285347),(931,1035908187906162790),(932,11807055750379109621815),(934,1085494518353617010),(935,1042382087290659613793833115686),(936,1400676665629884454),(940,9335174025160148033689),(944,13892698139),(946,127558852329586),(947,1121514514984001650),(948,1080944184179867760),(949,3023201),(953,1819518576525467666),(954,157782737469454),(955,1116972981198831736),(958,176478126465041),(959,4464630027627306311705),(962,1121520566325100658),(963,963881381267652723),(965,1441187618846343197),(966,13758840947),(967,10588822942266880737311),(968,12483534963),(970,1017931725836279922),(971,130881457249631660283256854),(972,1121530461929537689),(973,134152969150578),(974,7453178213453494149142),(976,1013428123927109746),(982,118761685434482),(986,1139540460714762354),(987,16980238478),(991,11142698190821445124110),(1011,31133455808771750302711839),(1016,8855301948774091194429),(1032,8264961062281903988790),(1036,819735405792378934),(1038,837749804301860922),(1040,864771402066083904),(1042,2914918868503522131982),(1044,911196412728069753011326812190),(1045,11437274089914821189654),(1046,14315123807345938333762),(1048,1008886590141939808),(1049,927827845169397776),(1051,123617277192009961460531234),(1053,10589340918900083785776),(1054,16624574865262352122691598),(1057,4464621029226359300152),(1059,1135006073687965820),(1064,138550679855158),(1076,1117015867454496920),(1079,119309226369078),(1082,139100435513398),(1105,292764764655050769),(1115,3210102802481504575502),(1120,827020116169886806623438635022),(1151,1639378441399271468),(1157,113813011112078),(1160,3383655),(1161,2941249),(1162,3383583),(1163,2629919),(1164,510075427069897516046136631318),(1165,118210990121095),(1167,9150621011627119288416),(1169,8486466157489234174016),(1172,3547457),(1173,1080969474288787486),(1174,2941215),(1175,2398328957551734112270),(1176,3449209),(1177,72846488431799447537066040),(1178,623991300118711864744724389910),(1179,8855446079355061403737),(1182,436897546729127984),(1183,3383599),(1184,3247018815222519611406),(1185,544999333096521784),(1186,36574175471427284128694297),(1187,4464634536726706651192),(1189,2892063),(1194,3579064711049407315982),(1195,36573843430029008950460454),(1196,36574286196931022469922886),(1201,4464634531777360625712),(1203,3579064711049407315990),(1207,138554572750960),(1210,1360143716006101034),(1211,3023151),(1212,175929444278328),(1213,189172077151043598),(1214,216193674915266577),(1215,8855301932278463569979),(1216,508963939007791121),(1218,124523824041332732282282032),(1220,1013423728900579470),(1221,11437526296992653131814),(1223,118211527385238),(1226,216195873938554894),(1227,96723363809152957745594416),(1228,1288059732078305294),(1230,14362820694),(1231,105561438552128),(1232,139104396050640),(1233,111610899841052),(1236,1135039060378615857),(1237,216193674915266574),(1240,139104396001482),(1241,2398346971950243561486),(1243,1080977173152120881),(1244,3514721),(1245,2892097),(1246,21542740048),(1248,3481935),(1249,2951834876849242325006),(1252,1134987379708313724),(1253,12281397278),(1255,1040449725382910154),(1258,3383607),(1259,36574286156372784414244886),(1260,4464634531777360658488),(1261,11843201539279130247199),(1262,2398324453952576495638),(1263,2810167),(1264,2914837795464362057750),(1265,3449175),(1266,2810143),(1267,3247018808625449877526),(1270,18438295717155610424459286),(1272,3547439),(1275,355825057190371350),(1276,833228059980718145),(1277,9150593984536427307062),(1278,2892119),(1279,3579064714900986707990),(1280,1035914782559559695),(1284,118761685434515),(1286,436893149622222862),(1289,292766964349452302),(1291,3383631),(1293,9298280537558256320614),(1295,1080987069696835665),(1296,138551350943808),(1298,3247018808625449869326),(1299,1121528814205984976),(1300,8855364996965891448886),(1303,13208413754460270542886),(1304,2398328957551734079502),(1305,8486340030308973068315),(1307,806238351946498182),(1308,3481969),(1310,1135039063399211180),(1312,175926222979089),(1314,10335445067),(1315,1008925627905581208),(1317,864792845160382608),(1324,1693488165703065656),(1325,13872496542762679066649),(1326,9298194954326089850951),(1327,292766964349485070),(1329,1116976274834137143),(1332,1612345298024710199),(1333,1085497268072218825),(1334,15167873163),(1335,13893157006),(1337,3209985700644520189978),(1339,138553901662310),(1340,139104396001450),(1341,292766963208470545),(1342,7084369466306188484638),(1344,4169450606597081743374),(1345,118211057508499),(1346,4169256924874063159318),(1347,2398346976349900914710),(1348,508942495779176462),(1350,132506722107441),(1353,14094557338),(1354,131951059542065),(1355,1116998270905163831),(1357,1013428127551529110),(1359,3449191),(1360,1040449725315760270),(1364,1085485721589465289),(1366,1288061931101593622),(1368,7600743172038122463310),(1369,9187577558973267247304),(1370,14094393483),(1371,1085491219147604166),(1372,2028404386284037923462673126735878),(1373,132506722107585),(1376,1035911480870232088),(1379,13960339654),(1380,193520556761113),(1381,136905573990569),(1382,118211594494102),(1383,819734300642762767),(1385,1080982122229792827),(1386,126458267345102),(1387,19261038680),(1388,14094540954),(1390,127007620407462),(1392,2066283061724846407694),(1393,1441220604597829661),(1397,1040449725517127830),(1399,16980394189),(1401,15167996043),(1404,2066283061724846440470),(1405,508966138500882511),(1407,2914878330610928312345),(1408,1585333595798102089),(1409,114363102126219),(1410,1504311682318065678),(1412,238054669541398),(1413,1288077325875011598),(1414,138554573078730),(1415,927825645609418830),(1416,4612122915974116999197),(1418,113813011087441),(1419,114363102478471),(1420,968389382498762887),(1421,132506252337287),(1423,193521630584911),(1424,8486466158589753508040),(1427,13577312604388260962369),(1428,193521630584849),(1429,1288077325875011610),(1430,4169256925424154722342),(1431,13208413754460270772294),(1433,1121523315976634537),(1435,8194341087530390353072911863169038),(1438,9298086840439994327101),(1440,62263849160760001726783544),(1441,193522167455831),(1442,61151262410712380121186711337651281934),(1444,1035945575999725773),(1448,1657386792527921217),(1453,914284055972012049),(1454,4169319983513908494353),(1456,4169432579004432842769),(1458,1441214007528054809),(1462,1072086300081512520750874247199),(1463,127243907144476693860114454),(1464,13892698183),(1467,1589819052812550214),(1468,355807462856843286),(1473,132506990485703),(1478,931043344219167655751412547668),(1483,86871082917903),(1484,16175087821),(1485,932325396946477086),(1486,1585329197751664719),(1488,21542740056),(1491,1013396787307986972),(1495,127008761258150),(1498,72846488039968137544212536),(1500,118211593429015),(1501,1040450275608019079),(1502,1139543211306008777),(1504,139104395927753),(1505,36574175471427284195794969),(1508,12618036865563303231567),(1513,1044962122311057576),(1517,13208332681419566997559),(1521,8560329705974532849870),(1526,138549068783646),(1534,4169319980766807277599),(1535,4169256924873257902105),(1536,1139547611097399465),(1537,1085481323207401670),(1539,1602473784304346536324238242103311),(1541,15237406969485557424159),(1542,1288059732078313497),(1546,1441220608355999797),(1548,1135030814108516376),(1549,13097638680886774136866),(1550,511841506800300719987525046715560516452374),(1551,1085495067438227601),(1554,124258371453066),(1556,1589832798117167152),(1557,1135039057291722886),(1558,67707852753721205614714937),(1560,1040445877025063113),(1568,114363102503110),(1570,34155733428288628411514894),(1575,1585333595798167632),(1578,1121523315305160857),(1580,277330306866150151540777033762),(1588,176479737225303),(1593,4169432588351825379376),(1595,554655171868907976035106488350),(1599,1116992773347090489),(1600,28991823952),(1605,1441220604597764125),(1606,13960339598),(1607,103366957998188231465033759),(1608,544988885588344857),(1609,176474837827598),(1611,14315123796898967068706),(1613,7637771781922016583734),(1614,157788039553111),(1616,240186967199489090452912824335),(1617,4464634536726706446361),(1624,9297870661063897899023),(1626,3800421135787424473110),(1629,571996609764109550677863374870),(1631,98416425255046),(1635,8486470663288824971398),(1636,8892393617298837471376),(1640,1040455772025569414),(1641,8892339564757392293904),(1648,15168299178),(1649,837756402579759239),(1650,1080966174814453809),(1651,13556883499),(1653,11031603344631304355874),(1654,128107534688406),(1656,15168282794),(1657,127008760782983),(1659,1657452763561164848),(1660,1040450275608436886),(1665,1035951071812124711),(1667,927840490828922958),(1668,1040445877024710791),(1669,1049465171377447046),(1670,9039449580055466311736),(1672,138551350526011),(1673,1013412180471005208),(1674,113260302041103),(1675,12322888959833724805134),(1676,13577312602188029493265),(1677,3800425643785433899033),(1678,12617969311018801094687),(1679,4169428067157796921366),(1680,7600896314770914394139),(1681,8855274911783164182555),(1682,138553499009120),(1683,12987624843755017977881),(1684,3209985700644520189966),(1685,12322934001327489499150),(1686,9150422813657874776121),(1689,927847086958313487),(1692,810742502202261534),(1694,864790096045736000),(1695,193520556695569),(1696,8523413693231168536710),(1698,1441220607819128861),(1700,13208337187767973437495),(1701,282270278373169389826809610246),(1703,1080977166776803345),(1705,5030631862445970836599073125040158),(1707,9150449851754554531870),(1709,508963937866752056),(1713,65289927304997658451706002),(1715,9150666030035837517881),(1716,9298194954321929101383),(1717,5030631862445970944704155878948920),(1718,100949475365906288218857486),(1719,13577348635934797389872),(1720,4464621029226359300121),(1721,1085494518957547689),(1722,8892141388778314014750),(1724,594278926303651131075743645738),(1725,1121528814205984944),(1726,9298276032309361516649),(1729,1139547610761617589),(1730,594273485620954057567325380634),(1731,9187577550176100221080),(1733,139104597450940),(1735,1139543212044009644),(1736,1121528812259319953),(1738,31133049948876931300982798),(1740,1135039062660710570),(1741,1035945575932084363),(1742,6715326496793754263686),(1743,124806650757288),(1746,931005871798895159290219675704),(1748,123615100178952994481725446),(1749,106393736979063258691002398),(1750,11806479223652350386231),(1751,136903225057464),(1754,8486430102296889712670),(1755,138553968541726),(1756,508960088569380881),(1757,1035941176207327271),(1758,127007485706375),(1761,9187564043226314096808),(1766,7896044219949998620695),(1767,963870386016215063),(1768,1035926881885814886),(1769,1013416031513165848),(1772,1117019163639873575),(1778,508960089508667414),(1779,1504245711217672223),(1780,12322888959833657655327),(1781,11437373169657520111647),(1782,411077715929231053555777610326019267510278),(1783,1441187618846277677),(1784,139103389049005),(1786,175929444278332),(1789,132506319282349),(1790,968367938397724810),(1791,1008919576832638991),(1792,355810761391726614),(1793,157235464626198),(1795,292764764185214993),(1797,131954281414705),(1798,614090803521155593099473961025),(1800,1080977170870697999),(1801,36574175471427284128686105),(1802,138548666589208),(1806,299615645461855750389538013198),(1810,8855473096552094556231),(1812,1612345848116297783),(1813,1121530462130839705),(1814,8486322015906839584791),(1815,1139547609419391129),(1816,8855256872091256086551),(1821,13960339591),(1824,117570471193471488694116358),(1830,16174915754),(1831,1396207697397170198),(1833,226506979418191),(1835,1589895470011703334),(1837,117570471175457090184601610),(1846,1396207697464320050),(1849,355820108717047825),(1850,9150404794861318774800),(1851,927847086018789391),(1852,1139543212379414673),(1853,508966138030972993),(1854,91281500304240868482957350),(1857,508960089508945976),(1859,138553498427488),(1863,4464548962834684805175),(1865,1116998272919207993),(1867,75264155639664602150125704),(1868,26296534905579585715617823),(1869,11807051246232075247672),(1873,113643491624268673533354039),(1874,13097638688034136662050),(1875,176479200354383),(1877,9150512902143969075257),(1878,1080962878159519856),(1880,105565599457344),(1881,138551351525440),(1883,569514684835354546158457716758),(1886,927843788423381007),(1887,138552291049550),(1892,111611772813446),(1896,9150422813660022513722),(1899,127558852329543),(1900,118761685377159),(1906,9298122867041077305433),(1913,1040449725315760209),(1915,138555109081147),(1916,138555109621880),(1917,4169401058206027431967),(1918,138552290467918),(1919,138554573078735),(1920,4169401058206027079702),(1922,138552827338838),(1923,53331616153617),(1925,124258371461259),(1926,1080982122230399088),(1931,138550948593688),(1932,1080966725309087856),(1937,75264524538501884481355806),(1941,123157785501792),(1944,102265185525790),(1945,102264246001680),(1947,102264782872600),(1949,9150548933144977547322),(1951,8265105217604838694970),(1952,8486466127797655748697),(1954,138554572169328),(1955,138555109081203),(1957,1135030814108516368),(1958,235852828254287),(1961,13893156879),(1962,131953878524016),(1963,9150666047630171045977),(1964,136351925076083),(1965,9150593984536695742522),(1967,4169401053256614141977),(1972,2066283055127776673814),(1973,139104395796656),(1974,8855364983771751915550),(1978,1035927979517337616),(1979,1040450275608043655),(1980,594278926303804300747912970318),(1981,1288072927828500505),(1982,111063157784675),(1986,1080990366620844071),(1987,166583595704399),(1988,2398324453952576544793),(1991,72542633375177581198311462),(1992,2914837795464362057753),(1995,3800385094344746721305),(1996,4464467880447393914905),(1997,16980181180),(1998,1121528814205796521),(1999,510089330454440614311525269518),(2003,3800277004654282457102),(2005,132505111445677),(2009,569517102317950776764696772622),(2010,3800385093794521145366),(2013,123314123386405014953541657),(2018,1504246261309030431),(2030,9335137963375833579550),(2031,1117016410699268112),(2035,75264635318065312367788238),(2037,76473745654671270729228504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a413081410f71 0x27c41cf824f04aa 0x15ec2d586430f06 0x23b41e885770af2) (w 0xb41ce81cf03b2 0x87454181af0422 0x3441d581650df2 0x21841cc888f05f2)) (q (w 0x91c7a3865702de 0x3d140db88d0848f 0x180c22980910f72 0xf3471d843d0cc2) (w 0x3441d582471166 0x84432b8a83035e 0x34637c8165043a 0x10fc2258cc91e89))) (q (q (w 0x16bc4478261089a 0x22cc0b280830b5a 0x195c3dc80d10806 0xe220dbc6f906ee) (w 0x7643ec88ed0546 0x27c435a82531ef6 0x23b2123c8b30106 0xe260e781d90af2)) (q (w 0x25ec072836f0fb1 0x1c8421783b30712 0xb477d8f45048e 0x874108816f10c2) (w 0x20c2d7840107f2 0x100c45986f902ca 0xe22016c65701a2 0x91e4bd89f70766)))) (q (q (q (w 0xb44688199044e 0x8440b78861036e 0x20c0b085af07f2 0x100c45986f902ca) (w 0x91a016c65701a2 0x15820dbc0e50106 0x12340db87d91bfa 0x5bc430802d1392)) (q (w 0xfe437c821d0422 0x22cc0b285af0802 0xb632b80d10806 0x346089810d1391) (w 0x195c37c802d06a5 0x6247538f2a805b 0x1d47aa87a512f2 0x263c6768eb11342))) (q (q (w 0x9c407e837b0596 0xebc29686a50702 0xdfc32d8013005a 0x2eec2a8416580d6) (w 0x4c0168437063e 0x3ac47418f2a82df 0x1e940b78f550312 0x12fc16580fd00ea)) (q (w 0x4c0b089cb06f6 0x1ac1bf816502e2 0x145c2b041658cb6 0x62648d81a082df) (w 0x100c3098aa10aa1 0x6de035865b1d7a 0x10040b7424782ca 0xe261bb81a086a7))))) (q (q (q (q (w 0xe221ccca011b75 0xebc13885251236 0xb429681650a62 0xd4c5418215048e) (w 0x2a0c10a4247848e 0x1cd40418158842b 0x1494298838882b3 0x854201815901fe)) (q (w 0x5661bf8247005a 0x3cac0e2c4eb0389 0x14940c787fd1e6e 0x43c08680ff06a7) (w 0x196c0098f59103a 0x43e1238159005a 0x91c08981070341 0x14c42928377021e))) (q (q (w 0x14944354159805a 0x4c1a98f588713 0x45c089810702b2 0xb432d8247021e) (w 0x3cac7688176821f 0x3cdc1b1818f05fe 0x594081838101ba 0x196c0098f59036e)) (q (w 0x39ec2b88b4082b3 0xf142bb857b1c22 0x125478581e70aa2 0xaf46998dff0386) (w 0xdfc1be8343054e 0xb8c2dd85c30cde 0x16d41bb86a50a4a 0x56410e814d0b92)))) (q (q (q (w 0x43c004800f0812 0x682087c02d00d6 0x62410a816f1bfa 0x9c429e821d0a62) (w 0x566016852d075e 0x123c26683bf05c1 0x5de201857e82cb 0x62626384a50a29)) (q (w 0x352a0dbc3a90ac1 0x2c2c16e8deb009a 0x1435a86eb1656 0x8562a7865083cf) (w 0x153c3b28a590a6d 0xb6416d8285039e 0x33e2123c6831262 0x133215ec2710442))) (q (q (w 0x21ca1a9c3d10916 0x222442d88f11b5a 0x120c263439d91e6 0xafa15ec221057a) (w 0x33c434b8583146e 0xaf62a78353057a 0x14040807b0ce5 0xe8e1d98a2e873f)) (q (w 0xe9607f84ff1411 0x12bc17489370f39 0x2d0c46542e99196 0x149446543a98a4a) (w 0x1fc469182668757 0x4c478815d0612 0x3d521d6c889101e 0xdf41d643cd86fa)))))) (q (q (q (q (q (w 0x45406e8379079a 0x9ae08487d304d6 0x3c341d6cacd05c5 0x9ae135837d12de) (w 0x2bfc1a281590685 0x203c1bb87d302a2 0x232c456810d01fe 0x149454983f902de)) (q (w 0x1da40a58a830a5a 0x3d14135885b156a 0x16d20a8c10f0cae 0x53420483430cde) (w 0x5442468769043a 0x122c55a41519e8a 0x1da40a5817682b3 0x22220b7c15102b2))) (q (q (w 0x1f4c7c283bd06ee 0x37408680ff101e 0x1da40b788ad05c2 0x122c1b9854f02b2) (w 0x546135885b02a2 0xd4c01983d10505 0x5be15c81f482b3 0x52c7aa435384ae)) (q (w 0x4c06b83aa877b 0xf360a5800b12de 0xb84190841b1919 0x23c21eac0cb0f5a) (w 0x25bc00987370752 0xf5445e8b2b122a 0x203c0a5812f00d6 0xef41e6885b028a)))) (q (q (q (w 0x22f40b282e2879b 0x25bc00988f10752 0xf340b589150e6e 0x203c0a580cb025e) (w 0x3d5418b83bd028a 0x328c46540cb8296 0x133c27d86a911e2 0xecc4fb880e828b)) (q (w 0x51430f84c3115a 0x154c30784a904e2 0x43407f80cd0fa6 0xfe456c858301ba) (w 0x33624880cb0a3e 0x25ba0a2c18d1a45 0x327455641658a62 0x21cc46581650fde))) (q (q (w 0x22f440780f711e2 0x14944b74165819a 0x14c43f8416582ca 0x216c444839d1d1e) (w 0x23c45a187411252 0x232c0b288bd06f6 0x1494009885b019a 0x153c06b40cd92de)) (q (w 0x25bc23085251196 0x33415082950016 0x10fc0ad40cd8922 0x104465853b0156) (w 0x284c12a8a950332 0x19b44448aff0fa6 0x38441388377068a 0x12a44078f850686))))) (q (q (q (q (w 0x153c2d788ad0136 0x2b64549879b06fe 0x15941b9837d10b6 0x124428f80cd0016) (w 0x150204dc00f0196 0x26a066c8cb126e 0x6d404d415b9eaa 0x596065815b052e)) (q (w 0x2c65f80cb0965 0xfa0dac0d5001e 0x3ab43e98d670956 0x38442e586a31a52) (w 0xdfc19b8671101e 0x232c4448f070f66 0x22f47a2852506ee 0xfe40b288ad036a))) (q (q (w 0xa5c56c851f10b6 0x32fc06a815b053a 0x3c0058285018e 0x3a5a01fc09b0196) (w 0x33447884ab0082 0xecc71287370752 0x2ac4fb8915087e 0x384442d80f71616)) (q (w 0x1ecc1bf837d101e 0x22f445688cb1e0e 0x1494171852d018f 0x2a4c28f83f91e8a) (w 0x544066c09b0196 0x8e20adc03f0016 0x192c02185950aa2 0x1e742678f571c5e)))) (q (q (q (w 0xeac45e853d05d2 0x203c42d80f70a2e 0x22f4138837f06fa 0x14b40ad848d090e) (w 0x56e04d8f450196 0x3c00580930d49 0x2b1a0b2c37f0196 0x11d401bc6a5006e)) (q (w 0x32c22b837f101e 0x216c24688bd090e 0x26c7aa816506fa 0x31a0b2c0cb1526) (w 0xfe413885590a4a 0x12cc56c851f0952 0x3c65f809b0196 0xa5c01f80d50016))) (q (q (w 0x14947ab403f82ca 0x14b42bb82710b2a 0x3d140e78f850766 0x121c4bd8941116e) (w 0x22f407b80cd08ea 0x8441be885b0136 0xdfc40780830686 0x59445680cb007e)) (q (w 0xfe005803f02a2 0xfc04d864d02b5 0xaf201fc09b1eaa 0x764050409b821a) (w 0xb2448b8b0a818f 0x33607f84c68197 0x19f2003c005000d 0x1433f410d800a))))))) (q (q (q (q (q (q (w 0x56e002882c82a3 0x19ca0b2c0050e19 0x142ab41b5800a 0xa5e00285bc852b) (w 0x37b214ec0051b51 0x1406142a1800a 0xba60028e5a8187 0x390218bc0051571)) (q (w 0x1430b4337800a 0xe7600283b886e7 0x12a1d5c005180d 0x147dd404b800a) (w 0x7de00281f68773 0x1a220f9c00503e5 0x1405d43bd800a 0x7e002801e8177))) (q (q (w 0xb7a1e6c00516d9 0x1402f42df800a 0x1600283c280bf 0x5a21e1cf190b05) (w 0x1a840f98999009a 0x298c3a089290d6a 0x72c42d87d30a82 0x2b6406e8117020e)) (q (w 0x122c41c88d70b06 0x58433384cf007e 0x7ce56b8c0c8397 0x359c58882e311e5) (w 0x7cc3e9891b0ece 0x72c09781430fde 0x133c46583771112 0x72e1be885b0cce)))) (q (q (q (w 0x72e0e5837f101d 0x130c0f9c3b313ed 0xdfc40781190546 0xfe4202837d115a) (w 0x1da428f8ad901ba 0x122c0e58f190786 0x27dc45641cb807e 0x18c426186230766)) (q (w 0x72c28f83f90d52 0x1aa433343c38916 0x3740e583c31e32 0x44c55a87688787) (w 0xfc24583c3101e 0xf0c35487ac8787 0x155402f41cb8396 0x89e0b0822680bf))) (q (q (w 0x36121e1c4db1a35 0xf0409243d582c2 0x10a654d8630824b 0x204a218c551069d) (w 0x1f6a21ecd5718ee 0x11363ff88151a8a 0x216c4298b290f45 0x11b620284ee88a7)) (q (w 0x204a18dc31b100d 0x192c4fd84d901ee 0xecc68584b50976 0x14d409244838036) (w 0x250416741258c62 0x141c2828ab700de 0x11d400d84cf07ae 0xf5e29a8ac6859f))))) (q (q (q (q (w 0x16d438282430685 0x55c42f424383ca 0x15b42dd82650c96 0x21643d1885b0a96) (w 0x90c45b834f0b6a 0x1494291805d010e 0x148424984750036 0xf5c1f583b3001e)) (q (w 0x1ac0478125059e 0x24202802708da 0x57c1f641258c62 0x67c1c18a4b0686) (w 0xd3c7d58569072a 0xf5c1f58125051a 0x17404384050926 0x148429a86310a4e))) (q (q (w 0x9c004800f023a 0x101428f846d011e 0x147c0ba8428823b 0x10c208ec405023a) (w 0x496202857f0112 0x1e7c40681d903f5 0x120a0abc7fb101e 0xecc2b587530e5e)) (q (w 0x20340ab81d90c06 0x2d0a0abc7fb100e 0x192c42f89fb16ee 0x180c01b83b31a16) (w 0xc840ab801b0ab6 0xd3c2a5856d0842 0x128402e85b50dbe 0x3c3c3851f08ea)))) (q (q (q (w 0x21c047811d024a 0x1014013846d00d6 0x1524585415f8012 0x994614419f806e) (w 0x1e8c42d845308a2 0x16ec00d815f033e 0x15b4210832102ae 0x16d436f834f0a96)) (q (w 0x147c23a84a100ba 0x474092800f0f0e 0x11b40358087011e 0x57e0048405004e) (w 0x214c18d855b006d 0x1084190815702be 0x16d436f854b0ada 0x1e1c23a84a1069e))) (q (q (w 0x474092801b0a3e 0x1ac043805d011e 0x1014007800908da 0x1c441e4037804e) (w 0x79416987af1a06 0x3740e38a3d01a6 0x17c42b08285054a 0x7424585210a52)) (q (w 0x366c2a8869d083a 0x3c1a785b5191a 0x1840978027080a 0xdc0a3814d00b6) (w 0x17614782dc801f 0xdc0a681471e61 0xdc00780610dbe 0x18436f4087880a)))))) (q (q (q (q (q (w 0x23e01b8405001e 0x3dc17185210775 0x10fc485814d025e 0x2a8400d80870872) (w 0x1842da869d004e 0x3c01b805b080a 0xdc0a6808f031e 0x1e541b0400f804e)) (q (w 0x1714032821e806f 0x3b94182405b88aa 0x230c3ec80eb1186 0x19603a823c80c3) (w 0x1cdc2a280130131 0x223a03ac53d142e 0x1124030818300ca 0x3dc18c40619186))) (q (q (w 0x1864618061102a 0x32c468b837d00e9 0x21844618449013a 0xe04430406580c2) (w 0x17da030c06500c2 0x524009406585f2 0x1d628584750a06 0x286a043c4331881)) (q (w 0x35a41db85771e02 0x1d440a80871166 0x1f6428484ab11a2 0xb7416c81cf05ee) (w 0xeaa03ac3b3099e 0x5a403f8337053a 0x5940ad8ad702da 0x12ac468840b076a)))) (q (q (q (w 0x133c42288e30a12 0x2182043c47b08ee 0x17ec341807506fa 0x28944a086af0df2) (w 0x22cc267808302da 0x20c4a040758fb2 0x133c4598075010e 0x21e6018b2080eb)) (q (w 0x23e45882ff0f91 0x1a4a04ec1b50cf1 0x367c11c40d38a9e 0x49622380aa823b) (w 0x5263e98e2501c5 0x2e7415883e30b15 0x1bdc39b838d071e 0x3b4465187c282af))) (q (q (w 0x1714138415f90ee 0x7c607f81f083f7 0x2f4a10fc2490f99 0x13fc71742398a9e) (w 0x13540d186ca847b 0x90e1e282708347 0xf2146c2a30f59 0x6c4328403d891e)) (q (w 0x115c21c428f8366 0xc165668270859f 0xd0a07fc0ff05c1 0x6fc14742e1854e) (w 0x6cc3c883608633 0x1c38a83fa8707 0xb7414283928757 0x22021c9c1d917b6))))) (q (q (q (q (w 0x2ec4ff41c98392 0x1b9c30789428777 0x66184801908ea 0x1fa21ebc6630939) (w 0x91c39c44058a62 0x1e0c3cb87788817 0x36d47b689fe8843 0x10ce4f280e28863)) (q (w 0x1a0c4f18065096d 0x12143c240659262 0x114e23a89408873 0x94a22ac6f70e91) (w 0x2d0a236c1a7034a 0xdc46c544778e72 0xac42743718a1a 0x22c223dc0f70057))) (q (q (w 0xb8a241cb1f1686 0x1e3c58544858a16 0x7340a8874a890f 0x3dc15e899c891f) (w 0x1d24427449381ba 0x22224bc87d1162 0x12763658bc10aba 0x11f2100c1910401)) (q (w 0x434115830b0692 0xf14014422b836a 0x133c3658f5a8053 0x133c03589548617) (w 0x17820d1c6cb0346 0xb220abc44702ae 0x91c0b486fb065a 0x172c272447d8bb2)))) (q (q (q (w 0x7841f286850422 0x150a0f0c69b039e 0xee42a044a18882 0x128418086810773) (w 0x3cac69f8f328603 0x1b3c17144a381fa 0xf343a084a3095b 0x206c2e1847904aa)) (q (w 0x196c37c80fd10da 0x12d62e184ac895f 0x21b440d83bd10e5 0x12be257886710d6) (w 0x12ba25fc76302ad 0x1d045a144af8cb6 0x77c0298252898b 0x3d407786c3036a))) (q (q (w 0x380c0b5825d192e 0x27c435a83cd182a 0xb4475e84c51252 0x206c436856302c2) (w 0x11da0dac87910ee 0x2124165847b048e 0x171c018899d036a 0x6d64358877095e)) (q (w 0x12c1fc87211a55 0x3af423bc26303fa 0x111c40d886d02c2 0x21ac0da8873098b) (w 0x3bda0dac4af0a9e 0x114c1e944d58062 0x153c19b858101ea 0x114e64e816a866f)))))))) (q (q (q (q (q (q (q (w 0x20c1818c97066e 0x16245c644e389b2 0x1bec30a83db1262 0x1d5c3b7867904e2) (w 0xcdc2c0838b13b2 0x21142a78563065a 0x5bc1c543378cb2 0x24c437b86410c86)) (q (w 0x25543578915088a 0x95c271833702d6 0x19642c6884504ba 0x135404184d902a6) (w 0x2e642eb81b50ac6 0xc42e3899d0a9e 0x111c23b416f895e 0x20c46f884111e2))) (q (q (w 0xf6e2e0862e866f 0x1f4c22981610289 0xf6c4ce80830612 0x5162a78aef0442) (w 0x7d2184c5311a45 0x1bdc321838b068e 0x1abc48a84451262 0x514184816b12aa)) (q (w 0x163441c8a9504ae 0xf6c4ce84d90bca 0x158c0b08aef0442 0x25ba0a2c0830a9e) (w 0x153c19b81450bca 0x5160b781b5095e 0x12fa0b7c1350201 0x34920fac6f71bde)))) (q (q (q (w 0x8860a284af0062 0x51411085e51195 0xc475f4145836a 0x1d94536810a836b) (w 0x56415f82e7197e 0xf52110c54f057a 0xcb41958237031a 0x7845d782e285cf)) (q (w 0xb9c6fa86f7127e 0x219c0da8ebf115a 0x78625781450a9e 0x13640f080190f91) (w 0x22944588221133a 0x11f200cc4af028a 0xd84249899d09b2 0x22b400c884f0ae2))) (q (q (w 0x219c45888a5036a 0x66257854f028a 0x3dc0324145804e 0x2d0c39c818f036b) (w 0x100c044899d09b2 0x640a28f591e56 0x3ac400cc01907e2 0x7860188d10828b)) (q (w 0xb9e00c8863028a 0x27c414181cf1cf9 0x25543a083b30666 0x267426c8c4f0d82) (w 0x218c0b082211a66 0x222444080bf111a 0x51400c887d05ce 0x1bac72782828443))))) (q (q (q (q (w 0x259c3a083b30662 0x267426c8c4f13fe 0x88442583610926 0xb9c05f81450a9e) (w 0x64440888d10c6 0x10fc09781a28033 0xf2c4e784fd03d6 0xfc20d1c4030d96)) (q (w 0xd8c00cc019028a 0x18c43548028828b 0x9545094029840e 0x2ebc095855f039e) (w 0x18c429085270b22 0x3afc018854f0106 0x7ae00c81450062 0x1484586851707a5))) (q (q (w 0xb9e29282218a9e 0x7ae0a2801903d6 0x1bea184c54f0b01 0x7e43184337848e) (w 0x18c429a8c30868f 0x7ae00c81eb0806 0x6417381e110c5 0x344200cc14503d6)) (q (w 0x117421a41458a4a 0x2d0c43541e18782 0x120c47841eb90ee 0x13842a042e79686) (w 0x5962508b0102ca 0x6c60d881b3057d 0x2672079c0f302d9 0xf9441c43cb8b06)))) (q (q (q (w 0x1aa431743d5834a 0x10da1edc5210a46 0x11de00c84458aa2 0x21cc43385510989) (w 0x1544309801908ee 0x1be4795865b0032 0x1784118809e88ef 0xc0c18383871ade)) (q (w 0xd8c23b409f8afa 0x1d2400e42319d62 0x10162928404870f 0x311223bc11700c5) (w 0x219c439800700fe 0x4c40bb8bbd0d72 0xfe443587df0266 0x149429882e301ba))) (q (q (w 0x4bc24585830afe 0x1c1a003c8791036 0x5c40d87df053a 0xe2443c853100c6) (w 0x64118887710f2 0x111c65086c088fb 0x2e843a4448389b2 0x267443b838909b2)) (q (w 0x14c43ef44af9092 0xe247518783003e 0xb2c25788730afa 0x1c4ce847d1092) (w 0x6443b887910e2 0x11dc2c140078462 0x12be39d893c88fb 0x10141968063037a)))))) (q (q (q (q (q (w 0xf62080c1350202 0x11f403080b51922 0x1fd4476832d025e 0xf660138ebf026a) (w 0x23440c98e730f71 0x23e43fa8ebf07b2 0xccc19681350202 0x17944784101804e)) (q (w 0x120a1ecc0271162 0x28cc69087ef076e 0x11f44ce853102c2 0xf642028135025e) (w 0x3afa1ecc027026a 0x4041ec88f30bca 0x1c1188019004e 0x37407b83ca8203))) (q (q (w 0x1f741ecca870797 0xbe41ec430f861e 0x313a1ecc8f908b2 0x14c41ec44c59452) (w 0xcc41968101061e 0x8c40978007026a 0x1bdc04f838c800f 0xc3e2288b608203)) (q (w 0xcb64bc874f0df5 0x23243e881990f61 0xfae1f585a487b3 0x2682036c06d0455) (w 0x190a115c5c307d6 0x27b413343eb8842 0x170c5de85a48843 0x13865de82e289ab)))) (q (q (q (w 0x1382271c48b0759 0x4941c444e18916 0x122c27088731d7a 0xe26013886702c2) (w 0x842da82550db5 0x27047e2843f0b86 0x5ac41286b107f2 0xe244ce83b70106)) (q (w 0x86438802710ce 0x12c40e687450d75 0x3af40b586af153e 0xe244ce83b70042) (w 0x58443b887110ce 0xcac1c64021804e 0x245437b873b0a72 0x6f4031438982d6))) (q (q (w 0x37fc11b84b1927a 0x9d4683852506e2 0x22c423c825504f6 0x9c1c480831a2a) (w 0x8c4003802102c2 0x246c17142378032 0x18846ff8e0d01ae 0x58413585250bca)) (q (w 0x1884478426b804e 0x9d42f283a884eb 0x245439b826b133a 0x1884456427582d6) (w 0x40213ac02704ea 0x40635889151472 0x84c6fa86ef0669 0x1b740dc82910692))))) (q (q (q (q (w 0x4040b480ef0186 0x6f44218303060e 0x1f240cc8dff01ae 0x15f41318d15093e) (w 0x22b445588a7104e 0x267413a80831162 0x58401382d104d6 0x1c00c82370042)) (q (w 0x2b3423540218462 0x11f423b810199c6 0x18e245816100c6 0x81c2088a8d0b19) (w 0x3afc43c806311a2 0x9843dc4213804e 0x4ec3ec858d0332 0x345c21f8b4311a2))) (q (q (w 0x270439b8213133a 0x21e40b586b1122a 0x1bb40138ebf11da 0x23ca09dc02702c2) (w 0x23e475f813b0bca 0x64013802110f2 0x1fca010c0070462 0x14c4359813b85be)) (q (w 0x267407b84210a4a 0x8c4003816b09c2 0x217c43b884111be 0x21d2109c0830042) (w 0x1d2423d8859018a 0x267435789e3084e 0x8c448a86f7070e 0xe5c26a42378032)))) (q (q (q (w 0x8dc041816a84d7 0x84e01080070426 0x125c31c822b158d 0x18e4646422b8032) (w 0x374271899d08f6 0x5a40b5806b046f 0x84c11586f7122a 0x84e01080070462)) (q (w 0x8ae4788125119d 0x5a413ac0dd0759 0x2c7c3a086b50523 0x149424588f1119e) (w 0x21ac58f887285bf 0x1cdc27180dd0842 0xc1e00e82f90a4a 0xb7c18389150521))) (q (q (w 0xb9c46742918916 0x1cc54b8e750332 0x21dc478885f0842 0x84c010801911d6) (w 0x1cdc35889c1084e 0x1ce0038169122a 0x13640628b9d11cd 0x214c359842085bf)) (q (w 0x1cc16f852510d6 0x1abc48a89e30e6e 0xa444ce847b02d2 0x840038019084e) (w 0x4ea039c2130462 0x4ee42088df0a62 0x233a148c06b16e1 0x267459585250276))))))) (q (q (q (q (q (q (w 0x21dc42f88b1049a 0x219c13a84208277 0x122c00e824d05f2 0x15c423d842084eb) (w 0xc1e118884f10ce 0xb241c782b904d1 0xb2c43987071b4a 0x24c4436881b1092)) (q (w 0x9a648a86f70d5e 0xcd62928b4310a5 0xd260b489150e6e 0x9a41a482f90841) (w 0x9a6118801902d2 0x19d43d1844f08ad 0x5ac035806d191a 0x2d0c3a089290d6a))) (q (q (w 0x215440b852510a6 0x3d407b80ef1092 0x2674183840304d2 0x64039813b04ea) (w 0x5841188021000e 0x24a43c5406d8426 0x150405e874100e7 0x13e415188d10a5e)) (q (w 0x26743ec87ad099e 0x108406e80f701ca 0x21e447c886105f2 0x8c4003802100da) (w 0x45c204881c800f 0x862c1857f0c0a 0x1cb41fc89c11bd1 0x7aa036c0c50f3a)))) (q (q (q (w 0x29145e440ef8e6e 0x3bc50b8729085e 0x34947ad806d02c6 0x2974433887110ee) (w 0x197c0978021133a 0x278c06d406d804e 0x380c65a86af07f2 0x267452e886710e2)) (q (w 0x9c32f812f0042 0x103402a83aa81b7 0x2d202acd17085e 0x15439080050332) (w 0x2dc0b18dcd01ea 0x267452e806d01b6 0x58432f812f0042 0x219c438881b10da))) (q (q (w 0x18c43b4021804e 0x4ac696826680c7 0x158429380dd0212 0x122c0318d250a46) (w 0x8c400380210cbe 0x1bb422940638032 0x267443b81611a4a 0xc20f406d804e)) (q (w 0x56c389872307f6 0x278c4128d17081a 0x5a435889c10d5e 0x279c26e84d30dda) (w 0x219c438886d02c2 0x36e013865f14ba 0x66409585470f49 0x36c6e6865f0322))))) (q (q (q (q (w 0x84031899d00da 0x1c32f801910ee 0x152010c1610462 0x1964010405581ea) (w 0x3fc1c14021800e 0x198c6484063820e 0x14ec0318f1702be 0x212443b865f10d6)) (q (w 0x1aa40f9860c80c7 0x5dc4338ad500c6 0x2b6406e83f90812 0x6424585830afe) (w 0x4bc0108231000e 0x1b611a894280c7 0x267443b886b1eb6 0x107c14e872681b7))) (q (q (w 0x1a946f58a5d03ba 0x1bdc035873113aa 0xb240658131003e 0x36c293812b0fbe) (w 0x4bc031899d01ee 0x206c11880070cbe 0x212400c887110ee 0x1a6200fc0210596)) (q (w 0x369405784cf0cce 0x24c40ae867b0c82 0xd541ac866303aa 0x3da457c86af0256) (w 0x1c32f816904ce 0x21c443b881b10da 0x8c400f82cb1092 0x1f7a031c0190042)))) (q (q (q (w 0xa8c4358b110a5e 0x1eb43e184cf09f2 0x8c403180dd01ca 0x841658849000e) (w 0x278c1008c1c80c7 0x4ac1ac81d51262 0x29cc1338f690d5e 0x267406d80f71656)) (q (w 0x2124165801f00c6 0x1c32f887710e2 0x1c32c80190042 0x7e245826a800f) (w 0xb8c31c8b83010d 0x86201824d0b86 0x1e72031c06b0d49 0x1f82043c169025e))) (q (q (w 0x36e43181350a62 0x13840b58c9d1339 0x223c06d888d0106 0x1c431887d0cb2) (w 0x36e00388810462 0x21f44ce89230905 0xdd47098f1681df 0x160c0ae85311096)) (q (w 0x4d43f080ef08fa 0x21f44438863025e 0x122c699812481df 0x21f4444823102c2) (w 0x2ec4b34109800e 0x4244ce40bb89b2 0x222405f80ef0176 0x207c118887d01b6)))))) (q (q (q (q (q (w 0x220400c8887111a 0xf441040bb800e 0x3c22784a90cea 0x36e04286a50806) (w 0x36c2ad845708e5 0x2140b08403191a 0x6400382310176 0x1c0a288628177)) (q (w 0x2b342f740078176 0x3df459740bb8916 0x119a06dc4350766 0x3be4d0847f0c4e) (w 0x12a084c62704e1 0xe3a08bc9f108da 0xec433413b84da 0x4ee17a813a8077))) (q (q (w 0x1f2203fc07f01e5 0x4c00340f38956 0x363c1198478828b 0x108c7f3415b94f2) (w 0x3ba0aec48b0ade 0x165413840ef8b1e 0x58e1bc85a282bf 0xbfc60c41d586c6)) (q (w 0x1abc2928ef9048e 0x7764ce80f71c06 0x374a0f9c5251d7d 0x196477c824705fe) (w 0x380c0ee86af0cbe 0x7544ce80f703e6 0x4c1bc804506c6 0xb8a0eecf2b03ab)))) (q (q (q (w 0x120412141f3878a 0xa8c100c4c70996 0x196c3e1878d0427 0x37407b80e5133a) (w 0x112425a8f328463 0x1cdc2a186f90076 0x8c432d8e03122a 0x124c07ec0fd03ba)) (q (w 0x94c19782dc83bb 0x9c4004808c8463 0x8c40e78baf1a82 0xde42a7830906c2) (w 0x58c0f5899c8013 0x1a0c36987370012 0x20c35786b1122a 0x77407e81d51c06))) (q (q (w 0x2360f186848013 0x3da450f8197011d 0x73c2988d2112ce 0x267413884d9175e) (w 0xc24018836115de 0x22c44528ebf0a9e 0xde407e81dd0012 0x2600981d502c2)) (q (w 0xac047c379031e 0x216a015c3790012 0xac22c80311e02 0x213c0ea885313f6) (w 0xde4004808f003a 0x100c04440098026 0xae00480f7133a 0x22636586a91e55))))) (q (q (q (q (w 0x14f419081a310d1 0x22600486cb0112 0x23e37c85251e55 0x2d0c043c94b010d) (w 0x14f47ac872b0806 0xac044899d011e 0xde40c780130012 0xac1f880088057)) (q (w 0xae2ba87988013 0x17443a0806b0e7d 0x1b2c26784a50a82 0x2262458aeb01ba) (w 0x100c5a184d9010d 0x23e55888b0810f 0x3f62c88d730471 0x58e20181f902f9))) (q (q (w 0x20f40b3832f0ee9 0x3f62a780fc82cf 0x153c1848b9904e1 0x97c12d831682fb) (w 0x75658f88aa8347 0x3dc04341dd82ee 0x3140438ebe83d7 0x7e60098a771df2)) (q (w 0x123a0d1c1a312e9 0x4bc1e541ab8356 0x239c39b81dc8463 0x7760b68fa7122a) (w 0x20c37685311345 0x5842bf817703ba 0x278c39b82de83bb 0x1abc48a88eb1156)))) (q (q (q (w 0x1d42119cb0b1f4e 0x22c40d582dd0afa 0x1f470888ab1b76 0x8ce0b082330106) (w 0x8cc043816f1df1 0x4bc00981dd133a 0xccc1188331026a 0x4de32d8139026e)) (q (w 0x3e9c03586a51bfd 0xccc11881371192 0x196c0b0812f0662 0xf43078958826f) (w 0x53c53b896f1df2 0x338c663800f049a 0x2b3426783b308d6 0x122c3d6854b099a))) (q (q (w 0x5841bc83cb06c2 0x267406e80130012 0x4e632d803d81ee 0x5be7c28b1f1b75) (w 0xcbc45588a70345 0x20c03e80771c22 0x5bc0d1c16705ba 0x1b4c357868302c2)) (q (w 0x5a448a87370d62 0x25bc6be8e2882df 0x152c0b7824d14ee 0x1964009865b06c2) (w 0x5be0b486af153e 0x68c6ec82df1b75 0x1abc4f1868302c2 0x245439b86b10da6))))))))) (q (q (q (q (q (q (q (q (w 0xa440b341a382d2 0x152c4758dd90ad6 0x26740d18613010e 0x1abc54f801302de) (w 0xa2c0d5416f82d2 0xb742b3807d00ee 0x232c681891f02ce 0x2a7c0b7865b1192)) (q (w 0x4e40b486af0d06 0x4c0048379026e 0x36c22e82e2826f 0x100c5a187371222) (w 0x11ec78040db801e 0x26043d180db109e 0x742be899d13f6 0x214c42d845910be))) (q (q (w 0x196c009813710b2 0x17a209bc00906f2 0x42c2d48d1504fa 0xde41b0857f0d4a) (w 0x11d40cf410b80d6 0x122c16986f08273 0x16640fd416f82c2 0x68e0978582833f)) (q (w 0x68c0eec47b1339 0x11620fdc0dd06f2 0x267407b82318042 0x3740fd85830467) (w 0x7ee097800906f2 0x3e9c519853114ed 0x5841bc801d0216 0x3e9a085c12f0012)))) (q (q (q (w 0x8d653b84590dda 0x28cc3ee87e71a41 0x11e4298854b04aa 0x42c4ce823502b6) (w 0x42e004816106f2 0x3be211ac12f02ed 0x267400980870042 0x7ec08582350487)) (q (w 0x2409a83310666 0x404663410b8cb6 0x240b085830916 0xde40ee865b01ba) (w 0x5bc11941018cb6 0x196c00483790202 0x1bb40ec81668203 0x11e20eec16114ee))) (q (q (w 0x740ee801f04fa 0x4c32d800906f2 0x1ed46cf41dd826e 0x11e413c827306da) (w 0x7e40fdc5c302b6 0x196c00481dd133a 0x4040b486af13c6 0x90a0eec1370216)) (q (w 0x42c08081dd02de 0x40609b865b0012 0x9f40b38097046d 0x4d423c8d031bfe) (w 0x349401085310fd2 0x240b0837910a6 0x25e08081370cb6 0xb7416d82ab0739))))) (q (q (q (q (w 0x13602681d900fa 0xec36b819719c9 0x21ac2a8810f0c26 0x4c43b88730afa) (w 0x2674004887103b2 0x212407287c301ee 0x212201dc09706f2 0x25c01d8379007a)) (q (w 0xf62a886128077 0x159c0bb8b090ea9 0x184c043854b133a 0x5a4026816c8203) (w 0x402026c6b50dd6 0x4c43b886b007a 0x219a080c87103b2 0x21ac01d81011bca))) (q (q (w 0x4c43b88730afa 0x25c43883791092 0x8d40b7403b8012 0xde442480f7133a) (w 0xf401d809710d6 0x18ec2a2410b8012 0x17b4341843f05b6 0x25f40b682550d5e)) (q (w 0x1d0460f87a500e2 0x42c080804d0af6 0x24438803d03b2 0x21dc43583791092) (w 0x40601d80970026 0x42e2a884370df1 0x393414641378026 0x1ac436982530422)))) (q (q (q (w 0x68c0ec8ebd02d6 0x3944ce87c3026e 0x21c40b080dd01ee 0xec1bc88490012) (w 0xa4a0b3c0970202 0x1b6416e82170006 0x1abc33c86830d8a 0x25ec11182f305fa)) (q (w 0x3af470089e11c06 0x219c0b3813703b2 0x206c43681610202 0xde4424800910e2) (w 0xec04b801310ee 0x212404bc35d0077 0x152c309410186f2 0x76402687550ace))) (q (q (w 0xde4424803b06c6 0x21c400988770afa 0x4de00488730202 0x38047cc8d1319c9) (w 0x40409b886703b2 0x21c4424801310ee 0x40601d800906f2 0xde404b801d047d)) (q (w 0x10a204bc1610076 0x5dc0ca814f0146 0x28e00781610076 0x137c22c82ff07d5) (w 0x3be46be819b1e2e 0x28c4ce852512de 0x1964009800906f2 0xec080865b012e)))))) (q (q (q (q (q (w 0x6741a680b48147 0x25c32c80090a4a 0x4de01d81010cb6 0x2f20a7c1950075) (w 0xec29e8135080a 0x6743d140bd829e 0x267409a83b716ba 0x149c427801d0fba)) (q (w 0x28c09b885910b6 0x196c01d800906f2 0x67404940a38202 0x117c0078b1b191a) (w 0x28c004810a8203 0x584080410b8026 0x2aea080c0a30076 0x346a09ac2070822))) (q (q (w 0x21c443387c31e76 0x4de4ce80130012 0x4dc05e843302d1 0x297478b8459133a) (w 0x4d44ce85251df2 0x241bc80970336 0x42c00980a30076 0x154461240098202)) (q (w 0x2a4c3528b9b0922 0x2b1a01dc00f0806 0x18e417185c31706 0x28e24680cc812f) (w 0x2f658f8e5706c1 0x26746da84d90775 0x200c3fb857d017a 0x203c312880d06f2)))) (q (q (q (w 0x204a066c0091eda 0x20340ec80cd0026 0x2440380090c4a 0xdec0fd81e4819b) (w 0x3361bd80cd0012 0x4061bd80091e61 0x2674085c4d91301 0x204c406857d049a)) (q (w 0x60c3cf880f0c4a 0x4d60808009032e 0x354c12680db1339 0x203c3128813101a) (w 0x4d41bd800906f2 0x40406680130202 0x4d61db83ba819b 0x4de00480cd03c9))) (q (q (w 0x29dc77c8bc31e2d 0x53c22880b4829f 0x4dc0c1818712de 0x3ac2054137819a) (w 0xbfc6a7899d0a8a 0x2d4309836109d6 0x60c0c38ef91e2e 0xde409b86250a9e)) (q (w 0x4c00480cd0202 0x241bd8806819b 0xe5423c40cd819a 0x3cc431240cd819a) (w 0x2406681e481d7 0x40629280cd86f6 0x1f4a09bc00903c9 0x4da063c0c70afa))))) (q (q (q (q (w 0x40608080cd0316 0x9c209bc1b30359 0x424327414f8b32 0xdec3fd41098b2a) (w 0x33606683790012 0x24066810107e5 0x26e45a1400986f2 0x190c0918780819b)) (q (w 0x242ce41018afa 0x5860048eb08247 0xc3c79b81811e65 0x21cc433857d1c26) (w 0x58417c886b10e2 0x3d6401e81230cb6 0x36c00d4167888a 0xc3c3d280db849a))) (q (q (w 0xb2c431886b02ce 0x21dc2be800905a2 0xcb4431416990e2 0x15f400482d10596) (w 0x21ca0b7c1d910ee 0x42c3d3416982d2 0x2412680db10fe 0x223444088890afa)) (q (w 0x59c1688009110e 0x26e412680508217 0xbe416889790dfe 0x1da404887b680a3) (w 0x59c028803f001e 0x1c02028c10b0246 0x247c1318a8908d2 0xb4402888cb1a06)))) (q (q (q (w 0x284a028c10b05f2 0x15ac1a583b31ea6 0x1d54298854b0fe6 0x23c4131843b0c26) (w 0x42c02888eb1bb2 0x4d2028c2d102d2 0x76405e887f09b2 0x222405f887d0afa)) (q (w 0x2440f88871102 0xcbc596409185a2 0x98c0ec816f12ea 0x2f64bc86f7127e) (w 0x25e437f89b903aa 0x1d52085c05102ce 0x4f453487ef00e6 0x2b342a585030766))) (q (q (w 0xd843338113099a 0x1da443982d115a6 0x277c0a44073807e 0x287c0c088e7018e) (w 0x6c1db813512ae 0xbe43b481bd00e6 0x3e14473803f1072 0x6a039c8ad05a2)) (q (w 0x14c42bf897f1d1e 0x21cc03981470812 0xbe409180090216 0xb4402881670122) (w 0x232405e88ca80e7 0x59c04882f900e6 0x1d0458f407380a2 0x22c443b843b0123))))))) (q (q (q (q (q (q (w 0x2234478826311d6 0x14403988cf0012 0x13645da8c4e80a3 0x122c23384d480e7) (w 0x1d4a00fc529003e 0x7c00d8bdb019a 0x2234440802110fa 0x59c1688009110e)) (q (w 0x31e028815b0a96 0x42e02881670041 0x44e0288167003d 0x1cc4648bdb1149) (w 0x26e408581130036 0xbe437b86ff1222 0x152c2e182d10e92 0x42e063805102b6))) (q (q (w 0x6c21d875517b5 0x22c423c801f04aa 0x42c43b88eb0042 0x152c0b382d1018e) (w 0x3aca028c05102b6 0x2f453b40c78012 0x31c17c803d12de 0x144063403d80a2)) (q (w 0xc3c06f8f16817b 0x3afc53b857d128a 0x2f417c8d2512de 0x3be40288123007a) (w 0x31a43c5403d80a2 0x4aa06fc2f90fea 0x2c640b8410b82f6 0x44e201848b02ee)))) (q (q (q (w 0x1b600d8f3f00d9 0xbe416888790226 0x2aa40db41138df2 0x3c20180d100b6) (w 0x24a452080b480b7 0x2d0c09e87410076 0x196402d801b01be 0x2400382d10226)) (q (w 0xbe401e80510246 0xb44036403b817a 0x2ee4534403d85f2 0x7644ea891105b6) (w 0x5941ac803480b7 0x1cdc164838f182a 0x122c2a5805b0dee 0x206c43c803d06c2))) (q (q (w 0x1be405e82f905a2 0x29dc01d8ebf02a6 0x5ec05a403580a2 0x1bdc1648a410256) (w 0xd84245854b00b6 0x1be417c82d10012 0x2d40858e8e807b 0x196401e801b00c2)) (q (w 0xec75f8a77006a 0x14409182d10012 0x3be40288d25017a 0x14940f2403580a2) (w 0x2400380350077 0x25e449485f2807b 0x149401a40518afa 0x37421480ba80c3))))) (q (q (q (q (w 0x275405082db0036 0x3c5c09582c90dee 0xbe40ec818502fe 0x18437c8a77018e) (w 0xf401a82d10012 0xd42928ef8807b 0x11bc69e4035807a 0x18620d8b48807b)) (q (w 0x4e201ac0130069 0x1b63528a9300d6 0x221c0428b7114d1 0x19e033833a8143) (w 0x2d6595812f00d9 0x12ac015814f0ca5 0x17e268805e817b 0x2f401585c50281))) (q (q (w 0x17b2068c7c90f56 0x37e2338141033e 0x6c085c9bb00e5 0x42e08587488227) (w 0x100c2a28ef30035 0x3a9c433830b1686 0x1bfc4dc887710d6 0xb2c439897906c6)) (q (w 0x2401a82d110c6 0x100c1a341238cb6 0x26e425a84a28257 0xd43a4849d0dfe) (w 0x170c3a4811310ee 0x21dc165886b0df2 0x48c32d800905a2 0x150a089c36302c2)))) (q (q (q (w 0x130465d412386e6 0x40c0698ed10f86 0xb4415e809b01ba 0x153c00480190c4a) (w 0x34e43b80350226 0x342458180d50375 0x10fc5e986e70a6e 0x1514433857b0c1e)) (q (w 0x26e41f78ea30c82 0x1bfc00d8f5b1262 0x21ac4bc80d30df6 0x189443182cb10e6) (w 0x56c16880090032 0x34e01a81130a9e 0x56415e809b08b5 0xa14736409b8a9e))) (q (q (w 0x1bac1388537175e 0x1d041848aef0c1e 0x21f405f8b9d128e 0x153c0ad888907e2) (w 0x26c00d888109b2 0x44c00480190c4a 0xfc206ac2d1006a 0x1efa081c0350226)) (q (w 0x2ebc0e781811cee 0xc2457789f104e2 0x40c43e8b9d0e82 0x220426c80d51d26) (w 0x6c2a7815b1112 0x2400c86250136 0x35608982d1006a 0x2cb4194832f0d99)))))) (q (q (q (q (q (w 0x334374410384c6 0xca46868536819b 0x3d5c066898b050a 0x2ebc0e781031196) (w 0x56c1848aef04e2 0x189404d801b0a9e 0xd408980090032 0x35417c80d305a2)) (q (w 0x2bbc0e784bc819b 0x23c443b81030612 0xd4089854f02b6 0x942069c009111a) (w 0x73c1438313073e 0x7d45d7893f13aa 0xc24577857104e2 0x233c13180d307e2))) (q (q (w 0x223442088df11e2 0x6c2b180cd10ee 0x2400c86250136 0xd4089854f02b6) (w 0x3afa066c52505a2 0x6c26c896f07de 0x184c17c8d2505a2 0xb4404d854f018e)) (q (w 0xd400c81130c4a 0x33477c8009019a 0x70c15282148033 0xf4c2c8849117a6) (w 0x26e2a7830902fa 0x1cdc3c981230719 0x26c00c40c78dee 0xb4401a8113019a)))) (q (q (q (w 0x6404d82208033 0x44c1688035019a 0x73c2bd87648033 0x26e2558e2e806b) (w 0x12ac066c1090ca5 0x165c5f18b3281a7 0x66009801881ab 0x40e00481450ff9)) (q (w 0x38aa005c00b0f0d 0x16ec1f041098956 0x48e0e78ed68227 0x37d209cc3b30995) (w 0x16ec73d413d9d4e 0x4f609e83450d16 0x1ffc403880f1006 0x34c20384648283))) (q (q (w 0xfd42e78c0103fe 0x163c2b980951b86 0x240a287fa812b 0x52600c818e828f) (w 0x36c4fd89810f45 0x7442f857d10a6 0x267424f849b0032 0x15f44308149003a)) (q (w 0x217c3fd88590cb2 0x64425884910b6 0x36e0138009000e 0x8c20a7c1990f3d) (w 0x9c06d8019031e 0x36c0a483f081b7 0x24a013c013004e 0x100c171860b03c2))))) (q (q (q (q (w 0x1d3430340db801e 0x56e00c845882a7 0x40a0a3c019028d 0x48c21641038cb6) (w 0x5143ff412384a2 0x6f463941618012 0x111c40980d70afa 0x203440780271006)) (q (w 0x35c0a08bec81af 0x203c403862504c6 0x51c0b081450ffa 0x35e01380090206) (w 0x5160a481038702 0xe040a3c0190039 0x27ea0b0c0d7028a 0x216409a815b027a))) (q (q (w 0x212c40b884f1452 0x51401380190012 0x35c1c08161133a 0x51c08a82bc826b) (w 0x45609a814501ae 0x6400483811095 0xcac1f2413d81ae 0x24a43b28df5039e)) (q (w 0x26143a0857b127e 0x27ec42f8b9d0c8e 0x64424884f1452 0x45409a8027028a) (w 0x4c081813d04c6 0x9c1c0885a804f 0x214a013c0d70032 0x9e00c80270206)))) (q (q (q (w 0x56a06bc199058d 0xea081c0270a4a 0x4c0138009000e 0x201a013c1030702) (w 0x79201dcde90e7a 0x40e00480070a62 0x201a08ac199100d 0x11e429282550962)) (q (w 0x204c0138f3103ca 0x1f6c1a580190ff6 0x1c3fe87ff0206 0x2400380eb0012) (w 0x12841dc40078026 0x1c1c0814881d7 0x2b600c80ac8207 0x9c00e89fb095d))) (q (q (w 0x2b43ee834b10a6 0x6442480091096 0x11400c84590206 0x4c00383810032) (w 0x1a004c327000f 0xa64003401386ee 0x9e1b280068033 0x1a022c219000d)) (q (w 0x159400340ad843a 0x4d60a680068207 0x1a09ec14b000d 0xd0c00341438286) (w 0x51e1b58006828b 0x1a0a4c009042d 0xdfc003414b86fa 0x56e19e8006829b)))))))) (q (q (q (q (q (q (w 0x1a0b0c341000d 0xda400341658672 0x5a61b3800682cf 0x1c1a0b7c0090d71) (w 0x186c00341718012 0x5ee6c1800682ef 0x13a0becab5000d 0x1a44003404f8012)) (q (w 0x606353800682ff 0xe720c1c5cd000d 0x1a400341858012 0x61e0048c1c80d3) (w 0x1a0c5c619000d 0x2433d418f9be2 0x65e6fd8006832b 0x2ca0cdc759000d))) (q (q (w 0x1e5400340b38012 0x67e1138006833b 0x1a0d1c0090475 0x240f341ad9506) (w 0x4a60948006836f 0x1a0dec1cb000d 0x24026400785c2 0xb0c02c828e8013)) (q (w 0x40201bc48b006e 0x20344098d5709b2 0x22c2026c80f1006 0x136440988eb191e) (w 0x16600d80e713f6 0x2182071c0b301c5 0x212c29387dd1916 0x6dc03f857081cf)))) (q (q (q (w 0x40607b86eb1bd6 0x37403784f70f59 0x72e2ba8ab2836f 0x2720eac20f10b5) (w 0xb24478407f80fe 0xe2a04ec85b1112 0xbe424341dd93b6 0x796248854c83c3)) (q (w 0x28e437b85e1132d 0xb920f3c6b1122a 0x6c14f806f0f3a 0x246c0d741f5835a) (w 0xe6c0d741f98f0e 0x39ec70641fb891a 0x198474981c91af2 0x8440d681af03f2))) (q (q (w 0x110c3ff41ff815a 0x98c6498978840f 0x2b1c17683b3040e 0xc8422b806b014a) (w 0x248c10340a58d4a 0x162103c01b1a66 0x93c48f86d113c6 0x162107c2631502)) (q (w 0x83c6ff82e713fa 0x33c0fa80a5040e 0x7fc00d87870192 0x16b4292851f08ea) (w 0x14a41c882710b76 0x4c0b2852d0422 0x232c0e287d2814b 0x9c42d6852503f2))))) (q (q (q (q (w 0xfc47885290722 0x594052880f10b6 0x2a052c0ad0a5a 0x1a9419080931db2) (w 0x287c68a81fc8017 0xe442d685250016 0x2b40528e0b0aa2 0x2e00981650a5a)) (q (w 0x1ecc4448d671145 0x4c005880f1f0a 0xbe4102400b814a 0x23b44478d7d1166) (w 0x195c7a28861102a 0x24e0168f471e0a 0xf9412789750731 0x3bfc04940a584c6))) (q (q (w 0x2c00980938aa2 0xa8c09c8a2e8017 0x1b443e2801b153e 0x39f406e80e501ee) (w 0x212c69981d912f6 0x3263ff8887111a 0x20c1fe85250455 0xd142b882f9028a)) (q (w 0x24fc37b8df512f2 0x33e2a88ce1014a 0x2ff452f876d013d 0x217c4278277079a) (w 0x33c40b885510b2 0x98c2a88ce10cbe 0x29f40ec82cc819f 0x33c40687fb1026)))) (q (q (q (w 0x33842e480c904c6 0x33e2a8800b0026 0x24fc1a286f70139 0xfc7088253000e) (w 0x4c67080cf1f0a 0x387204ec5510016 0x132c44083b3088e 0x6c06e81990546)) (q (w 0x3e4410289e10f8a 0x33e2be884b03b2 0x15e02b80530e39 0x28c2dc8ec91a79) (w 0x81c0b3836f0546 0xff470e81450766 0x2204092844708ea 0x3e3c0678e930332))) (q (q (w 0x34cc43e81d90afa 0x1ffc443888d1096 0x2c0098ce10b92 0x68c15a41398aa2) (w 0x43475386c907b2 0x75c07680531472 0x24bc37e8dbb03b2 0xbe44bc8a891462)) (q (w 0x716131868d034e 0x6c0a283fd0965 0x284c06e80f7068a 0x7146ec88b11c02) (w 0x75e131855119c2 0x20c00d85711d31 0x33840eb810f0496 0x2742a8800b0026)))))) (q (q (w 0x21d20ebc13904c6 0x1db40fac5e11452 0x217c13b804b0afa 0x33840eb885510b2) (w 0x2740d385510016 0x14204ec13904c6 0x1fec4098a7d03b2 0x4c09c809d101a)) (w 0xa3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15975330763531618607121),(3,56826228947471803238989939),(4,15975393834818532007958),(5,5030631862444421301096829496279155),(6,98967590600839),(7,1695883),(8,1121515066619011186),(9,193),(10,657604719695413264),(12,12148170866),(13,14362787926),(14,118209714733110),(15,626472622171585120709820137586),(16,1139543212312617074),(17,76473708761167727529427059),(18,114911180210230),(19,16980091061),(20,1085494518890553526),(21,1121513417552896114),(22,16913195123),(24,139104396042354),(26,127001244278823),(27,76171477238713923444752498),(29,827011651918212533547197653066),(30,344407132413706352813241351050181804916800),(31,16107331696),(33,9187428918740993122419),(34,1417387),(36,1013396787844857884),(37,130869909614858716412370958),(38,41210936217151953296274312369671954462),(39,1360250917920014374),(40,42041865998560408901883987963767840881),(42,454634357781584769180290890491044569432078),(43,2951834859805671014411),(44,56829527426906984994210541569772888146),(45,124829523920974710569369655),(46,11437499269896189689875),(47,33853797202363193859080249),(48,126458200187085),(49,13892796431),(50,1042382087327481035551121268758),(51,886440332763587273046881001542),(52,132502762266769),(54,7637645654190522294303),(55,963870386419859479),(57,871582634144947686614732644408),(58,41875732724544400567281170043352899606),(60,1121520565586559090),(63,389299644709947461460974352443612678209546),(66,105562713768000),(67,7637497035402818871318),(68,8523364149780802183199),(70,1040430481513177223),(71,9150512885652033036366),(72,237502095695951),(73,623996742056120854418201755763),(74,9335174030110903517366),(75,16980517071),(76,9298276029016866521177),(77,1139547608614084761),(79,61147003124512628422653508916955521058),(80,886434589000776918328268030007),(81,118761685459091),(82,6125857214987270779585624153710634),(83,7748326118632310038542),(85,7748069404107633582094),(86,1400971),(88,86448526675474818955157523),(89,103669964369482964613390361),(90,10552469908616882085919),(92,1013424829016571953),(93,8486515702033877745778),(94,9187564028380088311922),(95,8855365002463449587776),(97,1823976542863245327),(98,103367622153040725921095702),(99,560806111901621873221042717021718249398306),(100,41210733333634190430962012388487331882),(101,36573216069578322816000014),(102,9335174024612338565304),(103,2274937377350796994291594198132961987044565006),(104,5050916740674670393524106375135248),(105,9335174024611533095065),(106,9187519004480456212649),(107,74961702562588639820963870),(108,14228742344),(109,1139537713210572934),(111,1121528812594921617),(113,37481165033577533101498393),(115,96723363741598965079392304),(117,15054128486197920129049),(119,1139547611097522321),(121,9187455943089884610584),(125,2914878327861008392217),(126,1085494517279670386),(127,8486470661086244921458),(128,589416584438462400497975442789624952700959),(129,98415552807026),(130,932338591153078406),(132,1121530461325533337),(133,5132046388153896076777111945674807),(134,1823976541990764550),(135,14429347855),(136,98967590625448),(137,61149295034321960945753504327458455586),(138,711652863495634974),(139,15975330763532558131214),(141,75264635128894884081246356),(142,111062755410088),(144,1657452763561164865),(145,827035228702344553836226936846),(146,7748141471047520346126),(148,1139542659805020272),(149,132506655137999),(150,1040449725315596402),(154,1269899),(155,9150666051473898553478),(157,1441214007528054825),(158,1269907),(159,1121528813870301298),(160,5132066196407250982705413659443230),(161,1286299),(162,103366039781530),(163,16980091037),(164,163830185680906),(165,183),(166,159),(167,1013396787844857872),(168,1841990940500246534),(169,1121528813870243954),(170,103972048137830297382748184),(171,560846487607681651636061299331575784505378),(172,127008022519922),(173,1466539),(174,9335174024062515658866),(175,1121524415823773900),(176,1400987),(177,9298280541963484258419),(178,1548459),(179,16980091053),(180,12684992669),(183,26576126066),(184,27381432434),(185,139104395567159),(186,14161666199),(187,13557194866),(188,1121523865665241272),(189,139104932954293),(190,1720459),(191,136903292002418),(192,139103388999794),(193,13758972077),(194,4206091864025759563782),(195,62480652685583583982843168605641965590),(196,9150593985088062685334),(197,139103456174248),(199,16980394157),(202,282280554021248159845097685010),(203,16175087789),(205,1139547610493132953),(206,124259243548786),(207,8301854571868054609943),(209,163834547757066),(212,30238918754318),(213,513464784553852934),(214,14430060691),(215,94018043199622),(216,968354193495605362),(217,124804368777350),(218,1042382087327481035551121268767),(219,75263934125585839225192471),(220,14905419600110310195234),(221,92918531571846),(222,131955824672880),(223,99515601338502),(226,38219483505841432065270473586234351630),(228,614085966415816501892018495552),(229,75264487744112722557075570),(230,23757471843),(232,10588822941716185341966),(234,7626800101776549271042559341690934),(237,299615645461887276137289482254),(238,26296534923594534450675743),(239,10847144912192706764806),(240,36573216069575572896079886),(242,1116996623383289970),(243,710653753731745931708030648368),(244,126456052383911),(245,7637497035402819067935),(248,8265109703064537874528),(249,139103724822727),(250,7464553204346843173585067815911472),(251,15238852620565614968863),(253,7933050323378145271946),(254,8338838110569222242318),(256,1040450275608461462),(259,569517103203547658677396324416),(260,86748065148960638346387478),(261,792372908377162279003233984526),(262,9335174016365330169934),(265,1040449725114032278),(269,4169428079254035685393),(271,118207701319704),(277,614090803299812661020074434574),(278,1139547609419292786),(279,4169450602749730758716),(284,1044962119358152818),(286,1139547609352282265),(288,4868347819558284353864306998370330),(290,9150548930945954291766),(291,127247965455200005283831830),(292,123709487775768),(294,139102651015282),(311,37783396411920547626623032),(312,14228750536),(315,927841589400092687),(320,1121531011081502901),(321,127006881923186),(330,309519165997517732022256468002),(331,31133529438102815655477258),(333,508966138500620348),(335,1117015867252736089),(336,50180385232885341968700090921890496518),(337,119311441690777),(339,819754100241612915),(342,1139547610090487922),(343,4464621029226292109337),(345,9335174016363585175666),(347,176482018385942),(349,216195873938522126),(350,127008022642802),(351,124259243802738),(354,1657386792527724609),(359,954876934013198478),(369,2072776),(370,614090803521236674389132181591),(372,14351814606019314769930),(373,16980385997),(384,58488060295680909879444526587036581913),(386,968390482211733654),(390,2434136757675242939008448914014232),(392,9298280541962477576307),(394,1121528812393848946),(396,9298275986130812846194),(397,594280740356571460154268844119),(398,8523359645634908962930),(399,16980517081),(400,14564319436),(410,12987647338660928086070),(411,97024819964834275916177430),(415,1040440376916238450),(423,15168299147),(424,123709286916303),(425,2373319253934111589753369781477410),(431,1085491219147604110),(439,968386083359498375),(442,7932964726946336424000),(456,9335169523759611019379),(457,886458763679773548575596142614),(464,123709622509772),(465,13208765039629923311654),(466,136903627317395),(470,139102651039894),(471,2072789),(472,136904298930380),(474,436896997912944662),(478,34155844189820615022362655),(481,3800466176182080233497),(486,130869909677918457983942687),(489,9298276032865023705202),(490,1360219033223643171),(491,4612231007314452652088),(493,127008694263922),(494,7302553929377092452842147573727270),(496,61146921975065661993044060364001869858),(498,1360149214235279398),(499,9298280541963484332147),(500,1139547611097301070),(502,7416487435122425118868),(503,4169401058206027358264),(511,1121528812863619241),(515,136903762043084),(519,139104395927756),(522,4612122915974116933661),(523,14027432106),(530,972895730703474823),(536,4868347819559981494852036826742806),(540,136904366006386),(542,614085966415816501887655968798),(550,96723363592961483934146590),(554,15201256659941667119159),(555,116562259992721),(560,1139547609016713330),(563,132505379938449),(565,1638557),(566,20267163662),(567,626472924366146531271154008233),(568,9298194926832661831741),(572,16980517040),(575,136905574121681),(577,299615645240526346702414929947),(578,139104932798617),(579,3209985700643714883598),(580,8597218685024632193230),(581,14430134386),(584,14161174642),(586,9335174015815440072885),(587,792358098851404542563457613902),(590,1139543212379791567),(595,23878314304437908421132305),(597,136903761952921),(598,1139543212715466897),(607,68457675951880885720917222853313921058),(610,871582330806962871306946273334),(626,129757875617906),(627,9187514494833447780466),(630,114912522731674),(632,2040001),(634,968389382498336903),(640,98968060395688),(647,12618009843414642122777),(649,819754099772031030),(665,1012731670813146649329471389730),(666,15101206735),(671,13892640849),(675,292766963208503313),(679,15504007282),(680,15436898419),(692,124808731189362),(695,139104933027954),(696,9150512907648506642489),(698,136905641074802),(703,118211057238130),(704,15168348274),(705,118207835979890),(706,1445717610041311280),(720,1117024664621465768),(723,9150666051479267508390),(739,132506655055986),(740,16980222122),(745,1121528812594897041),(749,139104396001435),(753,9335174030106943537182),(766,127558852591730),(767,124259109585010),(768,1121512317907263602),(772,1139528917453496519),(773,13893181582),(786,127004197142558),(790,9335137993614417010803),(791,8523368657785053610098),(793,1121498023584948377),(795,98967926169768),(803,4169432588351825379393),(804,1139534964767449288),(814,8560329699376724770930),(816,968390482009923719),(819,118761685311602),(828,14315123789751604543522),(832,15089887040847405711394),(833,3449143),(834,98967590600871),(835,3514655),(837,1139547610761625714),(838,2398324453952106733582),(839,1139534962686836850),(844,9150670508343744839794),(847,3449113),(849,2398324455051618361358),(850,13892796558),(853,1292595222442278960),(854,1139547609419415666),(857,9150593972441799458873),(858,3547423),(859,14647165183078376472610),(863,1139547610426032242),(865,3186983),(866,3186987),(870,292766964349485094),(871,1085497268072161425),(873,3481903),(875,4169432579003291844622),(881,132506721067057),(900,1121514518809747640),(904,827043686792081226203111088138),(908,138552827535475),(911,3514703),(916,3383639),(921,3318105),(922,711649014735487006),(925,16980516913),(929,3252579),(931,1035908187906162790),(932,11807055750379109621815),(944,13892698139),(946,127558852329586),(947,1121514514984001650),(948,1080944184179867760),(949,3023201),(953,1819518576525467666),(955,1116972981198831736),(958,176478126465041),(959,4464630027627306311705),(963,963881381267652723),(974,7453178213453494149142),(976,1013428123927109746),(982,118761685434482),(987,16980238478),(991,11142698190821445124110),(1032,8264961062281903988790),(1036,819735405792378934),(1040,864771402066083904),(1044,911196412728069753011326812190),(1045,11437274089914821189654),(1048,1008886590141939808),(1049,927827845169397776),(1051,123617277192009961460531234),(1053,10589340918900083785776),(1054,16624574865262352122691598),(1057,4464621029226359300152),(1059,1135006073687965820),(1064,138550679855158),(1079,119309226369078),(1082,139100435513398),(1115,3210102802481504575502),(1120,827020116169886806623438635022),(1151,1639378441399271468),(1160,3383655),(1161,2941249),(1162,3383583),(1164,510075427069897516046136631318),(1165,118210990121095),(1167,9150621011627119288416),(1169,8486466157489234174016),(1172,3547457),(1173,1080969474288787486),(1174,2941215),(1175,2398328957551734112270),(1176,3449209),(1177,72846488431799447537066040),(1178,623991300118711864744724389910),(1179,8855446079355061403737),(1183,3383599),(1194,3579064711049407315982),(1201,4464634531777360625712),(1210,1360143716006101034),(1211,3023151),(1212,175929444278328),(1213,189172077151043598),(1214,216193674915266577),(1220,1013423728900579470),(1223,118211527385238),(1226,216195873938554894),(1228,1288059732078305294),(1231,105561438552128),(1232,139104396050640),(1236,1135039060378615857),(1237,216193674915266574),(1240,139104396001482),(1241,2398346971950243561486),(1243,1080977173152120881),(1244,3514721),(1246,21542740048),(1248,3481935),(1249,2951834876849242325006),(1252,1134987379708313724),(1258,3383607),(1259,36574286156372784414244886),(1262,2398324453952576495638),(1264,2914837795464362057750),(1265,3449175),(1266,2810143),(1267,3247018808625449877526),(1272,3547439),(1276,833228059980718145),(1277,9150593984536427307062),(1286,436893149622222862),(1289,292766964349452302),(1291,3383631),(1295,1080987069696835665),(1296,138551350943808),(1299,1121528814205984976),(1300,8855364996965891448886),(1304,2398328957551734079502),(1308,3481969),(1312,175926222979089),(1315,1008925627905581208),(1317,864792845160382608),(1325,13872496542762679066649),(1327,292766964349485070),(1329,1116976274834137143),(1332,1612345298024710199),(1333,1085497268072218825),(1335,13893157006),(1340,139104396001450),(1341,292766963208470545),(1346,4169256924874063159318),(1348,508942495779176462),(1353,14094557338),(1355,1116998270905163831),(1359,3449191),(1376,1035911480870232088),(1379,13960339654),(1380,193520556761113),(1381,136905573990569),(1383,819734300642762767),(1388,14094540954),(1390,127007620407462),(1392,2066283061724846407694),(1393,1441220604597829661),(1399,16980394189),(1401,15167996043),(1405,508966138500882511),(1410,1504311682318065678),(1413,1288077325875011598),(1414,138554573078730),(1415,927825645609418830),(1416,4612122915974116999197),(1418,113813011087441),(1419,114363102478471),(1420,968389382498762887),(1423,193521630584911),(1427,13577312604388260962369),(1429,1288077325875011610),(1430,4169256925424154722342),(1435,8194341087530390353072911863169038),(1438,9298086840439994327101),(1441,193522167455831),(1442,61151262410712380121186711337651281934),(1448,1657386792527921217),(1453,914284055972012049),(1458,1441214007528054809),(1463,127243907144476693860114454),(1468,355807462856843286),(1473,132506990485703),(1483,86871082917903),(1484,16175087821),(1486,1585329197751664719),(1488,21542740056),(1491,1013396787307986972),(1495,127008761258150),(1502,1139543211306008777),(1517,13208332681419566997559),(1534,4169319980766807277599),(1535,4169256924873257902105),(1536,1139547611097399465),(1541,15237406969485557424159),(1549,13097638680886774136866),(1557,1135039057291722886),(1558,67707852753721205614714937),(1575,1585333595798167632),(1578,1121523315305160857),(1580,277330306866150151540777033762),(1599,1116992773347090489),(1600,28991823952),(1606,13960339598),(1613,7637771781922016583734),(1631,98416425255046),(1635,8486470663288824971398),(1640,1040455772025569414),(1641,8892339564757392293904),(1648,15168299178),(1651,13556883499),(1653,11031603344631304355874),(1657,127008760782983),(1659,1657452763561164848),(1665,1035951071812124711),(1667,927840490828922958),(1674,113260302041103),(1676,13577312602188029493265),(1678,12617969311018801094687),(1679,4169428067157796921366),(1683,12987624843755017977881),(1684,3209985700644520189966),(1689,927847086958313487),(1692,810742502202261534),(1694,864790096045736000),(1698,1441220607819128861),(1700,13208337187767973437495),(1707,9150449851754554531870),(1709,508963937866752056),(1713,65289927304997658451706002),(1715,9150666030035837517881),(1716,9298194954321929101383),(1717,5030631862445970944704155878948920),(1718,100949475365906288218857486),(1720,4464621029226359300121),(1722,8892141388778314014750),(1725,1121528814205984944),(1731,9187577550176100221080),(1733,139104597450940),(1736,1121528812259319953),(1738,31133049948876931300982798),(1740,1135039062660710570),(1742,6715326496793754263686),(1743,124806650757288),(1749,106393736979063258691002398),(1751,136903225057464),(1754,8486430102296889712670),(1755,138553968541726),(1756,508960088569380881),(1757,1035941176207327271),(1758,127007485706375),(1767,963870386016215063),(1768,1035926881885814886),(1772,1117019163639873575),(1778,508960089508667414),(1779,1504245711217672223),(1780,12322888959833657655327),(1786,175929444278332),(1791,1008919576832638991),(1792,355810761391726614),(1793,157235464626198),(1795,292764764185214993),(1797,131954281414705),(1798,614090803521155593099473961025),(1800,1080977170870697999),(1802,138548666589208),(1810,8855473096552094556231),(1814,8486322015906839584791),(1815,1139547609419391129),(1816,8855256872091256086551),(1821,13960339591),(1830,16174915754),(1833,226506979418191),(1852,1139543212379414673),(1853,508966138030972993),(1857,508960089508945976),(1859,138553498427488),(1865,1116998272919207993),(1868,26296534905579585715617823),(1869,11807051246232075247672),(1873,113643491624268673533354039),(1874,13097638688034136662050),(1877,9150512902143969075257),(1878,1080962878159519856),(1883,569514684835354546158457716758),(1892,111611772813446),(1918,138552290467918),(1919,138554573078735),(1920,4169401058206027079702),(1922,138552827338838),(1937,75264524538501884481355806),(1952,8486466127797655748697),(1954,138554572169328),(1955,138555109081203),(1957,1135030814108516368),(1958,235852828254287),(1967,4169401053256614141977),(1972,2066283055127776673814),(1973,139104395796656),(1974,8855364983771751915550),(1978,1035927979517337616),(1979,1040450275608043655),(1980,594278926303804300747912970318),(1981,1288072927828500505),(1986,1080990366620844071),(1987,166583595704399),(1988,2398324453952576544793),(1991,72542633375177581198311462),(1995,3800385094344746721305),(1997,16980181180),(1998,1121528814205796521),(1999,510089330454440614311525269518),(2005,132505111445677),(2009,569517102317950776764696772622),(2010,3800385093794521145366),(2018,1504246261309030431),(2030,9335137963375833579550),(2031,1117016410699268112),(2037,76473745654671270729228504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568070 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e415184251d91 0x7843e981290036 0x22b470880fb000e 0x3e1401f88f11112) (w 0x3384028880f10b6 0x2c00985510b92 0xa82005c0130126 0x13a028c007015e)) (q (w 0x1f12027c22519d6 0x25ec17180e50086 0x24e54986a500d6 0x27600d863308dd) (w 0x25ec07280f70f8a 0x11469e80931a66 0x1ffc296800b0422 0x4c425888703b2))) (q (q (w 0x59c0218d3c8127 0xebc263800704e2 0x1f1400d84ab074a 0x14b406e80e501ee) (w 0x59c01e40af9096 0xa142fd8145040e 0x1abc176868305ba 0x21f40578e0313c2)) (q (w 0x212c0ec809319c2 0x4c2a887ff110e 0x1f2201ec52d0016 0x20c352820d0a16) (w 0x11bc00d8b0b00d6 0x14a44bc827105da 0x1b5449f86870dee 0x14b40ec897517fe)))) (q (q (q (w 0x10c3e8409384c6 0x1a94035868d05c6 0x4cc03f40af9526 0x265417783570262) (w 0x2ff43f6868714be 0x22ac29886d50106 0x20d446980af014a 0x11408881ed0126)) (q (w 0x98c00580130422 0x12341d6407f807a 0x3dc1a2801b000e 0x24e4d58a1301ba) (w 0x24c04180f30419 0x24e131852d17fe 0x98c5fe82d50575 0x2bcc3a340af8106))) (q (q (w 0xebc1d282711236 0x3ce29685510036 0x8940ab85251a05 0x2c2c07b89151366) (w 0x1f443b680af01e6 0x20c469868d022e 0x24c0d28dbb03b2 0x4c2a8807f19c2)) (q (w 0xf4131800b0c6a 0x16c43348aca80ff 0x3d408640938806 0xd5c23781b90036) (w 0xbb41588133016e 0x297c4ca82bb0fba 0x213c13b853117fa 0x11428981ed0126))))) (q (q (q (q (w 0x14b400585510422 0x215440b803d04c6 0x144a049c07f10de 0x194c2cf80af831e) (w 0x2ff4176852904e2 0x3ce670884f0a5a 0x1c5c1d987110859 0x37402981f70996)) (q (w 0x25e4518892f0dee 0x6c23782ed04c6 0x35b443a4053902e 0x1c8407980af00a6) (w 0x33844278277079a 0x215442c886f0126 0x2c2a8807f102e 0x1fe01e82630a5a))) (q (q (w 0x147c40183f90075 0x10c00d8a930a4a 0x9c417687bd08de 0x1bdc294897916ca) (w 0x34e436a893f0e3e 0x2c108804512ea 0x203401e82630a5a 0x193a01dc07f0ff6)) (q (w 0x1ef425585b30cd2 0x14b454482ed05ee 0x4543de40438ff6 0x26e437b8b65163e) (w 0x98c4ba86d5127e 0x17e44888a688127 0x7644bc8b2d0dee 0x8a467581a2815f)))) (q (q (q (w 0xd144f8805081e7 0x3cc162822f0eda 0x1ef40cc88071eda 0x2bc17782f505ee) (w 0x20400d8db50126 0x10c0878d1500f6 0x76401d8ce11006 0x1fdc404880d0ff6)) (q (w 0x154401e826300fe 0x263c276403b8016 0x100c71d81750f0e 0x3dc04e403d9526) (w 0x384407d897b0fa6 0x6bc756803d115a 0x2c10880ad008a 0x22247c2885b101e))) (q (q (w 0xec01f852d0026 0x19ac2558aca807b 0x4a407d85b30fa6 0xf46708145115a) (w 0x1544296803f054e 0x3e1442d880f0016 0x2e009803b1112 0x23b445980f71f69)) (q (w 0x3bfc43089a9102a 0x15440168f050cae 0xa2417782d68077 0x4c005803a807b) (w 0x22cc6c887b88017 0x5941c8403b908e 0x2302021ca790b86 0x1ac410889c119c2)))))) (q (q (q (q (q (w 0x3dc0ec8b0b12f6 0x1fe2a8804280a3 0x3c1444781e11e8d 0x20632b807f005a) (w 0x20c35280431165 0x195c2a8808100d6 0x10fc12a89c28103 0x4447ce83f91ed6)) (q (w 0xfa44d882e30422 0x24e0cb8a790b86 0x1442cd86e31355 0xb4782884701ee) (w 0x65c32b8b990126 0xfa401d409d83b2 0x20404e808300e2 0x195c5cc81d90026))) (q (q (w 0x1fa01dc551032e 0x25c13b80718126 0x195c2a88b9910c2 0x20c038407f8016) (w 0xec47680971156 0xee32b85511732 0xec40a85e30085 0x2c0cb865700fe)) (q (w 0x15ec0cd400b8aa2 0x10e5a887d10077 0x1952038c1c71b31 0x5ec31485bb19ee) (w 0x205c32f809f10be 0xa0203fc2ed10aa 0x20625581090622 0x6a02ec0ed00b9)))) (q (q (q (w 0x20c26182bb1c5a 0xb8c28b88ab1706 0x103c4d880970422 0x14b44068a790b86) (w 0x1a343b680428127 0x5ec44385bb022e 0x10e47388d309e2 0x93c1088ce10389)) (q (w 0xbe44bc86f7127e 0x10c4758013110e 0x1a94455404391ce 0x10a04ec06b0106) (w 0x10e406809d0126 0x239c1318013110d 0x23b4021825508f2 0x26ac03188b28087))) (q (q (w 0xb478280f71c02 0x37a400d40638cae 0x1c7c37b8bbd092e 0x25d400986d5127e) (w 0x5ec17183f90a2e 0x170c4d880970422 0x24e0ec806314f2 0x4c49f84550ffd)) (q (w 0x3f7453c821112ea 0x195c0e38093102a 0x132c1d1888c8127 0x22243e282a31c5e) (w 0xefc58a81fc813b 0xfb426540ed8806 0x3d601381450582 0x2b429281fb0455))))) (q (q (q (q (w 0xa8c0768eab01ea 0xbe424a88f10fae 0x9c404e838f05da 0x2a7c37b801b075e) (w 0x24fc06e80e501ee 0x9444d580130da2 0x2760ec80630a5a 0x3a642b884ab0419)) (q (w 0x22b443e8bff0f92 0x20c352801b0026 0x14b404e806b021e 0x18e0ec855100c6) (w 0x5ec0cd85bb0241 0x2a245b28d570f7a 0x1bdc3b180130ffe 0x203c0ec8251127e))) (q (q (w 0x149473d8806813b 0x2bc6ab817b0b76 0x4c4018db50ffe 0x1ac08786a50036) (w 0x18c4078815013a 0x2c32b80430126 0x20470a40638aa2 0x121c0f082f711f2)) (q (w 0x2060168f050cae 0x1ac04186a51165 0x11e432b888f0102 0x22ca040cb990026) (w 0x3bfc07b821116f2 0x195c0168f0500e2 0x2b1c304801a80e3 0x1f12049c06d08ae)))) (q (q (q (w 0x21f47af8afb0076 0xebc2dd899f0126 0x24c4cf403b82f6 0x2fc440409d8a52) (w 0x52454b80570332 0x27443e80c9019e 0x1adc363803b111a 0x207c441825f04b6)) (q (w 0x382c29682a91112 0x26c3e9403b8026 0x232c04988ad01f6 0x14b40ec83af0a4a) (w 0xd3c33081ae8127 0x2a41fb409d99c2 0x11c3b483c70072 0x37417484fd0082))) (q (q (w 0x22b407d89e10fa6 0x6c1d78271013a 0x16844788d6703c2 0x235c01f86790126) (w 0x98c12e82571072 0x70c0f482a90076 0x382c296804303b2 0x1a944db40398026)) (q (w 0x4c01c806b0106 0x10c0ec808100e2 0x9542a8800b0cae 0x11e4495403980c6) (w 0x95401c88150026 0x18f201cc65700c6 0x15ec244893113f6 0x93c42f89a10da2))))))) (q (q (q (q (q (q (w 0x183c012851704ee 0x25c108817b04aa 0x11e46c585251362 0xee0138a790b86) (w 0x2dc0998357052d 0x265452f82bb0fba 0x215467082110a62 0x149459388528083)) (q (w 0x7d2021c17b0b76 0x213c021885f0afa 0x1fc544404390b6 0x1db402180411426) (w 0x216c42a82a9022e 0x1ac35282768083 0x4c020884a8087 0x18e32b886110de))) (q (q (w 0x18c13180131095 0x218401d885b0086 0xe442c87fb10de 0x2e00585510cae) (w 0x14201cc3930975 0x2b1c537843f00d6 0x17ec25d83b31ad2 0x1abc34189e305ba)) (q (w 0x218407b81d91656 0xb478288ed102a 0x2c09785510cae 0x22c1d782ce8077) (w 0x26c409789951c16 0x33840d782110806 0x1eda021c135027a 0x1544009804300d6)))) (q (q (q (w 0xd5c08985b28087 0x98c10881c505de 0x1fb405289791bea 0x1b4c51c88e7110e) (w 0x14648a86f70d62 0x81c25d82631c49 0x76441e82510bf6 0x10c0a181a900a2)) (q (w 0x154401d85db0026 0x1b4c35789e301ee 0x4bc00d8b2b0d62 0x17415040638016) (w 0x37d4131813b007a 0x34cc6dd88a7104e 0x18c041807d1c22 0x245434186d30dee))) (q (q (w 0x6c59586af0d62 0x176c0098043025e 0xf62a8800b0076 0x83426183b31bcd) (w 0xa8c264405d880e 0x3ec7b487d301ba 0x2a5a031c8891ace 0x223441080cf06de)) (q (w 0x379c1d9806304c6 0xfe428e805d136e 0x94c70582110b72 0x11b402881d904a2) (w 0x5ac35886d31382 0x4bc577803d021e 0x10c09a813d0286 0x2c01d85db0026))))) (q (q (q (q (w 0x13c6fa403d8aa2 0x10e131813b07ca 0x16ec4ba89770bbd 0x38ec2d88211087e) (w 0x201a027c40319c2 0x1466b6821b029e 0x9c4028891b0035 0x1c7c1d787bd15de)) (q (w 0x94454486d505ee 0x98c027880303b2 0x3cc2c240518ffe 0x3e1c13183e50086) (w 0x1ef40cc88071eda 0x2bc17a82f705de 0x345403d801b1b6a 0x13c4018051021e))) (q (q (w 0x176c39a880f04c6 0x4c3ff813d026a 0x1fdc404880d03b2 0xec0058551007a) (w 0x13e2a885da807b 0x144c1fc8de900a5 0x27c0c785b910be 0x17246708df5109e)) (q (w 0x1c843b682110dee 0x2654020892f122a 0x197c2a8816b0096 0x21644378855102e) (w 0x9da020c85b04c6 0x212c020806b0f6e 0xf43fd804f0026 0x2e005812f0076)))) (q (q (q (w 0xee0d383d5103d 0x26842bb843f1609 0x2dbc16d857b039e 0x201a01ec20101ba) (w 0x201403980418a4a 0x200c296831f007a 0x285c4ea86fb0b86 0x1d2437f89b90dee)) (q (w 0x4c3ff81731fba 0x8c06b8932807b 0x2014039880708be 0x170c00987ff093a) (w 0xf42568b968047 0x1bfc4dc80231006 0x178c7ee8d570e92 0x4c3ff81730b86))) (q (q (w 0xe846d540238016 0x7cc2bb403d899e 0x80406e8b6f0af6 0x1bfc4dc86fb007a) (w 0x13e00987ff12f2 0x2a12028cf6d189d 0x14e3de806f0efe 0x13c40280510081)) (q (w 0x26e412782110b92 0x1bdc37f81cf127e 0x355c40989791512 0x1ffc011880f04c6) (w 0x106401800b0026 0x15ec49f8a170245 0x98c4bc8d5b0dee 0xbdc06987bc809f)))))) (q (q (q (q (q (w 0x3db4027805d85da 0x1042968525100e 0x1ffc011880f1006 0xb12020c00b0026) (w 0x24fc51c824f19ce 0x18e13186f70dfa 0xbb46ab852d01a5 0x18c5b28a410f7a)) (q (w 0x29bc21f808b0f3e 0x100c06d83cf1c76 0x2c00987ff0082 0x14a020c023101e) (w 0x26e402888070332 0x355c40989790dfe 0x43c4028d150ffe 0x104011880f0026))) (q (q (w 0x4c74187fe80a3 0x1442928dff00ba 0x4c3ff88030a5a 0x104011880f0016) (w 0x1466de80da8047 0x2c020806b0046 0x14b418f82008047 0x1b4c37b820a8083)) (q (w 0x5b4029c6b1122a 0x1762e1804101ba 0x2c2a031c73b1461 0x170c02e801b00a6) (w 0x102405685b480a7 0xdd401481c880bb 0x170c02e80130082 0x10fc53582e28053)))) (q (q (q (w 0x8442da83f90856 0x270423c8255049e 0x6c58586b10da6 0x4c029887d0052) (w 0xa62e180230016 0x3e6c0138e791a0d 0xa40418d150d9e 0x170c0b980230016)) (q (w 0x9c40b28416804f 0x292c313862d1b5e 0x163c077847f04fe 0x9c04a8d7b144e) (w 0x2c00981730b86 0xa62968212804f 0x172410940538fa6 0x111c108821f00e3))) (q (q (w 0x394029804f17fa 0xf8c62c405381ba 0xa244988b6f0c82 0x2b8435782630bea) (w 0x14c0b681a91462 0x37403840538ac6 0x1a3451882110fae 0x14c478826317fa)) (q (w 0x89407983e080a7 0x4dc15d89b3008e 0x84c7bb80a301ba 0x12c3b6852d0546) (w 0x298c131884111be 0x359c17c82f505de 0x14e009856300a6 0x3e7c3e480dd0051))))) (q (q (q (q (w 0x14c4db85710d1a 0x2c01180270026 0x18fc26e8c5880a7 0x17d414488f10c82) (w 0x3dc6948a3112f2 0x245437b86af1262 0x149446740719616 0x37d415d8225097e)) (q (w 0x3aac6b382f904c6 0x6a448a86f700e2 0x14c00d80f71616 0x8c00580130ac6) (w 0xa43e24053804e 0xa600980dd01ca 0x267a039c5251101 0x5b448a8737163e))) (q (q (w 0x21f4011865f0052 0x4c02980271112 0x2fc62740298016 0x2c2c48a8737133e) (w 0x14c44680290036 0x9c01180130cbe 0x23c26c8b0e8053 0x6c37d80f700ca)) (q (w 0x22c42b8810f071e 0x20c6998d15136e 0x9c01180130052 0x14e2e5805c8053) (w 0x31547bb8ead0ed2 0x15da02ec03f047a 0xf44019848102be 0xfc02e81191ac6)))) (q (q (q (w 0x87a019c4070402 0xbb411280d3097e 0x25e46fa8b650576 0x245437b803304c6) (w 0x80406e816d0352 0x158c2968407041a 0x18d401380230026 0x16d2019c0290016)) (q (w 0x1142e580070a36 0x26c62a81291d5a 0x24da003c03f0956 0x1a8c2fd8d1d0a4a) (w 0x6c13180070fa6 0x5e43e640078a5a 0x1f4c13881570b2a 0x89406983af0f92))) (q (q (w 0xe3c1c682bb05da 0x1bdc29680070d1a 0x1ac448a89e31472 0x3dc58581a90d5e) (w 0x8c2b180330036 0x2c0148635004e 0xdd40298d3c800f 0xce009823d18aa)) (q (w 0x3d7c01fc01300e5 0x101c10080330f8a 0xfa019c0130a5a 0xcc00d80f71bca) (w 0x4c003887d1112 0xa401380230016 0x1bdc2fd8c0a800f 0x3dc3e48b65150a)))))))) (q (q (q (q (q (q (q (w 0x14b400d84cf0956 0x34cc708810f041a 0x9c01480070106 0xb8a003c0230026) (w 0x14471d802f15ba 0x1c005802381b6 0x28c417680cc800f 0x14b410080dd004f)) (q (w 0x4c425826310de 0x13c29288108053 0x9c6e780d305da 0x21bc13180290a5a) (w 0x9e42780131096 0x1e8c4298b5b0b69 0x3fac600817b0c6e 0x216c2e18d7b01de))) (q (q (w 0x21bc4278277004e 0x8c00580070ff6 0x11c0a440238016 0x28c33c81370d8a) (w 0x31fc18182251eee 0x28c44d982bb03de 0x14b410080dd1c02 0x40a4402784c6)) (q (w 0x19e436186c503be 0xaec0f78303044a 0x67008a311366 0x9c00d84c510e9) (w 0x216c131804b0e82 0x212c42a881710de 0x9e427885f0026 0x102000c73b0001)))) (q (q (q (w 0x62b1800101ba 0x1d0442f83350035 0x423c82550096 0x1fec4278277004e) (w 0x4c4258855102e 0x1c011885f0016 0x36c0128e3a8003 0x6003800b0002)) (q (w 0x1e32b8013111d 0x3cc47f841300ad 0x89435b83e10ebe 0x25e46fa824f05de) (w 0x1bdc47188b31352 0x195c7a28a390da6 0x6a4358891503a2 0x8e1c280f71616))) (q (q (w 0x1c011802d0035 0x2e72011c5630c6a 0x9e4598e870132 0x3d2c132844b1689) (w 0x1cdc44788b3004e 0x195c7a28a391382 0x3dc58586b1122a 0x4011802d0036)) (q (w 0xbe403840278016 0xb47a388451186 0x158c01180270cae 0x46db80010016) (w 0x1d41f340238016 0xb400d80f70cae 0x1a013c0131442 0xa2462c40078002))))) (q (q (q (q (w 0x34a45188b6f09ba 0x1abc7a382f9036a 0x6c07b8b0b0352 0x9c2eb8563005a) (w 0x8c000800b000e 0x1e000800b1b6e 0x1c00080831df9 0x1e000800b1b6e)) (q (w 0x84411281130b69 0x25e412782f905de 0x211444789a91bea 0x28e436986f70026) (w 0x158c58586b1122a 0x195c46184031e8a 0xf3c4e44023805a 0x1ac3528a6f027a))) (q (q (w 0x195c01687190046 0x8e00580070002 0x6c46881eb1e8d 0x195c016812b02c6) (w 0xa626880c6804f 0x400380270045 0x14fc2a140078016 0x8e00780870eee)) (q (w 0xf3c231813d0029 0x3c5378c8d0d4a 0x2c0038db6802b 0x52c00088510002) (w 0x1e0c98b3c8003 0x95c12e83010a65 0x1bdc39b800b81d6 0x380c4f280c4804f)))) (q (q (q (w 0x2dc1db8054805b 0xce0c98470805f 0x51201fc5af0289 0x2020c04502d2) (w 0x3d346dd4001829a 0x37d436686ff1a06 0x35143dd404584c6 0x3a6c17b87d90fa6)) (q (w 0x36ec41587c8808f 0x13e1db80388097 0x512028c4030359 0x16a42d5851f0ad2) (w 0x682029c56f0ce2 0x14e0008053028e 0x3ecc42983c30f81 0x133c7bc808315c2))) (q (q (w 0x361c1768325045a 0x6c03781410ade 0x4230828502fe 0x15600086bf02ba) (w 0xab402a851900a5 0x14640a240538002 0x19c400c817f0b56 0x1ab4116818b064a)) (q (w 0x103a02ac2ad0ade 0x57402a8053148e 0x14e000814b0d7e 0x14c02bc2eb0761) (w 0x14e000814b00aa 0x32fc0ce81e5007d 0x15fc2c1817d0232 0x46201fc0010916)))))) (q (q (q (q (q (w 0x1762a782bd033a 0xf201fc053007d 0x5c406e804b03ee 0x160c00e8ad90cce) (w 0x275413180010916 0x1bfc49f89b90076 0x5646b589790dee 0x14c749865f007e)) (q (w 0x331a01ec001037a 0x402e8d9d0916 0x7dc455403d807a 0x1d0c0e6805b101a) (w 0x122c00e816f02e2 0x1bdc49f803b0002 0x5646b5826312f2 0x197c00081bd007a))) (q (q (w 0x5b201ec0531d26 0x1cc435a810104ee 0x33440e783b30972 0x42a78625063a) (w 0x3e14243403f8036 0xfbc4078e1110b6 0x3a4c6b582e51c1a 0x380c32188b08097)) (q (w 0x1cc439486b50ef2 0xa0c2bd83b30972 0x63c00681e30eca 0x153c312803f0302) (w 0x6c037829f0096 0x14c7498001007a 0x7e000801e801b 0x7c01ec15900b9)))) (q (q (q (w 0xf0c443401f8002 0x1ffc440887d0f8a 0x17604180628097 0x143a018c0010061) (w 0x1fec6da88130166 0x18e32f87bd100e 0x22c429484671265 0x18c703805d0f56)) (q (w 0x1bc14f80310096 0x342e1801f0036 0x360298e930002 0x212c43e8f97110d) (w 0x36ec5ff401f8ffe 0x149400640319ef6 0x7e00f87c4801b 0x1392006c14b0019))) (q (q (w 0x8941588a390226 0x26cc35881a50422 0x20c7018e010576 0x12e13185630002) (w 0x14e3e482f7109d 0x223470182470d5d 0x4312884b10fa 0x1e42ca80d880bb)) (q (w 0x10e4031c0d50472 0x216a032c0010a9e 0x1abc13188f1048e 0x40418e031462) (w 0x22c419b897880e3 0x17403888ad109e 0x140202ec0010c4a 0x9c42c985ff0032))))) (q (q (q (q (w 0x65c5cc80fd0cba 0x1bc0328e9300ba 0x66000854f007a 0x20c54480911a05) (w 0x213a01ec9791252 0x245401e87c90062 0x201a018c9790dee 0x26e40188803163e)) (q (w 0x6400f89790dfe 0x1f12018c001037a 0x2204425887d1ebe 0xf600081bd0ffe) (w 0x380448a8e531a05 0x49461640659c06 0x19406e848b0f5a 0x6f404182630002))) (q (q (w 0x1fea032c0530002 0x194038c7bd05ee 0xc600c8031007a 0x1cdc111868101d5) (w 0x76448a8eb712f6 0x266417d82f101ca 0x1f146998887003e 0x220c440884b10fa)) (q (w 0x23b201ec7ff103e 0x7643e888d30016 0x20c51889e11a06 0x380c48a87370dee) (w 0x1f04005886080cb 0x11b4032885510a6 0x245436986f70e6e 0x20c5188e030d62)))) (q (q (q (w 0x50c58887ba8017 0x1f643d68583099e 0x37400080e50f9a 0x1960058001003a) (w 0x95413080df0f45 0x1d7452d83dc80e7 0xe2c41b86630e96 0x9743aa87830dee)) (q (w 0xb6c7c4800913aa 0x36ec45588b301ca 0x209c45287c9109e 0x175c0008065114e) (w 0xb6c4ea802680cb 0x152c15f407593ba 0xb5c245828500b6 0x1fdc000802713aa))) (q (q (w 0x9e0ec88151012 0x944075807b02a1 0x1bdc37f893f1372 0x3840748027071e) (w 0x203440a81d900ea 0x1ef440188070ff6 0x9e03287f71012 0x1c241088e4d04e1)) (q (w 0x1f440ec848b12f6 0x74176800105ee 0x16e0418c7f0002 0x160c18281611c99) (w 0x16c06e80658916 0x14c27380710002 0x4018802718fe 0x9e0068019007a))))))) (q (q (q (q (q (q (w 0x22ac00487411591 0x2c45287c9109e 0x76403a400b8002 0x201c3fd880d102a) (w 0x1fdc40487bd1006 0x13c3e8400b8016 0x2a7c4f1868305ee 0x1f041e188588063)) (q (w 0x380c357803110a6 0x1bc005805300e2 0x3401e80270036 0xc0a4400b8032) (w 0x1adc16e86c7032a 0x1abc4bd82230d06 0xbc47bd81d91d6e 0x221c00f82fb033e))) (q (q (w 0x212c43e87c51a66 0x43ff881f1106 0x149c57187dc8007 0xcc7ba401f90c2) (w 0xe2c00f89e103b2 0x380c70389150dee 0x67c00e8dce803f 0xe2a00fc001003e)) (q (w 0x27543d586f7000e 0x36ec0cf82db1c0e 0xc006801f109e 0x2e9a003c0190016) (w 0x27543cf86f715c6 0x20544ee82db04c2 0x37405d806e803f 0x1fec40681d9003e)))) (q (q (q (w 0x3400080070f7a 0x1e00c800b0006 0xbdc01882490f95 0x216c2908072804f) (w 0x1bdc01380e704c6 0x31fc70186af122a 0x3463f8001036e 0x64001800700a6)) (q (w 0xc00380710016 0xe0a5800b0032 0xa003c07b0355 0x15c02a4003829a) (w 0x4126400b8002 0x82405a400d8006 0x212c44084db010a 0x1bc00d87ff0f8a))) (q (q (w 0x6600080030296 0x1afc02a80610641 0x3400180010296 0x2ebc0468cd0804f) (w 0x17fc0c786490782 0x40a5854f0d1e 0x203c04388f08063 0x6c1728ba112f2)) (q (w 0xcfa019c29f00de 0x63c0818501079e 0x153c0188181069e 0x3a4c01940318002) (w 0xc40a58019004e 0x223200cc00d0006 0x212c4448887055e 0x30c3b940278f8a))))) (q (q (q (q (w 0x12dc24c8a310162 0x3d044b1880d0fa2 0xb6416d8dd903b2 0x24c434f803b03aa) (w 0x245449f89d50e52 0x98c4bc86f70df6 0x6c749802700de 0xecc03589888067)) (q (w 0x381c07181e10f66 0x216c3e988f11f0a 0x3a4c0138033101e 0x6c03780190016) (w 0x197c000814b001a 0x204a005c0030062 0x170c3fd88070216 0xc4010800a801b))) (q (q (w 0x2202005c0010006 0x400187ff0112 0x862a78efe8033 0x9e00080030016) (w 0xc013800102a5 0xce2458b18804f 0x221c05080090ea9 0x40a587ff1096)) (q (w 0x13b415b80468077 0x5dc6158e3b08d6 0xf600780010806 0x382c4d5868d1581) (w 0xf4305845d00d6 0x100c0bb8c2b1c76 0xf6001800f0002 0x1bc01d8e3b004a)))) (q (q (q (w 0x3c0bb8c2b0066 0x152c000814b0806 0xc013800b1dfe 0x203c68f880c804b) (w 0xec01287bd0ff6 0x152c615803300de 0x52c2018eff02ee 0xc00780010016)) (q (w 0x6ec08e4025804e 0x3eac0bb8e3b037e 0x40078403062a 0x960018025004f) (w 0x6600083db0031 0x2cac01dc0850ec1 0x52c42582470d5e 0x3a4c00c801b0002))) (q (q (w 0x212c0728025111a 0x1ffc3e280030296 0x76401d8f688033 0x212c0728019110e) (w 0x9474987ff0f8a 0x6600080030296 0x4001814b0259 0x5dc67983188077)) (q (w 0x153c0108403002a 0x1bc703800f0002 0x94749800b0076 0x189400c80030296) (w 0xcc34c40158002 0x100c028803d0077 0x40a5800f003a 0x5400c800b0006)))))) (q (q (q (q (q (w 0x67c0c44047804a 0x3740a5801d0916 0x11e0008025008e 0x24c44f184df030d) (w 0x1abc0e88dd904ae 0x2c2c69484871462 0xecc14f89e680a7 0x1a94537835f025e)) (q (w 0x156201814b0036 0x1ac24380531581 0x6c749803d00aa 0x216a01ec0030296) (w 0x35c464d885306be 0x217c12287a3010e 0x5dc01e87c110b2 0x3a4c703801b0806))) (q (q (w 0x2c00080030296 0x94023806f002a 0x349a01ec0190296 0x7c16d86e91372) (w 0x14427a8734803f 0x374037800f0916 0x1fec40681d9003e 0x6400a803d0f7a)) (q (w 0xc0a580251d26 0xe0a6800b0002 0x22ac46480830249 0x4c001400b901a) (w 0x1440198c2a8007 0x56000800f0806 0x666ec80871a05 0x7e48a87370045)))) (q (q (q (w 0x171c31784191619 0x153c21c800309fe 0x8403140238002 0x1afc21c8023027e) (w 0x8e000854f0296 0xafc0ac817d0205 0x96000854f0916 0x359c3598de50ae1)) (q (w 0xce000862500ba 0x15c426c804b1119 0x17401f8d670d66 0xf600d80010c4a) (w 0x213c514848312a9 0x217c4fd885b04ee 0xecc01e80f710a6 0x1a1410181e30bfa))) (q (q (w 0x63c0c082e3175e 0x42a786250062 0x1052018c0250036 0x21844fd885b04c6) (w 0x3dc42587dd10a6 0x189401880210066 0xce012801b0002 0x16045cc80fd04e1)) (q (w 0x38c201ec0010a9e 0x382c50f89ab0dae 0x73c2bd818d1a2a 0x9c41e48baf0bfa) (w 0x2c342048401026e 0xcc01083d30922 0x6c2c0803d0062 0x18942a78023004a))))) (q (q (q (q (w 0xc600180010296 0xacc0c585cb0d15 0xc0008011045a 0xc00082ad090a) (w 0x7c448c87348067 0x540be803f81ba 0x122c3d683a5037a 0x4001876709fe)) (q (w 0x1461d381ca808f 0x203c226891314d1 0x14e07b8e2d1b6a 0x37fc46582631355) (w 0x15640388811a06 0x36ea02bcde510f9 0x16e74c8a310106 0x239c585892d14d1))) (q (q (w 0x1864078e111c4a 0x98c3f284151165 0x37d2031c0571e02 0x79c37b8447167a) (w 0xa6a037c263122a 0x209c4598b3d052a 0x194c2bd806f1c06 0x16c17682f505de)) (q (w 0x18c13184d709a2 0x3db44de405780ae 0x3a9202bc057089a 0x121c4d581cd05de) (w 0x20e47c288d700c2 0x15c40788891c22 0x365202bc00100aa 0x3db40d5826300f6)))) (q (q (q (w 0x1ffc403880f1006 0x38b407880f900a6 0x902029c00101ee 0x1e74097843100c6) (w 0x15c26784ab0802 0x6c001805300aa 0x14e0188033008e 0x214c42d83bd109d)) (q (w 0x1fec40b88551096 0x492029c05300af 0x34cc43e820708ea 0x380c22386aa80c7) (w 0x1994079804480df 0x2403b876d0bba 0x229c41388b31356 0x15ec0378dbb1156))) (q (q (w 0xbb417a82ef0ca6 0x4031826300b6 0x116018801b0066 0x194a037cf4d0ea5) (w 0x1bc6a4857b13f2 0x1143ff880d1006 0xcc023801b00aa 0x1c5ed40458062)) (q (w 0x3db4131806f1b2a 0x3e43ff88071006 0x11407b8e2d01e2 0x11c00d80310002) (w 0xbbc60d40078066 0x38044f081cd0446 0x3dc58581d112f6 0x22b47c288d700c2))))))))) (q (q (q (q (q (q (w 0x203c4448e111072 0x6c00380458002 0x12ac0188033008e 0x15c00180530a5e) (w 0x2d40b0883a800f 0x20a2029c40300da 0x36e433285430ed6 0x14c3ff88150f3e)) (q (w 0x14422b8e0b0636 0x10fc01880470036 0x3bfc00781b3162e 0x100c00081770066) (w 0x5842da4053800e 0x12ac285841d09da 0x3dc4be40578006 0x14c4078f850f66))) (q (q (w 0x115c70580470036 0x2c5c018805700a2 0xcc77f800f0366 0x1c201800102ee) (w 0x212c0028c8080a7 0x1e8c3fd881710aa 0x14422b80530636 0x6cc58b843f00ae)) (q (w 0x3bfc201800f02ee 0xcc023801b000e 0x6c2003c0310002 0x1d9c24583a502fa) (w 0xe2023c0010006 0x1abc39887550d06 0x221c4918b0b0012 0x3dc0008d3310fa)))) (q (q (q (w 0x15040148ae28073 0x234c47687ed08e2 0x2a7c37b8737009e 0x1abc48a868313c6) (w 0x20c1da8e030352 0x18dc726402981ee 0xbb406880bd04f6 0x2cf453d81dd0f56)) (q (w 0x47c00080291b76 0x6c07b80270006 0x1a46e84029808e 0x20ca027c1d91eea) (w 0xc8c703804f13c2 0x429780bd05da 0x6c07b80270006 0xf7c0aa404f808e))) (q (q (w 0x22dc25c8fc50e66 0xedc59b87210e62 0x37fc452835b0012 0x20bc3f488d11192) (w 0xe40278029118a 0xc08f800101ee 0x11c00d80270c6a 0x3c8c21f8a0c8053)) (q (w 0x19a027ca1304aa 0x150c2ba87371222 0x35d4791843f08ce 0x441ad804f1a2a) (w 0x13e40180010006 0x34543cf8449014d 0x34e402080690c02 0x50c29780bd0646))))) (q (q (q (q (w 0x200c0ec804f0fb6 0x36d440a8807101a 0x400880290ffe 0x1c01380330006) (w 0xc40a580470036 0x1914093811a8053 0x5947ce85e71b3e 0x39340c1805702b6)) (q (w 0x12ac5cc85c50802 0x244c571404f8006 0xac2ba82ed00ce 0x144a015c0010006) (w 0x14e2e9846707fe 0xe34029877d0f45 0x441ad802b00e6 0x2aa015c0010006))) (q (q (w 0x1a430087a30892 0x2f419185130082 0xac3ee81430a5e 0x21644308277076e) (w 0x1fec4258853109e 0x6c02780110052 0xcc0038027008e 0xc400180010296)) (q (w 0x1eb4333803e800f 0x4245817d0006 0x5ac2a08dfe8023 0x24a435a89b9089a) (w 0xecc53487550ea6 0xc642a58107099a 0x2b64171812f006e 0x133c15184fd0a5e)))) (q (q (q (w 0x3fc0be800b0022 0xc000848b037a 0x3802005c031000e 0x16c2b882f91bb2) (w 0x3dc02a806304c6 0x13440340118036 0x2c00d80450022 0x6a005c0070062)) (q (w 0x9dc1318a2903b6 0x217c42d884f10b2 0x2c4258853003a 0x2e00380310002) (w 0x46000824d0029 0x1b4c37b82ef0085 0x4bc35889151ed2 0x223446f884111e2))) (q (q (w 0x3dc043806d016a 0xae403b8184802b 0x2cb47b489d7002e 0x247c41881dd090e) (w 0x220435988cf1196 0x3c07b8019002a 0x6c000840302ee 0x136442140158022)) (q (w 0x201c406880f1026 0x2c5a00bc7ff1aae 0x20642be8647087e 0x217c4fd885b10b2) (w 0x5c00a884b10a6 0x3c0bb80110036 0xc4000800b0806 0x13cc032400b800e)))))) (q (q (q (q (q (w 0x5f434c8667020e 0xc000848b01fe 0x223401688868023 0xd4c320401590fa) (w 0x13640658ea300b6 0x6a41da88eb05f2 0x380c35789310106 0x17c25c401781ee)) (q (w 0x7641db8d4913c2 0x11d40558441002e 0x1abc4f18a9f00b2 0x6c07b80831c06) (w 0x11e43318d68802f 0x1cc43c186410972 0x77400484d904aa 0x36ec45588b100b6))) (q (q (w 0x400a80170ae2 0x4400d80f70bae 0x2601880070016 0x1acc68189e11149) (w 0x4400d80f70012 0x2601880070016 0x3440a83d70879 0x1ffc6ab88071026)) (q (w 0x2c008801b0012 0x5aa004c031000e 0x1cdc35a8a17005e 0x9dc0168b430e82) (w 0x214c42f884f10b2 0x6c00487fb102e 0x2c00380310022 0x5dc007803a8013)))) (q (q (q (w 0x2d2006c0010806 0x42018177003e 0x334c58b401581ee 0x220435988311c0e) (w 0x5dc00780f7002a 0x3400d80010806 0x205426c826e802b 0x1ffc6ab88071026)) (q (w 0x3400d8097002a 0x56003800b0012 0x1d0423180050f45 0x217c40c8b43162e) (w 0x205c42a884b10a6 0x3400d80150ff6 0x24201800f02ee 0x52c00380010016))) (q (q (w 0xd541ac830c800f 0x26ac4d98a3103a6 0x25f2004c003023e 0x3dc64681d90172) (w 0x21444387a70072 0xc0cc80011096 0x1c01180470036 0x6640c889348017)) (q (w 0xd44646400d8006 0x382c4d5806b1a2a 0x8c284800100a2 0x5600380030332) (w 0xbb41088e4d0179 0x9c68a848712f6 0x3dc00681d9002a 0xc0cc80230002))))) (q (q (q (q (w 0x2c5c615400d800e 0x100c007835102ee 0xbc290884f004e 0xd6c00487210a8e) (w 0x2b3c3ee8261000a 0x218429388590f46 0x2c006881710aa 0x66401186350002)) (q (w 0x6c00380330006 0x14940034009808e 0x1efc01a8d188017 0x222400087a71c16) (w 0x1b4c43e80030332 0x34cc70186b11472 0x6c42580f710fa 0x1c01e8021004a))) (q (q (w 0x359a006c0010016 0x17417c85710096 0x366200ac00901ee 0x73c10885a70382) (w 0x98c1ad8a1314be 0x149c42d82770fba 0x84006801510c2 0x153c012801b007a)) (q (w 0x2c00480070002 0x15f40cc8f8e801b 0x221c0ec80031112 0x3040ca40159096) (w 0x129c0e882f304b2 0x3dc58584871d6e 0x66400d82070f4e 0x21f469980150022)))) (q (q (q (w 0x207c00380030002 0x764004888d1106 0x46425800d110e 0x21400885351919) (w 0xc62008c0070002 0x13e424580a302fa 0x5600180010f42 0x7844d582611fbd)) (q (w 0x66468a893503b2 0xc08f80f70322 0x151c390802e802f 0x6643d1800514f6) (w 0x9dc42787dd06b6 0x2154430852710b2 0x160018017102e 0xd4471d81af0209))) (q (q (w 0x100c00781770a42 0x4400a801b000a 0x1c000800b001a 0xd6c02440058012) (w 0x7640018d151426 0x2c5a004c79f04c2 0x14840bb873506a2 0x2e0008403001e)) (q (w 0x149440a81990011 0x1ffc00380030016 0x1fec0008625101a 0x4c0a6814b000a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h109 h110 h117 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568070 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3967,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z999 82),(R u117 (R u109 Z1886 109) 117),Z2948⟩,⟨⟨(R u23 Z319 23),Z4070,(R u23 Z319 23),(R u23 Z319 23)⟩,(R Z1232 u87 87),(R u109 Z2091 109),Z3328⟩,⟨Z544,Z1406,Z2261,Z3619⟩,⟨(R u80 Z808 80),(R u127 (R u95 Z1598 95) 127),Z2654,Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,(R u110 (R u98 Z1948 98) 110),Z2997⟩,⟨⟨(R Z377 u16 16),Z4101,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1277,(R u110 (R u98 Z2148 98) 110),Z3439⟩,⟨(R Z586 u16 16),Z1439,(R u110 (R u109 Z2356 109) 110),Z3688⟩,⟨(R u80 Z826 80),(R u34 Z1723 34),Z2695,Z3899⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R u82 Z1119 82),Z2013,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4122,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),Z2211,Z3496⟩,⟨(R u109 Z653 109),(R u95 Z1487 95),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3764⟩,⟨(R u82 Z906 82),Z1778,(R Z2778 u53 53),Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1190 23),Z2046,(R u61 Z3182 61)⟩,⟨⟨Z515,Z4150,Z515,Z515⟩,Z1370,Z2235,Z3572⟩,⟨Z724,Z1530,(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z952,(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u117 (R u109 Z1898 109) 117),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z331,Z4075,Z331,Z331⟩,Z1239,Z2100,Z3339⟩,⟨Z548,Z1413,Z2268,Z3635⟩,⟨(R u80 Z812 80),(R (R Z1628 u31 31) u64 64),Z2670,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R (R Z1979 u47 47) u55 55),Z3004⟩,⟨⟨(R u80 Z388 80),Z4107,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1288,(R u110 (R u98 Z2160 98) 110),Z3458⟩,⟨(R u80 Z608 80),(R u61 Z1454 61),(R u110 (R u109 Z2361 109) 110),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u117 Z2732 117),Z3904⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4034,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u23 Z1135 23),Z2020,Z3113⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),(R Z2220 u123 123),Z3524⟩,⟨(R u109 Z660 109),Z1502,(R u80 Z2479 80),Z3773⟩,⟨(R u82 Z912 82),Z1782,(R u117 Z2787 117),Z3928⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,Z1197,Z2054,(R u110 Z3220 110)⟩,⟨⟨Z520,Z4155,Z520,Z520⟩,(R u95 Z1384 95),Z2241,Z3578⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1535,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R Z965 u87 87),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u34 Z1912 34),Z2968⟩,⟨⟨Z344,Z4079,Z344,Z344⟩,Z1259,(R u109 Z2109 109),Z3357⟩,⟨Z555,Z1424,Z2272,Z3649⟩,⟨(R u80 Z816 80),(R u95 Z1637 95),Z2679,Z3872⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),Z1985,Z3016⟩,⟨⟨(R u1 Z411 1),Z4112,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),Z2174,Z3464⟩,⟨Z619,(R u61 Z1466 61),(R u110 (R u109 Z2365 109) 110),Z3724⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2031,(R Z3121 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2224,Z3539⟩,⟨Z671,Z1510,(R Z2538 u97 97),Z3789⟩,⟨(R u23 Z922 23),Z1792,Z2794,Z3934⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4059,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1222,Z2059,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,Z1397,Z2252,Z3591⟩,⟨(R u80 Z751 80),Z1545,(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2912,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u117 Z1058 117),(R u110 (R u98 Z1936 98) 110),Z2990⟩,⟨⟨(R Z351 u87 87),Z4091,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1268,(R u34 Z2125 34),Z3403⟩,⟨Z559,Z1433,(R u110 (R u109 Z2309 109) 110),Z3680⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1663 1) 34),Z2690,Z3881⟩⟩,⟨⟨⟨Z139,Z4009,Z139,Z139⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z3087⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z632,(R u95 Z1475 95),(R u110 Z2375 110),Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1185 23),Z2042,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z488,Z4146,Z488,Z488⟩,(R (R Z1364 u31 31) u59 59),Z2229,Z3553⟩,⟨(R u110 Z704 110),Z1515,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u23 Z935 23),(R Z1798 u97 97),Z2878,Z3939⟩⟩,⟨⟨⟨Z315,Z4064,Z315,Z315⟩,Z1226,Z2068,Z3321⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1401,Z2256,Z3615⟩,⟨(R u80 Z804 80),(R u127 (R u95 Z1586 95) 127),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u18 Z985 18),Z1852,(R u61 Z2930 61),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3969,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),(R u117 (R u109 Z1892 109) 117),Z2958⟩,⟨⟨(R u23 Z320 23),Z4071,(R u23 Z320 23),(R u23 Z320 23)⟩,(R Z1233 u87 87),Z2093,Z3333⟩,⟨Z545,Z1407,Z2265,Z3620⟩,⟨(R u80 Z809 80),(R u95 (R Z1600 u87 87) 95),Z2655,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),(R u110 (R u98 Z1949 98) 110),Z2998⟩,⟨⟨(R Z378 u16 16),Z4103,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1280,(R u98 Z2151 98),Z3441⟩,⟨(R Z588 u16 16),Z1440,(R u110 (R u109 Z2357 109) 110),Z3697⟩,⟨(R u80 Z827 80),(R u34 (R Z1729 u2 2) 34),Z2696,Z3901⟩⟩,⟨⟨⟨Z187,Z4014,Z187,Z187⟩,(R u82 Z1120 82),Z2014,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z429,Z4123,Z429,Z429⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨(R u109 Z654 109),(R Z1498 u125 125),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3765⟩,⟨(R u82 Z907 82),Z1779,(R u117 Z2781 117),Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1191 23),Z2047,(R u61 Z3184 61)⟩,⟨⟨Z517,Z4151,Z517,Z517⟩,(R u95 Z1372 95),Z2236,Z3574⟩,⟨Z735,Z1532,Z2594,Z3826⟩,⟨Z953,(R u34 Z1813 34),Z2897,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1905,(R Z2963 u125 125)⟩,⟨⟨Z333,Z4076,Z333,Z333⟩,Z1247,(R u109 Z2102 109),Z3341⟩,⟨Z550,Z1415,Z2269,Z3639⟩,⟨(R u80 Z813 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2671,Z3869⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R (R Z1982 u47 47) u55 55),Z3007⟩,⟨⟨(R u80 Z396 80),Z4108,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u18 Z1290 18),(R u110 (R u98 Z2161 98) 110),Z3460⟩,⟨(R u80 Z610 80),(R u61 Z1456 61),(R u110 (R u109 Z2362 109) 110),Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R u117 Z2733 117),Z3906⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4035,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u23 Z1141 23),Z2021,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4137,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3525⟩,⟨(R u109 Z663 109),Z1503,Z2488,Z3774⟩,⟨(R u82 Z914 82),Z1789,(R u117 Z2788 117),Z3929⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,Z1199,Z2055,Z3221⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R Z1391 u123 123),Z2242,Z3579⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1536,(R (R Z2620 u55 55) u59 59),Z3831⟩,⟨(R Z966 u87 87),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1025 23),(R u34 Z1917 34),Z2978⟩,⟨⟨(R Z347 u87 87),Z4081,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1260,(R Z2114 u97 97),Z3395⟩,⟨Z556,Z1428,Z2274,Z3661⟩,⟨(R u80 Z818 80),(R u95 (R u80 Z1638 80) 95),Z2680,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z1988,Z3017⟩,⟨⟨(R u1 Z414 1),Z4113,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1302 18),Z2179,Z3465⟩,⟨Z620,(R u61 Z1467 61),(R u110 Z2367 110),Z3730⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2039,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1344,Z2226,Z3540⟩,⟨Z677,Z1512,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u23 Z924 23),(R Z1794 u97 97),Z2795,Z3936⟩⟩,⟨⟨⟨Z309,Z4061,Z309,Z309⟩,Z1223,Z2063,Z3317⟩,⟨⟨Z529,Z4164,Z529,Z529⟩,Z1398,Z2253,Z3596⟩,⟨(R u95 (R u80 Z753 80) 95),Z1546,(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R u18 Z982 18),(R u98 Z1839 98),(R u61 Z2917 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3985,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u117 Z1059 117),(R u110 (R u98 Z1942 98) 110),Z2992⟩,⟨⟨(R Z352 u87 87),Z4095,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1271,(R u34 Z2132 34),Z3422⟩,⟨Z560,Z1436,(R u110 (R u109 Z2311 109) 110),Z3683⟩,⟨(R u80 Z822 80),(R u34 (R u1 Z1666 1) 34),Z2691,Z3895⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4010,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z3091⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1308 18),(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨(R Z643 u45 45),Z1478,(R u110 Z2381 110),Z3761⟩,⟨(R u82 Z901 82),Z1768,Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u23 Z1186 23),Z2043,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4147,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2230,Z3559⟩,⟨(R u80 Z711 80),Z1516,(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u23 Z936 23),Z1799,(R (R Z2880 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4065,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1227,Z2080,Z3324⟩,⟨Z534,Z1402,Z2257,Z3616⟩,⟨(R u80 Z805 80),(R u127 (R u95 Z1589 95) 127),Z2647,Z3860⟩,⟨(R u18 Z986 18),(R (R Z1877 u45 45) u53 53),(R u61 Z2931 61),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3970,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1007 82),(R u109 Z1893 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z328,Z4072,Z328,Z328⟩,Z1235,(R u109 Z2096 109),Z3335⟩,⟨Z546,Z1411,Z2266,Z3632⟩,⟨(R u80 Z810 80),Z1606,Z2656,Z3865⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),(R u98 Z1950 98),Z3001⟩,⟨⟨(R u80 Z384 80),Z4105,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1282,(R u110 (R u98 Z2154 98) 110),Z3445⟩,⟨(R Z590 u16 16),Z1441,(R u110 (R u109 Z2358 109) 110),Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2697,Z3902⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4015,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1121 82),Z2016,Z3111⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3517⟩,⟨(R u109 Z657 109),Z1500,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3769⟩,⟨(R u82 Z909 82),Z1780,(R u117 Z2782 117),Z3925⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4051,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1192 23),Z2051,(R u61 Z3186 61)⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,(R u95 Z1379 95),Z2239,Z3575⟩,⟨(R (R Z745 u16 16) u31 31),Z1533,(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨Z963,(R u34 Z1815 34),Z2898,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z335,Z4077,Z335,Z335⟩,Z1248,(R u109 Z2103 109),Z3351⟩,⟨Z551,Z1418,Z2270,Z3641⟩,⟨(R u80 Z814 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2673,Z3870⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1088 18),(R (R Z1983 u47 47) u55 55),Z3010⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3462⟩,⟨Z615,(R u61 Z1457 61),(R u110 (R u109 Z2363 109) 110),Z3721⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R u117 Z2736 117),Z3907⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4036,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨(R u109 Z664 109),Z1504,(R Z2513 u53 53),Z3784⟩,⟨(R u82 (R Z916 u66 66) 82),Z1790,(R u117 Z2789 117),Z3931⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,Z1200,Z2056,(R u110 Z3222 110)⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,Z1394,Z2249,Z3582⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1539,Z2623,Z3832⟩,⟨Z970,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3980,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z1037 23),(R u34 Z1918 34),Z2981⟩,⟨⟨(R Z349 u87 87),Z4085,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1265,Z2117,Z3397⟩,⟨Z557,Z1429,Z2275,Z3665⟩,⟨(R u80 Z819 80),(R u95 (R u80 Z1640 80) 95),Z2681,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4005,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z3071⟩,⟨⟨(R u1 Z415 1),Z4115,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨Z621,(R Z1468 u31 31),(R u110 Z2369 110),Z3756⟩,⟨(R u18 Z890 18),Z1751,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,Z2040,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1349,Z2227,Z3542⟩,⟨(R (R Z694 u16 16) u46 46),Z1513,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨Z926,(R Z1795 u97 97),Z2805,Z3937⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4062,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1224,Z2064,Z3318⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,Z1399,Z2254,Z3613⟩,⟨(R u95 (R u80 Z756 80) 95),Z1547,(R Z2643 u119 119),Z3849⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),(R u61 Z2919 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u117 Z1069 117),(R u98 Z1943 98),Z2994⟩,⟨⟨Z353,Z4097,Z353,Z353⟩,Z1273,(R u34 Z2137 34),Z3428⟩,⟨Z564,Z1437,(R u109 Z2320 109),Z3684⟩,⟨(R u80 Z823 80),(R u34 (R u1 Z1668 1) 34),Z2692,Z3896⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4011,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),Z2198,Z3493⟩,⟨(R u109 Z648 109),(R u95 Z1484 95),Z2435,Z3762⟩,⟨(R u82 Z902 82),Z1770,Z2767,Z3919⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u23 Z1187 23),Z2044,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),Z2231,Z3560⟩,⟨(R u110 (R u80 Z713 80) 110),Z1527,(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨Z937,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4067,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1228,(R Z2085 u45 45),Z3325⟩,⟨Z541,Z1403,Z2258,Z3617⟩,⟨(R u80 Z806 80),(R u127 (R u95 Z1592 95) 127),Z2652,Z3861⟩,⟨(R u82 Z997 82),(R u109 Z1880 109),Z2932,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3972,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),(R u117 Z1894 117),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z330,Z4073,Z330,Z330⟩,Z1236,(R u109 Z2097 109),Z3337⟩,⟨Z547,Z1412,Z2267,Z3633⟩,⟨(R u80 Z811 80),Z1617,Z2665,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3993,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1082 18),Z1958,Z3003⟩,⟨⟨(R u80 Z387 80),Z4106,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1285,(R u98 Z2157 98),Z3452⟩,⟨(R u80 Z604 80),Z1447,(R u110 (R u109 Z2359 109) 110),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2699,Z3903⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,Z1126,Z2019,Z3112⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3521⟩,⟨(R u109 Z659 109),Z1501,(R u110 (R u80 Z2476 80) 110),Z3771⟩,⟨(R u82 Z910 82),Z1781,(R u117 Z2783 117),Z3926⟩⟩,⟨⟨⟨Z262,Z4053,Z262,Z262⟩,Z1196,Z2053,(R (R Z3203 u46 46) u64 64)⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,Z1381,Z2240,Z3577⟩,⟨(R (R Z746 u16 16) u47 47),Z1534,(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R Z964 u87 87),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u34 Z1911 34),Z2965⟩,⟨⟨Z341,Z4078,Z341,Z341⟩,Z1251,Z2106,Z3352⟩,⟨Z554,Z1423,Z2271,Z3644⟩,⟨(R u80 Z815 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2678,Z3871⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1093 18),(R (R Z1984 u47 47) u55 55),Z3015⟩,⟨⟨Z406,Z4111,Z406,Z406⟩,(R u18 Z1297 18),Z2170,Z3463⟩,⟨Z618,(R u61 Z1465 61),(R u110 (R u109 Z2364 109) 110),Z3722⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R u117 Z2745 117),Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4038,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2028,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,Z2223,Z3538⟩,⟨Z665,Z1508,(R u117 Z2525 117),Z3787⟩,⟨Z917,Z1791,Z2793,Z3933⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4058,(R u23 Z303 23),(R u23 Z303 23)⟩,Z1202,Z2057,(R u110 Z3223 110)⟩,⟨⟨Z525,Z4162,Z525,Z525⟩,Z1395,Z2250,Z3589⟩,⟨(R (R Z750 u31 31) u47 47),Z1541,Z2636,Z3842⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R Z2911 u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R Z1048 u53 53),(R u98 Z1932 98),Z2989⟩,⟨⟨(R Z350 u87 87),Z4087,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1267,(R u34 Z2119 34),Z3399⟩,⟨Z558,Z1430,(R u110 (R u109 Z2307 109) 110),Z3670⟩,⟨(R u80 Z820 80),Z1643,Z2682,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),(R Z2006 u111 111),Z3085⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z630,(R u95 Z1474 95),(R u110 Z2374 110),Z3758⟩,⟨(R u18 Z894 18),Z1763,(R (R u117 Z2751 117) u125 125),Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4043,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1184 23),Z2041,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2228,Z3543⟩,⟨(R (R Z695 u16 16) u46 46),Z1514,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨(R u23 Z934 23),(R Z1796 u97 97),Z2859,Z3938⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4063,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1225,Z2067,Z3319⟩,⟨⟨Z531,Z4166,Z531,Z531⟩,Z1400,Z2255,Z3614⟩,⟨(R u95 (R u80 Z758 80) 95),(R u127 (R u95 Z1583 95) 127),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R u18 Z984 18),Z1850,Z2922,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1070 u87 87),(R u98 Z1944 98),Z2995⟩,⟨⟨(R Z374 u16 16),Z4099,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1274,(R u98 Z2145 98),Z3434⟩,⟨Z565,Z1438,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3686⟩,⟨(R u80 Z824 80),(R u34 (R u1 Z1669 1) 34),Z2693,Z3897⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R u82 Z1115 82),Z2011,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4121,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),Z2205,Z3495⟩,⟨(R u109 Z651 109),(R u95 Z1485 95),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3763⟩,⟨(R u82 Z903 82),Z1777,Z2768,Z3921⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u23 Z1189 23),Z2045,Z3177⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,(R u95 Z1368 95),Z2233,Z3561⟩,⟨(R u110 Z716 110),Z1528,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z941,(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z318,Z4068,Z318,Z318⟩,(R Z1229 u87 87),(R Z2089 u45 45),Z3327⟩,⟨Z542,Z1404,Z2259,Z3618⟩,⟨(R u80 Z807 80),(R u127 (R u95 Z1595 95) 127),Z2653,Z3862⟩,⟨(R u82 Z998 82),(R u117 Z1881 117),Z2946,Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
