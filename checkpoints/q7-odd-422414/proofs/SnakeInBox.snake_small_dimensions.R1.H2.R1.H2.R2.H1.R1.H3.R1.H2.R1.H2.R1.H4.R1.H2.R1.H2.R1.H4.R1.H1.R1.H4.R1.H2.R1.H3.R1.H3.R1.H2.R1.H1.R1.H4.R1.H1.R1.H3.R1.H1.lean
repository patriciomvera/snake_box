import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2525002 : Store4 := (node (node (node (node (node (lf 90119) (lf 7315267629) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 114910844559503) (lf 12416622771) (lf 136905372803241) (lf 10939924496)) (node (lf 8043492070650799079562) (lf 851282596235411612) (lf 134706483716275) (lf 639011)) (node (lf 1466531) (lf 183623811194894) (lf 3457297) (lf 133055537627226))) (node (node (lf 1138699) (lf 1360112928808026126) (lf 139103053652125) (lf 3473761)) (node (lf 1220755) (lf 1515577) (lf 68727060930667) (lf 10939990040)) (node (lf 8117414155484147122316) (lf 614467) (lf 139104933028053) (lf 16912449571)) (node (lf 1026919682631073954) (lf 132506252353681) (lf 3490079) (lf 16643981413))) (node (node (lf 13624500363) (lf 97318524526737) (lf 15101296800) (lf 3244397)) (node (lf 101165808427156) (lf 33539064422427) (lf 139104396091565) (lf 95667980976156)) (node (lf 2214846489) (lf 1663051) (lf 136905641238713) (lf 119859250413626)) (node (lf 11342766217) (lf 5973385237) (lf 3326251) (lf 11342766217))) (node (node (lf 25840603750407) (lf 12148170899) (lf 1908963) (lf 3309943)) (node (lf 87421711769739) (lf 8389107771) (lf 1657386792527921200) (lf 10603749406)) (node (lf 123705863954585) (lf 5167996941) (lf 1139544861982818492) (lf 16643981379)) (node (lf 129204361732267) (lf 1558296054712582170) (lf 3375425) (lf 129204361732267)))) (node (node (node (lf 1204363) (lf 11611234445) (lf 123709890977949) (lf 3490127)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 59930564976683) (lf 9664315408)) (node (lf 8043618172539877081226) (lf 12819325103) (lf 2007157) (lf 15033172003)) (node (lf 368681) (lf 62127843434573) (lf 3162391) (lf 15369764960))) (node (node (lf 5033287691) (lf 8781505959783715651726) (lf 9298167940976811278492) (lf 3195235)) (node (lf 29138736029715) (lf 8120639529) (lf 68726792478765) (lf 10201186328)) (node (lf 1288047087694594062) (lf 696387) (lf 9150688575524852891828) (lf 11677581358)) (node (lf 11745435815) (lf 1794261) (lf 3227941) (lf 131957099724906))) (node (node (lf 95117487743115) (lf 132503030849681) (lf 13060808269526108487714) (lf 3408241)) (node (lf 17044376608787) (lf 1414162721943142426) (lf 9298240007368016167084) (lf 119857237147676)) (node (lf 6509830175) (lf 99739700883462732043010058) (lf 16712007864) (lf 128655343566906)) (node (lf 12416524425) (lf 16443482325) (lf 3506479) (lf 12416524425))) (node (node (lf 87420906365067) (lf 16308986035) (lf 1958115) (lf 3187075)) (node (lf 120407060603027) (lf 8389107765) (lf 1085498367919587536) (lf 10604027934)) (node (lf 123705863938193) (lf 7315496973) (lf 3187075) (lf 827470)) (node (lf 129205167055019) (lf 1810525) (lf 3506497) (lf 129205167055019)))) (node (node (node (lf 1543577607) (lf 15906250925) (lf 121510733389981) (lf 3391835)) (node (lf 1204243) (lf 12819308723) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 121506840682651) (lf 12819226783) (lf 68727597867093) (lf 15704342563)) (node (lf 1417379) (lf 53331750412305) (lf 3293467) (lf 136354475212896))) (node (node (lf 9597722763) (lf 3288719405) (lf 53332555800609) (lf 3211625)) (node (lf 954862087250813074) (lf 16711622837) (lf 110016824881924623227781164) (lf 15369175064)) (node (lf 104464343359642) (lf 1876173) (lf 25099698290) (lf 15369355310)) (node (lf 3288670247) (lf 1990875) (lf 3162407) (lf 133057014022256))) (node (node (lf 112711552966797) (lf 1080961229026328744) (lf 827491) (lf 3539313)) (node (lf 50031738724379) (lf 855787295844221082) (lf 16175194347) (lf 131951865233436)) (node (lf 6509830173) (lf 120410282221707) (lf 1711436585663037500) (lf 138550948364346)) (node (lf 1400875) (lf 53332287332377) (lf 3211577) (lf 1400875))) (node (node (lf 86871083442314) (lf 1482805) (lf 1908841) (lf 3416479)) (node (lf 102815008776339) (lf 95509714816837451367415836) (lf 1085498367650955440) (lf 133051511095326)) (node (lf 1008894837821472912) (lf 14832771277) (lf 3293443) (lf 16241279054)) (node (lf 8633859947400709554314) (lf 53332555816989) (lf 3195205) (lf 8633859947400709554314)))) (node (node (node (lf 13745036271623) (lf 26941189349391) (lf 139103322218701) (lf 3244381)) (node (lf 3422773267) (lf 12752191666) (lf 1071986469458690218) (lf 138548129792016)) (node (lf 6936696433977169445004) (lf 175925887434800) (lf 136905641320661) (lf 16241279011)) (node (lf 1876137) (lf 62128917192721) (lf 3359007) (lf 16107044965))) (node (node (lf 11476787339) (lf 62125695688721) (lf 1585320401323032608) (lf 3391851)) (node (lf 1252013892092182534) (lf 136901614280857) (lf 139104127639757) (lf 136349643374616)) (node (lf 1318945) (lf 7047094345) (lf 8121032793) (lf 136351119769646)) (node (lf 7046832169) (lf 133055538430098) (lf 3162411) (lf 138554706460786))) (node (node (lf 43432789811215) (lf 63225878454323) (lf 1876195) (lf 3162487)) (node (lf 50029859659787) (lf 1548349) (lf 16040943791) (lf 10603487262)) (node (lf 88521357631641) (lf 119860459298954) (lf 139104597410012) (lf 1876035)) (node (lf 90067113590792198824411146) (lf 12691900403601361141784) (lf 3522875) (lf 90067113590792198824411146))) (node (node (lf 1187857) (lf 4094107701) (lf 13282196222757233557544) (lf 3383707)) (node (lf 120409073901723) (lf 139100906021037) (lf 7852679219) (lf 11678277678)) (node (lf 417827) (lf 14832738445) (lf 3514795) (lf 14630559834)) (node (lf 3020251149) (lf 53332555767837) (lf 3342661) (lf 3020251149))))) (node (node (node (node (lf 155655) (lf 7315365933) (lf 123709890978005) (lf 3359055)) (node (lf 114910844690577) (lf 12685058227) (lf 1117024664621449384) (lf 95667175669776)) (node (lf 8043618172539944263826) (lf 1135011022429913260) (lf 16443662515) (lf 1335374)) (node (lf 1859747) (lf 183623744045070) (lf 3490065) (lf 136354072559706))) (node (node (lf 1006739467) (lf 105015240155307) (lf 9298167940976811344076) (lf 3490145)) (node (lf 12013756563) (lf 3825639449) (lf 62129722712141) (lf 95667712540696)) (node (lf 8117414157133615890572) (lf 811075) (lf 139104933028021) (lf 16912769148)) (node (lf 1368103) (lf 131956429430988) (lf 3522847) (lf 16644874360))) (node (node (lf 7453250302387237781643) (lf 132503030849709) (lf 123709823778976) (lf 3342701)) (node (lf 101165338624136) (lf 1414163272303001642) (lf 132507057627309) (lf 102265050841116)) (node (lf 53328528793625) (lf 58829979639883) (lf 16712106216) (lf 123157785346106)) (node (lf 12416589993) (lf 7852433429) (lf 3359023) (lf 12416589993))) (node (node (lf 43432789794823) (lf 16308936883) (lf 1958121) (lf 3342711)) (node (lf 102815008792731) (lf 33539064504349) (lf 1657386792527724592) (lf 10603839518)) (node (lf 123705863954577) (lf 7315529805) (lf 1958079) (lf 16912449603)) (node (lf 102815948431499) (lf 190221619118106) (lf 3408193) (lf 102815948431499)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 139103053766869) (lf 3539279)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 1286173) (lf 12819325087) (lf 68727597867123) (lf 15033720928)) (node (lf 434217) (lf 53331750412361) (lf 3211543) (lf 128657893703776))) (node (node (lf 2885902347) (lf 8781505959783715618958) (lf 9298154428528259072156) (lf 3309923)) (node (lf 86321931657363) (lf 8120639513) (lf 68727060930637) (lf 119856968712216)) (node (lf 1288047087694561294) (lf 630857) (lf 9298262528114529304756) (lf 119858445107246)) (node (lf 1384615) (lf 1990869) (lf 3260709) (lf 133056611369066))) (node (node (lf 112709673787531) (lf 132503030833297) (lf 16309379299) (lf 3457393)) (node (lf 17044376608779) (lf 105016045559987) (lf 8855504637150434525356) (lf 123155772080156)) (node (lf 2214830105) (lf 99740291179273090748661770) (lf 2072701) (lf 131953878499386)) (node (lf 15637881001) (lf 14832803989) (lf 3522863) (lf 15637881001))) (node (node (lf 96216999387275) (lf 16308920467) (lf 16040878247) (lf 3219847)) (node (lf 102814874558603) (lf 4094009373) (lf 1085498367919587504) (lf 15369224222)) (node (lf 123705863905425) (lf 14027432139) (lf 3195139) (lf 1876046)) (node (lf 129204361715851) (lf 53332555817045) (lf 3522881) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 15906349229) (lf 139103053766813) (lf 3473755)) (node (lf 1543675923) (lf 12416606375) (lf 131407546245291) (lf 131951059927056)) (node (lf 121508719730843) (lf 4094107697) (lf 68727597867061) (lf 15704809578)) (node (lf 1482915) (lf 62127843434513) (lf 3391773) (lf 138553498501216))) (node (node (lf 10403029131) (lf 3288719401) (lf 53332287299617) (lf 3309929)) (node (lf 954862087519248530) (lf 12416524441) (lf 139104396091627) (lf 128653061865496)) (node (lf 855771900802187406) (lf 1876181) (lf 2039929) (lf 128654538260526)) (node (lf 3825541159) (lf 1794195) (lf 3211559) (lf 136355548954736))) (node (node (lf 1171471) (lf 1080961229026328720) (lf 860261) (lf 3539315)) (node (lf 32437673615379) (lf 855787295844155546) (lf 1974511) (lf 133051376877596)) (node (lf 2214797329) (lf 129206375243915) (lf 1711436585662906428) (lf 639043)) (node (lf 32438747488267) (lf 66526963769417) (lf 3359035) (lf 32438747488267))) (node (node (lf 95667176464522) (lf 3825639475) (lf 66528037642313) (lf 3473789)) (node (lf 120407194820755) (lf 103916399665309) (lf 1085497268139327664) (lf 136350046027806)) (node (lf 1008894837687255184) (lf 15906513101) (lf 3326211) (lf 16643981390)) (node (lf 8633913990596238000266) (lf 51133398229021) (lf 3227973) (lf 8633913990596238000266)))) (node (node (node (lf 92919001391241) (lf 1360113478899417126) (lf 123709890863261) (lf 3318163)) (node (lf 10109040946669330530323) (lf 12349489318) (lf 1071986469458493610) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 175925887434784) (lf 136905641320629) (lf 16241680498)) (node (lf 1482925) (lf 132506252353741) (lf 3408159) (lf 16108003440))) (node (node (lf 13624270987) (lf 7583703085) (lf 1585320401054597152) (lf 3457387)) (node (lf 48932092846103) (lf 136901614182553) (lf 139104127639725) (lf 138548666662936)) (node (lf 18144022470673) (lf 7047159881) (lf 8121032761) (lf 138550143057966)) (node (lf 3825541129) (lf 1744981) (lf 3195179) (lf 138555109113976))) (node (node (lf 43433863553039) (lf 63225878437907) (lf 1908965) (lf 3211639)) (node (lf 50031738740763) (lf 4094124085) (lf 1958063) (lf 10940039198)) (node (lf 88521357631633) (lf 1679437) (lf 139104597409980) (lf 15704342595)) (node (lf 90068884532266470469812234) (lf 1794139) (lf 3277117) (lf 90068884532266470469812234))) (node (node (lf 82209907429036952849072136) (lf 3825639445) (lf 16712081641) (lf 83572547584016)) (node (lf 120409073868947) (lf 139100906021021) (lf 7718330419) (lf 12482723875)) (node (lf 811043) (lf 8707854109071898132620) (lf 3547567) (lf 15369715802)) (node (lf 7315234859) (lf 68725987057741) (lf 3162443) (lf 7315234859))))) (node (node (node (node (lf 548871) (lf 11879686315) (lf 123709890977997) (lf 3408207)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 1925227) (lf 102264245534736)) (node (lf 8043618172539944263818) (lf 1135011022027194524) (lf 16309313715) (lf 14630469667)) (node (lf 368675) (lf 1712209) (lf 3522833) (lf 138553095848026))) (node (node (lf 1812062219) (lf 8781505959783715651750) (lf 8265136760400524181660) (lf 3514795)) (node (lf 1269907) (lf 8120639541) (lf 62129722712109) (lf 102264782405656)) (node (lf 1302559) (lf 598083) (lf 136905641074869) (lf 102266258800686)) (node (lf 1324080283297005574) (lf 123159329734800) (lf 3178789) (lf 16912449637))) (node (node (lf 1155085) (lf 97318524493969) (lf 15101198496) (lf 3285391)) (node (lf 101165808427144) (lf 1414163272303001626) (lf 139104127393965) (lf 10469531676)) (node (lf 2214846481) (lf 50033081278475) (lf 136905574121656) (lf 12483076154)) (node (lf 11879653513) (lf 1810645) (lf 3408175) (lf 11879653513))) (node (node (lf 43433863667727) (lf 133603213615283) (lf 16040927399) (lf 3424633)) (node (lf 120407194837147) (lf 68723570860061) (lf 1657386792259289136) (lf 119857371365406)) (node (lf 88521223381137) (lf 5436448781) (lf 1949886) (lf 14630469710)) (node (lf 129204227498123) (lf 14832853147) (lf 3440961) (lf 129204227498123)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 121510733455517) (lf 3211609)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 85837127663781805736280084) (lf 1564847) (lf 68727329415253) (lf 1876003)) (node (lf 10773348927599370633250) (lf 62127843434569) (lf 3244315) (lf 131956428636256))) (node (node (lf 5033385995) (lf 8781505959233624260750) (lf 1843297) (lf 3342691)) (node (lf 99516339658901) (lf 11511308765289616048152) (lf 110016382146554406048989228) (lf 123155503644696)) (node (lf 855771900802187406) (lf 11953940565911115726914) (lf 9298276040562678857908) (lf 123156980039726)) (node (lf 1433767) (lf 1745043) (lf 3309861) (lf 136355146301546))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 1089999767986790562) (lf 3482023)) (node (lf 32437673631771) (lf 7010609527555859234970) (lf 9298226494919463764140) (lf 15369207836)) (node (lf 53328528777241) (lf 99740291233316286277107722) (lf 68726792364093) (lf 133053390143546)) (node (lf 15637749897) (lf 16443416725) (lf 3162419) (lf 15637749897))) (node (node (lf 96217938927759) (lf 133603213598867) (lf 1958055) (lf 3375485)) (node (lf 120407060603019) (lf 8389107757) (lf 8892402629997261095088) (lf 128653464518686)) (node (lf 725166411895472272) (lf 14832738507) (lf 3227907) (lf 15704342606)) (node (lf 129205167022219) (lf 53332555817037) (lf 3547567) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 8707709976289488486540) (lf 139103322218709) (lf 3490139)) (node (lf 1812127763) (lf 12819308711) (lf 130307900334251) (lf 133050571571216)) (node (lf 121506840682637) (lf 4094042145) (lf 112434528969722038816768052) (lf 16107044899)) (node (lf 1417385) (lf 62128917192781) (lf 3490077) (lf 15704342629))) (node (node (lf 11476770955) (lf 3288719377) (lf 1585320401323098192) (lf 3342697)) (node (lf 17044108140563) (lf 16711622825) (lf 132507057873101) (lf 131951596797976)) (node (lf 104464343359630) (lf 15302557900) (lf 8121131097) (lf 131953073193006)) (node (lf 7046766631) (lf 1990803) (lf 3309863) (lf 138554572243056))) (node (node (lf 43431850270727) (lf 1080961229026295952) (lf 893029) (lf 3309941)) (node (lf 50029859659795) (lf 846779546229620890) (lf 16175194287) (lf 136349911810076)) (node (lf 6509830169) (lf 129207314768011) (lf 1711436585126035516) (lf 14630469699)) (node (lf 58827831894059) (lf 53332287234073) (lf 3391803) (lf 58827831894059))) (node (node (lf 95668115996815) (lf 4094074931) (lf 66528037642281) (lf 3506557)) (node (lf 102815008776331) (lf 139100906021045) (lf 1990771) (lf 138549069316126)) (node (lf 319523) (lf 14027432077) (lf 3350935) (lf 16912449614)) (node (lf 1417261) (lf 68725718605853) (lf 3260741) (lf 1417261)))) (node (node (node (lf 11275468937) (lf 1360113478899417102) (lf 139103322218653) (lf 3375457)) (node (lf 10403094675) (lf 12752191654) (lf 1071985919098699946) (lf 86871619387416)) (node (lf 8117414157133615939732) (lf 175925887369248) (lf 139104664576213) (lf 16643981347)) (node (lf 1876141) (lf 123709085556881) (lf 3440927) (lf 16241279077))) (node (node (lf 11476885643) (lf 7583703081) (lf 123709890896033) (lf 3506539)) (node (lf 48932092846089) (lf 1116994424494424216) (lf 130307900154029) (lf 86871887822876)) (node (lf 2214846493) (lf 5973286921) (lf 8120901689) (lf 12482797626)) (node (lf 7046897705) (lf 6241853525) (lf 3244331) (lf 7046897705))) (node (node (lf 25840603750411) (lf 11289920812058490978322) (lf 1941733) (lf 3252619)) (node (lf 85232590957988797898440714) (lf 4094124077) (lf 1974385) (lf 95668115193886)) (node (lf 123705863954589) (lf 5436448843) (lf 139104597278908) (lf 16107044931)) (node (lf 102816082665643) (lf 190221686366282) (lf 3326269) (lf 102816082665643))) (node (node (lf 82209907429036952849055752) (lf 7852204085) (lf 16175145129) (lf 85771570872336)) (node (lf 120409073868939) (lf 139100905971869) (lf 1666395641519816754) (lf 12483584058)) (node (lf 1368227) (lf 183623811194954) (lf 3383707) (lf 128657491050586)) (node (lf 4094042157) (lf 53332555702301) (lf 3195211) (lf 4094042157))))) (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 139103322218715) (lf 3457359)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 59930565173323) (lf 9664225296)) (node (lf 8043618171440365453450) (lf 1564859) (lf 134156727894194) (lf 14631067738)) (node (lf 434211) (lf 53331750412365) (lf 3424531) (lf 15033213024))) (node (node (lf 2885804043) (lf 8781442908838841073806) (lf 9298167940976811344028) (lf 3539297)) (node (lf 1466515) (lf 3825541145) (lf 68726792478797) (lf 10201096216)) (node (lf 1288047087694594070) (lf 630851) (lf 9298276040563618513076) (lf 11677491246)) (node (lf 11745435815) (lf 131955422757008) (lf 3195173) (lf 16913309820))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 1859683) (lf 3375473)) (node (lf 1269787) (lf 1414163272302936090) (lf 9298240007368016167116) (lf 10469621788)) (node (lf 53328528793617) (lf 58829174300683) (lf 16712106168) (lf 15369453626)) (node (lf 15637815465) (lf 2007253) (lf 3457327) (lf 15637815465))) (node (node (lf 81605370723237347941498886) (lf 12550824083) (lf 1908903) (lf 3449251)) (node (lf 102814874558611) (lf 4094074909) (lf 132507057856721) (lf 123155906297886)) (node (lf 123705863938201) (lf 7315628109) (lf 3162371) (lf 15033172046)) (node (lf 102816082649227) (lf 120960977551514) (lf 3473729) (lf 102816082649227)))) (node (node (node (lf 10872832138) (lf 11879686285) (lf 139103053766861) (lf 3359067)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 1630362445917274154) (lf 15369109520)) (node (lf 85837127663781805736280076) (lf 1564831) (lf 68727329415221) (lf 1876131)) (node (lf 1384611) (lf 62128917192783) (lf 3277083) (lf 133055940280416))) (node (node (lf 5033517067) (lf 1450033) (lf 53332555800657) (lf 3178857)) (node (lf 117108525703317) (lf 12416622745) (lf 110016824868412175078228012) (lf 10201374744)) (node (lf 87971601793166) (lf 1745101) (lf 991347) (lf 11677769774)) (node (lf 1384489) (lf 16309248213) (lf 3326245) (lf 138554169589866))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 1876069) (lf 3506545)) (node (lf 50029859676187) (lf 855787295844221098) (lf 9298240007367613317292) (lf 128653330300956)) (node (lf 2214830097) (lf 129207314784459) (lf 1711436585663037532) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 66526963769429) (lf 3309875) (lf 8560118009301034123400))) (node (node (lf 96217938911371) (lf 8929061900174174208146) (lf 130857454813350) (lf 3391869)) (node (lf 120409073885339) (lf 8389107741) (lf 1085498367919390896) (lf 131951999451166)) (node (lf 1008894837821505688) (lf 15906480331) (lf 3260675) (lf 16107044942)) (node (lf 6862972516324592599178) (lf 68725987057755) (lf 3178821) (lf 6862972516324592599178)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 123709890928797) (lf 3539291)) (node (lf 3422740499) (lf 104465954128038) (lf 1071986469458690250) (lf 136349106503696)) (node (lf 121508719763613) (lf 3825606689) (lf 139104933028083) (lf 16107462768)) (node (lf 1482921) (lf 62128917192777) (lf 3522845) (lf 15705350250))) (node (node (lf 10403045515) (lf 7583703087) (lf 1585320401323098144) (lf 3359083)) (node (lf 17044108140551) (lf 16711622809) (lf 132507057873069) (lf 133051108442136)) (node (lf 104464276209806) (lf 5973352521) (lf 8121131065) (lf 133052584837166)) (node (lf 3825606697) (lf 16309248147) (lf 3326247) (lf 136355683172466))) (node (node (lf 25840603766799) (lf 1466419) (lf 958565) (lf 3342709)) (node (lf 32437673615371) (lf 855786745484361882) (lf 1958123) (lf 138548935098396)) (node (lf 6509830161) (lf 128657491853515) (lf 139104664395965) (lf 15033172035)) (node (lf 58827026554891) (lf 66526963769369) (lf 3506491) (lf 58827026554891))) (node (node (lf 95668115988618) (lf 3557187605) (lf 13282160193960214593576) (lf 3539325)) (node (lf 120407194820747) (lf 103916399599773) (lf 7852679267) (lf 11677319203)) (node (lf 352291) (lf 15906611405) (lf 3482023) (lf 123159932829786)) (node (lf 4094009387) (lf 68725987057749) (lf 3293509) (lf 4094009387)))) (node (node (node (lf 11275534473) (lf 1360113478899384334) (lf 139103053717661) (lf 3408225)) (node (lf 12013707411) (lf 12752142502) (lf 1941613) (lf 10200834072)) (node (lf 8117414157133615939724) (lf 175925618933792) (lf 139104664576181) (lf 16644333688)) (node (lf 1876149) (lf 132505178579089) (lf 3473695) (lf 16242221170))) (node (node (lf 13624369291) (lf 7583703057) (lf 15101296848) (lf 3539307)) (node (lf 87971199090824) (lf 1531963) (lf 139104396091597) (lf 10940022812)) (node (lf 53328528793629) (lf 7047028745) (lf 13872496542763149099064) (lf 12482887738)) (node (lf 12416524455) (lf 7852466261) (lf 3309867) (lf 12416524455))) (node (node (lf 43432789794827) (lf 12550840499) (lf 2007269) (lf 3277175)) (node (lf 87421711769747) (lf 4094124061) (lf 1657386792527921232) (lf 102265185058846)) (node (lf 88521357598865) (lf 7315497035) (lf 139104060407996) (lf 16241279043)) (node (lf 96218878664843) (lf 190221686366234) (lf 3350935) (lf 96218878664843))) (node (node (lf 114909770817679) (lf 7852236853) (lf 16712016041) (lf 86871082516496)) (node (lf 6862900449933387776138) (lf 139100905906333) (lf 16443662563) (lf 1335363)) (node (lf 1400995) (lf 1504246261309063182) (lf 3162383) (lf 131956025983066)) (node (lf 3288702989) (lf 68725987057693) (lf 3293515) (lf 3288702989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef634682390e59 0x1a0a3dfc455095d 0xdf23e0c23f046e 0x140c14c47c3871e) (w 0x1f1e3e084e48f8b 0x17843e4c6790b31 0x1f3633c85e08f97 0x1ad23e7c7cb0639)) (q (w 0x1f463d9878d07ae 0x17aa3e9c0db024d 0x1f5e18f87d58af6 0x168418f85790bd1) (w 0x1f6e06382d08fb3 0x1d0a332c6670cc9 0x19e42e147dd81b6 0x1f860a4843a8fbf))) (q (q (w 0x174a3f1c7c90c39 0x186c2d645d38cf2 0xcb43f2c18d0bee 0x1fa60ab843a8fcf) (w 0xa623f5c7cd0b85 0x19e432347ed8542 0x168e2bd85a28fdf 0x12bc2f9865d0c81)) (q (w 0x18942c144af865a 0x1f7c32345838c9e 0x1fce11b831e8fe3 0x1fd63bf83f10da1) (w 0x1fde2e3864d0b3d 0x1b223fcc2df0da1 0x4a23fdc31b05be 0x1ffe0a487fd81b6)))) (q (q (q (w 0x1b7c400c1d50439 0x51434648038dba 0x9b400748058292 0x58c09a426d8302) (w 0x14bc2258780900f 0x169433485cc9013 0xc622e6c18d04ba 0xa2c296480b85c2)) (q (w 0x203e2368564901b 0x1f6a408c7f70251 0x167c18d812905b2 0x171c2be85770bc2) (w 0x82c2ad47db8b86 0x174c2f04813840e 0x205e25984e8902b 0x167c2bb85c7043d))) (q (q (w 0x6b423748198256 0xc743e5812a9037 0x19bc338861e903b 0x208609886dc903f) (w 0x188a411c57d0cd9 0x209e2f488258c4a 0x20ae18e88298872 0x87a303c64d0c0d)) (q (w 0x170e2f0857d0b86 0x180c1c0482d863a 0x20c630e882f8afa 0x1724304c6250c11) (w 0x208e41185989067 0x178a41ac7e30871 0x10e241bc66f0ce2 0xc7241cc5790c46))))) (q (q (q (q (w 0x20ee31185790bd2 0x20f607480ed001d 0x187441fc6790c1d 0x210e2bc85d69083) (w 0x166c422c6710ba9 0x210e4218614908f 0x20f637e883d0e81 0x3ac383c707001d)) (q (w 0x20f641e80ef01ce 0x3a424c83f0cd9 0x1c2c007484b8e46 0x1bf637e800e8e17) (w 0x105620c84150669 0x1b9a426c1ad0449 0x15dc2e3484f9056 0x117c180855a8b8f))) (q (q (w 0x21460ce819f08ba 0x40e08280090205 0x41619a870f001d 0x1562387c2570589) (w 0x1662429c45d08be 0x15ec32845998fde 0x17ae2f5885589ca 0xa7a42bc57b0b95)) (q (w 0x136c2b24859835a 0x2176207833490b7 0x1682337c6710cdd 0x19ac2d345798af2) (w 0xa622d0c18d0ba2 0x17bc196485f856e 0x117422f855a90c3 0x1e9c39181a090c7)))) (q (q (q (w 0x6342ba85ae8e47 0xcb413d87e48aeb 0x3c01b822c84f7 0xb4c16780a30526) (w 0x151a2d7c30703ba 0x117c28347e58a2e 0xb5a433c45910cb 0x1bc39448698072)) (q (w 0x5f40c0829e90d7 0x3d4078870690db 0x7a411240f981f2 0x21c625f84e890df) (w 0x141a439c82f0bc1 0x112c24c48758a2e 0x21e60d6822a90ef 0x187443dc6790c05))) (q (q (w 0x21fe338861090fb 0x167a440c5170a85 0x22161c088838c0e 0x8b2443c4bf09dd) (w 0xb7c36b4889835a 0xb7c3a6488b85c2 0xbbc39d488d8da6 0x1f64095488f8d82)) (q (w 0x16862d082ac9123 0x1be400748938f42 0x21b6436800e912b 0x2ca381c703001d) (w 0xbfc09040b3850a 0x117c2a242858842 0x15dc325489788b6 0xfc24d844c9133)))))) (q (q (q (q (q (w 0x1e4c1fa87769137 0x84c24d489d8d96 0x19e431b489f840e 0xb940ea82c68c6f) (w 0x228e11a831e9143 0x1382452c5c3063d 0xe404248a78fe2 0x127c27548a9806a)) (q (w 0x22b60ac81309157 0xc6a457c1c3049d 0x117426648b1906e 0xa0414482d09167) (w 0xc6c40a82c4916b 0x22e63348566916f 0x22ee0c680070b4a 0xc7245ec1d50441))) (q (q (w 0x1a45fc21d0fd6 0x19222b3c5690ace 0x3cc38545698cde 0x175433885c49183) (w 0x205640a82c68bab 0x230e3a781d50e71 0x15522bdc57b0bb1 0x174c33645d9893e)) (q (w 0xe401d849c918b 0x180e3f78602918f 0x15de32585770bcd 0x12cc2ac464b863e) (w 0x102e205885c8fdf 0x18ea42ec8a70439 0x19c431c48a78c9a 0x232624f855e8c73)))) (q (q (q (w 0x157a3f8c7f10439 0x19a42fd48cb8792 0xd2619683490bde 0x17ee39a82350d25) (w 0x17ea466c217046e 0x12842aa45fb8f82 0x234625084e2919f 0xc02469c4050669)) (q (w 0xdac19a48d5841a 0x65415e48d7887e 0x236e1e2833491b3 0x150c2a4828b0a55) (w 0x100e20188d291bb 0x94e12a819504a5 0x95623885090a85 0xa84469c4710a91))) (q (q (w 0x23863f884e291bf 0x3a2e5c8550b95 0x19b42aa46a18d42 0x22e42f7457d8afa) (w 0x14b22f7c32d000e 0x110242ac557051a 0x63c00748b9878a 0x150c22f88dc831f)) (q (w 0x2396034813291c7 0x1102473c269053d 0xb5a474c44506e2 0x15ec16248eb84d2) (w 0x1a2411a872891db 0x1a40b1813291df 0x20ee41d843691e3 0x109e213832f0851))))) (q (q (q (q (w 0x193a214c3990875 0xd3c1f348f38c4a 0x72c2a348f5881e 0xde404448f78a86) (w 0x135c43b48f986e2 0x23ee338859a90ef 0x156247ec847058d 0xbbc18d48ff8426)) (q (w 0xa1c28185289203 0x11040b483a69207 0x1332482c32f087e 0x15f430744cd86ee) (w 0x122a483c3dd0afb 0x11ec27849098942 0x184647d86109217 0xf8247dc39b0669))) (q (q (w 0x1332486c343019e 0x133627884e90422 0xf7431d864d0c25 0x243e1a1863b8922) (w 0x1f8e09487e30875 0x1592488c0cd024d 0xa542374913860e 0xea41ac49158a82)) (q (w 0x7c0474917866a 0x246e1f783e09233 0x24761ef8841086d 0xd2c2b985df0c01) (w 0x12e424b434b800e 0x247e0af81348c03 0x1382311c8f30c45 0x9a428348f3847a)))) (q (q (q (w 0x11d623a88f29243 0x4b2479c3b10e55 0xdf2096c06902be 0x249621d892390fa) (w 0x1b02493c1570d05 0x11c021492982a2 0x6ac23e846e9257 0x24be1c5843a925b)) (q (w 0xfc439d82fb0d81 0x52436e493187de 0x17e62fc832c9267 0x155249ac0c10d45) (w 0xe1421c4937906e 0x139e27385429273 0xb1249dc3f50d81 0x180c26f493d85ca))) (q (q (w 0x25061c7893f8f86 0x138a4a1c2b50a91 0x6ac2374945871e 0x10e24a4c47f128f) (w 0x25361ef894b9082 0x1c9436e80db0292 0x253e2b28913061e 0x25461bb8373087d)) (q (w 0x253a4a9c3ab066a 0x141a4aac729071e 0x98c28342918522 0xeac19a49578a36) (w 0x17ce2f9832c92b3 0x256e26f85690a9d 0x25524aec5390a6a 0xcd425c873b07de))))))) (q (q (q (q (q (q (w 0xeac39a84d70e62 0x1cc44a9495591e6 0x150a4a9c9550e5a 0x12d44ac495588f6) (w 0x15624a9c73112a6 0xc1c473495f8a2e 0x7441a0849a91cf 0xb2606d82c892c3)) (q (w 0x223a4b1c88f0aa5 0x223a4b2c43f0836 0x25941b8844102ba 0x259e06d83e092cb) (w 0x3a2fbc5f70659 0x1b7436080e101be 0x4e40a481511042 0x21f421c46f98df2))) (q (q (w 0x25a602c887d86fe 0x18524b5c8310875 0xc2c36e46158c4a 0x1f34307496d8e4a) (w 0x33c068896c8f9b 0x125c020835892db 0x156439d496f8932 0x15624b8c3e907de)) (q (w 0xdac21f4973882a 0x23142a9497586da 0x25e623d84e892ef 0x158c09880370269) (w 0x19e4336896292f7 0x1b0406783df0c1e 0x164094460f8e76 0x16444281288cf3)))) (q (q (q (w 0x25f602c868292c7 0x2ca0e0c1c1003d 0x60413740b3813e 0x14a622f852884df) (w 0x1132295c45f0a55 0x5fc0f7444d8306 0x7ce0bf81f283df 0x149a0f8c17f03e1)) (q (w 0x117c406452788be 0x14b622f852c901b 0x120a265c45d0995 0x1174267448388b6) (w 0x131e22e84c6899f 0x240a264c45d0991 0xf2442a490388be 0x11de229847690ab))) (q (q (w 0x76a1a6c3210699 0x114c23c41db82ee 0x145622b851488f3 0x12c212ec17904b9) (w 0x115425644b188aa 0x7660bb81d8895b 0x11220d2c1750349 0x144142444982f6)) (q (w 0xa160bc85cc80a3 0x24122e6c71d1125 0xc841a54893882e 0x226e0c1889a8697) (w 0x1a2d7c1910b5d 0x15cc00345718ae2 0x15ae2b580068ae7 0x1a2b6c56d000d))))) (q (q (q (q (w 0x161c04d40078ade 0x15be2d2818c8137 0x6322c3c5a70319 0x16ac0c645a58b52) (w 0x6362d6818c8b4f 0xcb22d4c5f10659 0x197c298432d8bea 0x16b632d85308b57)) (q (w 0x14c22f8c6610a61 0x196429845f58cc6 0x164e33885928a63 0x160204dc6670135) (w 0x18942ca45818c9a 0x16162f685848b2b 0x15fa2cbc5ed0b2d 0x19a42c4457f8cd2))) (q (q (w 0x16c633485b08b13 0x14c22dcc6690b71 0x19ac31445318cd2 0x16ee33585ba8bdb) (w 0x15aa2fec66b0bf9 0x19ac2c3456b8cd6 0x16a633585a88b0f 0x16922b6c65d0ad9)) (q (w 0x19742f945a58cba 0x1e32280068be7 0xcb22d3c6450b4d 0x186c2c8432d8c8a) (w 0x17fe30d85fe8b23 0x17da2b8c61b0ae1 0x177c2db45f78c36 0x17062ef85c08b6f)))) (q (q (q (w 0x15ca2eec5df0bb9 0x5f400745738bbe 0x64e0c9800e82fb 0x3a0c1c183001d) (w 0x604007417f82fe 0x6460c8800e8303 0x3a2efc6ff001d 0x1c6c007461b8db6)) (q (w 0x18a638b800e8c4b 0x3a322c6bf001d 0x1c4c007464d8e3e 0x3e340800e8cb3) (w 0x682005c00b0341 0xc8c224400d801a 0x116422641a188a2 0x11361e389028893))) (q (q (w 0x226a32dc45f10a9 0xebc1ac465d807a 0x21dc4ba8041066a 0x254c22584970e62) (w 0x29c0c0435989ae 0x197e43f8604875f 0x602330c0d11279 0xb7c18d46638016)) (q (w 0x19a61bb84ee8ccf 0xc12335c03d03e1 0x81c0f84305840e 0x294338c2d705a2) (w 0x1f5418e46818012 0xc742bb84e28d7f 0x1bfe18786dc8db7 0xa72389c6110251)))))) (q (q (q (q (q (w 0xf1c28347178346 0x1c7e44181288e37 0x8fc27148558706 0x159244dc64710ef) (w 0x844459490389a6 0xf8a482c4e909e2 0x84c265493d8c22 0x25624c0c55d12ff)) (q (w 0xbb42ba49838e62 0x155442483e0930b 0x261e17283f501a2 0x15524c4c51912a9) (w 0x15dc18e498b9046 0x25f41bf498d85c2 0x24324bec3850742 0x2264271498f87ea))) (q (q (w 0x1a0c3e086730726 0x152c4b281630aaa 0x57449d896591d2 0xbbc2aa493b91d2) (w 0x1b74486883f0cda 0x1b041f484a112ca 0x1afc30b49658836 0x8bc4b683e1111e)) (q (w 0x1cd426984ef0aca 0x106c1b886c112ca 0xd0c2a583e906ee 0x226a35fc8e90272) (w 0x1b7402c837f10f6 0x1a0c39a84a11276 0x10fc1c2839d0736 0x243235fc3430d7e)))) (q (q (q (w 0x1b0444783f50afa 0x1afc4c1457d8a96 0xc7235fc3590e66 0x1afc394488f926e) (w 0xbbc1c986da8d7f 0x4e40b186830f82 0x24ee2b485509137 0x4a22bec57d0db9)) (q (w 0xc72411c5551046 0x3444a496d845e 0x1c7c1bf49918016 0xdf24c9c0590e3f) (w 0xc744cac5e110f6 0xb6447481390f82 0x157c39a87290686 0xe141ce83730736))) (q (q (w 0x1cec20c83590e66 0x1c7a1acc9830d7e 0x10fa4cbc0590726 0x1afc39d841906b2) (w 0x9ac14c43599306 0x266623d84cc8d7f 0x223a3f6c2570fd9 0x13a4278849f045e)) (q (w 0x18e4245488f88f6 0xd661ac88f29337 0x574360889b0e51 0x267642483de9137) (w 0x1cdc4cfc52f0e71 0x266c30249a186b2 0x12841a189069337 0x269639888da9347))))) (q (q (q (q (w 0x154a4d3c49f09dd 0x267617280d1133a 0xc6a4d4c6070705 0xdf24d5c1270f96) (w 0x15f24d6c4df0c06 0xc1c392457d82c6 0x26c610584ce935f 0xaac49a49b3893a)) (q (w 0x12cc4b749358542 0x26de1878902936b 0x1a0c4be88830cf1 0x58409a48838742) (w 0x26761fa899c92fb 0x26e607b80f31129 0x137a4ddc66f0aa1 0x269422049bd8942))) (q (q (w 0x270626b8564937f 0x13e430b857b0cc1 0xc1c392860f07be 0x1b0436e83f5019e) (w 0x26fc1d3889302c6 0x269421f83590e6e 0x183e2a58731066a 0x268430783c712a9)) (q (w 0x1cac4e08731066a 0x12ec14489908c1f 0x23dc2a385590aba 0x1cea4e1c7310a42) (w 0x26844d289c30c1e 0x15f2307c731066a 0x1cd41d388930942 0xcd44d2843f0e52)))) (q (q (q (w 0x26fc481857d8e62 0x220c06d89ae938b 0x15f44e2830f0dba 0x1ca41a189bf0272) (w 0x25fa2bec9a5087e 0x14842ac855d09ce 0x269421f857d0e76 0x1ccc39883351342)) (q (w 0x1562273c72b0c1e 0xf9a2bec5211302 0x1562307c341018e 0xea427348838a42) (w 0x151a273c731066a 0x269615089818a12 0xfd44d7c0d107bd 0x17ae2f5831e937f))) (q (q (w 0xf7a4e2c25509c9 0x157a4e3c0cf07ea 0xa3429449c9851a 0x25fa4e5c5590abe) (w 0xfa44b8855d12a6 0x25fe39883350a3a 0xf8a4c1c9830e6d 0x1b7406d87e11082)) (q (w 0x1594489830f0e4a 0x203c1d7829e939b 0x24921d7c56312f6 0x27341d786dd0292) (w 0x1cac1a18735071e 0x273643d87c292f7 0xd4c44a49cf8c3a 0x112c26b83b5092e)))))))) (q (q (q (q (q (q (q (w 0x1cdc4bd873312a6 0x125a4bdc7291306 0x249c18e498386da 0x13ac274822f073e) (w 0xbfc0f78498924f 0x157c36084ff1262 0x24c61f483f112e2 0x124424581fb0961)) (q (w 0x249c2b187c493a3 0x12fc4b8855f05b2 0x1fa23e2c3e90542 0xe7c2f48683104a) (w 0x26423f4c4e9124e 0xe143f449278e62 0xbfc493847d09d2 0x25c42af851f05b2))) (q (q (w 0x1b041f484d3097e 0x1fa6398895907e2 0x1b0411781511075 0xdc421082d909de) (w 0x12fc26985590ab6 0x248e49184349323 0x13bc23e820d124d 0x134c491838509d2)) (q (w 0xb7c489872493a7 0x1b0411781511076 0x157c1b8842109de 0x12fc4c8851f13a6) (w 0x1fa44ac84d30686 0x125a4c8c7370e62 0x25c449884ff06a6 0x157c28f89d29263)))) (q (q (q (w 0x125c1a0836d0fde 0xeac19a89310896 0x2644399895309a2 0xf724c8c7370e62) (w 0x26444bd49d38686 0x25ee39d872b0e52 0x25ea4c8c8250869 0x25ee39c872d0a5e)) (q (w 0x275620f84210669 0xa3c2ad49d78abe 0xc7418f82d9126a 0x8bc126824b124e) (w 0xe141c884ef0d06 0x14e44d649358872 0x127c4a987330686 0xd041ee49d9871e))) (q (q (w 0x276e22584d7092e 0x276c4eec9d30e65 0xc3c1d7856493bf 0x187c21c81490dba) (w 0xe3c4ec89df10fe 0x12fc4ac43af8e56 0x26dc36e49e18e62 0x1f5430f89350292)) (q (w 0x134c4ef861710fe 0x1ca41d7873513c2 0x267c39b87390e56 0x14e449f43af8e76) (w 0x127c4a987330686 0x25fc26b8930926b 0x1f54305497f8e6e 0x14f43e1831b13c7))))) (q (q (q (q (w 0xb644bf87330686 0x1cdc39a89350abe 0x24d6217843107d2 0x24c625f84d11261) (w 0xa843e281cd0189 0x147c49382d90636 0x12fc2af82ff12e2 0x26541f886c107d2)) (q (w 0xcd449887330686 0x10c421789350756 0x1a8c4cf8737075e 0x1cb4398897b07ae) (w 0x1cec39587290e72 0x1ccc1a187c2875f 0x266a3e2c9530863 0x17dc31587c30342))) (q (q (w 0x25c612589269263 0xc6a4bdc42f06f9 0x135c4a7497f82aa 0xe3c1f78733129f) (w 0x12842a749958e6a 0x12b632084ac9337 0xebc4ef81391295 0x267c39b83db085a)) (q (w 0x1ce44cf873713b2 0x25ba4ecc735071e 0x12844ca49df89ae 0xe3c39c89d912ba) (w 0x20fc1ee49958e6a 0x153c4f2c66d13b3 0x279c4f0873a93cf 0x127c4a987330686)))) (q (q (q (w 0xed444a49e18e6e 0x112c24b896f06a6 0x8bc18f49e989a6 0xdf41c2843309de) (w 0x185c30987d50c0e 0x10ce1a184d307ba 0x14d44f089e90e66 0x267c39b83db0a7a)) (q (w 0x10c24cac9950e72 0x21ec41f87c513b6 0x1cdc1c784350c3a 0x27a2218c995133e) (w 0x1bfc2b247c592a6 0x276e18781308dff 0xf6c39b87c513b9 0x1b7418786f893bb))) (q (q (w 0x20fc4ee46f98292 0x1cd437c84370c3a 0x10c64cf89950862 0x135c37cc44b092d) (w 0xfbc49a873a932b 0x181431c89d0926b 0x1f14399834312f6 0x18ac0d0893509ba)) (q (w 0xf4c2f985f70c82 0xf6c39c87270e5e 0xfbc1f6899f0e6e 0x1cea315c43107d6) (w 0x10c431583ef0fd2 0x141a3e2c99f0e6e 0xeba3f4c2630a3e 0x193c412843b0272)))))) (q (q (q (q (q (w 0xd0c498847309be 0x1cbc24f89530e66 0x1cdc1ed842d0e4e 0xfbc1f583ed133e) (w 0xe3c39c862b0862 0x1a8a239c7c50e6a 0xc6c3e082ab02ca 0x10ec31387d5063a)) (q (w 0xebc2af813905b2 0xfa41ed842d0e72 0xfc436083ef0e76 0x1f1439a838f08e6) (w 0x15ca1d7c4310c56 0xe041be80290026 0x11ce17e89268863 0x10062f986190801))) (q (q (w 0xf9c1d980ed1129 0xdf4014834c8be7 0x134440b40298702 0x14bc1d887368c33) (w 0xebe1d7872b0e72 0x10da315c5750c69 0xb5a327c31b104e 0xcd23e2c269060e)) (q (w 0xd541f348178972 0x73e00d81ce9263 0x24d616b82f903e1 0x25ba4bdc28d0a59) (w 0x267e22586f906da 0x1a024e8c0eb05a5 0x12ac26f4681814e 0xe6c27344ab8712)))) (q (q (q (w 0x2684396439b887e 0x9a414b43af875e 0x195a4eec3071343 0x8bc45546578aea) (w 0x104420683349157 0x12741bb89b08823 0x14242a249b1892e 0x19bc18d85530542)) (q (w 0x10e4313861f0faa 0x1bfa447c88f070a 0x11ec44746ff89ae 0x27861878564911f) (w 0x4e441049e989ae 0x10e440f85549043 0x9ba40fc3ff05ca 0x27ae14f829d0502))) (q (q (w 0x4dc1d9803b1129 0x1cac18789b907ce 0x134c4cc49ed8dba 0xe141c787351333) (w 0x104436049ef8e62 0x16f41a381d9103e 0x13dc2d28909091a 0x15540dc81fd0a1e)) (q (w 0x128426f84e30a9e 0x18dc37b872f0e62 0x19bc31088990c3a 0x6e61f484390c3e) (w 0x1cd40dc83e51041 0xebc4f7830f1206 0xd1e39d87330dba 0xd1a2dec2a1063d))))) (q (q (q (q (w 0x1cc437f89ed0816 0xd1e395872d0e6e 0x207e09b80530701 0x158c23782950a91) (w 0x70c4b883a4852b 0x7ba410c4eb09d2 0x125c24e84bd007a 0xcd41a783e708c2)) (q (w 0x158c39883a911ba 0x12f639583af060e 0x12741d9803d1129 0x1cc419a834f07ce) (w 0xd3c19a497189ae 0x12f44e049ed8e62 0x16f63ea85bc897b 0x23724f8c4d10ac9))) (q (q (w 0x11ec4aa89f38792 0x27de1d7873113eb 0xb842a989a50635 0x19bc4e083070e4a) (w 0x10e4313861f0faa 0xfa439d8149134b 0xebc4fb8735071e 0x27de1a384bd0e5a)) (q (w 0x152410681c3124d 0x11ec2af84eb0a46 0x27e626b84b30fde 0x12ec44fc89f0abd) (w 0x3fc40b865c93f7 0x25c42f983070766 0x270c4f689c107ce 0x135c1d781250e62)))) (q (q (q (w 0x3fe4fb872b068e 0x27dc07f87310815 0xea446e40ff8e56 0x250240bc47b0cbb) (w 0x17cc46e834108e2 0xc6a4b8c7310752 0x25c436049c385c2 0x1cec1c7843907fe)) (q (w 0x11c432e4971875e 0x25c4310889909be 0x205c39a838f0292 0x225232ec3af0e62) (w 0x17ce2f983510766 0x205c39a84a10cb9 0x19761d7873b0e62 0x1cca4b8c2e10639))) (q (q (w 0xd1c396872b0cba 0xa54481465d81fe 0x96c45d49ed88f6 0xb14139806313ef) (w 0x168c2bd831b0252 0x9644fb49fd8faa 0xe04243806309fa 0x194c252838f0f86)) (q (w 0x8f406689fd0c16 0xb6449382f90e4a 0x15642af85090a46 0x137c272849f094a) (w 0xebc37b87270e5e 0x121e360872d071e 0xb1415082570535 0x15ec23382df0636))))))) (q (q (q (q (q (q (w 0x3f432887250faa 0xd441f38487018e 0x1b041d988950042 0x11c423f83350be6) (w 0x1cb40a483a90e62 0xbe41374487875e 0x13141d9855f053e 0xad4493846d066a)) (q (w 0x15242a185650516 0x27b439a8487052a 0xd1c39b87310752 0xebc07f84490e66) (w 0x1512243c72b0cba 0x1cd2252c5230562 0x27bc40b81490372 0x1ccc39b83af0e62))) (q (q (w 0x3fc243840b0e76 0xd1c396872b0e62 0x6e61a7860081ff 0xd1e25d82f90abd) (w 0x168c33c889b0db9 0x11c406384df0ca2 0xdac46e868307ce 0x1cc4273832f073a)) (q (w 0x10fc1c284410272 0x12f439984a1075e 0x1cac1cd87350e76 0x1014273448781fe) (w 0x121e07f872b090e 0x31c4dc89630db9 0xe741b5868307ce 0x10fc1c284410272)))) (q (q (q (w 0x3fc3958487080e 0x269207fc0ff09ce 0xb844478735071e 0x27040a483070e4a) (w 0xfbc1d786ff09ae 0x1cb407f84878e76 0x13f6133829e897b 0x22642a7825509bd)) (q (w 0x95630f866f0c42 0x157a2f9c2b10a8d 0x2082300c4bb05fe 0x13a42a4852306e2) (w 0x12cc4fc847b12aa 0x11ca329c4d7075e 0x250a239c55d11ee 0x148c493865d88fe))) (q (q (w 0xfc4360860108e6 0x1cd41c7894f07d2 0xebc39680ff0ca6 0x70c2a44473897a) (w 0x12cc268848109d6 0x194e00d80c4897b 0x139a37bc205049d 0x210c1ef46ff865e)) (q (w 0x1cbe4c684e48e4b 0x25d426b8461092d 0x237440bc4e712a2 0x11cc1d786ff0e62) (w 0x205e40b8472912b 0x249c46b84b9113d 0x135c32e84e7082a 0x225440b85430a46))))) (q (q (q (q (w 0xebc39884730dfe 0x13dc31b890888e7 0x128426f895b0c8e 0x11c423d8735071e) (w 0x1ccc1a18737075e 0x20e240bc0ff07de 0x13c433a8839870a 0x131c108854f09a6)) (q (w 0x134c41044c7893e 0x128412a84389043 0x131c4108735071e 0xadc49386a302aa) (w 0xcbc28485250cba 0x1cc446e85430a92 0x3fc1f78733075e 0x11cc396873b102e))) (q (q (w 0xbf417f892684ab 0xd0c24f8940898f 0x131c2af87350e66 0x11c41f483f10d82) (w 0xf72292c47f08f6 0x1f0c40bc60510fe 0x11ec39a85251043 0x3fc23987330686)) (q (w 0x14961d782550e5a 0x134c274838506f9 0x226e262855e912b 0x19742638927066a) (w 0x1b042a185210a46 0x3fc39883e907e2 0x14941d782550e5a 0x131440b8894913f)))) (q (q (q (w 0xcd4291865d124e 0x205e39885430a42 0xd0c40b88210e69 0x1cb407f84730e66) (w 0x227c29283af04aa 0x10fc1c289ac84ab 0x11ec39a84a112ca 0x1cc446e84e708e2)) (q (w 0x3fc23987330686 0x1cec12a86ff075e 0x21ec32387c68a4b 0x10fc1c2839d06fa) (w 0x11ec39a84e7082a 0x1ccc1a1873108e2 0x149412a80ff08e6 0x1f5c30546ff875e))) (q (q (w 0xe7439a837d0f82 0x10fc1cd8139070a 0xa84273841511d2 0xd0c39886ff0a92) (w 0x95407f84730e66 0x157207fc525075e 0xfa41f886c1098e 0xe6e28d85f284ab)) (q (w 0x23ca239c8b10aa5 0x121e07f872d090e 0x135c4a9899f12bd 0x102c4af44e787b6) (w 0x139c395873112a6 0x121e1d780ff090e 0x1512273c47b0e69 0x10dc28d86270b7a)))))) (q (q (q (q (q (w 0x92c1268155124e 0x1a0c26984f1045e 0xe141c783910e6a 0x14961d780ff1246) (w 0x191a2dec2e1111d 0x128449f45f3939a 0xebc2738343071e 0x279a341c4710e66)) (q (w 0x1b061f783430942 0x13a415d84c3124d 0x14941c286a3120a 0x1ccc1a183af1246) (w 0xaee269873b07de 0xd0c4f3849f0865 0x22ac245443387de 0x146c21982ba8a4b))) (q (q (w 0x1b0439a85490542 0x1cec34185430a12 0xaee1d780ff0e66 0x236a219c4c71251) (w 0x10cc2ae855b06ee 0x1cc41c789cf0872 0x3fc28b88f70686 0x150c39984e7075e)) (q (w 0xebc07f82bb0a2e 0xaec28b88f704aa 0x121c39683af01fe 0xaee412843a84ab) (w 0xb421d7c3710669 0x3fa219c269060e 0x95612a872b0762 0x156a243c38f1379)))) (q (q (q (w 0x182c1c044c78982 0x112c14a89c089cf 0x3fc1ac82548d07 0x9561e3833481ff) (w 0xcd22bec57d0669 0x138a360c40b1106 0x10441f346ff8c46 0x8ec11e85748e5b)) (q (w 0x1cce13982848e63 0x145239ac30f1265 0x145232ac5f70caa 0xefc32a45158cae) (w 0x9fe2aa854f04fe 0x13c232ac47b0d05 0xdb446d46578386 0xcbc25f89ca8d07))) (q (q (w 0x1f1e19784ca8e77 0x10a43ebc62309c9 0x9b416848178732 0x210e42182c69043) (w 0x151a07fc0ff0e51 0xf2419a48838a46 0x1826304863c911f 0x10a244ac713131d)) (q (w 0x10ea37fc3990dfe 0x744246489f8fae 0xd941e0827a9157 0x43c08681b703fe) (w 0x9ee0f482d683ff 0xf061f7882912e1 0x14fa414c44b0939 0x1fac10e447788ee))))) (q (q (q (q (w 0x34c06b85728a7f 0xa94174831a9163 0xc6c13e855291e7 0x8cc2b7427d85d2) (w 0x20544b849058462 0x3642b8492385c2 0x105c19a492781aa 0x24ce21f89298836)) (q (w 0x12c249fc30b1205 0xa8c18d436386c6 0xe7c44344b185b6 0x8cc0c648878ac6) (w 0xa0c16b49418462 0x21041ee428385a6 0x22c0e2801e9083 0x27409141c5810e))) (q (q (w 0x73448c409d823e 0x8442af4919811e 0x112c4d9494f841a 0x146c28346f98df2) (w 0x6a4112426584ca 0xb4c05182ce92a7 0x2596067812892b7 0x233a4bac3090ac9)) (q (w 0x231617288a1118a 0x87a4c6c9f30a85 0x7543f845cb8b96 0x82c45947f191a2) (w 0x26961b583a49167 0xeba4d6c8150639 0x22ea1d7c3e7078a 0x6b414e48bb83ee)))) (q (q (q (w 0x26e60aa86aa9367 0x279e16f814f0639 0x1092460c0f71181 0x27be2ae855b06ee) (w 0x11c4284893b09c1 0x4da49dc5490a8e 0x225c3d149f3861e 0x16e62dc856e912f)) (q (w 0x133a3f5c7eb0435 0x8d44b849f78426 0x39420983e693f3 0x24d649a82d093fb) (w 0x24824ffc47b08dd 0xdbc24e4a018a2e 0x8dc42e436f8932 0x16c032867e90bb))) (q (q (w 0x1b8c02b86889407 0xe4c2724a059406 0x1bbc06686d0940f 0x12dc24c4a098e96) (w 0x8dc3254a0b89a2 0x28361c7837e8c97 0xb4a507c23709c1 0x27de1b7849913ee)) (q (w 0x28463cf800b0c49 0x284e3a3800b0df9 0x284a32fc65f06fd 0xf141dc4a13801a) (w 0x2c30d43e587ca 0x180c1bf4a158dd6 0x1bac0068a148c07 0x141c38d880c942b))))))))) (q (q (q (q (q (q (q (q (w 0x285e26a8224901b 0x21f61c8834310f9 0x89250cc44b08dd 0x14a250dc1c3037e) (w 0x28c14f48cb9196 0x149e4658526943b 0x232e1c883990edd 0x287e1f783f10dad)) (q (w 0x1d0c07a80f10e15 0x1d0c1f886c29443 0x289643d837e9447 0x682513c4b309d5) (w 0xdf2514c5750c5a 0xd0c1bf4a2b8686 0x28be06f8130945b 0x3a518c0f10261))) (q (q (w 0x184a519c06d00de 0x21b24d4c3dd1352 0x1cc09b4a3580d2 0x1b241ff8784946f) (w 0x23a42154a1f943e 0x145c2ad4a398882 0x28f61bb84ca9477 0x157244eca1f1139)) (q (w 0xcd250fc55b147a 0x90c50a4a3d873a 0x102c2124a3f848e 0xf244ea8371082a) (w 0x290e07683e69483 0xcbc1d24a4586aa 0x29261c78438948f 0x286c115803903e5)))) (q (q (q (w 0x286e0e181bf032a 0x292e125824d1429 0x272625989c90fdd 0x29062ad8a410abd) (w 0x5441f880d11299 0x134c2754a4d8dce 0x14bc3798a4f88f6 0x293652686e494a3)) (q (w 0xe1428e83b111f6 0x102c526451d8dd6 0x1bc428e855912e6 0x83436f86bd14a2) (w 0xe1452082f905fe 0x1c9228ec4c10dd6 0x134c277472581a2 0x25ce28e84c1041a))) (q (q (w 0x1bb43718a0510f9 0x19fc36e849b029e 0x13bc5258243040a 0x1b9435e84d306da) (w 0x102c4ea83350dce 0x157c1f483c9082a 0x1bac28e89730ab6 0x250a1e4c4c10336)) (q (w 0x134c278451d8902 0x250e47d843e90fb 0x147450a852312a9 0x29361a186e492e7) (w 0x1572528c34307c1 0x112c1484a5385fa 0x6940c5825c8523 0x2642b885b50b9e))))) (q (q (q (q (w 0x87416182c7002a 0x17843ef85d30436 0xb1a0c5c1d50632 0x1f7c2e9821d004a) (w 0xc640c585e1004b 0x754012418b83aa 0x29560ea848c804b 0x11ba52bc3ef0dc9)) (q (w 0xed430d4a5988fe 0x256252ec04114b7 0x135c3758a5d06de 0x5444274a5d8896) (w 0x2274172838f046e 0x4844a886bd0dce 0x98c283828d051e 0x1bbc37a83770dba))) (q (q (w 0x224501885c909f 0x11bc23881c7039a 0x1bbc4278a150356 0xcd425a83730972) (w 0xd436e86df0756 0x231c0f5803d03da 0x82c24f86e30dd6 0x297424e81d1132a)) (q (w 0xec452d844b09ae 0x21761f4855e909f 0x158252dc03f0211 0x1a7252ec9d505fe) (w 0x28744ed4a5f87ae 0x23a44478440943b 0x140c053826e911f 0xcbc1d3426f850e)))) (q (q (q (w 0x2374281c43f050f 0xd0c3d748dd931a 0x298e01c822494c3 0x8aa532c4d90ac9) (w 0x25843764a6394c6 0xe44401821d06fe 0x1b7433f86e3140a 0x200e42786f08dbb)) (q (w 0x3c443649618a5e 0x692533c9f301ea 0x18c42d885a9000a 0x114c0da84790c5e) (w 0xc1c18786de800b 0x19fc0ab86e68c5f 0x23242714805900a 0x29a620484409193))) (q (q (w 0x20aa535c38f0875 0xf92536c2df02a2 0xc3439a43e5814a 0x25e626989788e6b) (w 0x1afa518c30b1461 0x3433146bf861e 0x289e2688a268cc7 0x28d227ec30709f9)) (q (w 0x116c4474a35861e 0x29760ce8a5c911f 0x2452533c30b14cd 0x135c37c49158ac6) (w 0x267e26b899e8df3 0x284a537c20b0995 0x14b42834a138e8e 0xc34444452d8e36)))))) (q (q (q (q (q (w 0x209421b488989b6 0x1dd41c8869894e3 0x298c10581f294e7 0xd0c4c341f3844a) (w 0x29de22e896e94eb 0x29e622d845d09d5 0xa7a53dc0df13b5 0x120c2374a7d84d6)) (q (w 0xf141d3843e8907 0x1040f74a7f865e 0x1ea0f7c499092e 0x18ac23c405580aa) (w 0x2a0623585068c57 0x2a0e34683930ecd 0x133a542c06d100d 0x1932267c49906de))) (q (q (w 0x2a1e3d1800b001a 0x1242544c34307c5 0x21242a94a8b8686 0x9a44064a8d938e) (w 0x2a46260855e951f 0x131a4d0c1ab1341 0x1ea263c4c10a4e 0x340c145838b06)) (q (w 0x198a549c4590016 0x340be425f84be 0xf1c2954a958016 0x1a541c987708a57) (w 0x169e2d385da952f 0x32606580c90ae5 0x2342065c0b70ae5 0x97a2b4c8cf0ad2)))) (q (q (q (w 0x176e16b82d305ee 0xb3a54cc4d70935 0x39c1664a9b84d2 0x2a7639885f8859b) (w 0x281a293c5270ab5 0x1f1c294455b88e2 0x97a293ca1f0a4e 0x1f1e14c829d0356)) (q (w 0x1bc4427c84f0dd9 0xac415a8a92953f 0x2a8e17a82d09543 0x1ac4005800d0d41) (w 0x23fe47f855c954b 0x1e5c006800b0cb1 0x256e0ee895a954f 0x1c0a554c00d02fd))) (q (q (w 0x2aae3b5800d0016 0x1ff4556c0cd0d91 0x145c2a24aaf8252 0x1d9c1a187768a8b) (w 0x2ab606d8aac9563 0x1dc2559c1d10449 0x343854ab580b6 0x36c35e4ab78016)) (q (w 0x1fdc3fe4ab981a2 0x2c0074abb843a 0x2ade3c48ab6957b 0xdfa508c00d1421) (w 0x2aea55fc21d1066 0x7540a38ac180ae 0x2b0e269846e828f 0xc72562c0650705))))) (q (q (q (q (w 0x6d423c4ac7846e 0x2b2e03287669593 0x2242566c0651031 0x1522567c23500ae) (w 0x150a447c547111e 0x202a568c45f08b6 0x70c1284937926e 0xbbc1fa8a8c95a7)) (q (w 0x23660cd88d8951b 0xa7a421c84307c1 0xa940c5470f8e1e 0x47a56ac52f05b6) (w 0x15c0944ad787d2 0x7545604ad981b6 0x2b6e1fb85f69583 0x17e24c2c2e91309))) (q (q (w 0x24ba56ec3fb07ee 0xfec56d492f87a6 0x142c2898a2895b7 0x87400a81a48a17) (w 0xcec21d40158436 0xd2226fc39709be 0xfbc1fd83f7071e 0x209446788d109be)) (q (w 0x179c2f4866f1132 0xd26250831d0bc6 0x28a62b785b10029 0x12ba56fc06d0265) (w 0xfbc21c44af86ce 0x2b8e2b98adc95c3 0x23924ddc9bb0bc5 0x14f45384ae581c2)))) (q (q (q (w 0x11ce2a984730cea 0x11cc29b85350c9d 0xb1c307849088e7 0x159a29ac5d30c6e) (w 0x6a452c460f81ae 0x12b62d284ac8c9f 0x28f252cc3a109e1 0x2b9e2228441082e)) (q (w 0x23ea574c23f140d 0x21fc1ef4aeb9312 0x2bbe1cc8ae095db 0x216a578ca3d0889) (w 0xcdc2f74af38622 0x8c1e180930026 0x10dc21c855306ca 0x43c0868129024e))) (q (q (w 0x16542bc88250cda 0xffc16285d70ba6 0x289a011c2e5019a 0x127c42e436588fa) (w 0x226441284e30872 0x2a721e1c5e70bd2 0x18444864595872a 0x151254ec6790bdf)) (q (w 0xfc44d7454588fe 0x2bde06682c495eb 0x157257cc3f114d9 0x19445f455d8a2e) (w 0x2bf60d08a5495f7 0x10d2307c0d30c1d 0x12fc19a443587a6 0x29c6538863c95ff))))))) (q (q (q (q (q (q (w 0x15c2580c22f043d 0x11e2581c06100ba 0x80c27184e10672 0x13442774b0583fa) (w 0xe842214b078966 0x10542204b0982c6 0x2c363fb821c9617 0x2c3e1f780db15d9)) (q (w 0x216a588c80d0531 0x2b6c4a04b13861a 0xcb619685aa962b 0xf662d4860d07b1) (w 0x12840128349091d 0xc742f0863703aa 0xcd2012c2e1046e 0xcd21a4c4ef0986))) (q (q (w 0xd261a4839f873e 0x1cca2d5c1d50585 0x26616382c30132 0x26ca306c04d0115) (w 0x72c4a34733861a 0x26ce22587e8928f 0x2c5e44c838f09c9 0x138258cc343157d)) (q (w 0x148c50f4b1b8a76 0x2c7603287fc943f 0x110258fc1a70539 0x23ec2224b2182d6) (w 0x17541634b23882e 0x8722eac1d51002 0x2742592c23500b6 0xc1416b49d183ce)))) (q (q (q (w 0x163406e430585a2 0x2bb42cd456d8ada 0x2c9e3e581288b1b 0x4822d3c5a705e1) (w 0xfbc2a94b29806a 0x2cb617786c69657 0x2cbe109820d149d 0x232c344838f0d25)) (q (w 0x2cc603089269197 0x4aa58cc05b1631 0x69c1154b3380ca 0x14bc35b4245848a) (w 0x2c5544b358d72 0x148c15c85469553 0x3400581008573 0x2ce626084ee966f))) (q (q (w 0x275419a84bf0abd 0x2e42b5858a9677 0x1f6e3ed82208b17 0x22fa508c79f1421) (w 0x251259ec23500b6 0x5f414b4945846e 0x25143118a48967f 0xe3c3eb8a488c47)) (q (w 0x246e1a1891a9683 0x2d0e34c83ef0d15 0x1ed252bca570de9 0x1dfa5a2c6d105de) (w 0x1fca5a3c6d1019e 0x2d2e5248b49904e 0x17e25a6c5ef12c9 0x10e25a7c3fd07f2))))) (q (q (q (q (w 0x11ec2a44b5187d2 0x2d562d1896496a7 0x2a421e4c3c912e5 0x344363497385fe) (w 0x6ac14e4a918eca 0x2d66150829c96af 0xb0410e4b5b8346 0x2d6c18f4b5d863a)) (q (w 0x8641634b5b843e 0x17a42eb831d0433 0x159c0dd856e96bf 0x1836125860c8377) (w 0x47a5b0c65d0015 0x1fcc5a24b63809a 0x97c5514b658636 0x3ec3814aa38016))) (q (q (w 0x14bc34b4b6781fa 0x2af25b5c69516d3 0x13c08d4abd801a 0x2dbe290854696db) (w 0x296a5b1c2ff16c5 0x46a04ec37b013a 0x2b02206c40d015e 0x60459f4a5b846a)) (q (w 0x230e46187ac9583 0x194a59fc52f0ee1 0x5d411046538566 0x2b40604b7182ee) (w 0x2dd61a181da96e7 0x1e425bbc2711281 0x27408f4b798a5e 0x5440ab867c813b)))) (q (q (q (w 0x10d61c5843496f7 0x1dba520c4b31481 0x1eca5bec76d0942 0x343224b7f9492) (w 0x3840964b818016 0x2c0068628825b 0x1c143aa87e69707 0x1d743f34b858ef2)) (q (w 0x1df23f3c7150f32 0x188a5c3c7af07de 0xb225c4c3e9093e 0x162443042c983aa) (w 0x2e2e1f8890c8b13 0x2aa2304c6091211 0x2e3e0e38b8d840a 0x4fc5aacb550c2d))) (q (q (w 0x33c4cb4b8b9716 0x2b6434449978686 0x7543d64b918dc6 0x20d44b24b938e9e) (w 0x3344504b9587e2 0x1d3c3dd86d50de6 0x1cfc400876c972f 0x1d2c0ea87a89733)) (q (w 0x1a643f886929737 0x1bd25cec6850d22 0x263a5cfc7510ffa 0x19436f4b5596aa) (w 0x127c4704ba18e7e 0x55435a48e183a2 0x5240aa869c9747 0x340058706974b)))))) (q (q (q (q (q (w 0x2e0e3cd8b82974f 0x2ea635483d70ee5 0x1d3a5d3c77b174d 0xac44414bab87ae) (w 0x2af63478abc9107 0x1b525d5cbab0d49 0xffc3ba4bad87fe 0xffc3684baf8d8e)) (q (w 0x2eb43dd4bb18f6a 0x1dd40328964975b 0xe3c3e84bb38dae 0x10b421b84391752) (w 0x2ea65be87748fa3 0x53635a814d0da1 0x2ed63ba8b7d0aa9 0x2ede094861114a1))) (q (q (w 0x46408f83cb0161 0x21d633188748797 0x2ee626884b303dd 0x1e125ddc4d71225) (w 0x36c3c24b9f973e 0xdc42114bbd8ea2 0x2f0646286c6977f 0x1a525cbcb970f59)) (q (w 0x1d925e1c7710722 0x1b525c8c73f1722 0x1c743d087bb0046 0x1dfa011c74f0ec2) (w 0x1eba5e2c74b0ffa 0x1eca5e3c75103aa 0x2cfc3b94bc98a5e 0x18741c88a24967f)))) (q (q (q (w 0x2e8406d8764944b 0x2f2e095812700ca 0x14a2511ca230e81 0x33c3a04529878e) (w 0xe644684bcd8d86 0x205e11c8816979f 0x71e0d581c708dd 0x2e02408c8110439)) (q (w 0x233c3bf4b818d9a 0x4c40708ac097a3 0x3dc09946bf8d7e 0x28d409a413380d2) (w 0xa7c235880c9583 0x2f5601b807297a7 0x2125ebc0f313b5 0x2f5409a4bd9803e))) (q (q (w 0x16c3b94bd58262 0x2ad434a4bdb8d2e 0x2f760e6801e956b 0x24b254dc3071535) (w 0x135c414492d89a6 0x2a161888a849053 0x256a40dc4db1035 0xc34122495b8612)) (q (w 0x2b960ad8ae4848b 0x1f1a50ec30f1439 0xc1c2ed47c7860e 0x18ae229862a8bb7) (w 0x142a263c19b098d 0x1154256450b82f6 0x12be22a84ae895b 0x265a567c145159d))))) (q (q (q (q (w 0x61c56a49978276 0x2c160c48b0495ab 0x2b021a4c19d0691 0x115c2854ac1861e) (w 0x142e170893688af 0x2e521a4c24b0691 0x134c2de413f827e 0x24de1058aa88b7b)) (q (w 0x1c2a5cac4a10f15 0x34436b4bdf95ca 0x15c09d896497c3 0x1bc434a87810da6) (w 0x1fc61c987f08277 0x69e0d384d910dd 0x21be0d684db0905 0x26ba011c0230f21))) (q (q (w 0x8e43f84be3907e 0x1fc61728af68473 0x21b245cc8b91479 0x4c409a8037076a) (w 0x2f9e474833497cb 0x6925f4c8b90885 0x161c14285b30006 0x115452a400382f2)) (q (w 0x9d40d8800308a2 0xb24163822103fa 0x171c001c1d51002 0x166c2cf88450c72) (w 0x2ab4372417981b6 0x5e458e41b19572 0x99c14c417980ca 0x9d60ee8aa883fb)))) (q (q (q (w 0x86a228c17f099d 0x55435244cf846e 0x2fae0ad89da94ab 0x1d3248fc06d123d) (w 0x29c4f54bed85c2 0xbe45514bef853e 0x78c5514bf185a6 0x99c0bf4aa397e2)) (q (w 0x2fc618382d305a2 0x2fce07880e30c89 0x1fca3f5c7eb0639 0xaac5a44bf58faa) (w 0x189c29d8bf49693 0x2fd611b843b113e 0x14e429e864b09c9 0xbf4006464b846e))) (q (q (w 0x6c4ea8b63023a 0x3cc4364b638156 0xc3c09a4bf7861e 0x2fee06d891c97f3) (w 0x4c033857f0add 0x8fc11e823b05b6 0xc6c3e987fd1492 0x1f542d1861d063e)) (q (w 0x36c1ef8617107e 0xc7c29d84e480cf 0x5440a486bc8aff 0x2ffe0a486e297fb) (w 0x186a600c2fb17e1 0x2ff40738c038292 0x301e03789f2980b 0x2002604c30d14c9)))))))) (q (q (q (q (q (q (q (w 0xb842394c0b846a 0x1592607c3ef181b 0x22b2608c30d09aa 0x302c33d4c13861e) (w 0x91c4a94c0b8d66 0x2c524a9c4d5061a 0xc3407f4b1591e6 0x2fde07b8bf6982b)) (q (w 0x305e0ab81550cf5 0x2fce07a815117e5 0x30165fe80eb1809 0x108a60cc1510c89) (w 0x5243754c1b878a 0xc6c3f682c4983b 0x16aa3f6c5e90bae 0x70c13a4c1f84ae))) (q (q (w 0xf9a13ac22b045a 0x99c49a4c2186a2 0x308e187886c926b 0x13a2612c0a313e5) (w 0x3082613c45b08ba 0x3f41f34c2181ee 0x2cc14d4c2986a2 0x1fcc11b85c28167)) (q (w 0x9a407a88688b87 0x1cfa434c30f14ce 0x30ae37186c70fe2 0x2f525abc94716ad) (w 0x2aca616c30f1582 0x8fc2f54ab3845e 0x1a0e34189b0985f 0x1d3c3d9805b0471)))) (q (q (q (w 0x1eec3d686970e72 0x53c33d42398ee6 0x1df446287408e73 0xf961f28130918b) (w 0x26c60a581530cf9 0x114239cc7390d35 0x8fc2b444518322 0x11460c184509863)) (q (w 0x233a498c0f71261 0x1d2c3a88c3385de 0x110261ac6c30e92 0xbbc6184c379252) (w 0x30ee3cd83349873 0x1ce2050c0a10161 0x2f1c58c40b19362 0x1ebc34c87750f0a))) (q (q (w 0x1dd452887848e73 0x2f843c249b18f5e 0x2f861b683569633 0x2afa5e8cbd10ef9) (w 0x2f4261ec34303aa 0x19bc43f89b107be 0x31060f984ee987f 0x1f243be8b1d0ed9)) (q (w 0xc7449185e103aa 0x1bbc2508a749887 0x1b9437186ed0d7a 0x51409e867c94eb) (w 0x311e06d83de988b 0x309c49446118c22 0x294221ec43d1893 0x36c1a180590cbe))))) (q (q (q (q (w 0x1dac37587970d1e 0xe1447d83a10ef6 0x105c1f48c490cbf 0x8fc155850a9893) (w 0x1dbc34487730d52 0x180c4684c4b96fa 0x2efa626c3930c07 0x55c21c4c4f948e)) (q (w 0x51c3444c518f26 0x1d9c371876d0eca 0x2ffe5ff8766828f 0x1a22629c1490f15) (w 0x30c262ac76702ae 0x1e2c34682e11506 0x233c3494c318f1a 0xa1262bc2e102ae))) (q (q (w 0x8ec1398285812e 0xc6c3e982c5036e 0x1f542d1857b12e2 0x36c1708bb50cee) (w 0x1b8c3b4876f0eca 0x259c42488ce98b3 0x1e2c55886e705c2 0x1fb262dc78d0eee)) (q (w 0x5243724c5d8c2a 0x318662986ec98bf 0x210a631c83f14a1 0x1b22632c3431572) (w 0x1a6a633c6e5027a 0xb944214c698282 0x31ae1a182e581a2 0x1874636c83f13a5)))) (q (q (q (w 0xb845e84c6f886e 0x26464c8867498e3 0x31ce3bf8c71071e 0x31663ba8bff18b1) (w 0x20fc6378c470dd9 0x233a63ac4370c3a 0x524377838f1322 0x31cc63a8c6105c2)) (q (w 0x16c55f442d885a 0x4b406f86fc9323 0x29540ab86850262 0x21244c746fd8272) (w 0x1d443a486c3186a 0x262447d8998986b 0xddc1e2842a98eb 0x2cf433e4c77933e))) (q (q (w 0xb841a181d505ca 0x1354188856485cb 0x26bc3e689f898f3 0xb9617286cf0d22) (w 0x1a2c0ea82e11679 0x2b4463a49f98efa 0x270c5f185e098eb 0x31ee60a87ec97c7)) (q (w 0x2d4c3b985371519 0x1b1c09e8be30542 0x2f8e3ba87650dc6 0x2c7263ec1d518c9) (w 0x1bb4367813d0b1a 0x16361708ab918fa 0x163463fcc1101fd 0x32064db83e917c6)))))) (q (q (q (q (q (w 0x1944508847155d 0x4f463f88a1955a 0x3204372877d0d92 0x32061f489b717c6) (w 0x9242668467044d 0x14c34c84d50742 0x1ff433c81d101fe 0x222c09e8c6518fa)) (q (w 0x168c36b86f50f4e 0xfa43d78a510c2e 0x2f8c64087851632 0x89e63b89b707d2) (w 0x36c0ea88ef1245 0x1dd43b286e30eda 0x36c33f48ef81fe 0xd0c1708843167a))) (q (q (w 0x8d4621492383aa 0x1bb434880db05c2 0x2aea491c9f91246 0x1bd45e38699046a) (w 0x281447789230f0a 0x111407f813902d2 0xfa4624865f09aa 0x29da32fc417057e)) (q (w 0x197c268892908b2 0x89e113841b136e 0xe4402d8a250871 0x146e28d89548cbf) (w 0x305c35681530d19 0x4d4070807291df 0x1ce24fcc1590262 0xafc5398699046a)))) (q (q (q (w 0x29cc62886988e73 0x8d40a34a258f26 0x31fc40289230d12 0x51e1f48227136e) (w 0x248e3b384730ee5 0x29ce3738c0f0de5 0x1e2c53bcb0f0b35 0x29cc4918179163a)) (q (w 0x3102539c2e109ea 0x3fc124830d035a 0xfa4613899914e6 0xdc460d4a73857e) (w 0x26dc1138a7317c7 0x2d7c3fe4a73828e 0x311c30b86150b46 0x134c5394b5f81b6))) (q (q (w 0x3fc0ea8afa94e7 0x1e0a57dc22f0492 0x29cc3bb84730b7a 0x16f611383e905c2) (w 0x298c14f826b02fd 0x1cd40d6822514e7 0x89c37382170492 0x25040c54735936e)) (q (w 0x14dc28885130bee 0x129c4aa86f3086a 0x19b42a985550a12 0x1cd407f8c6d0c3a) (w 0x1ba437086d90dda 0x51c27a83e90dce 0x89c4db85bd17fe 0x2f8c277443585c2))))) (q (q (q (q (w 0x3fc2aa8249093e 0x210c41f81d50cda 0x314c06d834314a2 0x2ffc0a3843507d2) (w 0xb8411389b70b7a 0x317c3bb414789a6 0x89c2de8147086b 0xddc60d4147936e)) (q (w 0x2bb42f144a7933e 0x17843e48b1c8a23 0x20d433c45bd81fe 0xdc433447358722) (w 0x89c25381468cd3 0x6b4531886c828f 0x1e2c62e8a5095db 0x19407f4be381b6))) (q (q (w 0x26644c48bbe982f 0x92418688789333 0x2c7402980ff09aa 0x26c430b85a3173e) (w 0x52439a8699057e 0x1dd437a878501b6 0x89c25383e90f26 0x2ed20a3c147136e)) (q (w 0xc3c5f2422785c2 0x5840b18c4a90f3 0x3fa5cfc6e310f2 0x21e40ae885b05ca) (w 0x21e2172c3e9061e 0x2e7c1728bbf8272 0x21e2172c3e9028e 0x268a172c2e502c6)))) (q (q (q (w 0xb9437786ed05c2 0xb960a383e9173e 0x19b45cfc83f188d 0x3fa5f2c3e9044e) (w 0x16362c68c439626 0x11644944c4987d2 0x154c12b85090a0e 0x20fc2bd866d058a)) (q (w 0xb846248c470c2e 0x2f9406d812507d2 0x17ea172c14705ca 0x4e40b1897110b6) (w 0xa6a5f2c30f10f2 0x95c07f82a1035a 0xb14462813d1202 0xb8415f8aad0d92))) (q (q (w 0x15ec5f286e51252 0x1dfc63886770faa 0x51c1f482e50ef6 0x31645df892285cb) (w 0x30c2462c2e109ea 0x4e40ad8239181e 0xc3c15f887910b6 0xe3c4ae423987d2)) (q (w 0x1bb437786f30942 0x11cc30f8b7e90f3 0x10b443c8b0f0292 0xb84462823918b6) (w 0x121a11cc3e9084e 0x31cc33988990a72 0x1dfc63887830efa 0xb9411c87770eca))))))) (q (q (q (q (q (q (w 0x241a11cc14707d2 0x31dc11c42e58682 0x1be424f82e4885b 0x10b420d83e9133e) (w 0xb9617081470472 0x25c43e981b70509 0xb9425342859386 0x116429642e58472)) (q (w 0x50c3e8442d833e 0x50e3b386e30d52 0x1dec40484d70d05 0x51c11c82e50f06) (w 0x106c56883348473 0x2f043b642e5882e 0x2e6c63544878ede 0x1a0e15f87a90da2))) (q (q (w 0x25c41508139111d 0x121c34182370632 0x1b42243c2e10a22 0x34454886cf1346) (w 0xfa463b82e1090e 0x51c57980ff05ca 0x7e414244878472 0x43c61582c704ee)) (q (w 0x168c2cb857b021a 0x89c3638677027a 0x2ae453a82bf0ed2 0x2ae4288858d05c2) (w 0x51c27a83e918ee 0x7e611c82e5090e 0x154c3c58b170ce5 0x24ec28484710942)))) (q (q (q (w 0xc6415085470a92 0xa8449d4227846e 0x2df43b782370a16 0x4e45608c5684ef) (w 0x14242a382a11386 0x31b42f0866d0aa6 0xa161da878d0f52 0x1e2c2a9838f1389)) (q (w 0x179c636866f1132 0x8dc11385e10bc6 0x9dc57980ff050a 0x89e1708af301fe) (w 0x9de5248c3f0c3d 0x1452142c9d90bc1 0x270c4b8827d036e 0xd0c63783bf050a))) (q (q (w 0x27942aa85530952 0x1e6437781490686 0xa164d184f50e2a 0x1bb406d814904ed) (w 0x21ec51542778f52 0xefe467838f0cda 0x316c62c828504ed 0x7e425382e1044e)) (q (w 0x14cc0a384f507d2 0x1d402141f98472 0x233c4248a50844f 0xdc41bc891884ef) (w 0x121e39980fe850b 0x270c4b882a1046e 0x31c433b87d50272 0x1dfc1f48c771472))))) (q (q (q (q (w 0x8e40a383c505ca 0x4b4383423983f2 0x317c4dc83b50622 0x209407f868b1492) (w 0x15a433a8237047e 0x129c1c78c710efa 0xfa411c84270eee 0xb840a3877f0eca)) (q (w 0xc3414f41f983f2 0x95c254c1ad0473 0x2f1c16280ff0a17 0xd0c30b88430af6) (w 0x2c6444587af1362 0x1e1415f83e918ee 0x1e9c49481f90eea 0x252c4b3451183f2))) (q (q (w 0x301c07f45158292 0x1bd4070815b0e72 0xe3c3d783430a2a 0x16363c287930eea) (w 0x18745128069025d 0x212c070858d139a 0xd0c28a86f5076a 0x1e4c253838f0f5e)) (q (w 0x1dd41f48511084e 0x51c0fc87b50f0a 0x7e609e8c68828f 0x3fa288cb950f19) (w 0x274c376451595e6 0x19d653d8ac08b1b 0x1a0e3b2838f0efd 0x1b9a37cc3431211)))) (q (q (q (w 0x1052383c777163a 0x51c15f841d10a2 0x175c30a8af48e73 0x1db416f81d5058e) (w 0x1d9c3b28a910d8e 0xc3c56089f89013 0xf4444415982b2 0x1c0c07f886b180e)) (q (w 0xb7c3f648099012 0x185430e87d10d96 0x27cc06383df107e 0x30b4436817300d2) (w 0x1f461da8af3061e 0x210e06882df1085 0x1e2c3658ab103aa 0x21463258bf49093))) (q (q (w 0x232c53686d50da2 0x30b40af88cd1092 0xed43e88af301fe 0x29b411b85148fa3) (w 0x1b243bb877f071e 0x2efc1da88090fa2 0x1d9457a86c68fa3 0x1ce41f487d09013)) (q (w 0x1dac4ea47d1936e 0x21e64e78a4890d7 0x2d2c15581590d61 0x275461d87890f46) (w 0xed41f48af301fe 0x21ac5df8421083e 0x51c3e889b70e72 0x30445af80fe82b3)))))) (q (q (q (q (q (w 0x1b1c3718bff05be 0x223e4248c7e8fa3 0x118436e87e91495 0x181c274822f163a) (w 0xddc33488570b46 0x109430b861306e2 0x304407f83c507be 0x223c55c84d3057e)) (q (w 0x223c5fe83e90fa2 0xf1421246dd87d2 0x1cd43458afb110e 0x1b940a882df155a) (w 0x1d9436487770efa 0x51c1f489030dba 0x19a36ec1590e72 0x845fd8b5f0a7a))) (q (q (w 0x1dbc16f83b50e06 0x1dcc36386e317fe 0x19e3b387690e02 0xb7c07f830d17c5) (w 0x1cd636586e71092 0x1ecc16f853d0635 0x1f5430e8a490da2 0xf7c48e8617107e)) (q (w 0x1b9a39acab90e6a 0x1f465fe86cb027a 0x19e3e8873500cd 0x29b4412823718f5) (w 0xb7c556838f1492 0x1b243bb86e50efe 0x1b743e880670eca 0x19e0ac873907d2)))) (q (q (q (w 0x1b762698c2713a9 0x1b9c608817901fd 0x2c742c647358f16 0x189c30e85a3107e) (w 0xfa436e83850872 0x13d439a8c1101fe 0x1ce40ac806710d6 0x1e244ea46dd828e)) (q (w 0x1cd460e89d48e6b 0x1ce40a386dd1093 0x275236ec06702b2 0x19c0a386dd0ef6) (w 0x1636623858c8dbb 0x20fc30e8a491875 0x107c39a886b0b1a 0x21241f481470842))) (q (q (w 0x19c0ac8739028e 0xc3457640678dba 0x8bc11b80ff09b6 0x1f5444c83b50afe) (w 0xe3c52486270c42 0x1e0c3bb877f18be 0x56436e80670eca 0x8aa033c3e90e72)) (q (w 0x2ac05f41598492 0x11741bb8958883f 0x1092033c067133e 0xdde4cf83770756) (w 0x1086371838f0ddd 0x27822c6cad10829 0x1b7628b854308c6 0x2c4c14282270321))))) (q (q (q (q (w 0x204c15b837902de 0x27bc1448301041a 0x2f841da83c5084a 0x40c28b85430fca) (w 0x51c033858d0dba 0x19c56889d5057e 0xa444e04227828e 0x19c3f282270a2e)) (q (w 0x7544874067828e 0x20fc486862e828f 0xfa448189010bc2 0x1b0c3a786a50556) (w 0x89e39f87490ea2 0x89c142c4d31225 0x19c2138a390272 0x1a140678a9c844f))) (q (q (w 0x1cfc3a486c30dbe 0x89c0b0816b050a 0x19c1f48a390272 0x268a113c3c5084e) (w 0x1d44361874b05de 0x216a148c73f0e92 0x17bc5d9458d8612 0x1dd436b87af0dea)) (q (w 0x1a740a586bc8bdf 0x2cb43ba41f983f2 0x9a45e982988dbb 0x19c14883071226) (w 0x89e63b83e9044e 0x1d02148c13d0dad 0x1cd61138067050a 0x4e4563858d06b1)))) (q (q (q (w 0x1e1436482ef084e 0xc6c15087328e73 0x1f542138ac706b2 0x1b241778bd10cee) (w 0x21263bf83e90f0a 0x1b9418580f90261 0x1f5439c8849027a 0x1cd43bf8bd10cee)) (q (w 0xbbc033874107d2 0x31dc11387850d92 0x89e26a897481f3 0x1cd62138c7501f1) (w 0x1ce636389650dc5 0x212639f8c350dbd 0x30e242dc58d15e6 0x1b0c3a586850726))) (q (q (w 0x21ae39f87490ea2 0x1a443d4855b0a85 0xf742a983430a12 0x179c41f866f1132) (w 0xbbc18e85e10bc6 0xc2c434886c8ab7 0x58c1da886b111f 0x1b744c5873890d7)) (q (w 0xd0c626473996fa 0x156c36786d10cfa 0x17bc4668a050e72 0x23e41068a9a8ab7) (w 0x40459b8037007a 0x9a41da8305003e 0x5ac32e839b060e 0xd6443588490ab6)))))))))) (q (q (q (q (w 0x2b4403383e910b6 0xf1421581390e6a 0x2b1a00fc42701f2 0xbbc6198359106e) (w 0x1b243be877f0b1a 0xfa400f87850e82 0x4e439a842700ce 0x1bbc5a38894803f)) (q (w 0x7c51c40f98f52 0x7e63b8427078a 0x197a080c4d30879 0x3fc34287430686) (w 0x24fc1acc73f0e92 0x223c3a0439b98f2 0xfa40ad83b50736 0x7c080813900ce))) (q (q (w 0x109e1c889688737 0x1b7c34287430686 0xfa4113873f0e92 0x19a446d442b8272) (w 0x10ac1248a79087b 0x2082215c10109a6 0x19c215455b93a2 0x2662215c39b003e)) (q (w 0xc242ad45ef95a2 0x45c033842b0e82 0x13ba215c01f0222 0x197e37b86691166) (w 0x197c16a804304d9 0xd6461384cd08fa 0x19c1f48c4f00ea 0x45c09c84d317c2)))) (q (q (q (w 0x7c08081150222 0x2dc49340758736 0xc7c5e581291282 0x10dc31387d50b46) (w 0x11cc5d582ab05d2 0x2e843a186a50e9e 0x1bec3a2873d0dbe 0x1d40b28433022b)) (q (w 0x45c09c806707d2 0x7c08085ef0222 0x1d6215839b01fe 0x19c03a84330e81) (w 0x1d600f8111022e 0x44403a84330ea1 0x1d600f8067022e 0x106c19a82270e8d))) (q (q (w 0x29cc50b4101882e 0x92426981ad061a 0x31e436f84270d0a 0xd0c080874307d2) (w 0xc4448f41118e92 0x5240ab86df0d0a 0x1cfc3a1811114aa 0x406033801f0202)) (q (w 0x446184826910b1 0x4443a041018202 0xd62080c10100ce 0xa141f487471252) (w 0x45e080801f00ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,492781045625923436016862688574027442896910),(2,4427691501835755520039),(3,14794586003383372562438),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634576),(10,11143157505202449629224),(15,1135040711592984732),(17,5111781306086415285293226949607455),(18,2535581007247792759327057645002784),(20,100957481266341228285911116),(40,9334975834338937225364),(42,673463562802440916150167601159),(51,133605495619643),(58,76171292838837628738158753),(76,6368958896100940945220405467365416),(77,15532383704339938705427),(78,321263112565330333312722423503567937839244),(80,116560313385109),(88,85772108693537),(89,954864287213650069),(100,123615100178952994481725446),(101,1012654900665982928595003260938),(124,2676407964343780667517497733288232014229774350),(127,1425454),(128,76171292838837628738158767),(129,981886983952629915),(130,116561923948682),(136,16308986031),(138,2765597333843794234973925204210174673977466912),(139,5111768931825728345071586225381408),(150,7010478906672313147531),(153,8080529676185585721483),(157,708174850526816272957429399599),(159,3579078221848289452046),(161,871584749913169869106550898766),(163,32342381650910976294740015),(166,8855139800492855271457),(172,72846562137740641131700366),(188,282282671080404632231871774751),(190,11208376458),(191,11476811914),(192,12013682826),(193,15234908298),(197,2312459633934187398382209150083106),(198,14905419600110310195234),(199,11342594186),(200,11611029642),(201,12147900554),(208,23757471843),(210,161630893957126),(211,8670825501388839444649),(216,981871590654828571),(220,9335124487216131956941),(221,16616688727486171559200521059907477510),(224,11208425609),(226,7674566194176168411276),(227,130857051758761),(231,70124486732194071539032209),(236,10994520702001000833034),(237,10994736881380184383498),(247,71939794188743396533059756),(248,1053937981860438154),(249,589331096188585190322248999078),(252,86871888822305),(254,104466155503763),(255,212523165492200682788326650029407069528578917757329434),(268,94902890714776554564698127),(284,11946811558),(290,1071952929924194446),(297,131953275027600),(298,16443539660),(302,1378164161628233746),(303,1026923531391565992),(306,1121529913046163637),(310,133603213598858),(311,16443195571),(314,4827778043757888041548151833018510),(315,309519165923766794971609792538),(317,8670825501388973662362),(318,14020966716625668972576),(319,517249969341432039186687935647780430217282),(321,855786745685688474),(322,1974459),(323,131955691233424),(328,1134992876326101023),(330,136904768766143),(348,139104932503705),(349,1932097572362125344),(356,94904624852840169098043423),(358,57430913249737598852898963),(370,136904298963101),(386,76169337240741745947541658),(406,36271980896493828345233474),(419,1139539913106481325),(420,1085498366308491409),(421,262466865186225991416331452422),(422,12175328519691929477130),(433,13429788193594314203180),(434,1139543212647907497),(439,1071985919098724522),(443,8966176088895409307804),(463,1085492868750647441),(471,1026941125591122074),(479,309519165923789313520307920956),(480,37782510941179011878223904),(481,794833976715789493584905240608),(484,1139547611096924190),(485,465519862336850895076083253388),(492,297135835857880420980431011864),(498,1089992618610524319),(512,2515266406971510306941989988876316),(513,125359426871515),(517,139103523545307),(518,66196547657538609962229900),(520,125359158419613),(522,139103523578077),(527,720662262310920328),(528,1080950778497736734),(532,12987016787981636993041),(534,1135043461848539314),(536,1012735900393213758853827715090),(537,133603280773274),(538,1008926173902356513),(542,1085498367382626480),(548,16242262243),(550,16645005491),(552,9298240007917838418058),(555,4612231018310374096936),(569,4612231007314788188192),(570,1657391190910009385),(571,7627077364375599745621268613234728),(572,1621361843598065704),(577,9150666055327558205606),(579,1507374),(594,139104932921525),(595,9298253517066715504858),(596,1458351),(597,13577366650333038239821),(598,277331515939561726010775109666),(599,307042076882487431396084695084),(600,1441184319908610073),(606,1139547611097555113),(611,9335169527061702738093),(612,1135039063399415980),(613,1080994218401956012),(615,1360149213027319846),(623,111234162421339913628229664),(627,237499880955918),(638,12550717587),(641,1080987620392738960),(645,1433651),(648,8855491120847081283680),(650,1302574),(653,136905507086517),(654,16712081577),(658,896341435004942173464487870513),(659,626472622208523650349258932396),(660,136355885498548),(661,138554908754100),(662,9298276039463032750258),(664,26106331250),(666,1022604971449958754996294475818),(671,1445681871819456526),(674,1139547611231355049),(685,73449254151116278021202074),(686,1139547611231649980),(691,14351864145614343323654),(692,37783101309053563100954672),(693,14499438098204019736582),(694,1825580289944514897476308764278790),(695,14315123789751604543522),(696,14942159955973048975366),(697,15089733908562725388294),(698,15089887040847405711394),(699,3023169),(700,3514655),(701,3547451),(702,76473745650166571388862668),(703,111232981865750740873904160),(704,3481873),(705,111526358554691710335696904),(706,3547409),(707,14499591230488700059682),(708,10293733599277256081474),(709,19948530510337430280814598),(710,1532079),(712,3318043),(713,3416349),(714,18777373921608059924081185396179214370),(715,3547421),(716,3023135),(720,297135834677144667480610062360),(721,3547423),(722,14647165183078376472610),(723,2515266397298923014271456770277404),(724,14499591248083033849922),(725,11585037196439035723823),(726,26307657842),(727,8781496958632445993133),(728,3186983),(731,3350823),(732,11031603344631304355874),(733,3219755),(734,97022716900882642953830431),(736,3350827),(737,4169216388078565064718),(739,3481903),(741,34155991687194967395319822),(742,74957828291418468139728920),(745,3383611),(746,32340979549718945017839630),(748,1711498158918041660),(749,8412557564211637756058),(750,3350845),(751,9799024707),(757,4169432579003828797472),(758,3219811),(759,623997044398305785206217089242),(760,27112964210),(761,1661890391416889418),(762,27381399666),(763,14942313105852063088706),(764,15052993570294320398402),(765,131953073455153),(766,3219787),(767,3318091),(768,1139539913106366621),(769,309519165923712745178675937294),(771,3481935),(772,12359881541468409315402),(774,72845455256526777952116878),(775,117570471193471488694116358),(776,1292583676697600031),(778,3514715),(780,1139543212648366288),(781,86871217618974),(785,34156139337732942140399648),(786,133050705985650),(788,131951194357872),(789,36271648728982117673140258),(791,12818268190),(795,3383659),(796,3416427),(797,3948044635120968745002),(802,85771705991196),(805,4464621021529240887328),(806,136349240868984),(807,1121527164266995881),(809,92919471218833),(810,136905507086571),(811,8892402627796627038377),(812,128652659474538),(813,136355885326525),(814,2039977),(816,11585118278274758623261),(817,1026919683100868776),(818,3449209),(819,1441184320109936669),(821,1053937981860438171),(823,3416445),(824,70729171052474814881284234),(826,87971601817745),(828,10551893412126692425745),(832,1053946778960117907),(833,1080983763846643793),(848,83572682735640),(863,8965973404917850955933),(864,9335174027361923064012),(877,4169450593402606714912),(878,138548934721597),(892,109412398870107956041179215),(894,57430839336648964676468769),(895,34156139337730741036646417),(897,9799024718),(899,5801323809674264364125649811922976),(901,123155101335648),(903,11585411053482290929690),(905,1562766664964194318),(907,12752191527),(909,133605831123122),(911,24181431311140196295327758),(913,1135006073687965820),(914,1418684466263973917),(918,1026941125120991386),(919,37783101295536165739692064),(920,15089945614031377539106),(921,1507503),(925,9335169527061703000269),(990,8264925050529462878257),(991,13429788191944845393964),(992,95667176218673),(993,1504264404458922058),(994,133603213525146),(995,125356876431532),(996,3383583),(997,2629919),(998,2842945),(999,157783945510944),(1000,123155906789409),(1001,10551947470165694996502),(1002,3547457),(1003,1589832797848731696),(1004,157783677075488),(1005,31572958151211215525087793496098856974),(1006,8264979067335235330075),(1007,3383599),(1008,1585320401054597151),(1009,29319698112917294823981070),(1010,139104933011640),(1011,594245071879327059109264850984),(1012,139104530219189),(1013,2213825487468602114080),(1014,15791268644013885095962),(1015,1139544862318485724),(1016,11585118260681968443421),(1017,1441214006924009504),(1018,8855419025868775497821),(1019,2482463),(1020,1080949679992578107),(1021,96722109052197495193927712),(1022,10551947470165694996494),(1023,10551974509357457203214),(1024,11142315338119512449038),(1025,129203220398110),(1026,123155906691105),(1027,1013414380434497678),(1028,12766128769494193651771),(1029,1441220604195176496),(1030,9298276039463032791218),(1031,1556647),(1032,14508844018487257410519054),(1033,139104596893867),(1034,1445688469694529562),(1035,34155991763778151293124625),(1036,14508844000472858901004302),(1037,15571108015),(1038,2213825479221526577166),(1039,12323280812588690702415),(1041,309517654212945806846964482062),(1042,3514721),(1043,2892097),(1044,133606435012778),(1045,3579082725449863135264),(1046,2213825487468333629454),(1047,227054520492046),(1048,194069171658766),(1049,2744623),(1050,1292586425543950368),(1051,3121473),(1052,1932159145617358880),(1053,3579082729847909646368),(1054,86322065391674),(1055,3383643),(1056,194069977063498),(1057,3394610777814538207261),(1058,3416379),(1059,2580767),(1061,138548264124540),(1062,1071961176731410602),(1063,133601266843678),(1064,4464621025927287398432),(1065,16980418780),(1066,2914918847612801204238),(1067,3547439),(1070,139104060145757),(1071,136901949800601),(1072,14315123807345938333762),(1073,16980418748),(1074,133606032556210),(1075,16309330098),(1076,133603213435019),(1078,12751880330),(1079,1117024664151253160),(1080,9335137999664684073165),(1081,176476985614350),(1082,626472924476817994559859818664),(1083,1657386792527724561),(1084,4169401060405050687520),(1085,3383631),(1086,132506722107568),(1087,3416411),(1088,139104933011688),(1089,16980582581),(1090,157785287942158),(1091,9335137981519990489233),(1092,11745443982),(1093,138548934582331),(1094,1089973374874959933),(1095,133603213435026),(1096,2066251526631850164238),(1097,131956496572573),(1099,15369437304),(1100,3481969),(1101,1139531665762648237),(1102,1135030266030686301),(1103,34155991763778153507848224),(1104,36224627250554478699085940083839459357),(1105,1441182670238515217),(1106,2066251534878657216526),(1107,3481963),(1108,6494024117452704669832),(1109,1630397080600928354),(1110,855771350912155801),(1111,833263249520951440),(1112,123615100291544634567647238),(1114,855786745954214042),(1115,2213875032012842336282),(1116,1026944424125661329),(1117,16616688737389691836617105506075492358),(1118,11142315338119445266446),(1119,2213825487468602064910),(1120,1008926723725811808),(1121,9150639005139001606187),(1123,1071985919098216587),(1124,111230510447942460804562992),(1125,131951059804241),(1126,131951059410991),(1127,14020088508102268911676),(1128,13577366650333239574576),(1129,16711614569),(1130,851282596235452572),(1131,1026944424864284875),(1132,136351858401432),(1134,623997044361407792359927455888),(1135,16710967353),(1136,71635164107590728847581198),(1137,1135044011537268948),(1138,7010483411371519254667),(1139,16308986022),(1140,15101173920),(1141,1094479175606419610),(1142,1950091627960090650),(1143,123155504037921),(1144,8301890604520008982667),(1145,1441220608355901472),(1146,1139539913039519898),(1147,16712106153),(1149,1085492869623087313),(1150,1292566082363932698),(1151,139104597278893),(1152,1441220603993653277),(1153,1974462),(1154,14315123789751940145186),(1155,4612172457770786308156),(1156,13356005721448725102666),(1157,1121528814340014256),(1160,10551803340134145040406),(1161,1949883),(1162,1121531012557824185),(1163,125358017437834),(1164,70427603630808318149271692),(1165,104576695564622343550132250),(1168,134156727894203),(1170,3579064711052628934688),(1172,125359426871453),(1173,61057026490673648194666635),(1174,16175087785),(1175,12987052816778052313120),(1176,1058466873409265803),(1177,125359426764957),(1178,626468389049454891713472651402),(1179,1067478468093370536),(1180,1585381974309830688),(1182,157786026098714),(1184,14905419600110645796898),(1185,1085492869623152852),(1186,13577312604388260962351),(1187,130857051824297),(1188,136905171419305),(1189,1562802403186180128),(1190,3579082731498519134234),(1191,139102986313901),(1192,15906644173),(1193,132502896591017),(1194,16712106225),(1195,136905506963637),(1197,846779546028318867),(1199,1139547611231781084),(1200,129203220455454),(1201,2951834853758357159953),(1202,10551947455322220896270),(1205,3579064711052628590606),(1206,175933739204640),(1207,8781713157805590659276),(1208,1441220604195110944),(1209,1139543211641249949),(1211,1418702609883824188),(1212,136905372827856),(1213,1135043461982617789),(1214,1013414380434563214),(1215,1441205211099496473),(1216,16711614581),(1217,8781713157805590683853),(1218,15089999657227509891106),(1219,4612172457219889520669),(1220,136905507086549),(1222,9298280542513307353309),(1223,104576695564619044209549341),(1224,24181431311148993462222865),(1225,24181431311140196295327761),(1226,133606502392010),(1227,34156102417216046910119953),(1229,14020088509751939129436),(1230,563013731203112989),(1231,1094504467595501786),(1232,1094479175606534313),(1233,37783101309053563839307836),(1234,123159329726608),(1235,1085498366040080493),(1236,414381198799355918),(1237,2213861508018545573910),(1238,2213875027614258954266),(1239,1558296054712459293),(1241,139104530292917),(1242,76473450493254742402875596),(1243,1974431),(1244,981868288160776225),(1245,1445724207648178236),(1246,13577366650333239771216),(1247,1558314196654317597),(1248,1925310),(1249,1441220604195176480),(1251,1558314196654088221),(1252,1139543212648267957),(1253,9335169527061367455956),(1256,7010609527555657801867),(1258,139103523545245),(1259,1139540463399174301),(1261,10738720922),(1262,133603213639846),(1263,1062978719844090060),(1264,1949855),(1265,2744641),(1267,1441184319573041169),(1268,1925279),(1269,1089975575911907474),(1270,16712081634),(1272,16175161534),(1273,10671571086),(1274,9298280542513911333085),(1275,5111761503278835184069720229101722),(1277,9335124487215729164461),(1278,1139531115805270173),(1279,1121528814340161702),(1280,1139547611231699131),(1281,711647911263723535),(1282,86871082655759),(1283,13577312602188029493265),(1284,8855274911783164182555),(1285,1085496717980573866),(1286,12322934001327489499150),(1287,1657386792527921199),(1288,1089970077414260850),(1289,837768498281513018),(1290,810742502202261534),(1291,8892186424225972961446),(1292,1094505567107219622),(1293,71939720199083128163524777),(1294,91270203826323),(1295,76473745650166568704188588),(1296,1008893738108059706),(1297,8265123232005697019962),(1299,1139543212648366256),(1300,6125535304028468298201679662481442),(1301,1504261105521393743),(1302,12322906976431257542670),(1303,855771900802211987),(1304,102815075917971),(1305,788217355763310608),(1306,87420973490319),(1307,7010546461766302433418),(1309,1139547611231781052),(1310,1026944424327389329),(1311,8892141388779454971934),(1312,9335137998015148204220),(1313,990912328102027403),(1314,1058466873409249419),(1315,123159598211216),(1316,12987016787981905813536),(1317,8892141388778314014750),(1318,8043492043707663343646),(1319,136905372827824),(1321,1139544860908757149),(1323,9298140884736309698590),(1324,8892402627797767815313),(1325,32342123247850964247633937),(1326,1139544861982433437),(1327,5829855740962542395422),(1328,9298212923638247186507),(1329,8781505959783715618955),(1330,15772139695),(1331,12550660238),(1332,123709756276893),(1333,12987016787981637378080),(1334,3579082725449796026397),(1335,1080994218401956011),(1336,1634859997224173600),(1339,10588994101595125276703),(1340,132507124932784),(1341,87971601817747),(1342,133603414818963),(1343,131956496572560),(1344,1099011915781652647),(1345,1008885488952279121),(1346,123706803478673),(1347,1116991675178483832),(1348,1558304301049831450),(1349,13355924648408021327914),(1350,563013731202883613),(1351,9298276039463032807609),(1352,981870485908709403),(1353,124806650757288),(1354,1026919682631073959),(1355,1089950282312196177),(1356,129758144315562),(1357,133603280773290),(1359,86869069873182),(1360,136904432885932),(1361,76472970661709651668844683),(1362,810742502202212376),(1363,1053941280395296874),(1364,1026919682631098536),(1365,98967590600782),(1366,981870484633411611),(1367,86446239585456102966550542),(1368,1008926170479853643),(1369,8781505959233354866731),(1370,1089950282311655439),(1371,1008905284121591904),(1372,711654509138894875),(1373,225322920576877649162462814222),(1374,810742502202146832),(1375,24181431311148993462222862),(1376,87971601727633),(1377,132506722255014),(1378,1504245711217483807),(1379,1441214007192444960),(1380,1621361843598065703),(1381,1008859096243494927),(1382,23878056036510077672480790),(1383,252227419736555537),(1384,2040037),(1385,1080965627274182828),(1386,36573953943844320935542831),(1387,6936696433977169379421),(1388,86441553675605619815735313),(1389,122408351372412926619615298),(1390,123315045737123898500644930),(1391,7010550965916021244049),(1392,12987070831177367158816),(1393,20771215915288153484462596383238602758),(1394,855771350912082059),(1395,1026944420837302417),(1396,1657386792259280913),(1397,9187573055923261546705),(1399,106390084321065885076029457),(1400,1026944424326987921),(1401,1433759),(1402,1558298803491528733),(1403,11584825526706189361181),(1404,3579078221850168655901),(1406,109420847483397865002721327),(1407,1139543212782551252),(1408,1360184397399375886),(1409,122406174417886809864421391),(1410,13578425000094364835885),(1411,1139543212648169648),(1412,1085491220019667089),(1413,139103523578016),(1414,1292559484488859662),(1416,9298276039463032832178),(1417,175),(1418,3568289393054962089273142158938154826444587040),(1421,13577348635934797013040),(1422,86441553765684210439553055),(1423,104465954103465),(1424,123709823328401),(1425,8892357587952934846621),(1426,1360130521329647633),(1427,1445673074652561422),(1428,66497856824778177679360139),(1429,14020088509750865256508),(1431,136905372442797),(1432,1002758937318736161087940681743),(1433,10551893420373096783894),(1434,136355683434520),(1436,9335137999663073198253),(1437,9335137994165783593117),(1438,2914855805465093472273),(1439,16644980814),(1440,34155991763780352463994912),(1441,9298140877039728304144),(1442,1135039057962598461),(1443,8855419025868774957083),(1444,13023946313719416619033),(1445,34155733486838174024327200),(1446,264946977058585738679398146062),(1447,123314123386407213708361757),(1448,1585388571379499040),(1449,16712081592),(1450,309517351944682983435171766286),(1451,130857051865257),(1452,12752044089),(1453,96725208258301175179509774),(1454,792372901218956279758641651726),(1456,1121521663621824651),(1457,5132014178744612506526785484234889),(1458,96723363809133159824875552),(1459,120409073868878),(1460,136349106462736),(1461,136355683368976),(1462,66498483964537087903039633),(1463,139104932765880),(1464,166029410197518),(1465,828761847977189529),(1466,737839769391406242160554893322),(1467,14905784418068741873698),(1468,136354475171936),(1469,85771571437601),(1470,1080992561818869838),(1472,810742502202245148),(1473,1080962878159519856),(1474,539769061058762446553242501160),(1475,9298212975316300472413),(1476,71637008782007447731953696),(1477,32342344752912628957028366),(1478,1026919682966642856),(1479,1049464069583937707),(1480,708167595791306957863470358560),(1481,9150639005135377129515),(1483,6369300612288459074867893543829551),(1484,91282533294843413626478606),(1485,8855491099955487432747),(1486,41875550224941885146564326238527291406),(1487,1860037229746282527),(1488,837756396002205711),(1489,1080947480969617441),(1490,86871619936289),(1491,981883686357368922),(1492,1135039063197065294),(1494,9298275991627162722397),(1495,1134992874514653262),(1496,9298239962829606887517),(1498,114857251103395480815124540),(1499,264946977058585738679398121486),(1500,76473450479738993033724076),(1501,1925307),(1502,9298140900131283918875),(1505,1089950282312065105),(1506,708174246064032542235635736590),(1507,9298212957725321977899),(1508,136355548913776),(1509,708167595791306904534069272598),(1510,8043618171433854951451),(1511,111225787599529899735777297),(1512,940906974040123966614305194044),(1514,855779597450731664),(1515,120407261962387),(1516,53198934889711963091353740),(1517,1116971880478531599),(1518,15637610633),(1519,67706856377325905626931296),(1523,125359426797728),(1524,1026944424863858833),(1525,87421711761553),(1526,1089973372794585149),(1527,133053659168934),(1528,103366643630218),(1529,842260551895359521),(1530,36574175444400738629181472),(1531,14698143899),(1532,10738720910),(1535,123155906150433),(1536,1139513520599285898),(1537,711649014735183905),(1538,842260002139545633),(1540,1925295),(1541,747786511497275891038583717902),(1542,4612231007314788180000),(1544,1974447),(1545,87421711761561),(1546,1564718),(1547,95662813470735),(1548,702641815480442913),(1549,1135030266232520908),(1550,125904685375521),(1551,11585361481450796834863),(1552,990912328303370379),(1553,10671505546),(1554,98416962199694),(1556,990912328303599755),(1557,94907539740198321588387890),(1558,95668250337426),(1559,4169432579003828666385),(1563,125359426371741),(1565,131955624083568),(1566,264946674421302480245042307086),(1568,4888650044668587561958805031215270),(1569,46),(1570,85771570913311),(1571,1558296054712459295),(1578,123154966626337),(1583,981871586695659553),(1584,1053965468711075873),(1585,15237492540627860709402),(1587,981871590655082529),(1599,1974318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2525002,get4 s2525002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2525002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e125824d1425 0x10f21acc2af16e5 0x19d408a8359044e 0x45c03a84d307d2) (w 0x24a43a8810101fe 0x17bc033801f0e8e 0x7c03387471252 0x45e1368670822b)) (q (w 0x10cc01e80e702fd 0xa1408a42279536 0x89c16c8472822b 0x17bc1cdc7410f06) (w 0x1dec3c289290eee 0x7c03383e9022a 0xa143a38928822b 0x1b7c18786fc882f))) (q (q (w 0x22a220dc7430292 0x26840e188050392 0x19c416b8aa910d2 0x89c08982f305ee) (w 0x106c1838269085a 0x40420b811500ea 0x105c2f78067003e 0x22b203ac01f00ce)) (q (w 0x115a071c0e30616 0x19b437c854f08ea 0x184c41f8899114e 0xd0c4d183dd05da) (w 0x1d443a5874f0942 0x4061f4873f0e92 0x456490865b044d 0x22fa20bc0e70305)))) (q (q (q (w 0x11a4489441b940a 0x109e03380750202 0x1ea2215cae50d41 0x109c08a442d871e) (w 0x1d400f80670202 0x292418a88d08203 0x18f431b88250c8e 0x318c3234115871e)) (q (w 0x1cc40ec88d10056 0x123c0d0862d0b82 0xbb417481151212 0xd0c1df84a1071e) (w 0x1d143a8874b0e86 0x85c37d873f0e92 0xfa427a82e50b1a 0x1db45be848c83b3))) (q (q (w 0x5fc16743158eea 0x27442ad826d01ce 0x136c327426d8612 0x1d403381d8877f) (w 0x15a20ecc01f0202 0x1be411b838f022a 0x1d443a5874301fe 0x105a08ac73f0e92)) (q (w 0xd0c216441781d6 0x2a4a213c3830702 0x78c47b85470562 0xb5620b818305aa) (w 0xb5220bc5110f25 0x4541da850509fe 0x40417281d9088e 0xfa40338075003e))))) (q (q (q (q (w 0x10b627f88f685ab 0x9a455081ab052d 0x10b4549443d860e 0x45416a82f705e6) (w 0x1d400f82e5088e 0x76408083e900ce 0xe3c2f988d0822b 0x1d0c07f8343046e)) (q (w 0x1cfc3a487510e96 0x3ac073870285ab 0xb9411382d4885b 0xc1c5b0811688af) (w 0x115c08982f704ca 0x108c17282d50662 0xb940ec8115078a 0x1d400f80670202))) (q (q (w 0x44e3bd89288203 0x20f408b886918bd 0x1ddc18381110736 0x1d043c283e90226) (w 0x89422388aa8223 0x8bc0d483bf0c6e 0x2f442b48ba70cda 0x9b416c82f305ee)) (q (w 0x1df425084db0612 0x26e2089c77f071e 0x1cac3118c5f01c6 0x44417287770226) (w 0x1d043be877f0942 0xfa408087650f0a 0x1d603a801f00ce 0x24a400f4101894e)))) (q (q (q (w 0x7e08080670e8e 0x7e00f8bbb00e9 0x1d611b8ba10439 0x1cfc36f8ba11715) (w 0x4463a389d48203 0x1112089c01f00ce 0x53c33f411582c6 0x5443c641178d7a)) (q (w 0x52437941a98da2 0xd0c4d441d98f22 0x9b652686ec84cb 0x1e3434689970dcd) (w 0xb563bb86cb0f16 0x21d2172c51711ed 0x1d1c20a439b9526 0x3fc4db8100877f))) (q (q (w 0x21e43a541019822 0x1cfc1a183e90202 0x1b0c1df874302a2 0x19c3a48741003e) (w 0x7c033874713aa 0x248422f84148203 0x108c22c84148847 0x50a211c101003e)) (q (w 0x1dcc3b786a91692 0x10cc01e8a9a8287 0x232c466882a88af 0x5bc0a1808f05aa) (w 0x70c0e482b30fa2 0xbe4540800b13ba 0x115c16c855705ea 0x2c4c447886d01fe)))))) (q (q (q (q (q (w 0x9a4183801f07d2 0xde41b883311226 0x108c14283c5084a 0x89a0a1c3b50202) (w 0x7c080814305f6 0x1d1c20a801e8287 0x44c0a1837700ce 0x44c5dd81428227)) (q (w 0x19c1df83768227 0x19c088801f0202 0x10f45494067803e 0x60c22b82f505f2) (w 0x44c03383b51402 0x311408b401f803e 0x8e01186f280cf 0xa7c1508257116d))) (q (q (w 0x4060d6830d0e66 0x1b0a088c1c31421 0x1d0439f8749169a 0x45e02c812a8227) (w 0x139427182030c55 0x11041e28be68287 0x2d4c145852a85ab 0x11c08d437792aa)) (q (w 0x29401b862486f3 0x24a21dfc1350262 0xf542fc44238f3e 0x4543c7442587a2) (w 0x1dc41c28a97071e 0x1b4c2118440822b 0x11a648187b0887b 0x134c25e84491291)))) (q (q (q (w 0x23ec260897888eb 0x255428e85211422 0x1e7c23d8377094a 0x1ff43e589c2894f) (w 0xa8423885ea897b 0x121a266c5470a86 0x2b1c18d84ff8542 0x6cc13c85a08a23)) (q (w 0x87c18e831f0406 0x22642e385e109c2 0x145e11b859f0f92 0x10f609c813d0879) (w 0x111447488b9074d 0x15d22abc4a70f3e 0x224413c82eb054e 0xbc408455b903a))) (q (q (w 0x2d4064857310aa 0xbe032855b016e 0x100c23885170275 0x1adc15b816b0a92) (w 0x1e7c21186d3005e 0x19438c875f0f3a 0x129c3d882370ee2 0x1bc421e85330bea)) (q (w 0x2cc06140c98aae 0x152400e828708ce 0xbc35b82b702d6 0x1c643af879d0da6) (w 0x129c3d882370ee2 0x10f432e85330bea 0x32421f85570de2 0x540fb831c805f))))) (q (q (q (q (w 0xa9c3ea88570aea 0x2ba42f586510546 0x10c2059c5b7046e 0x2b3c2f080b510f6) (w 0x11c42a482a1063e 0x5a435b86950166 0x10fc1c2802f02ce 0x17d421e85570192)) (q (w 0x1c643af879d046e 0x1bc425387b10a66 0x2994224402f8ee2 0x8e2059c30d1036) (w 0xc345318625014e 0xbe0178c428187 0x11c42338b590bd5 0xc7c55a88728193))) (q (q (w 0x152405982a10e6e 0x45434a823f0192 0xb5409c81630ee2 0xc3c25387b10f3e) (w 0x54c35b402f805e 0x8fc15082b70bd6 0x1cdc55a85ca8167 0x2cc14e87330346)) (q (w 0x2ce54b8695047e 0x6b439b8ab5043d 0x2ad41c040c98346 0x2a5c2f0887b0ee2) (w 0x240c3d88c43022b 0xf94220413b861e 0x14c5fc41f782c2 0x32439b8163105a)))) (q (q (q (w 0x2b02143c1a3035a 0xa1c09d8163143a 0xaac18f85e10fbe 0x1edc18781f70d6e) (w 0x37c51a413b805e 0x2fe409886950da6 0x4ec09c81530296 0x4ee18781f70d6e)) (q (w 0x7de187823f08d1 0x7dc34a8163077d 0x28c444641f7861e 0xa1e0b18ac114f6) (w 0xc3c50e81ad17a9 0x2fe409880370c4a 0x7dc09d8287061e 0x240c08a87b087cb))) (q (q (w 0xc7c2c687370863 0x58444686b70556 0xa1c1f2813902ba 0x1edc18781f70276) (w 0x25441d3413b805e 0x1054481843f0abe 0x1e7c36982ef0f72 0x6bc0d241f785b2)) (q (w 0xa7c2da88d904be 0xac0d18571053a 0x1f7c094821f043a 0x178405a80b70f92) (w 0x15c11a831f159e 0x69c2244287828a 0x236412f81c3128e 0x6b426d8733053e))))))) (q (q (q (q (q (q (w 0xaac14380ff034f 0x1c643af879f0d6e 0x4ec378802f0f6e 0x83401b82d2850f) (w 0x1894508827503ce 0x13f406182af0566 0x1e7c26d81ad0e66 0x8d4218831c84eb)) (q (w 0x59c0fb82750e6e 0xbc5b58145050e 0x1fb20fbc13b0de2 0x3343b886790af2) (w 0x5140b386d3111a 0x9d63a6813b0de2 0x2fba143c1ad17dd 0x17843ef821f0346))) (q (q (w 0x1cdc02b82351146 0x4ec3788145050e 0x2dac3db86b70556 0x2dac0fb8275005e) (w 0xea446b41f7805e 0x4a43c080c707ce 0x228c2f087c915b2 0x1adc0b682ab0846)) (q (w 0x1d340a287b70f3e 0x4ec3788057060e 0x2dac0fb830d0e6e 0x2c9c4f34275805e) (w 0x59c3698287819a 0x1cdc02b823504ea 0x7dc183830d0e9a 0x1bc40178b6b028a)))) (q (q (q (w 0xea45f341f78276 0x7dc3cf82d484eb 0x5ae0b582d483ef 0x1ec216ac1f70f3e) (w 0x2294117823714b2 0x11b4233877100ca 0x4ec378814103ee 0x1cdc0d187b70556)) (q (w 0xb5435b802f035a 0x5a4211844287cb 0x100c3c0443183ee 0x4ec378879f12ca) (w 0x5043f98c42887b 0x1edc155813b0de2 0xd041c14469805e 0x31c3c083e70ee2))) (q (q (w 0x21ec0948965087a 0x1b4c23485e10f92 0xb5435b81410862 0x240c3d8813b0de2) (w 0x3fc26d80c28863 0x1dc441785e10fe6 0x1ec421883850102 0x5040fb80531206)) (q (w 0x1adc155813b0de2 0xf9401787b705aa 0x3fc26d822a8103 0x178418f87f3045e) (w 0x1ec41c28771105e 0x1bc40a089030862 0xb5435b82ab0276 0x2041f2802f0f6e))))) (q (q (q (q (w 0xb5603287708187 0x7ac43682610471 0x9042418a110892 0x914444822b0492) (w 0x30c16a80ff09b6 0x1bc401783e50102 0x2fa2040c1f70276 0x33436981690846)) (q (w 0xc7c2f087c90252 0x1cdc16a83070e9a 0x4ec3788141061a 0x2040b586b70556) (w 0xbc3db879f03ee 0x334593831a8187 0x11140b486d3111a 0x30c11b87b10742))) (q (q (w 0x5ac35b81410556 0xc343a6873705aa 0x1bc40fb8081060e 0x1e7c01787b70276) (w 0x174c10c8128805f 0x33418d85e10f92 0xc1c3a686d3111a 0xc3c378830d0e6e)) (q (w 0x224026816e8103 0x10e41b384e28187 0x4ee1ca861d0c8e 0x4a400b80950171) (w 0x138205cc12b043e 0xa9c0c6820311a6 0x2b1c2fb82a10546 0x1784323813b0fe6)))) (q (q (q (w 0x1e3c38c875f0f3a 0xe3c3b8413b805e 0x162210cc64b03ef 0xe0c05c882f06ba) (w 0x1f7c43d877100ca 0x14f418f85e10f92 0x1d7c3ce87b707ae 0xbc3c786f10292)) (q (w 0x8e612a85468173 0xfb41ee835d0871 0x1e041d48334848b 0x17a441f8825048a) (w 0x8e4150831f0bc2 0x1e3c0a4879f06b6 0x1941c04239805e 0xa6c183826e848b))) (q (q (w 0x2f0a12ac547053a 0x14ac26084f30496 0xcb2130c3850a82 0x2e429986f10472) (w 0x10e205cc79d0ebe 0x89211cc38707da 0xfa446741e183c2 0xc341498bee84df)) (q (w 0x1892149c4a90e66 0x284414982f912b6 0xa4e39982b50562 0x284417c84db0b5d) (w 0xa6e39982b50562 0xc7c3d88bc30785 0xa8411782430482 0x55415a82b11422)))))) (q (q (q (q (q (w 0x1e3c39982b70d6e 0xc3442642d5805e 0xad41588a1103be 0xa4c16a84db0e66) (w 0xd76066812885ab 0x2224029806f0de2 0x25fc36985e10f92 0x1d3416a82d905fe)) (q (w 0xa8414981df0536 0x55415a82b11422 0x1e3c39982b70d6e 0x77c4444293805e) (w 0x1ccc15a82b11422 0x1b4c16c83ca83bf 0x1adc0aa89010636 0x2b8a14dc02f0f1e))) (q (q (w 0x10e405a80b707aa 0x1f2441281170876 0x1bc414d85e10bd2 0x1a540b887711786) (w 0x1ac01b803100de 0x1e74004802103be 0xac415087190ebe 0x1ccc15b86b702aa)) (q (w 0xa4c3dc802f0f1e 0x45e05a85728063 0x1c43b88bc3103d 0x21ec017878f061a) (w 0xb42b941718bc2 0xb621c837f15ba 0x1ec413f84d5134d 0xe14217838f070e)))) (q (q (q (w 0x1d7c3ce83d5005a 0x1adc0aa85330e32 0xbc3c78733056e 0x17c2016c2930f72) (w 0x1f8421b838b15b6 0x4a409580b7005a 0x1b412087710de2 0x2844299875f0f3a)) (q (w 0x1e3c0aa82b50562 0x21ec3e48053005e 0x20942f1866f0bc2 0x1ee431280910bd2) (w 0x1ccc15b86b70526 0x227421c402d8062 0x5c406f80f31786 0x2094312802d00e2))) (q (q (w 0xadc35b81550bd2 0xa4c017878f0e66 0x99c166402d8062 0x1d3416c81dd0c4a) (w 0x24044e1831b0da6 0x2844150830d005a 0x1adc0aa82b50562 0xbc3c78733056e)) (q (w 0x222401882930f72 0x174c28582c2805b 0x1d3417089c30bc2 0x1ee401681d103ba) (w 0xac450882a10526 0xadc35b8155056a 0xb6017878f0e66 0x2c7a018c0ef0bb5))))) (q (q (q (q (w 0xaea077c30d0386 0xc7c2f585e90a72 0x1ec434a81570732 0xa0450882430482) (w 0x1ccc150829f0386 0xbc3c78225045e 0x6b426d87b7061a 0x81408840f3805a)) (q (w 0x4844ea87b88223 0x28c44682e10243 0x1d344f582c3013e 0x1e7c0ee8209040e) (w 0xa7c12b80f303a2 0x1ec20b8c1ad061a 0x1dc41c2838f09da 0x11241eb84950876))) (q (q (w 0xacc4a381cb0d6e 0x174c41281711422 0xbc3c785e10bd2 0xa0408884db0f6e) (w 0xb40d6829d053e 0x1ee20b8c0f3061a 0x223424a89c313ae 0x251c0d384490e9a)) (q (w 0x136c079879f0566 0xa840b8831b05b2 0xc3401681ad053a 0x27c0518120805b) (w 0x1d344f5888d1386 0xb450881dd0412 0x1e7c0b8831b05b2 0xa7c14082a101e6)))) (q (q (q (w 0xb618681ad053a 0x55c378806d0d29 0x444115802d0292 0x1e3c14e829f0502) (w 0x6b426d830d005e 0x2c34095402d81e6 0x27e0d9821a80db 0x1d34051c30705a5)) (q (w 0xf5c1e8832c81e7 0x4600881ba8223 0xac00b81b31175 0x4a410f821d012a) (w 0x9e42d188570256 0x21ec12287708243 0xbc3c7843b0c3a 0x123a0b8c02d0e6e))) (q (q (w 0xd0c1b183eb14e2 0x15cc2b686430bf2 0x204a0d3c3870716 0x840f884c704c2) (w 0x68c00b829d034e 0xb4c3d581d10442 0x1d343dc8307160e 0x9c416d82e905ce)) (q (w 0x1e3c38c875f0f3a 0x5c41c284dd005e 0x31c118822f00ca 0x168c599809510ae) (w 0x69e16c802d0e6e 0xac0ddc1a50441 0x25442b80650ae2 0x7762d885a31666)))))))) (q (q (q (q (q (q (q (w 0x8840e882c101e5 0x250448281dd002e 0x1e7418d82d9034e 0x8cc03287190ebe) (w 0x168c5998857018e 0x3ce3b8802d0e6e 0x13ba0d3cadd08e5 0x134c0d387b915fe)) (q (w 0x1e3c3af879d0f3e 0x1c5c11041dd805e 0x15c43a6802b060e 0x77415680b70c1e) (w 0x161c2fb85d10776 0x1e744a089050aea 0x8cc11787190ebe 0x25401687370462))) (q (q (w 0x242a0eec3130542 0xa943db81df89a6 0x168c59980f303ba 0x1cdc032838510ae) (w 0x1dc41c3838b005a 0x8bc017878f02e2 0x77611781de81e7 0xeec50885f716ed)) (q (w 0x130425f833508fa 0x1ee40f8c4ef09e2 0x7743db84d3162a 0x1e7c0798627086e) (w 0x1cdc38c875f0f3a 0xe1c1c58385005a 0xbc3c781710ee2 0x1e7c0f840f3845e)))) (q (q (q (w 0x1cdc38c875f0f3a 0x776269822f005a 0x18cc152851308ed 0x1ee456e8adb0aea) (w 0x1d7c3ce87b703ba 0x1374017878f0e32 0xb439b82310466 0x20940eec43703be)) (q (w 0x3cc2f285e90cca 0x1dc41c3838b070a 0x8bc017878f02e2 0x199430e81dc81e7) (w 0x3cc094859d0f92 0x1cdc0328385045e 0x1dc41c3838b005a 0x3ce017878f02e2))) (q (q (w 0x18b45a78afd0b4d 0x152c017878f0aea 0xc74090863f04f2 0x1c640168737063e) (w 0x1eda0eec79d0ebe 0xaa450886b70572 0x1d320f8c1af054e 0x7c40ee82dd0f8e)) (q (w 0x1e7c18f831d0542 0x776016873700ca 0x17e45a783eb01b9 0xac00385730b1e) (w 0x8744008095002e 0x1f7c5998129043e 0x1eac0ee85e10f92 0x1d7c3ce84b30982))))) (q (q (q (q (w 0x194017878f0e32 0x1e24f802d0e6e 0x25400b802b0ae5 0x2ccc094821f043a) (w 0x77603287c90fbe 0x7c64b882850e99 0x1ee456e81dd0bc2 0x1c643af879d000e)) (q (w 0xe1c1c5802d0e6e 0xbc3c781710ee2 0x7c43dc400781e6 0xfa418e82d90abe) (w 0x1ee44bc89ca83e3 0x7742fc8add0776 0xfa400381f10bc2 0xe1438c875f0f3a))) (q (q (w 0xe1c1c5802d0e6e 0xbc3c781710ee2 0x48418f400781e6 0x10dc41d86270faa) (w 0x1dc403280f3000e 0x1e3c38c875f0f3a 0x1bc40168737005e 0x11244a48a10800f)) (q (w 0x11ec25984c1094a 0x30c04640f392f2 0x134c0798376811b 0xf4c1e780b88187) (w 0xbc3c780c30f6e 0x992061c02d0e6e 0x1eac1d4878107de 0x1e7c26184b7066a)))) (q (q (q (w 0x69a079c02f0f1e 0xabc2ba87c717da 0x1e743cf8a1104e2 0xbc3c787190ebe) (w 0x19407984ee82e3 0x1cdc26986f10ee2 0x1c01680c3045e 0x11f415981ce81e7)) (q (w 0x5e43c041a78356 0x1eac19a874d0752 0x2c1c27784bf0f8e 0x5c450887b9055e) (w 0x134c3b886f10f3e 0x69c1e982310466 0x77c3db83d70d6e 0x8d434a802f0f1e))) (q (q (w 0x30c117802d0e6e 0x2ce43dc4171800e 0x30c117817101e6 0x1592061c00709a6) (w 0x2e42948a5d0102 0x1edc29e83d3079e 0x1c017878f149e 0x66c269802d0e6e)) (q (w 0x48430540818982 0x1784122831f063a 0x1c643af879d105e 0x1bc4016873700ca) (w 0x187457087808173 0xbc3c7882f0752 0x1bc4016873700ca 0x2e411a8695073e)))))) (q (q (q (q (q (w 0xb439b8771070a 0x2552079c79f0186 0x8e42fb41718a42 0x187413887811282) (w 0x69c4178a110752 0x1edc1eb83d30d6e 0x3cc3dc808102e2 0x1e3c38c875f0f3a)) (q (w 0x8bc3788065005e 0x8d434a839f0776 0x1c3b883850172 0x1e7c061802d0e6e) (w 0x8440ef4007936e 0x25c43df408192f2 0x190419580c383aa 0x16943158a290e9a))) (q (q (w 0x9e40de82030f8e 0x215c18f831d0542 0x205c37f86270faa 0x1c643ce879f0852) (w 0x1ec411b802f0f1e 0x3ce0168737000e 0xcfc10a804500f9 0xb64514814303a2)) (q (w 0xc7c18e8279037a 0x1f5442b85851132 0x1bfc3138621093e 0x7d41cc8429102e) (w 0x1f7c3238142808b 0x2cc064833b037a 0x1c6405c830f053a 0xc7c13c82a10ee2)))) (q (q (q (w 0x21443db8115063a 0xbc3c786950732 0x1cdc00387b1046e 0x114079407d805a) (w 0x94c1cc885100fa 0x1e3c38c879d0d2a 0x1c3d88237005e 0x15ba022c02d0e6e)) (q (w 0x9e40de82030a62 0x226418f831d09c6 0x10ec31386210faa 0x1e3c38c879d113e) (w 0x1c3d88237005e 0x18aa03ec02d0e6e 0x27c51440b3837a 0x1e3c0fb807c8193))) (q (q (w 0x1f600387b1005e 0x2fd2079c1a31149 0xbc3c7807d03ee 0xb439b80070f62) (w 0xbc10c878e80fb 0x1c3d8802d0e6e 0xd7c1be411580fa 0x4ec1fe887b0c46)) (q (w 0x1adc1ea83d10222 0xefc0ad815f0da6 0x1edc022875f0f3a 0x8dc05c830f022a) (w 0xe3c03e802d0e6e 0x1c3d8802f0f1e 0x48418e40078ee2 0x2d6a016c7d5063e))))) (q (q (q (q (w 0x1892022c7d510ae 0xc3c09688ad01be 0x1bc435b86d30d2a 0x5240aa815102ae) (w 0x1e017878f000e 0x25aa017c3731531 0xbbc563407d871e 0x44618389348173)) (q (w 0x9ba08ac3ef07b9 0x87c07f412185b2 0x2a641118a4e825b 0x110209dc4491382) (w 0x2c2a0a1c41d02d2 0xc4403941cf82c6 0x117c47d41f1825e 0x220423a41f792f2))) (q (q (w 0x24f43fe42058902 0x5c40fb420981b6 0xe141bf41f792aa 0x167c1f48607087e) (w 0x8561a18129176e 0x17a4412885d0871 0x315412187291146 0x293c1c286890ece)) (q (w 0x2041a48b2f03ee 0x134c0b88aab0982 0xa844aa8523040a 0x3d4551420596a6) (w 0xdac4b74219861e 0x8dc2f5421b892e 0x89611b876e8447 0x180a120c2f91135)))) (q (q (q (w 0x74454c42618686 0x9be1f7843684cf 0x21f213fc7d90251 0x2ac08d429388fa) (w 0x44e51181128537 0x8dc3f980650a7d 0xac620a8b20855b 0x2f3a15cc19b143d)) (q (w 0x59c61b42bb847e 0xb4433582ce8583 0xe341c485f88587 0x232c1a18992859b) (w 0xb4634987a90ede 0x2e0a16ac13d0ccd 0x1fea173c2f505f2 0x1d2a189c74118ce))) (q (q (w 0x1d6a195c77f01b6 0xcb619083230916 0x126219fc5771289 0x2b1a1afc55f040e) (w 0x59c221433f867e 0x8bc1b24363883a 0xeee073811886cb 0xefe3c98a0d0ee9)) (q (w 0xf0e11f87cf0cf1 0x1dfa1e5c2430cc5 0x50437340f981f2 0x2caa1e7cba50d5a) (w 0x23421e9c31d106e 0x106412043e5846e 0xbe1b5802e8483 0x176a20cc4d313fd))))))) (q (q (q (q (q (q (w 0x79c444442381d6 0x10be1e383b88853 0x1ed2218cb450639 0x10bc2a3443d846e) (w 0x11a609c84408887 0xf4a23aca570dcd 0x1dd43b38765046e 0x3ac1bc43d38ede)) (q (w 0x11de09c87d1100a 0x1e32245cc1d0f11 0x2f62247c8cb1506 0xd0c38f40498092) (w 0x2b4457844958f16 0x1bbc03280f8894f 0x3e63b787b50da2 0x277225bc1631581))) (q (q (w 0x2bac04044c38356 0xe4c1c044c7833a 0x138419c80b289bb 0x6fc45a8aa88673) (w 0x13c615b854889db 0x142e1f786110ff9 0x81c2768a9310c9 0x6fc134830711d6)) (q (w 0xa6414f84330512 0x294219c30704d2 0x11ae235891289db 0x144e1838269053e) (w 0x1dd43638a8d0dc5 0x3d407e82f90eca 0x5f454a845701d6 0xa7c0df843309da)))) (q (q (q (w 0x141c145845f0a12 0xc1c13482990a26 0x44607d811082fb 0x442276c3070539) (w 0x117449b41118012 0x7f618381fc8a27 0x286213dc30904f5 0x103c39d451789ae)) (q (w 0x10162028c20881f 0x2b7a294c0df17d5 0x9340d3452b8622 0x14c61838aa2834f) (w 0x2632024c1950091 0x4945e5453995a2 0xa1e09e82868a7f 0x31022abc30f0d7d))) (q (q (w 0x42c450455b89aa 0x30e0fd80c28adb 0x7a418484d90451 0x8a626889b483d3) (w 0x4a2001c0db0005 0xc2602b82350f9e 0x156226cc0d10d95 0x117c22e879f003e)) (q (w 0x161e29786f28aef 0xf8c1ee80c715ad 0x163e02d86928b13 0x1ddc55880db1325) (w 0xd5e1b583568b43 0xf7a1b5c5a10d19 0x29dc3ff45a18e26 0x13bc5c784e88b5f))))) (q (q (q (q (w 0x17461b784b50436 0x42408180330245 0x1e140bc87508207 0x48e3ba86f50f5e) (w 0x1a1434c83c10d15 0x1d9406d873e8bcb 0xb443bf45ef8dc6 0x180e06d8a888be7)) (q (w 0x184655688fd155d 0x18965578bcd0251 0x1d0a084c0370211 0x1b9c3b3878b06d6) (w 0x1c6004807086d7 0xefc316ca610f09 0x1f421dfc7750f6a 0x8a231ec139023e))) (q (q (w 0x16644a245d18ba2 0x12543b34643963a 0x1e3224ac6e70eee 0x192e3738767055a) (w 0x1e343468a831325 0x1e2c1a186e70ece 0x2042327c7770ece 0x257a32dca05119a)) (q (w 0x179232fc55d0426 0x2a2a2f2c68d1196 0x1b9436f884f03aa 0x2b2c37346658dc6) (w 0x19ae1f787748cd3 0x19c637780650edd 0x19e648087cd131d 0x222c36182ef0ea1)))) (q (q (q (w 0x147e28f8a528d2b 0x1d92081c1030239 0x91c1e5411d8cd6 0x13841c78ba88797) (w 0x144c24e466b89ca 0x8dc07f4513892e 0x1b2c0a7868c8d6f 0xe3c3a546bf96f6)) (q (w 0x1bde4a485128da7 0xe2c56e46fd8896 0x1bca37fc4370876 0x7fa389c69d0556) (w 0x2c6c18c41ff866e 0x19dc33987d51132 0xcde05583ba8633 0xeee3758403003d))) (q (q (w 0x19ce15b846704a9 0x233c31789c10dd9 0x178c41f866f137e 0x19cc0fc85110bc2) (w 0xeec4fa86ef0a72 0xbbc20186e507d2 0x105437a89290d7a 0x7c37843bb8dd6)) (q (w 0x1bac20183bb0b0e 0x18be09e86cc8777 0x18bc37546f18776 0x1bae0ce84148c5f) (w 0x1c5e0678ab90d85 0x1c6620e86cd0829 0x1c5e55687170e81 0x1db2394c2df0d8d)))))) (q (q (q (q (q (w 0xec1bd472b83aa 0xf0e0a283c28e6b 0x233434981450059 0x1cde38a87990eba) (w 0x4f6377813d0da1 0x15f239cc39310ed 0x13041a38241033a 0x138a120c2f90abe)) (q (w 0x9042264347846e 0x157c10582cf11fe 0x906375830705f2 0x83e107808704a5) (w 0xc6c21c81ff086d 0x164c2f0861d063a 0x7fe16f859b0f92 0xd7a129c3b1003d))) (q (q (w 0x77a167c5630976 0x13921afca4f06e6 0xcf619d833d0b06 0xb9456882890735) (w 0xb52172c55d0fca 0xc2216ac2df102a 0x544356444d828a 0x52c36545838d36)) (q (w 0x1cee4bb82c68dd7 0x8a2172c65f05c9 0x8a626884b31306 0x127624b88e10939) (w 0x1d3634981450ddd 0x51433d868f0581 0x36c1f1468f8282 0x8d402b802c8ebf)))) (q (q (q (w 0x1a4c02b86ee8ee3 0x151c1e683348f03 0x1e3e11b889e879b 0x1e7656888b90889) (w 0x111422086f11171 0x1bc63e880670272 0x120a3cfc52f000d 0x29aa0e5c46f0396)) (q (w 0x28b23d5c7f3104e 0x123a3d8c39300b6 0x1a3dbc385087e 0x8fc34847b985ca) (w 0xd7c4c483348f7f 0x10621afc4d314f2 0x15223e3ca951526 0x14aa240c4810cae))) (q (q (w 0x5844ed452b82c6 0x6600c80548caf 0x5dc0bd8a8b0e21 0x5ee3eb843880ab) (w 0x2b9a388c2fb1535 0x36400847cb82d2 0x1ec13e82ed012a 0x228c18e812b0252)) (q (w 0x1f542d185850cde 0xfbc21c86270c3e 0x562008c057046a 0x211c1ae405789aa) (w 0x1f3e14084a88f9b 0xf9a08bc1170849 0x48416947d7880e 0x12341a081d107ce))))) (q (q (q (q (w 0x1ae2090c4a11212 0x1f544b6448d8a5e 0xf8424f861709de 0xb841fa898701a2) (w 0x1f5418b851089df 0x14dc2a886770632 0x1c4fa848c862f 0x1ac421f8403003e)) (q (w 0xeac1bb8b348633 0xc66358831911f6 0x250a29bc407003d 0xc643ecc5370756) (w 0x5c424647e58d62 0xc6435884151286 0x1a820b8c7e5000e 0x2bcc03c8a3701e2))) (q (q (w 0x28c435040798616 0x1e603c867b02c6 0xc6618580f50261 0x182c40f47e580f2) (w 0x1aa41c987fb808a 0x3d411b830b00a6 0x19ec3f28a670272 0x1a8c03c80f511e2)) (q (w 0x5c435a830b15e6 0xb9620a82e480f3 0x1b6c24489c10d65 0x26bc1f4843f070a) (w 0x17844d6883f07c6 0x1a6c11f89e705be 0x38433d81390d56 0x12dc5fc80c701ee)))) (q (q (q (w 0x1e4352830f13e6 0x1f960b886b50012 0x207c09c80450c15 0x17ec1c9830f0262) (w 0xdc33d86a90d46 0x1f94029806900de 0x1ca037c1710d6a 0xc3c09887e582c6)) (q (w 0x207a3ffc21700de 0x1a6c4f385e110f6 0x19ec354815d0726 0x3fc188852b0262) (w 0x1a940b886b50ffe 0x8fc4f9807980f2 0x1e2188c1710d6a 0x58c351812f046e))) (q (q (w 0x1ad4188867b150a 0x294350407982e2 0x7e2037c07900de 0x1bc3588139186e) (w 0x9c12d858a80f3 0x1fc4013c2c70026 0xc46066891106ba 0xe14397847111b9)) (q (w 0x24a433d843f047e 0x174c188869b0f96 0xb8428885e10f92 0x1ac4353869f0d76) (w 0x1bc34e81710d6a 0x1c03c852f0d72 0x1ad411f88c88623 0x13fc18f452b82e2))))))))) (q (q (q (q (q (q (q (q (w 0x14ac32887d50ee2 0x19ec21f823f070a 0x1a7c3e5841d05fe 0x1ad435886af0d4e) (w 0x1e4037869d02e2 0x13fe32e8883154a 0x24441ae80270589 0x14442f087c90ba6)) (q (w 0x13fc34d82df019a 0x14bc35c80790622 0x5c435a86a70d3e 0x1a94003806f0d3a) (w 0x26543ef8c0a804f 0xd1c1a085e1093e 0x182c328837f0afe 0x1aa433d8a030ee2))) (q (q (w 0x14dc21f8385147a 0x1a7c17283ab0d72 0x1e435886af0d4e 0x1bc34e86a5004e) (w 0x1ad458986a3046e 0xec4355431182e2 0x17843e486a9163a 0x8dc18886bb12e2)) (q (w 0x1bc34e8b130d46 0x1ad401380790d4a 0x2eec359402782e2 0x5c435a86a904ee) (w 0x1aec35583e9004e 0x100a03cc6b10806 0x24a434d42778d62 0x9dc35580cf0623)))) (q (q (q (w 0x1e4037869d0d62 0x1e4177831080f3 0x105203cc6b10d76 0x29ba03cc0790d62) (w 0x1c442af89510926 0xeac51e816d05f6 0x1bc0b886b11226 0x1e4220843f004e)) (q (w 0x25445dd84ca84ef 0x28f40b682fb0abe 0x10fc03781710d62 0x9c12080790882) (w 0x1ac42be848c8623 0x9dc003807902e2 0x9c5dd8311065e 0xa840d684ec84ef))) (q (q (w 0x1f543b8831f01fe 0xc4611f88d10ca2 0x1b6c11b842901fd 0x1a6c1d682ef0d42) (w 0x19ec3e58a3d00fe 0x2eec35984a10622 0x10fc22083850272 0x1ac435786a70d3e)) (q (w 0x1ad4013806f0d3a 0x1e413b86bb02e2 0x1be02c8380804f 0x218203cc371074d) (w 0x10aa03fc3eb07da 0x2e942c1830f14f6 0x5c609c88ef0d5a 0x9de34b80590ee5))))) (q (q (q (q (w 0x1d9c3de8ab11321 0x123c3c5868d0f1a 0x964162431181fe 0x267c00342e385c6) (w 0x9d400f8b20874f 0x7e4033862f0272 0x146c3e342758fa2 0xeec59044298102)) (q (w 0x19fc0a0867a8857 0x54c0a2869c891b 0x1ac495448d891a 0x132e2c7876e8927) (w 0x1a27fca5f0de5 0x98c00343b18762 0x141e283800684c7 0x1122225c44b000d))) (q (q (w 0x1404003444989ea 0x141628280068a03 0x1a1dcc4f50771 0xed400343ab8756) (w 0x9a61348006876b 0x1a28cc519000d 0x13d4471426b84d6 0x14de4af80068a57)) (q (w 0x272a2c1c8e7000d 0x2624003458b89ea 0x18be38d80068b1f 0x1a32ac655000d) (w 0x13d44f5467b932a 0x14e627a85388d37 0x1a34fc80d000d 0x14b400346a1951e)))) (q (q (q (w 0x1a8e49080068a5b 0x1a357ca9b000d 0x130c003471193ba 0x1c6e51d80068987) (w 0x1a293c4f50a4d 0x26cc003455d8aba 0x1fa63f480068f7b 0x1a3f8c957000d)) (q (w 0x2c4400347ff9052 0x204e27a8b3e901b 0x1a2abc557000d 0xedc00348159502) (w 0x103e27a840e876f 0x1a40bc4f517dd 0x115c003401f803e 0x89e113800688af))) (q (q (w 0xdda09dc4f50275 0x1f14003437789ea 0x208644080068f8b 0x1a28bc517000d) (w 0x146c003417d82fa 0x110e27a84428a37 0x1a263c4c7000d 0x219c00344338866)) (q (w 0x10be27a842e904f 0x1a32fc65f000d 0xe6c00346658cca 0x94e12980068737) (w 0x1a37ec6fd000d 0xd7c003451f8a3e 0x20a653e800686bf 0x1a27ac4f50f3d)))))) (q (q (q (q (q (w 0xb94003479f8fb2 0x15162a2800685cb 0x1a214c429000d 0x1f04096400784ea) (w 0x9d62018b20825b 0x15223e0c7f90e95 0x19cc2a4446588ca 0x29fc1dc47d9856e)) (q (w 0x198639286609057 0x1e0a392c03d1651 0xce4271482f8a5e 0x16561cb85948673) (w 0x249241bc15502e1 0xe7c569483b871e 0xc0a042c085010e 0x16c61e483d841a))) (q (q (w 0x212643d806e908f 0x1582426c1670881 0x13643bb47198e32 0xf3c33a88ee89b3) (w 0x1baa427c139083a 0x1b32375c17102aa 0x2c40e786b10296 0x2c642781f90dd6)) (q (w 0x80c0de82790b4d 0x25143f98ac70f1e 0x226431387d5071e 0x1c2a101ca6b0c42) (w 0x1f1a2d3c00f02ae 0x90c5a989550516 0x2b940824243848e 0x116429786a2820b)))) (q (q (q (w 0x2b443d1424788be 0x1c643d34247848e 0x117c16c82e105be 0xe8455e428b88ba) (w 0x67c117823509e6 0x117422d819d0332 0x29e4584824e89e7 0x14bc40d84d3003e)) (q (w 0x66422c8ad10f46 0x62a375c45b033a 0x1c8c3cb84a1062e 0x1e8c29785771382) (w 0xc3c3ac870d15a2 0x67c0cc87470516 0x1bac3cd8247033a 0x116422d881b01fe))) (q (q (w 0x1e6c568886f0d6e 0xc5e0cc84590dd6 0x13ce11b84f30f35 0x36c2ea89df0f2d) (w 0x1dac3a380650516 0x11643d1852f0d46 0x1dec22e833108be 0x206c07f8ad109e6)) (q (w 0xc5c50a845b08b2 0xa2e0cf819d0332 0xec218bc1fb03b5 0x2b443d1828b0a5e) (w 0x13ce20983008517 0x175622d84591035 0xccc297852b0f45 0x116435186eb88b6))))) (q (q (q (q (w 0x9241d246a388be 0x135626a84e914f2 0xa2c22e845b0662 0x122c2ab86cc8e1b) (w 0x202c4b882a102a2 0x95c2d585d30bc2 0xb841458789104e 0x7bc3cb86eb01fe)) (q (w 0x29e4117824f0106 0x117422d845909d2 0x66439186a30e8e 0x134c386819f033a) (w 0x68c0aa87ea8107 0x225c15b8ac30d62 0x29e4117852f0f46 0x2ee43cb81d509a6))) (q (q (w 0x67422d845901fe 0xafc041828b0f12 0x117422d833109aa 0xb64431424f8516) (w 0x15da127c083049e 0x156443183010826 0x67c15f824f09ab 0x20c22e819d08be)) (q (w 0x20c14287468107 0x117c0cf84d48107 0x214a127c45d033a 0x6740cf886309e6) (w 0x13561f48a4888bf 0xe3c26788331455 0x1dec237876b0346 0xa2c3c4845b08b2)))) (q (q (q (w 0x3fc0ea80830f36 0x17540f7879708be 0x1d1c0ce845d08b2 0x1dac0588b4a88bf) (w 0x1e8c44b82b70542 0x1e6c14587890a5e 0x93c07f83e90106 0x2c622f84db10a6)) (q (w 0x117422c84d703dd 0x116c22c881b033a 0x29ec1878104849f 0x55c24586cd157a) (w 0x3fc012813902a2 0x1c8c12787970baa 0xccc19887470162 0x67c0cc8759089e))) (q (q (w 0x1e6c1458789033a 0xac4041c2470106 0x416601870a8163 0xde20ccc8410871) (w 0x17ec18e419d82ca 0x1a345a18438833f 0x93e1508442848f 0xa2e44e871707bd)) (q (w 0x1052158c0830669 0x20c20543318106 0xcd604188d68667 0x23ea1bcc083122d) (w 0x20c006440b8106 0x2e041800a801b 0x15f220ac0830d81 0x20c20844438106))))))) (q (q (q (q (q (q (w 0x113e04189328823 0xeba22cc08313a9 0x20c33143af8106 0x11760418a3c88b7) (w 0x97a22fc0831285 0x20c2ed425f8106 0x13a604189d68917 0x1cb2279c0831551)) (q (w 0x20c29845578106 0x100e04184028a63 0xe7a2bbc0831251 0x20c0b5439f8106) (w 0x15f60418a4082d7 0xc20e7c083039d 0x20c10c40318106 0xb0604182c08433))) (q (q (w 0x108a2eac0831719 0x20c54a44238106 0xe6e041839a8bb7 0x2b9a331c0831675) (w 0x20c1e546a38106 0x1ac604187ca8797 0x1f1a2e8c0830ba1 0x20c1e646c18106)) (q (w 0xb9604182e4879b 0x1e7a13ac08304e9 0x20c21446cd8106 0x1bae0418b228853) (w 0x212386c08316c5 0x20c61b40858106 0x20e04182428e33 0x1cf456382d90145)))) (q (q (q (w 0x31c24881d103aa 0x18e42bc85e10252 0xc842e285c90fbe 0xad43b042438646) (w 0xbe422d852f053a 0xc1c05182d70506 0x1d82051c1a30866 0x3f42ef42838a5e)) (q (w 0xc841f1875501f6 0x31c094859b10fe 0x28c12188010e7a 0x744400873d043e) (w 0x10ca051c243043a 0x138406380050a5e 0x18dc2d186470252 0x1d8c25089090c7e))) (q (q (w 0x200410f873d0146 0xc9c19183210486 0x28e11b8329064a 0x45207dc3210ebd) (w 0x2c435341158642 0x5240a086870eae 0xb7c4d640b1828a 0x4541f7894a843f)) (q (w 0xd241c2875711de 0xadc3608429098e 0x20845a9851d0ec6 0x1d5423d851b0b1e) (w 0x662121c4d30762 0x2c2ef41998642 0x1b1428f8973001a 0xfa41f783f10ec6))))) (q (q (q (q (w 0x1d5c34381570332 0xec43aa840b073e 0x1cf216bc3ab070a 0x254c3e2872703aa) (w 0xf8c24880c703a2 0x28ac302887f0c72 0xec43aa83230642 0x24b4225875b0ea6)) (q (w 0x177a16bc38505ae 0x9ac22d8a0b03ca 0xc96225892d04c6 0xfa41f7845f0ead) (w 0x66c0f7849f120e 0x18bc34f852d0e66 0xc843b182e1064a 0x1cf426983b10eaa))) (q (q (w 0x7be2258243050a 0x112c0f787bd0ba1 0x5e20f7c4d30762 0xc3c39386e10162) (w 0xec43aa85651822 0x28cc37040b189a6 0x5240ab83b51112 0x51c23981d10e4e)) (q (w 0xc8c19083ef0c76 0x51e17083b10eaa 0x15dc09c84ef0d89 0x51c3ab843f088a) (w 0x7bc3ad80b10ec6 0xc843a982850e7a 0x1d8426983b10eaa 0xdf2058c2d70486)))) (q (q (q (w 0x1ee41c287630c12 0x1d741918321087e 0x51e1d8801f0162 0x6641f787b90ec5) (w 0x51c3ab838f106e 0x1d743aa885f003e 0x5f413483070162 0x51e5dd83b10eb6)) (q (w 0x229c484844b0eb5 0x203406383e30c26 0x1d7419183210866 0x51c13483070162) (w 0x51e1d887550ec6 0x115a0abc46b0b05 0x1fa42ef85db05f2 0x6fc0a38157076a))) (q (q (w 0x160c18382690532 0x2b145898726828f 0x1d5407d86130c0e 0x1d4c0a3873d0762) (w 0x1f544f341998642 0x1b143438617047e 0x31c0ae816307c6 0x1d7419089f3026a)) (q (w 0x1d540a3873d0162 0x664370830f0762 0xf8c06389f2826b 0x1d5c3e1860510fe) (w 0x1d4c1d887550642 0x66437080b10eba 0x5740984135826a 0xf8c06886c5018e)))))) (q (q (q (q (q (w 0x21fc07d86e1061e 0x4d402983830c0a 0xec43aa83210ea6 0x1d820ccc1470e7a) (w 0x20dc41d83d70f72 0x4543b188ad0d4e 0x1b1418781990eae 0xfa406380d10dc2)) (q (w 0x21fc1ee83e301f6 0x4d402983830c0a 0x1d740a3873d0ea6 0xc841d887550162) (w 0x1ec05e831e8163 0x182c2c287d5047e 0x1d7203dc3210706 0xc3c03d80bd9206))) (q (q (w 0x56c3438391124a 0x4c402986a70272 0xc3c19089f3115a 0x38406f85de80f7) (w 0x1ee3ab875300f6 0x182c022805314cd 0xc3c19087c3046e 0xc3c05e8af30e4e)) (q (w 0x1f0c4f18510817b 0x1cf416f89b70eba 0x5441908753017a 0x1ee3ab807b0d8a) (w 0xde205ec2df15ed 0x3ee2ab8355069e 0x31c06687550d8a 0x1d4c03288550412)))) (q (q (q (w 0x1b840a483210e7a 0x1d7208ac75700f6 0x182c022823713e2 0x5241908ac500ca) (w 0xc1c3ab807b0dc2 0x28a08ac753022a 0x1d5c03d86e10292 0x68c5808a4e8147)) (q (w 0x1d741968419093e 0x28c3b088570c72 0x194297860b0c0a 0x1d6c2248753158a) (w 0x1b840588321022a 0x2acc27240a380f6 0x21ec31c86470922 0x1d4c3e1838f0c0a))) (q (q (w 0x14bc3b084190eba 0xc343ab83230642 0x206c23884db035a 0x1c9c05884850892) (w 0x56434341158146 0x1f0c02c80530eba 0xc8430587530706 0xc3403d86e10eae)) (q (w 0x28c39384db035a 0x116c11781e080b3 0xa8414082b5063e 0x14bc3b084a90e66) (w 0x1ec37081490162 0x136c0d6830d0eae 0x4543ad80a30e4e 0xa0a02cc0590faa))))) (q (q (q (q (w 0x1a1c3ae83a103be 0x1141178235046e 0xcd203dc0590162 0x1b1420483e70752) (w 0x1cf458e835d0eaa 0x2154063807b060e 0xe0c30585a300b2 0xc3c03d40a38642)) (q (w 0xe0c30580a30dc2 0xc3c403407b8642 0x19402d86e10d0e 0x1d4c02c807b00a6) (w 0x53c3ce868680f7 0x4e422085770d8a 0x1ec058828300b2 0x10fa02ccb130e4e))) (q (q (w 0x112c26b821b074e 0x98c0d5851280f7 0x28e22584d70a2e 0xeac03d89510561) (w 0x17c06c812880f7 0x16405a80ca8163 0x36622e843e8197 0x21b208ac01f0f71)) (q (w 0x4d607580e7060e 0x157a0a3c58d0e95 0x54618e82d90666 0x5fa0acc3a90561) (w 0x56c33a4199876a 0x242948a3682b7 0x14b20dfc30f01be 0xd4c0cc41e18896)))) (q (q (q (w 0xac41b784b90cf6 0x7be26b844b0756 0xcaa10dc3ab0561 0x233432d8a05093a) (w 0x73431e8089091e 0x2c18180a3038e 0x135c463807b0a5a 0x28e40180ff0896)) (q (w 0x19411087f70c49 0x18f4392869507a6 0x68c284897b051e 0x65c13184830a0e) (w 0x12d44f988030146 0x231c01a825301fe 0x7940f6867b06e6 0x5fc01e804103d6))) (q (q (w 0xdbc0e8832f076a 0x1ec26b844b0436 0x1fc426b86fc806b 0xd4225821b06a6) (w 0x86c1b7819903de 0xd61d884d70896 0x1640958b31024d 0x66611489c88147)) (q (w 0x77c0e3ca470a55 0x6660cc85d0839b 0x59c20f81c90181 0xfc4fb41678156) (w 0x7b426b87ff0896 0x4f45a28822807f 0x12b20e4c7b50dde 0x43c13e81e586d2)))))))) (q (q (q (q (q (q (w 0x2d1438a81c903d7 0x6dc2cd866f0b26 0x10c436887b51202 0x1bbc09487c90bc2) (w 0x178421881c90402 0x72637781290f92 0x7be2f0883f138d 0x20fc2cb866d03d5)) (q (w 0x7ae1fa89c70c2e 0xf8404983610695 0x165c41f810f021a 0x7ac2aa86770cda) (w 0x7942aa409387ea 0x164c337810f04fa 0x17404981270b36 0x3fc118806500c2))) (q (q (w 0x10c40db822f03d2 0x72402981ef1202 0x1c543da8b4507ea 0x1dfc36886ef090a) (w 0x43625480fe8127 0xc7418d81b70131 0x22fa04cc7d50af6 0x95c476410f845e)) (q (w 0x12a431387c101a2 0x1cc21c858d028e 0x1e3436887f5091e 0x304c09c815f026e) (w 0x244ed830f0cae 0x51e05283b30efe 0x10da0afc1ad1051 0x3ca0a6c7f5029a)))) (q (q (q (w 0x6b440b40f38542 0xafc0df815f03cb 0x2bd43c6415f861e 0x27ca0f4c6d10efe) (w 0x24052810100e6 0x52c06882bf0f82 0x57c3bf86b50da2 0x276a0f5c3b3028e)) (q (w 0x7ac0b181ef814a 0x52c3f6861503d2 0xafc0a386b50f82 0x57c36880d1061e) (w 0x2fc20afc3b30efe 0x1d2c078800905b2 0xd145ba41e982be 0x8e421289a90b82))) (q (q (w 0x1f7c4128221029a 0x7a418d85e10bd2 0x8c429487f50ede 0xa840d188a5119a) (w 0x4e402981fd09fa 0x2bcc518813701fe 0x1ad41d9877f0f32 0x1d2c18580f1028e)) (q (w 0x51e02c878d02be 0x2bcc51887e5026d 0x1d2c18580f10012 0x3fa0a3c14702be) (w 0x404349814d8612 0xb840a386ef0d62 0x51c377874b0656 0x1e04452415f8766))))) (q (q (q (q (w 0xa8438c81690bf6 0x3fc27e81fd0346 0x57e0a3815f0b1a 0x7a600480e71801) (w 0x3fc2fd878104fd 0x29c25441eb8dde 0x1bbc19582a103d6 0x62100c3b3028e)) (q (w 0x16040e985670f6e 0xb743b7865b0ade 0xc2413c82a70b3e 0x3fc2fd81eb15b2) (w 0x1c5404882010e66 0xcac3a5877f0f32 0x1ad41d981470dde 0x7a420e80590d26))) (q (q (w 0x2134358815f0f6a 0x660af87b5083a 0x643a681390d45 0x59c00e4019828e) (w 0x3e407f401d883e 0x1bbc5a3858d0126 0x2460a3813d0766 0x19c4049c10101fd)) (q (w 0x4f43778b470392 0x1ed41fa8b45028e 0x3e636883b30efe 0x1dbc07c856d0125) (w 0x2d1c36880910e96 0x51c09e83b30dde 0xcc400c8b450f6a 0x3e61d680d90123)))) (q (q (q (w 0x10fc3b7838512c5 0x4f407c86930122 0x51c3778019168e 0x2c406540198766) (w 0x1642b84091824e 0x4f602c857281f3 0x17da0afc0590801 0x164430416780b2)) (q (w 0x7ae02c85f883d3 0x159a100c0590b51 0x1642b5422180b2 0x8e602c88b08453) (w 0x2b520c5c0590315 0x164012423f80b2 0x90e02c8b02804b 0x12ba129c0590c1d))) (q (q (w 0x1645a7425780b2 0xb602c802c84c7 0x772140c0590849 0x1641ec41dd80b2) (w 0xa3e02c82cc8507 0x1bfa166c0590b29 0x1640ff42d780b2 0x4602c801083ff)) (q (w 0x1fa181c0590ee1 0x16408b407f80b2 0x45e09a87c480b3 0x2e8c0a480e30ddd) (w 0xa7a09ac78d0352 0x6a61838269101e 0x3012190c1250e2d 0x1bac220432397e6)))))) (q (q (q (q (q (w 0xc9e092865a864b 0xca637683090d21 0xcb6402868f00cd 0x1d2c36882870d25) (w 0x1bd405c86bc850f 0x1e4c0a486f48173 0xd1615a8722866b 0x1c8a1a4c0ed0aad)) (q (w 0x89c17b82f30986 0x1c8c1038226869f 0x45c1a782af0566 0x4940a080070d76) (w 0x1a840ab8750800f 0x9a425441178ea2 0x9fc12185f082af 0x293c35d843d016a))) (q (q (w 0x45c4d58533056e 0x31c14c87210542 0xbdc109820d060a 0x3fc18382690336) (w 0x244a0cdc2d9057e 0x6ac391828d102a 0xd120d5c2690e22 0x66c0d581170512)) (q (w 0x9a414c4117857e 0x1940be419b860e 0xa842c181a30fb6 0x45c35781d10336) (w 0x55c183826901fe 0x3d4078884a822f 0x45c078c6f50866 0x45c00380f0822f)))) (q (q (q (w 0x11e40b38632800f 0x11ec04181cc81e3 0x1ec0918c7e822f 0x51637a8145000e) (w 0xa4435d85771641 0x1bd400381230282 0x9242ad415780f6 0x3fa0bec30d035a)) (q (w 0x1c1d0817d02ae 0x51434c400780f6 0x8842b74007800e 0x5260a486de828b) (w 0x1ff20abca930a25 0x2ca0bec3ef106a 0xc7c53582790676 0x66e2f0861d063a))) (q (q (w 0x9fa0d5c7cf0e65 0x1754150888900a6 0x6b4077822f053a 0x736126829281df) (w 0x1642ee818705e1 0x2dc1f783ed0502 0x61c4188438830f 0x2ec18f831b0476)) (q (w 0x168c05887fd0256 0x139c1c7813f0faa 0x95c2714187871e 0x81e30586511456) (w 0xa8c05d87d305e1 0x1f542d1831d063e 0x16640934207840e 0x4f423c80d509ca))))) (q (w 0x81c0c281890196 0xa0410085dd0c62 0xf441f783f107da 0x18c02f838f07aa) (w 0x26c2ce4127830e 0x9b8152 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,60153936233633231935652183663821709326),(2,4427691501835755520039),(3,76171218979794939540373618),(5,98967590600843),(6,98967590600851),(7,80274013634576),(8,20771215915287549316615125856023732241),(10,11143157505202449629224),(12,131956496031856),(14,8301755495431609147536),(15,14832844914),(17,5111781306086415294320222111416352),(18,309519165923802827065821356064),(19,15100739608),(20,100957481266341228285911116),(22,1072086298937728802744458010638),(23,129206643695786),(24,986391134141218973),(26,1925234),(31,76171182131327397178466418),(34,15975736078153105539086),(36,53199119357152700186869899),(40,9334975834338937225364),(42,1630431714076123171),(43,8892186423675612962958),(44,16617317561419300461217300369379508230),(51,86871888756769),(54,14508844018487257410486286),(55,1504246261308710929),(56,86871284777103),(58,91280762281330790067724330),(60,131956228104336),(61,129207717544050),(62,4169401058206027087886),(63,14315123814493904920648),(64,136905372598445),(65,136905372344495),(66,4300328926383309274431919636971656),(70,4543774787473436241304043255873672),(72,8296213657101981575848109505986585),(73,270248416322519066),(76,1072090532096617398152219410464),(77,86742383137415733195227155),(78,321263112565330333312722423503567937839244),(79,11142090152090762821673),(80,116560313385109),(81,1002817873374779577945752330262),(88,10551947481160811274251),(89,36271648728984866989113378),(92,792357793299152848533095448606),(94,1414162721943052317),(97,7383589410300383433029353218596896),(100,6125535305539773151177804836323362),(101,15089589791725851959306),(108,123709823811729),(113,102815008792729),(119,57430618056794764696870938),(120,36271648855100501573304360),(121,6826047434801738416142),(124,1823976541990764550),(125,129207314391194),(127,1425454),(128,788162924098355226),(129,4462669911486872350414054800654482),(130,1008893187748610081),(132,8043618172539877081231),(134,1458222),(135,6530417643912165589006),(136,9335106464018911838355),(137,4746638510285410789952951438008334),(138,139104932806770),(139,76171514199761012607025267),(142,1135026959375114318),(144,63145672574335193950828466196945133666),(145,5111746641951926574232988585156640),(147,1338198536159003224004984818363391812720386073),(150,11142617126028152455182),(153,8080529676185585721483),(154,1080987068421505057),(157,75264524664628514315952243),(158,1841990940500246534),(159,3579078221848289452046),(161,139103321694353),(162,247603725516224686323537100806),(163,131952066846832),(164,837756398619541537),(166,6419737171222832824337),(168,11807055747636907081760),(171,8781708636060934045864),(172,1794252),(173,10671595665),(175,307039356319764441765379637276),(179,1824012830304206920),(181,15100747921),(184,123155503128600),(188,282282671080404632231871774751),(189,34155991763780352531103776),(190,309514329630138465305336471566),(191,11476811914),(192,12013682826),(193,15234908298),(195,18777373921610175839444922680872214542),(197,282282669936616426020131954722),(198,14905419600110310195234),(199,11342594186),(200,11611029642),(201,12147900554),(204,9335137999664885547226),(205,68457675951881792415281924479077597216),(206,66496713050082214595928203),(207,11806997166751857737760),(208,23757471843),(210,161630893957126),(211,132502493798545),(212,1532018),(213,1482927),(216,981871590654828571),(220,9335124487216131956941),(221,91284746278112118821732358),(223,95668183212179),(224,11208425609),(226,7674566194176168411276),(227,76171514159228618242392179),(228,41875550036765931051064911796199702542),(229,9150666055327558344870),(230,132505111175313),(231,139103321710737),(236,1117015863494377505),(237,10994736881380184383498),(238,1022662088029581465168818470943),(239,136905372598448),(240,9298276035061899214962),(242,104466088321139),(244,1747451636638908488),(245,1837523629186318408),(247,10738720915),(248,7047376899518938349706),(249,589331096188585190322248999078),(251,1139547611097563361),(252,86871888822305),(254,12550865043),(255,5821299173575732080023232848306202),(256,1769969634775760968),(257,168798831366707087146609856049046196846620),(258,139104932995150),(260,3357640720225304567822),(263,594274089530533616215502471304),(266,557105359801759038414996586510),(268,1139513521337524363),(269,1671282),(271,2176931996571732779034),(272,1751918947952836614),(273,4169432579003828789280),(274,131946630225967),(276,1769933346462318598),(284,15089702383366206349318),(287,4464593983436990316591),(288,139103321940141),(290,1504246261308842015),(291,871585958248666644077842006032),(295,1121516163781517369),(297,14351832620417824284678),(298,16711614630),(299,37480722275694266527842348),(302,1378164161628233746),(303,102816351092904),(304,309519165923762285324668370958),(305,15052993577442286829597),(306,481935743771074574),(307,129758144315435),(309,12013690994),(310,8634058098081557733406),(311,12987070831177367224352),(314,123709756219537),(315,1116971880478400527),(317,1058448728716075162),(318,14020966716625668972576),(319,2066251526631850197006),(320,15052993577442018426905),(321,36271464338120168576712728),(322,1974459),(323,594267439663627343127797555214),(325,7018337712351167314936071830855711),(327,15053052125886106181711),(329,132505111232681),(330,136904768766143),(333,66496823744058005826723980),(342,34155069241904340769439775),(344,1736908),(348,9335174029561348718773),(349,13577366650333239713809),(352,15100780697),(353,70729171056983362579579052),(356,94904624852840169098043423),(358,279804675603033005058632851490),(359,9335110971469044637869),(360,4868357704340248473414348109504538),(362,2176968025368684634138),(363,1010265462141132823407404638240),(369,11585073224685896048666),(370,139104932864114),(371,9335133469124001595504),(385,130869909533786226404089873),(388,2213820975621899239441),(392,594281949282553213166121910314),(393,96722109187342873920225336),(394,109417084915129649931599914),(395,10994750418568285085706),(396,102815075917963),(400,981886983817388059),(401,102814739865633),(402,132506251952285),(403,72540862050863253211570202),(404,579403696268572454282546380826),(405,8855419042361449373723),(406,86871082541087),(408,16980386013),(409,16980353243),(410,1135030262003892257),(411,56826413324833400894414988),(412,7464223873909382364845528995692578),(414,279801350429790208583092281358),(415,34156139337725794039750688),(419,1657386792527724591),(420,120410080518283),(421,262466865186225991416331452422),(422,12175328519691929477130),(427,128657491894475),(428,99516541018265),(430,10551803340134145040398),(431,136905372336242),(433,1139534414742790297),(434,1139543212647850033),(437,4746638510285410799007433988112416),(443,138555177181299),(461,9335173996571838972018),(463,132505379938449),(469,1745010),(471,120410550648986),(472,1794162),(474,1204338),(475,14698045554),(476,119860995702899),(477,123709890478110),(479,827020117424760866123944001550),(480,37782510941179011878223904),(481,4169319978016350355473),(484,1139547611096924190),(485,1085466478256726191),(486,136902889373845),(487,123155906756641),(498,13577366650333239574575),(513,15101305051),(514,1013430326440222859),(517,132506252378321),(518,66196547657538609962229900),(519,9335169526510470668403),(520,14832853149),(522,1139547610761879756),(523,9298240005718076661856),(525,47757882807313449827516448),(527,720662262310920328),(528,1080950778497736734),(529,842266600082219147),(531,100954161428872561898938382),(532,1121528812326420594),(533,1013396787845799966),(534,102814874558542),(535,134704805331059),(538,1008926173902356513),(545,9335174029561348980940),(548,15705333875),(549,15772442738),(550,270241818246070289),(551,15101198493),(552,9298240007917838418058),(556,16980353181),(557,98968060395688),(558,123709286916241),(559,132506252443860),(562,136905238184103),(564,15101296673),(569,4612231007314788188192),(570,9298167939323516395550),(571,67707963308071667656384545),(576,1121528814340014249),(579,1507374),(581,842266600082219162),(582,86871620321313),(583,131956428898385),(585,61057211016662830317445259),(586,4746638510284377502080940688752654),(594,139104932921525),(595,1121520016501768337),(596,1458351),(597,13577366650333038239821),(600,1441184319908610073),(603,123705729630353),(606,37782289436121743336136718),(612,1135039063399415980),(613,1080943082922696719),(614,9187577489144211177504),(615,1360149213027319846),(618,12987503185538090393632),(620,8265123215508995792923),(622,1504264403250454542),(623,111234162421339913628229664),(627,237499880955918),(628,139104060145821),(630,12550865062),(632,16712007833),(633,98967590625448),(634,991347),(638,12550717587),(639,9150296712870456139806),(640,134705409581170),(641,1080987620392738960),(642,15235178610),(645,37782510941167465194053646),(648,175929444237344),(649,8781708649256550039720),(650,1302574),(652,136905641074802),(653,136905372377202),(654,16712081577),(655,1139531664151781490),(658,896341435004942173464487870513),(659,626472622134709627167352127603),(661,1135044010866016371),(664,1139513521337483403),(666,1022604971449958754996294475818),(667,1139547610761887858),(668,1135044010866090099),(671,86446239720557494717898774),(674,1139547607271809138),(683,120410080518298),(686,1139547609687883890),(692,37783101309053563100954672),(698,15089887040847405711394),(699,15101304989),(702,1139543212648177852),(703,111232981865750740873904160),(707,136350045986846),(708,104579020093099399841538122),(709,9335169523761758765171),(711,136905372639346),(712,3318043),(720,3394610754722914844686),(721,3547423),(722,14647165183078376472610),(723,1008886590544625697),(725,11585037196439035723823),(726,26307657842),(727,4612122917622981582862),(728,3186983),(731,3350823),(732,11031603344631304355874),(733,3219755),(734,97022716900882642953830431),(737,4169216388078565064718),(739,3481903),(741,34155991687194967395319822),(742,74957828291418468139728920),(745,3383611),(746,98967926169768),(748,1711498158918041660),(749,98967590600871),(754,5111761499046967445950728801353744),(757,4169432579003828797472),(758,3219811),(759,981886983951990811),(761,4868357726706556795462998198312986),(762,27381399666),(765,131953073455153),(766,3219787),(767,3318091),(768,1139539913106366621),(769,12765628834200219508767),(771,3481935),(774,72845455256526777952116878),(776,539789007449265794708884676622),(778,3514715),(780,1139543212648366288),(781,86871217618974),(785,34156139337732942140399648),(786,86446239720617418101612558),(788,131951194357872),(789,36271648728982117673140258),(790,9298212975317508284491),(795,3383659),(796,3416427),(798,67707963312575267686416417),(801,2292179709580933188938399540838431),(802,85771705991196),(805,594278924532484454831289090080),(806,136349240868984),(807,4868357728522675850199276651282458),(809,92919471218833),(810,136905372819570),(812,128652659474538),(814,2039977),(815,1139547609687761010),(816,4612100399624844886045),(817,1139543211104501917),(818,896334481762684743156805001246),(819,1441184320109936669),(820,1008893184392421391),(821,911200040096166663786538475568),(823,3416445),(824,1080950779504091151),(825,16712016025),(828,309517351944682996629378424861),(832,1053946778960117907),(833,1080983763846643793),(842,138550948626493),(845,855786194923044979),(856,15100780689),(859,11677868081),(863,123155772473377),(864,1121528810447405224),(870,139104395993202),(873,8855274878243026100282),(877,4169450593402606714912),(878,138548934721597),(888,10604478497),(891,9187550534626455404724),(892,109412398870107956041179215),(897,9799024718),(899,5801323809674264364125649811922976),(901,123155101335648),(902,626446022704158281875865084041),(903,11585411053482290929690),(905,1116979579207491614),(908,15100805277),(909,1139547610761625714),(911,24181431311140196295327758),(916,85767141957691),(917,1053885197717987371),(919,37783101295536165739692064),(920,15089945614031377539106),(921,1507503),(922,71334740861516985543000203),(923,130875075059018910893596686),(924,1657386792527716369),(925,37783211921946417352228890),(967,34155991763778153507840032),(974,136904298463377),(981,34155733468823775514845216),(984,100949475383917387656323089),(987,131956160462929),(988,139104932823154),(991,1053921485226065969),(992,1080966175620202557),(996,3383583),(998,11621714496409299034126),(1000,123155906789409),(1001,10551947470165694996502),(1002,3547457),(1003,1139534415481356442),(1004,2039961),(1006,8264979067335235330075),(1007,3383599),(1008,1585320401054597151),(1009,29319698112917294823981070),(1011,594245071879327059109264850984),(1012,139103388999794),(1013,2213825487468602114080),(1014,15791268644013885095962),(1015,1139544862318485724),(1016,136904365744242),(1017,1441214006924009504),(1018,8855419025868775497821),(1020,1080949679992578107),(1021,3854051536172906021503174416007182),(1022,10551947470165694996494),(1023,129206173646962),(1024,11142315338119512449038),(1026,123155906691105),(1028,12766128769494193651771),(1032,14508844018487257410519054),(1033,16643940430),(1035,104466088247411),(1036,14508844000472858901004302),(1037,15571108015),(1038,2213825479221526577166),(1039,12323280812588690702415),(1040,139104932921458),(1042,3514721),(1045,8855450585153309638771),(1046,2213825487468333629454),(1047,136354072518746),(1052,1932159145617358880),(1054,1135011022429913265),(1055,3383643),(1057,3394610777814538207261),(1058,3416379),(1059,264946674421302480245042307089),(1060,1860030631870980113),(1061,138548264124540),(1064,4464621025927287398432),(1066,2914918847612801204238),(1067,3547439),(1078,12751880330),(1079,1117024664151253160),(1080,9335137999664684073165),(1081,176476985614350),(1085,3383631),(1087,3416411),(1089,16980582581),(1090,157785287942158),(1091,9335137981519990489233),(1092,11745443982),(1096,2066251526631850164238),(1097,131956496572573),(1100,3481969),(1102,1135030266030686301),(1106,2066251534878657216526),(1108,6494024117452704669832),(1111,833263249520951440),(1118,11142315338119445266446),(1119,2213825487468602064910),(1120,1008926723725811808),(1121,9150639005139001606187),(1126,131951059410991),(1129,16711614569),(1130,851282596235452572),(1132,136351858401432),(1135,16710967353),(1138,7010483411371519254667),(1140,15101173920),(1143,123155504037921),(1145,1441220608355901472),(1146,1139539913039519898),(1152,1441220603993653277),(1154,14315123789751940145186),(1161,1949883),(1162,1121531012557824185),(1164,70427603630808318149271692),(1165,104576695564622343550132250),(1170,3579064711052628934688),(1174,16175087785),(1175,12987052816778052313120),(1176,1058466873409265803),(1180,1585381974309830688),(1184,14905419600110645796898),(1186,13577312604388260962351),(1190,3579082731498519134234),(1191,139102986313901),(1200,129203220455454),(1201,2951834853758357159953),(1208,1441220604195110944),(1209,1139543211641249949),(1214,1013414380434563214),(1216,16711614581),(1218,15089999657227509891106),(1229,14020088509751939129436),(1230,563013731203112989),(1234,123159329726608),(1238,2213875027614258954266),(1243,1974431),(1245,1445724207648178236),(1246,13577366650333239771216),(1247,1558314196654317597),(1248,1925310),(1249,1441220604195176480),(1261,10738720922),(1264,1949855),(1267,1441184319573041169),(1268,1925279),(1270,16712081634),(1272,16175161534),(1273,10671571086),(1277,9335124487215729164461),(1278,1139531115805270173),(1282,86871082655759),(1283,13577312602188029493265),(1284,8855274911783164182555),(1287,1657386792527921199),(1289,837768498281513018),(1290,810742502202261534),(1291,8892186424225972961446),(1293,71939720199083128163524777),(1296,1008893738108059706),(1299,1139543212648366256),(1301,1504261105521393743),(1302,12322906976431257542670),(1303,855771900802211987),(1304,102815075917971),(1306,87420973490319),(1311,8892141388779454971934),(1313,990912328102027403),(1314,1058466873409249419),(1316,12987016787981905813536),(1317,8892141388778314014750),(1325,32342123247850964247633937),(1326,1139544861982433437),(1329,8781505959783715618955),(1332,123709756276893),(1333,12987016787981637378080),(1334,3579082725449796026397),(1347,1116991675178483832),(1348,1558304301049831450),(1352,981870485908709403),(1353,124806650757288),(1359,86869069873182),(1360,136904432885932),(1362,810742502202212376),(1363,1053941280395296874),(1365,98967590600782),(1368,1008926170479853643),(1371,1008905284121591904),(1373,225322920576877649162462814222),(1374,810742502202146832),(1375,24181431311148993462222862),(1376,87971601727633),(1378,1504245711217483807),(1379,1441214007192444960),(1380,1621361843598065703),(1382,23878056036510077672480790),(1399,106390084321065885076029457),(1401,1433759),(1404,3579078221850168655901),(1410,13578425000094364835885),(1417,175),(1422,86441553765684210439553055),(1426,1360130521329647633),(1429,14020088509750865256508),(1433,10551893420373096783894),(1438,2914855805465093472273),(1440,34155991763780352463994912),(1448,1585388571379499040),(1449,16712081592),(1450,309517351944682983435171766286),(1451,130857051865257),(1454,792372901218956279758641651726),(1458,96723363809133159824875552),(1459,120409073868878),(1460,136349106462736),(1462,66498483964537087903039633),(1463,139104932765880),(1464,166029410197518),(1468,136354475171936),(1472,810742502202245148),(1473,1080962878159519856),(1474,539769061058762446553242501160),(1475,9298212975316300472413),(1476,71637008782007447731953696),(1477,32342344752912628957028366),(1480,708167595791306957863470358560),(1481,9150639005135377129515),(1483,6369300612288459074867893543829551),(1484,91282533294843413626478606),(1485,8855491099955487432747),(1486,41875550224941885146564326238527291406),(1487,1860037229746282527),(1488,837756396002205711),(1491,981883686357368922),(1492,1135039063197065294),(1494,9298275991627162722397),(1495,1134992874514653262),(1496,9298239962829606887517),(1498,114857251103395480815124540),(1501,1925307),(1502,9298140900131283918875),(1506,708174246064032542235635736590),(1507,9298212957725321977899),(1508,136355548913776),(1515,120407261962387),(1516,53198934889711963091353740),(1517,1116971880478531599),(1518,15637610633),(1519,67706856377325905626931296),(1531,14698143899),(1535,123155906150433),(1540,1925295),(1542,4612231007314788180000),(1544,1974447),(1545,87421711761561),(1546,1564718),(1547,95662813470735),(1548,702641815480442913),(1549,1135030266232520908),(1551,11585361481450796834863),(1553,10671505546),(1554,98416962199694),(1556,990912328303599755),(1557,94907539740198321588387890),(1558,95668250337426),(1559,4169432579003828666385),(1565,131955624083568),(1566,264946674421302480245042307086),(1569,46),(1571,1558296054712459295),(1584,1053965468711075873),(1587,981871590655082529),(1599,1974318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2525002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e2054c941090d 0xf5412b4185816a 0x29ac21c894507a2 0x8dc01686270ca2) (w 0xe02103c38f00ca 0x762113c4270d06 0x9c356423b8a5e 0x9a65178bde8487)) (q (w 0x28c451088e50e15 0x14bc3a7428d857e 0xabe1a885568523 0x30f2159c9c10f15) (w 0x1ac424642f18726 0x5260a48742860b 0xc161e7830503f1 0x8ac11681c30ba9))) (q (q (w 0xecc52181048457 0x10443e8422d8fa2 0x1034158422d845a 0xf3c09c804706a2) (w 0x4121a2c8050fa2 0x4121a2c3450766 0x8b41a280ed01d2 0x102423440e98fa2)) (q (w 0x9d4033422d81d2 0x3a6074822d03f2 0x52c55282751579 0x64c0c8818f029e) (w 0x11120a5c3b30c8a 0x52c097803b075e 0x4e45fb8a690272 0x304c56088ee8297)))) (q (q (q (w 0x3a40a581390766 0x1a460c870a829f 0xecc0a786bf025e 0x4be074814b0272) (w 0x3dc0728c191181 0x3a41d9814b025e 0x394052810681cb 0x2b02074c13913b6)) (q (w 0x4e435f80e90012 0x7c207bc15b01d3 0x169c09c8a2f01be 0x37c07089da81bf) (w 0x37e07480f70272 0x38606f813911d1 0x4e422083c50561 0x2b0206fc0df01c2))) (q (q (w 0x111409c845d075a 0x1ac437840e18272 0x4e438c40e981be 0x19e06f80e900ce) (w 0x21fc301847507b9 0x3a651583430c0a 0xdc41ba829b0771 0x67408240f7865e)) (q (w 0xac460d83ad015e 0x20143e8813901ee 0xddc11d40f7879e 0x2941dc832f0746) (w 0x3a4630803501ee 0x10d40a483850a96 0x37c0338bff01ca 0xcbc3f783a281d3))))) (q (q (q (q (w 0x1c3207bc3b9085e 0xd2083c41f014a 0xbf400540f781ee 0x21fc2c4812f85fe) (w 0x318451583430c0a 0x41c082804701ee 0x194c074833508b2 0x20143e883850272)) (q (w 0xf3c5ff80e5086a 0x2db2074c0df00ce 0x2ac1d682b1014a 0x22c254807681ef) (w 0x29c08c8289107a 0x3a409c80c1014a 0x13c06f80ab0012 0x3dc1d684590562))) (q (q (w 0x7440240f78272 0x1bc406f813901ee 0x19cc29c401d81be 0x39400f84590476) (w 0x3de06f80670fa2 0x83400582890181 0x424043808b0036 0x3a409c811b0206)) (q (w 0x74082804701ca 0x37c03388050fa2 0x70c06240c181ee 0x22a062c01b011e) (w 0x2c41e82130e6a 0x4e415880c5025e 0x74082804701d2 0x2bc05680f7100a)))) (q (q (q (w 0x37c03387d10182 0xac4108809c818b 0x21c045801b0016 0x2bc062863d0212) (w 0x11c07b80c1015a 0x19c3e88805020a 0x3a406f80e50272 0x7606f8305003a)) (q (w 0x11c033c01f023d 0x22e00e813901d6 0x78204ec3b50209 0x201409c8085079a) (w 0x21401d87fe810b 0xbec00f8477008e 0xbdc179800b0036 0x20141e783b10116))) (q (q (w 0x7b43e880eb04f6 0x1ffa042c01d013a 0x2740f6808506a6 0xe7c01f4085803a) (w 0xb2c3ff803b010e 0xbcc005801b010a 0x4e404582fb05ee 0x201402383b1079e)) (q (w 0x743e8809d03da 0x2bc00f8476807f 0x741d883cf007e 0xac201fc7d1013a) (w 0x7c23b80af06f6 0x1f4404e80470762 0x21640283cf003a 0x2141c2823704c1)))))) (q (q (q (q (q (w 0x318421a81350992 0x14c24980ff007e 0xbec19a82f717fe 0xec4021801f0c7a) (w 0x201404e804701d6 0x23a021c7d1003a 0x6c021839f049a 0xbdc17980af0016)) (q (w 0x4e400f863d08ee 0x7407583b1079e 0x20143e8809d008e 0x2b417981188087) (w 0x11d42b48334810b 0x18f403282d905f6 0x2ffc00f8343157e 0x8bc1268385026a))) (q (q (w 0x2c00d88a9010e 0x78c0f3803901fe 0x31841d8843503a2 0x20140238085007e) (w 0xf3c3e8809d01d6 0x21a045c139003a 0x19a043c01b06ae 0xec043800b05ee)) (q (w 0xfc042808b0086 0xec404e80eb008e 0x1f441e7801d0272 0xc41dc403f900a) (w 0x3ac0f18119015e 0x13417b8337020a 0xf3c00e8139032a 0xfe01f88050fa2)))) (q (q (q (w 0x21400586531009 0x741e787d101d6 0x2fa005c03f0272 0x2ac042800d0036) (w 0x4e4005810501ce 0x20143e883cf003a 0xeb4158400b807e 0x2c023804f020a)) (q (w 0x1bc2005c7d1100a 0x2e00581390e32 0x2c09c83190039 0x54c4be8aa4801b) (w 0x1cc0c9818f0322 0x28c4579830b001e 0x3e09c801d0016 0x3400780e10015))) (q (q (w 0xa341918130801b 0x2c18581390d7e 0x9a2007c00d003a 0x38c0b888ef02aa) (w 0x2c185800d001e 0x1252005c139003a 0x6dc04f400d8cd2 0x6e07e8530801f)) (q (w 0xc7200ec3330f71 0x104c365403f85ba 0x11e22581988087 0x1dda027c0f90b69) (w 0x2d5c43740678fba 0x21e1d98628810b 0x22e36582df0201 0x12a2047c22b0e65))))) (q (q (q (q (w 0xadc399409d84d6 0x7fc58e8092813f 0x1d3c36a82df07e2 0x1e8438e87830f22) (w 0xc8409287d10a5e 0x6b40d5808e8127 0x134c023408f861a 0x1e2c1f881fe808f)) (q (w 0x44c00187950d9e 0x166c31c88450642 0x18942cf85c716e2 0xa2a001c1250fa2) (w 0x21fc07f8003008e 0x4943e886250b36 0x59c054831c8007 0x2f4150827307fa))) (q (q (w 0x7fc49783f905be 0x1d043c186c90626 0x2dc400187790eee 0x21142e385e10c3a) (w 0x18942cd859f0f92 0x1f4460880ff00ca 0xe0498321024a 0x15e029805704ed)) (q (w 0x1eb4049c34310a9 0x2ae28587ba8153 0x6b402b89f10151 0x2a606d8057861a) (w 0x2a1a056c4b309d1 0xbf417f831d06ca 0x1eb2056c0ad05b2 0x2be3a780db1512)))) (q (q (q (w 0x178405780ad0155 0x2c742cd87c910fe 0x1d3c05480ff00ca 0x14bc3c1879103b2) (w 0x1492054c003024a 0x182c302802d0c72 0x24b423e8447158a 0xd0c28f89731426)) (q (w 0x1d1437d8749003e 0x3fc032800301b6 0x304426980a9008e 0x11c04987488157) (w 0xa4c12686908127 0x2a9c12283850722 0x1e2c00f851f12e6 0x167c303809302f2))) (q (q (w 0xc02380ab0252 0x304407f80650152 0xd413287488127 0x19c06d8bbd07de) (w 0x246c3a440ab80ca 0x2e1c60640bd8e86 0x2f40bc878b0f5a 0x166c43f80350246)) (q (w 0x19404980ab0252 0x2a40928c1101fe 0xb6408740938016 0x86a055c55f09d6) (w 0x11f403280ab097e 0x1df45d380ff03aa 0x11c28f89731626 0x602055c01f09a6))))))) (q (q (q (q (q (q (w 0x6ac13583cb14c6 0x6b418684d30952 0x5c12982c6817b 0x1f7c2e9853f117a) (w 0x2e1447985e10f92 0x264313892f03d2 0x75445f82330462 0x3fc03280350efa)) (q (w 0x11cc1fb83fb017a 0x1c14055878505c2 0x10d43c187410ef2 0xc05480930eee) (w 0x14bc02b4003824a 0x162c1e3855880af 0x21fc05784b30662 0x15c07f8b1d0b36))) (q (q (w 0xa4406d80030a5e 0x1ac44df86d480af 0x11342cd8b6910fe 0xb8408080ff163a) (w 0x15c06d852f0f76 0x15e00580030522 0x24e16081ab0579 0x266269830d1436)) (q (w 0xa8404c86790d85 0x2b1204cc7490e66 0x1a1418180a98c16 0x1945aa86c30d62) (w 0x1b343a8809901fe 0x1d1437d87490686 0x266001805700f6 0x1c055c2e10201)))) (q (q (q (w 0x1e36680db024a 0xca4155816b004d 0x1b3409182e1097a 0x3fc03281790f5a) (w 0x49404c80db000e 0x1e001805700f6 0x4e419683a10889 0x1e0018125000e)) (q (w 0x319c0a082c10d55 0xc840804057824a 0x1ccc50d80930133 0x1ec02b84d3061a) (w 0x14bc366878505c2 0x1c3a080030f06 0x2cf4358868a8127 0x3fc03281d50c22))) (q (q (w 0x1b343c282e10126 0x1ec3be80570e82 0x1c00187830a5e 0x1e038869a8007) (w 0x5fa02bc0db0155 0x6b45318a17013a 0x24e12484d3061a 0xac204ec0031025)) (q (w 0x2ae269846110e2 0x2aac158824b110d 0xe7c05587e9125a 0x1a2426985650756) (w 0x1cfc60880ff14b6 0xc04e80470eda 0x1dd408e8472808f 0x75415582d48157))))) (q (q (q (q (w 0x5ac3b686c7004e 0x2ac3b3807b0d62 0x15c07f83090d12 0x17bc3ba82e10ee6) (w 0x27400181250e7e 0x2c0018765008e 0x11e18680848007 0x2160238c090891)) (q (w 0x139410e81fb0335 0x8dc32188990b8e 0x167c3e4871d071e 0x19458e852f1792) (w 0x216409808501fe 0x1eb41c782371879 0x204c032852f1792 0x21426b84db01fe))) (q (q (w 0xc148882f16f2 0x1a5c1c98962810b 0x26407f409d81b6 0x14442f087c9163a) (w 0x27435886d505be 0xa44409852f0f66 0x21641780850006 0x10dc19c83eb04ad)) (q (w 0xb41cb86270ca2 0xd2a04cc2370fc6 0x2c042409d87e6 0x1e3401a82d0810b) (w 0x2be03581828157 0x6b4399808f0396 0x1ea40bc80ff09b6 0x1d2c3b780ab006a)))) (q (q (q (w 0xc19583b50efe 0x5e462140ab810a 0x1dfc055807b0f52 0x214001876f0e96) (w 0x2f64288c428157 0x1cfc3a78743071e 0xe3c0cd84e4817f 0x31626d808e8183)) (q (w 0x38607f80df80a6 0x36c1a181790e3e 0x39604780fe81c7 0xe3c07180350f59) (w 0x298a073c7730f22 0x116c0c085610422 0x72c50d826b0a02 0x6ac25487af05b2))) (q (q (w 0x6b402b81010e66 0x38c07f84db061a 0xd406d838f10a2 0x72c13580ae81d3) (w 0x6b439984a9011e 0x193c0bc80ff09b6 0x49401a80e90f16 0x2fc073801f01b6)) (q (w 0x6341f58166815f 0xe5c29e82a9086e 0x3fc42887f3072a 0x144416e82db1626) (w 0x1c043b485e10c3a 0x97407c85ce81d3 0x174164823f012e 0x1db406280ff046e)))))) (q (q (q (q (q (w 0x1f4c0298013006a 0x3a43e485d30ffa 0x39c05787010ece 0x1a0c05e4013817e) (w 0x4e00987830eee 0x4a04bcc0901fd 0x4e05580850006 0x1ccc25485050395)) (q (w 0x2a2057c4db035a 0x3fc5d08237005a 0x1bec3a48343015e 0xc05581250e8a) (w 0x2a6042801300f6 0xe1435983630d9d 0x15fc15582df178e 0x2b1c3d689711576))) (q (q (w 0x5e411b80650fe6 0x22642f08b1301fe 0x1ec055859f0f92 0x2f605480850026) (w 0x2f458e80e10ff9 0x296c07f40a98152 0x1dd40a18b130d12 0x3fa05ec2e10e52)) (q (w 0x174c16381d5015e 0x1db405e85110bc2 0x494054873f0bde 0x4c03d80ab0006) (w 0x50c3454003810a 0xc8429d8785140e 0x2044156865105c2 0x1940ea802d117e)))) (q (q (q (w 0x1df458980ff046e 0x1de43b287410f06 0x1ec05580030e0a 0x230a001c0850026) (w 0x4e1638053018a 0x216229845509c1 0x532001c00b0005 0x2a606682df0202)) (q (w 0x1b542088a450c99 0x2da43a783b30152 0x1c06240a98a5e 0xa003c1ad061a) (w 0x176424d40a98152 0xe4522835507d2 0xfec21c40ab80ee 0xa0416b40af870e))) (q (q (w 0x2f605782a30aea 0x134306840d073d 0x9c4543804d82ca 0x2f435c85cd034e) (w 0x1eec17089c30156 0x2d7405682330462 0x19bc2e385e10c3a 0x135c2cd859f0f92)) (q (w 0x31c07f871d0f42 0x12cc1d4858a8157 0x250441640bf8826 0x31615382a3034a) (w 0x2094057805905ad 0x16cc06289c30bd2 0x2dc065822901f2 0x104452240c585c2))))) (q (q (q (q (w 0x2a1a03bc07701c3 0x59403b804d06b2 0x1eec06286b9034e 0x1b54055812b017e) (w 0x31c06680d701a6 0x1c743d08813024a 0x1362978c1101fe 0x74c2ff834d10a9)) (q (w 0xb1c18e894107fa 0x211416f82e303fe 0x4a43e485e10b36 0x96405e85cc80ef) (w 0x270c16282330462 0x2b43dd82e112e2 0x178430e80770daa 0x4a42cd87c9108a))) (q (q (w 0x204c24283db009a 0x304407f871d0f42 0x304407f80650a5e 0x14bc409874f0f22) (w 0x302026c0a90006 0xecc32640778c8e 0x2ae30582448153 0x2fe11b80ad805a)) (q (w 0x1e8438e87b3071e 0xc3407f852f00ca 0x204c02684d70aca 0xec4001404d96f2) (w 0x1da026c04d0183 0x117a01fc5e1007e 0x2a203bc4030752 0x100c00140e786aa)))) (q (q (q (w 0x17843e4835c81d3 0xb7c07f851100ca 0xf401b86d51112 0x193407483e7148a) (w 0x134073874f0766 0x1dcc03b87b30006 0x3042978003009a 0x230c39d403d8016)) (q (w 0x8c06684f90202 0x49429787bb0daa 0xac41d480028047 0x1e42026c003081e) (w 0x1a542978023175a 0x8e01e8291009a 0x13607682af02b1 0x2f44e140778152))) (q (q (w 0x1da054c5e10c3a 0x8e00180230a5e 0xd7203bc40f02b1 0x17843e485d30026) (w 0x1d3c06682df0a22 0x11e26d80468027 0x8dc01f87df0439 0x1e443d988c300ca)) (q (w 0x3fc38e87730e9e 0xf422480470a5e 0xc1d8800b0046 0x19411b802c8047) (w 0x24c07f40c181fe 0x5d426787148127 0x1b543e68b9681cf 0x19459e8b6902d2)))))))) (q (q (q (q (q (q (q (w 0xb8460880ff1186 0x100c03b84410f76 0x14bc3a78813024a 0xea424f858a80ef) (w 0xb8416d83390f76 0xb445f865105ba 0x19411b82ad0aee 0x4c07f88c30daa)) (q (w 0x1d3c03b87b3008e 0x14bc40987a10e3a 0xf401180030892 0xe00580030762) (w 0x210a009c4d10331 0xfb40f5402387e2 0x11e5cf85e0807b 0x61203bc9bb0635))) (q (q (w 0x101c02140e9816e 0x3ae1cc8c2e8087 0x2d4a076c1ff0251 0x2040ef8117115e) (w 0x74420d80fe81ef 0x15f4017813b05b2 0x289c1d2822f134a 0x4e25980130c32)) (q (w 0x49400981c701ed 0xe7a009c00308f6 0xddc30c85430a42 0x4e009800308f6) (w 0x27b2017c2e11059 0xc00980f78892 0x3f623d88208027 0x40e26984810851)))) (q (q (q (w 0x1bc12341058006 0x1f2443d88251722 0xc7c07f85e10bd2 0x4941af822f0106) (w 0xe1407e8b530542 0x20e0018013020a 0x2040e6851b0d81 0x20604180030026)) (q (w 0x204082c58f073d 0x4e00180130106 0x2814111832b04fd 0xa8460480ff0bf6) (w 0x4c24781250a8e 0x13ca040c00308e2 0x125c24c836d059e 0x148415884b908c2))) (q (q (w 0x270426b80810a46 0x142040c00308fe 0x9fc06383210142 0xa545028aa10fb2) (w 0xac460480ff0bf6 0xa8400989c1024a 0x150c29085230a92 0xa72028c0030102)) (q (w 0xcac2f94081861a 0x21ec1228b988107 0x1394328864710ae 0x20407f85fb140a) (w 0x286238812508ce 0x220c0d6830d0455 0x36c38f805309b6 0x1a1434586890686))))) (q (q (q (q (w 0x17ac07585fb0f7e 0xc23880a10542 0x68c40b40a18106 0x3fc50285c301d7) (w 0xa84092881b122a 0x15242a184490006 0x1441b580830142 0xc009848f024a)) (q (w 0x215c5b8802c80a3 0x1e09280068107 0x1ed438a87990021 0x212408e40118efe) (w 0x44272817b0c8e 0x123c07f85fb0bca 0xb841e140a18026 0x19c34687930f1a))) (q (q (w 0x2062083c7430ece 0x1414188a50176 0x10e41b3833b077a 0x189c32883470fc2) (w 0x179422980830022 0x3fc2fd80a1140a 0x123c0838533024a 0x206a008c0030026)) (q (w 0x1c00840a18892 0xc340f2401180a2 0xb6427487c080a3 0x1f9c1f585a0820f) (w 0x41c18d831d036e 0x12ec3e485e10962 0xe1c1c58b1d03ea 0x1d2c5c186b50ce2)))) (q (q (q (w 0x1a0c092832b0ede 0x15d414080988213 0x8dc13f82a70546 0x83c22c816e8133) (w 0x264029808d129e 0x17bc55586a903ea 0xe3c1ca87690e02 0xe142a58533024a)) (q (w 0x3fc009868308fe 0x4c0848003090a 0x3fc001847f0022 0x19c41a182088133) (w 0x4943b7874b0f52 0x23422c894e821f 0x20444d680530e52 0x17bc555876d03aa))) (q (q (w 0x4941c782370e7e 0x2f7404c80ff070a 0x220c3ec847f00a2 0x26408780030022) (w 0x1f640288bdd01fe 0xc00986831106 0x7cc2a08a5c8023 0x6b404580ef0102)) (q (w 0x1d0c26d8c09061a 0x30a040c47f156e 0x178427085a50c82 0x1f2432882a70546) (w 0x8dc408802d04fe 0x20407f86690e0e 0x1f6455b824303ea 0x11fc23881251106)))))) (q (q (q (q (q (w 0x1d9c3c387090e86 0x1e341c4878d00ce 0x4c00180110ece 0x1a0c084810e8023) (w 0x88403f84368103 0x20943e980b500b2 0x17a402e80610f92 0x17bc354827f0bc2)) (q (w 0x1fcc3b4873f0e02 0x4941c78397046e 0x1a0c02880ff0102 0x206001865d0fb2) (w 0x9fa045cc090141 0x22c07f8669046e 0x49404080670f1a 0x148c2a482a10026))) (q (q (w 0x150c29082b106b6 0x80a008c0030022 0x1bec3a586a5030e 0x2c72040c0650e8a) (w 0x152c09f8081110a 0x1b2040c0650fb2 0x8dc10380bb03aa 0x1dfc0fa878f0446)) (q (w 0x1c143bc8ba70d56 0x152c03280810e82 0x2063ec88830cba 0xa8c0bd85750079) (w 0x7d41ea83d1054e 0x2aac3c78223046e 0x1da43b787010d52 0x220c32e80810eca)))) (q (q (q (w 0x1fcc5e2403d8fb2 0x91430587d50b46 0x1643f0408180ca 0x1843e488250a7e) (w 0x9fc2f085e900ba 0x17bc35482370fe6 0xd6c040876f0e02 0x150c15085210562)) (q (w 0xf422984710a92 0x2aea01ec7d9024a 0x8dc25d834104ce 0x1e3455b800d0e3e) (w 0x1d0c3b3877700ce 0x14407f803d0cd2 0x36092865d1106 0x244398825b0135))) (q (q (w 0x1fc0f580590442 0x18c4a6812707da 0xf540c383d100be 0x4c008800c807b) (w 0x305c285400d8006 0xe3c3da874b00ae 0xb8402385108023 0x1dbc39f8775023a)) (q (w 0x463418011008f 0xb8402b85bd0a21 0x1d9c3bb87930f1a 0xa0435240598e86) (w 0x13942558731013e 0xc7a02fc6fb0e8a 0xcec059862b047a 0xbb437d853300be))))) (q (q (q (q (w 0x14c03e405f8a22 0x30426d805f011e 0x1f5444c866f04fa 0x10e431386210c3e) (w 0x1d043a8874b07de 0x305a02fc7450df6 0x1ed4033c17d00ae 0x37c3f1407d8efe)) (q (w 0xf43ec86ba80ff 0x15c3d2872100fe 0xfa01ec0db0a66 0x2c741e087c90e42) (w 0x14cc01e80ff046e 0x32c031812a807b 0xa0408080d70472 0x1de438287d90d56))) (q (q (w 0x18c12280fe80c7 0x21ec41287e1015e 0x14442f085e90f92 0x1f401e878505c2) (w 0x11c3b2403d80be 0x3402c8011007a 0x1cfa006c0130006 0xad42a2403d8da6)) (q (w 0x11e32f851f0736 0x15c07f86710b5d 0x206a02fc1250f6a 0x112c5a080ff08e2) (w 0x76c3a4873100ea 0x2c437c827d05da 0x168c31b866f0a22 0x187c0d087d510ae)))) (q (q (q (w 0x17b42dd86270c3a 0xfbc2d685f50872 0x1bec3a8873f0e96 0xc29981250e8a) (w 0x38c03387ae80c7 0x1adc1e04067806a 0x19c3ba405780ae 0x15e031805f00ae)) (q (w 0x80419d89bd0051 0x2bc1fb85ad0bfa 0x226441287e10872 0x17842f385e910f6) (w 0x1e143bf82e10a22 0x15c3a087790eca 0x45429980590022 0x360018013001a))) (q (q (w 0x186411783850159 0x11ec37d8745144e 0xa008cc1101fe 0xd4001801106ee) (w 0x49460880ff1742 0x3dc00140118e7e 0x2fa008c3b10022 0x49458980ff1742)) (q (w 0x1d2c39f86fb0e8a 0x460068011007a 0xe1405587d502a1 0x12cc5138619045e) (w 0x11ec07b8c1101fe 0x4e001800d06ee 0xc009820506ed 0xa64a782508027))))))) (q (q (q (q (q (q (w 0x2e0c01ec35513f5 0xecc26b88830c52 0x60c01e8a9280af 0x11fc19983b31106) (w 0xccc02b403d89ae 0x30ea02bc38f0cba 0x31c5ae88f5046e 0x1f5442b85a30252)) (q (w 0x4402b80ab0752 0x3458980ff00ca 0x5bc48c40578006 0xa4314804d0096) (w 0xe3c1d983331626 0x19743ec8385091e 0xc09283330886 0xcc5ec83268097))) (q (q (w 0xf9c504816f006e 0x2e6c3148351009a 0x68c12a4037824a 0x8dc11185cb0542) (w 0x2c4c07f8029006e 0xc19984430cba 0x11c4025800d0766 0x2c4c07f80650fb2)) (q (w 0xc0098057001a 0xde14a85648053 0x205a025c0ed0da1 0xa401b856308da) (w 0x4c00180570892 0x28245d881c88053 0x1360268086806f 0x13943d280830ca1)))) (q (q (q (w 0x15e03282370e5e 0x135c314806b011d 0x194070803680b3 0xecc314805901fe) (w 0x1214092848f071e 0x1e02c800680bf 0x3fc0328349006d 0xecc3148355000e)) (q (w 0x2aa003c485024a 0x8dc02b84530106 0x14407f8065006f 0x4c008805f000e) (w 0x12a003c00d0052 0x1c540928a091762 0x2d4062404b8f32 0x194026804a80b3))) (q (q (w 0x4c014805101fe 0x15a025c00d0022 0x14407f804b071e 0x12e014801108e2) (w 0x8c459987c90151 0x8445f80590466 0x1ed404386b505c2 0x19438a87991736)) (q (w 0x1441c7803680a3 0x206c07f84f100ca 0xa4003804b0892 0x4c008800d0006) (w 0xb3c4418aaa800f 0x270423f803d0666 0x27ec55085488053 0xd5437b84d706aa))))) (q (q (q (q (w 0x129426b83b30e06 0x30aa014c3330052 0x104401bc55309f2 0x12e014877507d2) (w 0x11445228baf006d 0x174c337804b0766 0xb8428885e10bc6 0x49426b80290eea)) (q (w 0x131455540298ede 0x16aa01bc2b90abe 0x17842e9853509f6 0x110c01b82d90a22) (w 0x75432e876f0666 0xde58980ff0eda 0x19ac1fb850f0599 0x11c45da8551137a))) (q (q (w 0x179c40d866f1132 0x128428880ff0bc6 0xdc3ba82e1004a 0x1da401484490eda) (w 0x4c00387010ede 0x1e008800d0006 0xd5400e865508a1 0x19741db87f10a26)) (q (w 0xec2008c4d70896 0x1c2a003c00d000e 0x1b2c02183b3148a 0xa842a4401d819a) (w 0x3fc11b801d04fe 0x127c20a401d9626 0x11c401e84e10372 0x20c32884d7003a)))) (q (q (q (w 0x2c4c07f8787046e 0x34c05b8144803b 0xa8c15382dd01ae 0x192c45f881100da) (w 0x1ab400e878b03aa 0x3fc3ec8669046e 0x1e1c38481251626 0x1cc4147401d8f1a)) (q (w 0x143428789bd09c2 0x105c40d855108e2 0x1c24604878b0892 0x178c33787670f0e) (w 0xb8428885e71132 0xc006801d0f26 0x1c009878d0e86 0x1b2c07d878a8053))) (q (q (w 0x4a41ae8801018e 0xa407f8669046e 0x14442f087c90fbe 0x1e3400e879305c2) (w 0x3400181250026 0x341d880070e86 0x135c0dc8158800f 0xfd427c8660801b)) (q (w 0x9bc3414013933a 0x2bbc3a5401d8876 0xa63a086850ea2 0x1d3c3dd89bf0f05) (w 0x10e10b8072806f 0x1a02025c1ad01fd 0x28fc07f4051842e 0x16653180fe80af)))))) (q (q (q (q (q (w 0xb0a02fc2171859 0x85c0884063842e 0x1ae10b831080cf 0x67a039c2170259) (w 0x85c0df4075842e 0x1fe0d580fe80fb 0x524040c0070dbd 0x23624f83388117)) (q (w 0xce2047c17701cd 0x14da048c4a105da 0x17a424f882509aa 0x1c6a04ccac7067e) (w 0x26416c855d1712 0x26e0ae84448133 0x16c1c9848906fd 0x1b8a04fcb250e72))) (q (q (w 0x28637386ef0132 0x2a63be82bb0d15 0x242055c0030b0d 0x1164300409184f2) (w 0x2c6522861a815b 0xc02059c4130766 0x157c30d88d50092 0xcfc1f4849f0766)) (q (w 0x1af40b782df14da 0xe040298a050166 0xe3c006803d094a 0x22c11b86e70dc6) (w 0x220c50a403d800e 0x12623f84590c02 0x129432e80ad1429 0x2be435e40498092)))) (q (q (q (w 0x21ec01e86e50092 0x8dc36c803f0fb2 0x1b8c1c788510de6 0x1c04586ef0dce) (w 0x2c435e403d812e 0x29241f483ff0766 0xf042f486e5104a 0x8dc01e86f512e2)) (q (w 0x1b8c37786e7071e 0xf604b808b000e 0x16dc11182a70029 0xf441ea8281000a) (w 0x158c2374049846e 0x1e3c1508471053a 0x110c1ad80490f56 0xe3c42884490666))) (q (q (w 0x28ac37240498346 0x21ec34e84cf0092 0x1bd401f87d90fbe 0x214411b80250de6) (w 0x1bb41c78c4303aa 0x1ba437186ef0dce 0xf404080070db2 0x1bd405086f28093)) (q (w 0x1bb41c7802510a2 0x1ba437186ef0dce 0x12462180070dbe 0x12628a803d807a) (w 0xa7a040c9e90079 0x68c029869b184a 0x2045c984cf043a 0x1c7411b803f0fbe))))) (q (q (q (q (w 0x124409852f0e9e 0x21b2040c03d061e 0xccc1f383b30076 0x24c42478b508117) (w 0x135c1d98451146a 0x57a04bcbf713e6 0x42c1de83670a9a 0x10ec21c84e3067a)) (q (w 0x123c5ce8173105a 0xf6c34d8a350346 0x11c427880850262 0x194431380970cd6) (w 0x27cc0458053008a 0x8dc01e830f17ee 0x2061d980810092 0x278204bc72b0e7d))) (q (q (w 0x286187869b08da 0x2a4404b87291359 0x14c3fd40ad8e7e 0x2b41c780a513e6) (w 0xc3c4e080a100fa 0x11427340a1846e 0x2924404873e8163 0x17842f4883f104a)) (q (w 0x2ce44e8695158e 0xf402480810141 0x28d446680448103 0x2f22050c30f00a6) (w 0xbc3da40b78102 0x14c51a808b119a 0x1d2c1878bf713e6 0x20e4044402f828e)))) (q (q (q (w 0x1fd406380330fda 0x28d40ad89f30ff2 0x51c187822f119a 0x123c26580b08113) (w 0x18541ef40bb8ede 0x1fe43fa80c70fda 0x2ec51a815b13e6 0x119c27881c10112)) (q (w 0x68c314802f0efe 0x1d2c18780490d36 0x2dc040803d028e 0xb84075882c805f) (w 0x27cc029808b0f26 0x20618787431182 0x123c346805b0161 0x2263c682370ece))) (q (q (w 0xb7c4d681d50565 0x222045c6cb09b2 0x1d0c040808b02b6 0x1e3411b803d061e) (w 0x2b2017c049005e 0x2144247815b0762 0x12401a82370ee6 0x88a040c02f007a)) (q (w 0x54267800f036a 0x2e4c01f85b70fbe 0x21443a7871d0bea 0x8dc01a8081071e) (w 0x1dd2007c049005e 0x1db40568025008e 0x5611b873f0ed2 0xefc01483c10151))))))))) (q (q (q (q (q (q (q (w 0x11430586270ca2 0x2cc0ad85e500b6 0x7c00a838f0132 0x8dc18783b1006a) (w 0xbc024803d001e 0x23342658c3c801f 0x8c368815b091e 0x1dfc3d48b9b0686)) (q (w 0x1dbc3a583b1006a 0x12401e800f005e 0x1b2c26c821e801f 0x1e2c0ea806b02b6) (w 0x1e3411b83b1006a 0x174c60f8296802b 0x1fac2f082a10346 0x75411b8ac70316))) (q (q (w 0x1d0c00a80488047 0x3e01e802f001e 0x58c5eb81331845 0x182c1bf4015861e) (w 0x1a141c9805b008a 0x1d22012c2370e7e 0x62a014c685013e 0x1ac438986bd05be)) (q (w 0x19fa017c6d90856 0x1b940178a0505e2 0x14bc1d88237153e 0x1bcc37786df0dc6) (w 0xbe6218003001e 0x540ad80370da9 0x2da45ed84dc802b 0x178443d883f002a)))) (q (q (q (w 0x204c11b87bb12e2 0x1b5200ac52f0e9e 0xb7c1a0878313fa 0xe4c59e8abf187a) (w 0x2e4c3d68b6917b6 0x1d3c00a89c1039e 0x8dc187852f1026 0xd61da84b6802b)) (q (w 0x1ec3a48343004a 0xc3c39f83b10e82 0xde4f4802e804b 0x310c01780150069) (w 0x57438c4035801e 0x174c0d1870e807b 0x34402d85e1105a 0x1a443be82df13ce))) (q (q (w 0x5d43f5403f8d9e 0x8e0ea82370046 0x19f43648393108d 0x2b401f802305be) (w 0x57402f4023846e 0x3c1d8802300fa 0xdc01a8023861e 0x310c0078015004a)) (q (w 0xf43e04015805e 0x23342658b9b117e 0x2f241d884b700f6 0x310c01780150032) (w 0xe7421f4015801e 0x157a012c1590806 0x1a541758331011a 0x1784151851105b2))))) (q (q (q (q (w 0xc8432887c904fe 0x2e84361802d0c4a 0x8dc37d87450dbe 0x311c04e83e2805f) (w 0x19403087650d8e 0x27ec0ab40358c4a 0xf8c37a83411106 0x1b9435e83bb0026)) (q (w 0x20fc162825b006a 0x5dc0e987c90ba6 0x8dc56389ad0bc2 0x157a009c1b1090a) (w 0x220c1988b810976 0x4c16c82df0d2a 0x14cc26b8025005e 0x1ac43ec80270cba))) (q (q (w 0x96012800e8027 0x1d043a483210429 0x1df2013c6df1742 0x7543e486ed163a) (w 0x8dc56389ad0bc2 0x1b240328214805f 0xbc16f86bd0d9e 0x9405680270362)) (q (w 0x310c35882370026 0x1ba009c00f002a 0xb41c980278c16 0x1d1436f873f0d0a) (w 0xbe50288cd0df6 0x135c22881830019 0xd62bb8a44801b 0xde22280790881)))) (q (q (q (w 0x3c1d980350019 0x1fcc46f84e4801b 0x2e4201ac5e10c8e 0x1db201fca050702) (w 0x3437686911092 0x1f7c43d803f1002 0x15dc3db80350f92 0x2814017803702da)) (q (w 0x543ec8013119a 0xc52006c00f1886 0x23c33281dd012e 0xe1401a87df0c6e) (w 0x17b421f81a1046e 0x17d4172807b003e 0x5429983b10b5a 0x36006800f1886))) (q (q (w 0x9a008c01100f5 0xe1401286930e6e 0x1dbc0078403087e 0x3462186710dde) (w 0x2dbc19880d88027 0xc6c4df82a10f6a 0x21fc35887c10da2 0x2c743e485e10b36)) (q (w 0x1dfc621876f0e96 0x3c00680150dde 0xdcc08340258026 0x224c22787b51876) (w 0x2334143807512e2 0x2c743e485e1004a 0x310c33880130efe 0x343a5876f0dde)))))) (q (q (q (q (q (w 0x4e28a800d801e 0xecc611840502b1 0x1e72012c00d001e 0x3c00a800d02c6) (w 0x29402189f2804f 0x94013882b0012 0xbe006800f0026 0x14641c282370999)) (q (w 0x14540b184a7088a 0x3c0178015001a 0xa6014873e806b 0xde007803d0019) (w 0x21ec44c80230051 0x2b1c2f085e70fbe 0x145417280370d2a 0xbc012807b002a))) (q (q (w 0x8e006800f006a 0x2cf41c2809b0f81 0x443d48b9b187a 0x132c012877f1056) (w 0x9c3498013119a 0x8c3a580190ede 0x2c0078015001a 0x11cc1d88474801b)) (q (w 0x1b7c37986f505c2 0x2852007c0030dce 0xec400f851f12e6 0x69c16080ab001e) (w 0x24a008c00d0006 0xe1449240138a5e 0x147c4b98a15039a 0x3c1d8801f04da)))) (q (q (q (w 0x1bcc007c52f12c2 0x1b8c19286e709fe 0x460088003001a 0x1bcc006800f0dc5) (w 0x5940b486e709fe 0x602007c0030022 0x43402b807100b2 0x34269807f01ca)) (q (w 0x1bd2008c04b182a 0x2cf416c82e10cc6 0x14bc54f83ab03aa 0x1b8c36f86f3001a) (w 0xc007867f1886 0x44009800c801f 0x6c2008c0030de6 0x15d413140138762))) (q (q (w 0xc6c29e82a5086e 0x8cc41285e1125e 0x26b42eb85d30462 0x10ac3738013058e) (w 0x2a7c0ea8b3d0cfe 0x1ba436c86f30a5e 0x1b7c35e82df0dc6 0x4c16340158006)) (q (w 0x14bc2e98a9f03aa 0x5438986670bc2 0x3c35e82df0022 0x2c00186df0de6) (w 0x7dc26086c08007 0xddc23d84a50a3a 0x3e0068003000e 0x3c2c7840b0205))))) (q (q (q (q (w 0x1e0068003000e 0x341bb83c90019 0x77a007c0070006 0x2cf433f8a4b020a) (w 0x75407e86f505c2 0x3c54f851b18fe 0x3400386df0dc6 0x344db800b0006)) (q (w 0xa003c2bf0007 0x3d4001400d85ea 0x461698002801f 0x372009c00703b5) (w 0xc1c0014015800e 0x8e1858002803f 0xa012c2f90005 0x14400140279226))) (q (q (w 0xbe27e80028053 0xa01ac25f0005 0x2d9c00140378916 0x11e5dd8002807f) (w 0xa024c5310005 0x30a4001404b83fa 0x15e216800280a3 0xa02cc2850005)) (q (w 0x86400140318062 0x18e031800280b7 0xa035c4230005 0x19c001406f89da) (w 0x1c6120800280cf 0xc5a03ac1210005 0xb9c0014007800e 0x1ee0d4800280f3)))) (q (q (q (w 0x1a001c01b0005 0x632003c1fb0b72 0x1fca00dc633160a 0x1c19c407d90e6) (w 0x6940c48012800f 0xac07c85b50b7e 0x8dc15685c304fe 0xae04a804e8027)) (q (w 0x13e11b82ef0db5 0x1fe01780f30095 0xba417681b3000d 0x2074566806d1122) (w 0x19411b802d0ca2 0x25400b8012800f 0x8dc032827f114a 0x68c50280728027))) (q (q (w 0xb6621806f0d62 0x1b6150846500dd 0x1c2a039c38f00fa 0x2ac456240818006) (w 0x182c039878b0102 0x8dc03f80270cba 0x1940228c4300ca 0x1ce6218237003e)) (q (w 0x9fa040c0030e05 0x1c0c02480c700da 0x197411b807f004e 0x19c040406d9886) (w 0x24e40e240679886 0x15c363816f07e2 0x1d9c38180490066 0x197403387d90eca))))))) (q (q (q (q (q (q (w 0x7c0144033808e 0x3e405a80a28093 0x1fcc13c82a70036 0x1f542d188990a22) (w 0x12401986270c42 0x17403080670eca 0x1aa40368053140a 0x1f6403987690e02)) (q (w 0x11c621865d0a66 0x6f419d80f08037 0xd1c27283bd0946 0x194403e843b0872) (w 0x1e44041838f0c4e 0x19429787ad0f42 0x6c019c813046e 0x21a00dc0471886))) (q (q (w 0x182c11340038006 0x82c00840498ede 0x4a422c80c70abe 0x1245c585a30da2) (w 0x1dbc00f80030efe 0x1e415c8b830f52 0x310c33880470cba 0x6c5e4801b0f1a)) (q (w 0x68c46985ca8007 0xe3c03e82a100de 0x170a008c23700ca 0x6e11b882d0122) (w 0x18d4150898500ed 0x2b240da806f0a1a 0xe2400d81a3000a 0x19441a38a0f071a)))) (q (q (q (w 0x105c3c587930106 0x8dc00887090f0e 0x153a008c0650a66 0xe54002850d07ee) (w 0x19ac1a384df0036 0x20c31386510cee 0xf9c020806a8093 0x13dc2a783e9175e)) (q (w 0xa4381803f00ea 0xa63b68775003e 0xa0409e80d507bd 0xa43b2801d023a) (w 0x11c41ca84f10d52 0x194433b866b068e 0x197430b86270c7e 0x2ea4024806100ba))) (q (q (w 0x8943b687690ece 0x7629987010eea 0xc408e89811335 0x32432481d10cde) (w 0x1b7417682a10122 0x215c28887f305d2 0x1974299801d0faa 0x8943ba87010ed2)) (q (w 0x443b687671886 0xcc00180471886 0x1ad2008c0471886 0x1e6416b82810fb2) (w 0x1345d8401d8f1a 0x742ba850f0aa6 0x8cc11887150f32 0x189c05786771886))))) (q (q (q (q (w 0x72014c7b50f1a 0x1dfa00ec78d015e 0x15d4014850f1656 0x189c33b801d130a) (w 0x1e343da87150f32 0xa662182330462 0x540e880010375 0x21ec11383db0062)) (q (w 0x742c885b10c3a 0x261404a8941120a 0x2d94095812905d2 0x215c2d189010636) (w 0x1c543cc80290faa 0x19743c687b50ede 0x13c2000cc430466 0x3a4095401588ce))) (q (q (w 0x2f44a086270b46 0x8400a86b50546 0xa84037804b0c52 0x310c11882330002) (w 0x1ed43b787150f32 0x5435a40018f1a 0x261415082a700de 0x7742f0831d063e)) (q (w 0x40418627003a 0x1dbc38a87991886 0x443388bc90f6a 0x60238c430006) (w 0x18c00685db053d 0xe00f8071006a 0x46201805102b1 0xe14067844f0dad)))) (q (q (q (w 0x18b43c2837f042a 0x212c041860b0022 0x310c03287a50f5e 0x19641c283e4802b) (w 0x310c2018011087e 0x1c1278012803b 0x1e29986590042 0xe142388539087d)) (q (w 0x1284009c3e5141e 0x20c328801d000e 0x310c11b801500ca 0x7e00f8044800f) (w 0x7400380550e09 0x21431f807f002a 0x8dc032801f0ca2 0x26142a840079886))) (q (q (w 0x6d400286350a1a 0x283c1c683891592 0x1625083e50036 0x432e8003000d) (w 0x1b72003cc43008e 0xc0c28886890d62 0x2ea400986510faa 0x1da438087750eda)) (q (w 0x310c32e8003000e 0x4a2003c001008e 0x5c3e481a50056 0x20b440e85e103ae) (w 0x149c16c831d117e 0x1c40018197035e 0x14bc38e87ad00ca 0x143dd4003846e)))))) (q (q (q (q (q (w 0x1eb438e87a10006 0x7c29786510cee 0x310c409823700ca 0xe0038001008e) (w 0x1c403c82b91705 0x1edc3058a2c800b 0x1b4435885770e6e 0x18a4008877f16aa)) (q (w 0x310c32e80050f6a 0x2f243d480190ede 0x310c00080030ce2 0x9450a4001808e) (w 0xfa424f88830abe 0x189c3288a49128a 0xa84236806e8007 0x9c00187d50fe6))) (q (q (w 0xe32e86ef1886 0xc43f981d10191 0xbb435e87d510ae 0x13c328847505d2) (w 0x12841f28623067e 0x1bcc32e80030dea 0x1b64373842110a2 0x11c37686e30dd2)) (q (w 0x310c00086ef046e 0x285400682b88007 0xa84016400580e2 0x1f5442b80b90fe6) (w 0x1bd425080130ca2 0x11c376865d000a 0xc62180010dde 0x2c02c80010b0e)))) (q (q (q (w 0x51a001c9e90003 0x8c02280a1046e 0xdc0b9400580a6 0x308c03480390fb2) (w 0x1e32e89f300be 0x68c02982a10b85 0x51c01789f30532 0x310c0118007014e)) (q (w 0x308c00040078002 0x4003800f014a 0xe3c40f40078016 0x14bc409860b0f22) (w 0x310c01189f3000a 0x1c5e480070002 0x3c0528c22800f 0x2c0008007001b))) (q (q (w 0x10c09b400780b2 0x14e4281852a801f 0x7bc0b1800e8023 0x1e0a004c0090046) (w 0x204c5e487ad0f62 0x1430584f516d2 0x16c3eb80590cba 0x8c436803b146a)) (q (w 0x9a007c9f30012 0x28d41bb801108c6 0x128439c401193e6 0x1eec3b986970f66) (w 0x1432884f50f5a 0xa7446c8034800b 0x20b40d1892d053e 0x1eec36a823505de))))) (q (q (w 0x44002852f16d2 0xf40298a35001e 0x112401189f30012 0x310c00080070006) (w 0xc0b081308007 0x2c00380010046 0x3d8001001a 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h59 h75 h91 h96 h97 h107 h108 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u35 := (R u99 Z1746 99)
  have u100 := (R u115 (R u107 (R u99 Z1780 99) 107) 115)
  have u103 := (R u115 (R u107 (R u99 Z1789 99) 107) 115)
  have u67 := (R u115 (R u107 (R u99 Z1792 99) 107) 115)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2525002 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1089 18),Z2354,Z3670⟩,⟨Z389,(R u82 Z1316 82),Z2691,Z3899⟩,⟨Z666,(R Z1547 u96 96),Z2947,(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1983 u35 35) u47 47) u55 55),Z3395,Z4130⟩⟩,⟨⟨Z194,(R (R Z1155 u31 31) u55 55),Z2375,Z3761⟩,⟨(R u105 (R u65 Z441 65) 105),Z1394,Z2755,Z3921⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),Z3003,Z4015⟩,⟨(R u82 (R Z916 u66 66) 82),Z2057,Z3465,Z4149⟩⟩,⟨⟨(R u65 Z239 65),Z1211,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3813⟩,⟨(R (R Z614 u75 75) u108 108),Z1455,Z2794,Z3943⟩,⟨(R u32 Z783 32),Z1852,Z3112,Z4055⟩,⟨(R u82 Z999 82),(R u34 Z2132 34),Z3525,(R u82 Z999 82)⟩⟩,⟨⟨Z317,(R u91 Z1264 91),(R u115 (R u99 Z2623 99) 115),Z3856⟩,⟨Z646,(R u32 Z1504 32),(R (R Z2881 u55 55) u64 64),Z3967⟩,⟨Z810,(R u34 Z1912 34),(R Z3229 u128 128),Z4099⟩,⟨Z1053,(R (R Z2300 u47 47) u61 61),Z3614,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1108 82),Z2359,Z3686⟩,⟨Z402,(R u82 Z1325 82),Z2710,(R Z3906 u103 103)⟩,⟨Z670,(R u127 Z1594 127),Z2965,Z3999⟩,⟨(R u18 Z890 18),Z2014,Z3422,Z4134⟩⟩,⟨⟨(R u1 Z207 1),Z1179,Z2379,Z3767⟩,⟨Z462,(R u32 Z1412 32),Z2762,(R Z3928 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1716 34),Z3015,(R Z4022 u103 103)⟩,⟨(R u115 Z950 115),(R u107 (R u105 Z2091 105) 107),Z3491,Z4158⟩⟩,⟨⟨Z276,Z1218,(R Z2512 u51 51),Z3827⟩,⟨Z619,(R (R Z1473 u31 31) u61 61),Z2801,Z3951⟩,⟨(R u32 Z787 32),Z1874,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4060⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3542,(R u82 Z1010 82)⟩⟩,⟨⟨Z328,(R u91 Z1274 91),(R u115 (R u99 Z2632 99) 115),Z3866⟩,⟨Z651,(R u32 Z1513 32),(R Z2906 u128 128),Z3973⟩,⟨Z818,(R u34 Z1924 34),Z3318,(R Z4106 u103 103)⟩,⟨Z1064,Z2329,Z3618,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1115 82),Z2364,Z3735⟩,⟨Z406,(R u91 Z1368 91),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z701,(R u127 Z1599 127),Z2977,Z4007⟩,⟨(R u82 Z902 82),Z2020,Z3447,Z4139⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1184 32),Z2448,Z3794⟩,⟨(R Z509 u66 66),(R u91 Z1424 91),Z2779,Z3933⟩,⟨(R (R Z773 u75 75) u111 111),(R u98 Z1740 98),(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59),Z4027⟩,⟨(R u18 Z971 18),(R u107 (R u105 Z2102 105) 107),Z3498,Z4162⟩⟩,⟨⟨Z293,(R Z1230 u96 96),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z628,(R Z1496 u125 125),(R u127 Z2834 127),Z3957⟩,⟨(R u32 Z793 32),Z1887,(R (R Z3199 u61 61) u64 64),Z4064⟩,⟨Z1023,Z2236,Z3582,Z1023⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z1288,Z2647,Z3875⟩,⟨Z656,Z1525,(R Z2910 u128 128),Z3978⟩,⟨(R Z828 u96 96),(R u98 Z1942 98),Z3325,(R Z4111 u103 103)⟩,⟨Z1072,Z2333,Z3633,Z1072⟩⟩⟩,⟨⟨⟨Z146,Z1132,Z2369,Z3745⟩,⟨(R u1 Z423 1),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z2748 u125 125),Z3917⟩,⟨Z718,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2994,Z4011⟩,⟨(R u82 Z909 82),Z2031,Z3460,Z4145⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R (R Z2459 u47 47) u64 64),Z3803⟩,⟨(R (R Z536 u27 27) u43 43),Z1436,Z2787,Z3938⟩,⟨Z777,(R u34 Z1811 34),(R u59 Z3079 59),Z4032⟩,⟨(R u18 Z983 18),(R u105 (R Z2115 u97 97) 105),Z3517,Z4166⟩⟩,⟨⟨Z309,Z1242,(R u98 (R u82 Z2577 82) 98),Z3850⟩,⟨Z633,Z1500,(R u127 Z2847 127),Z3961⟩,⟨Z804,(R (R Z1900 u97 97) u103 103),(R (R Z3224 u125 125) u128 128),Z4088⟩,⟨Z1044,(R Z2247 u43 43),Z3596,Z1044⟩⟩,⟨⟨Z353,(R u18 Z1299 18),(R Z2671 u51 51),Z3881⟩,⟨Z660,Z1535,(R u59 Z2916 59),Z3982⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),Z3337,Z4125⟩,⟨(R u18 Z1082 18),Z2342,Z3641,(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1094 18),Z2356,Z3680⟩,⟨Z399,(R u82 Z1319 82),(R Z2699 u100 100),Z3900⟩,⟨Z667,(R Z1548 u96 96),(R u105 Z2948 105),(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1984 u35 35) u47 47) u55 55),Z3397,Z4131⟩⟩,⟨⟨(R u1 Z195 1),Z1157,Z2376,Z3762⟩,⟨(R u65 Z449 65),(R u32 Z1406 32),Z2756,Z3922⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z3004,Z4016⟩,⟨Z917,(R (R Z2058 u100 100) u103 103),Z3467,Z4150⟩⟩,⟨⟨Z244,Z1212,(R (R Z2485 u111 111) u128 128),Z3817⟩,⟨(R (R Z615 u75 75) u108 108),(R (R Z1469 u31 31) u61 61),Z2795,Z3945⟩,⟨Z784,Z1866,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4056⟩,⟨(R u82 Z1007 82),(R u34 Z2137 34),Z3536,(R u82 Z1007 82)⟩⟩,⟨⟨Z318,(R u91 Z1265 91),(R u115 (R u99 Z2626 99) 115),Z3857⟩,⟨Z647,Z1506,(R (R Z2883 u55 55) u64 64),(R Z3969 u103 103)⟩,⟨Z812,(R u34 Z1917 34),(R u127 Z3261 127),Z4101⟩,⟨Z1057,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3615,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),Z2361,Z3688⟩,⟨Z403,(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨Z671,(R u127 Z1595 127),Z2966,Z4000⟩,⟨(R u18 Z891 18),Z2016,Z3424,Z4136⟩⟩,⟨⟨(R u1 Z211 1),Z1180,Z2380,Z3773⟩,⟨Z486,(R u32 Z1413 32),Z2767,Z3930⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1719 34),Z3016,Z4024⟩,⟨(R u115 (R u91 Z952 91) 115),(R u107 (R u105 Z2093 105) 107),Z3493,Z4159⟩⟩,⟨⟨Z277,Z1224,(R u115 Z2525 115),Z3829⟩,⟨Z620,Z1474,Z2802,Z3952⟩,⟨(R u32 Z789 32),Z1875,Z3177,Z4061⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3543,(R u82 Z1011 82)⟩⟩,⟨⟨Z329,(R u91 Z1277 91),(R u115 Z2633 115),Z3868⟩,⟨Z652,(R u32 Z1514 32),(R Z2907 u128 128),Z3974⟩,⟨Z821,(R u98 Z1932 98),Z3319,(R Z4107 u103 103)⟩,⟨Z1065,Z2330,Z3619,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1120 82),Z2365,Z3738⟩,⟨(R u1 Z408 1),(R u91 Z1369 91),Z2730,Z3914⟩,⟨Z707,(R u32 Z1617 32),Z2978,Z4008⟩,⟨(R u82 Z903 82),Z2021,Z3452,Z4140⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1187 32),Z2453,Z3799⟩,⟨(R Z510 u66 66),(R u91 Z1428 91),Z2781,Z3935⟩,⟨(R Z774 u111 111),(R u98 Z1742 98),Z3071,Z4029⟩,⟨(R u18 Z972 18),(R u107 (R u105 Z2103 105) 107),Z3500,Z4163⟩⟩,⟨⟨Z300,(R Z1232 u96 96),(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨Z630,(R Z1497 u125 125),(R u127 (R u115 Z2837 115) 127),Z3958⟩,⟨(R u32 Z794 32),Z1888,(R (R Z3200 u61 61) u64 64),(R Z4079 u103 103)⟩,⟨Z1037,Z2240,Z3589,Z1037⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),(R u18 Z1290 18),Z2664,Z3877⟩,⟨Z657,Z1532,(R Z2911 u128 128),Z3979⟩,⟨(R Z829 u96 96),(R u98 Z1943 98),Z3327,(R Z4112 u103 103)⟩,⟨Z1074,Z2338,Z3635,Z1074⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1151 u31 31) u55 55),Z2370,Z3756⟩,⟨(R Z429 u41 41),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z2750 u125 125),Z3918⟩,⟨Z719,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2995,Z4012⟩,⟨(R u82 Z910 82),Z2051,Z3462,Z4146⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1197 32),(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨Z575,Z1440,Z2788,Z3939⟩,⟨Z779,(R u34 Z1813 34),(R u59 Z3080 59),Z4033⟩,⟨(R u18 Z984 18),Z2117,Z3519,Z4167⟩⟩,⟨⟨Z310,Z1254,(R u98 (R u82 Z2583 82) 98),Z3852⟩,⟨Z634,(R u32 Z1501 32),(R u127 (R u115 Z2850 115) 127),Z3962⟩,⟨Z805,Z1905,(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨Z1048,Z2276,Z3602,Z1048⟩⟩,⟨⟨Z378,(R u18 Z1302 18),(R u115 Z2678 115),Z3895⟩,⟨Z663,Z1536,(R u59 Z2927 59),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,Z3339,Z4126⟩,⟨(R u18 Z1083 18),Z2343,Z3661,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1103 82),Z2357,Z3682⟩,⟨Z400,(R u82 Z1322 82),Z2700,Z3902⟩,⟨Z668,(R Z1552 u96 96),(R u105 Z2958 105),Z3997⟩,⟨(R u18 Z886 18),Z2011,Z3399,Z4132⟩⟩,⟨⟨(R u1 Z205 1),Z1177,Z2377,Z3763⟩,⟨(R u105 (R u65 Z450 65) 105),(R u32 Z1407 32),Z2757,Z3924⟩,⟨Z724,(R u34 Z1714 34),Z3007,Z4018⟩,⟨(R (R Z941 u27 27) u51 51),(R (R Z2059 u100 100) u103 103),Z3488,Z4151⟩⟩,⟨⟨Z247,Z1214,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3823⟩,⟨(R (R Z616 u75 75) u108 108),(R (R Z1470 u31 31) u61 61),Z2799,Z3947⟩,⟨(R u32 Z785 32),Z1867,(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨(R u82 Z1008 82),(R u105 (R u98 Z2148 98) 105),Z3538,(R u82 Z1008 82)⟩⟩,⟨⟨Z320,Z1268,(R u115 Z2627 115),Z3860⟩,⟨Z648,Z1510,(R (R Z2884 u55 55) u64 64),Z3971⟩,⟨Z814,(R u34 Z1918 34),(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128),(R Z4104 u103 103)⟩,⟨Z1059,(R u105 Z2309 105),Z3616,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),Z2362,Z3726⟩,⟨Z404,(R u82 Z1332 82),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨Z694,(R u127 (R u91 Z1597 91) 127),Z2971,Z4002⟩,⟨(R u18 (R Z900 u2 2) 18),Z2017,Z3445,Z4137⟩⟩,⟨⟨(R u1 Z212 1),Z1181,Z2435,Z3774⟩,⟨Z497,(R Z1418 u27 27),Z2776,Z3931⟩,⟨(R Z771 u75 75),(R u34 (R Z1729 u2 2) 34),Z3017,Z4025⟩,⟨(R u115 (R u91 Z961 91) 115),(R u107 (R u105 Z2094 105) 107),Z3495,Z4160⟩⟩,⟨⟨Z287,Z1227,(R Z2539 u97 97),Z3830⟩,⟨Z621,Z1494,Z2804,Z3954⟩,⟨Z790,Z1877,Z3197,Z4062⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3553,(R u82 Z1012 82)⟩⟩,⟨⟨Z334,Z1280,(R u115 (R u99 Z2639 99) 115),Z3873⟩,⟨Z653,(R u32 Z1515 32),Z2908,Z3976⟩,⟨(R Z824 u96 96),(R u98 Z1936 98),Z3321,(R Z4109 u103 103)⟩,⟨Z1069,Z2331,Z3620,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1126,Z2367,Z3739⟩,⟨(R u1 Z417 1),(R u91 Z1372 91),Z2733,Z3915⟩,⟨Z712,(R u32 Z1620 32),Z2989,Z4009⟩,⟨(R u82 Z906 82),Z2025,Z3456,Z4143⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1190 32),(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z513,(R u91 Z1429 91),Z2782,Z3936⟩,⟨(R (R Z775 u75 75) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100),(R u59 Z3074 59),Z4030⟩,⟨(R u18 Z974 18),(R u107 (R u105 Z2106 105) 107),Z3505,Z4164⟩⟩,⟨⟨Z307,(R Z1233 u96 96),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨Z631,(R Z1498 u125 125),(R u127 Z2841 127),Z3959⟩,⟨(R u32 Z796 32),Z1898,(R (R Z3201 u61 61) u64 64),Z4083⟩,⟨Z1038,Z2241,Z3591,Z1038⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),(R u18 Z1293 18),Z2665,Z3878⟩,⟨Z658,Z1533,Z2912,Z3980⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),Z3328,(R Z4113 u103 103)⟩,⟨Z1076,Z2339,Z3637,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z1153 u31 31) u55 55),Z2371,Z3758⟩,⟨(R u65 Z437 65),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z2752 u125 125),Z3919⟩,⟨Z720,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2997,Z4013⟩,⟨(R u82 Z912 82),Z2052,Z3463,Z4147⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1200 32),Z2476,Z3808⟩,⟨Z585,(R Z1446 u96 96),Z2789,Z3940⟩,⟨(R u32 Z780 32),(R u34 Z1814 34),(R u59 Z3081 59),Z4051⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3521,(R u18 Z985 18)⟩⟩,⟨⟨Z314,(R Z1259 u27 27),(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z643,(R u32 Z1502 32),Z2859,Z3963⟩,⟨Z807,(R u34 Z1906 34),(R (R Z3226 u125 125) u128 128),Z4095⟩,⟨Z1051,(R (R (R Z2297 u41 41) u47 47) u61 61),Z3604,Z1051⟩⟩,⟨⟨Z379,(R u18 Z1303 18),(R u115 Z2680 115),Z3896⟩,⟨Z664,Z1545,(R (R Z2937 u41 41) u61 61),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z1979 u35 35) u47 47) u55 55),Z3341,Z4128⟩,⟨(R u18 Z1087 18),Z2344,Z3663,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),Z2358,Z3684⟩,⟨Z401,(R u82 Z1323 82),Z2706,Z3904⟩,⟨Z669,(R u127 (R u91 Z1592 91) 127),(R (R Z2960 u123 123) u125 125),Z3998⟩,⟨(R u18 Z887 18),Z2013,Z3405,Z4133⟩⟩,⟨⟨(R u1 Z206 1),Z1178,Z2378,Z3764⟩,⟨(R u105 (R u65 Z452 65) 105),(R u32 Z1411 32),Z2761,Z3926⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1715 34),Z3013,Z4020⟩,⟨(R u91 Z948 91),(R (R Z2060 u100 100) u103 103),Z3489,Z4152⟩⟩,⟨⟨Z275,Z1215,Z2488,Z3826⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2800,(R Z3949 u103 103)⟩,⟨Z786,Z1868,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4058⟩,⟨(R u82 Z1009 82),(R u105 (R u98 Z2151 98) 105),Z3540,(R u82 Z1009 82)⟩⟩,⟨⟨Z323,(R u91 Z1273 91),(R u115 (R u99 Z2630 99) 115),Z3861⟩,⟨Z650,(R u32 Z1512 32),Z2897,Z3972⟩,⟨Z816,(R u34 Z1922 34),Z3317,(R Z4105 u103 103)⟩,⟨Z1063,(R (R Z2326 u111 111) u125 125),Z3617,Z1063⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R u82 Z1114 82),Z2363,Z3733⟩,⟨Z405,(R u82 Z1334 82),(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨Z695,(R u127 (R u91 Z1598 91) 127),Z2972,Z4004⟩,⟨(R u82 Z901 82),Z2019,Z3446,Z4138⟩⟩,⟨⟨(R u1 Z213 1),Z1182,Z2446,Z3793⟩,⟨Z498,(R u91 Z1423 91),Z2778,Z3932⟩,⟨(R (R Z772 u75 75) u111 111),(R u98 Z1739 98),(R u63 (R u59 Z3019 59) 63),Z4026⟩,⟨Z970,(R u105 Z2096 105),Z3496,Z4161⟩⟩,⟨⟨Z288,(R Z1229 u96 96),Z2541,Z3831⟩,⟨Z622,(R Z1495 u125 125),Z2805,Z3956⟩,⟨(R u32 Z791 32),Z1886,(R (R Z3198 u61 61) u64 64),Z4063⟩,⟨Z1021,Z2235,Z3560,Z1021⟩⟩,⟨⟨Z340,Z1286,(R (R u115 Z2642 115) u123 123),Z3874⟩,⟨Z654,(R u32 Z1516 32),(R Z2909 u128 128),Z3977⟩,⟨(R Z826 u96 96),(R u98 Z1937 98),Z3323,(R Z4110 u103 103)⟩,⟨Z1070,Z2332,Z3632,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,Z2368,Z3741⟩,⟨(R u1 Z420 1),(R (R u91 Z1389 91) u123 123),(R Z2747 u125 125),Z3916⟩,⟨Z713,(R u32 Z1623 32),Z2992,Z4010⟩,⟨(R u82 Z907 82),Z2028,Z3458,Z4144⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1191 32),(R (R Z2458 u47 47) u64 64),Z3801⟩,⟨Z517,(R u91 Z1430 91),Z2783,Z3937⟩,⟨(R (R Z776 u75 75) u111 111),(R u34 Z1810 34),(R u59 Z3075 59),Z4031⟩,⟨(R u18 Z981 18),(R u105 Z2109 105),Z3506,Z4165⟩⟩,⟨⟨Z308,Z1235,(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨Z632,(R Z1499 u125 125),(R u127 (R u115 Z2843 115) 127),Z3960⟩,⟨(R u32 Z797 32),(R (R Z1899 u97 97) u103 103),Z3222,Z4085⟩,⟨Z1039,Z2242,Z3595,Z1039⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),(R u18 Z1296 18),(R Z2670 u51 51),Z3879⟩,⟨Z659,Z1534,(R u59 Z2914 59),Z3981⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3335,Z4124⟩,⟨(R u18 Z1081 18),Z2341,Z3639,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z1154 u31 31) u55 55),Z2374,Z3759⟩,⟨(R u65 Z440 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2753,Z3920⟩,⟨Z721,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2998,Z4014⟩,⟨(R u82 Z914 82),Z2053,Z3464,Z4148⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1202 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3809⟩,⟨(R (R Z613 u75 75) u108 108),Z1447,Z2793,Z3942⟩,⟨Z781,(R u34 Z1815 34),(R Z3097 u64 64),(R Z4053 u103 103)⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3524,(R u82 Z998 82)⟩⟩,⟨⟨Z315,(R u91 Z1262 91),(R u98 (R u82 Z2587 82) 98),Z3855⟩,⟨Z645,(R u32 Z1503 32),(R (R Z2880 u55 55) u64 64),Z3965⟩,⟨Z808,(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128),Z4097⟩,⟨Z1052,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3613,Z1052⟩⟩,⟨⟨Z388,(R u18 Z1306 18),(R u115 Z2682 115),Z3897⟩,⟨Z665,Z1546,(R u105 Z2946 105),Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1982 u47 47) u55 55),Z3382,Z4129⟩,⟨(R u18 Z1088 18),Z2345,Z3668,(R u18 Z1088 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
