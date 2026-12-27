import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2573595 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16711622837) (lf 129758144315562) (lf 141838208024582)) (node (lf 12013707411) (lf 6241787981) (lf 136905641074869) (lf 12013707411)) (node (lf 15100813465) (lf 16443449557) (lf 3326211) (lf 15100813465)) (node (lf 96768768688270) (lf 123709890863261) (lf 123156980039726) (lf 96768768688270))) (node (node (lf 7305658333200028598407) (lf 68723570810909) (lf 7584211051) (lf 7305658333200028598407)) (node (lf 100615582834835) (lf 113813078204559) (lf 2039929) (lf 100615582834835)) (node (lf 127005875364007) (lf 14430134471) (lf 3187075) (lf 127005875364007)) (node (lf 16174686381) (lf 123709890961569) (lf 123157785346106) (lf 16174686381))) (node (node (lf 15944059559947) (lf 1630279) (lf 132506990739664) (lf 15944059559947)) (node (lf 7969822190145161576584) (lf 132506252353743) (lf 8255266875) (lf 7969822190145161576584)) (node (lf 58827831877675) (lf 136904298930389) (lf 123155503644696) (lf 58827831877675)) (node (lf 133603213598867) (lf 495453140528185382) (lf 128657222615126) (lf 133603213598867))) (node (node (lf 927820697673220230) (lf 15638012103) (lf 134706483585203) (lf 927820697673220230)) (node (lf 121506840682637) (lf 1522263958689046546) (lf 1056863) (lf 121506840682637)) (node (lf 3984766962290204688396) (lf 1810525) (lf 131951865233436) (lf 3984766962290204688396)) (node (lf 279253966913847318) (lf 132506789404841) (lf 131957099724906) (lf 279253966913847318)))) (node (node (node (lf 9799024774) (lf 9150418326558640242840) (lf 139104396091627) (lf 9799024774)) (node (lf 12013756563) (lf 14832771277) (lf 1117027414004367540) (lf 12013756563)) (node (lf 1417385) (lf 9003002018649834406036) (lf 3326245) (lf 1417385)) (node (lf 26941189333009) (lf 9298167940976408625308) (lf 136351119769646) (lf 26941189333009))) (node (node (lf 110510650499207) (lf 4228309039) (lf 7449960551) (lf 110510650499207)) (node (lf 118209782145171) (lf 114363102445710) (lf 576527280542253112) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 1777753) (lf 102264245534736) (lf 1035923583082487942)) (node (lf 8855234388183685070992) (lf 123709823844512) (lf 133053390143546) (lf 8855234388183685070992))) (node (node (lf 918828891648401546) (lf 127007486189767) (lf 1085497268139327664) (lf 918828891648401546)) (node (lf 10537361555) (lf 123709085556881) (lf 68726792364093) (lf 10537361555)) (node (lf 129204361732267) (lf 123709622395033) (lf 133051108442136) (lf 129204361732267)) (node (lf 1482805) (lf 15504007367) (lf 138552827412566) (lf 1482805))) (node (node (lf 88520417992845) (lf 14027399305) (lf 133605898215603) (lf 88520417992845)) (node (lf 990879889489035404) (lf 14295916691) (lf 1007679) (lf 990879889489035404)) (node (lf 15906250925) (lf 15101305045) (lf 1490998) (lf 15906250925)) (node (lf 12416639143) (lf 1080992019110232232) (lf 133057014022256) (lf 12416639143)))) (node (node (node (lf 10134560903) (lf 4501284809600976371738) (lf 139104127639725) (lf 10134560903)) (node (lf 15944596496403) (lf 8707854109071898132620) (lf 2039991) (lf 15944596496403)) (node (lf 1368103) (lf 423386749323591750) (lf 3293509) (lf 1368103)) (node (lf 97318524526737) (lf 1576312652513853518) (lf 117659958689846) (lf 97318524526737))) (node (node (lf 5033287691) (lf 1507488) (lf 7449927727) (lf 5033287691)) (node (lf 963870385950048390) (lf 53331750412305) (lf 16712016057) (lf 963870385950048390)) (node (lf 15637749927) (lf 66526963769369) (lf 131951059927056) (lf 15637749927)) (node (lf 63225610002451) (lf 63229100089443) (lf 123159127523406) (lf 63225610002451))) (node (node (lf 96216999387275) (lf 127008023109831) (lf 63228563054643) (lf 96216999387275)) (node (lf 12550627475) (lf 132505178546321) (lf 4722929499900524331068) (lf 12550627475)) (node (lf 129205167055019) (lf 14832787611) (lf 95667980976156) (lf 129205167055019)) (node (lf 16443154611) (lf 1044962122311188646) (lf 133055940280416) (lf 16443154611))) (node (node (lf 7674566190327676371080) (lf 13893214411) (lf 66528306159701) (lf 7674566190327676371080)) (node (lf 53328528777233) (lf 1089988771796639890) (lf 576527829895462974) (lf 53328528777233)) (node (lf 4058562945784431853582) (lf 16980353237) (lf 1835104) (lf 4058562945784431853582)) (node (lf 66524279136297) (lf 4501501009324950700074) (lf 138554706460786) (lf 66524279136297)))) (node (node (node (lf 13355835527) (lf 12550815898) (lf 1135039063399415980) (lf 13355835527)) (node (lf 954848893111279762) (lf 4058707078566841466894) (lf 1892567) (lf 954848893111279762)) (node (lf 100617059377319) (lf 119311441748167) (lf 3342675) (lf 100617059377319)) (node (lf 11879702673) (lf 4722803383716721328160) (lf 131953610063926) (lf 11879702673))) (node (node (lf 13624270987) (lf 1679561) (lf 132507057856721) (lf 13624270987)) (node (lf 3246879176145877762056) (lf 123709085573325) (lf 8389615723) (lf 3246879176145877762056)) (node (lf 12416524425) (lf 123709622509769) (lf 1245208) (lf 12416524425)) (node (lf 102816485367955) (lf 16242262243) (lf 136353267253326) (lf 102816485367955))) (node (node (lf 113811198713999) (lf 1035941177416278150) (lf 549502383035138098) (lf 113811198713999)) (node (lf 51131384602653) (lf 8855378520966094717072) (lf 16980541660) (lf 51131384602653)) (node (lf 1053944579064430763) (lf 14765670554) (lf 117658213859356) (lf 1053944579064430763)) (node (lf 1499191) (lf 66528037642281) (lf 131956831289446) (lf 1499191))) (node (node (lf 5570224147) (lf 13893197963) (lf 139104664576181) (lf 5570224147)) (node (lf 123705863938193) (lf 14832804051) (lf 8658034801) (lf 123705863938193)) (node (lf 97318524510351) (lf 16980353181) (lf 1982578) (lf 97318524510351)) (node (lf 12416639145) (lf 130307900137643) (lf 12416639145) (lf 12416639145))))) (node (node (node (node (lf 1138823) (lf 12416524441) (lf 129207784521898) (lf 1138823)) (node (lf 10403111059) (lf 14027432139) (lf 139104664330421) (lf 10403111059)) (node (lf 15100813457) (lf 14564368533) (lf 3350935) (lf 15100813457)) (node (lf 96768768655502) (lf 139103322218653) (lf 126455514972206) (lf 96768768655502))) (node (node (lf 13745036271623) (lf 68723570745373) (lf 7584211047) (lf 13745036271623)) (node (lf 118207768879251) (lf 114363102478534) (lf 66528306077753) (lf 118207768879251)) (node (lf 127005338427527) (lf 14430134423) (lf 85771570872336) (lf 127005338427527)) (node (lf 11879653521) (lf 123709890896033) (lf 126456320278586) (lf 11879653521))) (node (node (lf 86321394720907) (lf 47834058006599) (lf 132506990739632) (lf 86321394720907)) (node (lf 7969822190145161560200) (lf 123709085573265) (lf 2072701) (lf 7969822190145161560200)) (node (lf 58827831894059) (lf 123709622493337) (lf 126454038577176) (lf 58827831894059)) (node (lf 837769598330101906) (lf 495452590436827174) (lf 131955757547606) (lf 837769598330101906))) (node (node (lf 1187857) (lf 13490512009) (lf 16309313747) (lf 1187857)) (node (lf 720662262378037388) (lf 1522279351851835410) (lf 1056831) (lf 720662262378037388)) (node (lf 11879686315) (lf 68725987057693) (lf 136349911810076) (lf 11879686315)) (node (lf 279253416822489110) (lf 136905372803273) (lf 133056611369066) (lf 279253416822489110)))) (node (node (node (lf 1105927) (lf 1531963) (lf 132507057873101) (lf 1105927)) (node (lf 14161240211) (lf 15906513101) (lf 2040051) (lf 14161240211)) (node (lf 1482921) (lf 1761367) (lf 3309875) (lf 1482921)) (node (lf 62125695688721) (lf 6510338135) (lf 138550143057966) (lf 62125695688721))) (node (node (lf 110512261243017) (lf 12416589985) (lf 7449960527) (lf 110512261243017)) (node (lf 118209782145159) (lf 113813011087502) (lf 576527279736946744) (lf 118209782145159)) (node (lf 1035927981128999046) (lf 66526963769431) (lf 123154966773776) (lf 1035927981128999046)) (node (lf 1466419) (lf 123709823778976) (lf 136351925076026) (lf 1466419))) (node (node (lf 918828892453707914) (lf 113812943986823) (lf 1990771) (lf 918828892453707914)) (node (lf 102814874558603) (lf 132505178579089) (lf 4722929499901061333084) (lf 102814874558603)) (node (lf 102815948431499) (lf 136903761928345) (lf 136349643374616) (lf 102815948431499)) (node (lf 3825639475) (lf 15504007335) (lf 126458870415456) (lf 3825639475))) (node (node (lf 97317584773263) (lf 15638143177) (lf 1099011914909499570) (lf 97317584773263)) (node (lf 1318945) (lf 16309215443) (lf 909407) (lf 1318945)) (node (lf 1062946280693907596) (lf 15101305037) (lf 1523770) (lf 1062946280693907596)) (node (lf 828762948696850582) (lf 1117020816129196200) (lf 136355548954736) (lf 828762948696850582)))) (node (node (node (lf 11208302727) (lf 102816351084699) (lf 139104396091597) (lf 11208302727)) (node (lf 29139004497941) (lf 1695823) (lf 1990887) (lf 29139004497941)) (node (lf 30239724216359) (lf 423386749323591702) (lf 3342661) (lf 30239724216359)) (node (lf 132503030849709) (lf 1843297) (lf 123157516910646) (lf 132503030849709))) (node (node (lf 10403029131) (lf 1441952) (lf 7449731119) (lf 10403029131)) (node (lf 1253401) (lf 62127843434513) (lf 16711884985) (lf 1253401)) (node (lf 12416589993) (lf 66526426767385) (lf 133050571571216) (lf 12416589993)) (node (lf 11289668611578937106450) (lf 133606435250403) (lf 126457662455886) (lf 11289668611578937106450))) (node (node (lf 113809185431691) (lf 118211393151111) (lf 549502933931933778) (lf 113809185431691)) (node (lf 12550627467) (lf 132506252353681) (lf 139104664527069) (lf 12550627467)) (node (lf 129204361715851) (lf 14832722075) (lf 100066027552796) (lf 129204361715851)) (node (lf 12416622741) (lf 1908841) (lf 136354475212896) (lf 12416622741))) (node (node (lf 7674638247921714299016) (lf 129206509478091) (lf 66528306159669) (lf 7674638247921714299016)) (node (lf 53328528744465) (lf 6241820755) (lf 8658067577) (lf 53328528744465)) (node (lf 4058562945784431820814) (lf 14832803997) (lf 1884262) (lf 4058562945784431820814)) (node (lf 66524279136281) (lf 4501501009324950503466) (lf 138555109113976) (lf 66524279136281)))) (node (node (node (lf 11208417415) (lf 12550750362) (lf 1080994218401956012) (lf 11208417415)) (node (lf 954862087519248530) (lf 114912858300615) (lf 1892535) (lf 954862087519248530)) (node (lf 96218610196615) (lf 14564384979) (lf 3293535) (lf 96218610196615)) (node (lf 16174686383) (lf 4722803383716452892704) (lf 133053121708086) (lf 16174686383))) (node (node (lf 11476885643) (lf 1745097) (lf 132507057856689) (lf 11476885643)) (node (lf 119309428007049) (lf 132505178595533) (lf 8389615675) (lf 119309428007049)) (node (lf 15637881001) (lf 136904298930391) (lf 95667712540696) (lf 15637881001)) (node (lf 133603213615283) (lf 1892455) (lf 138552290541646) (lf 133603213615283))) (node (node (lf 113811198697611) (lf 1035945575462789254) (lf 16443662563) (lf 113811198697611)) (node (lf 51131384569877) (lf 8855446076609772716176) (lf 16980476124) (lf 51131384569877)) (node (lf 1053937981860438154) (lf 14765605018) (lf 123155772080156) (lf 1053937981860438154)) (node (lf 34638441930803) (lf 13282196222757367775272) (lf 133056342933606) (lf 34638441930803))) (node (node (lf 5570453523) (lf 129206509461643) (lf 134706483601589) (lf 5570453523)) (node (lf 15100813469) (lf 16443416787) (lf 8658034785) (lf 15100813469)) (node (lf 97318524477583) (lf 139103322218709) (lf 2031736) (lf 97318524477583)) (node (lf 12416639129) (lf 129207851638955) (lf 12416639129) (lf 12416639129))))) (node (node (node (node (lf 1204359) (lf 16711622825) (lf 1941613) (lf 1204359)) (node (lf 12013723795) (lf 14832738507) (lf 1135043461982863572) (lf 12013723795)) (node (lf 1008894837687255184) (lf 16443482325) (lf 3178789) (lf 1008894837687255184)) (node (lf 96218677297294) (lf 139103053717661) (lf 131953073193006) (lf 96218677297294))) (node (node (lf 22541666230281) (lf 4228341815) (lf 7584211023) (lf 22541666230281)) (node (lf 100615582834823) (lf 936862535504150670) (lf 576527280542384216) (lf 100615582834823)) (node (lf 819750800968704134) (lf 14430036119) (lf 1179664) (lf 819750800968704134)) (node (lf 16174686377) (lf 123709622460577) (lf 128655343566906) (lf 16174686377))) (node (node (lf 774704907479523466) (lf 56630687948871) (lf 132506990543024) (lf 774704907479523466)) (node (lf 1269787) (lf 132505178595473) (lf 68727731888189) (lf 1269787)) (node (lf 58827026554891) (lf 136903762026649) (lf 128653061865496) (lf 58827026554891)) (node (lf 1089973376620331187) (lf 15638257831) (lf 133055269191766) (lf 1089973376620331187))) (node (node (lf 2951695242168969052172) (lf 14564335817) (lf 16309313715) (lf 2951695242168969052172)) (node (lf 990879889489084564) (lf 14430150867) (lf 1007727) (lf 990879889489084564)) (node (lf 15906218155) (lf 68725718556701) (lf 138548935098396) (lf 15906218155)) (node (lf 101717107957927) (lf 136905372803241) (lf 136355146301546) (lf 101717107957927)))) (node (node (node (lf 1543626759) (lf 4501284810151336230954) (lf 132507057873069) (lf 1543626759)) (node (lf 14161436819) (lf 14027432077) (lf 2040039) (lf 14161436819)) (node (lf 1482925) (lf 52232775721031) (lf 3350935) (lf 1482925)) (node (lf 62125695672337) (lf 6510338127) (lf 102266795671606) (lf 62125695672337))) (node (node (lf 900812294115631238) (lf 12349472928) (lf 7449960495) (lf 900812294115631238)) (node (lf 819738705199775878) (lf 1712209) (lf 16712114361) (lf 819738705199775878)) (node (lf 11879653543) (lf 53332287348761) (lf 126453501706256) (lf 11879653543)) (node (lf 63225610018867) (lf 123709555343520) (lf 138550948364346) (lf 63225610018867))) (node (node (lf 1171471) (lf 118210990497927) (lf 64329148555347) (lf 1171471)) (node (lf 10537361547) (lf 132506252353737) (lf 4722929499901061333052) (lf 10537361547)) (node (lf 129205167038635) (lf 9150562459341049888920) (lf 138548666662936) (lf 129205167038635)) (node (lf 12416622771) (lf 127008828350631) (lf 128657893703776) (lf 12416622771))) (node (node (lf 114909770817679) (lf 14564270217) (lf 2007157) (lf 114909770817679)) (node (lf 18143888220177) (lf 14430134419) (lf 909375) (lf 18143888220177)) (node (lf 1433647) (lf 16980386013) (lf 1687630) (lf 1433647)) (node (lf 1515577) (lf 1117024664621220008) (lf 138554572243056) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 102816283967642) (lf 139104396091565) (lf 10134610055)) (node (lf 46731190542357) (lf 4058707078566841499718) (lf 1990871) (lf 46731190542357)) (node (lf 56628540153895) (lf 423386749323493398) (lf 3162451) (lf 56628540153895)) (node (lf 11879702697) (lf 4722803383716721393744) (lf 126456051843126) (lf 11879702697))) (node (node (lf 10403045515) (lf 12349472928) (lf 1974385) (lf 10403045515)) (node (lf 3246879176145877778452) (lf 62127843385361) (lf 1121530463204868280) (lf 3246879176145877778452)) (node (lf 11879653513) (lf 123709622509781) (lf 136349106503696) (lf 11879653513)) (node (lf 102816619602099) (lf 15705358563) (lf 128656685744206) (lf 102816619602099))) (node (node (lf 96216999387271) (lf 127007486173319) (lf 549502933931933746) (lf 96216999387271)) (node (lf 837755303000948874) (lf 8855446076609906966728) (lf 139104597410012) (lf 837755303000948874)) (node (lf 129205167022219) (lf 14161633435) (lf 102265050841116) (lf 129205167022219)) (node (lf 16443187381) (lf 66528037642343) (lf 138553498501216) (lf 16443187381))) (node (node (lf 7674638256168252850312) (lf 15772262603) (lf 139104933028083) (lf 7674638256168252850312)) (node (lf 10805813401) (lf 7852433491) (lf 8658067569) (lf 10805813401)) (node (lf 4058562945234340462606) (lf 16980353229) (lf 1917034) (lf 4058562945234340462606)) (node (lf 66524279021593) (lf 4501501008774590709802) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 13355901063) (lf 102816283967642) (lf 1135037413930401964) (lf 13355901063)) (node (lf 1237015) (lf 114912858300559) (lf 1761463) (lf 1237015)) (node (lf 127005338443943) (lf 14564384967) (lf 3318163) (lf 127005338443943)) (node (lf 132503030849681) (lf 4722803382616941264928) (lf 138550679928886) (lf 132503030849681))) (node (node (lf 13624369291) (lf 1745101) (lf 132507057660081) (lf 13624369291)) (node (lf 7969822190145161576596) (lf 123709085573321) (lf 8255332459) (lf 7969822190145161576596)) (node (lf 1400875) (lf 123709622509721) (lf 102264782405656) (lf 1400875)) (node (lf 102816619585683) (lf 495453140528414790) (lf 123159664394326) (lf 102816619585683))) (node (node (lf 113811198697607) (lf 14027399367) (lf 16443662547) (lf 113811198697607)) (node (lf 51131384569869) (lf 1728595) (lf 1056891) (lf 51131384569869)) (node (lf 1053944578930204810) (lf 120960373571738) (lf 126454307012636) (lf 1053944578930204810)) (node (lf 279253966913945638) (lf 136905372803303) (lf 136354877866086) (lf 279253966913945638))) (node (node (lf 10134659219) (lf 15772246155) (lf 139104933028053) (lf 10134659219)) (node (lf 10805780625) (lf 14295916693) (lf 8657969249) (lf 10805780625)) (node (lf 792729753094504590) (lf 123709890928797) (lf 2064508) (lf 792729753094504590)) (node (lf 16711622839) (lf 129758144512202) (lf 16711622839) (lf 16711622839))))) (node (node (node (node (lf 1204363) (lf 16711622809) (lf 68727060930667) (lf 1204363)) (node (lf 14161207443) (lf 15906480331) (lf 1135043461982863540) (lf 14161207443)) (node (lf 160532187676712) (lf 14832803989) (lf 3309861) (lf 160532187676712)) (node (lf 1450033) (lf 139103053652125) (lf 133052584837166) (lf 1450033))) (node (node (lf 40133852274697) (lf 4228341807) (lf 7584210991) (lf 40133852274697)) (node (lf 118207768879239) (lf 114363102478478) (lf 576527280542384184) (lf 118207768879239)) (node (lf 1035927981531660455) (lf 972895731106496662) (lf 100065222246416) (lf 1035927981531660455)) (node (lf 16174686353) (lf 123709823844560) (lf 131953878499386) (lf 16174686353))) (node (node (lf 918820095555379338) (lf 118211393167559) (lf 132506722107568) (lf 918820095555379338)) (node (lf 102814874558611) (lf 132506252353741) (lf 68727329235005) (lf 102814874558611)) (node (lf 102816082665643) (lf 136904298930377) (lf 131951596797976) (lf 102816082665643)) (node (lf 1089971177462849682) (lf 128108608413863) (lf 136353804124246) (lf 1089971177462849682))) (node (node (lf 2951695242168969035784) (lf 15638077641) (lf 16309182643) (lf 2951695242168969035784)) (node (lf 990878240020267148) (lf 16309199059) (lf 1007711) (lf 990878240020267148)) (node (lf 11879686285) (lf 68725718491165) (lf 1425454) (lf 11879686285)) (node (lf 12416639155) (lf 132506789159081) (lf 138554169589866) (lf 12416639155)))) (node (node (node (lf 9597689991) (lf 4501284810151336230938) (lf 139104127639757) (lf 9597689991)) (node (lf 7748434236364146507923) (lf 15906611405) (lf 2040023) (lf 7748434236364146507923)) (node (lf 12081004712) (lf 52232641470487) (lf 3178821) (lf 12081004712)) (node (lf 11879702701) (lf 6376054863) (lf 113261912113206) (lf 11879702701))) (node (node (lf 900812294652559497) (lf 1507504) (lf 7449927759) (lf 900812294652559497)) (node (lf 963870386017198226) (lf 62128917192783) (lf 16712016089) (lf 963870386017198226)) (node (lf 12416524455) (lf 66526426882073) (lf 128652524994576) (lf 12416524455)) (node (lf 63225878470707) (lf 1859683) (lf 117661569302606) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 127007083520135) (lf 64329148424243) (lf 43433863553039)) (node (lf 12550643867) (lf 123709085524113) (lf 4722929499901061201980) (lf 12550643867)) (node (lf 102816082649227) (lf 14832787659) (lf 1277980) (lf 102816082649227)) (node (lf 12148170901) (lf 15503777959) (lf 131956428636256) (lf 12148170901))) (node (node (lf 114910844690577) (lf 1663051) (lf 68727597867123) (lf 114910844690577)) (node (lf 53328528777241) (lf 16309182611) (lf 778303) (lf 53328528777241)) (node (lf 4058562945784431853606) (lf 15101304989) (lf 1753174) (lf 4058562945784431853606)) (node (lf 31339772715033) (lf 4501501009324950700106) (lf 136355683172466) (lf 31339772715033)))) (node (node (node (lf 11208351879) (lf 12550815914) (lf 139104127393965) (lf 11208351879)) (node (lf 810733705035423890) (lf 4058707078566841499662) (lf 1990839) (lf 810733705035423890)) (node (lf 56628540203047) (lf 423386199232135190) (lf 3293523) (lf 56628540203047)) (node (lf 132503030849705) (lf 4722803383716721393696) (lf 128655075131446) (lf 132503030849705))) (node (node (lf 11476787339) (lf 178126521466952) (lf 62129856946257) (lf 11476787339)) (node (lf 3246879176145877778440) (lf 62128917192721) (lf 8389615731) (lf 3246879176145877778440)) (node (lf 15637815465) (lf 119311441764505) (lf 138548129792016) (lf 15637815465)) (node (lf 100617462112403) (lf 16242229475) (lf 131955220676686) (lf 100617462112403))) (node (node (lf 113809185431687) (lf 963883583378350214) (lf 549502933931802674) (lf 113809185431687)) (node (lf 1286173) (lf 8265082710607389065360) (lf 16980541676) (lf 1286173)) (node (lf 837765199746654346) (lf 14765670602) (lf 113260167282716) (lf 837765199746654346)) (node (lf 1098979476296319124) (lf 62129454243881) (lf 128658296356966) (lf 1098979476296319124))) (node (node (lf 1204243) (lf 15772278987) (lf 139104664576213) (lf 1204243)) (node (lf 10805813393) (lf 14564368595) (lf 8658067553) (lf 10805813393)) (node (lf 97318524510375) (lf 14832738461) (lf 1966192) (lf 97318524510375)) (node (lf 12416639157) (lf 130307900334251) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 13356032135) (lf 68723570860061) (lf 1135039063399170220) (lf 13356032135)) (node (lf 47832447000599) (lf 114912858267791) (lf 1117025763931635894) (lf 47832447000599)) (node (lf 100617059360903) (lf 14564384919) (lf 3309929) (lf 100617059360903)) (node (lf 11879686289) (lf 123709890961617) (lf 117660227125306) (lf 11879686289))) (node (node (lf 13624500363) (lf 14228750536) (lf 132506789224625) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 132505178595529) (lf 8255332411) (lf 7969822186296669536392)) (node (lf 58827026571307) (lf 119311441666201) (lf 117657945423896) (lf 58827026571307)) (node (lf 133603213631667) (lf 495453140528414758) (lf 126458199326806) (lf 133603213631667))) (node (node (lf 783705509597364358) (lf 14564270279) (lf 16443662515) (lf 783705509597364358)) (node (lf 121506840682651) (lf 63227757748243) (lf 1056879) (lf 121506840682651)) (node (lf 4094009387) (lf 14094516378) (lf 128653330300956) (lf 4094009387)) (node (lf 279253966913945622) (lf 132506789404873) (lf 138553901154406) (lf 279253966913945622))) (node (node (lf 10403094675) (lf 1053955576194228362) (lf 139104933028021) (lf 10403094675)) (node (lf 123705863905425) (lf 14832836821) (lf 3162371) (lf 123705863905425)) (node (lf 96768768688294) (lf 139103322218701) (lf 117659421818926) (lf 96768768688294)) (node (lf 12416622745) (lf 129758144512170) (lf 12416622745) (lf 12416622745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ae295818b0b01 0xa522fac4250529 0x17de1578425071a 0x17e621184250b65) (w 0xa9a2fdc265047d 0x160a2fec2ab04ba 0x16122ffc5d9084e 0x17fe2ff84230862)) (q (w 0x174a1e1c1170785 0x17a300c5cb07aa 0xcfc11f4603806e 0x181621184f0867f) (w 0x17ea303c27706ad 0x182e15486098506 0x9a614e82690041 0x5ba306c1510309))) (q (q (w 0x4f410d460f822e 0x184e19584a88c23 0x18562b381510ad5 0x185e15b80f30735) (w 0x186621084290bb1 0x5c2305c60b0555 0xcac1cd461b8286 0x187e0e080088c3b)) (q (w 0x12aa310c3d50781 0x1896279862387aa 0x97412c82bb047d 0x60401c84008c4f) (w 0x18ae0b284d68c53 0x18b62ab82770abd 0xeb2317c1ff021d 0x69411a46318582)))) (q (q (q (w 0x18d616683ac8c67 0x22112c2250ad5 0x144a31bc0c9019a 0x18e628482370a06) (w 0xdec31dc2bd047d 0x18f61d483ad06fe 0xeaa31dc36b0c75 0xd0c11f837f0572)) (q (w 0x8fa31fc63d0692 0x8ca320c37f06f6 0x18ba321c4db02d2 0xcdc19f462f8406) (w 0xcfe15c823e866f 0x19162b6838f0add 0x8ca058c0830161 0xdd411f4647831e))) (q (q (w 0x192e0c7810e8c93 0x15b2326c4b7099d 0x1422327c577084a 0x15c2281c1070a06) (w 0x65432545098716 0x8bc0b182168ca3 0x19560a780088ca7 0x5440bf46578b02)) (q (w 0x196e0a884008cb3 0xffa32ec19b045d 0xdb41ac465f8766 0x198e16686408cc3) (w 0x15da332c4f30af9 0x174a331c57d0cc6 0x15ea333c4f709e6 0x174a334c57109f6))))) (q (q (q (q (w 0x8ca335c4f909fa 0xe402f466d8342 0x15aa337c2a90546 0x15b2113c567044e) (w 0x9e41ab46718532 0x15dc21085748ce7 0x15cc217856c8ceb 0x15b421585748cef)) (q (w 0x11140b2817e8cf3 0x15da33dc2c10326 0x15dc21185730c42 0x14242b7467d8ae6) (w 0x1a061d885748cff 0xec42e646838af2 0x19f633e857a8d0b 0x1a1e2e584fb0bb9))) (q (q (w 0x1a2602d814f0301 0xfaa313c627088d 0x1a2e222844304ce 0x1a3621484230bc1) (w 0x19ac2e784fb0bd5 0x1a3e0da82168cd7 0x1a46132826b088d 0x1a4e01e84010771)) (q (w 0xb6a34ac28b083d 0x12a234bc23b047a 0x954154469988de 0x42408682088d37) (w 0x9bc16e835e8d3b 0x86c04481c68d3f 0x6bc10746a1842e 0xec427384548d47)))) (q (q (q (w 0x110c145841c8d4b 0xc8415546a7888e 0x1aa61c6856d06be 0xc9a355c12f024d) (w 0xd7c13882a1066e 0x114a356c2ed0146 0x29c19386af85ba 0x15e423784e704a6)) (q (w 0x12a2358c337092a 0x1ac4359c5390662 0x138412982ab04e2 0x15e4237838d0ada) (w 0x101c26546b5892a 0xafc35cc5770d6f 0xdcc11f82470552 0x24176835906c2))) (q (q (w 0x18dc354827904e2 0x15b427384e10d6a 0x12542bc846f071a 0x1ab435946b58cfe) (w 0x15b427082790012 0x1abc1af46b3871a 0x139c31b86b30d5f 0x1aee24a857908de)) (q (w 0x15e423784e70d5d 0x11142bb46af892a 0xfbc0c3818b080a 0x13bc27584e702e6) (w 0x1afe172823e8d7b 0x134137829d0d79 0x1b060d784548d7b 0x1af435780cf0ad6)))))) (q (q (q (q (q (w 0x15c2b38525022e 0x139c35a86bb00ba 0x12742b4838d0ada 0x15e423784990ae6) (w 0xe2235ac67f092a 0xc9c1ab82ff0512 0x54151845305ba 0x139c01a805f04a6)) (q (w 0x139c36046bb8cfe 0x17402b86ba8d83 0x15ac06880350012 0x15a424a85790d82) (w 0xaaa35dc67f093a 0x34c00486c384a6 0x15ac35780d10d76 0x12542bc846f0d82))) (q (q (w 0x15f433f849d0ad2 0xcc4077839c8d5f 0x1ac41548539055a 0xe342b684e104a6) (w 0x21410c439d86c6 0xd641c482ff064e 0xe7400480d105da 0x15b4357827904e2)) (q (w 0x153c360856b071a 0x11bc0f685750d6a 0x125434185790af6 0x12742b484990ae6) (w 0x1ac62b8857d0cfe 0x23c35dc1ab08a9 0xe2418386b1064a 0x2417680d106b2)))) (q (q (q (w 0x1b042b584e7073a 0x12742b4857908de 0x153c357827104f2 0x1254341857d0d6a) (w 0x15d433f84990ae6 0xe342b681ed0af6 0x344359408f8ae2 0x45c35e4325800a)) (q (w 0x15c358c5670a4a 0x23c192800900ba 0x1b042b586af04f2 0x1a0c2bc846f0d6a) (w 0x126424a85690ae6 0x15f42ba856d093a 0xe340f6857b0cfe 0x101c1f9408f8ae2))) (q (q (w 0x1b1627086228d7b 0x1342363c1cd0431 0x50c0ba46c9843e 0x772365c4ef09d6) (w 0x123c33f46cd89de 0x13fa047c08f0d9f 0x428284ff8a42 0x4fc0a286d1820e)) (q (w 0x5161e984a6827f 0xd4329815b042d 0x23c36585a10432 0x1b4e0d5816d009a) (w 0x149406880570011 0x15ac10e80350ada 0x2c09f46d5871a 0x87401a816d00be))))) (q (q (q (q (w 0x6242b5813d0356 0x5cc09e86d500c6 0x1b2c0d881ad02ea 0x6ac02684ef09d6) (w 0x18e2ba86d30af2 0x18e03184950cfd 0x7720c4c46f0af5 0x15aa031c4ef00c6)) (q (w 0x2436086af064a 0x17402d86b508de 0x15d42b3857b0af2 0x123c1c6856d0afa) (w 0x1a0c2b8867f092a 0x18c0d6c67f092a 0x18c08b81ac80c7 0x115c18781de80c7))) (q (q (w 0x15ca0d6c4ef09ce 0xc9633f830f8932 0x12742b4406380c6 0x18e33f80630d5f) (w 0x2235ac18702e5 0x1ab602d85390d5a 0x2406886c10ad5 0x15b402e805b0d5a)) (q (w 0x3d411846c1871a 0x45c35a822e8da7 0x23c27784eb0ace 0xeec24f86c1009a) (w 0x7cc22581d90942 0xc941d8857100c6 0x177424c85c680c7 0x123424785be811f)))) (q (q (q (w 0x123c2bd408f811e 0x18e031867f064b 0x1b3c0c4c1890af9 0x1712031c57500c6) (w 0x171a35ac48b091e 0x1ad635a85ef092a 0x19fc360c4950af1 0x125c2e2406380c6)) (q (w 0x12542cd45918b22 0x19fa2c8c591093a 0x18e03186af8d5e 0x8ba367c25d04b5) (w 0x1ad236ac15b02c6 0x7840f181f3035e 0x1b661d883f08daf 0x111a268c40709a1))) (q (q (w 0x7415446db8336 0x1b7e23784568dbb 0xa9a370c1f303c1 0x572367c2ab0d9e) (w 0x6140c186e382c6 0xe2617c83888dcb 0x862373c1ab03bd 0x12a235dc4e70d76)) (q (w 0x9c41ce46e983e6 0x242a782530556 0x1aec06880cf01a6 0x139c22a81af0ad6) (w 0x12742b4838d0ada 0x15e4247857b08de 0x1a0c2b8857d092a 0x19fc24c84950ae6))))))) (q (q (q (q (q (q (w 0x1740ab406380c6 0xe7601b80cf0c6e 0x107c35dc2bf047d 0xc84172828f0546) (w 0x842375c35f06b6 0x84627784e7035e 0x1854376c11702e9 0x13bc275804d0422)) (q (w 0x15e42b9849d0ad2 0x59437580c5027a 0x12541db83fd0806 0x15b403182770932) (w 0x132a375c67f071a 0xaac190835706c2 0xff423784050dd6 0x9dc1db857b0af2))) (q (q (w 0x15f42478499092a 0x139c270867f0ada 0x16e2031c38d00c6 0x132a2d7c5af091e) (w 0xf420146eb86c6 0x9dc15546ef8076 0x18e03185708de3 0x110c222826705ad)) (q (w 0xdc01c84028de7 0x6b623781ac8deb 0xffa37bc11702e5 0xe342b646f98812) (w 0x9dc37ec5710df7 0x1c0600f81828dff 0xba381c1af03b9 0xc74010826d026a)))) (q (q (q (w 0x1c1620484d4826b 0x1740c381710acd 0x13401b8009045e 0x13ac1af86a905da) (w 0x4f437d867f09de 0x45c0c5816e8d53 0x1aa406282110c2a 0xff409e84090aee)) (q (w 0x15e429283b70806 0x1bfc03184ef09d6 0x19fc24c8573092a 0x7cc29c80fd0ae2) (w 0x19fc247857b03da 0x7b4118416f8d5e 0x11620b7c16f0d53 0x122c1db46af835e))) (q (q (w 0x126c1db46fb891a 0x14ac0b84707892e 0x19261b886488a57 0x14ac2c0470986ae) (w 0x8ba295c4ef09d6 0xd7c1ce81050c5e 0x1740bc800905da 0x1bf4208813d0a56)) (q (w 0x173c2018037009a 0x12541db83fd0812 0x19fc24c80630dfe 0x344176835e873b) (w 0x15c0ab80090a57 0xff4208839d00b2 0x100c01b86fd00c6 0x19fc24c8495076e))))) (q (q (q (q (w 0x13ac376439d8dfe 0x314356458189de 0x159c30a805d0422 0xf5425583310b02) (w 0x15a42bd85790aee 0x5bc270804d073a 0x4f42b9848f093a 0xedc1fe84090806)) (q (w 0x1bfc33f8499092a 0x8fa0b7c6fd00c6 0x91c1cec35706e2 0x1bf40b782ab0642) (w 0x12541db83fd081e 0x1bfc031867f0932 0x91c207839c82df 0xedc15583fd0642))) (q (q (w 0x19fc37e8499092a 0x8c21cec6ff00c6 0x55c10c81c7039a 0xd7c176800900ba) (w 0xdc24e86fd02de 0xff4208839d0806 0x19fc24c8495076e 0x8c2356c0630dfe)) (q (w 0x1364244870b83aa 0x1a5c132832706a2 0x15c00a82a305b6 0x123c37e816f04a6) (w 0xff42078409073a 0x19fc24c8495076e 0x5be35680630dfe 0x91c1518265064d)))) (q (q (q (w 0xd5c1b88697847e 0x5bc00482ed0106 0xff401b840f0d5a 0x126424a83b70806) (w 0x1bfc1ce867f0dfa 0x1224315416f80c6 0xdc40ae839d821a 0x1ab61af835701a2)) (q (w 0x18ac37fc3010911 0x20c0ae8327021a 0xbb424a848f01a2 0x139c1fa85748e1b) (w 0x12642b9868309d6 0x1c3e33f849502de 0x18c09e86ad04de 0xbb424a848f02de))) (q (q (w 0x34410d46ad8cfe 0x1c4e00486ad0e23 0x1c561bc863706b1 0x1c5e19b80a3064d) (w 0x7cc38cc1af03bd 0x1c760cd85768e37 0x41c28a85210a09 0xfd422c814105c2)) (q (w 0x11cc23881dd022a 0x13bc27584e70d66 0x6bc247857b04de 0x12542bc849d0ad2) (w 0x50620d84da822b 0x444321817f0336 0x6bc08a835303ba 0x15ec2bc856b03e6)))))) (q (q (q (q (q (w 0x142427785750ad2 0x15cc341848f093a 0x19fc24a816f0932 0x41437e827100c6) (w 0x14e42b886fd00b2 0x1b2a08ac0630e2a 0x4542b34471822e 0x15d42b4856b08e2)) (q (w 0x9c415087130e2e 0x15cc24e86fd02de 0x1ab403b804d0932 0x1de004867f05da) (w 0x20c1b883750d2d 0xbb403b835f06ae 0x1bf433f80630012 0xdc41ba85fa80ef))) (q (q (w 0x136208ac3570546 0x85c350847183a2 0x11cc0b2815a88e7 0x1ac42b4450589b6) (w 0x15cc341849d0aea 0x15c24a816f0932 0x1740318253022a 0x19fc18d80770dfa)) (q (w 0x456357856a80af 0x1a0c27385690af2 0x14861ce815a8a2b 0x148423983510435) (w 0xc9c16e82e50a2a 0x94c02e801500ae 0x1bf40b7806300ee 0x15cc24a848f093a)))) (q (q (q (w 0x145202bc67f0932 0xe41af82dd0436 0x5bc02b8035006e 0x12642b98495093a) (w 0x148423940578cfe 0xb941558279069e 0x1254247849d0642 0x135415f841a80ef)) (q (w 0x1362239c489047e 0x3441ac451588da 0x8fc00483710d2f 0xaa4138824704a6) (w 0x1bf433f8063054e 0x29c00446ad80ae 0xcdc38b83270d5f 0x1bf433f82710536))) (q (q (w 0x3441298008866f 0x1bf433f835f0556 0xdc429046b180ae 0x1412290c3590436) (w 0x1274358852106a6 0x15c03b8495091e 0x18c0b7867f0dfa 0x34c13c835e8a0b)) (q (w 0x5bc03180770a0a 0x1de02b86fd0cfe 0xc8412386490ce5 0x1922282c2790556) (w 0x14861558357048e 0x27427786d70ad5 0xcdc3048539064e 0xdc411f82470552))))) (q (q (q (q (w 0x15a408b85050a12 0x12642b98567093a 0x15c290827100ee 0xcde37e80630cfe) (w 0x15e42b581430421 0x125419b8359018a 0x15d433f849d0ad2 0x1de03b856702de)) (q (w 0x49c084810b08e5 0x9c41a7823f04d2 0xb9415582a90012 0x1dc191832105da) (w 0x1264247849d02de 0x1bf402b8505092a 0x50203bc0630cfe 0x13520a0c23f057e))) (q (q (w 0xe74244818102d2 0x5061548141021a 0x123c19082e5069e 0x502108c271092a) (w 0x1254247823f048e 0x5940b481808283 0x136c031426989b6 0x13641808326866f)) (q (w 0x60c38680090036 0xcdc20d843d0302 0x8441ac85050536 0x19fc37e82710282) (w 0x15c03b826902de 0x4b40c0414180c6 0x1b940ae812b066f 0x50415486ad04a6)))) (q (q (q (w 0x141424c849d04d2 0x1bf402b80770422 0x506031816f0cfe 0x614096801b0255) (w 0x4f438742698302 0xaa4304832704d2 0x5041b8823f048e 0x5bc13782710422)) (q (w 0x1bf402b8499093a 0x1de03b80630cfe 0x1dc15583210a41 0x18c33f86fd00ae) (w 0x18e01d818480af 0xd7a03bc40507dd 0xb7422c41418646 0x84617d82f082df))) (q (q (w 0xaa2134c1f9045d 0x10f420d439d857e 0x23c1d886b488e7 0x135618284da811f) (w 0xeb4282c3690c75 0xb041d345098752 0x182613b835e8a43 0x188a31dc3d30955)) (q (w 0x4f41f9467f865e 0xce4138823e8d5b 0xbac1af46b1866a 0x1ad612882aa8d67) (w 0xd5a365c36b047d 0xf5425346d786d6 0x111409b83ea8dfb 0x9b411f470d8882)))))))) (q (q (q (q (q (q (q (w 0xce411f470f8602 0x13bc3704713866a 0x1c5e1a3823e8e2b 0xd6238fc08d06b1) (w 0x10142654721850a 0xda436547238882 0x1c5608b87148e4b 0xcfa393c2770545)) (q (w 0xb041514729857a 0x1cb623684a88e57 0x8dc00084ff0a1d 0x25404880270046) (w 0x8e07680b5016e 0x8cc11881330411 0x256166823e8123 0xd341d682890751))) (q (q (w 0x41a27fc239047a 0x9941d4450f8c72 0xadc1cd46398756 0x1cc615682968e5f) (w 0xd7a399c36d09b1 0xb241d547218e42 0x7d405b47358206 0x12641db4737804a)) (q (w 0xf413f4739892a 0x122239dc35906ae 0xb62230c1d108c2 0x8ec1d383a901f2) (w 0xa3c20e473d847a 0x1d060d284428e7f 0x12e4210840707dd 0xf761ee84468e87)))) (q (q (q (w 0x1d161a48343047d 0x25238bc3410e2d 0x5a439f4095858e 0x85a39fc4470882) (w 0xcc4255474783a2 0x6123a5c3d50e93 0xd41534337866e 0x17fc278474d807a)) (q (w 0x1d4620783fc8e9f 0xe6a3a9c27d0805 0xd841cb42b18562 0x1d5e09681288eab) (w 0xe5a3acc2450629 0x144c11b475b86c6 0x1d7625d84f08a27 0xef231fc1010c7d))) (q (q (w 0x64151475f875e 0xcbc3744761854e 0x1d8e16087608dd3 0x8ba3b2c1010461) (w 0x11b42654767834a 0xa8c3b0825a8ed3 0x1db619d83a68ed7 0x1dbe147828706ad)) (q (w 0xe9a3b8c2450621 0x1b5a3b9c28f0516 0x144411b46d784ea 0xf5427c84a4846f) (w 0x1dd6069835e8a23 0x181a3bbc2450779 0x13d4278477986d2 0x185e27e86168ef7))))) (q (q (q (q (w 0x1cf23bec4fd0e5d 0xc7c09a437d86fa 0xc7e1c58314826b 0x19c239ec4fb0e95) (w 0x140400046718c8a 0x41e28381068003 0x145a1c8c51b0721 0x147411b45018a3a)) (q (w 0xe4628e8390846f 0x1182000c50d0001 0xa2c239446185f6 0x141e01d869288e7) (w 0xff2286c38f0ee1 0x10a4278451784ea 0x4241f584468a37 0x1c3428ec41d02d2))) (q (q (w 0x1406280850a8d27 0x862285c03b02b5 0x9c43b5474b8116 0x1dfe209870c8ee3) (w 0x110422381690839 0xb2407c83aa8f03 0x68408747838702 0x1e1e14183568f0b)) (q (w 0x129a3c4c3b108a5 0x814087478b83e6 0xbec26c478d8402 0xf661ec850e8f1f) (w 0x100c287c165083d 0x5c004479187fa 0x147e11b851e8f27 0x13c23cac46f0a21)))) (q (q (q (w 0x1d840044797897a 0x1e6e1aa874d0f33 0x13623cec4bf09e1 0x3141ac479f88fa) (w 0x1e4613b87908f43 0x8fa3d1c1fb0da5 0x11521c2c385070e 0x69c1194387875e)) (q (w 0x98412e84408f4b 0x111413384428f4f 0x1eae0d384468f53 0x21d9c3b307f9) (w 0xa6414a8031001a 0xc5403c82e30a32 0xa1c13f40018622 0x1e620484da801b))) (q (q (w 0x1154229807b05c1 0xb8e205851685c3 0xd6a28bc46f0d6d 0x136a28cc0d304fa) (w 0x74424446b78c92 0x1ebe1a982188f5b 0xe6a3d8c46d0a21 0x33c10c47b3855e)) (q (w 0x1ede0f9873c8f6b 0xbc23dcc0cb0435 0x1b5c3ddc35b0116 0x1ef611e836b04ea) (w 0x1e023dfc0950755 0x2343a547c184d6 0x53410d474b85e2 0x1efc19a83a88f87)))))) (q (q (q (q (q (w 0x8e41ef87808f8b 0x1f2614584da8f8f 0x1c045827f06b5 0x1cca3e5c73b05e2) (w 0x1f404d47cd88da 0xe6203ec0c10186 0xdcc11f409b86c6 0xa3c28740c186ee)) (q (w 0xe62061c3fd0806 0x81c1184373855e 0xf6e28f83da86ef 0x8fa287c2dd06ad) (w 0x17ea1a2c34b068a 0x11021a5c2ff0512 0x1eec1ab451f8816 0x1eee20884da8bf7))) (q (q (w 0x13623a8c2750ea1 0x103c26d47cf88fe 0x1f4e23f810e8fa3 0x1f5614182850ed9) (w 0x1d0a28fc0950a3d 0xa2411f47d784de 0x1f6620a84d68513 0x1e44061823d0bf5)) (q (w 0x181c17b85fa8fb7 0xa8c12f876a8fbb 0x1f8617b86068fbf 0x55a3f1c2710bf5) (w 0xbec30347e582ca 0x1e7c11f47e7860a 0x1fa625e851a8f3f 0x8623edc2770fb5)))) (q (q (q (w 0x1fae068835f011a 0xa9a3e8c7d1047d 0x9ec20187ed806e 0x1f8617f87e08fdf) (w 0x1e6a3f8c2490545 0x9dc303835b0116 0x1936237864c8f37 0x132a3f9c0fd0461)) (q (w 0xe562378395086e 0x136221bc44f03bd 0x3dc118444f86f2 0x8cc0cf862e8feb) (w 0x98415147f78462 0xbbc068835e8ff3 0x1ff614384408ff7 0x1e0235dc2bb0d75))) (q (q (w 0x1ffe11f82bf07c6 0x1e0228ec2870a39 0x147438647fd8ffa 0x1c361f087408a3b) (w 0x12923a0c2550555 0x104c26d480188de 0x201609681249007 0x862403c23d0835)) (q (w 0xdac3f148098c3e 0x1f4632087d08fc7 0x135a405c78d045d 0xd1c320480d88fe) (w 0x1362407c3ad0756 0x11e426b481188f2 0x8fc14784409027 0x205e04682f0902b))))) (q (q (q (q (w 0x148240cc2b90e2d 0x5a426b481b86da 0x26e15b809a903b 0x133240fc363099d) (w 0x1a62410c4e909c6 0x4dc1f6482389c6 0xadc1cc482584d6 0x60c09183b4904f)) (q (w 0x1d541ad482982a2 0x20ae09e81708eab 0x872416c0eb0ef9 0x6ec087482f82a2) (w 0x134625c84d09063 0x136a419c0590301 0x33c10d483586f6 0x5c0bd8804906f))) (q (q (w 0x20e602a8182900b 0x60a41dc1510435 0xaaa41ec3c5087e 0x4ac0c2483f80b6) (w 0x7c0c24841866e 0x211613b87dc9087 0xd5a365c2ff0d95 0x8ca423c35b0116)) (q (w 0xbdc1ac484981d6 0x11ac24f484b85fe 0x6ec10b484d876a 0x21461c78000909f) (w 0x8d2429c2c30755 0x8c242ac1a30406 0x67c119485783fe 0x86242dc10f10b3)))) (q (q (q (w 0x1640c1485d8382 0x21860b484da90bf 0x5fa431c1310255 0x124c2cd4865823a) (w 0x117417d848890cf 0x1de03b84da90d3 0xbe05d8139005d 0xfc205dc0f10a9d)) (q (w 0x19241ac40f18286 0x21ae3e0851c8273 0x71a436c2bf0545 0x44433e486f83a2) (w 0x4f41fa4871830a 0x50c1fa4873830a 0x4240c9868a90eb 0x21e6042800890ef))) (q (q (w 0xd7c1ad82f90511 0x9bc1fa428984ba 0x100c3f283fc90f7 0xaac14482a68fcb) (w 0x21f613b84028513 0xf0243fc18b0a51 0x68411743c1822e 0xefe1d883be9103)) (q (w 0x1a7e1fa869f08b1 0x1dd417882f906b5 0x221613783f29107 0x106a0d6c1af0359) (w 0xbe4178488782d2 0xe76125839c9113 0xafc3c082610551 0xdc43c781389117))))))) (q (q (q (q (q (q (w 0x27c37043718476 0x1e3e40c880e8dc3 0x96a3c4c4e70f11 0x97c12d481984c2) (w 0xffc1438402911b 0x1d7627a875c911f 0x22462b6804f0a49 0xffa449c2290ad1)) (q (w 0x8942b44895881a 0x225e0688008844b 0x6040bf8017006a 0x51c44dc21b1133) (w 0x5fc01a8792913b 0x227408747938302 0x228610181ff113f 0x7ec449c8930acd))) (q (q (w 0x22860fd82251142 0x228410181ff0c95 0x1222325c1fb1126 0x136c450c4d7060a) (w 0x22960f382169147 0x229e2bc8189094d 0x1bf2454c4e3094d 0x64c3c948ab89c6)) (q (w 0x22be0f4817e915b 0xffa458c14d1149 0x5fa1c3c4e9070e 0x1eea459c133025e) (w 0x12223ddc4111142 0x18ac0b284d589aa 0x22d620a88769143 0x85a45bc41107fd)))) (q (q (q (w 0x135424348b9839a 0x1356206868a890f 0xac245dc095088d 0x169a158c4ef09c6) (w 0xcc430b473d8e7a 0x22fe2048442917b 0xe041d5828d01d1 0xd7c390827e851b)) (q (w 0xbe136802e8703 0x1c8636381c70431 0x208a460c4e30951 0x11d426b48238662) (w 0xacc02782989187 0x231627784ed048a 0x544463c28f0835 0x22e4464c4d909ae))) (q (q (w 0x192c11848cb83aa 0x54420148cd8a72 0x23461e8849e919f 0x62446048d38772) (w 0x23062bd85790662 0x15da46ac2050469 0xd8434b48ab9156 0x23661d783f091af)) (q (w 0x11ac0a884930769 0x22e42e808b0e22 0x231e26b88c709b1 0x34410c48db83aa) (w 0x63c0ca810f0372 0x8c246ec8930466 0x1d842b648cb9196 0x11aa46fc2ad0566))))) (q (q (q (q (w 0x15e446c835186a2 0x13a427183610a2e 0x23662ba840709da 0x15cc010825505b1) (w 0x4d431280af09fe 0xeac31c8329005e 0x2cc36388d90752 0x15c40ea81cd03da)) (q (w 0x2334100857b117a 0x240bb817909de 0x15f409e814f11ba 0x65408782311196) (w 0x14940cd8577031e 0x73410b88930332 0x63c0ca810f0462 0x185410b402f9126))) (q (q (w 0x82c11881cd005e 0x63c0ca810f02da 0x48c0c1402f9126 0x43c08d8838815f) (w 0x4d60a3814f0012 0x14602a80510011 0x8ca09ac1350302 0xb3c11f402f805e)) (q (w 0x64c08742c98592 0x52444a44ff832e 0x20e622b85788c2b 0x572309c6130add) (w 0x22cc44ac183006e 0x2336099812f0212 0x1f1e11d80950f8d 0x1bca30ec4fb0c39)))) (q (q (q (w 0xb3420a81a10472 0x412379c2d1057e 0xf406a48d986f2 0x105437986b691bb) (w 0x111c1f186488de7 0x80425a48e18f9e 0x10e621c834b11c7 0xd1411887ab11b1)) (q (w 0xe4c23f8201096a 0x19041a388e28f57 0x238421d87ab0ae2 0x1f3c406828f0872) (w 0x814117434788fe 0x1eae04a83a68873 0x1152406c1a50871 0x203408748e18d06))) (q (q (w 0x102426b4347868e 0x238e4488170901b 0x3ac07987a50a49 0x23961b08539072e) (w 0x86401d86db02b5 0x1b6e26b8409042e 0x6d40e6865d1125 0x130c33186da91cf)) (q (w 0x136236dc4d9086a 0x15c4198866911ca 0x23961a3857b0a72 0x2392474c2d1047d) (w 0x33c1ac46db8db6 0x23ae21384f091cb 0x15ea379c6f30889 0x7d42b488ed8922)))))) (q (q (q (q (q (w 0x140c01280b903de 0xca406d82230442 0x40429c80eb074e 0x153c1b282b50a26) (w 0x40c292828101f6 0x13341b082ad0756 0x131c26284f500ce 0x9406e80d90992)) (q (w 0x36e13b82a68173 0x13c205cc0b90aed 0xae4325864f0c8a 0x4043a283ab0462) (w 0x9c03341ef867a 0x2e42818513056a 0x88c11081ef0a72 0xd9c06c836501ba))) (q (q (w 0x13141b0857709ea 0x15ac25d857c8173 0x175427d85f281b3 0xcbc29e41ef8cce) (w 0x12742b741f58b56 0x15ea15ac2250503 0x14e410582b5065e 0xad42488224856b)) (q (w 0x99c1f642b58416 0x140e1058224898b 0x144e195832f0a81 0x144c2a5832d0ba5) (w 0x16f4198853e8a27 0x16f619885388a7f 0x654333c1f90469 0xfa421f818091df)))) (q (q (q (w 0x8f416c48f184ce 0xa0c3e548f38476 0x171a47ac3a30bf6 0x115229fc5130a7e) (w 0x63c11748f78312 0x664413852491f3 0x23ee32e822f0aee 0xe9a01bc03702fd)) (q (w 0x192c3b248fd855a 0x15ec195856e91ff 0x15c4480c491093a 0x82c11282b511fe) (w 0x149404d854e856b 0x26e07580fd01ea 0x60a314c1530c51 0x1d1431a4037806e))) (q (q (w 0x6943c248ff8472 0xb0416988909207 0x241e2498578920b 0x242609b81310305) (w 0x1a9a445c2391115 0x81c3b243e587ca 0x2436122831e9217 0x1d1a121c24307b5)) (q (w 0x68c08743db82a2 0xeac19a8728921f 0x244e38983ac9223 0x186a48ac483047d) (w 0x5a4239461b885a 0x245e07a885688e7 0xdda42ac0fd10a9 0x13cc326437781ea))))) (q (q (q (q (w 0x134627a84d08c9b 0x1eea1b9c4fd06e5 0x130407847bb821a 0x145e25e851681e3) (w 0x1352465c10d1195 0x4241f244d58212 0x90e122824287cb 0x132a48cc4f309e1)) (q (w 0x8e43b8491b89ea 0x207e27b881e8ee3 0x26a48ec4fb0735 0x13ac1ca409b89fa) (w 0x21462158850872b 0x22a1b9c38d06e5 0x10b4078408b8382 0xe3627c851681e3))) (q (q (w 0xe5228bc4b71231 0x59420d439589be 0x247e34e822e9233 0x3523d6c45f0f59) (w 0xa22490c003000a 0xf1c431492384ee 0x7dc11743c7803e 0xdc0b2815c924b)) (q (w 0x2494087403782fe 0x7e40fb810e924f 0x24ae11c841c9253 0x1a2a496c21f0c99) (w 0x1c1c0f48615006e 0x89c0fc89290936 0x1a2a30ac20b0a06 0xfaa497c1210232)))) (q (q (q (w 0x1854117492b9256 0x140a30ac5030922 0x126c28149318922 0x15ec31185729267) (w 0x185415a84e30aee 0xef230ac1ed1262 0x8ba311c311089a 0x1d6230ac9330c2a)) (q (w 0x40c292475989de 0xabc15989318ae2 0x87c237881e9267 0x24d6122867c903f) (w 0x55a49bc6170a71 0x24e61ff83fd007e 0x55a49dc20b044d 0x197c1d9803f02c6))) (q (q (w 0x6de0db81ea8767 0x197e02e805b0011 0x21c236ec05d0db9 0x9440048491007e) (w 0x24ec21a85030152 0xf542bd40a98482 0xc542b742518ae6 0xaa415382410152)) (q (w 0x1b7404e82b509de 0x19840c448719276 0x15e42bd83d5094a 0x126c24b84910ae6) (w 0x21c432f8083010e 0x140c49d82b509c6 0x197c050893690e3 0x66429282b509de))))))))) (q (q (q (q (q (q (q (q (w 0x24de28186151276 0x904054831f0add 0x15c449b82a9054e 0xad404e86dd10e2) (w 0x9dc37140a99276 0x19f40888185007e 0xaa415382410922 0x185424d84350416)) (q (w 0x197a18fc5031276 0x2a418f817b036e 0x6540c7810f03ee 0x2a628186151276) (w 0x9140bdc49b0ae5 0x126c2488250836f 0x6dc31142518a06 0x15e42bd856f0a22))) (q (q (w 0x125c248849d0ae6 0x140c15a84ef0936 0x13b412880a90ada 0x8c41d184d88153) (w 0x8c44168570836f 0x14442368189036e 0x12442b985790af6 0x7dc054849b092e)) (q (w 0x63c0ca8525021e 0x140c15a84ef0332 0x107a054c93b0c2a 0x19420dbc3ff111e) (w 0x9ec367425183ee 0x11bc2e442b58006 0xd4c1fe431f8b8a 0x188e03c84090a07)))) (q (q (q (w 0x185449d80a90e39 0x7dc0fc889e8153 0x1974054856b0336 0x19f60a8889a8c2b) (w 0x227c0ea808b1181 0x51c3c686a70276 0x192c29c81ed0e22 0x66c054856b0cfa)) (q (w 0x240a7889a8dc7 0x2a42b5819b0dc6 0x22b410d46e38ae2 0x1d2238ec005028e) (w 0x1e34353857b07a6 0x7b427186e30e3a 0x15ac33e864b0a72 0x1b8e2b8819b0152))) (q (q (w 0x138c0ea863b0db5 0x2a42b581ed09de 0x1b6e32585390662 0x41406f872d09b1) (w 0x138c10986db026a 0xcc4054856b03da 0x192c29c85710af6 0x12a4236844e8e5b)) (q (w 0x1cb43638135020a 0x226c3c6857b0662 0x7b427180050e3a 0x15c40cd864b0a72) (w 0x4d6054856b0dc6 0x41415f838501cd 0x104c03680610092 0x20422184470306))))) (q (q (q (q (w 0x824004813b025e 0x86c3638219029e 0x31c08240618c96 0x111c0c1872d00da) (w 0x15ac09d812f1166 0x1b6a073c64b0152 0x184073889f11ce 0x15c40cd878d0af6)) (q (w 0x4d4054856b0dc6 0x18420a86f280c3 0x15ba030c19b0dc6 0x12640c480e78dd2) (w 0x138c34584930af2 0x229a09ac57b0336 0xfac249857b09c6 0x4ec09a841d0472))) (q (q (w 0x7b42b486a707a6 0x22743c6867d0a72 0x2a42b586150c96 0x1cca09ac65d0336) (w 0x4ec087838583aa 0x754434873a883b 0x111c33182c109b2 0x19f421a8413083a)) (q (w 0x1854030889d0f1a 0x4d4261865d0336 0x111220ec0a90ad6 0x130c20e84db0cc6) (w 0x185432e8061026a 0x24a2030c19b086a 0x66c01782350cda 0x186054856b00c2)))) (q (q (q (w 0x21604280830431 0x41209ac19b0465 0x192426c441d81be 0xb141608104889f) (w 0x198e0f282168c2b 0x1b6e03084911125 0x1a3c371c50b0431 0x4a40f546f3821a)) (q (w 0x15b238ec0050106 0x14942b889010562 0x7ac00b801f0de2 0x8bc0d38101014a) (w 0x24379823101d6 0x42c0fb849b0e3a 0x1a3c47382190076 0xac60308893044e))) (q (q (w 0x1024396c36d09b5 0x15b413787308e93 0x1de44488357074e 0x8442b383690602) (w 0x121627784ed090a 0x15b413788910e61 0xbf41ab8607074e 0x2642b383690606)) (q (w 0x4143a4848503ae 0x1b6c27784ed019e 0x125c11781a70462 0x86438e86f3093a) (w 0x7dc11388e70936 0xac403088930216 0xc0e0d282688563 0x224a242c2b11205)))))) (q (q (q (q (q (w 0x111a398c0611252 0x4042b8463b8c76 0x20b6197832b0a72 0x12a2438c485045d) (w 0x121c3ec488f8312 0x15e4447889d882a 0xac42718331092e 0x184449873103da)) (q (w 0x192c29c86db0af6 0x59410b42b190e2 0xb04222888f83ce 0x15e434188f6914f) (w 0x59410b81ab037e 0x1b6c26a868b09d2 0x7e4398849b0ae6 0x89c449848510e2))) (q (q (w 0x1054396422780c2 0x1cc41588571044e 0xccc1ec422790e2 0xac627184a9094e) (w 0x1d62199c1030461 0x198c0be43d9865e 0x63c0a388ae82fb 0x6d40874485821e)) (q (w 0x1a3c0bb822e89ab 0xcb4247856e8cc7 0x149445e877d0af6 0x15dc07584ef0a72) (w 0x15c407a80f7044e 0x1b6e112802f01f6 0x88e11187318a9e 0x86c1ad813d1109)))) (q (q (q (w 0x1d6611284ed09d2 0x13a40d584671071 0x1b4241cc2dd098e 0x115c01880250362) (w 0x237c032806707e6 0x3ac27684e9030e 0x14e400582270aee 0xbc08185250202)) (q (w 0x9609e8569044a 0x7b43c682b10af5 0x88411182270aee 0x14e4263836506ce) (w 0x1cc41b185710202 0x75a018c225005e 0x15e422e82e70132 0xc41178651004a))) (q (q (w 0xd5441c8217028e 0x40406b889305ba 0x1d6406980d10012 0xd8c2b8802f0aea) (w 0xd8406e84c70992 0x1cc411282230442 0x13b427486ac804b 0x1ca413f40318992)) (q (w 0x73c1d383090506 0x61c32880b903a2 0xc410b889b06c2 0x1494012835704de) (w 0x34c08182271126 0x15c401785750eb2 0x8941b084c906c6 0xbec0eb40258e62))))) (q (q (q (q (w 0x1c04155403185fa 0x1ce43de406580ba 0x54432d8403083e 0x2e61c3857880cf) (w 0x6ec0338275083e 0x6ac0c78195021e 0x85c388821b0f26 0x131c2b8802502a2)) (q (w 0x89444984c306c6 0x15e2012c731044e 0x1bec05c80678312 0x107c08783ff0376) (w 0x9d43c9818f032a 0x89411388930986 0x11343a140dd8356 0x15bc194809f0626))) (q (q (w 0x9fc14187d5074e 0x130c0c4826f09de 0xe9c47884b48363 0x197c1388717091a) (w 0x15a42bc81890362 0x15dc44984c30a72 0xbc2ba8101044e 0x24cc2b641b1844a)) (q (w 0x89c2bb8225005e 0x7440d884ca8443 0x138c08581bb1172 0x34c1a9802509d2) (w 0x86c06e8575080e 0x15dc11282170e22 0x194444d40dd844e 0x376449822501ba)))) (q (q (q (w 0x8ba111c4c300cd 0xfa2158c205032a 0x1af42ba42fd84ce 0x13a406e813d02a2) (w 0x15dc112889309da 0x132a06ec26f044e 0x24cc01743878446 0x107e1138577044a)) (q (w 0x9427484e30995 0x101c32d8574889b 0x1bec2014457880a 0xd042fd44c782a2) (w 0x1326112802f0742 0x15bc2b986830eed 0x12d41e986bd89da 0x11b4245848d0992))) (q (q (w 0x9427484e30996 0x131c113857708ae 0x1326112889301ba 0x85c388848b038d) (w 0x80408781470da3 0x89444982b10992 0x1a82264c56d091e 0x224c112810f028e)) (q (w 0xfa413387f88e03 0x1d661d287de87d3 0x5e42fe833f054d 0x1d6425a87470902) (w 0x1c04100822f07d2 0x1324245848f091a 0x89401788930562 0x26219fc0dd044e))))))) (q (q (q (q (q (q (w 0x22c23581d70062 0xed40dd84cb08da 0x1a540ca865b021e 0x13a427188f9045e) (w 0x9439880d70986 0x37422b802f0202 0x89444982270aee 0x243b4808a8063)) (q (w 0xc4115868900ca 0x9427484e3093e 0x15dc06e8457005e 0xcfc1128893044e) (w 0xfa624a83868063 0x9427484e30062 0x89c2bb80dd08ae 0xc619f82251126))) (q (q (w 0xfa2264c7fb093d 0x2426484e909c6 0xc43b082a700b6 0x15dc06e8457004a) (w 0xcfc1128893044e 0xfa602e87408063 0x138c0188493070d 0x37422b802509d2)) (q (w 0x89444982270aee 0x115c2264031867e 0x224c113857701ba 0x27c1ec40dd844a) (w 0x14e42b4857b0ade 0x12542498573070f 0xc42b680dd0446 0xcfc112802f0202)))) (q (q (q (w 0xbc07583728063 0x941138577044a 0x19206ec0310ae2 0x6ec10c846b06aa) (w 0x20a40a3811b021e 0x197c00481810306 0x224c11286890116 0x4140a3883280cb)) (q (w 0xbc117864b0f1a 0x88a045c893044a 0x15b4045846d00ca 0x1cc406b803101ba) (w 0x9427484e30996 0x66404d8104804b 0xbc44984ef004a 0x35c1138577044a))) (q (q (w 0x9601885710e62 0x101c2ba82770cb5 0x3742b68025080a 0x89c2bb8893044a) (w 0xc609183b6804b 0x194402e81bb030a 0x85c388889b0012 0x88a032c893044a)) (q (w 0x6ec1db80b9091a 0x85c44d81ab0ca2 0x101c2ba815107fe 0x15dc1128893080a) (w 0x131c112408b844e 0xc400440b99126 0x1340c281b7007a 0x88c05c826f052e))))) (q (q (q (q (w 0x88408788210376 0x13bc276818f032a 0x22c01282270986 0x1c4410b856d1126) (w 0x224a018c2250436 0xc601882251136 0x61434a83cd0549 0x9ec02d8507076e)) (q (w 0x85c10d80650376 0x63c0ca81b7021e 0x226c11282271126 0x89444984c30062) (w 0x19606882248063 0x23426888d70449 0x89c2bb8065043a 0x240188575004a))) (q (q (w 0x894344818100ba 0x9426840659126 0x89c2bb80310aea 0xaac0d888208173) (w 0x34c0c28009003e 0x86c3a3865f0376 0xd8c2b88711042e 0xc4045802506c2)) (q (w 0x43c112802f0456 0x153c4498195031e 0x15dc26880650db6 0xc42ba8025044e) (w 0x35e41b822480cb 0x9411384d10aed 0x86c11240dd8aea 0x1af43b682228363)))) (q (q (q (w 0xd8c2b883610062 0x133406b854f0172 0x9427180650ada 0x2142110c08b09d2) (w 0x112c24a856f048a 0x15b420f85750442 0x153c05c836500ca 0x88601883bb01ae)) (q (w 0x15bc04f82430629 0xf541eb857b0eda 0x89c2bb84ef0442 0xd842b480650ada) (w 0x40429c836506ce 0x153c05c83630ae2 0x886112802f01ae 0x126400c882511a5))) (q (q (w 0x48c3c98185091a 0xca411085730926 0xc41138893074e 0x2e41b083630ae2) (w 0x6c406880d30012 0x88611280d70a9e 0x65400c84c511a5 0x48c3c98185091a)) (q (w 0x122c47a42438926 0x224c1218573070e 0x24080856d0062 0x23cc0d880d101a6) (w 0xd8c2b881030442 0xbc06b854f0172 0xc61138065044a 0x15ec1ea81f31151)))))) (q (q (q (q (q (w 0x15a411385770446 0x1264247857300cb 0x14e401881b1892a 0x2e41b185710202) (w 0x89401780d70a9e 0x2e61b183728063 0x894018815101b9 0x1a0c1f840d79126)) (q (w 0x27c0d8856e81bb 0xd8c2b881010a72 0xbc26886db0a9e 0x15d401282270aee) (w 0x224c112803102a2 0x26c2b841b18ad2 0x89401784ef0202 0x12d204dc2270aee))) (q (q (w 0x2084236848d05fa 0x94113878d0562 0x224c01881470116 0x192110c3a7044a) (w 0x15bc24c8573092a 0xca4110857b065e 0x41c0c6816080cb 0x1040498027046e)) (q (w 0x1cdc01180b5016e 0x15dc01780eb03e6 0x4f40458025044e 0x6c42b482250062) (w 0x1c5c44282908047 0x8c2bd8221074a 0x40c292804500ca 0xd8c1b383650ae2)))) (q (q (q (w 0x13b427480d706c2 0x53c09e808b005e 0x5440a384190aea 0x89c44982250062) (w 0x8e36d854f0986 0x8e011809b0a71 0x9624b849100cd 0x9e0cf81a309a9)) (q (w 0x22018c1bf042d 0x13a406e4041806a 0x15f42ba840709da 0x59424384d7008b) (w 0x7dc2bb810f029a 0x125c2b981f9044e 0x4f4054856b0936 0x19e08688da80cb))) (q (q (w 0x15cc3b583870ad9 0x13642448493092a 0x8f41458287051e 0x224c030841b0472) (w 0x15ba045c0230afa 0x124c24a85730cfe 0x15ec04584d7090e 0x19c44f81090872)) (q (w 0x15dc115857d0cfa 0x224c017802300c2 0x7b4054856b09c6 0x85a045c64b0a72) (w 0x22c24881e700ca 0x1eea032c0a90ad6 0x1222045c14d0062 0x24e46388a3100e))))) (q (q (q (q (w 0x184463846d1155 0x194011857d11f2 0x1264073409b9126 0x138c0f9809b0ae6) (w 0x231c236857b0ad2 0x8c2be88f900c2 0x2a42b5815100ca 0xc3c30940b59126)) (q (w 0x11b42bd84e30136 0x15c40a888f9118e 0xbc05a85390202 0x2a42b580230afa) (w 0x26e449806100ca 0x13bc24c861d0add 0x15c415b857b01d6 0xbc05a85390202))) (q (q (w 0x15ac11781990a4a 0x1842bb80650152 0x23842b940b59126 0x15e404d81db016a) (w 0x544463846d08f2 0x43c030856909d2 0x15f4117819511f2 0x194054856b0046)) (q (w 0x1d1c399409b9126 0x8bc0ca88f9021e 0x2a42b580230afa 0x15c205ac89300ca) (w 0x13641b080b511f6 0x13bc271809b0e8e 0x23e4087802f01d6 0x8c2be822f032a)))) (q (q (q (w 0x224c03280a90ad6 0x2d441385708137 0x1f3c463836102a2 0x43c292809b08fe) (w 0x8bc47c8199032a 0x1842bb80eb0afa 0x138c449802f0046 0x194054856b09de)) (q (w 0x102030c4910047 0x5a44514041802a 0x20b4140409b8126 0x15ec03282310a22) (w 0x89c2bb802300c2 0x6dc0b483fe816b 0x35e0c58524816f 0x2d601180b502f5))) (q (q (w 0x100a06ec065045d 0x11b426c83530e0e 0x15e405a81890436 0x15ac03080230062) (w 0x194117809b0152 0x2d40c48217036a 0x8c03080310af2 0x2d621a80a90ad6)) (q (w 0x2d605a82270aed 0x4f42bb80930089 0x2a42b58151028e 0x126c2b98491016a) (w 0xaac2b640e78046 0xc541fa824504de 0x4f427784ed09d2 0x24ac3534161816a)))))))) (q (q (q (q (q (q (q (w 0x6c624b8022831b 0x7c37889350ad9 0x12742b981290ade 0x56c0d4806b0936) (w 0x8c40b18177025a 0x2d40118065045e 0x1860308111044e 0x149446286f10ad9)) (q (w 0x6540d1856702b6 0x194c1138577016a 0x104117849b0ae6 0x8640418009003a) (w 0x15bc0f580a90ad6 0x8c0328061093a 0xaa4486856c8253 0x6a4081806f0ae2))) (q (q (w 0x1a0c0b041b7844e 0x4a40db81510aea 0x740528539065e 0x8c404180410012) (w 0x15ec2b78219045e 0x127404e86530ae6 0x1840f5849b0922 0x194054856b0362)) (q (w 0x1b52020c0b50046 0x19426a81470f86 0x8c02080b50426 0x39a030c0a90ad6) (w 0x1040da81bf044e 0x39e054856b0046 0x184084827702b5 0x15dc2b388c50ada)))) (q (q (q (w 0x3740138525044e 0x2d4020849b0ae6 0x12742b780a90ad6 0x1ca2094c0e70046) (w 0xff43b0869506e2 0x84c462856d0252 0x56c2b381bd0012 0x15c438380610212)) (q (w 0x20b424d85730efa 0x12442bd849d0ade 0x8c013852501d6 0x13bc113857701ba) (w 0x15ac05a80410462 0x9e07380650152 0x15ac013803b0431 0x15ca020c0b50152))) (q (q (w 0x4f424d8093008a 0x52c0aa82270aee 0x8c0da81bf004e 0x104054856b016a) (w 0x8e01188ed0942 0x15da013c32f0a21 0x19342bd40418f2a 0x1862118572808b)) (q (w 0x2032c2450ad9 0x12dc4834001848a 0x3760a38710816b 0x39e2d981170b1d) (w 0x4a6218842d0bad 0x13620a5c0a90c35 0x12d41a2871711b2 0x8c426b84130876))))) (q (q (q (q (w 0x1d9c3e9822f034e 0x1a8a0b0c22f0342 0x105408741b1897e 0x135c0b082050402) (w 0x1c0a0b0c161095a 0x16920dbc229022e 0x1220dfc4bf097a 0xce07480e50066)) (q (w 0x602024c0a90e05 0x4ac001801702ba 0x576162844681d3 0x83a0edc0a90eb9) (w 0x53445b41e78152 0x83e08b86e0840b 0x13c2051c0a30d5d 0x15c27842218152))) (q (q (w 0x165c08b85d68447 0x16d2112c1730c36 0x3c211bc433085a 0x6641194243880e) (w 0xa46180834c8517 0xa5e122842f0531 0x86214cc11b0305 0x9dc42342fd8372)) (q (w 0xc3e13b87628603 0xcfe20582730801 0x19121b2c0a90445 0x3d4119436784ee) (w 0xe1e15c877086e7 0xeee08087450a11 0x19421e6c11102fd 0x1f8a1b9c373122e)))) (q (q (q (w 0x87c0f343d7847a 0xfd615c874487b3 0x1cca20cc1cd0cb9 0x5c431441f88f2) (w 0xf3609e83cc889b 0x88222bc729074d 0xdb402b4487897e 0x131e1f188ba8943)) (q (w 0xd063df83410751 0x6c21b2c4bf06c9 0xd0c16441b18152 0x1362264c3a90756) (w 0x7fc3b244d188ea 0x13b60ea84d889d3 0x141e09d88bf1199 0x1712276c4ed045d))) (q (q (w 0x10c42784613897e 0x192e07f83ac8c3b 0x1114348828f047d 0x44e08981dc8c9b) (w 0x44a0eec0a90419 0x804118411383e2 0x83638b863483e3 0x111232dc47709b1)) (q (w 0x40c429467f8812 0x193617f864c8d13 0x13a411982030f09 0x111a34ac1010462) (w 0x19041d446a38582 0x1bd401d82888d7b 0x5a420046db8806 0xb2c47446f582c6)))))) (q (q (q (q (q (w 0x141e0cb85068597 0x111a380c1d509ad 0x231a381c3df05a2 0xf9c11f473188fe) (w 0x1d0617d873a8e6f 0x13223aec2cf0c81 0x1a342eb40ff81fe 0x51c35344c98c32)) (q (w 0x1a360a787b88c33 0x17923b2c1650435 0x17405747678fd2 0x15dc2498060815f) (w 0x12e425b85e280c3 0xf0e12283c28ed3 0x6123b5c4930ced 0x10842db477780ba))) (q (q (w 0xcac2f547938856 0x1ee61cc8397056e 0x6460a381910301 0x1bda3dfc09f0a71) (w 0xcac3be47c38862 0x1f563be85e88fa7 0x71c003815b0e21 0x1b8e37182168fc7)) (q (w 0x1fe621984270b6d 0xd7401f83f902b5 0x86426d84610eca 0x20dc1bc80cf09b2) (w 0xfc1fc800c8ecb 0x201e26a86e2801b 0x15d43cbc7970af1 0x17bc3b385dc9043)))) (q (q (q (w 0x209648385728ecf 0x22413c1d1021d 0x32e06580c7818e 0xfca414c4bd0af1) (w 0x10cc2b646118c22 0x20ce1bc84da905b 0x178a41cc163021d 0x6fe0df85a90982)) (q (w 0x214604981a5021d 0x179225ec4bd0bcd 0x214e2f385e102c2 0x218e2ba84c10ad5) (w 0x15da438c10d118d 0x12ec2d240d781ae 0x130425c85ac8b4b 0x169c0a185e0910b))) (q (q (w 0x15d425c857c913f 0x42c08681a89157 0x2ee05d8524915b 0x169a30dc61b0ad5) (w 0x12fc2bc487f90fe 0x12fc25d85f0915f 0x16b425b85a8916f 0x20b40b848b7916e)) (q (w 0x14943e9856e905b 0x223e9c5770af6 0x3bc2a748bd84fa 0x102438640ef8a72) (w 0x8bc0d38104917f 0x20a42ba48c18462 0x23161b185629053 0x17ca466c19f021d))))) (q (q (q (q (w 0x185422248c5918a 0x1494079853891a7 0x235e0fc863281e7 0x1f922d2c8850b49) (w 0x10c40bd47e584ee 0x125c2bc851702f7 0x2276086889c91b7 0xedc46fc4091271)) (q (w 0x17c2470c49b113a 0x36a25ec769097a 0x8c40d4806b00de 0x1eec08781f7124a) (w 0x1bcc04947698922 0x37c46048e789aa 0x7dc37980790462 0x227426a8219021e))) (q (q (w 0x11a406148e982c2 0x179a234c35b06be 0x205a2d2c8850b4a 0xde4472821906e2) (w 0x3dc42c4371819e 0x1bce0da86f2902f 0x23a23a7c16d0e9d 0x101426d48858606)) (q (w 0x207640e88c691cb 0x1cf62d5873d0b45 0x136c24484170e81 0xf8435348e989b2) (w 0x13c2476c109034a 0x1ecc2b648f18046 0x1a0c47280f08f67 0x15ac0b688e10aea)))) (q (q (q (w 0x1e742bc40f18ae6 0x8c218856b092e 0x8c2470c49b0ae6 0xadc2bb48e581d6) (w 0x3dc0da85251206 0x33c118822f0432 0xe5c1cd83630a9e 0x238448088e5036b)) (q (w 0x236c2bd48f58afa 0x8c2be88f503fa 0x14940b4890e91b7 0xd8415b84db0f9e) (w 0x3ac11783970736 0x125c44285770462 0x1da43d948f58726 0x14940cf81a311ce))) (q (q (w 0x3ac11788f50efa 0x125c44285770462 0xe4c05988e111b6 0x1e5a3b4c90102da) (w 0x22c2ba842d092e 0x7dc0fe81f9021e 0x8c47088db0ed2 0x1da60b481a88117)) (q (w 0x18723cbc8c5072d 0x14f42a685430976 0x177230ec08b0046 0x177c2ed855d103e) (w 0x22dc47884310b46 0x126c30e84970da6 0x10c4111461d8922 0x8c1c9849b0a86))))))) (q (q (q (q (q (q (w 0x7ec2a6853d0976 0x14e2111c61d0116 0x12fc475461d8116 0x14f401184970a92) (w 0x1e8c30e47b38a8e 0x1e8e24b889c8c3b 0x23040fb81f9021e 0x1874111839302c2)) (q (w 0x167a3d9c08b0f66 0x8c3a7481f8c26 0xe5c1b080f08e9f 0x126c24b84911202) (w 0x17fc3ce40f18446 0x126c24b80f10af2 0x7ec2b587f30176 0x8c0b6861d0f66))) (q (q (w 0xd6c1c4835e81e3 0x43c31186f28447 0xe2644084d50432 0x14e40fd89010369) (w 0x2ec2be80f10116 0x22c29c81fb0da6 0x18760fd87f2836b 0x126c0d283b70711)) (q (w 0x12743e94389845e 0x1b4c05d83890922 0x7ec24b861d036a 0x5b404580f10a72) (w 0x148c15b85608117 0x17b2078c39b0eb6 0x169a0dac5370e5e 0x14de29485238efa)))) (q (q (q (w 0x14f2078c0f10369 0x208c2d541b58e7a 0x2a429e85ad0b52 0xa5e1c782968c3b) (w 0x1baa397c1611139 0x10bc1e146eb89ee 0x12ee25d86c88787 0x1c72364c37b09b1)) (q (w 0x8ec263471d8112 0x1cf611487c2898f 0x8923d9c4fb0951 0xe2c3dc42258152) (w 0x1ee611481e28717 0x186a3e1c3530435 0x12dc3bd461b8046 0x61c780008ef7))) (q (q (w 0x44a1c7c0a90e31 0x11dc36441138452 0xe5627283948d93 0x892331c1f70cc5) (w 0x1a3c08742258252 0x1f4e458810e8e33 0x2142375c4070dd5 0x1fce37988a302d2)) (q (w 0x100a411c165021d 0x200c48a4885917a 0x249244ec64909b2 0x58c0ad48bd915a) (w 0x199e0d1866691b7 0x15f2470c1f70461 0x15e43a788e7896e 0x239c478474f8936))))) (q (q (q (q (w 0x23ae24b857902f6 0x2082032c0650ae5 0x7dc3e948218046 0x14421c4c38903f2) (w 0xe242bb87cd8f9a 0x15ec0b6849b0ae6 0x15aa1c4c08b0ae2 0x8c41083890f3a)) (q (w 0x40429c832f11d6 0x15bc2bd808b0ae2 0x5ee0bd84970af2 0x208c0b2885104d1) (w 0x2292134c8a30436 0x8bc39d86151232 0x8443f98773074e 0xdb406887330dfe))) (q (q (w 0x9a4451810101f6 0xdc408242698de6 0xe9c3f388f286e3 0xdb439986ff0912) (w 0x14cc25f85288713 0x152425f853c8a67 0xf5c44384da8c2b 0x62c297479d86da)) (q (w 0x5ea297c143113e 0x7d42cf417b8922 0x8cc0fb878483eb 0x23323e9c8d70462) (w 0x199c118823303ee 0x1fce0fd82308ccf 0x1f4a410c7450759 0x8c23a7c74f02f6)))) (q (q (q (w 0x208c38c485182f6 0x221e451809b0822 0x173c2d0842706c9 0x1bfc26c43658ba2) (w 0xd941b6889f8752 0x21440fc8233110e 0x5ec3a788e10116 0x22e248817b0fa6)) (q (w 0x13c0bdc2b3052d 0x1704197854486cb 0xc441c82328e9f 0xdb4321403191c2) (w 0x21461b683aa8c87 0x1b62045c4970115 0x6542b34887880e 0x196246bc08b119b))) (q (q (w 0x235c11741198232 0xe2c29a48d783f2 0x172a1c5c5d30b8e 0x17542e885cf0f2a) (w 0x33c26a821891d7 0x41427880a90a6e 0x12f4075853f11d6 0x14de0cc818f0992)) (q (w 0x1b4c117819901e1 0x1704375855881e3 0xcac18f85c90b86 0x3c636984bd01e2) (w 0x34432b80a503d5 0x135410c82170cc6 0x63c078810f0b42 0x14dc1108567045e)))))) (q (q (q (w 0x132425e88d701d6 0x3c60458567045e 0x23143be80f50a25 0x171c2f585350716) (w 0x8bc0cc80f10ba6 0x3c6045856701d6 0x86c1c5c147021d 0x13c405481b5019e)) (q (w 0x7b426484bd020a 0x374028817c836b 0x18740fb810f028e 0x6d427881fb03da) (w 0x8ac0fb84c9097a 0x1804454405183f6 0x17442e7846f0a2e 0x7b426480510baa))) (w 0x2402a810480a3 0x5f410d80d3019e 0x6ec14701ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282283578217531748765074587727),(6,130305953980587),(17,63),(18,16912932981),(19,4464634545523806363673),(23,102816552321087),(24,1094477526070526112),(25,66498447125093785481150608),(27,8744810635517526139046),(32,8855000171862177931352),(34,1116961434782892092),(36,517946396499173414),(40,1544941102932606370550401233655610501254638505883176214622),(43,1835103),(48,16309420143),(49,788221204657979531),(50,126457662332999),(51,1139542662825058485),(59,76472675207517362363056202),(60,139104396075228),(62,534854176828936409132123234440),(66,12550594707),(69,963870934161932335),(71,65977879126102),(72,1116992775226917016),(73,76473708765688922161709228),(74,132506252378321),(77,76473708765688922161709233),(81,118207768879242),(84,516155),(87,1040445325188653191),(88,963870386218524806),(90,15503171707),(91,9298240006267967250602),(92,4612194978516896579613),(93,85771571437601),(96,14832697501),(97,9298240006267967611082),(99,842259452384067718),(101,102814874558598),(107,131951059410991),(108,16912957563),(109,129206576603278),(110,4543722796712238365424326882369688),(115,8486430115490425069607),(116,4746653355894328173782950527434919),(119,85772108308513),(120,23021416409799551524972934033385087938007143546974),(121,83572548182049),(127,123709823328401),(131,222104838832168),(137,544965794837422121),(138,6862738297802988339255),(140,8670811988390934077609),(148,128658296397871),(154,16174669984),(156,139102315413658),(159,32340684347767820887670790),(160,118211057238167),(162,1049409090042626104),(165,481917598943272974),(174,1085495067438088337),(176,16980582641),(183,950326599302791218),(189,4169428079254035374094),(196,138555109056627),(198,5111781311226231937892171847663784),(200,842269349196734606),(214,309521584070567438007828676663),(216,517946946456313882),(219,4243215040154167599151),(223,133056611958907),(237,563012083211026491),(238,549472143847866410),(243,549472143847866394),(247,138555109933185),(248,16711590048),(250,9150548933144977547322),(258,1139539913509134509),(262,9187564039926302974112),(263,36573806464468972835561497),(264,1103514963975757970),(272,576527829895462971),(273,9298167931629888307354),(274,70730646769417284110114830),(275,1974335),(283,128656685785135),(289,4612194984015730008111),(296,101717107941551),(308,42041866003513379571418252363756322977),(320,1499222),(324,113813010727054),(325,11745362065),(326,1013422626838913172),(328,9150688561780017922200),(331,463918595744325646),(332,792729753027199111),(344,16711540905),(346,8671005660219421343883),(356,123709286916241),(357,132505379938449),(368,102158733285470935664214100),(369,132506923581645),(382,102816485163155),(384,129207381909651),(385,16174735529),(391,1085496717913743495),(399,9298249001915302977622),(402,1761400),(409,15101001873),(411,96218677321870),(415,1085496716705767594),(416,1121528813467697312),(418,136903761952921),(419,139104932995244),(421,14832836817),(424,9003105606939358675099),(434,4169428079254035619857),(435,129206979223647),(440,626470808155594322321305960592),(441,11745337497),(443,16711393433),(446,8855450584058294812829),(448,1053957775351300234),(450,139103321923765),(451,1035951623716331725),(452,626472622208523650901497774224),(453,842272098110234792),(454,4612231017211802509404),(455,517946396499173398),(456,1824010632019230798),(458,309521584070648515997811310680),(462,1085481323139809415),(473,73450951463264431780536494),(477,123708951330969),(479,4243246591743059877926),(480,4058752127206894788655),(481,3800470679781707800623),(483,128106460790951),(486,96768767647783),(491,1089994819244777677),(492,4612235490020875804698),(493,1103511113872875695),(494,1121528813870252208),(498,9298280541963685331113),(500,1040445326933483655),(506,1013429227197423769),(524,132503299317935),(526,8265136729060617158800),(527,139104530210997),(539,35365323348697714247786518),(540,16711549097),(550,1049465169229701263),(551,16980541640),(555,1013430876934668495),(560,136355885244595),(564,76171292834334577591214234),(568,139102986346675),(569,130307833077937),(578,6899915550115830816936),(579,576523981604765755),(592,16980353119),(605,4722929492202868924445),(606,138554707361915),(610,1117024664621293736),(611,1121528813467541680),(612,131957100691567),(616,139104933011676),(618,842273747646120104),(628,15100977305),(630,139102986346672),(639,132503232192687),(640,2777395),(641,1062978719844114587),(642,123709890896079),(643,9335137971074227364009),(644,123709555335328),(645,1053937981860438171),(646,463919145969926223),(647,14765604947),(648,544999334170386520),(649,1117015863091470423),(650,16980344949),(651,4612231017211601076286),(652,129207381745803),(653,4722915980854969483326),(654,623996742093032377856596467912),(655,8892389116998885998797),(656,1085491220020134095),(657,594267437486686349255233503249),(661,118211057508499),(663,594281947880267333963476230187),(665,1089973374069727248),(671,1117015867252736089),(704,3800457151388492054542),(712,7651115062),(722,138554170097787),(727,113257751429198),(734,83571004678233),(762,4169387543009098809414),(763,508960089509019718),(764,126457662546031),(765,1089992070465749194),(766,113813011112078),(767,131956831797359),(769,783720353071489158),(770,4722915984153504366654),(771,129207381934287),(772,129206710821018),(773,977397681265098894),(774,1058448728514674830),(775,33249260347934903160397866),(776,56522964213658251386773578),(777,1089988765822926907),(778,1089973374606598168),(779,4169401061505165893649),(780,623994626214584604382704558251),(781,837728357784608782),(782,623996742129709650333498073144),(783,1094477525801844870),(784,4464621033075656671270),(785,1139543212648317083),(786,4612231016111619637304),(787,72846340956976084891861126),(788,1062978716488294539),(789,139104596893867),(790,914316493377355804),(791,12416549017),(792,1085491219751624864),(793,132503500562592),(794,1085491219751575712),(795,10537361542),(796,123709823721632),(797,72845455270019982231797816),(798,1139534415280070816),(799,139103322103961),(800,139103322218696),(801,139103321825440),(802,14362984543),(803,11745468576),(804,16980353224),(805,1013428677374058641),(806,1085489020795486384),(807,16107815023),(808,12081045679),(809,102816686686381),(810,842269349062525062),(812,1058448728581857446),(813,139104530170069),(814,16174743727),(815,113811198722191),(816,139103322128538),(817,842273747780362407),(818,16912490617),(819,12282232977),(820,16644833409),(821,136355549806721),(822,16174653600),(823,7674777888649368436870),(824,7896134265549435224078),(825,120960373612683),(826,16108044399),(827,15436726383),(828,15705161839),(829,8892344067255361183910),(830,129205167063215),(831,1139543212648169648),(832,128650578813027),(833,133056611278947),(834,8634085096041432768608),(835,1117019166458519654),(836,123709823770769),(837,9150670557827942449320),(838,102816082534539),(839,102816619602090),(840,132505715417264),(841,623996742093032377856596476104),(842,16175079577),(843,120960373448851),(844,4722929499351238246456),(845,1040445877024571527),(846,1116994424628682904),(847,381322408580641962601415589930),(848,1089973926376145066),(849,1085495068646301872),(850,4280162597888548659250),(851,9298244509318241452204),(852,1310777),(853,1035929631336022183),(854,6309335972843594014794),(855,968358042658816138),(856,1013429227600077003),(857,133605092835482),(858,1040449725315760270),(859,16980476104),(860,72540272106377651543695452),(861,132505379938511),(862,1139534415280013472),(863,118211661627592),(864,1761394),(865,968387732895285383),(866,4464621029226829250616),(867,102816753819802),(868,139104530211029),(869,123709890961608),(870,427872754617172006),(871,8486466158039661658246),(872,1121499123767738538),(873,12349317273),(874,1053943479552794762),(875,129207717478605),(876,36876480744838482845556778),(877,1058470171139195019),(878,936862533691826311),(879,4612235524110098776114),(880,4464503913093844484121),(881,1053945129088696492),(882,8633913992245169733770),(883,806178421918326806),(884,4722911482202070376473),(886,33249260347934903093248014),(887,129207784136843),(888,129206509420686),(889,1053945129424298158),(890,129206173704365),(891,33249260347934903160397838),(892,1139543212648317098),(893,2040035),(894,4722911482203815600184),(895,1117027414004408500),(896,139104060121269),(897,1085494517279621265),(898,1139544862318485724),(899,1859767),(900,139102315430088),(901,16443154592),(902,132506990731433),(903,134704738697353),(904,12550750355),(905,123709622509772),(906,36573806500493921026777110),(907,136904298930380),(908,842273747176341672),(909,36574249073735101912915990),(910,69520023853914703256576147),(911,120958292803731),(912,8929066406522781909138),(913,596757224307513005136652697692),(914,15101305032),(915,129206576603334),(916,123709286916303),(917,1085491219147604166),(918,16980476129),(919,139104463233197),(920,9335174029561348661420),(921,16980541665),(922,123709823754385),(923,1085495617529675945),(924,1859799),(925,1053963273178300620),(926,463901001410535438),(927,9298244509318241820880),(928,9039958559391059919052),(929,563012083009732682),(930,123709622419609),(931,134702725243050),(932,139104396075233),(933,1089988771796639931),(934,114363102093451),(935,8634040080387332194393),(936,139103993348301),(937,129207784259723),(938,61056436064227560790884384),(939,1035925232752582790),(940,69521536640073127620591777),(941,38690238350587407785787421),(942,1139534415615631505),(943,1022377595532795974),(944,114363102478471),(945,1085491219147604103),(946,1139547057717362845),(947,614091408131747426202198720574),(948,8855504605810728960144),(949,16309141615),(950,1121520017039089872),(951,15906521293),(952,1035945575999725773),(953,130307229155533),(954,115462278439051),(955,932341341542989959),(956,1058469621786099919),(957,4612203994514325225534),(958,4169401061505165950993),(959,76473708761179823231574216),(960,9298244509318241714380),(961,123708816728209),(962,132503232192680),(963,120960373629133),(964,4280162597888548659282),(965,4722911482203211227161),(966,16711622828),(967,9335174021313870815392),(968,9298240006267967496396),(969,131955220668523),(970,4612231017211802476632),(971,5111781285532536367389752655806496),(972,936862535503724682),(973,129207381917903),(974,626470808745980225566837170353),(975,1139547609688015048),(976,14765670427),(977,1139547061341315245),(978,16174547089),(979,132506990485703),(980,132506990485680),(981,1085491220020134100),(982,136355885252787),(983,121509659500722),(984,1103448436743397464),(985,544999333096521784),(986,12550815901),(987,4464621029226963197977),(988,247725470450499606),(989,1139547061408850093),(990,1090000317541171405),(991,83568722632727),(992,76171219020326789786992841),(993,121509659500714),(994,1085491220020125856),(995,9298244509318174744777),(996,139102986576077),(997,73148646153821141134328012),(998,9335065877741229105240),(999,139104932823221),(1000,1139539913442230472),(1001,16174735520),(1002,599235518769595480454243549201),(1003,914299451417124962),(1004,139104597450925),(1005,76171255940846431783010511),(1006,73148683047310937955098826),(1007,8486479672687237652682),(1008,129207180632271),(1009,599233708074473546525510582444),(1010,8670987641971212140682),(1011,134705946730703),(1012,4722884455657577889854),(1013,13557522579),(1014,936862535503929483),(1015,1058470171206344843),(1016,1040445877025063113),(1017,12282232985),(1018,12349317265),(1019,10738671761),(1020,131955220668463),(1021,133604220297363),(1022,9298244509318241714379),(1023,76171514199766512648708300),(1024,4722929499351238377560),(1025,139104395952333),(1026,100067437764751),(1027,8633918500243380732072),(1028,1094477524124123270),(1029,16711549100),(1030,139104597450987),(1031,1139547610023592096),(1032,139104530170037),(1033,139104530301109),(1034,8892375600151817486536),(1035,11611119761),(1036,1049465171377447046),(1037,1139543211977146575),(1038,1139544862251368625),(1039,1089988770051088470),(1040,1013424279059169433),(1041,130304208887976),(1042,933990),(1043,134702188298408),(1044,16242262139),(1045,6309281903255759478798),(1046,7600337807936665763854),(1047,1058448728716075162),(1048,1094477525802123432),(1049,16980476061),(1050,139104060448981),(1051,12550750365),(1052,98967926169768),(1053,129205167055002),(1054,8892380109248801398926),(1055,932356186829086859),(1056,8486322025257252274310),(1057,896312544523829383),(1058,8929282598548698480847),(1059,14765605011),(1060,1441825),(1061,14564368538),(1062,614092012594657280801826586802),(1063,133603213615274),(1064,139103322112160),(1065,1053910490579599466),(1066,11342651537),(1067,12148015257),(1068,11611144337),(1069,98967322099857),(1070,133603213394067),(1071,932341891634348177),(1072,139102986313901),(1073,15704998011),(1074,1040428282691272873),(1075,127005807755318),(1076,136355885244596),(1077,5111781311226121239406186403037387),(1078,1085481323207401670),(1079,1103514961828012178),(1080,1139544862251368629),(1081,433329189410821919893816623178),(1082,36876296263881447094837295),(1083,9150670557827942441133),(1084,98416425255046),(1085,7489927593560938135594),(1086,129207784562858),(1087,8855274904080005603375),(1088,16174743725),(1089,73147908202978552159813771),(1090,1058470168655708294),(1091,309521886302103419106020352042),(1092,1089992620221554834),(1093,9298244509316563935374),(1094,1035947225669755014),(1095,1067455928440643757),(1096,113259361722383),(1097,12215238719),(1098,70729023428980979902275750),(1099,102814740201606),(1100,842269899086971035),(1101,102816149790890),(1102,139104395788469),(1103,76473708765680674884976800),(1104,9335169527057608974507),(1105,1139547061408858292),(1106,102816753836202),(1107,596755108650700936755635683501),(1109,16913350779),(1110,1080963428250927248),(1111,16241352763),(1112,1058448729185902765),(1113,101716571013289),(1114,9335169526511208620205),(1115,138554706968699),(1116,102816753819818),(1117,1085495068646342832),(1118,1080964528030990480),(1119,1139543212648358057),(1120,1085490667847909528),(1121,139104933011692),(1122,9298275991627162722397),(1123,1139544862251368620),(1124,76473561182699992212930731),(1125,9335133468024087371936),(1126,11879653422),(1127,1058470170803527855),(1128,614091408057942482793086238886),(1129,72846488427326089379152024),(1130,136901010202784),(1131,963870936913674334),(1132,9335061429120404750480),(1133,1053939631262097546),(1134,914332989407846546),(1135,76473450479738993033724076),(1136,12282405024),(1137,62264992867876677941059626),(1138,1507361),(1139,16912441459),(1140,626472622208496621056121274541),(1142,1135039612953878697),(1143,100617059377312),(1144,70376932360286),(1148,12349464749),(1150,123709823844433),(1151,1085491218744606873),(1153,16174710961),(1154,1085491219280551951),(1155,1892466),(1156,128104850071694),(1157,16711950489),(1160,8302025744398761451680),(1161,1013428127618662560),(1163,12147990681),(1164,1080994218401956011),(1165,4612235521361185701980),(1166,4464548966684519170080),(1167,1116992774958588056),(1168,102265051635847),(1169,129206509060238),(1170,12282405040),(1171,100617126510760),(1172,12416639148),(1174,4612231017210392829981),(1175,74962293209700666021634215),(1176,10805313552),(1177,88518270001231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573595,get4 s2573595 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573595 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c06e84870b55 0x8ac0fd80510bde 0x235c26480f103ee 0x14624d808b0ace) (w 0x168206ec1510e31 0x2a42d385290efa 0x167c19585a081e3 0x3c605480f102fb)) (q (w 0x17e42ec842f0b6d 0x14a63ed84f1036b 0x22dc1db80eb01e2 0x144c36988c48a6f) (w 0x14d415b839b0732 0x14dc2e985c70bd6 0x8bc0c7819901ba 0x22c42d0451381d6))) (q (q (w 0x22c430e4537821e 0x7b40548537021e 0x14a229bc1fb03ee 0x19f429b88b7076e) (w 0x14446b85130456 0x14624d808b0ace 0x14ec013c46f004d 0x16242c5857f0b06)) (q (w 0x151a289c5870b0a 0x150a294c5c3065e 0x23c229bc5bf065e 0x168a25ec4c9097a) (w 0x16b42d485a7004e 0x19f2013c53d0b3e 0x14ee2b380dd031e 0x15ca013c0270b55)))) (q (q (q (w 0x15dc45b853d8c0a 0x14da013c0270152 0x14ec013457f8c0a 0x40446b808b097a) (w 0x18ea013c49b00a2 0x7dc087819100da 0x414460819b03da 0x9c181808b0ace)) (q (w 0x1e5c2e940518a7e 0x146075853f00a2 0x7ec036c65d0acd 0x79431b82148323) (w 0x5940bf8051023e 0x66c0fb868b021e 0x64418185670cba 0x177a028c08b004e))) (q (q (w 0x176a0f2c5e70fd2 0x177a10ac5e30852 0x85434c85e70852 0x89c2bd88b709e2) (w 0x7dc345810f081a 0x159c32e819b03da 0x64429f830300a2 0x14624d808b004e)) (q (w 0x12120c6c18d0d15 0x66c181865d124a 0x59424d88768323 0x1a6410a448582fe) (w 0x17c210ac8b709e2 0x146c29b41e583ca 0x7943b382150e9e 0x12144978121081a))))) (q (q (q (q (w 0x197449281ed021e 0x22dc0cd81010606 0x22c11385670322 0x111a013c02700a2) (w 0xcac28840519032 0x79605d85708243 0x8c210ac08b0a25 0x856013821504a2)) (q (w 0x852113c3610719 0x8cc01387f30936 0x125c01387d3004e 0x85619585ca804f) (w 0x9462008179054d 0xd5a013c49d004d 0x10ac2d9448585d6 0x127404585668857))) (q (q (w 0xdc60cc83708117 0x53c1b880a50011 0x198c0f580830d1e 0x135404d82190456) (w 0x9c0458195031e 0x1f2c3b784da814b 0x844052879d06da 0x198c24181eb0106)) (q (w 0x26c40e84d50432 0x22c115818f032a 0x208c45240a5804e 0x8bc49281f91146) (w 0x462052c027014a 0x3763dd80dd032a 0x29411988e10135 0x9c04580dd093a)))) (q (q (q (w 0x66c45a8926814b 0x125c05240dd8606 0x296013808b01ba 0x14e42a780ed0a49) (w 0x2a407885aa81db 0x148c25f87d481e3 0xdc607580f08233 0x5fa25ec0a90ad5)) (q (w 0x29425e4513912a 0x146e0cc822e897b 0x2940df84bd09e1 0x146c1b841bf8992) (w 0x12f6457856a86e3 0x22c28dc51b0209 0x168425f85d08a47 0x46629981190a6f))) (q (q (w 0x3ac29187f509e2 0x29404583710a7e 0x172c30b852c86e3 0x1fd42bb84230a86) (w 0x14fc04583710a36 0x9c0df87bb1252 0x3f407884f086e3 0x46405280eb06e2)) (q (w 0x294075837101fa 0x36c2fe82da8233 0x5e4117451b84ee 0x1d4413b84030a36) (w 0x22c1db8119036a 0x6fc1b880fd03f6 0xcac2e74119804e 0x16aa0dac5eb0b86)))))) (q (q (q (q (q (w 0x5f20dfc5ef097e 0x14dc0df832b0c26 0x16fc10a85dc82fb 0x6d40be84f10846) (w 0xdc407e80f10232 0x168a078c0eb014a 0x2a42d585a70f9a 0x12f429e85768233)) (q (w 0x3c401380a50232 0x2a42bf857a8233 0xcbc40f40a983ea 0x17aa0bec615037e) (w 0x4640be80a90a52 0x125c05280f10202 0x2a60ca8234814b 0x22c32388ef021d))) (q (q (w 0x29624e80a511c2 0x9c05280dd0115 0x26c0fc8030804f 0xc647082330462) (w 0x9a045c383113d 0x54443e40278936 0x3c60a98752814b 0x1fb208cc2770d9d)) (q (w 0x1dfc11f4153807e 0x97c13180be82fb 0x6fe21585d6836b 0x16d20fac6bb0545) (w 0x6fe0df8429085e 0x7ee2b984290ae9 0x7ac0988757088d 0x4c604180890e3a)))) (q (q (q (w 0xf601e80350d9d 0x9e402d86b30d9d 0x8d61738728842b 0x1d8a1b8c7b109b1) (w 0x12841b8442b90f6 0x15ac2bb82430afa 0x50c1d8832f0856 0x15ac2bc85730a72)) (q (w 0x12442bd84e709d6 0xf5c1dd85670936 0x15bc3228057092e 0x191400187e50aea) (w 0x1f9c39942438e0e 0x1d8c39487db06e3 0x174372827701b6 0x1c1c24b8243023e))) (q (q (w 0x90e322800300ae 0xc602b82690061 0x9a6275830d0779 0xc40c4830d894a) (w 0xf5427085790d06 0x15dc2bd849b0ae6 0x9a61348510877b 0x10ae2bc86830312)) (q (w 0x125c12184910779 0x125c0188242877b 0x14040d944a58922 0x72c179807b05c2) (w 0x129c22986a5071a 0xf54252857d063e 0x16442df85c30762 0x76427384e1077a))))) (q (q (q (q (w 0x90c10584910af6 0x1ee24d84970aea 0x139c27584a100ed 0x15c322876304de) (w 0x1ff41e9830c80ef 0x15cc3418077004a 0x15d4248857b09c2 0xb043b1849b092e)) (q (w 0x229a0d9c64500ae 0x1bcc08788810342 0x1dc34987fd07ce 0x6cc2c885bf0762) (w 0x76403d87630582 0xe1c2ba82430922 0x1de02b86450936 0x9a203dc4a109b5))) (q (q (w 0x9601283d50d06 0x126c24b85770ae6 0x16fc44385c28367 0x1ec2be81b30b22) (w 0x76427384eb1232 0xe1c2ba84910af6 0x1ddc09e80570936 0x6ce3228077023e)) (q (w 0x1a4c0e5c89d021d 0x6cc160839d032e 0x1743bb8183028e 0x126c1c38077023e) (w 0x90c322849100ae 0x1c1c399879080ef 0x1d8415c87290fce 0x191403b82770ec6)))) (q (q (q (w 0x1c4c02b407780ae 0x15c3948760823f 0x1de24e80768367 0x15e20ecc03d0429) (w 0x171210ac5730082 0xcbc10a42438f2a 0x15f4248857b0ade 0x2841ac836d0a72)) (q (w 0x125c02b8083010e 0x10aa043c0770012 0x15aa050c57b07aa 0x139c275868310ea) (w 0x159c24885750062 0x24250884704de 0x1d5c117403180ee 0x1a940f681ab03d6))) (q (q (w 0x942e2831f094e 0x15d424b84e10062 0x21c248857b07aa 0xc62b9857700ee) (w 0x63c043c1e9006d 0x85626d841b11f2 0x6f410e891900f5 0x15c32283d701a2)) (q (w 0x19141eb84a1042a 0x1dc0048057092e 0xec43a140318062 0x1f5c113884680f7) (w 0x15f401285c50762 0x15d4248857b0062 0x242bb8573092e 0x1284423402580ee))))))) (q (q (q (q (q (q (w 0x2401282770fb6 0x191424b83b700ee 0xc610884d8804b 0x6f600380d31105) (w 0xd7c1ad836905e1 0x9e401e821580ae 0x1dc0128497000e 0x23a2012c49d0c8a)) (q (w 0xdb426d841b021a 0x1a0c3a1421d80ae 0xd5c16e8788844f 0x11bc113826984de) (w 0xfba113c5790aea 0x1cca170c4e709d6 0x106a179c10d0dfe 0xdb426d82f3108a))) (q (q (w 0x17ea186c05707ae 0x85218fc23d050e 0x2413c874d092e 0x9402b82c100ee) (w 0x212c09d8130842b 0x574348817d07d6 0x374154866f00d6 0x14841d58717111a)) (q (w 0xb043b8807706da 0x37610a802500ae 0x1c5c3ac836710d5 0x4c602b82c10ee2) (w 0x1f7c36583670f81 0xb043b886310756 0x40c02f415d80ae 0x14841b4823f1116)))) (q (q (q (w 0xb043b8815d0262 0x1ac45d438d80ae 0x464393805f1032 0x1c1608077071a) (w 0x4c42908369042a 0x15c01280dd02ba 0x197404388d2842b 0x1dc41dd81910336)) (q (w 0x4c4290836f0582 0x15c01280dd02ba 0x5e445d4087842a 0x46439384031032) (w 0x854383808706ce 0x574098852106d2 0x15c160807701ba 0xce40be4025804a))) (q (q (w 0x1de160833b066a 0x1ff2012c49d0049 0x1f7c13b851d04d6 0x12740128644810f) (w 0x1d341ad40258936 0xbb434b40dd84f2 0x1cec13e83568233 0x5763e487128263)) (q (w 0x15f20c8c0250ad1 0x15e427088030d32 0x14e40f987130652 0x1db42bd83a7067a) (w 0x8560c8864500ae 0x87219dc7870e75 0x87602b84db0ee6 0xe360f981010a71))))) (q (q (q (q (w 0x1021dec19100ae 0x15c1d382150652 0x15cc247857b0af2 0x15da020c6450932) (w 0xcec11382e5012a 0x123c2bd80570082 0x10632284990ae6 0x1c4c26d831b0edd)) (q (w 0x25410e421580ae 0x8541d3833b05ca 0x123c02b80410afa 0xc6c36b40418c8a) (w 0x20c19342158e26 0x87632282590012 0x82c113c0fb1241 0x1b340c8420b80ae))) (q (q (w 0xc6e0d5821684b3 0x159c08b83bd04b2 0x64421e83f91132 0x159c482858084b3) (w 0x9641ff813d02a2 0xb3410e820b0ad6 0xea41d385730322 0x1b5c098835706b2)) (q (w 0x1bf42bb413180ae 0x15cc27081310417 0x11bc02b83a9077a 0xb9404a820a8263) (w 0x1914270846f0262 0xea41de83a70ae6 0x1454253413180ae 0x1e42bb83d509c2)))) (q (q (q (w 0x15f41d483bd0ae6 0x15ec02b82150262 0x1ce42bc8499091e 0x6b2020c0410c8a) (w 0x942b48057071a 0x6b6138811e8263 0x6b41ab83190545 0x6b602b83a70082)) (q (w 0xe4210ac22700ad 0x72409f810705be 0x6ac0e386df0226 0xfcc09e815f042e) (w 0x139c27584e1099a 0x11bc01280570726 0x15e42708800820f 0x15f4194878107a6))) (q (q (w 0x7cc08385488227 0x159c1e883d30956 0x1a6c12a805d002e 0xee40c8829309c2) (w 0x15d42bb84070016 0x15cc05082428017 0x85408985770016 0x15ec3a283290012)) (q (w 0x6b42be83d70e2e 0x10433980570756 0x2e1ab826f06b2 0x15bc2b581310af1) (w 0x41c34b800a820f 0x1c5c2bd857d0756 0x6b402b804107ae 0x2c17b874a8017)))))) (q (q (q (q (q (w 0x1c5c2bd83ab020e 0x15f402b804107ae 0xd9c3ee400b835a 0xf840e541138082) (w 0x95400b83d107be 0xee4012849f0d36 0x44c005830d05e6 0x6b402b83d70e2e)) (q (w 0x1c6c29c41318082 0x15bc2b587bf0af2 0x13bc09880090d2e 0x3742bd87450322) (w 0x6b402b83d70e2e 0x201446841318082 0x9ac12f86910552 0xc3409882f7069a))) (q (q (w 0x1c5c08983b90016 0x6b41eb80250e8a 0x15c1d380570082 0x166c03d85948017) (w 0x942cc85970b3a 0x159c356818480f7 0x101c1d882e08227 0x4c43c585448263)) (q (w 0x11bc270857307aa 0x4fe02b82c10aee 0xec438a88730acd 0x4fc2f385df0a9a) (w 0x44a09fc4e709d6 0x178c2f88715080e 0x4fc2f485db0a92 0x13ac056801b00f6)))) (q (q (q (w 0x15c160802509ce 0x23c3a1407b813a 0x1ec2f585f30bca 0xa6c19380830d5e) (w 0xd641ab826f053a 0xae408f830b0ce6 0x15c00582c10932 0xb94394407b8082)) (q (w 0x15c005807b0107 0x20c303407b8082 0x20c247807a8107 0x1ee02b80410016) (w 0x136c239891f0835 0x1e7c041c0250c7e 0xae416082bd0ef2 0x2c03d872905ca))) (q (q (w 0x12a203dc04100ae 0x15e2047c4e10d52 0x15ea04ec57d08de 0x2c1d28329011e) (w 0x23e2bd809d00ae 0x71c3a381cf0611 0x9bc1f9813d042e 0x139c27583570d2e)) (q (w 0x15d42038729004a 0x15c00582c10aee 0x6f400440ad8082 0x6f2089c2550536) (w 0x42c0e3411f84f2 0xf4409e84c5042e 0x13400b80d702e2 0x13bc1f482ab0ace))))) (q (q (q (q (w 0xb04161802509d6 0xd54308413f80ae 0x44c004813f04de 0x139c27580ad05d2) (w 0x15d420383b90e52 0x15c00582c10aee 0x2b6020807b023e 0x2842e282690261)) (q (w 0x15c00582c10aee 0x15ec04e857d0082 0xea2050c07b0aea 0x15cc04780ad020e) (w 0x15ec2be80570142 0x114c2bc408f80f6 0x10430382dd09ce 0x27404787db075e))) (q (q (w 0x15c00582c10af6 0x1234047c07b0082 0x9bc09885788143 0x15f4160857706ae) (w 0x15d402b80410016 0x452056c0a10ae6 0xc6a083c19109ce 0x13ac1f88459027a)) (q (w 0xec4083840709ce 0x15cc05682dd0af2 0xb042bb85750142 0x15c020800b0afa) (w 0x1f6c24683b68143 0x1ec160808f0142 0x1ee02080570016 0xb0403d82b90105)))) (q (q (q (w 0x20e02080570016 0x1ca404187e709b1 0x15c03d80410016 0xaf415c807b0f3e) (w 0x2e02b80410016 0x124c0054041892a 0x21c312857680f7 0xeac1de807b0ae6)) (q (w 0x15f42bd864500ae 0x1e6203dc3290082 0x20e32280dd108e 0x15cc36281f30a71) (w 0xae42bb87450926 0x15c194807b0582 0x15ec0c886450016 0x73c04b407b8082))) (q (q (w 0x404184884d00fe 0xf54253846d01f6 0xb9c1ac84930ae6 0xe9c1d48729077a) (w 0x15ec005802509c2 0x191403d85210aee 0x15ba03dc04100ae 0x20c410b40878f7e)) (q (w 0x56c0a5856b034a 0x66c0c385750ace 0x1a443058861009a 0x124c06e817d04be) (w 0xe9c00580410c8a 0x1b12047c05700f6 0x196c0478577077a 0xeac19484930ae6)))))))) (q (q (q (q (q (q (q (w 0x15c03d800b074e 0x1b24394408f8af6 0x1ec0208645011e 0x2c245800b00ae) (w 0x181c11a808280f7 0x1ec020864506ce 0xc92005c00b00ae 0xdac38983ad077a)) (q (w 0x1c8a020c0570016 0x2c1b084e709c2 0x15f423784e1028a 0x82c005805706da) (w 0x138423784990ae6 0x1041b6857d0af2 0x10619280570016 0x10203dc3d50ebd))) (q (q (w 0x1e2c29c4041892a 0xd3c13e83270146 0x246c20385750186 0x15ec2b9846f07aa) (w 0x97439c848f0932 0x15f404a823f0aee 0x139c27085790322 0xda41b5836d06c2)) (q (w 0x2c02b8041073e 0xdbc2a74041892a 0x1ae2041c00b00ae 0x92439385750f8e) (w 0x13842bd849f013a 0x15f41b0802509ce 0x8fc322850506da 0x15c005836906d6)))) (q (q (q (w 0x5e402f408f8082 0x1fbc201806b012b 0x131c13b80db0366 0x8fc282836d0ffe) (w 0x1c5c28486fb06d2 0x1914005836b011e 0xa8a04bc0570082 0x1fac004409d8fae)) (q (w 0x138425d856b023e 0x15d4203808306c2 0x23c37d86450fb6 0x1042be80970aee) (w 0x1f5c005805706da 0x1f6c2ba83b10496 0x15cc04b85770df6 0x8fc0478579091a))) (q (q (w 0xdb42be836906d6 0x2c020864500ae 0x1f6c2ba83b1013a 0x12342b980970aee) (w 0x15f404785790df6 0x2c322850506da 0x159a047c04100ae 0x92c00481d90782)) (q (w 0x19140c884eb0482 0x2c1b4836b047e 0x15cc1ea808f00ae 0x15aa04bc0410aee) (w 0x138404b84bb0ff6 0x15c1b6857d06c2 0x27604780830016 0xeec02e82090da9))))) (q (q (q (q (w 0x11ac10d861f0376 0x132c25d846d0ad6 0xd8401284e709c2 0x124c1da80830afa) (w 0xd3c1f3888b011e 0x984395827906a6 0x8fc282836d0e7e 0x15c005836906d6)) (q (w 0x1e12012c0410c8a 0x87c2b582190376 0x2c02b836d0afa 0x15aa050c08f0106) (w 0x159c0dd85810286 0x6440d0819b021e 0x222c02685750ae6 0x284267846d08d6))) (q (q (w 0xd4c0128405088a 0x13842be836107ce 0x984395834f09ce 0x8fc282836d0e7e) (w 0x191402b836906d6 0x124c1da800b0082 0x21742b54025811e 0x25c04e84bb06a6)) (q (w 0x124c041836109c2 0x15dc203857b011e 0xdb42be8575004a 0x159a04bc00b00ae) (w 0x187c09e805d0b02 0x11b42b5846b0436 0x9e402684cb0976 0xa8c154834f06a6)))) (q (q (q (w 0x942bb8407012e 0x139c2708575076a 0xdb42be819106c2 0x15c322800b0a0a) (w 0x23c24985730106 0x25420140258082 0x66c02f40838fde 0x20c231835f0e9a)) (q (w 0x6cc06d862700d6 0xdac11f872704c2 0x9dc3ef850906d2 0x14140478493004a) (w 0x15c02086450016 0x15dc03d8790812b 0x943938241012a 0x13ac2bd84930ae6))) (q (q (w 0x2c282836d06d6 0x23c02b80410c8a 0x961a782a48017 0x2e047848b0015) (w 0x1cea020c3350fa1 0x12a02bc23d05ce 0x1c6038807502ce 0xe3a03ac14f1081)) (q (w 0x2c278407b813e 0x13e427985ec811f 0x1e4c21285e0812b 0x27601b8444812f) (w 0x2862c6873d0b45 0x28e27984f50bd5 0x76a056c0f30ae1 0x2c1cb40c38016)))))) (q (q (q (q (q (w 0x1e4c04b85b481bb 0x3ce16783ac812f 0x17ca083c00b0441 0x2c1cc4095812a) (w 0x2a610180a88227 0x1c0a08ac2cf0c95 0x10243d4411f833a 0x15b415785768263)) (q (w 0x16e427c85b6827f 0x15ec27c85768297 0x59e0d0844882bf 0x1762079c10301e5) (w 0x14d20bec5dd09f2 0x2b20c8c4f90566 0x6b6075819d8516 0x59a0d9c3390c81))) (q (q (w 0x68c46a4167882a 0x25605180948393 0x28e29681170a4d 0x20220e5c1bb0715) (w 0x72c10c41d98d1a 0x31c0ec41cb8436 0x61c47140c78d1a 0x176408b859883b3)) (q (w 0x82e005831083b7 0xc5210ac00b0735 0x2c18b421d8016 0x89e00583128443) (w 0x1df211ac00b0529 0x2c28b42438016 0x9a600585f484b3 0x247214ac00b090d)))) (q (q (q (w 0x2c3bd429d8016 0xa96005875a8547 0x1d52013c00b004d 0x1c94290400b8016) (w 0x21e04385688567 0x87215cc19b0acd 0x90410e409f813e 0xb3e08b87b8857b)) (q (w 0xb7e20686f50889 0x8d2170c48b0af1 0x194110423584de 0x1eac240810e85d3) (w 0x15a2179c1a1034a 0x15cc27184df0dee 0x1d8c04142f79122 0x1cfc17b827701b6))) (q (q (w 0x58425a82f30746 0x61c081848d0df6 0x8c432e8567045e 0x1c941d340838922) (w 0x8bc04183e3087e 0x110418f87168107 0x12bc11883a50742 0x123c170844b0106)) (q (w 0x1cec16e82e88107 0x21c246878d081a 0xb1c3518443040e 0x12c411584470746) (w 0xb1e24784910ade 0x20a00bc0170255 0x18d439242c7858e 0x12cc163834105d3))))) (q (q (q (q (w 0x91410e40838106 0x5fc2268180843b 0xb1e3768572848b 0xbce11782010d41) (w 0x202a17bc10d0d41 0x15da179c2f3028e 0x1c941d4430989ea 0xc461b783a8861b)) (q (w 0x23a189c64d0759 0x19341d54315884e 0xc662488026862f 0x996132825f0e4d) (w 0x1dca18dc32d01b9 0xd1c2bd4325869a 0xcd622587bc865b 0x6f219dc8b90d41))) (q (q (w 0x1f2a01fc15b007e 0xdfc40141bd86da 0xd9e31a86bc868f 0x28201fc03f02b1) (w 0x10a42e640a1844a 0x89620486b682b3 0xe2e0a8819b1135 0x44a1c6c3e1088d)) (q (w 0x63c44d42b7856e 0x6412b4391828e 0x60400b817e8033 0x8fc1248726802f) (w 0xe6604681c6872f 0x190408ac3490229 0x228419d439b81fe 0x5a4461833a8747)))) (q (q (q (w 0x48c3bb43a582c6 0x654101822e875b 0xeee08687308763 0x60c223829f07a1) (w 0xef63a384d6853f 0x22ea1e0c7011145 0xf56320837b07be 0x60c1e8825d0031)) (q (w 0x661f0811d071a 0x23a1c6c1f30f65 0x102428543e3885a 0xf9e38088b90d8e) (w 0x183a1f4c4b907c5 0x186444d43eb8862 0xfc6332857a87df 0x21fa1f9c1ff0cb9))) (q (q (w 0x101e0b981750a5e 0x8cc11881331071 0xa9627b82a4881b 0xf42214c7130a41) (w 0x1312215c4930772 0x12341e8843f1212 0x10619c8040887f 0x13641ac84610431)) (q (w 0x23741ac444986da 0x19c049444d86ae 0x116622f821880cf 0x118608484150d15) (w 0x27a127c24f07a1 0xfdc10b409f865e 0x116c23283b509ae 0xcac06e44658926))))))) (q (q (q (q (q (q (w 0x121e21681068903 0x1aec32487e70e09 0x9dc36d42bf857e 0x1d4439c85fa8943) (w 0xb52252c23d04ea 0x9dc2fe42d586fa 0x604096860c86fb 0x73420644ab82a2)) (q (w 0xd243e844af8462 0xd2c32643438686 0x15dc27e85708693 0x12e62ff808e8967) (w 0x18f225dc6850b95 0xadc29244c58f1e 0x1d9408242b78aee 0xffe0a883fe8997))) (q (q (w 0x43a266c4f70af9 0x10aa267c12f0d8e 0xf8443283d107ee 0xf2215c70d023a) (w 0xd4c26d403d8006 0x7436e82ab08e6 0x53c0e880090432 0x18340c2818310e2)) (q (w 0x6160c18651010a 0x138610b87c308e1 0x17f415384730d6d 0x136c143891889cf) (w 0x74410c84e706a6 0x54446381830ca2 0x11d440e44e78722 0x19ac081866689d7)))) (q (q (q (w 0x3ec470808a89df 0x12440af83188117 0x13d61f8831889e3 0x7bc18c45018922) (w 0x144633480268a17 0x145e278850102c2 0x136228dc2c110a1 0x58424e85238522)) (q (w 0x14a631f86410a42 0x136400282110899 0xe8419c825f0cde 0x14a440d81030582) (w 0x58428b808b0a36 0x15b42788501092e 0x9c27985b88117 0x13c432e808a8423))) (q (q (w 0x16ec24d8460889b 0x7f40fc8211021e 0x22c0cd844d03ee 0x7a433d444d89e2) (w 0x7a60fb81f9021e 0x43c0f487a303dd 0x7dc0fe81f9004e 0x13c4045844d0cba)) (q (w 0x124433583188117 0x5e40c281ea83d3 0x135408782170cc6 0x2541c8822f032a) (w 0x52c1c88929004e 0x6160458491004e 0x43c24b888f1145 0x25427788bd03f2))))) (q (q (q (q (w 0xe2404d41eb804e 0x22f40f5822f092e 0x9c04a818509de 0x26e248808b03d2) (w 0x7dc32e86230da9 0x85c10c810f0076 0x1cbc18183b709aa 0x26c045850b0936)) (q (w 0x36c44841858922 0x4f40b8804d120a 0x159c1178217030e 0x9c26f830309aa) (w 0x22040c281030922 0x7a604d80230116 0x22040f48303100d 0x26c32e809b0116))) (q (q (w 0x26c397810e83d3 0x7ae0f481f903ee 0x7dc087822b114d 0x8442dd41f783f2) (w 0x6140f481eb03ee 0x1f4c248809b0116 0x1f2a045c4970136 0x26e401873b05f6)) (q (w 0x1eaa0c2c7371175 0x106a0f4c36d0e26 0x113a0f5c91905ee 0x7a20fbc23b08fa) (w 0xb9409c41e985ca 0xcac3d941398476 0x7f624b882883f3 0x200a108c23d0a3d)))) (q (q (q (w 0x8a41f542fb86ea 0xc0e21186208453 0x1b42147c28f063d 0x12fc0f343198922) (w 0xc7e08683e683cf 0x621f3c0231059 0x8ec16a4019832e 0x6217800085ab)) (q (w 0xb521f5c4b70dbd 0xe7c0ae42d5847a 0xe7e08683a282bb 0x20a21d1c4950add) (w 0x1164235442f8926 0xa6602e8298889b 0x1b8c23c819b10e1 0x85c1198163081a))) (q (q (w 0x113e455882910c6 0x86426c846506a1 0x1166006835686a3 0x106c1d382390699) (w 0x31c08288bb0e52 0x4ec22c829910be 0x654117862f025e 0x136c0b288230dc6)) (q (w 0x11d423c8217089e 0xc2c1a8845d08ee 0x412063c8291156 0x225a1a6c0df06da) (w 0x4bc0c1834d00aa 0x43c0ca822f0c5e 0x11e410b803b0dc6 0x31c227882906a2)))))) (q (q (q (q (q (w 0x15ea02ac8ab0432 0x404063c57103f2 0x424329820903da 0x11b423c847500aa) (w 0x22ac0fe882906a2 0xaa202ac863089e 0x1541d141f98496 0x3ec1d440559052)) (q (w 0xdb404d84d883fb 0x1cec0f4808b0526 0xbec045829306da 0xdb433280268137) (w 0x15da125c57b0a22 0x13e429841918322 0x92c03c434d8a6a 0x200c39d43a389ea))) (q (q (w 0x82e032820a889f 0x1eac2b784618652 0x113c02b82eb05ba 0x57c24d83a30136) (w 0xa4c013824b09ea 0x9e24885110116 0xb202bc471021d 0xb605f80bd01fa)) (q (w 0x15c2045c149002d 0x1edc2bb409b899a 0xb5a05ec57b0a72 0x111c20982cb04ba) (w 0x22241af424b8886 0x245c0f242cb86b6 0x22dc1ba84a485af 0xac03e42eb9052)))) (q (q (q (w 0xbfc1a588148057 0xbfe24584bc80fb 0x3fe07f81150e49 0x23a08ac0270121) (w 0xcbc10e43a38046 0x212210ec56f010e 0x87429c432f8332 0xb2416982d4843b)) (q (w 0x1e0c48987130586 0x5160a284468587 0x80c3a2802b0c81 0xdfc1bd83830216) (w 0xb2608181a88057 0xfac0d7849b0aa5 0x846108871285ab 0x86410d81bb0819))) (q (q (w 0x89e21b822686ff 0x9963f08265047d 0x20ba1c1c7390805 0x20ac20143eb8c3e) (w 0x24840608606886f 0x30611d892305ce 0x15d211dc32b0539 0x54c200444f8c36)) (q (w 0x13dc429415384f6 0x16c03a427b89f6 0x108c06140758006 0x108c24c855c8923) (w 0x5441d68008894b 0xb542ae44cd8a32 0x211c26685550846 0x15742af860705ba))))) (q (q (q (q (w 0x10842a885570c5a 0xa8c21384250846 0x23a16ac56306c2 0x13e41958559094a) (w 0x13362ad84b70ac6 0xb542668395011d 0x158c25b84f90ab6 0x1de4394839685ab)) (q (w 0x1f6c1d7845305ba 0x12dc261844b07ae 0x10d4212855708de 0x10842af84230aba) (w 0x158c16a82a3094a 0xeac1fa83a88547 0x1114128815685ab 0xcfc139840b05be))) (q (q (w 0x3e416141578576 0x9461c5856681f3 0x19f2139c1d10f5d 0xa9205bc151016e) (w 0x1cd438b42c38656 0x7c420642df8752 0xdac1068724867f 0x12843f2420d8682)) (q (w 0x30e21380c28683 0xeaa18bc3170c61 0xfec21f43138626 0x48c1d6869b0556) (w 0x2be02e80af04aa 0x54446784e10d41 0x65c14f438b804e 0x183214fc3e1023a)))) (q (q (q (w 0xb5200ac01b002a 0x4c4112401b8202 0x246408480168263 0xf1c15442258836) (w 0xe6430442d58306 0x111a1cbc829004e 0x92443642d585aa 0xfd608088208493)) (q (w 0x9121fdc19b0261 0x247c35342458876 0x15e2210c0270336 0x3cc18644358d66) (w 0x1241e681dc861b 0x5842a341dd835e 0x153427d84fd0a96 0x126400c43cd89ee))) (q (q (w 0xe7c1048093053e 0x194338429f8772 0x1aec125842b037e 0x4ec22388bb055a) (w 0xd440ea84770412 0x1e3401384950ade 0x84c026822f0722 0xc92125c67d1136)) (q (w 0xe8a192c41b0472 0x8bc3c6867502be 0x92c44d821300aa 0x77a125c3910cfa) (w 0x8640d585690046 0x21c11781ed0496 0xd420efc495004e 0x4bc109810f08f2))))))))) (q (q (q (q (q (q (q (q (w 0x77c0c1424b899e 0x8bc1c8889b0496 0x60e11783910c5e 0x43c42784791191) (w 0x60c0cd8195031e 0x77e069883a8307 0x14942bb82430ae1 0xdb408280bf0652)) (q (w 0x54091860d001e 0xe2c1db81df0012 0x37c10b8711039e 0x1364463883b02a2) (w 0x8ac07581990306 0x66c0ca810f1196 0x15ec14e8570801f 0x11fc33583a2817f))) (q (q (w 0x66c04b81d100aa 0x654087800f07b6 0x404192872c83bf 0xf6c0cd88cb03be) (w 0x43c007847f0906 0x5e40bb84e7032a 0x654087800f0e8e 0x1c0c44e400f8336)) (q (w 0x136406f8733020a 0x8cc14f86c703aa 0xcec0a880670c5e 0x3c117802705e6) (w 0x3c179849f0306 0xbda007c183004e 0x9c0c1800f028e 0x19e1e68540801f)))) (q (q (q (w 0x5de29c831b0ae1 0x3ac397856f0966 0x81c26d8361081a 0x8bc08681651146) (w 0xdb401382f702c6 0x9c17b816509b6 0x58c23a891e82f3 0x2420c1c0270c56)) (q (w 0x9c1188233074a 0x1da448f41df821a 0x42401384db09a2 0x77c081836d0457) (w 0x190a121c179001e 0x1a74440424b8202 0x9c125824302c2 0x135c23680c68487))) (q (q (w 0x8cc0f6820702d2 0x92e121856f0462 0x7b412180c70add 0x12042b840c7840e) (w 0x13643ec83610cd6 0x90c2b780c708da 0x15ec103824b01d6 0xadc2b840c7840e)) (q (w 0x136c46183610cd6 0x31c117888102d2 0x5e412580eb01fa 0x107411540c78486) (w 0x3c1178881033e 0x60c10d81df0486 0x8220b4c179018e 0x5a4084810d0916))))) (q (q (q (q (w 0x31e0138179018e 0x10e40d1836d11b1 0x1a8420680c7021e 0x5a623f848b004e) (w 0x1a840e383f90fd5 0x231c26b80270916 0x5e60b080c702d2 0x60e1fc82130595)) (q (w 0x6e40c184e10805 0x135c37d848b02f2 0x5840638169118e 0xc1c03f809882f3) (w 0x26610081d680ff 0x68c25a83a10209 0x43c21c8133026e 0xcfc06f807f0132))) (q (q (w 0x5a40bc8219042e 0xfe42fd407f818e 0x136c00786e30133 0x9c35084d908fa) (w 0x31c03f87cf0916 0x56c1fc835c81bf 0x21bc1cc8213000e 0x136c3e786a101be)) (q (w 0x9c245807f09b2 0x8ba03fc0c7001e 0x9c350833b115a 0x15ec107857281bf) (w 0x159c44985390ad2 0x9c03f800f0ade 0x11e40dd835082d3 0x60e22f849e82f3)))) (q (q (q (w 0x231a0ebc0270ad1 0x24e371809303a2 0x77e0f686e70dc5 0xf041fb82bd07a1) (w 0x4ec0ef84930676 0x224c0d1822f025e 0xd840bb41df804e 0x43c07581d509b2)) (q (w 0x13820bbc1030cd6 0x9cc26b422b87f2 0x852115c22b09b6 0x1bc2b880db027e) (w 0x24c0bb822f00d6 0x77c08781790cd6 0x3ac081853f010e 0x3c03f816903ae))) (q (q (w 0x1ae06380270ade 0x1ac0d3831f045d 0x14fc04381df021e 0x31c007856f0206) (w 0x75c0b4802700fe 0x1ac00784ca80d7 0x89c3d9406f80fe 0x77e3a4806e82ef)) (q (w 0x42c10ac36d00ad 0x31c0ef86e300de 0x77c37187e3001e 0x31c00780270926) (w 0x84c22441df82d2 0x5a403f849301be 0x89e00781df00d6 0x1cb41c484830131)))))) (q (q (q (q (q (w 0x85c249836d0e66 0x31c00782270dc6 0x77c035816900fe 0x5dc2b8406b80de) (w 0x75c2b780870af6 0x5e42bc81ed005e 0x1fc01380910a7e 0x242017c06b0462)) (q (w 0x1ac1188027070a 0x5ca017c02f00fe 0x8ac1fe406b846e 0x2244035806f8812) (w 0x49444e83cb073a 0x4b408781270352 0x224c2b38111100a 0x3f41178187004e))) (q (q (w 0x3c063862f0462 0x93c44e406b805e 0x6d403e802c80ff 0x10ec1e8807f0162) (w 0x84c23881cf077a 0x5e424f806f0dc6 0x9c0b081a5021e 0x31c317806b045e)) (q (w 0xa9a016c02f001e 0xfe4301825705b6 0x24c35083d1081e 0xfe421b406f893e) (w 0x1f4388888480fb 0x17c16d82a91122 0x1fe2b386ef081e 0x1fc3718183118d)))) (q (q (q (w 0x1bc24985ff04b6 0x1f6448807c80df 0x8e420d86ef112d 0x1f2037c89300de) (w 0x180c46d83f90d9e 0x123418c85ff0076 0x61c449856700de 0x1be0d48137115a)) (q (w 0xfe41ab84d30969 0xa3c46d82f1068a 0x22b4245831903ee 0x8c407e81a9026e) (w 0xbc317822f001e 0xc4384407d818e 0x9c24f824f0c92 0x134c1ab4031800a))) (q (q (w 0xfe4018835110d2 0x6a409b88ad0426 0x1bc001800500fa 0x8bc08080fd00d6) (w 0x18bc118802d004e 0xc6017800f018e 0x100c22f87c309b1 0x9c01882170d42)) (q (w 0x8bc007802d115a 0x31c317823101fa 0x117c0494031805e 0x1f401886e3118e) (w 0x9c0378003000a 0x1ac07e8101045e 0x3c063862f0462 0x21ba016c02d005e))))) (q (q (q (q (w 0x1b8a018c08908be 0x136c26b80310a06 0x3c0638027005a 0x4f444883e6805b) (w 0x1d1c456822b03ea 0x136c26b88a3060a 0x3f411781870ace 0x3c063862f0462)) (q (w 0xfdc06f4031805e 0xedc1e480310812 0xb423283b90df6 0x31c317823101fa) (w 0xe5a016c02f001e 0x8a444885730926 0x109c27e808f02e2 0x9c2b485770ae2))) (q (q (w 0x22b410d813d0432 0xfa018c1870ace 0x240c0bc81d1101a 0xb410d82190062) (w 0x8bc118810101fa 0x31c01788930c5e 0x1c7a007c027001e 0xdb423881c30112)) (q (w 0x13f413d402d80aa 0xd9c0d987c4805f 0xfe247800e8063 0xfc035c3090af9) (w 0x15d40a1856b02be 0x172c27b85de80df 0x9c24a833a80fb 0x69410a407f801e)))) (q (q (q (w 0x85c03f8881045e 0x1bc041856b07e2 0x1fe09e85750286 0x58404d40918cd2) (w 0x1fc03780910127 0xbe01785cc80df 0x9c2c984f70b39 0x123403e822900ff)) (q (w 0x19a2048c18703de 0x1bc048809982c2 0x13415488908123 0x209c39980908163) (w 0xfc2063c1a50342 0x24406380df8106 0x22b2063c06b0123 0x13ac0e282010666))) (q (q (w 0x2440b6815f004e 0x123c0af4125818e 0x31c0488125001e 0x21bc00388da824b) (w 0x9c40e83bb0d42 0xeec0e2413789d6 0x49433584eb026e 0x31c048816d004e)) (q (w 0x7141cf87e28123 0x19aa063c1cd004e 0xfc0e241258916 0x9c04c866b024a) (w 0x496048822f039a 0x9c0e2803f018d 0x122c0af40c7839a 0x138c26f82c6826f))))))) (q (q (q (q (q (q (w 0x4ec351889103ae 0x4dc17084930412 0x40408180c70896 0x8cc11781cd024a) (w 0x244037816d004e 0xfc4041806a8123 0x15ca048c0910136 0x13dc2d640c7859e)) (q (w 0x208c18c41258b42 0x12c40db8443024a 0x8bc2bc81ed0402 0x7bc03f848b07ca) (w 0x4940c38228824b 0x123403e807f00de 0xb0418b407d83de 0x1f606f807c80ff))) (q (q (w 0x15ba092c2c1054d 0xdb403e4137852e 0x97c058844e8277 0x1b8c26c87130522) (w 0x11040b381870826 0xb0434485210d46 0x584048816d0c7e 0x24609d856d00fa)) (q (w 0x148c290849900ed 0x15b431f852104d6 0x1f40b0813b0122 0x24604c807c80ef) (w 0x1254007407780ee 0x2c636c86868133 0x1ada09dc44b1145 0x40410441438f52)))) (q (q (q (w 0x59e0138233045e 0x107c087416982c2 0x1f4048872d082a 0x1f40b4809082e3) (w 0xdb4276807c82d3 0x5a60b4809100fa 0xe9c38984830379 0x11cc087836d0e66)) (q (w 0x1f420a841302d2 0x5c404880770526 0x5de08187a482d3 0x122438081d9045d) (w 0x138c26f883509ae 0x1dc149816100de 0x5c403e809102ee 0x24c41d5416982d2))) (q (q (w 0x5c61c9804f120a 0x22ec209874109b1 0xa4c1f0870d07aa 0x1f403b82c7034a) (w 0x9c04881690ad2 0x5de03784e309be 0x5dc0c2837b02e1 0x2440d2807705f6)) (q (w 0x168203bc07d02d2 0xb8203ec5a709fa 0x62c0ed409188a2 0x1dc0af40a38146) (w 0x8c4164822e82d3 0x5c6335810f03aa 0x1bc0bbc2290ae5 0x8a20bcc48d030e))))) (q (q (q (q (w 0x1dc037857301ae 0x5e41198103091a 0x15bc03d82e080df 0x19c01f807d091e) (w 0x8bc0f6820700de 0xb7a033c07702f2 0x1be081880f0eba 0x5a401380670ad1)) (q (w 0x31a033c07700d6 0x6bc013848f010e 0xfc2b5848b0af2 0x15a4041848d00d6) (w 0x7341174077804e 0x1f603b83f080f7 0xc4a063c74900cd 0x37a0b4c1a705a6))) (q (q (w 0x126400740c7818e 0x5b40b8873281bf 0x1dc0638095021a 0x43603b815e818f) (w 0x43408781a10261 0x1dc1f880c700ce 0x4340d2813080ef 0x1de033807700fa)) (q (w 0xac1d4833d026d 0x6441a6804f0202 0x2541cd863f0296 0x8ca027c17d00ee) (w 0x1da4396407d8202 0x404027823302da 0x13e03b80950736 0x6a43b483b30f75)))) (q (q (q (w 0x1dc1cd816d00fa 0x19c04a804f01be 0xac1a183a8809f 0x1dc0808095009e) (w 0x242c03b869500ce 0x12cc049802b80ee 0xae01586690056 0x159c335819b0285)) (q (w 0x47c46c404f8056 0xfcc0cd82330c92 0x159c0278415021e 0x75426c866b0056) (w 0x13c20a810f0cba 0x19e335802b0ace 0x159c01380e9006d 0x1b642bc40378056))) (q (q (w 0x5c09e80370132 0x137c26e80670d0e 0x66c098802f004e 0x1054202802b0ace) (w 0x2c201bc66b009e 0x26409e8579053e 0x42c28383b11166 0xbc0278405006e)) (q (w 0x19ac0cd865d0262 0x159c01384df09ba 0xb0439d402f8056 0x21a411e83a703d6) (w 0x26424486ff0cb2 0x59c09784db004e 0x8bc01784d903aa 0x57a01bc02b0ace)))))) (q (q (q (q (q (w 0x159c11781670a0e 0xe1401b802f0056 0xbc1b6802f045e 0xbc0cd815e805f) (w 0x892017c02b0ace 0x135c463881d082e 0x159c013848d095a 0x23e401781610056)) (q (w 0x43a01bc02b0ace 0xbc0b082b10776 0xde01b802b0ace 0x58423f87330965) (w 0xbc158810f005e 0x11a017c02b0ace 0x136c0708069050a 0x6040b586290802))) (q (q (w 0x191c0c781490822 0xac2b38037005e 0xbe22d85788057 0x1aa01bc02b07e1) (w 0x20c04d40478056 0xae01b802b008e 0xac0834037811e 0x13e0158294808f)) (q (w 0x19e01587f90529 0x15ac01f80b90af9 0x15b42bb854f00ce 0x40c2b880f701d6) (w 0x22442bc81a703e2 0x4fc19880be80cf 0x1a62b8857b0a72 0x1a2035c5bd0af5)))) (q (q (q (w 0x19c075810301fa 0x15e2033c891034e 0x6ec2bc4069892e 0x1f623d857880ef) (w 0x15e2041c46b0af1 0x112c1dc408f8c3e 0x25623185788127 0x37204cc44b038d)) (q (w 0xac254409b8056 0x2e601584a68163 0x15e205fc2e70af1 0x119c2bc40c785de) (w 0x386015811281bb 0x15e2074c44b093d 0x7042bc410388ba 0x42e22583b6820f))) (q (q (w 0x15e2086c02b0dd1 0x112c39041138ff6 0x4be22583d6823f 0x15e209bc76b0af1) (w 0x112c350406180c2 0x52e22588b68293 0x1cba0afc4690af1 0xac00541678896)) (q (w 0x5ae22584bc8017 0x15e20b8c4850af1 0xac1f441798396 0x60e015848082fb) (w 0x15e20c2c44b1051 0x112c165418b889a 0x69622582ea8323 0x15e20d4c8110af1))))) (q (q (q (q (w 0xac0a241b386fe 0x6d60158486828b 0xc520dbc84f0af1 0xac25c41bb8056) (w 0x7061f58578837b 0x15e2015c02b07c5 0x204c2bc40c18182 0x19e22580668387)) (q (w 0x159a05cc46f0171 0xd8404d41c5885a 0x71e1b1892c8137 0x386156836101c1) (w 0x7f20e5c62f0459 0x7361b780fb1222 0x1ea207bc0f70365 0x136c32484150342))) (q (q (w 0x51c00b41a1882a 0x72c07740178212 0x3ac0f281a70ae2 0x43a0d9c3790342) (w 0x6ec2bb40a98152 0x74601180368397 0x43a0e5c0230395 0x8cc118813303a6)) (q (w 0x75607785708267 0x14320ebc37906da 0x6157800105ea 0x3940e780810131) (w 0x5642e540818432 0x1ca401283a681cb 0x80c319402585ca 0xde0b5803682b3)))) (q (q (q (w 0x73e2b384311049 0x6120ecc78d0461 0x20ec0c240a5814a 0xd6c42380d483b7) (w 0x341aa821a81ab 0x239c12684db064e 0xc0a0efc18504ee 0x16bc2d985b701ce)) (q (w 0x9a447e857081cf 0x102407385770bee 0x7c306856709b6 0x77c35f83270482) (w 0x9d4137804d0616 0x244738499093a 0x61413b816b0232 0x49c096822e81cf))) (q (q (w 0x1362093c0210d56 0x4b602681270e1e 0x4b42558057042d 0x39c18e84db001a) (w 0x9d402681190012 0x42c102849d04ee 0x239c0c2816b0932 0x1340ed8126801b)) (q (w 0x68c033810e80af 0x134448807100e6 0x12ac095404b8096 0x19e02585670c1a) (w 0xc9c1a5826d00ae 0xd4c24e8277009a 0x341bc834f0c92 0x5ac24c810b040a)))))))) (q (q (q (q (q (q (w 0x15e0c2827511ce 0x934131825d00cd 0x341bc864900ae 0x1264085849d040a) (w 0x9d40b5804d11ce 0x42a006c18504ee 0x183400488cf0246 0x15c24e812680af)) (q (w 0x1340b5800d0a56 0x1264009801f030a 0xc8412687088027 0x8fc1728708803f) (w 0x1d4400f80210052 0x239c00984990216 0x15c2b386c31122 0x1340b5800d0a56))) (q (q (w 0x342958009030a 0x214004400d82d6 0x262009c16b001a 0x1410b801f88e2) (w 0x239c009800d0156 0x841a983828043 0x2f42b94021830a 0x123c06f804b05a2)) (q (w 0xdb41ba86490ae2 0x15a4053801111ce 0x542b388910156 0x34009801d0de2) (w 0x840a680cf009a 0xc8c22c4011830a 0x239c010801109b6 0x34009801d0de2)))) (q (q (q (w 0x502008c04d030a 0x44006821b07f2 0x1eb410c400d830a 0x4409c848f09ae) (w 0x12fc2b5800d11ce 0x554069821a801b 0x360c2800d02d6 0x6f2008c1090115)) (q (w 0x6fc0e8401382da 0x7621881d0802b 0x742010c7f903a1 0x8c10740298992) (w 0x15e01181728097 0x782033c02302e9 0x8c0f140718046 0x22e011825880e7))) (q (q (w 0x101a053c0230dc1 0x8c0be40ab8046 0x39e01181ba817b 0xaa084c0230545) (w 0x8c01b402b8046 0x4e0118012806f 0x1c185803d0321 0x126c140806904f2)) (q (w 0xf613c82888047 0x2ae02680530155 0x1ad4001803b1081 0xa24011805b04f2) (w 0xa22093c05b04f2 0x1b3c41f83cf00c6 0x9e4001805b024e 0x18e0c281d080b7))))) (q (q (q (q (w 0x6c282836b07e9 0x25604a84a08037 0x42c250812900c5 0x9e421a805b0ace) (w 0x28c05541278932 0x7d2029c12900a6 0x61c02986bb00a2 0x16c2b380030142)) (q (w 0x8c093803d009a 0x9e41af835b05f2 0x49c0038191120e 0x49c007403d84f2) (w 0x2f42ba403d807a 0x159c01e857d009b 0x6441af809500b6 0xf613c8127000e))) (q (q (w 0xec13c83830569 0x11a01dc03d006a 0x4a4028c56b10c6 0x34c02d85670076) (w 0x1c2201dc907007a 0x12842be83af02de 0x6d40d7857507b2 0xec2a7856b02d6)) (q (w 0x31402d85670ad2 0x9e42fe80d3019a 0x8e011803d006a 0xd601183010011) (w 0x74201dc2ff03a1 0x54c0ab403d8866 0x742029c2bb0816 0x19dc0e8405b8c9e)))) (q (q (q (w 0x2cc1c981ac812b 0x15ec0f981448143 0x15a433f83dd0312 0x15cc01382c5034e) (w 0x2b42ba856d0aee 0x10cc0e280b3039e 0x2842b38431084e 0x56408740a18726)) (q (w 0x2b4075866d122e 0xdcc2b340a38726 0x2b40518577084e 0x15ba051c0bb0726) (w 0x12dc0e840ab8932 0x2f620681488167 0x8cc0cc83730175 0x2840e840cd81d6))) (q (q (w 0x5ac0678080824f 0x22c2be81d7024e 0x9c07780a101d6 0xde40d481148103) (w 0x15ec04080ef01d6 0x36406780f6822b 0x2b4050811503a2 0x15ec04080ef0726)) (q (w 0x28606c81d08103 0x8c405688170f19 0x205c0ec40ef81de 0x3ac077808081ef) (w 0xca040c5390726 0x43c0e9828d06de 0x191c1198231032a 0x674075832f01da)))))) (q (q (q (q (q (w 0x4cc071403381d6 0xbf400440438086 0x68c08780cb0086 0x47c3fa4043833e) (w 0x1b040028027019e 0x13c36040058086 0x173c21380050b42 0x3ac42481a701f2)) (q (w 0x1601985670102 0xce438987250e69 0x140ea80eb061a 0x2b41b780ec800b) (w 0x239c0b84043800a 0x1c4c141802102ba 0x10c1d483ab0f8a 0x1407680ad039a))) (q (q (w 0x1607580330ace 0x1582010c33d0621 0x2f2019c5650212 0x15f4496856b09d2) (w 0xd8424780330af6 0x8419e83a906da 0xba40758027000a 0x1419e80eb0752)) (q (w 0x3ac42c40218d82 0xce0028855021e 0x1401981ff11c9 0x1401082d70067) (w 0x10c48188488087 0x28c04586c08087 0x15c4019848f0af6 0x842b840818042)))) (q (q (q (w 0x80c3b48832817b 0x10c07582310466 0x15f40f280bd019a 0x1401080330102) (w 0x8604b81d0800b 0x159a019c1bf00c5 0x51c2b340438722 0x25e043838e8103)) (q (w 0x45c1e1809100e5 0x24641d856680e7 0x46013818f0021 0x5a05ec8cf0acd) (w 0xb0c2bd40178326 0x3360c085668197 0x1e6a067c32b0155 0xaca071c2bf0c92))) (q (q (w 0xdc422b40ed8492 0x14143f840ef86da 0x1b042b740f98e4a 0x45602785a08213) (w 0x3ba08fc4c900c5 0xab43cd40ef84ca 0x49e0c1823b06c2 0x492094c38701dd)) (q (w 0x496160888b0a3a 0x482084c23b0211 0x4c2000c32b0002 0x48637c88df02c6) (w 0x1692095c51508a9 0x10942e7402d805a 0x994284412d8b62 0x4ce00280eb066a))))) (q (q (q (q (w 0x4e61d5863905b1 0x15d20a0c1c50ae9 0xb40e841458982 0xaac4218840828f) (w 0x536093856e8293 0x40c26c41538d82 0x96a081c3790c0e 0xdf4378823f0182)) (q (w 0xb1402c82d48183 0x11bc0f980b080b3 0x1e3432e40b18662 0x10240d984da82ab) (w 0x52c0d280ee82af 0x18e4148873281df 0x1a8a0a5c36d0752 0x3cc130805f0336))) (q (q (w 0x1e6c1b5872504ca 0x8c18780db0e4e 0x1b04043405f8582 0x3ce1c3826481b7) (w 0xca4141850f0415 0x4e61d483ab0272 0x15bc09382e10af5 0x5ac0a9415d8d82)) (q (w 0x15c417f88630af6 0x12640a6857a82a7 0x108c2b9814d891a 0x5be2b8857702c7) (w 0x38c20487a70e4d 0x54c0e8816f057e 0x19d409a81c481c7 0x744071816f8aea)))) (q (q (q (w 0xd841ca40e382a6 0x15ec2b780350656 0x159c2468499015e 0x15dc21184270ae6) (w 0x4d41a0403580c2 0x49c2bd40618216 0xd40a68060815f 0x4d40e740618afa)) (q (w 0x5bc2be803500c2 0x38c2b8815303a2 0xd433b8036806b 0x4fc11d80aa80c3) (w 0x18424680350af6 0x2ac09681148157 0x1c2c40640ab806a 0x38e0d088bf021e))) (q (q (w 0x159c1b980b10a71 0x13c0e384330a9e 0x15ac2b6857b0afa 0x2ac071848d006a) (w 0x159a030c57100c2 0x45621980ab826a 0x13a093c16b00b5 0x18401a856b0cf2)) (q (w 0x2a600880a880c3 0x15ea084c13f0211 0x15c409b81090076 0x2032096c061006a) (w 0x6841fd88df005e 0x4dc09681d101b2 0x17c061006a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36574212409954727564599375),(2,1761313),(5,909811793634459680),(6,118205755318287),(7,16980295867),(8,129208052736173),(9,131956831371311),(10,128658297176186),(11,8892366574258851537069),(12,72846304045474638944657577),(13,15101190297),(14,8188125231),(15,9335043393282626437235),(16,131957100494970),(17,1695883),(18,68010047315152665858064526),(19,183),(20,131957100691578),(21,8188157999),(22,1053966020346560635),(23,8670978623225339502624),(24,1139543211977138336),(25,128658297176179),(26,1008920128468025376),(27,12483190894),(29,16711630958),(30,8187928623),(31,16980582587),(32,1139539913442271447),(33,12550774830),(34,1116961434782892092),(35,8188182587),(36,517946396499173414),(37,4464575984431777832985),(38,15704498223),(39,7718420539),(40,15704997998),(41,1085496716705767610),(42,15704932475),(43,495422350444249102),(44,8892262988718240293009),(45,16107815034),(47,132506923573455),(48,8264979102521218228256),(49,15704416366),(50,126457662332999),(51,495421800352890894),(52,1499250),(53,136349643186265),(54,16174743598),(55,139104932864145),(56,30790016876566),(57,616525272614081764629946949654),(58,8486434621845811880075),(59,102816485367922),(60,139104396075228),(61,12148170928),(62,134704470073458),(63,1085491219147391136),(64,102815948431406),(65,1099002567986659442),(66,12550594707),(67,117659959230487),(69,68727597850734),(71,842271545871089778),(72,129205166882862),(73,15705333875),(74,15436726394),(75,64684246648835860362362935),(76,819754100241612915),(77,121502545149984),(78,72846414644858892733243558),(79,544983388365709337),(80,16912957550),(81,79172287078433),(82,8338860669255665279091),(83,544983387358937113),(84,8671005641525576335513),(85,16174546990),(86,123155504037921),(87,9150643520278333415456),(88,4612231017210728341529),(89,8389550190),(90,15503171707),(91,9298240006267967332527),(92,563016481593163832),(93,85771571437601),(94,1058470170803527726),(95,14295916658),(96,581901339594895391213357219954),(97,68727060521007),(99,14161174642),(101,9150148063845511594013),(102,96768432914478),(103,127001713975385),(106,990902981179441290),(107,131951059410991),(108,16912957563),(109,100065759608855),(110,14161436786),(111,16980435131),(112,121510061416480),(113,1139543212648358048),(114,1053968771675185248),(115,8188207151),(116,1117019165787865203),(118,8892371098751481798858),(119,8670983138371584352371),(120,129207784300683),(121,8671005666267406975183),(123,136899936362641),(124,1040455223813464266),(127,15100747921),(129,1139539912233820274),(131,102816350888050),(132,8855364963431927783456),(133,15436898419),(134,544999332425162777),(137,111063224967282),(138,132501889474639),(140,120960708993171),(143,131957100691571),(144,9335137998015013798062),(146,623996742093032377857737351310),(147,131955221282931),(148,9335110973668403626191),(149,9335043360292982243378),(150,8855446063962435018784),(151,1013427577795747955),(152,139104396075184),(153,1058469621382668321),(154,16174669984),(155,13825359983),(156,594280740393636111476881227863),(157,1139547061005746291),(160,15704899695),(161,139104396083376),(162,15704481851),(163,1053966020346560622),(164,69520872489714885332385934),(165,9335169517714041733272),(170,136905372328108),(171,1139543212648300577),(172,132502493855897),(174,1058459719536746528),(175,76171182131333993711485042),(176,16980582641),(177,8670902021896211800096),(179,139104395567219),(180,132506251952273),(181,12483256435),(187,1035858154086588458),(188,842269348861263986),(189,4169428079254035374094),(194,15704481907),(196,138555109056627),(197,8338874180054748971122),(198,623996742093032377854448730280),(208,16980517037),(216,517946946456313882),(219,102816485294194),(223,128658297176175),(224,71031291772857637833588850),(225,139104060088434),(226,11677851755),(228,136900540366993),(229,16107126831),(232,999534),(234,123155772538913),(238,435807788834585497722472038455),(242,123155772473377),(243,517946946456272922),(244,9335137992516717666508),(248,16711590048),(252,936862535436583047),(253,15705358447),(254,123709823844509),(261,1035941169899167826),(262,136905372737696),(264,8892389116998886039767),(270,7896026202250874249295),(272,47834259308566),(273,9298167931629888307354),(282,914291202865094726),(290,72846525437937515333279914),(295,8560329705973458714759),(296,132506923261998),(306,129207180583116),(324,113813010727054),(325,11745362065),(331,463918595744325646),(332,932341891634372743),(338,563003285641101341),(348,16174686254),(353,4612231007314452414493),(362,72845455409661261185933454),(368,2039922),(369,132506923581645),(383,16711630971),(393,1085491219214500000),(406,139104395559032),(410,1058469621853167731),(411,96218677321870),(419,139104395993293),(420,132505983983792),(434,4169428079254035619857),(443,16711393433),(448,1053957775351300234),(451,1035951623716331725),(454,4464634536726706446361),(461,139103321661585),(462,1085481323139809415),(470,1040445325121503367),(479,4243246591743059877926),(483,128106460790951),(503,76171219020335034714685615),(505,132503299285145),(509,139104396075183),(511,1062978719843836079),(524,132503299317935),(528,76171477306278366571520152),(532,8892344074404871397580),(535,15705366651),(560,1035947225131966546),(584,68727060881467),(599,12013887648),(605,8634112177563386011744),(610,1139547610023583904),(611,1121528813467541680),(612,131957100691567),(628,15100977305),(639,132503232192687),(644,123709555335328),(649,8633913992795529773222),(653,1139543211977072800),(656,1085491220020134095),(661,118211057508499),(722,138554170097787),(798,1139534415280070816),(799,139103322103961),(807,16107815023),(808,12081045679),(810,842269349062525062),(815,113811198722191),(816,139103322128538),(826,16108044399),(827,15436726383),(828,15705161839),(832,128650578813027),(842,16175079577),(843,120960373448851),(846,1116994424628682904),(847,381322408580641962601415589930),(856,1013429227600077003),(861,132505379938511),(864,1761394),(893,2040035),(905,123709622509772),(914,15101305032),(916,123709286916303),(917,1085491219147604166),(925,1053963273178300620),(926,463901001410535438),(932,139104396075233),(952,1035945575999725773),(954,115462278439051),(966,16711622828),(973,129207381917903),(976,14765670427),(978,16174547089),(986,12550815901),(994,1085491220020125856),(1008,129207180632271),(1013,13557522579),(1019,10738671761),(1042,933990),(1047,1058448728716075162),(1051,12550750365),(1054,8892380109248801398926),(1067,12148015257),(1069,98967322099857),(1073,15704998011),(1075,127005807755318),(1084,98416425255046),(1096,113259361722383),(1100,842269899086971035),(1102,139104395788469),(1109,16913350779),(1126,11879653422),(1139,16912441459),(1142,1135039612953878697),(1151,1085491218744606873),(1153,16174710961),(1155,1892466),(1156,128104850071694),(1177,88518270001231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573595 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8740ac8857021d 0x9c2b6857b0ae6 0x684360813f82c2 0x11c2b5414d920e) (w 0x4b40a685a5026e 0xbe01a8061005e 0xd60e189030285 0xbe013802f0ad1)) (q (w 0x15dc2b88163006d 0x61433a81d0808f 0x4aa023c127008e 0x11c0ae4061830a) (w 0x49c084857a824f 0x15c402382e1008e 0x42426480508213 0x482023c047120e))) (q (q (w 0x102401a810b07f6 0x26c03c4035808e 0xd424c856f0656 0xd602381a1065a) (w 0x28203cc08b0af5 0x1ac1c6409b806a 0x55429c857b0312 0x11c01a802f01ea)) (q (w 0x15cc21885670022 0xb8c11140118136 0x6bc0f380c504ee 0x442be854f043e) (w 0x19dc01a856b0216 0x197a008c09b008e 0x9dc060800b0192 0x15cc21885670cee)))) (q (q (q (w 0x153a005c56f0656 0x15bc2bd800b0586 0x44360805305c2 0x15f404d80470cee) (w 0x2c42bd400b806a 0x123429c89070afa 0x2c01a802f01ea 0x2c02289068023)) (q (w 0x442a7821f06c6 0x123401a857d0ad6 0x128c024400b8016 0x66c2898111077e) (w 0x1a040d7856708aa 0x7ec2b9856b0056 0x460d0832d10c6 0x218c015c1fb03a1))) (q (q (w 0x29c2b740358016 0x66c28981110932 0x3d429c81d1038a 0xd40058575005e) (w 0x11602381a1065a 0x47408783f30209 0x19e40cd851300b2 0x9c02281d1038a)) (q (w 0xd40058575005e 0x742022c0470342 0x2c01a8049885e 0x166152854e80a7) (w 0x8bc34e83c50a25 0x33c02c80f50842 0x1142be802f0af6 0x11c0cd8035085e))))) (q (q (q (q (w 0x2c2ba8053038a 0x15c401a848d004e 0x3bc36080f28017 0xda017c63d03a2) (w 0xd62bb85730846 0xd942b384e90151 0xe6c29286c10ade 0x1b040a540378ae6)) (q (w 0xbc2b68035006e 0xbe2bb85730846 0x27a01bc6c10251 0xdc360856f00ca) (w 0xbc0808539006a 0x15cc21181470af6 0xea2017c0270aee 0x2a01bc36d0082))) (q (q (w 0x4e42b74041805e 0xdb403784c5006e 0x9dc01180d4806f 0x35c448873c808b) (w 0x19411a80d4808f 0x123c37d856f01e2 0x15b449980470ace 0xdb401b80fb008a)) (q (w 0x15dc2b9842300de 0x1a040d78060806f 0x15cc2b5836d05c2 0xde0058041006e) (w 0x15dc2b984910af9 0xde01b80418ad6 0x45c2b382b90139 0x36c0f980710222)))) (q (q (q (w 0x18fc16080110a72 0x1d242ba857b0ae6 0xc409f4053804e 0x1b0400885748063) (w 0x15b40188101043a 0x6842b9857b00a6 0x2c01b8749004e 0xdc02f800a8023)) (q (w 0x1c943e2856e8063 0xc4c15682cd052e 0x159c448873d030e 0x15b42b98169026a) (w 0x364018809480a7 0xb401540118022 0x460058011004e 0x131c0d887250f41))) (q (q (w 0x1cc2b3819b05c2 0x21c032822105ba 0x17c2b6848f0ade 0x40407d854f043e) (w 0x15ac2b9857d041a 0xaa016c161004e 0x44016c02d05fe 0x992008c00b006e)) (q (w 0x16c2848499025e 0x25a018c90702d6 0x14e40f9856b004e 0xc408084990af6) (w 0x5442b34037920e 0x16e02e856680b3 0x159a02ec1230acd 0x5fc2b340618236)))))) (q (q (q (q (q (w 0x1ae0cb856680cb 0x159a037c16d02b5 0xcdc2b34071829e 0x21e41e856680e7) (w 0x159a04ac6510acd 0x197c2b3409789fe 0x27e48485668137 0x159a054c8990acd)) (q (w 0x5e42b340b18832 0x27604e85668183 0x159a062c28b0acd 0xffc2b340c9905e) (w 0x6600c8566819f 0x159a06ac3ef0acd 0xa642b340d7875a 0x36e0e0856681b3))) (q (q (w 0x159a03ac0750acd 0x9142b340b7816e 0x3c60ee856681df 0x159a079c2d50acd) (w 0x5c2b341058caa 0x2960528566802f 0x159a084c16d0281 0x142b7411b8292)) (q (w 0x7543fb80ba823b 0x15c401a80eb0206 0x42b640bb8016 0x15ec2bb811d0176) (w 0x2c2b880350ae6 0x421180a08003 0x2a000c5730aee 0x600080a102ae)))) (q (q (q (w 0x10c401ac0c50145 0x405dc57301d6 0x742000c5710016 0xbfc00585710176) (w 0x51401540018002 0x742000c56b0002 0x2c2b880eb006a 0xd6000890702d6)) (q (w 0x2c07580e30395 0x4483816b006a 0x28e3d280a28177 0x15f40618577009e) (w 0xd400580eb0176 0x448385710ad6 0x408480508003 0x60138569006a))) (q (q (w 0x1ca43f081fd0089 0x413b80f90f36 0xd600880490017 0x131428d8031005d) (w 0x28401a80eb0002 0xc60008027028e 0xbe0008749005d 0xbc3a480370001)) (q (w 0x3ac029402f8002 0xd600080110082 0x15f401a808b120d 0xec018857b005e) (w 0xc60008027028e 0x15ca016c48d0059 0x19d432784230016 0x19da01ac0310aee))))) (q (q (q (q (w 0xc400080110266 0x1c9447f85388023 0xb042b783ab021a 0xde01a80010932) (w 0xc401b81150ad9 0xae40784037806a 0x7cc005856d0866 0x4042a78539043e)) (q (w 0x624008803701f6 0x1394000802f0afa 0x15ec2b580350062 0xa1c389856e8017) (w 0x14e43958521014e 0x40408883c70e4a 0x111c03f809d07be 0x10b416082b9088a))) (q (q (w 0x9c0fd85750cf2 0x4601a80310002 0x44005805f026d 0xd401880010af6) (w 0x15a40008035005a 0x9940764001804e 0x2e24c833504ee 0xd62008c1e90e75)) (q (w 0x742b9402d817e 0x2241a9801e803b 0x100c000821b042e 0x16408580b7003f) (w 0x1b04007402f8002 0x9f40af40318002 0x2a403080db0192 0x6dc08788cd00ca)))) (q (q (q (w 0xd600080590086 0xbe013802f0062 0x44c01bc05b0011 0x16403a82770236) (w 0x2f408580690002 0x201dc00104ee 0xfc0004041906e 0x11610d8000807f)) (q (w 0x2024c1b90001 0x164000404f80ee 0x14e047800080a3 0x202cc0d30001) (w 0x84c000405f81a2 0x1d610b800080d3 0x203bc2190001 0x1c4000407f8102))) (q (q (w 0x206083800080e3 0x2044c6970001 0x214000408b8eea 0x23e3f58000810b) (w 0x204ec0a90001 0x24400040a18182 0x29e12880008123 0x2054c0cf0001)) (q (w 0x10c00040bb81aa 0x2f608c80008087 0x2060c18b0001 0x2dc00040c3836e) (w 0x3163da8000816f 0x2007c00f0001 0x5c00040c9820a 0x33e06f8000802f))))))) (q (q (q (q (q (q (w 0x2052c0a50001 0x1cc08740018a56 0x346017811e80e7 0xc2069c02f0051) (w 0x31c06040d181a2 0x34a060c0c900a6 0xbe01780d11156 0xd62063c05503a1)) (q (w 0x94c17282a901c2 0x1ae03580d881a3 0x9c411f80d101d1 0x34602d839d0512) (w 0x15bc105832b0af5 0x227415c818c81a7 0x16c035839d021e 0x2400a802f002e))) (q (q (w 0x1c403b80d580be 0x8fa06cc05100aa 0x16c35d839d0ee2 0x2fc03e808281b7) (w 0x1b0403580db021e 0xa8414d80f280fb 0x25c0748349064e 0x12404780890702)) (q (w 0xbc0648879011a 0x14406c806900e2 0xbc06c806901a2 0x12ec072869e8107) (w 0x18a044c1850b9a 0x20c0df806380a2 0x6ac028813d0112 0x15c2041c0d900d2)))) (q (q (q (w 0xe0436082dd01a6 0x20c02980a100d6 0x14403880d900d2 0xae404e4053805e) (w 0x14c017809100d7 0x11402c80d48107 0x20e0418053030a 0x2401c80dd0115)) (q (w 0x43c03280cd00c2 0x1d40278081012e 0xbc00b80530106 0x13e053802e8073) (w 0xbc01c80eb0155 0x13c0c2802a805f 0xae013802f05c2 0x1324017c069018d))) (q (q (w 0x13e028811e8073 0xb8401f810b016d 0x14e3c6806c807f 0x1c941238085064d) (w 0xbb400080bd0d62 0x11406480e90056 0x1ac412980248003 0x9602d866101d2)) (q (w 0xa2401281250051 0xec052800100b6 0xca000c10b0056 0x6000804500a2) (w 0x9639481f9047d 0x92016c3690059 0x1b04060838700b6 0x8c01d8045076a))))) (q (q (q (q (w 0x302011c02b005a 0x2441da804500e2 0x11841d340258002 0xdb41ad827f0506) (w 0x52016c38105ba 0x15bc015802d1156 0x24401280030d82 0x262000c0010046)) (q (w 0x94c154400380f6 0x17c064402380b6 0xb040748023004b 0x54000802b009e) (w 0x7a011c051030a 0x8441d3401f8216 0x2dc077843d01d2 0x2a404e8353003e))) (q (q (w 0x7e085802b0806 0x42016c09b00e5 0xa41a380e90852 0x7c0c2802b06da) (w 0x492008c0010046 0x164015811f006e 0x4011801f00be 0x7c0c280150022)) (q (w 0x2008c0010046 0x32200ac03b0072 0x1a403f805f00fa 0xed40088001002a) (w 0x10c01640158076 0x44000805f0186 0x440184015802a 0x1aa00fc011006a)))) (q (q (q (w 0x1ac000402380a2 0xba00fc01f00a2 0x400a801f037e 0x254000809d002b) (w 0x600a80110186 0x403f8053023d 0x417080450122 0x4011803e8023)) (q (w 0x14a008c011023e 0x460008011002e 0x9c00882e10001 0x99c04f83ec8003) (w 0x95402d82a907a2 0x19d4031401180ba 0x114000890700a2 0x43c0588076802b))) (q (q (w 0x5400080cf11da 0xaa200ac05100fe 0x95402d83d1010e 0xf7c127401780ba) (w 0x5600a8044803f 0x5400080110049 0x15401080510126 0x46028801500d2)) (q (w 0x15f2010c0cf0001 0x7b41e9857b0172 0x227415c806d0176 0x5c24c8019021e) (w 0x32402e801f00fe 0x144049801500be 0x448380010022 0x17c02c80088023)))))) (q (q (q (q (q (w 0x4400a800101ae 0x15f405a81d08013 0x2400080210c9e 0x2403580148013) (w 0x6000848d0022 0x59403783f9011d 0x123c00380010276 0x2603b800f0132)) (q (w 0x400488e70025 0x1c0374009808a 0x59c48180990262 0x2003c04500ee) (w 0x1c2be4011803a 0x2400884b70002 0xc0c38176800f 0x11403b813d0092))) (q (q (w 0x1e2b480070002 0x1d2004c8e70021 0x19c0c3813d0006 0x44006805f00ae) (w 0x10c40048007001e 0x15a40008573022e 0xf2003c0cf0007 0x42be856d016a)) (q (w 0x2004c0070006 0x1c2be80b501ce 0x15c2006c5770006 0x2c246856f015e) (w 0x3400180090932 0x1c000857d009a 0x216c0f24003804e 0x12bc020400781d6)))) (q (q (q (w 0x109c0594009818a 0x7940e480068017 0x2b2003c0eb03e2 0x3ac00380f706ee) (w 0x3c005857c800f 0x28c03c400b800a 0x15c4003800b0aee 0x14007857d01d6)) (q (w 0x3ac10681ca800f 0x14007857d096e 0x2e0008003000e 0x3c2be84b70395) (w 0x360008003000a 0x40018695000d 0x43429c4007801a 0x2c2bd8189000e))) (q (q (w 0x474013800f0ad2 0xb84001c003000a 0x1e00186c0800b 0x15ea005c003120d) (w 0xc2006c5730096 0x3429c400f8006 0x1c2b7800b0002 0x160138569000a)) (q (w 0x149c2cc817b0b1d 0x3d400440078b2a 0x3f43fb4009800a 0x32c2a7400b800a) (w 0x15bc170800f0afa 0x2c0f280030d82 0x1a004c5710012 0x3fc360856f0d2a))))) (q (w 0x9c00280030012 0x1400d8008800f 0x9c43380068017 0x2092003c00b0006) (w 0x1c0018695008e 0x1407f800b1122 0x10012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h79 h94 h95 h96 h109 h111 h123 h125 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573595 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1433 96),(R (R Z2750 u119 119) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z440 65),(R u34 Z1916 34),Z3007,(R u65 Z440 65)⟩,⟨(R u96 Z822 96),(R u98 Z2157 98),Z3327,(R u96 Z822 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2370,Z4025,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z139,Z1519,(R u63 Z2808 63),Z139⟩,⟨Z541,Z1997,Z3071,Z541⟩,⟨Z961,(R u123 Z2210 123),Z3866,Z961⟩,⟨(R u96 Z1223 96),Z2474,Z4056,(R u96 Z1223 96)⟩⟩,⟨⟨Z249,Z1746,(R (R Z2906 u119 119) u128 128),Z249⟩,⟨Z616,Z2045,(R u63 Z3139 63),Z616⟩,⟨Z1032,Z2261,Z3931,Z1032⟩,⟨Z1280,(R (R Z2619 u59 59) u179 179),Z4119,Z1280⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1828 98),Z2948,(R Z348 u79 79)⟩,⟨Z712,(R (R Z2086 u33 33) u45 45),(R u63 Z3235 63),Z712⟩,⟨(R Z1100 u150 150),Z2329,Z3957,(R Z1100 u150 150)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2680,Z4158,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1444,Z2781,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R u98 Z1942 98),(R Z3015 u114 114),(R u65 Z449 65)⟩,⟨(R u82 Z906 82),Z2166,Z3496,(R u82 Z906 82)⟩,⟨Z1188,Z2381,Z4032,Z1188⟩⟩,⟨⟨Z174,(R u63 Z1571 63),(R u63 Z2817 63),Z174⟩,⟨Z554,(R (R Z2009 u111 111) u119 119),(R (R Z3094 u59 59) u188 188),Z554⟩,⟨(R Z966 u81 81),Z2223,Z3902,(R Z966 u81 81)⟩,⟨Z1231,(R (R Z2484 u111 111) u128 128),Z4062,Z1231⟩⟩,⟨⟨(R Z296 u66 66),Z1778,(R Z2911 u128 128),(R Z296 u66 66)⟩,⟨(R u109 Z651 109),Z2052,Z3197,(R u109 Z651 109)⟩,⟨Z1053,Z2267,Z3937,Z1053⟩,⟨Z1288,(R u123 Z2634 123),Z4123,Z1288⟩⟩,⟨⟨Z381,(R u98 Z1838 98),Z2958,Z381⟩,⟨(R Z723 u94 94),(R u109 Z2097 109),(R u63 Z3240 63),(R Z723 u94 94)⟩,⟨(R u82 Z1115 82),(R u109 Z2356 109),(R (R Z3964 u15 15) u79 79),(R u82 Z1115 82)⟩,⟨(R u123 Z1376 123),(R Z2696 u114 114),Z4162,(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1473 u157 157),Z2788,(R u65 Z116 65)⟩,⟨Z460,Z1955,(R u127 (R u123 Z3051 123) 127),Z460⟩,⟨Z917,(R (R Z2191 u59 59) u171 171),Z3639,Z917⟩,⟨Z1211,(R (R Z2404 u15 15) u45 45),Z4039,Z1211⟩⟩,⟨⟨(R u1 Z207 1),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u63 Z2824 63),(R u1 Z207 1)⟩,⟨(R Z564 u79 79),Z2020,(R u123 Z3106 123),(R Z564 u79 79)⟩,⟨(R u82 Z1000 82),Z2242,Z3914,(R u82 Z1000 82)⟩,⟨Z1251,Z2499,Z4105,Z1251⟩⟩,⟨⟨Z329,Z1789,Z2932,Z329⟩,⟨(R u109 Z663 109),Z2056,(R Z3201 u190 190),(R u109 Z663 109)⟩,⟨Z1064,(R u109 Z2309 109),Z3943,Z1064⟩,⟨(R u82 Z1323 82),(R Z2643 u119 119),Z4138,(R u82 Z1323 82)⟩⟩,⟨⟨Z401,(R u109 Z1880 109),Z2968,Z401⟩,⟨Z792,(R Z2114 u97 97),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z792⟩,⟨(R Z1153 u151 151),(R u109 Z2361 109),(R (R Z3972 u15 15) u79 79),(R Z1153 u151 151)⟩,⟨Z1403,(R Z2722 u181 181),Z4166,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2801 u114 114),(R u65 Z127 65)⟩,⟨(R Z507 u66 66),(R Z1983 u167 167),(R u127 (R u123 Z3061 123) 127),(R Z507 u66 66)⟩,⟨Z948,Z2198,Z3706,Z948⟩,⟨(R u96 Z1216 96),(R Z2459 u176 176),Z4046,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z2897,(R u65 Z233 65)⟩,⟨(R Z591 u140 140),Z2039,(R u63 Z3126 63),(R Z591 u140 140)⟩,⟨(R u82 Z1010 82),Z2254,(R (R Z3919 u15 15) u79 79),(R u82 Z1010 82)⟩,⟨Z1267,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4112,Z1267⟩⟩,⟨⟨Z336,(R Z1795 u97 97),(R (R Z2938 u59 59) u185 185),Z336⟩,⟨Z687,Z2060,(R (R (R Z3226 u94 94) u125 125) u128 128),Z687⟩,⟨(R Z1071 u81 81),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3950,(R Z1071 u81 81)⟩,⟨Z1341,Z2665,Z4154,Z1341⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z1893 109),Z2998,(R u1 Z421 1)⟩,⟨Z818,(R u98 Z2148 98),(R u63 Z3269 63),Z818⟩,⟨Z1158,(R u109 Z2365 109),(R (R Z3978 u15 15) u79 79),Z1158⟩,⟨(R u96 Z1425 96),Z2736,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1437 96),(R (R Z2752 u119 119) u125 125),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R u98 Z1932 98),Z3010,(R u65 Z443 65)⟩,⟨(R u96 Z823 96),(R u98 Z2158 98),Z3328,(R u96 Z823 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2371,Z4028,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z146,Z1520,(R u63 Z2811 63),Z146⟩,⟨Z542,(R (R Z2005 u111 111) u119 119),Z3086,Z542⟩,⟨Z962,(R u123 Z2212 123),Z3896,Z962⟩,⟨(R u96 Z1225 96),Z2476,Z4059,(R u96 Z1225 96)⟩⟩,⟨⟨Z275,Z1751,(R (R Z2907 u119 119) u128 128),Z275⟩,⟨Z617,Z2046,Z3177,Z617⟩,⟨Z1038,Z2262,Z3934,Z1038⟩,⟨(R Z1282 u81 81),(R (R Z2620 u59 59) u179 179),Z4120,(R Z1282 u81 81)⟩⟩,⟨⟨Z353,(R u98 Z1829 98),(R u123 Z2952 123),Z353⟩,⟨(R Z718 u94 94),(R (R Z2089 u33 33) u45 45),(R u63 Z3236 63),(R Z718 u94 94)⟩,⟨(R u82 Z1103 82),Z2345,Z3959,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u59 59) u155 155),Z2690,Z4159,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z88,Z1447,Z2782,Z88⟩,⟨(R u65 Z450 65),(R u98 Z1943 98),(R u127 (R u123 Z3045 123) 127),(R u65 Z450 65)⟩,⟨(R u82 Z907 82),Z2170,Z3560,(R u82 Z907 82)⟩,⟨Z1192,(R u63 Z2388 63),Z4033,Z1192⟩⟩,⟨⟨Z187,(R u96 Z1649 96),(R u63 Z2820 63),Z187⟩,⟨Z558,(R (R Z2010 u111 111) u119 119),(R (R Z3096 u59 59) u188 188),Z558⟩,⟨(R Z967 u81 81),Z2229,Z3909,(R Z967 u81 81)⟩,⟨Z1235,(R (R Z2485 u111 111) u128 128),Z4063,Z1235⟩⟩,⟨⟨(R Z298 u66 66),Z1779,Z2912,(R Z298 u66 66)⟩,⟨Z652,Z2053,(R Z3198 u190 190),Z652⟩,⟨Z1057,Z2269,Z3938,Z1057⟩,⟨(R u18 Z1290 18),(R u123 Z2635 123),Z4135,(R u18 Z1290 18)⟩⟩,⟨⟨Z387,(R u98 Z1839 98),(R Z2963 u125 125),Z387⟩,⟨Z777,(R u109 Z2102 109),(R u63 Z3244 63),Z777⟩,⟨(R Z1126 u94 94),(R u109 Z2357 109),(R (R Z3965 u15 15) u79 79),(R Z1126 u94 94)⟩,⟨(R Z1388 u95 95),(R Z2697 u114 114),Z4163,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1490,Z2793,(R u65 Z117 65)⟩,⟨Z471,Z1958,(R u127 (R u123 Z3055 123) 127),Z471⟩,⟨Z922,(R (R Z2193 u59 59) u171 171),Z3641,Z922⟩,⟨Z1212,Z2435,Z4041,Z1212⟩⟩,⟨⟨(R u65 Z225 65),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u63 Z2826 63),(R u65 Z225 65)⟩,⟨Z565,Z2021,(R u123 Z3107 123),Z565⟩,⟨(R u82 Z1007 82),Z2243,Z3915,(R u82 Z1007 82)⟩,⟨(R Z1256 u17 17),Z2525,Z4108,(R Z1256 u17 17)⟩⟩,⟨⟨Z330,Z1790,(R (R Z2933 u59 59) u185 185),Z330⟩,⟨(R u109 Z664 109),Z2057,Z3220,(R u109 Z664 109)⟩,⟨Z1065,(R u109 Z2311 109),Z3944,Z1065⟩,⟨(R u82 Z1328 82),Z2647,Z4139,(R u82 Z1328 82)⟩⟩,⟨⟨Z402,Z1881,Z2969,Z402⟩,⟨Z795,(R u34 Z2122 34),(R u63 Z3265 63),Z795⟩,⟨(R Z1154 u151 151),(R u109 Z2362 109),(R (R Z3975 u15 15) u79 79),(R Z1154 u151 151)⟩,⟨Z1404,(R Z2724 u181 181),Z4167,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2802 u114 114),(R u65 Z128 65)⟩,⟨(R Z510 u66 66),Z1985,(R u127 (R u123 Z3062 123) 127),(R Z510 u66 66)⟩,⟨Z949,(R u123 Z2199 123),Z3755,Z949⟩,⟨(R u96 Z1217 96),(R Z2460 u176 176),Z4047,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z2898,(R u65 Z237 65)⟩,⟨Z611,Z2040,(R u63 Z3128 63),Z611⟩,⟨(R u82 Z1011 82),Z2255,Z3922,(R u82 Z1011 82)⟩,⟨Z1268,Z2594,Z4113,Z1268⟩⟩,⟨⟨Z342,(R Z1796 u97 97),(R u123 Z2940 123),Z342⟩,⟨Z690,Z2063,(R (R (R Z3227 u94 94) u125 125) u128 128),Z690⟩,⟨(R Z1072 u81 81),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3952,(R Z1072 u81 81)⟩,⟨Z1342,(R Z2671 u50 50),Z4155,Z1342⟩⟩,⟨⟨(R u1 Z426 1),Z1894,Z3001,(R u1 Z426 1)⟩,⟨(R u96 Z819 96),(R u98 Z2151 98),(R u63 Z3270 63),(R u96 Z819 96)⟩,⟨Z1161,Z2367,(R (R Z3979 u15 15) u79 79),Z1161⟩,⟨(R u96 Z1426 96),Z2745,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1438 96),Z2753,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R u98 Z1936 98),(R Z3012 u114 114),(R u65 Z446 65)⟩,⟨(R Z825 u79 79),(R u98 Z2160 98),Z3488,(R Z825 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2374,Z4030,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u63 Z1566 63),(R u63 Z2814 63),Z158⟩,⟨Z546,(R Z2006 u111 111),(R (R Z3092 u59 59) u188 188),Z546⟩,⟨(R Z964 u81 81),(R u123 Z2216 123),(R (R Z3897 u15 15) u79 79),(R Z964 u81 81)⟩,⟨(R u96 Z1226 96),Z2479,Z4060,(R u96 Z1226 96)⟩⟩,⟨⟨(R Z294 u66 66),Z1763,(R (R Z2909 u119 119) u128 128),(R Z294 u66 66)⟩,⟨Z618,Z2047,Z3187,Z618⟩,⟨Z1039,Z2265,Z3935,Z1039⟩,⟨(R Z1283 u81 81),(R u123 Z2629 123),Z4121,(R Z1283 u81 81)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z1836 98),(R u123 Z2953 123),(R Z377 u136 136)⟩,⟨(R Z720 u94 94),(R u109 Z2091 109),(R u63 Z3238 63),(R Z720 u94 94)⟩,⟨(R u82 Z1109 82),Z2348,Z3960,(R u82 Z1109 82)⟩,⟨Z1369,Z2691,Z4160,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1469 u157 157),Z2783,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R u98 Z1944 98),(R u127 (R u123 Z3049 123) 127),(R u65 Z452 65)⟩,⟨(R u82 Z910 82),Z2175,Z3613,(R u82 Z910 82)⟩,⟨Z1198,(R u63 Z2390 63),Z4034,Z1198⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u63 Z2821 63),(R Z190 u66 66)⟩,⟨(R Z559 u79 79),Z2011,(R u123 Z3101 123),(R Z559 u79 79)⟩,⟨(R u82 Z997 82),Z2230,Z3912,(R u82 Z997 82)⟩,⟨Z1239,(R (R Z2486 u111 111) u128 128),Z4064,Z1239⟩⟩,⟨⟨Z300,Z1781,Z2920,Z300⟩,⟨(R u109 Z653 109),Z2054,(R Z3199 u190 190),(R u109 Z653 109)⟩,⟨Z1058,Z2273,Z3939,Z1058⟩,⟨(R u82 Z1316 82),Z2636,Z4136,(R u82 Z1316 82)⟩⟩,⟨⟨Z388,(R u98 Z1840 98),Z2965,Z388⟩,⟨Z788,(R u109 Z2103 109),(R u63 Z3245 63),Z788⟩,⟨Z1129,(R u109 Z2358 109),(R (R Z3969 u15 15) u79 79),Z1129⟩,⟨Z1394,(R Z2699 u114 114),Z4164,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1494 u94 94) u95 95),Z2794,(R u65 Z125 65)⟩,⟨Z472,(R Z1979 u167 167),(R u127 (R u123 Z3056 123) 127),Z472⟩,⟨Z926,(R (R Z2195 u59 59) u171 171),Z3697,Z926⟩,⟨(R u96 Z1213 96),(R Z2456 u176 176),Z4044,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2859,(R u65 Z231 65)⟩,⟨(R Z588 u140 140),Z2030,(R Z3123 u128 128),(R Z588 u140 140)⟩,⟨(R u82 Z1008 82),Z2250,Z3916,(R u82 Z1008 82)⟩,⟨Z1262,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4109,Z1262⟩⟩,⟨⟨Z332,Z1791,(R (R Z2934 u59 59) u185 185),Z332⟩,⟨(R Z665 u79 79),Z2058,(R (R Z3224 u125 125) u128 128),(R Z665 u79 79)⟩,⟨Z1069,(R u109 Z2320 109),Z3945,Z1069⟩,⟨(R u82 Z1329 82),Z2652,Z4140,(R u82 Z1329 82)⟩⟩,⟨⟨Z404,(R u109 Z1886 109),Z2992,Z404⟩,⟨(R u96 Z815 96),(R u34 Z2125 34),(R u63 Z3266 63),(R u96 Z815 96)⟩,⟨(R Z1155 u151 151),(R u109 Z2363 109),(R (R Z3976 u15 15) u79 79),(R Z1155 u151 151)⟩,⟨Z1414,(R Z2726 u181 181),Z1414,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1499 u95 95) u125 125),(R Z2804 u114 114),(R u65 Z129 65)⟩,⟨Z512,Z1988,(R u127 (R u123 Z3063 123) 127),Z512⟩,⟨Z950,(R u123 Z2204 123),Z3756,Z950⟩,⟨Z1218,(R Z2461 u176 176),Z4049,Z1218⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z2901,(R u65 Z238 65)⟩,⟨Z614,Z2042,(R u63 Z3135 63),Z614⟩,⟨Z1023,Z2256,Z3924,Z1023⟩,⟨Z1273,(R (R Z2615 u59 59) u179 179),Z4115,Z1273⟩⟩,⟨⟨Z345,(R u98 Z1826 98),(R u123 Z2941 123),Z345⟩,⟨Z691,Z2064,(R u63 Z3232 63),Z691⟩,⟨(R Z1074 u81 81),(R (R u109 Z2327 109) u125 125),Z3955,(R Z1074 u81 81)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2678,Z4156,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z434 65),(R u109 Z1898 109),Z3003,(R u65 Z434 65)⟩,⟨(R u96 Z820 96),(R u98 Z2152 98),(R u63 Z3272 63),(R u96 Z820 96)⟩,⟨(R Z1176 u95 95),Z2368,(R (R Z3980 u15 15) u79 79),(R Z1176 u95 95)⟩,⟨(R u96 Z1427 96),(R (R Z2747 u119 119) u125 125),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1439 96),Z2755,(R u65 Z28 65)⟩,⟨(R u65 Z447 65),(R u98 Z1937 98),(R Z3013 u114 114),(R u65 Z447 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2161 98),Z3495,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2375,Z4031,Z1182⟩⟩,⟨⟨Z159,(R u63 Z1568 63),(R u63 Z2815 63),Z159⟩,⟨Z547,(R (R Z2008 u111 111) u119 119),(R (R Z3093 u59 59) u188 188),Z547⟩,⟨(R Z965 u81 81),(R Z2218 u111 111),Z3901,(R Z965 u81 81)⟩,⟨(R u96 Z1228 96),(R (R Z2482 u111 111) u128 128),Z4061,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1777,(R (R Z2910 u119 119) u128 128),(R Z295 u66 66)⟩,⟨Z650,Z2051,Z3196,Z650⟩,⟨Z1051,Z2266,Z3936,Z1051⟩,⟨(R Z1285 u81 81),Z2630,Z4122,(R Z1285 u81 81)⟩⟩,⟨⟨(R Z379 u136 136),(R u98 Z1837 98),(R u123 Z2954 123),(R Z379 u136 136)⟩,⟨(R Z722 u94 94),(R u109 Z2096 109),(R u63 Z3239 63),(R Z722 u94 94)⟩,⟨(R u82 Z1114 82),Z2349,(R (R Z3963 u15 15) u79 79),(R u82 Z1114 82)⟩,⟨(R u123 Z1371 123),Z2692,Z4161,(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1470 u157 157),Z2787,(R u65 Z115 65)⟩,⟨Z455,(R u98 Z1948 98),(R u127 (R u123 Z3050 123) 127),Z455⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2183,Z3632,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1210 96),(R u63 Z2399 63),Z4038,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z193 u66 66),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u63 Z2823 63),(R Z193 u66 66)⟩,⟨(R Z561 u79 79),Z2019,(R u123 Z3105 123),(R Z561 u79 79)⟩,⟨(R u82 Z998 82),Z2233,Z3913,(R u82 Z998 82)⟩,⟨Z1248,Z2488,Z4103,Z1248⟩⟩,⟨⟨Z310,Z1782,Z2922,Z310⟩,⟨(R u109 Z654 109),Z2055,(R Z3200 u190 190),(R u109 Z654 109)⟩,⟨Z1063,(R u109 Z2307 109),(R (R Z3940 u15 15) u79 79),Z1063⟩,⟨(R u82 Z1322 82),(R u123 Z2640 123),Z4137,(R u82 Z1322 82)⟩⟩,⟨⟨Z399,Z1852,Z2966,Z399⟩,⟨Z790,(R u109 Z2109 109),(R u63 Z3246 63),Z790⟩,⟨(R Z1151 u151 151),(R u109 Z2359 109),(R (R Z3970 u15 15) u79 79),(R Z1151 u151 151)⟩,⟨Z1402,(R Z2721 u181 181),Z4165,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2799,(R u65 Z126 65)⟩,⟨(R Z506 u66 66),(R Z1982 u167 167),(R u127 (R u123 Z3057 123) 127),(R Z506 u66 66)⟩,⟨Z935,(R (R Z2196 u59 59) u171 171),Z3704,Z935⟩,⟨Z1215,(R Z2458 u176 176),Z4045,Z1215⟩⟩,⟨⟨(R u65 Z232 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2862,(R u65 Z232 65)⟩,⟨(R Z590 u140 140),Z2031,(R u63 Z3125 63),(R Z590 u140 140)⟩,⟨(R u82 Z1009 82),Z2253,Z3917,(R u82 Z1009 82)⟩,⟨Z1264,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4110,Z1264⟩⟩,⟨⟨Z333,(R Z1794 u97 97),(R (R Z2935 u59 59) u185 185),Z333⟩,⟨Z671,Z2059,(R (R (R Z3225 u94 94) u125 125) u128 128),Z671⟩,⟨(R Z1070 u81 81),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3949,(R Z1070 u81 81)⟩,⟨(R Z1337 u94 94),Z2654,Z4153,(R Z1337 u94 94)⟩⟩,⟨⟨Z406,(R u109 Z1892 109),Z2997,Z406⟩,⟨(R u96 Z817 96),(R u98 Z2145 98),(R u63 Z3267 63),(R u96 Z817 96)⟩,⟨Z1156,(R u109 Z2364 109),(R (R Z3977 u15 15) u79 79),Z1156⟩,⟨(R u96 Z1421 96),Z2733,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1510,(R Z2805 u114 114),(R u65 Z130 65)⟩,⟨Z522,Z1991,(R u123 Z3068 123),Z522⟩,⟨Z960,(R u123 Z2206 123),Z3799,Z960⟩,⟨(R u96 Z1222 96),Z2472,Z4054,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2904,(R u65 Z239 65)⟩,⟨Z615,Z2043,(R u63 Z3137 63),Z615⟩,⟨Z1027,Z2258,Z3929,Z1027⟩,⟨Z1274,(R (R Z2616 u59 59) u179 179),Z4118,Z1274⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1827 98),(R u123 Z2942 123),(R Z347 u79 79)⟩,⟨Z701,Z2080,(R u63 Z3234 63),Z701⟩,⟨(R u18 Z1081 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3956,(R u18 Z1081 18)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2679,Z4157,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1901 u97 97),Z3004,(R u65 Z437 65)⟩,⟨Z821,(R u98 Z2154 98),Z3317,Z821⟩,⟨(R (R Z1177 u95 95) u119 119),Z2369,Z4023,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1432 96),(R (R Z2748 u119 119) u125 125),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
