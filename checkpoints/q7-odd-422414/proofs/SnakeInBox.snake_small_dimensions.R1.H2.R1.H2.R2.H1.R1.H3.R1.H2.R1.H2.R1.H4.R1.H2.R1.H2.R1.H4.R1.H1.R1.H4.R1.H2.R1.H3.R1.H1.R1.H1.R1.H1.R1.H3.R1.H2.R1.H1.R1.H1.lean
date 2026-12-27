import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2441339 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 1666395641519816754) (lf 141838208024582)) (node (lf 118209782145159) (lf 1679437) (lf 8658067553) (lf 118209782145159)) (node (lf 15637749897) (lf 118761685926038) (lf 3424615) (lf 15637749897)) (node (lf 12148170901) (lf 1135030266232520916) (lf 119858981978166) (lf 12148170901))) (node (node (lf 13356032135) (lf 139101174472877) (lf 68727597867061) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 1504253957957566478) (lf 3195173) (lf 7969822190145161560200)) (node (lf 15906218155) (lf 136903762043093) (lf 3309941) (lf 15906218155)) (node (lf 101167352135830) (lf 106390194929471083827036192) (lf 138551351017536) (lf 101167352135830))) (node (node (lf 11476885643) (lf 106115489988768) (lf 66528306077785) (lf 11476885643)) (node (lf 53330676293649) (lf 63228026216531) (lf 3440955) (lf 53330676293649)) (node (lf 4362477585) (lf 12765570287955625001034) (lf 3473791) (lf 4362477585)) (node (lf 66524279021593) (lf 991337) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 12013707411) (lf 14027399367) (lf 14020102025498824900700) (lf 12013707411)) (node (lf 11342766215) (lf 7852499029) (lf 3408215) (lf 11342766215)) (node (lf 102816485367955) (lf 6510321755) (lf 105563317338136) (lf 102816485367955)) (node (lf 136902151184537) (lf 8389501005) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 9799024774) (lf 68723839311931) (lf 16376553682) (lf 9799024774)) (node (lf 963870386017198214) (lf 7315529805) (lf 8658034753) (lf 963870386017198214)) (node (lf 1342104577746755594) (lf 1777753) (lf 3457387) (lf 1342104577746755594)) (node (lf 12685058197) (lf 794719) (lf 105565599039546) (lf 12685058197))) (node (node (lf 92918464454791) (lf 1581121) (lf 136905641320661) (lf 92918464454791)) (node (lf 120409073868939) (lf 6510223433) (lf 3326245) (lf 120409073868939)) (node (lf 15906349229) (lf 136903762043081) (lf 3424633) (lf 15906349229)) (node (lf 35737953558581) (lf 1013430876934635680) (lf 136353804124246) (lf 35737953558581))) (node (node (lf 95117487743115) (lf 1745097) (lf 13872528070710125199448) (lf 95117487743115)) (node (lf 123708011454609) (lf 133605361361107) (lf 3440961) (lf 123708011454609)) (node (lf 12953460905) (lf 121510733439179) (lf 1179664) (lf 12953460905)) (node (lf 136901614297269) (lf 136904835670185) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013756563) (lf 14564335817) (lf 139104664527069) (lf 12013756563)) (node (lf 1384489) (lf 14832836821) (lf 3359067) (lf 1384489)) (node (lf 133602945163411) (lf 68725987057741) (lf 136349643374616) (lf 133602945163411)) (node (lf 1531963) (lf 15906472108) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4765048839) (lf 8389140541) (lf 16309174450) (lf 4765048839)) (node (lf 84628054252200188107210760) (lf 15906480331) (lf 3162371) (lf 84628054252200188107210760)) (node (lf 12550758539) (lf 53332287348761) (lf 3457393) (lf 12550758539)) (node (lf 1396146674501828646) (lf 1843297) (lf 133053390143546) (lf 1396146674501828646))) (node (node (lf 900812294652502150) (lf 11806492703664571351072) (lf 139104933028053) (lf 900812294652502150)) (node (lf 1318945) (lf 6510223433) (lf 3522869) (lf 1318945)) (node (lf 1450151) (lf 136904298930377) (lf 3375485) (lf 1450151)) (node (lf 35737953558553) (lf 942179) (lf 136354072559706) (lf 35737953558553))) (node (node (lf 9731956875) (lf 712775) (lf 136905641107641) (lf 9731956875)) (node (lf 1417385) (lf 133605092909203) (lf 3178821) (lf 1417385)) (node (lf 106114751733905) (lf 120960977617050) (lf 119856431841296) (lf 106114751733905)) (node (lf 101717107875993) (lf 199018853187658) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 116560313360530) (lf 1663051) (lf 139104597278908) (lf 116560313360530)) (node (lf 12416524455) (lf 16443416725) (lf 3490139) (lf 12416524455)) (node (lf 1089973376486105234) (lf 123709890978005) (lf 1572928) (lf 1089973376486105234)) (node (lf 103916399648939) (lf 7047094321) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208351879) (lf 139101174472891) (lf 66528306159669) (lf 11208351879)) (node (lf 119309428072601) (lf 15906480269) (lf 3547567) (lf 119309428072601)) (node (lf 4094042157) (lf 66526963769417) (lf 3391859) (lf 4094042157)) (node (lf 101717107957911) (lf 53332287299617) (lf 119859653066816) (lf 101717107957911))) (node (node (lf 5033517067) (lf 106115557171361) (lf 1117027414004367540) (lf 5033517067)) (node (lf 4362346513) (lf 123709085524113) (lf 3211577) (lf 4362346513)) (node (lf 1450033) (lf 8265118743802991411352) (lf 3359103) (lf 1450033)) (node (lf 35737953542169) (lf 196819561496614) (lf 138553498501216) (lf 35737953542169))) (node (node (lf 7674638247921714299016) (lf 1646665) (lf 1121530463204868280) (lf 7674638247921714299016)) (node (lf 1368103) (lf 1089988771796639890) (lf 3342661) (lf 1368103)) (node (lf 63225878437907) (lf 1810525) (lf 138548129792016) (lf 63225878437907)) (node (lf 136902151184565) (lf 1941613) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 100615582834823) (lf 6107521035) (lf 1056863) (lf 100615582834823)) (node (lf 11879653513) (lf 12617996333166656798742) (lf 3408225) (lf 11879653513)) (node (lf 7852236853) (lf 139103053766861) (lf 1982578) (lf 7852236853)) (node (lf 846779546229620890) (lf 1657395038596497456) (lf 846779546229620890) (lf 846779546229620890))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 1666395641519685682) (lf 1138823)) (node (lf 819738705199775878) (lf 5436448843) (lf 8658067521) (lf 819738705199775878)) (node (lf 1400875) (lf 972895731106496662) (lf 3457383) (lf 1400875)) (node (lf 16443154611) (lf 1135030266232520908) (lf 123157516910646) (lf 16443154611))) (node (node (lf 7305658333200028598407) (lf 864795044787683500) (lf 13724918087124272185396) (lf 7305658333200028598407)) (node (lf 1269787) (lf 1504253957957533710) (lf 3227941) (lf 1269787)) (node (lf 12685025453) (lf 123709622509769) (lf 3342709) (lf 12685025453)) (node (lf 101167352037526) (lf 123709890961569) (lf 119861129461846) (lf 101167352037526))) (node (node (lf 13624369291) (lf 106115221553312) (lf 66528306077753) (lf 13624369291)) (node (lf 106113677861009) (lf 63227757748243) (lf 3473723) (lf 106113677861009)) (node (lf 11215908654132547092496) (lf 12765570287955625000986) (lf 3506559) (lf 11215908654132547092496)) (node (lf 94298575369917379513745432) (lf 860233) (lf 94298575369917379513745432) (lf 94298575369917379513745432))) (node (node (lf 10403111059) (lf 14564270279) (lf 14020102025498824900668) (lf 10403111059)) (node (lf 100616656707719) (lf 14564368595) (lf 3424599) (lf 100616656707719)) (node (lf 133603213615283) (lf 8389369947) (lf 117657945423896) (lf 133603213615283)) (node (lf 136901614182553) (lf 8389500973) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 2617368583) (lf 8389107771) (lf 16376553650) (lf 2617368583)) (node (lf 1253401) (lf 7315628109) (lf 1056865) (lf 1253401)) (node (lf 12550774955) (lf 66526426882133) (lf 3285391) (lf 12550774955)) (node (lf 16443220149) (lf 6376087639) (lf 117660227125306) (lf 16443220149))) (node (node (lf 110510650499207) (lf 35738222010417) (lf 136905641320629) (lf 110510650499207)) (node (lf 102264984453258) (lf 794705) (lf 3211559) (lf 102264984453258)) (node (lf 8707709976289488486540) (lf 136904298930389) (lf 3449251) (lf 8707709976289488486540)) (node (lf 31339772813337) (lf 123709823844512) (lf 138552827412566) (lf 31339772813337))) (node (node (lf 112709673787531) (lf 1745101) (lf 13872528070710125199416) (lf 112709673787531)) (node (lf 105563922038928) (lf 120410819158163) (lf 3473729) (lf 105563922038928)) (node (lf 11879653521) (lf 121510733439131) (lf 100065222246416) (lf 11879653521)) (node (lf 106115288719529) (lf 15638003880) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14161240211) (lf 15638077641) (lf 139104664395965) (lf 14161240211)) (node (lf 3825606697) (lf 16443449557) (lf 3391835) (lf 3825606697)) (node (lf 133603213598867) (lf 6510321741) (lf 138548666662936) (lf 133603213598867)) (node (lf 1414163272303001642) (lf 8657936489) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 11208302727) (lf 8389107765) (lf 2007157) (lf 11208302727)) (node (lf 101715631349911) (lf 14832771277) (lf 3350935) (lf 101715631349911)) (node (lf 102266125508746) (lf 66526426882121) (lf 3482023) (lf 102266125508746)) (node (lf 1396146674501828630) (lf 53332555800657) (lf 136351925076026) (lf 1396146674501828630))) (node (node (lf 1138699) (lf 11806492703664571285536) (lf 139104933028021) (lf 1138699)) (node (lf 2214797329) (lf 5436416017) (lf 3408183) (lf 2214797329)) (node (lf 1400999) (lf 123709622395033) (lf 3391869) (lf 1400999)) (node (lf 66524816023607) (lf 7047241799) (lf 138553095848026) (lf 66524816023607))) (node (node (lf 9731956871) (lf 118210990497927) (lf 136905574121688) (lf 9731956871)) (node (lf 1482921) (lf 133605361344659) (lf 3195205) (lf 1482921)) (node (lf 1466419) (lf 120960977551514) (lf 123154966773776) (lf 1466419)) (node (lf 136901614297257) (lf 199018853187626) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1237015) (lf 6107537483) (lf 139104060407996) (lf 1237015)) (node (lf 11342766217) (lf 1761367) (lf 3539291) (lf 11342766217)) (node (lf 1482805) (lf 123709890977997) (lf 1753174) (lf 1482805)) (node (lf 103916399648923) (lf 1657395038865129552) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355835527) (lf 139100906021045) (lf 68727329415253) (lf 13355835527)) (node (lf 7969714099905612644488) (lf 5436432455) (lf 3383707) (lf 7969714099905612644488)) (node (lf 7315365933) (lf 66526963769369) (lf 3424627) (lf 7315365933)) (node (lf 100617327796375) (lf 106390194929471084095537232) (lf 123158187999296) (lf 100617327796375))) (node (node (lf 10403029131) (lf 106115288670369) (lf 1135041812513849524) (lf 10403029131)) (node (lf 6509830161) (lf 114912656949392) (lf 3277113) (lf 6509830161)) (node (lf 4362477613) (lf 9150562459341049888920) (lf 3383707) (lf 4362477613)) (node (lf 66524816023605) (lf 196819561267238) (lf 136355683172466) (lf 66524816023605))) (node (node (lf 5570224147) (lf 5973286983) (lf 136904768684216) (lf 5570224147)) (node (lf 3691323431) (lf 1089990970819895442) (lf 3457359) (lf 3691323431)) (node (lf 102816619602099) (lf 53332555817045) (lf 1245208) (lf 102816619602099)) (node (lf 136901614280857) (lf 1024109) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 118207768879239) (lf 614411) (lf 25636634718) (lf 118207768879239)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3490145) (lf 15637815465)) (node (lf 93091568025198314593337364) (lf 139103322218709) (lf 2031736) (lf 93091568025198314593337364)) (node (lf 103366643826858) (lf 1990771) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1204359) (lf 35738222026805) (lf 1666395090623021106) (lf 1204359)) (node (lf 963853893275631750) (lf 6241755211) (lf 1056889) (lf 963853893275631750)) (node (lf 3959791659) (lf 118761685827734) (lf 3359083) (lf 3959791659)) (node (lf 12685090997) (lf 1135028616763703500) (lf 136351656640566) (lf 12685090997))) (node (node (lf 22541666230281) (lf 1135011022429913260) (lf 13724936101522781667380) (lf 22541666230281)) (node (lf 6107389979) (lf 1504253957554880526) (lf 3260709) (lf 6107389979)) (node (lf 15906250925) (lf 136904298930391) (lf 3252619) (lf 15906250925)) (node (lf 100617260679318) (lf 123709622460577) (lf 123159664394326) (lf 100617260679318))) (node (node (lf 13624500363) (lf 178126521466952) (lf 66528305946681) (lf 13624500363)) (node (lf 123705863905425) (lf 12470512453668838203410) (lf 3522875) (lf 123705863905425)) (node (lf 12953460909) (lf 12765570287955624935450) (lf 3539327) (lf 12953460909)) (node (lf 94300641405253634983526424) (lf 860201) (lf 94300641405253634983526424) (lf 94300641405253634983526424))) (node (node (lf 12013723795) (lf 15638012103) (lf 14020102025498824769596) (lf 12013723795)) (node (lf 12282290311) (lf 14832804051) (lf 3490135) (lf 12282290311)) (node (lf 102816619585683) (lf 68725987057749) (lf 123155503644696) (lf 102816619585683)) (node (lf 7084382990303170461848) (lf 139104127393965) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 4764852231) (lf 68723839311925) (lf 134156727763122) (lf 4764852231)) (node (lf 48932092911641) (lf 14027432139) (lf 1056833) (lf 48932092911641)) (node (lf 11611234443) (lf 53332287348809) (lf 3375473) (lf 11611234443)) (node (lf 16443154581) (lf 778331) (lf 119859250413626) (lf 16443154581))) (node (node (lf 92919001325703) (lf 35737953509409) (lf 139104664576213) (lf 92919001325703)) (node (lf 119857170497674) (lf 663569) (lf 3162411) (lf 119857170497674)) (node (lf 11879669927) (lf 123709622493337) (lf 3187075) (lf 11879669927)) (node (lf 66524279136309) (lf 123709823778976) (lf 123159932829786) (lf 66524279136309))) (node (node (lf 112161729912970) (lf 14228750536) (lf 13872528070710125068344) (lf 112161729912970)) (node (lf 123156108083344) (lf 133605361377491) (lf 3522881) (lf 123156108083344)) (node (lf 12953460881) (lf 120960977617098) (lf 105562780467216) (lf 12953460881)) (node (lf 106115288719513) (lf 7315677259) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 14161436819) (lf 14027399305) (lf 139104597410012) (lf 14161436819)) (node (lf 7046832169) (lf 16443482325) (lf 3440987) (lf 7046832169)) (node (lf 837769598330101906) (lf 8389402717) (lf 1490998) (lf 837769598330101906)) (node (lf 1414163272303001626) (lf 7315726385) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 13355786375) (lf 106115557187765) (lf 68727597867123) (lf 13355786375)) (node (lf 119307817394327) (lf 15906513101) (lf 3482023) (lf 119307817394327)) (node (lf 1417261) (lf 66526426882073) (lf 3506545) (lf 1417261)) (node (lf 1396146124410372118) (lf 53332555800609) (lf 138550948364346) (lf 1396146124410372118))) (node (node (lf 1812062219) (lf 11806492703664302850080) (lf 139104664330421) (lf 1812062219)) (node (lf 4362346521) (lf 6510223377) (lf 3506487) (lf 4362346521)) (node (lf 1400975) (lf 136904298930329) (lf 3416479) (lf 1400975)) (node (lf 66524279136297) (lf 7047241767) (lf 133055940280416) (lf 66524279136297))) (node (node (lf 79174434898054) (lf 14362935495) (lf 136905574121656) (lf 79174434898054)) (node (lf 1482925) (lf 1089990970954121427) (lf 3260741) (lf 1482925)) (node (lf 63225610018867) (lf 990912328639266970) (lf 133050571571216) (lf 63225610018867)) (node (lf 136901614297241) (lf 199018852991018) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 47832447000599) (lf 630859) (lf 1139544861982818492) (lf 47832447000599)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 3318163) (lf 15637749927)) (node (lf 4094107701) (lf 139103322218715) (lf 1785946) (lf 4094107701)) (node (lf 103916399583387) (lf 1657395038865129520) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 11208417415) (lf 139100906021037) (lf 68727329415221) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 6375956551) (lf 3490073) (lf 7969822186296669536392)) (node (lf 11879686315) (lf 103972048106303450790821912) (lf 3473779) (lf 11879686315)) (node (lf 828762948696850582) (lf 106390194929471084095537184) (lf 133053792796736) (lf 828762948696850582))) (node (node (lf 10403045515) (lf 106115490054320) (lf 1135043461982617780) (lf 10403045515)) (node (lf 6510092321) (lf 1728595) (lf 3359035) (lf 6510092321)) (node (lf 3288702993) (lf 9150593986187708924056) (lf 3408255) (lf 3288702993)) (node (lf 66524816023593) (lf 196819158614054) (lf 138554706460786) (lf 66524816023593))) (node (node (lf 10134659219) (lf 5973352521) (lf 2072701) (lf 10134659219)) (node (lf 1324087979945549830) (lf 6241853525) (lf 3490127) (lf 1324087979945549830)) (node (lf 100617462112403) (lf 53332555817037) (lf 100065759117336) (lf 100617462112403)) (node (lf 106115288604825) (lf 893005) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 118209782161559) (lf 120410282221707) (lf 8658067577) (lf 118209782161559)) (node (lf 12416524425) (lf 119311441748119) (lf 3514795) (lf 12416524425)) (node (lf 12416622771) (lf 139103322218701) (lf 2064508) (lf 12416622771)) (node (lf 103366643826842) (lf 64329148424243) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204363) (lf 4362575931) (lf 134706483585203) (lf 1204363)) (node (lf 963870386017198226) (lf 6241787981) (lf 8658034785) (lf 963870386017198226)) (node (lf 3959775243) (lf 118211594469526) (lf 3391851) (lf 3959775243)) (node (lf 16443187381) (lf 6510338135) (lf 138550679928886) (lf 16443187381))) (node (node (lf 40133852274697) (lf 1135012671898681516) (lf 139104933028083) (lf 40133852274697)) (node (lf 120409073868947) (lf 1712209) (lf 3309861) (lf 120409073868947)) (node (lf 12684992653) (lf 123709622509721) (lf 3375481) (lf 12684992653)) (node (lf 1515577) (lf 123709823844560) (lf 133055269191766) (lf 1515577))) (node (node (lf 7453250302387237781643) (lf 1679561) (lf 66527500640313) (lf 7453250302387237781643)) (node (lf 123708011454617) (lf 120410953392339) (lf 3375425) (lf 123708011454617)) (node (lf 11879686289) (lf 12765570287405265141786) (lf 83572547584016) (lf 11879686289)) (node (lf 106115288719541) (lf 8121032745) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 14161207443) (lf 13490512009) (lf 14020102025498287898684) (lf 14161207443)) (node (lf 100066833784966) (lf 16443416787) (lf 3211609) (lf 100066833784966)) (node (lf 133603213631667) (lf 6510321749) (lf 133051108442136) (lf 133603213631667)) (node (lf 9150418326558640242840) (lf 16913375436) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 2617434119) (lf 68723839311917) (lf 134156727763122) (lf 2617434119)) (node (lf 84628054252200188107210772) (lf 14832738507) (lf 8657838145) (lf 84628054252200188107210772)) (node (lf 102815948431499) (lf 66526963769431) (lf 3408241) (lf 102815948431499)) (node (lf 1499191) (lf 778327) (lf 123157785346106) (lf 1499191))) (node (node (lf 110512261111943) (lf 11806492703664571351088) (lf 139104664576181) (lf 110512261111943)) (node (lf 981886983751221386) (lf 6510223437) (lf 3244337) (lf 981886983751221386)) (node (lf 1450155) (lf 136903762026649) (lf 3219847) (lf 1450155)) (node (lf 35737953558569) (lf 123709555343520) (lf 133055537627226) (lf 35737953558569))) (node (node (lf 1171471) (lf 1630279) (lf 13872528070709319761976) (lf 1171471)) (node (lf 160532187676712) (lf 120410953375891) (lf 3547567) (lf 160532187676712)) (node (lf 106114751766673) (lf 990912328639266970) (lf 117657408552976) (lf 106114751766673)) (node (lf 136902151184567) (lf 7315480619) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 3556974613) (lf 15638143177) (lf 139104597409980) (lf 3556974613)) (node (lf 11879653543) (lf 14832803989) (lf 3473755) (lf 11879653543)) (node (lf 1089971177462849682) (lf 8389369941) (lf 1523770) (lf 1089971177462849682)) (node (lf 1414163272302936090) (lf 7315529777) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 10134610055) (lf 106115557187757) (lf 66528306159701) (lf 10134610055)) (node (lf 119307280507017) (lf 15906611405) (lf 3514795) (lf 119307280507017)) (node (lf 3288703019) (lf 66526963769429) (lf 3359091) (lf 3288703019)) (node (lf 101717107957927) (lf 53332555735073) (lf 117660629778496) (lf 101717107957927))) (node (node (lf 2885804043) (lf 106115557171377) (lf 1135043461982863540) (lf 2885804043)) (node (lf 6509830169) (lf 123709085556881) (lf 3522871) (lf 6509830169)) (node (lf 96768433111182) (lf 136903761928345) (lf 3441021) (lf 96768433111182)) (node (lf 66524279136281) (lf 196819561496646) (lf 136354475212896) (lf 66524279136281))) (node (node (lf 6493974569610265067656) (lf 13423403142) (lf 136905573990584) (lf 6493974569610265067656)) (node (lf 12081004712) (lf 981902380739747986) (lf 3293509) (lf 12081004712)) (node (lf 63225878470707) (lf 120410617757850) (lf 136349106503696) (lf 63225878470707)) (node (lf 106115288703129) (lf 199018181902378) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 100615582834835) (lf 745547) (lf 1139544861982818492) (lf 100615582834835)) (node (lf 12416589993) (lf 12617996333166656897046) (lf 3375457) (lf 12416589993)) (node (lf 7852204085) (lf 139103053766869) (lf 1835104) (lf 7852204085)) (node (lf 102816351084699) (lf 1657395038864932912) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13355901063) (lf 139101174472885) (lf 68727597867093) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 1504253957957566534) (lf 3178789) (lf 7969822190145161576584)) (node (lf 12684992683) (lf 123709622509781) (lf 3539315) (lf 12684992683)) (node (lf 101167352135846) (lf 106390194929471084095471648) (lf 136352327729216) (lf 101167352135846))) (node (node (lf 13624270987) (lf 106115490054304) (lf 2039929) (lf 13624270987)) (node (lf 53330676293657) (lf 63227757764691) (lf 3391803) (lf 53330676293657)) (node (lf 4362477609) (lf 1794139) (lf 3441023) (lf 4362477609)) (node (lf 66524816023577) (lf 1908841) (lf 138555109113976) (lf 66524816023577))) (node (node (lf 10403094675) (lf 7047159881) (lf 68727329366109) (lf 10403094675)) (node (lf 12282306727) (lf 7852466261) (lf 3162451) (lf 12282306727)) (node (lf 133602945179827) (lf 68725987057755) (lf 102264782405656) (lf 133602945179827)) (node (lf 136902151184553) (lf 892973) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 118209782145171) (lf 13691871370) (lf 1056893) (lf 118209782145171)) (node (lf 15637881001) (lf 118761685926086) (lf 3359079) (lf 15637881001)) (node (lf 12685058227) (lf 1008927827197329612) (lf 105565330604086) (lf 12685058227)) (node (lf 103366643761306) (lf 1666395641519816786) (lf 103366643761306) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9322e0c2cd05fd 0x14ec27f45c384d2 0x17161e085b689ff 0x13322e3c53b098d) (w 0x14ac29444cd8932 0x17260a082348a53 0x11ea2e5c3c10891 0x14e22e6c49b0a72)) (q (w 0x11ec27b85cf8a76 0x12f22e9c3a10ba3 0xad42a444bd8a76 0x135c27a84a68bab) (w 0x140a2ebc245019e 0x17661de8503892a 0x11ec2e7c5cf0a4d 0x170a2eec5cb0bb7))) (q (q (w 0x150c23d45c3851a 0xe8422383f88bbf 0x131c27b850d046a 0x178e0b580088bc3) (w 0xc22f2c1870879 0x9a418240138026 0x5f40b6403184c2 0x47c090846e8bcf)) (q (w 0x17ae0eb80d68bd3 0x13ea24dc49b0a61 0x144c26d45ed89fa 0x137627e84dc89b7) (w 0x13a22f7c38b0ae9 0x12fa274c4f70a76 0x123c2c744bf8a6a 0x14fc23d45f18b12)))) (q (q (q (w 0xdf41bd824c8a7f 0x17ae0ee85ea8be7 0x7b22fac38f0ae5 0x125c25a45f782a6) (w 0x12d629584e2892f 0x138e11081450481 0x14ca2fcc3790499 0x6cc2db45fb8a6a)) (q (w 0x12822fec5830b36 0x12e606784b90a5e 0x17fe0a4814501ad 0x902300c4d10489) (w 0x124c25446038442 0x109c22b4493819e 0x181610c81fc8953 0x102a303c1110011))) (q (q (w 0x14d42754609884e 0x167a270c4e10c17 0x167a306c48308fa 0x16da307c485091a) (w 0x167a308c4850916 0x16da309c59b090e 0x184e309848f0912 0x180e06b85ff0c05)) (q (w 0x6260c482ef00e1 0x17fc098817f033d 0x17602e818885df 0x14e20c4c5ef0ae5) (w 0x14e623d82330b8e 0xf041dd45c78422 0x71625c81c48bdf 0x1c225cc3b10af1))))) (q (q (q (q (w 0x13f42a141818302 0x8540ad81fa8a87 0x185e24a85108c2b 0x18662dc83630b59) (w 0x149c282c53b0a09 0x34406a81e68c37 0x146e295851a83cf 0x14ec28b44c18982)) (q (w 0xd5c147827e8a77 0x126428f461d86a2 0x12ce29a84b28c3f 0x89224dc49b0a2d) (w 0x6140fe4517830a 0x14b4248462182fa 0x188e20a857a8923 0x149a28cc5350a31))) (q (q (w 0x188c2be46258a76 0x143e2fd850e8c47 0x15a2313c4150805 0x1312314c1b10366) (w 0x12f429844998932 0x13161e0844e897b 0x15da24ac4950995 0x1254288462b8712)) (q (w 0x18b60d98570892b 0xd421bbc3770bf1 0x144c28445f9814e 0x11b40c584388a13) (w 0x55c0f6462f88e6 0x141e29a85068c63 0x7aa319c2e705b1 0xbb423946358932)))) (q (q (q (w 0x137e29684de8c6f 0x172231cc3bf076d 0x11e426245c988f2 0x18ee1ed8466898b) (w 0x95a31ec1b70b3d 0xc1c180863f84c6 0x190e1ed83f68c83 0x932280c52b0a01)) (q (w 0x84183452b86e6 0xba41264645803a 0x12dc30f84048c8f 0xc7c191824c8c3f) (w 0xa34130824c8c93 0x932325c3a7060a 0x12cc275464d8662 0x13ae0a981a48967))) (q (q (w 0x100a327c28f06a1 0x194620a844d0c4a 0x114c22d81870875 0x14ae1b8852a8ca7) (w 0xf2a32ac17d03c9 0x195e229845701fe 0x9021eac50907a9 0x134232cc243030a)) (q (w 0x612280010922 0x11ac248c18b0879 0x196e0b381a489a3 0x19761d782930755) (w 0x197e123824b0676 0x7fa330c1670401 0x9a41d54663842e 0xbac2364665875a)))))) (q (q (q (q (q (w 0x19a61e484528ccf 0xe061c0824b0705 0xc021c1c4fd0a29 0xbb42044515859a) (w 0x19b616483510cd7 0x115a337c37508e1 0xd5a07fc45301fe 0x7cc055464f8c9e)) (q (w 0x59c208467180d2 0x32415b83ac8ce7 0x11ec2e7844c8ceb 0xe722e7c415089b) (w 0x182c29e46778ba2 0x19ee23d83410cf3 0x55c1a184b30325 0x9e400044b38582))) (q (q (w 0xc94180427384e6 0xd34021827e84f3 0x844118467d86a2 0x101c21c467f8906) (w 0xf6c1e846818306 0x15062a0847a8d07 0xcb412645138a26 0xcac32646858666)) (q (w 0x60c0c581fa8c9b 0xe0e1c184fa8d0f 0xfca27dc1670815 0x1392344c3c30562) (w 0xaac1f94497892e 0x11ec2a184e48d17 0x1a3629e847a8a87 0x14f2347c36d0ced)))) (q (q (q (w 0x11ec299c5330a6a 0x91229ec4610a6b 0xa9c1d344d989b2 0x139627e84e48d23) (w 0x14ce23d853308cd 0x1512349c0c5075d 0x133c25b46958932 0x1a5e1058532896f)) (q (w 0x7e17f801f0601 0x8fa34cc20b03d9 0xa402c469b818e 0x7c12b82fe8053) (w 0x1a7e18482fe8d3b 0xe9a350c3250cad 0x144c28846a3864a 0xe9a289c3f30a23))) (q (q (w 0x113a352c297052a 0xf041db46a78bb6 0x1aae07b81a28d53 0x682356c1cb033d) (w 0x57c20546af80ce 0x143c23046b18856 0x17441cd450f87e6 0x1ad6213846c8d67)) (q (w 0x116c35bc0f50795 0x135e26b82448d73 0x102420881830879 0x1af6192869c8d77) (w 0xd5a278c4fd09e1 0x1a5423d46bf8152 0x1b0618f869c8d2b 0x11b234ac69503d9))))) (q (q (q (q (w 0x19e41a146c386f6 0x1b16052867988f6 0xee2363c251053d 0x740cf46c981b2) (w 0x73c22b46cb8342 0x4e07980128d9b 0x1342030c0610301 0x12142e540f385da)) (q (w 0x134624185c68303 0x33a2e3c4890bc1 0x1284067449f893e 0x128e25180ce8943) (w 0x33a252c4a5019d 0x12c40bd40cf894e 0x129e269824482f7 0x11ea122c4d50489))) (q (q (w 0x13f424e447b8a8a 0x5ee267817a893b 0x1282256c52d0959 0x14bc25344a18a5e) (w 0x128e29284a2894f 0x912252c50b0949 0x13d426b42458a16 0x133e17386808963)) (q (w 0x12ca11bc23705dd 0x9dc36342ef8716 0x134e05286988967 0x118c115c22b0895) (w 0x185c2fd852707ea 0x13562a0868d0b9a 0x102416b806d0815 0x13d6103823089af)))) (q (q (q (w 0x175a27ec2770cf5 0xf6c230425d84ba 0x14962e684c68a17 0xfda288c51107ed) (w 0xb94335452d892a 0x102c17384108a5f 0x172e09483e88a8b 0x19ae36185e188e2)) (q (w 0xb5a107c20f0925 0x14b4119467b80ce 0x1a0629282348a5b 0x11ca34cc2bd0819) (w 0xf6c28846c38432 0x1b1e15e83508a23 0x902367c28d0699 0x8c2368c1390406))) (q (q (w 0x149411846d3899a 0x134c1fe83428a4b 0xf641f943fd88ca 0x1b5620983fe89a7) (w 0xec40c0861b0d05 0xb1c34e461b882a 0xf8c1f085d68daf 0x90c09c83f88db3)) (q (w 0x149c22781a70886 0x110e29384490a1a 0xe9a36dc3db07e5 0x178423646dd8576) (w 0x115a36fc4310bc3 0x82429c46e18826 0xd8c05283fc8dc7 0x8d424a83f887fb))))))) (q (q (q (q (q (q (w 0x13b628d84ec8dcb 0xc1a373c24f060d 0xaac35946e98036 0x18bc17486668d67) (w 0x93c15e82fe8ccf 0xbfc03382da8dd7 0x5dc21246ed860a 0xc12377c449089e)) (q (w 0x10bc20546f180fa 0xa1c142829e8de7 0xbe402d82c48deb 0xa4413f405b85ea) (w 0x1bde1278304858b 0xa16145828507a1 0x272145c4150a15 0x8640ff450b80c2))) (q (q (w 0x1bee0bf816e8df3 0x93237ec20103fe 0x54c0c946ff84a6 0x1c0e26382348e03) (w 0x1c161a9806b05b1 0xd4420680a30bed 0x17de12882f4881b 0x8ba383c2bd05e9)) (q (w 0x107c36c81bd027e 0x1c2623384650842 0x8fc04f805d0141 0x27e1f083f280bb) (w 0x28612482610dd9 0xf8614a824b0c5d 0x1ac385c27f06a5 0x1c3633e82d9000e)))) (q (q (q (w 0xe7a387c167033d 0x69c118471186da 0x17462e8839e8e27 0x78402e47158556) (w 0x1c660e7823c8e2f 0x1b8623281a70dc1 0x6940d1817d02e1 0x1c6e0d3823482fb)) (q (w 0x93238ec2ab073d 0x932190c3290642 0x194a197c337065e 0x1c141a6433785da) (w 0x1c7e10482308e0b 0x1152390c2090465 0x11c2391c4330392 0x5ba392c4330436))) (q (q (w 0x1c9e0fd81ff00d2 0x1ca6124826b0ca5 0x127e24f84ad0211 0x1cae29f851b07fd) (w 0x1cb603f81650349 0x10ea397c1c908ad 0xa3c35147318316 0x34c21d428f851a)) (q (w 0xb042fb47338796 0x10ac39745438a86 0x1cbe16984108bef 0xd3239ac12908e1) (w 0x1ad239bc2970522 0x1cdc190437986f2 0x59c0fe4739859a 0x1b6e15586da8e77))))) (q (q (q (q (w 0xde2383c7070811 0x8f21bcc3210e72 0x82c1fe4739842e 0x1cf607d83ca87fb) (w 0x1cfe12484310cad 0x114a36fc6df0499 0x1054232474184d6 0x1d16124837e8e87)) (q (w 0x1d1e09d813f0925 0xf1e1e380db0771 0x108a3a4c1cf047d 0x5e416f84b10a42) (w 0xb4403f83008e97 0x1d3e21484088e9b 0x1d2e233874b08c1 0x8023a8c17f02d9))) (q (q (w 0x12c4290475382d6 0xfcc1c183a08a43 0x41e08383d68eab 0x172a3abc2e305b5) (w 0x172e238846d052a 0x8d23acc24b07d1 0x131c1d0844f07e2 0x14fc2e685ed0a52)) (q (w 0xb0417b43f18bbe 0xc941b9870485ef 0x10cc22b475b8c9a 0xeb419885f28ebb) (w 0x1d4177475f875e 0x1d86092846e85df 0x1b623b1c2eb0875 0xd0a3b2c421083e)))) (q (q (q (w 0x17f42254767814a 0x1dae08881fe8ed3 0x16123b6c3270609 0x82c233476f837e) (w 0x125624a86428ee3 0x1dce0dd820d0461 0x6e610281b90461 0x8160ff817f0401)) (q (w 0x1dd617582e30811 0xd0233dc2e30cf5 0x7ea3bbc39d09d2 0x1484377477982c6) (w 0x1bbe0b581fc8a43 0x1dee0b1842b0815 0x7ea3bec01b0609 0xd423bfc1ff00d2))) (q (q (w 0xcdc229478186ee 0x194c3998656866f 0x1e0e0c1816e8e67 0x18960c0862507fd) (w 0x1e1612682e906a1 0x48c3c3c17f044d 0x1e2e0cd82008f13 0x223abc7570609)) (q (w 0x60c0b6478d80ca 0x19023c7c4110812 0xb342084791859e 0x10240c184108f27) (w 0x5b42084795859a 0x1bf23cbc2cd0f2a 0x98c3c247998222 0x1e1618383010c9e)))))) (q (q (q (q (q (w 0x12560a084950e41 0xdfa390c27f069d 0x1e6e238846f052e 0x100a3cec3b107fd) (w 0x55c0c8479f82ae 0x9bc13283048f43 0x61411c81e48f47 0x1cc20f2c45701fe)) (q (w 0x6c31f423988d6 0x1bda31fc3070602 0x105422546f78612 0x1e9621384088e63) (w 0x11ca3d3c2e505b1 0x36427547a987ca 0x1eae1ed846289d7 0x10023d6c3b10b5d))) (q (q (w 0x109c27d47af8762 0x18ac19285f48f63 0x1ed612882a28f67 0x1d523dbc2ad07f1) (w 0xd4a3aac48b0556 0x11fc1f947b986e6 0x1a2e245868a8f77 0x18d6104863508f5)) (q (w 0x7fa073c0e7026d 0xb9416d47bd8c0e 0x42c06b47bf8696 0x39403c81a48f83) (w 0x102c2a285e48f87 0x1f1612885968bcb 0xb5a3e3c21d0e4d 0x18dc21c47c985ca)))) (q (q (q (w 0x11bc14b83e88c6f 0x17a62f487cb88e2 0x11b23e6c12107d1 0x3c409b47358e6a) (w 0x18dc21b47cf81ee 0x18de1f2846e886f 0x6923e8c277053d 0x5bc0fe47d381ca)) (q (w 0xdb42d947d58c42 0x10542aa47d786c2 0x19741c247d98ab2 0x109c23747db8756) (w 0x1f7e10a823e8fbb 0x1a623f0c21b03f5 0x9241c246998826 0x1f5c30c4385848e))) (q (q (w 0x1f5e1c286648c33 0xeaa3f1c1df0485 0x7c04147e58612 0x14400447e78602) (w 0x4da3f5c0530fd3 0x52c07087ed80a6 0xadc15c824c81c3 0x17cc1bb837e8fdf)) (q (w 0x1ada1bfc2ed0526 0x115422b87f184de 0xbac12486b88fe7 0x97235cc7f30876) (w 0x4640758175050e 0xfd4231846107e6 0xf041fa417588fe 0x1fd610c823c84bb))))) (q (q (q (q (w 0xdfe237837f08e5 0x11ba3fbc0430155 0x1fd23fcc4330436 0x9dc2ba47fb83be) (w 0x1ffe13b83448ffb 0xb6c376800504ad 0x11fc1ed85129003 0x9c01285d68a27)) (q (w 0x9e22d857a804b 0x1502401c1cf033d 0x157a2ecc3b10bb2 0x8fa402c593062a) (w 0x73c22d4237846e 0xc3c18a8564900f 0x15a418885b68acb 0xc6c2b145698aca))) (q (q (w 0xc6c2ad48098b4a 0x5240e582429017 0x92412582ba901b 0x15a440485a8901f) (w 0x204e0c1819e9023 0x118a40ac50d07e5 0x99434e48178936 0x88411e481985fe)) (q (w 0x1940b8481b828a 0x67a40ec1a3033e 0xfa423b481f8262 0xd1a410c24b06f6) (w 0x208e14f86eb8dd6 0x30c2a482b50e21 0x1f42b947118162 0x77c0ec80d6904b)))) (q (q (q (w 0x20a60f0869a904f 0x20ae17f826508b5 0x7f40ff81110f19 0x15240608576905b) (w 0x20be32483ae8183 0x8e233dc2fd0cf5 0x1ac3df423985da 0x30606085708f7f)) (q (w 0x190a2b2c5651011 0x11f43a1464388fe 0x202623f863a8e87 0x1f4a17bc38b05ed) (w 0xe34259438b8102 0x28613480a08967 0x1d523b9c47d0ee5 0x122c38e47558712))) (q (q (w 0xca6194882a8e3b 0x150a36dc48b0db5 0x123424a4543871a 0x177624285dc892b) (w 0x143a2e7c47d0b9d 0x122c359450f88fe 0x1d6e195875a8fa7 0x110a388c48b0e21)) (q (w 0x11f426a4443890a 0x21c002808889ab 0x2262458688810f 0xa2a344c3890e39) (w 0x1c3cc428b890a 0xe261c487d28e3b 0x1b8a27ec38d09f9 0x120c31a46e38906)))))))) (q (q (q (q (q (q (q (w 0x1e660f387388c6b 0x1f4e2a2843d0815 0x5f2374c0170dd1 0x14055482b81ca) (w 0xec41dc40ab8006 0x71c10f823c9063 0x20d60e3823c9067 0xeea41bc64d0d99)) (q (w 0x95c182483984a2 0x20f600b81a29077 0x13e627c85fb1011 0x152241fc7f30345) (w 0xab4420c5770192 0xf042df48438556 0x92c17286dc908b 0x12ac06e46dd8492))) (q (q (w 0x12ae156855281bb 0x207a2a9c20b0e85 0xf042dd481f82be 0x21260e380d6908f) (w 0x16aa425c0f7028a 0xf5a2d3c5a7082a 0x18c056484d84ee 0x214606f819c909f)) (q (w 0x156a429c07d0341 0x59c2f24825904a 0x5ee037817a8bcb 0x1b6242ac37508e5) (w 0x65c0fd46d98566 0x56c06b4857826e 0x4cc30a80d690b3 0x1ce60a2873890b7)))) (q (q (q (w 0x16c22aac2ad0aa9 0x4b411e485d86c6 0x161242fc2150c2a 0x188c2bc4585882a) (w 0x77c0a4823c90c3 0x2196176873290c7 0x1022433c3c10895 0xb3400f4869859a)) (q (w 0x21b627c868890d7 0x21a21cfc2b5073d 0x54406b486f8826 0x8fc1218217042a) (w 0x15c405880bb0a92 0x54442c4871817a 0x59c0fd4151829e 0x1c3c00e81a090e7))) (q (q (w 0x21640d0487582ce 0x190a00ec01d01c6 0x1d1c26c43838706 0x18c01e800890ef) (w 0x10dc2374879802e 0x133c3df8470886f 0xc1c131864690f7 0xc2400f42638602)) (q (w 0x10dc3ac84388c8f 0x61e0c387598f96 0x116a41ec0191079 0x10ea43ec26b04d2) (w 0x156a21dc16702b6 0xf041dc487f80fa 0x220e28c84009103 0x22163ac8125086d))))) (q (q (q (q (w 0x372388c7110aed 0x18c00440dd8942 0x221e13883568943 0x8f2444c07f0341) (w 0x14d43a1488b83e2 0x1a64232474388fa 0x173427885310686 0x12e444046998bbe)) (q (w 0x21c40ee855a9103 0x85c10a80d7016e 0x21c4240871490e3 0x15f42bb836d0c56) (w 0x1d8c22d48718432 0x3e402e488d88aa 0x3e606382430756 0x223e0ee80c70485))) (q (q (w 0x10020c9c1570325 0x86c0fe4817902e 0x177c26e82a49123 0x224e085877e854b) (w 0x11520aec15d033d 0x8640fd4895884e 0x226610c846e912f 0x151a44dc4870ba1)) (q (w 0x174a2a3c0bb016e 0x87c11f489d890e 0x1e161668784913f 0x2286132826f0b81) (w 0x170613082690b81 0x193c450852f0499 0x1502450c2cd06a2 0x58c37948a388fe)))) (q (q (q (w 0x76c0e48082914b 0x1e7a453c0070006 0x6cc340479f8582 0x22a60a682408d03) (w 0x19418048ab8192 0x53e0a78240915b 0x22be23f82ad0a21 0x83a2edc5db0895)) (q (w 0xabc04f420d841a 0x83e3a38522813f 0xda61b4836509b1 0x108e0bb820f0845) (w 0xf4a291c3fb1039 0xcd422b48b18a12 0x1ede0a087b69167 0xb5a45ac29b076d))) (q (q (w 0xd1245bc4110a8a 0x162a1e7c467079e 0x36409b48b98416 0xad41b685d09177) (w 0x115a45ec62b0b4a 0x22f245fc42b03b2 0x1fbc1d748bd88fe 0xeb419687ee9183)) (q (w 0x109c238432d8756 0x75e0eb869a9187 0x134a462c4990c61 0x121443344d3854e) (w 0x87c11080d6918f 0x232e036816c9193 0xc72466c1e11165 0x1ae218ec4a709ce)))))) (q (q (q (q (q (w 0x1012253c7f30306 0x1dc00444e78762 0x2254137873c919f 0x9bc22b473d8952) (w 0x1c8e39184330796 0x1092468c15f0de5 0xb7e225844f05be 0x10960bf8185033d)) (q (w 0x972397c1690e5d 0x8ae24483c10456 0x19f2469c0df1039 0xae42f948d585ce) (w 0x316062832c91af 0xcb62df835f0b61 0x7f4100811f044d 0x236e1e4845a91b3))) (q (q (w 0x1dbc2ae48dd849a 0x18f42b0455d8c52 0x1d42ad46298c52 0x1dbe21384d68c7b) (w 0x152e2ab81b30a95 0x1c2022c0450589 0x136202fc05f05e2 0x1a52038c36b06ce)) (q (w 0x6cc29242c582a6 0x2b2178c57b0ada 0x22421b3c003000a 0xda21b5c0d710b2) (w 0x140574525841a 0x10c422b40af8006 0x10ee21d84568863 0x7f246fc1570d29)))) (q (q (q (w 0x18e422d48e182c6 0x102c03685e68c73 0x12c02b45e78812 0x2372025c097065e) (w 0xd641aa40578e7e 0xd562158454812f 0x35a15fc2bf0001 0x8643ac48dd823a)) (q (w 0x35410f87ca91c7 0x1f4285885291cb 0x2ee05d85488a17 0x53a473c36d0d11) (w 0x2fc2ad48e9842e 0x23ae15a85d2817f 0x164a05bc0b70ab5 0x7243ae48ed8636))) (q (q (w 0x15ac18d85be8ebb 0x157e476855e91df 0x23b62b583110b55 0x2072478c36d0b7d) (w 0x169c23248f3884a 0x148247ac5ab0b52 0x5c32d452185c2 0xc1c010864091ef)) (q (w 0x1dd435d43078346 0x23ee15585d291f3 0x14a4227836d1089 0x23f61ce88f10a7e) (w 0x1f662ab87d90301 0x16f41b684f90739 0x13e63b087ca873b 0x109c254867b0811))))) (q (q (q (q (w 0x23fe21387f28ec3 0x2352480c3c10d4d 0x11c4239843907ca 0x60e0c1817091ab) (w 0xe242e6845f1029 0x205615583c10bba 0x149c15782b10a41 0x173444e86770bba)) (q (w 0x1ae440e45218782 0x9141f180888d73 0x10840e184bb094a 0x149c0c086a7083e) (w 0x173428683c1013e 0x70e1ed853c8113 0x1f62122c36d0515 0x173429385d3056a))) (q (q (w 0x153c45e85aa87c7 0x10fc1c883e3061e 0x1a3c475855887c7 0x12ee20a85dc894b) (w 0x1ed202fc18d00bd 0xe343e8418d871e 0x14f624687b6871f 0x27a07cc1dd01f1)) (q (w 0x121412e409f88fe 0x153e1bd866a84bb 0xe7a335c2e30db9 0xe341524387870e) (w 0xe7e2468708854b 0x153a36ec38d0ffd 0x9a4394442d885a 0x153e0e3885e84d3)))) (q (q (q (w 0x1442340c4890d01 0x254025451188fe 0xb94125870a8097 0x1d5a16cc61d05b2) (w 0x35a384c6e90036 0x71c44f470b8242 0x107c0e086d88e53 0x113c1fa83f90842)) (q (w 0xc542b546d98892 0x1be409088e28eaf 0x1fda3dbc219086e 0x10441a8834d02d2) (w 0x1a461ac86908fa3 0x7e23ecc1c70fbd 0x9723ffc0a302a6 0xb04362485f8c2e))) (q (q (w 0x16fc2d8885d0b26 0x1a9c2e78844913f 0x85c10a80d6917b 0xeb42e1870491c7) (w 0x1fbc34283ae91d7 0x1a16062837106e6 0x1a9a481c3db04b9 0xeb22b2c5650b8a)) (q (w 0x594004490586ea 0x7ec096819e920f 0xe1c15a83829213 0x16dc2d485bf0aae) (w 0xe0e1d88624856b 0x17342dc850d1205 0x53409c80b107c6 0x23c415a4387847a))))))) (q (q (q (q (q (q (w 0x5341c382b58b6e 0xe1e058823d0272 0x2c42e684f711f9 0x18960e68811034e) (w 0x18942dc85cf0b69 0x173e0e68811034e 0x19da312c0530199 0x173c47ec5b711e2)) (q (w 0x2c41c381cd1022 0x162c187858e870f 0x2b4031819c8b17 0x7ec0fe812d0222) (w 0x1a9c45e8846825b 0x159c20a856a8b9f 0xf0422585a7062a 0xf6c2be48478b9e))) (q (q (w 0x1d5c2d548bd84ba 0x173428688bc8eaf 0x17342938846917b 0x22f409c823d034e) (w 0xe1e1c380c70af6 0x154e2b385530ad5 0x1774311839d0b69 0x5d4225439d9022)) (q (w 0xf6c1b785dd108f 0x16d42e28743082a 0xe7406183e30b72 0x173428685270a62) (w 0x14ca1b7c2030162 0xf6c2df85b711e2 0xe1c101836f0b7e 0xe7643085dc86df)))) (q (q (q (w 0x16aa299c3150ab5 0xe7429985a70f56 0x15ec10185cd0a62 0xdbe1c3836f018e) (w 0xe1e45c820b1009 0x5140a48849047d 0x35a1cec14911c6 0x90412182170396)) (q (w 0xe761b7839d0cb2 0x15da1f1c3e30aed 0xf8c15a45a78176 0xad609c814d0b4e) (w 0x16dc2df88f10c75 0x80c2e685310b9e 0x90c0d381cd1022 0xad61b782b50482))) (q (q (w 0xf8e1b7884b046d 0x23d440283150aa5 0xc241d583590a6a 0x19f229ac2030b9e) (w 0xeac332833b05c6 0x14c440483590cbe 0x16a42df889f0b9a 0xe7415a85350b76)) (q (w 0x7340d382410406 0xad61b783e30486 0x17943e9854f0e1d 0x207c2ff436f82ce) (w 0x207c06b439d856a 0xad40a281490476 0x23f4408890087c7 0x202229ac0b11022))))) (q (q (q (q (w 0xe1c2a9c5130d22 0xf043ab83878612 0x14c42bd863b9202 0x69c0e685350b9a) (w 0xad41f1836f047a 0x14d6347857687c7 0x12c232fc5210b71 0x4f406782870566)) (q (w 0x197c05885348d1f 0x204447e88110162 0x1b6229ac0b107f6 0x152440485130d1e) (w 0x14c4293850d0382 0xf0420f855b0b9a 0xe1c48085dd02ee 0x3242be857b0782))) (q (q (w 0xdbc2e685310a6a 0x7061f18203056a 0xe1e05884a50aed 0x173427b80c70e21) (w 0x16e418785aa894b 0x30c1c384a50a6b 0x23c440440c3818e 0x14c406185b70b7e)) (q (w 0x80c0e080c70b9a 0xe7412140c387c6 0x69c48041c18186 0x204447e88110382) (w 0x16dc0d38564870f 0xf6c1fa81390486 0x2dc2e6850d0b8a 0xe1e1c380c30afa)))) (q (q (q (w 0x199420682e30675 0xd6442e84130756 0xf6c105877108c6 0x69c31d439d8b26) (w 0x30c1ce81c18382 0x1a3425f85cd0a62 0xe761c382b506de 0x14c41ce81c10b7d)) (q (w 0xe1c15a836f0b9a 0x8de11b82428383 0x30e06181c1039a 0x176a0e0c6c9033d) (w 0x16dc2dc84150b8a 0x37c06b42b58b6a 0x6840d1815b070f 0xec440b439d8e72))) (q (q (w 0xfcc2aa83e3882a 0x902206c3db0782 0x4e448144a5819a 0x67c06c8880897f) (w 0x173428684be8acb 0x44402881368b57 0x20403f80df0012 0x1ce4066839d01ae)) (q (w 0x16d611e82150486 0x14340cf81530819 0x3241c385cd0406 0x90c11e82150b6a) (w 0x15f42bd87390b56 0x239c15a440d8186 0x85c12080b109ee 0x12fc0d381cb01ae)))))) (q (q (q (q (q (w 0x1734286840d038e 0x6643be80548b57 0x85c33181fb007a 0x215c2d580c90216) (w 0x143406184bf0482 0x42c10b85cf0612 0x69c0e381cb01ae 0x15ec2be85cd081a)) (q (w 0x1ce41c3436f86de 0x214c03e81a302b6 0xdbe061836f039a 0x155a206c1391179) (w 0x53420685bf115e 0x1b9c1dd440d8272 0x5c406c819b00da 0x15941ddc17f103a))) (q (q (w 0x12fe29f85010782 0x14fc28083bb0381 0x7062de88450762 0xee41e283c30bad) (w 0xa1408288f301b2 0x119c1e9841d0836 0x14c4281850908c6 0x173445183db0762)) (q (w 0x70425f85bb0b26 0x30c1b7823d0406 0x82c2a94105881a 0x164418d82b50383) (w 0xc2429884150ace 0x1734293844b0b9e 0xad431185bc856b 0x149c0e683c10896)))) (q (q (q (w 0x4140d3836f0b9a 0xb8420e85d6856b 0x82c3b88463050a 0xf6c1e283b98786) (w 0x173429881150762 0x144a1ddc8a30a12 0x14241e883bb116a 0x228c1ed83b10a06)) (q (w 0x16ec2df859301ae 0x4140e381cb056a 0xacc0a1410586de 0x128c06784af0962) (w 0x154c184890101d6 0xa1c1128619022a 0x202417083c10a26 0xf6c10184630842))) (q (q (w 0x19ec2a941158452 0x57c0d0840f0c32 0x118c2098869022a 0x4e411e82031012) (w 0xf0406183db04ba 0x173428685310afa 0x15ba08ac10506de 0x18643b8414386de)) (q (w 0x21a418483db0382 0x149c298844b0826 0x30c0a185cd1202 0xf0408a81a7020a) (w 0x21bc42e41158afa 0x14c4105877108c6 0xf6c2c980c30b9a 0xdbc08281150b7e))))) (q (q (q (q (w 0x1f5c2e083ae8187 0x34c46941058646 0x1f4429786ba822b 0x72c08a4143859a) (w 0x221409786148383 0x17742bd42878432 0x86427c84131022 0xacc03c80088567)) (q (w 0x67403186150222 0x2214448823b0a9e 0x8640a4814510b2 0x1cdc23942b38186) (w 0xacc09683750e1a 0x10d40ce80630c66 0x13e442c88910a9e 0x8ec0a28149110a))) (q (q (w 0x22096c0c30432 0xace01e88930c4a 0xacc056837511a9 0x1c2c4498857007a) (w 0x72c21b80d70f6e 0x4b43fa8835039a 0x18fa096c0c30432 0x225c42b819910f6)) (q (w 0x72c21b87b70e16 0x86414387f5106a 0x9043ec88848397 0x30c10c81cb025a) (w 0x42c35680d6825b 0x59c43986f30266 0x4b60618219025a 0x72e16683750fa1)))) (q (q (q (w 0xa1e2ad80b30a91 0x8f409888130f95 0x206c08a80d7043e 0x15ca08ac12d0186) (w 0x24042bd42b38a66 0x69c0e6857b0566 0x104c3834115822a 0x13942bd85dd04a2)) (q (w 0x23ec2bb42b38bbe 0x16a429085a4856b 0xfec058845d0566 0xeee2c5859286df) (w 0x13c2b988430f69 0x12640f58103026e 0xeec2ef847b09ba 0x1ab411e81530406))) (q (q (w 0x206c06b814901be 0x23441b78811039a 0x454159857283d7 0xdbe299857a8567) (w 0x7ac06382b30ae6 0x45609680c3022a 0x35a0f5c1490485 0xace39484e3101a)) (q (w 0xad208ac0c3022a 0xad606182b30162 0xeee12780d90bdd 0x1f40e683050346) (w 0x140418d83090ab6 0x15dc08a82b50a7e 0x101427583bc839b 0xc0418282bd049e))))))))) (q (q (q (q (q (q (q (q (w 0x7360e6857a856b 0x1b721dec81b01ad 0x2941b0868909d2 0xf0425c83b6878b) (w 0x93c1d186ec881b 0x9741ec840d08ee 0x20cc33788210272 0x104c40d80d7043e)) (q (w 0x17742808617034e 0x70429f85411202 0x4b408a81cd0186 0x2942ba440d8af6) (w 0x54c10186950837 0x104c40d840b0f96 0x15bc48085dd034e 0x4b420681cb0af6))) (q (q (w 0x10360e680c3022a 0x1aa223bc12d0add 0x12e405282770dd6 0xf6431744a38aea) (w 0xe9c153880f07e6 0x140430b84a306ea 0x177c29f854109e2 0x73406483c108ee)) (q (w 0x30c08a840d0612 0xab441144778af6 0x15242ba80a504ee 0x15bc2ef84dd09e2) (w 0x103423b81cb0612 0x30c08a812d0192 0x29436e4115839a 0x30c08a82b2825b)))) (q (q (q (w 0x456110814e8187 0xad20a7c1651111 0xf0439841cd8762 0xc6c47785270ace) (w 0x632159c5cf0b9a 0x2fc2b8418d8556 0x168425d859c817f 0x15ac25d8566856b)) (q (w 0x1a1a15ac2b5037e 0x17943e9870f0266 0xaca206c1670816 0xf6c0ba42b5856a) (w 0x111c222831711de 0xacc15a850d0a62 0x5d620680c30b9a 0xace06180bf11f5))) (q (q (w 0xe5437187730e8d 0x14c404f839f09b2 0x8242e68617098e 0x23bc1e085611146) (w 0xc6c18b83190abe 0x5d606181750566 0xace2bc84bb0af9 0xf0420a83db108d)) (q (w 0x97215ac5a10b3a 0x11041ed809f10ee 0x13521cfc319062e 0x1dcc1cf83c107b6) (w 0x10362e6850d098e 0x16f429a807d0399 0x30c1c882b5081a 0x149c28683170612))))) (q (q (q (q (w 0x1a3428c85cd0a62 0xe7a0e6c53f0a02 0x173428681c30842 0xe5418b82b50afa) (w 0x173429885270a1a 0x5d415980c3039a 0x694036817c839b 0xfe415887648567)) (q (w 0x14341e085dd04ba 0x24040de857d0b9a 0xf6c075885e856b 0x168404489011146) (w 0x240411682b48113 0x8b440a8520845b 0xfec045818f0112 0x2260618175039a))) (q (q (w 0x16842cc835f09f9 0x68c3a3871a845b 0x17bc04f80d909b2 0x144a15ac7730782) (w 0x14041e082b50732 0x173429f84c70a1a 0xc141278319062e 0xc3c2b9807d0612)) (q (w 0x1374155838e856b 0x8b415a85b30bbe 0xb34182824f057a 0xc3c2b9807d0602) (w 0x5d40e680890612 0x8741b540898186 0x22443e0417583fe 0x43c1b541cd8402)))) (q (q (q (w 0x241c0fe417582ea 0xe4c1e683f2845b 0xad61e083470686 0xc2418783010ae5) (w 0x16643638404862f 0x1a341ac83610a32 0x167415583b11136 0x444100816702a6)) (q (w 0x168c1b086888687 0x1a243a3807086bf 0x8c40dd88fb0632 0x14e42e684c709ee) (w 0x4440ff82030686 0x46c12e40718186 0x13643a384930a72 0x17740de81bb05c2))) (q (q (w 0xac42e6850d1202 0x46e44e8677055e 0x8d40bc820f05bd 0xfec0d3844b0462) (w 0x17bc06c817d0346 0xc1412781798782 0x131c003845d10fe 0x14fc28085cd0a4e)) (q (w 0xc3c2b9831b0612 0x1c4061857111f6 0x14040bc40718112 0x173429f84c70a4e) (w 0xd84155889a82f3 0x1eb2107c0a90b32 0x1aa406c82b50cb6 0xc1415e824f0bde)))))) (q (q (q (q (q (w 0xc6c412835f0602 0x140408d8309061e 0x14fc27b850d09e2 0x2a410785cd0bbe) (w 0x5e2107c0a30186 0x15cc4128305049e 0x46c184830f0636 0x1174061820f0ae2)) (q (w 0x1c603880070112 0x23ec187872d0b2d 0x240b281cd01be 0x35c0d3885082f3) (w 0x2244101821d0462 0x158c0b2822d119e 0x53c00441cd8012 0x8b41018231034e))) (q (q (w 0x46c187831b039a 0x30c2e684c702f2 0xc141dd82b2829f 0x15cc03f874d062e) (w 0x2447d8309061e 0x53c0bcc53f0a02 0x1662044c0710112 0x46c33b814f86c2)) (q (w 0x1ac03180a7062e 0x22406180710012 0x15c2038c07102f2 0xc412b4089817a) (w 0x1c406180888237 0xb8c41d40718af6 0x139a0bcc2db0492 0x5e432041cd8582)))) (q (q (q (w 0x83e3b5822c82f3 0x1682116c06d0d5d 0x1ac208425d86da 0xec442642af80d2) (w 0xafe16182be856b 0x93439986a506fd 0x140be42c38c56 0xb7c0f981a485bf)) (q (w 0x8412986a30586 0x21ac182834b058e 0x17d404083250602 0x6260c482df8c56) (w 0xb6c18bc2e70d41 0x8412980af0cb6 0x2041928301060a 0x18ac00282df0312))) (q (q (w 0x93414787b8815f 0xc0418282c704a6 0x18ac2fa8081064a 0xe342ba40af815e) (w 0x21d2057c0af0313 0x2ac30e42538bca 0x17d400182cd0ce6 0xc1416386fe8157)) (q (w 0xa3e3158649003e 0x20416fc0051055 0x21ea1a1c0ab0bea 0xa441a9838b03e6) (w 0xa3c125862f0e6e 0x204057862b06ea 0xd7e1a180ab0bea 0x14ec2bc86230f5d))))) (q (q (q (q (w 0x54c0d384c50a4e 0xc24072838b0346 0xdae057857b0102 0x1fbc14380610135) (w 0xdcc12580b10752 0x1b942b840618c56 0x7dc09b81390476 0x192c1d38353054e)) (q (w 0x69c1e080610cba 0x6c00a81a50346 0xdcc1b583050042 0xd7c2bd828f0496) (w 0x2bc31584790686 0x62405585f50102 0x6e0028708802b 0x932010c1110401))) (q (q (w 0x116c35d40618652 0xd44336864906ea 0xb3431588a10c9e 0xdc403081428137) (w 0x10c1a681cb06e6 0x19040cc80090136 0x18ac39784110ce6 0x6242fa82cd002a)) (q (w 0x26e21486a080c3 0x2ae0b482d10821 0x1e42057c0150011 0x54057814380fe) (w 0x1a7a057c1890bea 0x1e74224824f057a 0x13fc29d85290d52 0xec423c85310a6e)))) (q (q (q (w 0x1cdc33341cb8782 0x18ac1ba82fd0c92 0x35409488d4851f 0x19f4163862f07d2) (w 0xf841a1c62b06ea 0x18ac1ba828f074e 0xd7e40380ca851f 0x2a40b888030195)) (q (w 0x1adc13e843306a6 0xd7c13586df0d42 0x1cfc35183ab0fde 0x1c03e828f0f66) (w 0x17d4057862b06ea 0x20cc065417180c2 0x4c400980d700b2 0xdd41d682b301be))) (q (q (w 0xc9c054803d0c56 0xa64352829506a6 0x18bc123827d07ca 0xb1c31583750686) (w 0x2bc00a81710c82 0xc12009c5f500c2 0x4c3d986a30236 0x54315837502e2)) (q (w 0x72c14540138bea 0x4c613e834c8237 0x5c631582fd0c92 0x143428284b90d05) (w 0x72e23c83db07e6 0x14ec145c2bd0f39 0xfcc138850d069a 0x11e41e084150396))))))) (q (q (q (q (q (q (w 0x1cca0e5c57907b6 0x72c2bd82690dae 0x15f431583a7054e 0x2bc2fa8171051f) (w 0xe0a0b8c0610026 0xc24192857b082a 0xa3e15e828f0c56 0x17d400a81710c82)) (q (w 0x1842bc80130afa 0x46e20a811a802b 0x11e4230849b0f39 0x124086804682e3) (w 0x32c453805101ae 0x5c4209883708ae 0xaf43df834900fa 0x20643d183c9075e))) (q (q (w 0x19241ed833704d2 0xdc40578373049a 0xd6408d857b0c56 0x15f40308579002a) (w 0x4e0c485f50026 0x5612582910e09 0xd4a023c2690575 0x17e2024c27d0152)) (q (w 0x1860248009059e 0x199a057c1310cf9 0x4361928649052a 0x1c82098c0130ad9) (w 0xd3a14cc00700c6 0x1f9c0318299051a 0xa662fa80130602 0xfcc076813d0771)))) (q (q (q (w 0x185c28485310c86 0xaf4202851d0a76 0x32406385490532 0x15bc098815708f2) (w 0xe941d883db054e 0xae435042998c56 0x205c2a4857b0826 0x15c4104849507c6)) (q (w 0x18ac23c80b10532 0x15bc09881570bea 0xa661d883db054e 0x1aa40e5829b0c35) (w 0xc24262852709fe 0x18ac193855b036e 0x15e41d881310bea 0xf6414e83d08397))) (q (q (w 0x1aa40e5857d0c5e 0x131429384ff0a0a 0xc7c18485790762 0xe9c193855b036e) (w 0x17d431586a30af6 0x19442be41cb8262 0x6dc1a68667057a 0x15ec2ad85c3052a)) (q (w 0xc94193831f0c92 0x17d431584790612 0x19f214ac1310af2 0x7a414c429b8d9e) (w 0x18bc35283428533 0x1304318429d8c56 0x80c0518630863f 0x91c14682c306a6))))) (q (q (q (q (w 0x1cc0d381928687 0xd0c126803110fa 0x101428f84b70932 0xa642be829d0762) (w 0x15e40ab82950756 0xa6c16382bd0262 0xc60e5862b0bea 0xa6c2bc845d051d)) (q (w 0x272147c1cb0bea 0x35c03d81e3005a 0x1b0c10e805f0196 0x18416186a106a6) (w 0x1fbc123828d0d4a 0x17d40e5810d0756 0x225a016c7250c56 0x17242b886c30f9a))) (q (q (w 0x104c3ce851f099a 0x9ac43e8453034e 0x1c940b7802d049a 0x4341d5829d0162) (w 0xc42b7828f0afa 0xb3c15e85790026 0xa6c16387ef0a92 0xb631581cb0bea)) (q (w 0x6cc2ad80c70ae1 0xc6098862b036e 0x1aea016c02d0311 0xb4166867d0496) (w 0x19c43c9405f8bea 0x17c33e873708e6 0xb341a8834d0086 0x18f42b94043805a)))) (q (q (q (w 0x10e02185f480bf 0xb34030c29b0d45 0x10c01685f50c56 0xf6c0b8402d8312) (w 0xca422b82bd0826 0x18ac1d780310af6 0x15f42bc802d06b2 0xd6408d4031834e)) (q (w 0xb431583750afa 0x55c30f81928087 0x24c0f287d50ade 0xec40b8841308ae) (w 0xaf4167834b00e6 0x194c40c87a307b6 0x4c1d780430af6 0x15f4098857906b2))) (q (q (w 0x19241b8824d0062 0xb4315837506e6 0xca404987e68063 0x4c3c986bb00ca) (w 0xdd4082864904c6 0xb341b88373049a 0x4e018862b005a 0xd64134811b0af5)) (q (w 0x9341ba857d0af2 0x18ac016837106e6 0x170412640318026 0xdc41b980130062) (w 0x6242fa862b005a 0xb643286568027 0xc604984a90709 0x10e12582c90cf9)))))) (q (q (q (q (q (w 0x9203dc2111011 0x96047809100de 0x115c07f86550815 0x23e13082fe80df) (w 0x145a048c28d04fd 0x24e121824103ce 0x16ca04ec6290afd 0x13f42ba41058dba)) (q (w 0x4c615e84fc8237 0x20220b8c5470aed 0xf6c34b41898da2 0x19da0e5c01308fe) (w 0x190a147c0130916 0xb1434c41898312 0xa5610580a50026 0xeba0e5c3590395))) (q (q (w 0xb440b642998572 0xa760ea88528537 0xa6a161c0130b99 0x115c204840b03b2) (w 0x12142df429b8d9a 0x72e0e5857c858b 0x1f8a1a1c0130ba1 0x7740f543498292)) (q (w 0xd7e13b868283d7 0x4b2098c1310d75 0x15d4009868d0c16 0xdfe15c869286d7) (w 0xdae307835906d5 0x1042044c0890aed 0xe0e180878f00ca 0x18221c6c2470e89)))) (q (q (q (w 0x13cc24c81ed02a6 0x66403743958dba 0x1e8c3af80310816 0x114c25485f304d6) (w 0x109c32b4031884e 0x72c1b58031071a 0x15d400986c480df 0xe66242857a86d7)) (q (w 0x7a41c182bd06d6 0xdac1cc80c286d7 0xdae009806f06b2 0xa6a14cc0c90531) (w 0x7a4037836b084e 0xc8c2f9406f8396 0xdae18483888537 0x72c037829b0aed))) (q (q (w 0xe4430886b28537 0x1bc18483590026 0x2941ca429b8536 0x109c174879b0406) (w 0x72c037829b064a 0x1d8441f41cb86b2 0xe242d64395839e 0xc9418483590396)) (q (w 0x1682037c29b00de 0x72e30685bf0912 0xa6e2b880b50ab5 0x72c35d82bd0235) (w 0x1b020e5c52f06b2 0x11fc162438985ca 0xb141c48130858b 0x4c61c0838506b2))))) (q (q (q (q (w 0x20242a882031155 0x17342898531055a 0x16cc2d8847d0782 0xe040e583590262) (w 0x11fc08d41318026 0xd6435e82bd0afa 0x4c61c08131070a 0x1f9a0e5c1630f81)) (q (w 0x72c0fe4381915a 0xd7c2be41cb83fe 0xb94174869c870b 0xe26037856e85d3) (w 0x104425b80730e01 0x13f415e847b04c6 0x15c40d9801306b2 0x1a02131c60f0af6))) (q (q (w 0xe04208439f8026 0xdf413185748703 0x1c52131c56d0262 0x184c04485770026) (w 0x1522131c35904c6 0xd9c00440b98172 0x101c44b81fd0222 0x9021d2c21905a2)) (q (w 0xcf42ff87f50132 0x22943cd83a50d3a 0x98c10c85f305d2 0x1e6204cc1310712) (w 0xcf610c87cb09f2 0xe0619e83a50701 0xe0406380f90c05 0x91c1c68649114a)))) (q (q (q (w 0x4c413183890132 0x98e00986788133 0x1cf2018c3250061 0x122c08d438181ee) (w 0xd6420482bd0aee 0x4c404c8031084e 0xd9c04187a28237 0xe3432b40838be6)) (q (w 0x1c2c37c877f0106 0x114c07f81d903c2 0x226414b83210952 0x109c1c4811b0432) (w 0x21ca041c1310132 0x24020c73b0082 0x59c27d838b01e6 0x20c05580830712))) (q (q (w 0x133438984a88133 0xd043bb84f30612 0x10243cd82bd0406 0xd641c680bd05d2) (w 0x163413b8589084e 0x26401885f10b1e 0xc6009806f0262 0xc2037c67b0341)) (q (w 0x26421387b1072a 0x2002018c1310106 0x20e018869d05d2 0x6941c5807f0011) (w 0x2ae00982f48133 0xd12079c0130741 0x4c1a0411b8026 0xbd6009839a8263)))))))) (q (q (q (q (q (q (q (w 0xbea17cc01305f1 0x4c1a342fb8026 0xd1600985c68683 0xa8a150c0130541) (w 0x4c14f42a38026 0xd1e00984d0853f 0x11ea1b3c0130899 0x4c29f43898026)) (q (w 0xe6e009868c872b 0x15021d0c0130bbd 0x4c02d43a58026 0xea600983fc80b7) (w 0x174a1dcc0130de9 0x4c31a43bb8026 0xf860098766879b 0x17621f1c0130a25))) (q (q (w 0x4c39543e58026 0x1036009874287fb 0x2272210c013115d 0x4c44d44418026) (w 0xf3e00983ce888b 0x14e2223c0130a21 0x4c178444d8026 0x118600988de85e3)) (q (w 0x240223bc0130a41 0x4c0e144798026 0x11ee00988148387 0x30a23ec0130d4d) (w 0x4c03840c38026 0x122600988fa80e3 0x20a009c01307e1 0x139417c40838a56)))) (q (q (q (w 0x17e02f856c87e3 0x1c9a037c06f081d 0x103e3fa821903b2 0x1fec20781d90f81) (w 0x11fc2be440f8fea 0x6e00b801a8937 0x115a251c3750141 0x4da257c1c91026)) (q (w 0x12ee08880a90f16 0xf2a25fc3591011 0x17b417a44c18f46 0xbd6243830f0742) (w 0xe6a262c3330531 0x19c30e44d18bf6 0x80c25f44d5814e 0x6840728906897f))) (q (q (w 0x10542d044e98346 0x1e2406880e689d7 0xde425440e78f0e 0xb0413143798ec2) (w 0xc7e18f879e84c7 0x76e0f181db01ad 0x15c20f1c21d03fd 0x13c436e448d891a)) (q (w 0x2762ae809c89e7 0x114a27cc3750e19 0x200416a44fb9032 0x13fe161870285ab) (w 0xe52282c2c105f5 0xe92288c4010a36 0xd8c14a45138c2e 0x145e27282fa852b))))) (q (q (q (q (w 0x1ea2290c4d108c5 0x1b4c1c44533843a 0xf561ea83a48a6f 0x15d229cc2c3098d) (w 0xf162b78577078a 0xe921aac1d906a9 0x11fc290453b8a12 0x104c3e5452187b6)) (q (w 0x1b40b7453f8406 0xdfe199837e8a83 0x3ca2a3c0c50be6 0x199412640f38556) (w 0x10e06486750086 0x1f2a126c86301ad 0x8aa2a7c0d50866 0x11ba115c41307b2))) (q (q (w 0xe82237c21b0d0e 0x9dc1ea455189ba 0xd2c03582d687ab 0x9dc1a042d785ca) (w 0xb962ba85790582 0x23722a9c5510965 0x3de120823f01ee 0x1206240836d0685)) (q (w 0xfc612883f10741 0x155e1a687f706a1 0x157635183250105 0x4443e7803d0401) (w 0x140418486388abf 0x9441d8839507e2 0x1596246839a8ac7 0x15c21ebc53b07ad)))) (q (q (q (w 0xe8229dc48d09fe 0x22cc042456788fe 0x1d542bb457f864a 0x15fc3f480c107b6) (w 0x332060c309002e 0x203404a857f0fd2 0x5c1df87630182 0x30644680f50346)) (q (w 0x14440783a710e1 0x8f401687330f1a 0x59c07d83c90fea 0xb64038199002e) (w 0xb4066c73901ad 0x332016c19902b6 0x15f2066c19902b6 0x3340a487f50182))) (q (q (w 0x56c0b28167005a 0x1e1c107402d8332 0x344016803d002e 0x924137843a802f) (w 0x56c0b3888d0796 0x5e00b81990183 0x15da066c3b10a21 0x158c2b940f58916)) (q (w 0x90a21dc48d0af2 0x2fc2bb415182a2 0x2c40b88151017f 0x5c636d857c82a3) (w 0x144603981670875 0x158e2ff888b026d 0x241c0ad8199107a 0x944282458b8336)))))) (q (q (q (q (q (w 0x204039843a8a0b 0x6640b389070b16 0x14ce1be85328877 0xcbe190832f0109) (w 0xddc23582fd0cd1 0x5c1a986bf02ea 0x2a4001820f007e 0x8e402440178876)) (q (w 0x3ec22d8455065e 0x5c25d812301ae 0x5940b380a9041e 0x66421d800302b6) (w 0x12342448576802f 0x5d607d845b0612 0x6642b1812301ae 0x10ec088813702b6))) (q (q (w 0xdac2bb42398336 0xd643df838d0d3a 0x35c060812508e6 0x4dc11c882d02ea) (w 0xc0cd815b0ac6 0x5c21d81110332 0xd841a140c182ce 0x15dc2ba82ab02eb)) (q (w 0x5c060802d091a 0xc042819902a2 0xb6a060c1650876 0x115c22d881905ce) (w 0x59c00b80c1064a 0x10ec00180850332 0xb42b1401782ca 0xb60cc819b02b6)))) (q (q (q (w 0x5c03e81990a21 0x43c0954017805a 0x2161958430805b 0x12aa060c57f08ad) (w 0x220c2b2410f8556 0xe52095c5790972 0xe0440e41518a52 0xab4151419981de)) (q (w 0x3c431080d68473 0x10ac03785f681e3 0x90a037c1c902be 0xb9e06482a3829a) (w 0xbe6188807505f1 0x2392195c1cf1035 0x1fc4401432f8866 0xd560af88bf06aa))) (q (q (w 0x71e0e38425047d 0x5c0cf80df10b5 0xdae0e78739073a 0x23da1bbc0170345) (w 0x47c07840198032 0x19c33940f18cc2 0x694078873a823f 0xabc078c1670342)) (q (w 0x7342cc411f823e 0x16721c0c5970b3a 0x1f1a066c48d019a 0x1f341f4838d81aa) (w 0xdde1bb819e873b 0x10ae12482c70f01 0x1e407181d10339 0x38c0e9837683a3))))) (q (q (q (q (w 0xbac08688ea81c7 0x15c2086c3ab120a 0x92c21640b98172 0x50e002814285d7) (w 0x3ca216c4830e3d 0x121c03840f38916 0x5614b80148863 0x26a14bc00709a9)) (q (w 0x924174409b8492 0xe761ce83e685d3 0x11ea0e1c47f0385 0x123c00943e78916) (w 0x9605980248027 0x2ce114848d0465 0x11e2114c43f0861 0x7243914233890a))) (q (q (w 0x10ee24584888863 0x15b2010c0a90041 0xe6406144558c5a 0x15ec12885ee8187) (w 0xb0431344798ae6 0x30a23dc5750af6 0x10c406b432b8656 0x30c0e781988907)) (q (w 0x1fcc0e3419981a6 0xdac06141c78316 0x20f4089813686d7 0x19421380c10006) (w 0x73c40181a3103a 0x30c38c82211066 0x88406b80c181be 0x120c0cc80c0890b)))) (q (q (q (w 0x15f419585770186 0x62e0c587f28183 0x30623f848b0181 0xcac07788591211) (w 0xddc2be87f50432 0x30c0e7847f0182 0x9bc1bc83388183 0x22543ba81a3012a)) (q (w 0x35c0e080df0952 0x25606181cf1036 0x35a069c0d30861 0x73c1218123038e) (w 0x70640680c30e92 0xc2406083f10ae5 0x15d20e3c0c3064a 0x101c2ab857d052a))) (q (q (w 0x68c25387f302d2 0xe8c0e380730342 0x70406180c1039e 0x3ec1128718838f) (w 0xf2c1aa80d181a2 0x116c407826b0e66 0x30a07dc0c3039e 0x134423240d181a2)) (q (w 0x8f2112c2030afa 0x34406b8225028a 0x1b3420980c106aa 0xd6406181cf08b6) (w 0x70406480fb074e 0x140c41c40d1838e 0x1ae425783a501b2 0x73c22d83bf0182))))))) (q (q (q (q (q (q (w 0x3460e380d10186 0x1a8c1ac83db0a1d 0xefc42185730afa 0x3ec06881cf08b6) (w 0x3240e386cd0826 0xdac2b780c30382 0x20cc3fa848481a3 0x30c06881cf0e32)) (q (w 0x66421883bc81f7 0xef20ccc0c3039e 0xddc3f980ef0866 0x73c07d81998332) (w 0x252068c0c301a2 0x73c12188330fea 0x73c0cc80d10186 0x120447640958186))) (q (q (w 0x3442bb40fb8776 0x666240857c81a3 0x25606882ab012a 0x73c04a80b1046d) (w 0x5ac20840958186 0x3bc35540c385a2 0x14003805481a3 0x1ad409480d6800f)) (q (w 0x17143b440559186 0x15ea077c6110b6e 0x219c2bd416b88aa 0x1ad20a8c1510383) (w 0x1522094c8c30252 0x73e2b881c78282 0x89610382110b29 0xd5a055c2510155)))) (q (q (q (w 0xbea11bc3530f4e 0x15ea137c195092e 0x214c17dc55b037e 0x1284180432b834e) (w 0x86414d4339803e 0xdae454829a86ab 0x15d21bcc0b70aed 0x20241ac83630086)) (q (w 0xe6c31185fb0af2 0x77c162857d0a42 0x85410b82e701ae 0xc541f840438406) (w 0xa6a10bc57300be 0xdac1aa83790086 0x238c12040438162 0x20221aac14d03d6))) (q (q (w 0x3141ac836b89a2 0xef62a3857d0422 0xd540448571091a 0x156a021c0b10086) (w 0x71c2264217842e 0x156c0db815086ab 0x17cc31182c50af6 0x1a6a0a8c56d0af2)) (q (w 0x8442258571034e 0xb0c20685270406 0x10321e5c5790782 0x542218c5710422) (w 0x15ec2be83590796 0x15e42f98623058a 0x54404a843082a3 0x17cc2be83590af6))))) (q (q (q (q (w 0x75445941518af2 0xf2e18480aa858b 0x7321b5c47f06d5 0x1a842b982630ffe) (w 0x70c1e984130206 0xdac10183db0972 0x141c28c83a90ade 0xe6c27885310932)) (q (w 0x11fc2b382c30712 0x15f4295857506b2 0x5460a885790be6 0x15f41ac84130385) (w 0xc426b42638be6 0x54429582630a5e 0x10c62a3829a84c7 0x10ce1cc82170af5))) (q (q (w 0xa6c04a82e7104e 0xdec3f7882f0a8e 0x138c21842e786fa 0x87c0eb42e785ce) (w 0x7ae27181eb01ae 0x87e17382870172 0xb9e091812508e5 0x182c1cd81450919)) (q (w 0xb9c1ac82770262 0xb9c1ba85750582 0x2941c685908863 0xe9408d848d0182) (w 0x51c2aa40c189de 0x9dc06084db0966 0xdd42d78359023a 0x48c09287dd05ce)))) (q (q (q (w 0x1bb42b940c18862 0x17cc13280c10237 0x48c09287dd06f6 0x15e2060c2e706ea) (w 0x10c609181250fba 0x116c0d38539045d 0x15c410380c10272 0x15d2117c145091a)) (q (w 0x13f2232c2e706ea 0x11941608095091a 0xe32232c2e706b2 0x48c09287dd023a) (w 0x10c411784650ade 0x8ec29d411d8ae6 0x9840d383af0162 0x474376845b0be6))) (q (q (w 0x49409c87dd0182 0xb9c1ba837b0246 0x47613b82a08183 0x944117c3b10d51) (w 0x9861ed87ba8477 0x732150c42701fd 0x15e42ba82e509da 0x10c615080d685cf)) (q (w 0x11962ba85050af1 0xd5624683550ae1 0x54c20980950255 0x874239812103f6) (w 0x304016447f8e6a 0x874299803b0c9a 0x224c08581ff015a 0xdd410e80d5086e)))))) (q (q (q (q (q (w 0x1dfc056402d88fe 0x8ec2d1403b83fe 0x140436e85af0b62 0x1fcc2b283950c16) (w 0x4dc42b819b060e 0x28c0fd8359091a 0xb6c01d81ff007a 0x494090837b0efe)) (q (w 0x11fc1ba802d08d2 0x2b2016c095043a 0x47c090847306ea 0xb443980410e76) (w 0x13841f0402d843a 0x1f7a01dc2c105ee 0xa241e8403d83b2 0x61406b40418506))) (q (q (w 0x2b646184a90542 0x88a060c5e708ad 0x234409488c30f62 0x61618783ba8243) (w 0x15cc2bd830f08ed 0x5bc1fd85770c22 0x88e16686e88337 0x2b2141c37f0a55)) (q (w 0x85447040ad8252 0x85610a87788253 0x15f203dc36d00f5 0x188c0e0428988f6) (w 0x7360e685748543 0x22dc035806701e1 0x7a078c1670ce6 0xf8c2be42f791f2)))) (q (q (q (w 0xa9c351810e86f7 0x23e047869c87c3 0x10de1d586750c99 0xe3207cc33501f1) (w 0x5d222bc10b005a 0x40c09b40bd817a 0x14840bb853682eb 0x7fa0bbc747041a)) (q (w 0x9c40818353097e 0x8361ed868307a6 0x103219ec0950679 0x105429044698416) (w 0x11ee2a8838e882b 0x14da23fc5c10a55 0x12062b0848d013a 0x10b610486e10859))) (q (q (w 0xc21afc3b106bd 0x11fc018448386ea 0x11c25182ba88ff 0x109c06040478526) (w 0xd743004293812a 0x1e4c2bc435b86b6 0x61e0c387ca86bb 0x109c2f580950865)) (q (w 0x10ce10c823d0f96 0x121646182d70f49 0x12140f380c70335 0x42c449866303f6) (w 0x117404a88a50866 0x86412080b1047a 0x35c21787ca8337 0x8640cd8149028a))))) (q (q (q (q (w 0x79e10c87ca8337 0x10ce2bd84410aed 0x35c0f3812f0d0d 0x103c0c341e78292) (w 0x86404a81e7047a 0x42c1c641e78336 0x66e04a819b03ce 0xc9439384830159)) (q (w 0x25410c819b0a9e 0x1f741d1870b0526 0xd420f3c1df1186 0x1e842b7440f86ea) (w 0x104620885788883 0x10da096c12d0ae9 0x120e064875f11ae 0x1232217c42f11c9))) (q (q (w 0x11ac0f244859192 0x79624680950746 0x79a02bc32100ad 0x766246839903b2) (w 0x79e32684510c6d 0x106c17382650235 0x55c33784530cae 0x7642bc84570ade)) (q (w 0x79c39f80950ada 0x206c07a839909c6 0x5d41e9411b891a 0xedc11c83eb009e) (w 0x1cc02f8305049e 0x1424220819301b2 0x147425b84db0a06 0x46c20984010a3e)))) (q (q (q (w 0x51441483b103ce 0xe444208399034e 0x15e422b856f02ae 0x138c2b6881b03b2) (w 0x13e246809501ea 0xe64431854f01ad 0x1212027c04f091a 0x46e246804f0292)) (q (w 0x76624688c9009d 0x80c20d831f0ae9 0x94414f41e7809e 0x18c426184db1086) (w 0x8e6246804f0406 0x1c15e88bb04dd 0x28c16c864f04a2 0x9c413e81130472))) (q (q (w 0x15cc02f87050e1a 0x32410c8221012a 0x1f8c02780f903ca 0x7640ef80850236) (w 0x1e2bc8157091a 0xd4c28f80a31189 0x15c15e828d0806 0x80c00380610d46)) (q (w 0x13c07c81e503be 0x123408d81d90fc6 0x109c2bc81570826 0x23c43e82d4800f) (w 0x79c2b983250d46 0x104c2138579000e 0x1f8c02780f903ca 0x7640ef80850236)))))))))) (q (q (q (q (w 0x1ff411c4007891a 0x17842bc80150836 0x15cc02781e508da 0x1f8c00380ff064a) (w 0x12340ec80f90236 0x18240368750800f 0x86404a80070f4a 0x3d41cc848d009e)) (q (w 0x15bc24680950ada 0x126c246804f0432 0x13f422f83fc800f 0x9dc1d2850907a2) (w 0x1d4c2bc4015800e 0x15e20a85a0809f 0x1862b881c70a75 0x2c4342408582d6))) (q (q (w 0x15c207ac29b0172 0x22405c829b077a 0x98c06240f9800e 0x44e00383a081ff) (w 0x46e003851307f1 0x15e20e3c80b0af5 0x57c2bc41d9859a 0x58e0b1857882bf)) (q (w 0x15e20f2c40b0af1 0xfec21c41e78812 0x8e62f185788443 0x5ba11ac0070469) (w 0xfec16d416f87f6 0x9de213857884df 0x112213ec007089d 0x1c22542cd800e)))) (q (q (q (w 0xb26164857885b7 0x15e2169c2d30af1 0x101c2bc42d185a2 0xc7e00383f685cf) (w 0x119a190c00707e5 0x1c1fa4391800e 0xe8600384628733 0x15e20b3c1670af1)) (q (w 0x5a42bc43a38852 0x8c6003823082d3 0x15e21dec3fb0ca5 0x1aec2bc43d18ce6) (w 0xbae175857887a7 0x1bb21f5c3fb0c5d 0x1c16143f387f6 0xd9e00383668587))) (w 0xe521c4c0070711 0x1c1cd4395800e 0xe9600383a48737 0x1fac52f0af1))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099395317538511470598),(3,129),(9,4464548963384440586272),(10,563013181917323346),(11,1121499123834839191),(12,1094477526070321287),(13,1089990971020664967),(14,6899911046515666509959),(15,118761685926023),(16,120409074057355),(18,5679292591859628314865799193083921),(19,127557845844088),(20,62870636635062723996123271),(22,1139534413333717165),(24,133605495619799),(29,34760011924706101771591702),(30,1121502422638174368),(32,199018181959757),(33,12550545441),(34,15906463915),(35,75264561508573768171790480),(36,990912328303599755),(37,616559730283776518244101374091),(39,842266599142613106),(42,9335174031209676570792),(43,9298023770806240673852),(45,846853145309220565352855535686),(46,66801121396443998319747208),(47,117659959230487),(48,105562780401696),(55,1121529912509259957),(56,1116993321895460961),(61,208915598680129),(65,1013431426690506952),(66,1116998272919142432),(67,117659959230615),(68,15033958433),(71,118761685926097),(72,14027415690),(73,623996740321928747607938826392),(74,1581239),(75,986403780672307293),(76,968374537145335946),(77,1121529912979284181),(78,1116998272919207993),(79,1657393389329195085),(80,1089990971021205705),(85,188022394642514),(86,1139547611231650008),(87,120960977617035),(89,1441187618913386528),(91,10201341985),(92,12886081569),(93,9664471073),(94,576514084724932673),(95,123158188458017),(96,9187577560621594919094),(97,133605092712595),(98,123709823328401),(102,1089976670725079090),(103,222104838832168),(104,100617193595030),(105,139104932520117),(110,1992482571333195325446),(112,93469830946951),(113,1121499123834757255),(115,623979815212862174161636802694),(119,113648177637747584222003296),(120,1094494570581287095),(121,193520556769312),(122,123709756538913),(123,869298094256513184),(124,1572897),(125,76170222526802704309288992),(127,123708481151121),(130,12766281925968196763674),(131,1630356946144419851),(134,76473598085216232627986592),(135,15033565265),(137,428),(138,1139516820207960209),(141,6979977264),(142,183624549400590),(143,133603213631635),(144,9335174031209676669111),(148,1094480824873951386),(149,133053792813106),(150,190230142091323),(152,1558296054712647754),(161,120410953146515),(167,981890278393356352),(168,133056008265928),(174,828762948898177171),(175,100617462112370),(177,102816485367922),(179,102816619585650),(180,100617327632498),(181,136352328237113),(183,819754100241612915),(184,202327051796577),(186,96768164479019),(187,123617387985064393596796960),(188,8929206034601757261958),(189,130870499888155476302905369),(190,8929061901822569136274),(192,206716307144792),(193,1103514962096447634),(194,4722911471756710117408),(195,9335169527058145943724),(196,114861530536310719229165648),(197,1121500223413592231),(198,183624952111118),(201,11437499272096421175318),(204,138544975314976),(205,139102583791803),(220,96718788228419618550841369),(224,1693489807924035640),(225,8389558364),(226,36269877760486248263516184),(227,136349643186265),(229,1094478076094775450),(230,1666451716612743218),(231,12886081585),(232,824256599686324359),(235,1013416031648391321),(236,120410953375858),(237,136901614207129),(241,1139513521673158810),(242,16376021106),(243,16376283250),(245,1139534413736181913),(258,102816485294234),(262,114861309292490270379581538),(263,846779546565034118),(266,1094480824873951402),(267,963870386017009785),(271,1139534415615229985),(272,1117027411990839411),(273,1094495120403849351),(274,138550947881021),(276,100614307520609),(277,113652604950925601606737981),(278,116010826260627),(279,196820702486598),(280,1441187618913452064),(281,8120893496),(282,1441187618644951072),(283,8929210537655118545042),(284,842271545871089778),(285,196820702486615),(290,1711436585998639201),(294,1121502422705275052),(297,9298276039460415529095),(302,1135012665723953216),(304,202318528970832),(305,15101305032),(308,1135044011537080521),(311,981901281160478835),(313,3357685765020355543046),(315,139104933027954),(316,1121520016703504534),(318,1693419987324829752),(321,1013431426891325585),(322,199018182058061),(323,10201727009),(324,111834936590378910347878450),(325,203423812059251),(327,53332488683552),(329,9335174031209408241850),(330,1094445086584561723),(331,120409073836179),(332,1013428676904624273),(333,12886147105),(334,1121514516997619865),(335,183623811153990),(336,13873086586883712901176),(337,106115221422225),(338,576510785049116686),(343,16308723859),(345,8929174493463661822102),(346,199019322892330),(351,34759827421229969580310534),(353,413),(354,1121530462734835865),(356,120410819158130),(358,1693419988130267224),(360,118211661160562),(361,120410684416114),(362,8929206035155674357960),(363,121510397894811),(364,8929210537651897254026),(365,1693419988130267192),(367,1089973376687194247),(370,1558378526607597594),(371,134704335839346),(372,14832820437),(373,139103322153074),(375,2332704912893443004169322554933273),(376,9150404786065225777184),(378,544988887400505424),(379,9298276039462294798471),(380,12618009843414642122777),(381,136349642924089),(387,968389380955103382),(395,9187491976835310969032),(398,36271058496239748084465688),(399,202317387923504),(400,202317388120144),(404,1121514518809747640),(405,9150553435097082110009),(406,9298276025712023183453),(407,139104932602037),(411,9298280542513307295960),(412,972895731106144394),(414,9335169528157993132184),(416,1558295504352788506),(417,576514084792041504),(418,124523823969265791388745760),(419,68723839205408),(420,136902151053472),(426,105562780434464),(429,1747449987975569480),(430,120410953105522),(431,199019994177627),(435,66528238829624),(436,1837537373954220104),(437,8389361724),(439,136349643120727),(443,1121499123901980838),(444,15033630753),(445,16912285776),(447,123708548259985),(448,111834567520387253479669810),(449,8966090515553948483766),(450,199028516864091),(451,100617394946215),(452,432),(453,118209782366343),(454,9335142475223409205418),(455,183624549400646),(456,1711436585126035516),(458,420),(460,202317388120112),(461,416),(462,1090001415643291830),(463,544971292731113504),(464,1711436585663037500),(465,136905641074802),(466,424),(468,940939013525417482116043333691),(476,183624683593798),(477,576514084523606048),(478,9298280537014675341427),(482,123159933567008),(483,1612355193629237289),(485,188031051685970),(486,562985691509047338),(487,7708172342585058572317944185184282),(488,115461271773298),(489,1135043459768008818),(490,70375992680490),(491,70375321452586),(496,1121517267923894353),(497,8389460048),(498,70376462270502),(499,68727597703256),(501,9335169523761758765171),(504,70374650470422),(505,8043753311868605218931),(506,14832803954),(518,563016481593065532),(519,1139534415481421978),(520,14094319730),(522,68727597850684),(528,8389001233),(529,36272091640008664647409713),(530,103916131229862),(533,1139531116678127770),(534,63144820787416098778774548763889852448),(535,139104529948853),(536,9335174031209408135340),(537,1117015858796429344),(539,9187491979582747443345),(541,6510280736),(545,124526480584161724694462544),(546,544988887400448032),(547,8389263408),(550,576496490458251296),(554,105565331071033),(555,1139543761732722861),(560,4722884429816101527578),(562,1540364128098115606),(564,563016481593065531),(567,1139540460647653546),(571,38690201565196647144292384),(572,196829226123302),(573,70374851739718),(574,576527279736946744),(575,1094498419341975761),(576,74960485185570012391538712),(577,1139547610023469201),(584,1135043461982617789),(585,224853617901608),(586,4612046342135665131537),(588,3547451),(590,3514649),(591,2140056523923073073162),(594,8265010643115867046032),(595,9298280542510085726375),(596,1139547611231617208),(598,3186987),(600,222656742391880),(602,3449175),(603,3547447),(606,3121467),(608,128107534418070),(610,1013420430030217361),(614,3547457),(615,136355885244595),(617,1657454969027035240),(620,224306009833544),(621,3481935),(622,3514703),(623,3187027),(626,3514711),(627,203417369329714),(628,842274297670189194),(629,9298023770806375309376),(632,3514715),(633,235851418918938),(634,11806492703664504242208),(636,76473487328187297767784652),(637,1121530462131118290),(639,576496490189815840),(640,3449191),(641,3481959),(643,3416427),(644,3481963),(645,65289927314005958895804552),(650,1094495120471548054),(651,1932092074401251350),(652,3416435),(653,3449203),(656,8389558332),(657,6863017558368784269427),(658,37782510950181813489213480),(660,3449209),(661,123709890977992),(662,38689611084711763198214176),(666,9298167937122211668057),(667,576496490458316832),(670,202317119365137),(671,139099764596797),(672,1089987120515678387),(673,576523980329648215),(674,16309199026),(675,139103321661585),(677,9150404794861318774800),(679,139104932561077),(681,70374851797072),(686,1121520016703488200),(687,842274847090614411),(690,3408064),(692,1117015863091470423),(706,9150404784419448447030),(723,15033565217),(741,139104597278929),(746,9664471121),(747,3099395317540793450536),(752,139104597278924),(756,139104597016747),(758,3514721),(759,196820702117926),(761,139103322218696),(765,3416445),(766,9150593972441799458873),(767,12953485489),(768,213310893555784),(770,1139516821147631770),(771,102815814008966),(772,139104933011634),(773,3416411),(779,3481969),(780,138553499271261),(782,120410617364618),(785,138555109056627),(800,118211594076294),(802,118211594215559),(803,118211593953369),(804,123709622509772),(806,136904298930380),(807,120410617782426),(811,136905573990600),(812,106115020226720),(814,123709555318944),(816,1094477526070542490),(817,869297544030929050),(818,123709823721632),(819,9335169527061367455961),(821,123709354041488),(823,1139544861244612796),(824,103915862581386),(826,1013430876196315281),(830,120960977617100),(831,1441220604597829664),(833,199019994038346),(836,193520556802080),(837,202317388120161),(846,118761685926088),(849,1121520017039089872),(850,130307229155533),(852,196820702347334),(856,136905506611381),(865,1139540462862344379),(869,101167352135815),(874,1666466560019808338),(887,1094478076094660755),(888,972895730301067417),(891,118207567044679),(892,1139516821147566234),(893,1089975025887764626),(894,8929066404872709161106),(902,8929215044004330766540),(903,1094477526137757862),(907,75263786704774878870053000),(910,1089973926375932043),(914,1139547609687875765),(915,8929070911221921120426),(919,133605361115283),(923,130306826453197),(924,106115422945453),(925,1094478076094898330),(926,1139547611231355057),(927,139104932790485),(928,1121530462131069129),(931,224854490382385),(933,63140926257734053179022696360545189960),(935,136905506857170),(940,9335169527058145902764),(941,9187568543526937108682),(942,1139547609419407541),(946,4612231018311045414952),(950,1013428126947156118),(951,9335174031209542631636),(952,14020102025498287898683),(957,136905506644149),(959,103366643761299),(961,1103514961828012178),(962,1094495120403939478),(964,1135012671898673329),(966,98416425255046),(970,133605361377461),(971,8966104026351219949714),(978,139104933011666),(984,1139547611231379639),(990,846779544618811526),(993,100617260572807),(994,117660629655616),(996,995415378779332754),(997,139104597016748),(1005,9298172442927037055136),(1008,1139513522210095274),(1009,1121502421899878560),(1010,123709823385689),(1013,9799082127),(1014,792727004046827655),(1015,123709286916241),(1017,136905573728423),(1018,1139516821147680944),(1020,1139547610761617589),(1022,1785931),(1032,1117015867252736089),(1043,136902151184556),(1047,1013428127618662560),(1048,196820299743270),(1054,101167351849095),(1057,12953329745),(1063,119857170538634),(1065,968375087236792473),(1066,1139540463198101692),(1068,842273747646120104),(1073,136902151209129),(1076,134156727836887),(1077,1094495120471548039),(1078,563003285909766176),(1080,123158255870139),(1081,1094478076094898346),(1084,10403111055),(1086,136903225057464),(1087,118209782145048),(1090,9335169527058145902769),(1091,120410617364555),(1095,1013416030842986649),(1096,1139513522210095258),(1097,103366643785875),(1099,1139516821147631786),(1112,233653469462570),(1120,1013428677642551441),(1121,1139547611231649980),(1123,206716307144760),(1125,950361788171845811),(1126,1121530462734917785),(1128,139104529866933),(1132,9298023807094487400602),(1133,1121515067961442473),(1140,869297544030847121),(1144,1135043453593067613),(1146,7707939646129764596837884078243900),(1151,1139547611231355047),(1154,1139534415481405600),(1155,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441339,get4 s2441339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea21fbc5450af1 0x1c3a543a9800e 0xff61fd870c87f3 0x282134c3fb04d1) (w 0x1c2a140a187f6 0x101e1fd86668807 0x6e2204c3fb0eb5 0x1e5c2bc41b9800e)) (q (w 0x106e3ca85788817 0x15e20bec3fb02f9 0x1c1dd44278f62 0x10a63bd85788777) (w 0xcda21cc3fb0e39 0x1c1f2433787f6 0x1106377857887cb 0x15e2224c6090af1))) (q (q (w 0x21a42bc444b90d6 0xd0e0038342889f 0x15e2228c8730af1 0xfec3ac44638e1e) (w 0x11ae1fd888488cf 0xa92242c7850af1 0x1c1e742a5800e 0x1136003844c879f)) (q (w 0x15e2243c8c30af1 0x1cf42bc44898952 0x123646885788917 0x129a247c6b10af1) (w 0x1c178449787f6 0xfec00388f485e3 0x118600384608937 0x15e223bc00708ed)))) (q (q (q (w 0x1c23e44a191fe 0x128e003877088fb 0x1c204dc09b0af1 0x1cbc2bc4071800e) (w 0x6e1fd801a894f 0x5e2159c3fb0565 0x94c2bc417987f6 0xabe157857884a7)) (q (w 0x15e2018c0310af1 0x72c2bc43838706 0x12a61fd86fa8397 0xa562bc80070529) (w 0xb62255c6610af1 0xfec27c42d987f6 0x12ce1fd8726895f 0xb5225cc00709fd))) (q (q (w 0x1dbc2bc42d587f6 0x12fe3d285788977 0x13d2261c3fb0f05 0x1c1f844d1800e) (w 0xf5e00383d687e3 0xf5226ac73b0af1 0xfec17243d5800e 0x135e003855285cb)) (q (w 0xe021cec3fb0739 0xfec066438187f6 0x3ee00380fa819b 0x432270c3fb0df9) (w 0xfec095410d87f6 0x47e08f85788257 0x15e200cc0190af1 0xfec1c6406f80de))))) (q (q (q (q (w 0x138e3a78578871b 0x15e211bc3fb046d 0x1542bc44318862 0x13b6003853680ab) (w 0x14b210bc007042d 0x1c0e044ef800e 0x5461fd81508383 0x1192061c0c30af1)) (q (w 0x1c269446587f6 0x4a6094857889a7 0xb7a10ac2150af1 0x1c15042df87f6) (w 0x2b605685788543 0x60a27ac5150af1 0xfec2a0418387f6 0x306060857889f3))) (q (q (w 0x15e217bc2f70af1 0x3c42bc41218242 0x88e111857881e3 0x2f222bc3fb08ad) (w 0x1c0bb40bd800e 0x616003818482ef 0x10b223dc00708f5 0x11fc2bc4007800e)) (q (w 0x11e1fd8046885b 0x61a149c2930af1 0x10bc2bc418787f6 0x10be2a5854c87f7) (w 0x9ba141c2830189 0xad42cc447f8cd6 0x110622087bc89fb 0x13ce1b184f30225)))) (q (q (q (w 0x13b227fc1d90c39 0xc2422c41b18362 0x82c1e781ee88b3 0x35a0f7c0a506c6) (w 0x18720a5c14b028e 0xec445842cf859e 0x12f41d04363874a 0xf3e1e088308743)) (q (w 0x17a25ec36d08d1 0x6e43a34505818e 0x143e25a83948373 0x13b2288c2bd03cd) (w 0xc3c11945138412 0x147625b83888a2b 0x1d4177808d0075 0x15cc0cd856f014a))) (q (q (w 0x15d414382b9105e 0xdd41be81510ab6 0x2542b683590162 0x87a01dc3790536) (w 0x98a03ac5a70162 0xee03a803b06fe 0xd7415780650909 0x6cc11840758816)) (q (w 0x54602b859e811b 0x87e112820b0b41 0xb7a177c3db06c5 0x145c08942df8102) (w 0x102e29a85be86f3 0x87e10f82250b11 0x67a093c12700b1 0xbc42b84225834e)))))) (q (q (q (q (q (w 0x147e13780308a2f 0x13b422682e10845 0x2ca1b5c52106d6 0x2b2211c571039e) (w 0x642296c30906b2 0x54c09b80d90a3a 0x42c44981fb0fd6 0x53411e81a7104e)) (q (w 0x64643880950ada 0x12960c888710949 0x108406b832f0af9 0x218c2528139028a) (w 0x5160c8854910e2 0x2c42ea832f0331 0x8f411f80d7029a 0x78439c887110c6))) (q (q (w 0x5162bb856f028a 0x3540e4801d06ed 0x7407180d6803b 0x3563f786a2803b) (w 0xc0a071c1470fd9 0xedc202824f057a 0xb1c1748350828f 0x2d605a84d08323)) (q (w 0x211fc04507d5 0x4c41a080350772 0xc4c1858273054a 0x6142bd40018582) (w 0xd6c12d847a806b 0x57429141318726 0x35c42c87e084e7 0x20bc1be83ac854b)))) (q (q (q (w 0xe8c3f782ba85d3 0x23341d7865d10fa 0xc0e063833503c2 0x1412185c51f0f91) (w 0x2540904313812a 0x24e04a80928243 0x1d20ccc1990aed 0x1bdc2f740c38186)) (q (w 0x140c1d2435b8466 0x25407c437d9062 0xe8e23285728727 0x60405584130a21) (w 0x41e13d81068303 0x104213dc0b10cb1 0xf04345416382c6 0xc241df802688cb))) (q (q (w 0x10ec08d8345034e 0x12ca013c2c30972 0xa6404140f781ee 0x5340498325086e) (w 0xeaa049c0b10086 0xadc15c86490be6 0xa1c058809305d2 0x19d2049c0b70aee)) (q (w 0x2de191864904c6 0x2dc1d5829904c5 0x80c0eb80f6816f 0x15f4234840d0ade) (w 0xd641d780470af6 0x24c19383ab0076 0xeaa01dc0b1012a 0xec19383af085a))))) (q (q (q (q (w 0xeaa01dc0b10126 0xec26283270106 0x15d201dc0b10126 0x12f42b7829500ea) (w 0x454474857d0ade 0x7740f080d70af6 0x15dc04980950162 0x2c415140478076)) (q (w 0x169c0a6827b008e 0xebc044403b8076 0x222023c03b0162 0xa6c023803b064e) (w 0xec04440478076 0x1ae035826e8127 0x3de01d808b0535 0xc9c02382b90105))) (q (q (w 0x31404980f70ab6 0x2e404980f70ab6 0x4641c8403b8076 0xc841cc80cf072e) (w 0x107c04f87650962 0xbd422f8320808f 0x6b416680470562 0x17ec2868527036a)) (q (w 0xc3c1cd82c308fa 0x2c00683e4808f 0x3610481b08017 0x15d2041c2c909c5) (w 0x1802049c5730806 0xd94154805b09be 0xeec25a84db0772 0x16e1ca83a5051e)))) (q (q (q (w 0x15c42bd816b0025 0x27e15883ba8027 0x15d42be82c10029 0x11da00ac5730762) (w 0x8241b540cf861e 0x11e1e0804681ef 0x16c408ac2ab09ad 0x46e15581988233)) (q (w 0x2cc1188141085d 0x2d60df80b48167 0xdd408685cb1209 0x66616f8228821b) (w 0x8b406c81a706b5 0xb7c32081790566 0x1041ee8320835b 0x11b426983a68083))) (q (q (w 0x231c13e84130612 0x132426585290c2e 0x11c20d8c3c10462 0x6d610184730456) (w 0x2720ebc2910bc1 0x69c119409d8a8e 0x76427a83070612 0x8a6057800883bb)) (q (w 0x6be0d7813f0469 0x74c06f82fd0345 0x1560568055097e 0x7b2114c44b0451) (w 0x54c20980a30742 0x7b620881e706a2 0x1a2418483590451 0x1b52114c1d90876))))))) (q (q (q (q (q (q (w 0x1a7432b822b857a 0x178439b846c845b 0x10042028413057a 0xeac14c852a84f7) (w 0x5342d340c98192 0x14aa0a6c0b10486 0x32606484370662 0x9f61d686650575)) (q (w 0x25a147c1a70299 0xc6404f4097857a 0xec0238572813f 0xd61558034808f) (w 0xa4615586190685 0x136420c83df0925 0xa1420082dd0d16 0x1a241e0809f078e))) (q (q (w 0x15ec0ab83b10876 0x143408985ed0ade 0xe5428d85010586 0xafa04fc39b0a0e) (w 0x15cc0c6830d0016 0x101420982bd09f6 0xc2408382850802 0x55c21d86890762)) (q (w 0x44c2f684dd0ade 0xe6c28383950a36 0xd0a005c577013e 0x16a04fc43b0a5a) (w 0x15b202dc30f04a2 0xdb42514107812a 0xaac219418d87b6 0x15cc03a83c4852b)))) (q (q (q (w 0x2c04a845d019e 0x6342be40cf8af6 0xb0c29880cf031b 0x232c25f40cf8ade) (w 0x2541fd82998892 0x15ba067c00b019e 0x33c1618531031a 0x221c1eb40cf8aee)) (q (w 0xe5428d8405057a 0xf7c12d85d6831b 0xba415383210886 0x73420b84190ae6) (w 0x36c35480410802 0xf3c1d88157021a 0xb0c28683c10ade 0x141c1ca851b0a02))) (q (q (w 0x10b43f240418736 0x85c0db82e90466 0x25402081eb0ab6 0x64c03981468083) (w 0xe2425b83b102ae 0x36e1ca851b0a02 0xe0c168816d03c9 0x104c2b980db07f6)) (q (w 0x8cc0e0830906de 0x104063855b036e 0x15ec1e082c30a4e 0x9ea020c0950ade) (w 0xcbc14c83b102ae 0x36e2b7809506ea 0xbfc149806708fd 0x15cc1278325060a))))) (q (q (q (q (w 0x15d415684d7071e 0x1374241854901b6 0x19e1ca851b0226 0x98c05b8333042d) (w 0xab41d683af0a92 0xf041bd82a71086 0x17205bc0950af6 0xebc1d5826304da)) (q (w 0x9202ec33503c2 0xc2419282e100be 0x9f41d585210502 0x9041ac81a70406) (w 0x4e409e81890486 0x2542a48421055a 0xaf41a740258ab6 0x1a0c20280a304e2))) (q (q (w 0x146c1d8815708c2 0x36e1cd8507072a 0x3042b982bd0795 0x104c06d807503da) (w 0x128c2ba852106b2 0x15f41ed81ef0416 0x13c427280950ade 0x14c41c484990226)) (q (w 0xec2b940758586 0x36e14785148183 0xbe42ad81e10299 0x36c2bb410d84a2) (w 0x36e2bd80cf0182 0xe5425a810d0aed 0x15b406d80cf0182 0x10602080cf812a)))) (q (q (q (w 0x10602080b7019d 0x10403a80cf00ce 0x81c2764041820e 0x81c0d840678ae2) (w 0x1fbc05c407586ea 0x36e0208570819f 0x15ec2bb830f0025 0x104044800a8027)) (q (w 0x101413880968017 0x16841d886830d12 0x146c16184f70b36 0x25e1cd8507072a) (w 0x146c1ba83b104f5 0x15bc0ab800b072a 0x15f4006855a820f 0x15f41048422801b))) (q (q (w 0x131c0068283021b 0x2c02085710586 0x13ea006c1070ade 0x5ac0334107864a) (w 0x15ca033c18f0082 0x146c0ab813d839a 0x104c0338107072a 0xec42028401057a)) (q (w 0x15bc1ca851b02ae 0x1662006c00b001a 0x302033c5a106be 0x55c1ca851b039a) (w 0x3407a800a820f 0x41c2b7400b8082 0xda2005c00d0016 0x5fc2a7400d84be)))))) (q (q (q (q (q (w 0x2c0c784490532 0x15bc10382f0820f 0x41c0a3c18f01b6 0x536289857c820f) (w 0x10fc07bc0f70af9 0x15bc06d8107028e 0x2e02080f90016 0x3362cf84eb0199)) (q (w 0x15ca083c00b0ad9 0xd62bd80350332 0x96418e81b909b1 0x10fc1d88285045a) (w 0xc2416184c705e6 0x9c283851905ba 0x1042b2843b0686 0x15dc2b780350556))) (q (q (w 0x148a013c10701b6 0x9440ea83e501b2 0xc24188875d0ab6 0xd401385730876) (w 0x32013c1070aee 0xaac21d837b02ee 0x21b4277813f0afa 0x9c2be83db0412)) (q (w 0x36c2bb82ab0ade 0x93c1c78574801b 0x71c43f86f109ea 0x10ec26e83090636) (w 0x15cc2bd82ab0226 0x34083857b030a 0x3da013c5770556 0x9c21f82ab013e)))) (q (q (q (w 0x1042b785710aee 0x50c0be400d801a 0x8ec1be857301b2 0xe94281857b0782) (w 0x5641444027820e 0x9441b780010a8e 0x15cc23c8093001e 0x9c2ba81ad0746)) (q (w 0x159428c860b001a 0x13941d2850309b6 0x14f42a481070226 0xb0c286857b0782) (w 0x602085710ade 0x8ec2b980b510fd 0xb0c26385710af6 0xe9428180410ade))) (q (q (w 0x15f2000c001020e 0x1a8c1ac8375000e 0xc941d8822d0572 0xb0c2988389099a) (w 0x1782003c3950a36 0xe9c134808f0456 0x146c192822d048e 0xdd4086400f872a)) (q (w 0x15bc00383b1001e 0x1041c484cd01b6 0xf92003c001001a 0xc14159824f01b2) (w 0x4083832504f2 0xea42ba400f801a 0x15ba013c56f0afa 0x23c3518359025a))))) (q (q (q (q (w 0x1fc013873f04de 0x14c424c84f1001e 0x41c16183890226 0x1c0068001064a) (w 0x13b4207821e800f 0xacc0d281a700d2 0x3e020817d0346 0xc2422d81a709a1)) (q (w 0xefc007807307e2 0x9441f283b701b2 0x13341d285030762 0x36c2b781070712) (w 0x3400080070ae6 0x15d405282e48003 0x1c08984f10ae6 0x532000c56f0002))) (q (q (w 0x77403e82fb00ea 0xa0c1b740078af6 0x152400385730302 0x185c29384e50a7a) (w 0xe9416181130782 0x1042bd856f0ae2 0x1e000800d020e 0x15bc07b83750241)) (q (w 0x3406d843f020e 0x352003c001000e 0x156a007c09b0062 0xc42b880c5016a) (w 0xe2426680410ade 0xbec1b78232804f 0xdfc07f40358af6 0x9c2b9803500d3)))) (q (q (q (w 0xf0430b853d0a92 0x1042bd8571074a 0x9e0038001001a 0x36c2b784950a91) (w 0x3c02a83e10afa 0x4006806f0062 0x12ea02ac107000e 0x3dc2b7406f85d6)) (q (w 0x15403780db087e 0x340008007004e 0x1e02080890003 0x30401a80690171) (w 0x1c02085710002 0x60c22c83f0800f 0x67c13983bf00e6 0xec406c83b70346))) (q (q (w 0x94405f81d507ca 0x30402083a50a06 0x2c000856d000e 0x1e407281a2801b) (w 0x128402581a2804f 0x15b40ea848b0912 0x52c0ba40358016 0x67c0a9815f079a)) (q (w 0x148420987f300a2 0x14401a857d0412 0x754013856f0012 0x4005856d017e) (w 0x5a40d040358082 0x36c006803500ee 0x15b402080bf03aa 0x36003800b0002)))))))) (q (q (q (q (q (q (q (w 0xb1406282ed1181 0x104006829b066a 0x42b680070162 0x10405c40078016) (w 0xf92000c0070002 0x7a4000400784a2 0x61c09787f48017 0x3600082190216)) (q (w 0x1dfc01ac4c30f95 0x864006838d112e 0xd6434440418002 0x13dc1b183d907d6) (w 0x156215804b8586 0x119c21a81030095 0x40c02a81f50f96 0x14fc046404b8002))) (q (q (w 0x131c2c185b701de 0x4c2b940558a4e 0x15c402a804b0027 0x408580410586) (w 0x372025c0410112 0x13b4046813f0376 0x11bc2598203089a 0xb0c26383d907be)) (q (w 0x1aa4008868b0002 0xb0c28683c1079e 0x15ec1d883a50a06 0x15c41c682c300aa) (w 0x10402580010112 0x12e17785be8023 0x2ea02ac2ef0af9 0x40c02a40438086)))) (q (q (q (w 0x14341e0817080d3 0x10c000406f8586 0x1bc47886888087 0xb0c27b85770086) (w 0x161a008c01100eb 0x15e20a8057011a 0x419782190499 0x1fe000838d00ef)) (q (w 0x80421c84f90c39 0x42049c001040a 0x204dc00b028a 0x58400040a582b6) (w 0x2e610d8000816b 0x205dc2390001 0x29c00040a98152 0x2fe0fb8000814f))) (q (q (w 0x2062c1f30001 0x7fc00040d583f6 0x3760fe800081b7 0x2077c2010001) (w 0x2c08440f783f2 0x41e0b3800081ff 0x2084c10b0001 0x864000410b8222)) (q (w 0x4460b28000821b 0x2090c1f10001 0x7d4000412d843a 0x50e1e88000827f) (w 0x20a3c6630001 0x13c000414b8e4a 0x5362138000809f 0x20abc77f0001))))) (q (q (q (q (w 0x10a400041598d86 0x57e21c800082b7 0x20b0c6f90001 0x1fe400041658fea) (w 0x5a642c800082cf 0x20b6c00b093d 0x118c000417588a2 0x5f6448800082ef)) (q (w 0x20bfc2530001 0x1240004181841e 0x60e19e80008093 0x20c2c1cb0001) (w 0x12ac000419391b2 0x67e27480008333 0x20d0c4b30001 0x135400041ad852e))) (q (q (w 0x6e62af8000836f 0x20e3c39d0001 0xddc00040218042 0x5e00b80008397) (w 0x20e6c4e10001 0xe3400040198032 0xb6016800083ab 0x2094c1290001)) (q (w 0x181400041dd842a 0x3c6078800083c3 0x20cdc19b0001 0x83400041e988ae) (w 0xf601e800083d7 0x20f6c2050001 0x110400041ef8c0e 0x2e005814483e3)))) (q (q (q (w 0x20a2c9070001 0x78c000401d803a 0x7ce152800083c7 0x208fc11f0001) (w 0x4fc1a9400182c6 0xf5c1ec827108e6 0x1a241d8836306b2 0x15dc08182c309ee)) (q (w 0x26c044810300aa 0x45c155831e82c7 0x7d6161850d07be 0x35c10180e106a9) (w 0x1a241ac814b0342 0x2a405385770012 0x13dc0ea80890126 0x46c2bb414b8586))) (q (q (w 0x26c0b1814b0237 0x4604d80890022 0x7bc05d82d30821 0xd7405f84fe8137) (w 0x52c0cd80128297 0x15f20b1c0110216 0x15dc19f857b00b6 0x58c085814b0ae6)) (q (w 0x4843e5405b8022 0xde20b1c2770892 0x8c03981a184a2 0x116c1e4810104aa) (w 0xb4c05580090612 0x4cc0908411057a 0x15cc0ef8863026a 0x1394084815b01ae)))))) (q (q (q (q (q (w 0x406085814b0226 0xdac34483c30a49 0x13dc2be81710ae2 0x4042bb82c30a1a) (w 0x56c06b80e9087e 0x4402d810902c6 0x30c17b800880b7 0x8a42bb410183b2)) (q (w 0x30e06182c309ee 0x2b421882d703c5 0x139415e80ab0612 0x4c089815b097e) (w 0x4406185730336 0x191409b401180b6 0x17fc05480bb0446 0x3ca009c1d902c2))) (q (q (w 0x75c1a9405b89ee 0x3141a584868187 0x10f41fa80ae81e7 0x106c22781d90202) (w 0x15f41b58570815f 0x46008811a8203 0x4600880430aed 0x139a005c00b01f1)) (q (w 0x18741c582bd02a6 0x1408582d90087 0x46e1ca851b00e2 0xa520b8c1870339) (w 0xe2c0b880791022 0x42408d80bf027e 0x12a03cc07101ca 0xe2c21d840b048a)))) (q (q (q (w 0x14c403c811b017e 0x1e603881030586 0xaac3e188110775 0x1e4083814b0237) (w 0x442bb810b00e2 0x204408783ba80f3 0x1c41c581d101c2 0x4b609681f2830f)) (q (w 0x54421d807b0815 0xe2c1018187025a 0xb0c298809501aa 0xaf4273407b80e2) (w 0x61e1ca851b0c3a 0x1820e8c46b026d 0x8d406641d780a6 0x75c09b81d10272))) (q (q (w 0x102a0efc2c3098e 0x10ec0668081068e 0x4dc0e881a30272 0x3140ef81a7107a) (w 0x1ec0a980a5030e 0x254038800301ca 0x46c038407b8aee 0x2ac3e1856880e3)) (q (w 0x139403880090b4a 0x841ae82bd0226 0x1ec08384a70286 0x72a038c01100f2) (w 0x57203cc1d301be 0x60406b81c90316 0x42400e81ef014e 0x1ee008807100f2))))) (q (q (q (q (w 0x4b4071810f01f5 0x74072838b0f86 0x8405380790012 0x1c403d80d501de) (w 0x125c0e540818022 0x25c27681a701f7 0x25406d81e30406 0x25e03c816902a6)) (q (w 0x49411a847304b9 0xd0c09b83590272 0x38c0d3810f03ae 0x3140a2819f01ca) (w 0xb0c26380970152 0x5a400b807b012a 0x4403880790102 0x6409b40818aee))) (q (q (w 0x66004812301ca 0x5d42478021044e 0x204083814d094e 0x4404a807100f6) (w 0x4600880950112 0x1c62fe84ed0b35 0xec42c3858507fd 0x20610180d480f7)) (q (w 0x4240f780b508cd 0x13f410182f0812f 0x37205ac3a50a12 0x10408180b5012e) (w 0x2d615a8574812f 0xe94284810f8206 0x22428b411b8022 0x10408d80db0406)))) (q (q (q (w 0x49610180da8237 0x46c03a412d80ae 0xb9c323805a80eb 0x7c43e5803b0586) (w 0x42408681e10336 0x2341b085808237 0x13341018689029e 0x50e16184f70712)) (q (w 0xc24187801f0ae5 0x3742f482e700b6 0xb0c08d814303e2 0x16e2bd80750022) (w 0x16c06081150ae9 0x15ea02dc5770022 0x440b080890286 0x224038805b01b6))) (q (q (w 0x16c0b080db0406 0x1c624881e480b7 0x16c14840758242 0xf9c2be41158022) (w 0x4540608119061e 0x16e2bb805b0022 0x36008800d0521 0x11d208ac2b50b01)) (q (w 0xb6c222841306b2 0xb0c29383ed07de 0x46e1cf81b307b2 0x45408d82b50b61) (w 0x3402a836309fa 0x142402d8103027e 0x1a22006c011074a 0x13dc020806f065a))))))) (q (q (q (q (q (q (w 0x352020c0110586 0x50c02dc157006a 0x44006857b03aa 0x3600882910082) (w 0xf64161850d08c9 0x440cd803102b2 0xc82006c57b001a 0x15b4155811b0782)) (q (w 0xb0c28681430ae2 0xa44008800d0af6 0x11c2be400d8022 0x2240cd80c10232) (w 0x44006803b0ada 0x42403b400d8aee 0x7d407f404182c2 0xad4256811d006e))) (q (q (w 0x27c09884dd0a12 0xeec1a18113074a 0x4400682ab0aea 0xc0439f806a806f) (w 0x4401b8290808f 0x2e2bb800d0016 0x36084801d03dd 0x15d415580bd0ae1)) (q (w 0x15dc0058011012a 0x4608481628017 0x7ba00ec4550541 0x57c0498037859e) (w 0x12bc35283ea80d7 0x234025406f86ea 0x1bc03d80b702a2 0x2ac06e83090406)))) (q (q (q (w 0xb2c26384e50a36 0x44c1ca82bd00da 0x40c0f7861d0586 0x2c035857302be) (w 0x8fc1a9406b8126 0xec40c6406f86ea 0x15c10180dd02a6 0x2dc16184c70096)) (q (w 0x187416c82c700de 0x1ac00281cd0206 0xd42025c00b02be 0xf4a02bc3710592) (w 0x2c02b81d9081e 0x1be085809a80d7 0x103c02484cf0bc1 0x2405b804986ea))) (q (q (w 0x12c03780ef009e 0x2402480e70016 0x7c403780ef009e 0x21203dc00b0096) (w 0x12403d8051016e 0x1bc077804f0012 0x2aa024c00b0096 0xe9c089830909ca)) (q (w 0xdd41a9827f051a 0xe9a03dc61d057a 0xde2044c3530122 0x17c07e8023049e) (w 0x15cc447823d010e 0x2143f780588047 0xdcc295804d005e 0x139405583090112))))) (q (q (q (q (w 0xaf42b980570226 0x61401180030c3a 0x1d409a812f0266 0x2c02b810900f6) (w 0x187415e806b0ae6 0x8e02580490006 0xbe1ba80c308d9 0xa0c05583150901)) (q (w 0x15cc089808509ca 0x133c101802f016e 0x8c2bd80ef01b6 0x124001861d057a) (w 0x8e005804b00d6 0x8c2024c12108cd 0x13f4025c0b3013a 0x131c06e81e10406))) (q (q (w 0x15e1d285090586 0x1402b84a90069 0x40c0058023012e 0xd608180550212) (w 0x2c01a8161016d 0xb0c263804a80af 0xd406d82030ae2 0x15c09680570016)) (q (w 0xd42bd82c3098e 0xf541b385b0806b 0x11cc00f83d90612 0x7c40d3841305ce) (w 0x7840b281830062 0x223c081819b021a 0x42409480d70292 0x8c00580b70016)))) (q (q (q (w 0xc410b401f806a 0x15c427681b50a8e 0x14342bd808508aa 0x2c018c2c30a4e) (w 0x7e01a801f0046 0xf52025c3f700e9 0x15e2be857507b6 0x7e0818023003e)) (q (w 0x145a018c1610061 0x8c0058031016e 0xd400f80db0406 0x71c1458736803f) (w 0xdd43e584730826 0x2c02a83950a36 0x7c09f81090206 0xe9428480b48047))) (q (q (w 0x8e08180230063 0x7605b801d0af5 0x16c101810d0a2d 0x74011800b03d2) (w 0x7616185270016 0x15c2011c4550381 0x66c05b40358362 0x104c011857a80b3)) (q (w 0x8e16185270cde 0x11542b8867f0af9 0x133402c80230af6 0x2c09f814b0712) (w 0x8e00f80a9003a 0x7741ae8013015d 0x16602c800a8027 0x4e00e80230026)))))) (q (q (q (q (q (w 0x11cc17387370cf9 0xdd405486710cde 0x15ec22a803480eb 0xdd403a80d50406) (w 0x15f410884ec806b 0xd42bd84550ae2 0x7c00e80230026 0x1c406a40138016)) (q (w 0x5ac2ff823c8047 0x31420981c1034e 0xaf4208800103ce 0x742ba87fd0682) (w 0xb0c293811309e2 0x600f80a30026 0x162009c4f30af9 0x33c1d7401d8076))) (q (q (w 0x1f14117401f8162 0x400e80f8806b 0xf41a480d68003 0x1dc02a401d8212) (w 0x16600081030212 0xec41c240718126 0x1d61d285090aea 0x1c6038805902c2)) (q (w 0x52c2b983130341 0x4842088057057a 0x42c00e80d710c6 0x1de09481030212) (w 0x1ee03984850625 0xdec0ca83b503d5 0x14242b6857d1086 0xb0c1d284b70a62)))) (q (q (q (w 0x35c3f181530712 0x1ec0778129028e 0x4a40a380d70fc6 0xdec1d9838e80f7) (w 0x14242ba83851086 0x21608983a509ba 0x17fc06b87e300f6 0x4a40208077028e)) (q (w 0x106005800100e2 0x32402e80250af9 0x164000807f0016 0x14c42868113093a) (w 0x10740bd405d8586 0x5b40aa81ab0426 0x1a0c07681170072 0x210c1d88261088e))) (q (q (w 0x15b402a857d0ab6 0x1434284805d018e 0x1fc1c482c3074a 0x17602c80010016) (w 0x16402e807f00e9 0x3cc25f40598002 0x324012405d8892 0x17c19284f4804b)) (q (w 0xc94225407180e6 0xd341ac83f880e7 0xa7c15e827104ea 0x15cc12883f106f2) (w 0x210c1f183c300e6 0x15f41ed8009004a 0x127426e850d0a62 0x1c421f81130586))))) (q (q (q (q (w 0x17405482af0606 0x2c00080590082 0x17fc0428240804b 0xaf420884bf018a) (w 0x13c42ba87fd0682 0x1040ad80a30226 0x960008059004a 0xc2419280ab0ae5)) (q (w 0x2241ba80548083 0x24c15e81030082 0x408984e50c3a 0x1a9202cc15f0016) (w 0x1ce0e380450812 0x4fc039885500a9 0x2c00080590206 0xd54070800880e7))) (q (q (w 0x16c10180b901ae 0x16405480a703d2 0x166039800b004a 0x6a409d803902d9) (w 0x6bc33f83470d06 0x1542b8857d0762 0x141c26680590ada 0xe601285650712)) (q (w 0x16605082d5011d 0x43a02dc6a5038d 0xe401285650a0e 0x1b413c813c80e7) (w 0x734077815300ca 0x1464005800100e6 0x19601c80250aca 0x284047831700b1)))) (q (q (q (w 0x9941f94059864a 0x15743518249066e 0x54036c32500b2 0x35c0dc833880e7) (w 0x59c137816f0652 0x16c39f80630aba 0x7a4192804700b2 0x1661728572808f)) (q (w 0x182c000800b008e 0x28c01c80250aca 0x1b402c404780ca 0x182c03280a3008e) (w 0x94000800b0aca 0x17401740398072 0xb9c3a0404784ee 0x22414680210576))) (q (q (w 0x7c202cc35106a6 0xc085803f01ce 0x114c17383570c3a 0x164295819304d6) (w 0x11c041815b0fde 0x35c02680288007 0x424085806f025e 0x1e2401581268053)) (q (w 0xa406d80e7044e 0x14c05d40298326 0xa60c9802900a2 0x4240ed88db01ad) (w 0x36c10181008057 0x14ac01480cb0056 0xc1d383af06e6 0x11c0ad8025087e))))))))) (q (q (q (q (q (q (w 0xe00580010072 0x193c15e850f0081 0x2c00080030c9a 0x15f40e784468007) (w 0xa61d382a70fde 0x79c20981c30af9 0x9401483590696 0x401c80470106)) (q (w 0xfc2001c0030016 0xc9419a857300e2 0x2c01c80030612 0x13c18540038002) (w 0x4425f82eb015a 0x80c08180da8023 0x15c42be836b00ae 0xc012843f0022))) (q (q (w 0x46000800b0072 0x15cc012c05f07e1 0xa61848325066a 0x12fc175830b0159) (w 0xac00985748057 0xa400880a3055e 0x2c00080390006 0x7c38b82868007)) (q (w 0x14ac1b8826d0572 0x4605883af0756 0x14ac14d8675050d 0x4419883350c9a) (w 0x740a380d68023 0x412009c03d0692 0x66c00980a30312 0xebc153803b01f2)))) (q (q (q (w 0x13c405883ab06b2 0xb0c298850d0226 0x2c00080030022 0xc2419a80248027) (w 0x30400580010026 0x156a000c0030076 0x13b40d381bf10a6 0x25407b820302a2)) (q (w 0x4e0cb84968007 0x146c0858043006d 0x76000806b072a 0x1db412b82670a15) (w 0x156c013807d064e 0x33427681a7037e 0x80c1108153005e 0x15ec06d81ed01de))) (q (q (w 0xec0358191003a 0x7600080950016 0x1bc00fc7c30675 0x11cc20382470242) (w 0x224022827f05c6 0x4005837506a6 0x96085861d003a 0xa0c0e284150ab1)) (q (w 0xcec04440298116 0x1c24d402b8a56 0xac12383fd06b2 0x37c06b81730052) (w 0x4ec0a0819d01b2 0x13b422681a701d6 0xb0c298818f0016 0x6b40a28109003a))))) (q (q (q (q (w 0x42c30e81ef0596 0x2540c0820302a2 0x3d403780250002 0x1e00080950016) (w 0x1c00282d902fd 0x74000810b004a 0x103c267802e800b 0xa420a856a800f)) (q (w 0x6fc0dd813b0282 0x3d4276844d037a 0x3bc101800702a2 0x140cc857b01b6) (w 0x404a818f0016 0x2940248106800b 0x7611284ec800f 0x37c04c803101e1))) (q (q (w 0x4003817d01ae 0x42c0848103000a 0x6da012c069000f 0x401281070096) (w 0x3940044007800e 0x15c417d84ec804b 0xec101809500fa 0x34400d81368053)) (q (w 0x6e06f802902f2 0x6ec09d816d0169 0xe9428484ed089a 0xe4c00040298406) (w 0x20f4019878c8057 0x4e409b80290346 0xac276844d034e 0x3a406f801b0702)))) (q (q (q (w 0x80c0a9811102d2 0x2c01680db01de 0x146c2bd8005012a 0x40038199072a) (w 0x9c03e81788037 0x9e0d381bf0ab6 0x444013812509d9 0x19c2bd803b0006)) (q (w 0x2540cc83a50a12 0x1c0cc801b002a 0x152001c001000a 0x3406b811f01a6) (w 0x403c81030212 0x64426083bc800b 0x4c09b4007864a 0x1c11b82d9007e))) (q (q (w 0x5c0b4802d0246 0x1e406d80ef0222 0x5a407740078332 0x6640038073005a) (w 0x2c0018079000a 0x7c35240038002 0xfa41c582470496 0x4053885503de)) (q (w 0xc09f80bf0212 0x4cc0b840078016 0x405f810b109e 0x1c001813f0212) (w 0x3c40998098801b 0x42c0008007001a 0x167a003c003017e 0x1c034400d806a)))))) (q (q (q (q (w 0x5fc15780088027 0x42c00080070026 0xe2c00440078006 0x69c36580088027) (w 0x80c009800d0462 0x1334003809501aa 0x41d285030712 0x2600180a9014e)) (q (w 0x3605280c508cd 0xac04a801d0ae1 0x80c05c80d701be 0x1c001800d01aa) (w 0x360058001005a 0x149c0bb81a70381 0x123420983870586 0xb4006810703ca))) (q (q (w 0x22006c0010016 0x404a800b01ea 0x8c419580148013 0x1c0408389099a) (w 0x1424006800900ce 0x3e40008095074a 0x4aa004c001012a 0x25400481530c46)) (q (w 0x8a004c00d0002 0x34004810707ee 0x35a003c0070002 0x2601680d50172) (w 0x22002c005000d 0x48c09b400980f2 0x10940d2822710f2 0x25405380a9004a)))) (q (q (q (w 0x14004800300e6 0x354000800b000e 0x640ba4009800a 0x3c06587da801b) (w 0x840788325053a 0xfdc1578227001a 0x240ba815b0892 0x1c0058003012a)) (q (w 0x182004c0050002 0x2a4008814501c6 0x69c0018005012a 0x5a401680fb032e) (w 0x2c003810700f2 0xb403980090002 0x2c004810702d2 0x800700f2))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h56 h59 h61 h78 h79 h95 h97 h119 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u14 := (R (R (R Z3940 u15 15) u78 78) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2441339 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z558,Z1905,(R u63 Z3267 63),Z558⟩,⟨(R u82 Z1012 82),(R (R Z2219 u111 111) u123 123),Z3787,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R Z2378 u78 78),Z4040,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1541,Z2978,(R u65 Z130 65)⟩,⟨Z617,(R (R u39 Z1982 39) u55 55),Z3489,Z617⟩,⟨(R u82 Z1109 82),Z2252,Z3848,(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2460,Z4078,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1656 u95 95) u128 128),Z3085,(R u65 Z237 65)⟩,⟨Z797,Z2076,Z3593,Z797⟩,⟨(R u56 Z1202 56),(R Z2297 u61 61),Z3884,(R u56 Z1202 56)⟩,⟨Z1414,(R u56 (R u51 Z2652 51) 56),Z1414,Z1414⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1826 98),(R Z3198 u61 61),(R u65 Z440 65)⟩,⟨(R u87 Z949 87),(R u34 Z2134 34),Z3718,(R u87 Z949 87)⟩,⟨Z1267,(R u14 Z2333 14),Z3925,Z1267⟩,⟨Z1439,(R u56 Z2767 56),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1504,(R (R (R Z2959 u113 113) u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z563 u79 79),(R u34 Z1917 34),(R u63 Z3271 63),(R Z563 u79 79)⟩,⟨(R (R Z1044 u17 17) u23 23),Z2223,Z3806,(R (R Z1044 u17 17) u23 23)⟩,⟨(R u82 Z1331 82),(R u63 (R u39 Z2390 39) 63),Z4050,(R u82 Z1331 82)⟩⟩,⟨⟨Z173,Z1606,Z2994,Z173⟩,⟨Z664,(R u39 Z2016 39),Z3496,Z664⟩,⟨(R u82 Z1120 82),Z2257,Z3860,(R u82 Z1120 82)⟩,⟨Z1395,(R Z2483 u111 111),Z4122,Z1395⟩⟩,⟨⟨Z276,(R u98 Z1736 98),(R Z3092 u59 59),Z276⟩,⟨Z823,Z2096,Z3616,Z823⟩,⟨(R u87 Z1213 87),Z2307,(R (R Z3897 u15 15) u79 79),(R u87 Z1213 87)⟩,⟨Z1424,Z2693,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1836 98),Z3220,(R u65 Z449 65)⟩,⟨Z970,(R u98 Z2154 98),Z3733,Z970⟩,⟨Z1277,Z2343,Z3938,Z1277⟩,⟨Z1447,(R (R (R Z2802 u114 114) u117 117) u120 120),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u14 Z1516 14),(R (R (R Z2964 u113 113) u123 123) u125 125),(R u1 Z104 1)⟩,⟨Z590,(R u98 Z1937 98),Z3317,Z590⟩,⟨(R u87 Z1063 87),Z2230,Z3829,(R u87 Z1063 87)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2435,Z4062,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1629 u31 31),Z3003,(R Z191 u66 66)⟩,⟨Z777,(R u56 Z2028 56),Z3570,Z777⟩,⟨(R u119 (R u87 Z1162 87) 119),Z2266,Z3873,(R u119 (R u87 Z1162 87) 119)⟩,⟨Z1400,(R u53 (R u51 Z2499 51) 53),Z4131,Z1400⟩⟩,⟨⟨(R u87 Z329 87),(R u51 (R u39 Z1763 39) 51),Z3113,(R u87 Z329 87)⟩,⟨(R u82 Z906 82),Z2106,Z3632,(R u82 Z906 82)⟩,⟨Z1225,(R (R Z2325 u111 111) u125 125),Z3908,Z1225⟩,⟨Z1428,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1428,Z1428⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z1852,(R (R Z3226 u125 125) u128 128),(R (R Z510 u66 66) u78 78)⟩,⟨(R u82 Z998 82),(R u98 Z2163 98),Z3739,(R u82 Z998 82)⟩,⟨(R Z1286 u81 81),Z2356,(R (R Z3966 u15 15) u79 79),(R Z1286 u81 81)⟩,⟨Z1478,(R u56 Z2878 56),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1530,Z2969,(R u65 Z126 65)⟩,⟨Z610,(R u98 Z1950 98),Z3339,Z610⟩,⟨(R u18 Z1087 18),Z2240,Z3835,(R u18 Z1087 18)⟩,⟨Z1370,Z2453,Z4069,Z1370⟩⟩,⟨⟨(R u1 Z213 1),Z1644,(R Z3015 u114 114),(R u1 Z213 1)⟩,⟨(R u14 Z791 14),Z2055,Z3582,(R u14 Z791 14)⟩,⟨Z1182,Z2271,Z3880,Z1182⟩,⟨Z1406,(R (R (R u51 Z2616 51) u55 55) u59 59),Z4140,Z1406⟩⟩,⟨⟨Z402,Z1799,(R Z3121 u123 123),Z402⟩,⟨Z917,(R Z2114 u97 97),Z3641,Z917⟩,⟨Z1254,Z2329,Z3917,Z1254⟩,⟨Z1433,Z2753,Z1433,Z1433⟩⟩,⟨⟨Z546,(R u39 Z1867 39),(R u63 Z3235 63),Z546⟩,⟨(R u82 Z1008 82),(R Z2195 u59 59),Z3759,(R u82 Z1008 82)⟩,⟨(R u18 Z1306 18),Z2363,(R (R Z3978 u15 15) u79 79),(R u18 Z1306 18)⟩,⟨(R Z1494 u95 95),(R u56 (R Z2884 u55 55) 56),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R (R Z2935 u59 59) u61 61),(R u65 Z24 65)⟩,⟨(R Z559 u79 79),(R u34 Z1906 34),(R u63 Z3268 63),(R Z559 u79 79)⟩,⟨Z1023,(R Z2220 u123 123),Z3789,Z1023⟩,⟨(R u82 Z1323 82),(R Z2379 u78 78),Z4041,(R u82 Z1323 82)⟩⟩,⟨⟨Z139,(R Z1547 u78 78),(R Z2989 u50 50),Z139⟩,⟨Z618,(R (R u39 Z1983 39) u55 55),Z3491,Z618⟩,⟨(R u82 Z1113 82),Z2254,Z3849,(R u82 Z1113 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2474,Z4114,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1657 u95 95) u128 128),Z3086,(R u65 Z238 65)⟩,⟨Z820,Z2080,Z3594,Z820⟩,⟨(R Z1203 u23 23),(R Z2299 u61 61),Z3885,(R Z1203 u23 23)⟩,⟨Z1415,(R u56 (R u51 Z2653 51) 56),Z1415,Z1415⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1827 98),(R Z3199 u61 61),(R u65 Z443 65)⟩,⟨Z951,(R u98 Z2145 98),Z3719,Z951⟩,⟨Z1268,(R u14 Z2339 14),Z3929,Z1268⟩,⟨Z1440,(R u56 Z2768 56),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u14 Z1510 14),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u1 Z100 1)⟩,⟨Z565,(R u34 Z1922 34),(R u63 (R u56 Z3272 56) 63),Z565⟩,⟨(R u87 Z1051 87),Z2226,Z3823,(R u87 Z1051 87)⟩,⟨(R u82 Z1332 82),(R u63 Z2394 63),Z4054,(R u82 Z1332 82)⟩⟩,⟨⟨Z174,Z1617,Z2995,Z174⟩,⟨(R (R Z665 u78 78) u79 79),(R u56 (R u39 Z2019 39) 56),Z3500,(R (R Z665 u78 78) u79 79)⟩,⟨Z1126,Z2261,Z3861,Z1126⟩,⟨Z1397,(R (R Z2484 u111 111) u128 128),Z4123,Z1397⟩⟩,⟨⟨Z277,(R u98 Z1739 98),(R Z3093 u59 59),Z277⟩,⟨(R (R Z824 u78 78) u79 79),Z2097,Z3617,(R (R Z824 u78 78) u79 79)⟩,⟨(R u87 Z1214 87),Z2309,Z3901,(R u87 Z1214 87)⟩,⟨Z1425,(R (R (R Z2696 u114 114) u115 115) u120 120),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1837 98),Z3222,(R u65 Z450 65)⟩,⟨(R u18 Z981 18),(R u98 Z2157 98),Z3735,(R u18 Z981 18)⟩,⟨Z1280,(R u14 Z2344 14),Z3939,Z1280⟩,⟨(R (R Z1469 u31 31) u61 61),(R u56 Z2870 56),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u14 Z1519 14),Z2965,(R u65 Z117 65)⟩,⟨Z597,(R u98 Z1942 98),Z3328,Z597⟩,⟨(R (R Z1074 u81 81) u117 117),Z2231,Z3830,(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2446,Z4063,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z194,(R Z1630 u31 31),Z3004,Z194⟩,⟨(R u14 Z788 14),(R u56 Z2030 56),Z3574,(R u14 Z788 14)⟩,⟨(R u119 (R u87 Z1168 87) 119),Z2267,Z3874,(R u119 (R u87 Z1168 87) 119)⟩,⟨Z1401,(R u51 Z2597 51),Z4132,Z1401⟩⟩,⟨⟨(R u87 Z332 87),Z1781,(R (R Z3118 u123 123) u128 128),(R u87 Z332 87)⟩,⟨(R u82 Z907 82),Z2109,Z3633,(R u82 Z907 82)⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3909,Z1235⟩,⟨Z1429,(R (R (R u53 Z2722 53) u55 55) u61 61),Z1429,Z1429⟩⟩,⟨⟨Z512,(R u39 Z1854 39),(R (R Z3227 u125 125) u128 128),Z512⟩,⟨(R u82 Z999 82),Z2170,Z3741,(R u82 Z999 82)⟩,⟨Z1288,Z2357,(R (R Z3970 u15 15) u79 79),Z1288⟩,⟨Z1479,(R u56 (R Z2880 u55 55) 56),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1533,Z2971,(R u65 Z127 65)⟩,⟨Z613,(R u39 Z1959 39),Z3341,Z613⟩,⟨(R u18 Z1094 18),Z2242,Z3837,(R u18 Z1094 18)⟩,⟨Z1381,Z2456,Z4070,Z1381⟩⟩,⟨⟨(R u65 Z225 65),Z1649,(R Z3016 u114 114),(R u65 Z225 65)⟩,⟨(R u14 Z792 14),(R (R Z2060 u103 103) u120 120),Z3585,(R u14 Z792 14)⟩,⟨(R u56 Z1197 56),Z2273,Z3881,(R u56 Z1197 56)⟩,⟨Z1407,(R (R (R u51 Z2619 51) u55 55) u59 59),Z4165,Z1407⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1801 34),(R (R Z3122 u123 123) u128 128),(R u1 Z421 1)⟩,⟨(R u51 Z926 51),(R Z2115 u97 97),Z3684,(R u51 Z926 51)⟩,⟨Z1262,Z2330,(R (R Z3919 u15 15) u79 79),Z1262⟩,⟨Z1436,(R u56 (R u53 Z2755 53) 56),Z1436,Z1436⟩⟩,⟨⟨Z547,(R u53 (R u39 Z1868 39) 53),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z547⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3762,(R u82 Z1009 82)⟩,⟨Z1311,Z2367,(R (R Z3979 u15 15) u79 79),Z1311⟩,⟨(R (R Z1495 u95 95) u125 125),Z2912,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1501,(R (R Z2938 u59 59) u61 61),(R u65 Z25 65)⟩,⟨(R Z560 u79 79),(R u34 Z1910 34),(R u63 (R u56 Z3269 56) 63),(R Z560 u79 79)⟩,⟨(R u53 Z1032 53),(R (R Z2221 u111 111) u123 123),Z3801,(R u53 Z1032 53)⟩,⟨(R u82 Z1325 82),(R Z2380 u78 78),Z4048,(R u82 Z1325 82)⟩⟩,⟨⟨Z158,(R Z1551 u78 78),(R Z2990 u50 50),Z158⟩,⟨(R u14 Z628 14),(R (R u39 Z1984 39) u55 55),Z3493,(R u14 Z628 14)⟩,⟨(R u82 Z1115 82),Z2255,Z3854,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2479,Z4115,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3087,(R u65 Z239 65)⟩,⟨Z821,(R Z2089 u33 33),Z3596,Z821⟩,⟨(R u87 Z1210 87),(R Z2300 u61 61),Z3886,(R u87 Z1210 87)⟩,⟨Z1418,(R u56 (R u51 Z2654 51) 56),Z1418,Z1418⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),(R Z3200 u61 61),(R u65 Z446 65)⟩,⟨(R u87 Z960 87),(R u98 Z2148 98),Z3722,(R u87 Z960 87)⟩,⟨Z1273,Z2341,Z3931,Z1273⟩,⟨Z1441,Z2799,Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1513,(R (R Z2961 u123 123) u125 125),(R u1 Z101 1)⟩,⟨Z584,(R u98 Z1932 98),(R u63 (R u56 Z3273 56) 63),Z584⟩,⟨(R u87 Z1052 87),Z2228,Z3826,(R u87 Z1052 87)⟩,⟨(R u82 Z1334 82),(R u63 (R u39 Z2396 39) 63),Z4055,(R u82 Z1334 82)⟩⟩,⟨⟨Z175,Z1623,Z2997,Z175⟩,⟨(R (R Z666 u78 78) u79 79),(R u56 (R u39 Z2021 39) 56),Z3517,(R (R Z666 u78 78) u79 79)⟩,⟨(R u87 Z1156 87),Z2262,Z3866,(R u87 Z1156 87)⟩,⟨Z1398,(R (R Z2485 u111 111) u128 128),Z4124,Z1398⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3094 u59 59),(R (R Z298 u66 66) u78 78)⟩,⟨(R (R Z825 u78 78) u79 79),Z2102,Z3619,(R (R Z825 u78 78) u79 79)⟩,⟨(R u87 Z1216 87),(R (R Z2323 u111 111) u125 125),Z3903,(R u87 Z1216 87)⟩,⟨Z1426,(R u53 Z2706 53),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1838 98),(R (R Z3224 u125 125) u128 128),(R u65 Z452 65)⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3737,(R u18 Z983 18)⟩,⟨(R Z1282 u81 81),(R u14 Z2345 14),(R (R Z3964 u15 15) u79 79),(R Z1282 u81 81)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u56 Z2872 56),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1527,Z2966,(R u65 Z118 65)⟩,⟨Z598,(R u98 Z1943 98),Z3335,Z598⟩,⟨Z1076,Z2233,Z3831,Z1076⟩,⟨(R (R Z1367 u31 31) u59 59),Z2448,Z4064,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1631 u31 31),Z3010,(R u1 Z205 1)⟩,⟨(R u14 Z789 14),(R u56 Z2031 56),Z3578,(R u14 Z789 14)⟩,⟨(R u119 (R u87 Z1171 87) 119),Z2268,Z3875,(R u119 (R u87 Z1171 87) 119)⟩,⟨Z1403,(R u51 Z2598 51),Z4138,Z1403⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1793 u97 97) u103 103) u115 115),(R (R Z3119 u123 123) u128 128),(R (R Z348 u79 79) u103 103)⟩,⟨(R u82 Z910 82),(R Z2111 u97 97),Z3637,(R u82 Z910 82)⟩,⟨Z1239,(R Z2327 u125 125),Z3915,Z1239⟩,⟨Z1430,(R (R (R u53 Z2724 53) u55 55) u61 61),Z1430,Z1430⟩⟩,⟨⟨Z522,(R u53 (R u39 Z1855 39) 53),(R Z3228 u125 125),Z522⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),Z3756,(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z2358,(R (R Z3971 u15 15) u79 79),(R u18 Z1299 18)⟩,⟨Z1481,(R u56 (R Z2881 u55 55) 56),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1535,Z2972,(R u65 Z128 65)⟩,⟨Z615,(R u39 Z1969 39),Z3437,Z615⟩,⟨(R u82 Z1103 82),Z2247,Z3839,(R u82 Z1103 82)⟩,⟨(R Z1388 u95 95),Z2458,Z4076,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1654 u95 95) u128 128),(R Z3017 u114 114),(R u65 Z231 65)⟩,⟨(R u14 Z793 14),Z2064,Z3589,(R u14 Z793 14)⟩,⟨(R u56 Z1198 56),Z2275,Z3882,(R u56 Z1198 56)⟩,⟨Z1412,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4166,Z1412⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1810 34),Z3177,(R u65 Z434 65)⟩,⟨(R (R Z938 u17 17) u23 23),(R u34 Z2128 34),Z3686,(R (R Z938 u17 17) u23 23)⟩,⟨Z1264,Z2331,Z3923,Z1264⟩,⟨Z1437,(R u56 (R u53 Z2756 53) 56),Z1437,Z1437⟩⟩,⟨⟨Z548,Z1887,(R u63 Z3265 63),Z548⟩,⟨(R u82 Z1010 82),Z2200,Z3763,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),Z2369,(R (R Z3980 u15 15) u79 79),(R u82 Z1316 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2922,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u14 Z1503 14),Z2948,(R u65 Z28 65)⟩,⟨(R Z561 u79 79),(R u34 Z1916 34),(R u63 Z3270 63),(R Z561 u79 79)⟩,⟨(R u53 Z1043 53),(R (R Z2222 u111 111) u123 123),Z3803,(R u53 Z1043 53)⟩,⟨(R u82 Z1329 82),(R u63 Z2388 63),Z4049,(R u82 Z1329 82)⟩⟩,⟨⟨Z159,(R Z1552 u78 78),Z2992,Z159⟩,⟨Z663,Z2011,Z3495,Z663⟩,⟨(R u82 Z1119 82),Z2256,Z3858,(R u82 Z1119 82)⟩,⟨Z1394,(R (R Z2482 u111 111) u128 128),Z4121,Z1394⟩⟩,⟨⟨Z244,(R u98 Z1735 98),Z3091,Z244⟩,⟨Z822,Z2091,Z3614,Z822⟩,⟨(R u87 Z1211 87),(R Z2302 u61 61),Z3895,(R u87 Z1211 87)⟩,⟨Z1421,(R u51 Z2656 51),Z1421,Z1421⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1829 98),(R Z3201 u61 61),(R u65 Z447 65)⟩,⟨(R (R Z967 u81 81) u115 115),(R u98 Z2151 98),Z3726,(R (R Z967 u81 81) u115 115)⟩,⟨Z1274,(R u14 Z2342 14),Z3937,Z1274⟩,⟨Z1444,(R (R (R Z2800 u114 114) u117 117) u120 120),Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1515,(R (R Z2962 u113 113) u123 123),(R u1 Z102 1)⟩,⟨Z588,(R u98 Z1936 98),(R u63 Z3274 63),Z588⟩,⟨Z1057,Z2229,Z3827,Z1057⟩,⟨Z1341,(R u63 (R u39 Z2399 39) 63),Z4056,Z1341⟩⟩,⟨⟨Z177,(R Z1628 u31 31),Z2998,Z177⟩,⟨(R Z670 u79 79),(R u56 Z2025 56),Z3547,(R Z670 u79 79)⟩,⟨(R u119 (R u87 Z1159 87) 119),Z2265,Z3868,(R u119 (R u87 Z1159 87) 119)⟩,⟨Z1399,(R (R Z2486 u111 111) u128 128),Z4130,Z1399⟩⟩,⟨⟨Z300,Z1746,(R Z3096 u59 59),Z300⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2103,Z3620,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1222,(R Z2324 u111 111),Z3907,Z1222⟩,⟨Z1427,(R u53 Z2710 53),Z1427,Z1427⟩⟩,⟨⟨(R u14 Z471 14),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),(R u14 Z471 14)⟩,⟨(R u82 Z997 82),(R u98 Z2161 98),Z3738,(R u82 Z997 82)⟩,⟨(R Z1285 u81 81),(R u14 Z2348 14),(R (R Z3965 u15 15) u79 79),(R Z1285 u81 81)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u56 Z2875 56),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1528,Z2968,(R u65 Z125 65)⟩,⟨Z600,(R u98 Z1948 98),Z3337,Z600⟩,⟨(R u18 Z1077 18),Z2235,Z3833,(R u18 Z1077 18)⟩,⟨Z1369,Z2450,Z4068,Z1369⟩⟩,⟨⟨(R u1 Z206 1),Z1643,(R Z3013 u114 114),(R u1 Z206 1)⟩,⟨(R u14 Z790 14),Z2052,Z3579,(R u14 Z790 14)⟩,⟨(R (R u87 Z1176 87) u95 95),Z2269,Z3876,(R (R u87 Z1176 87) u95 95)⟩,⟨Z1404,(R (R (R u51 Z2615 51) u55 55) u59 59),Z4139,Z1404⟩⟩,⟨⟨Z400,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3120 u123 123) u128 128),Z400⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2112 u97 97),Z3639,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1248,(R (R Z2328 u111 111) u125 125),Z3916,Z1248⟩,⟨Z1432,(R (R (R u53 Z2726 53) u55 55) u61 61),Z1432,Z1432⟩⟩,⟨⟨Z541,(R u53 (R u39 Z1866 39) 53),(R Z3229 u128 128),Z541⟩,⟨(R u82 Z1007 82),(R Z2193 u59 59),Z3758,(R u82 Z1007 82)⟩,⟨(R u18 Z1303 18),Z2361,(R (R Z3972 u15 15) u79 79),(R u18 Z1303 18)⟩,⟨Z1490,(R u56 (R Z2883 u55 55) 56),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1539,Z2977,(R u65 Z129 65)⟩,⟨Z616,(R (R u39 Z1979 39) u55 55),Z3488,Z616⟩,⟨(R u82 Z1107 82),Z2250,Z3841,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2459,Z4077,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1655 u95 95) u128 128),Z3071,(R u65 Z233 65)⟩,⟨Z796,Z2067,Z3591,Z796⟩,⟨(R u56 Z1200 56),Z2276,Z3883,(R u56 Z1200 56)⟩,⟨Z1413,Z2647,Z4167,Z1413⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1813 34),Z3194,(R u65 Z437 65)⟩,⟨(R u87 Z948 87),(R u34 Z2131 34),Z3697,(R u87 Z948 87)⟩,⟨Z1265,Z2332,Z3924,Z1265⟩,⟨Z1438,(R u56 (R u53 Z2757 53) 56),Z1438,Z1438⟩⟩,⟨⟨Z554,(R (R (R Z1901 u97 97) u103 103) u117 117),(R u63 (R u56 Z3266 56) 63),Z554⟩,⟨(R u82 Z1011 82),(R (R Z2217 u111 111) u123 123),Z3784,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R Z2377 u78 78),Z4035,(R u82 Z1319 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
