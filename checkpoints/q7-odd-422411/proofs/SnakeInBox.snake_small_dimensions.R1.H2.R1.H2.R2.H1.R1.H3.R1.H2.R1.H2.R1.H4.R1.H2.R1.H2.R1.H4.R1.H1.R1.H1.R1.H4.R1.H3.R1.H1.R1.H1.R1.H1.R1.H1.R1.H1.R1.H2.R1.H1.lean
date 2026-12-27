import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123157785346106) (lf 141838208024582) (lf 141838208024582)) (lf 96218878664843) (lf 131405532684431) (lf 132507057856689)) (node (lf 5301723147) (lf 8855301943827497320592) (lf 16443482325) (lf 2072701)) (node (lf 118209782161559) (lf 136901614297269) (lf 999920078253867210) (lf 3522871)) (node (lf 1812127759) (lf 113812943986823) (lf 23757373539) (lf 3473791))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 101553310987325458780586000) (lf 134706483716307)) (node (lf 114908697059469) (lf 133602810945683) (lf 118211661586583) (lf 8658067577)) (node (lf 119307280490633) (lf 9150418326558640242840) (lf 121510733455517) (lf 3359055)) (node (lf 6510092317) (lf 14027399367) (lf 1044962122311188646) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 1071953480082866342) (lf 132505178546321) (lf 13724936103172250435636)) (node (lf 5570453523) (lf 12416622741) (lf 66526963769417) (lf 3350935)) (node (lf 6107127819) (lf 68723839311931) (lf 9298167940976408625308) (lf 3490139)) (node (lf 127005338443943) (lf 113813212455051) (lf 132506789159081) (lf 136349643374616))) (node (node (node (lf 95117487743115) (lf 2064508) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783081) (lf 1089990970954121427) (lf 66528305946681)) (node (lf 117108525703317) (lf 828762948696850582) (lf 136903761928345) (lf 3309861)) (node (lf 4093878299) (lf 12953518256) (lf 14967038159) (lf 3391859)) (node (lf 12416524455) (lf 15906513101) (lf 16175194343) (lf 1425454)))) (node (node (node (node (lf 9799024774) (lf 136351925076026) (lf 9799024774) (lf 9799024774)) (lf 95669055742090) (lf 8781650092566125297806) (lf 1085498367919587504)) (node (lf 96216999387275) (lf 32439284441139) (lf 1761367) (lf 14020102025498824900700)) (node (lf 963853893275631750) (lf 101717107875993) (lf 999919527894007962) (lf 3350935)) (node (lf 532509) (lf 127008023109831) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 1687630) (lf 92919001325703) (lf 92919001325703)) (lf 26941189316623) (lf 114912858316945) (lf 134156727894226)) (node (lf 114910844559497) (lf 133603213598867) (lf 999917878962077846) (lf 8658034801)) (node (lf 972861642219094152) (lf 32439015923739) (lf 139103322218709) (lf 3178833)) (node (lf 1417385) (lf 14564335817) (lf 66528037642343) (lf 95667712540696))) (node (node (node (lf 9597722763) (lf 1835104) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 1728595) (lf 139104664576213)) (node (lf 12013707411) (lf 30239992635415) (lf 123709622509769) (lf 3547567)) (node (lf 120407060603027) (lf 68723839311925) (lf 794719) (lf 3375457)) (node (lf 127005875364007) (lf 113263389532298) (lf 1117020816129196200) (lf 105563585773596))) (node (node (node (lf 112711552835723) (lf 136355683172466) (lf 112711552835723) (lf 112711552835723)) (lf 132504104607919) (lf 1089990970954113170) (lf 13872528070710125199416)) (node (lf 3691192343) (lf 31339772813337) (lf 9150593986187708924056) (lf 3326251)) (node (lf 86322065875085) (lf 1745101) (lf 106390194929471084095537232) (lf 3375481)) (node (lf 11879653513) (lf 15906480269) (lf 16040911023) (lf 117659958689846)))) (node (node (node (node (lf 9597689991) (lf 119859653066816) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 62127843434573) (lf 1990771)) (node (lf 113811198713999) (lf 63225878470707) (lf 12617996333166656897046) (lf 139104664527069)) (node (lf 5972893719) (lf 136902151184565) (lf 68725718605901) (lf 3178821)) (node (lf 794649) (lf 963883583378350214) (lf 1612345298024710182) (lf 105562780467216))) (node (node (node (lf 110512261177481) (lf 138552290541646) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899384334) (lf 132506252353743) (lf 133605831098546)) (node (lf 936845489248256140) (lf 1089973376486105234) (lf 66526426882133) (lf 8657969217)) (node (lf 972878684850651272) (lf 1414162721943142426) (lf 139103322218653) (lf 3408215)) (node (lf 1368103) (lf 14564270217) (lf 136905372803303) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 1884262) (lf 10403045515) (lf 10403045515)) (lf 62126769446959) (lf 63227757748243) (lf 136905641074869)) (node (lf 14161207443) (lf 1396146124410372118) (lf 119311441666201) (lf 3408159)) (node (lf 120409073868947) (lf 1581121) (lf 6376054863) (lf 3309923)) (node (lf 1035923583082487942) (lf 6241755211) (lf 68727060930605) (lf 126454307012636))) (node (node (lf 918820095555379338) (lf 132503030833297) (lf 6241853525) (lf 136905641238713)) (node (lf 5838659603) (lf 31339772715033) (lf 12765570287955624935450) (lf 3522863)) (node (lf 990878240020267148) (lf 56630687899719) (lf 123709890961617) (lf 3219847)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 13577380161132188991568) (lf 1490998)))) (node (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 62127843434513) (lf 1666395641519816786)) (node (lf 927837190414786698) (lf 102816619602099) (lf 119311441748119) (lf 16980476124)) (node (lf 101715094462601) (lf 136902151184537) (lf 123709890977997) (lf 3342661)) (node (lf 1946361873) (lf 1646665) (lf 131407143526599) (lf 123154966773776))) (node (node (node (lf 900812294652502150) (lf 138552827412566) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 123709085556881) (lf 68727329415253)) (node (lf 3422740499) (lf 7852236853) (lf 66526426882121) (lf 3227907)) (node (lf 50031738724379) (lf 12550815898) (lf 8265136760400524181660) (lf 3539287)) (node (lf 56628540203047) (lf 50033081294923) (lf 136904835915945) (lf 126454038577176))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 91882494649641645356941328) (lf 133605361361107) (lf 1117027414004367540)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 136903762026649) (lf 3522847)) (node (lf 981886983818403986) (lf 12953518256) (lf 15101321431) (lf 3309929)) (node (lf 3825541159) (lf 14832738507) (lf 139104127393965) (lf 136349911810076))) (node (node (lf 3154255887) (lf 132504104607889) (lf 14295916693) (lf 136905574121656)) (node (lf 100615582834835) (lf 66524816023593) (lf 121510733439131) (lf 3408183)) (node (lf 120956816359564) (lf 12027736546106405347334) (lf 123709958095056) (lf 3359103)) (node (lf 32438747488267) (lf 131405666967755) (lf 132507192074449) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 8781650092566125297862) (lf 132507057660081)) (node (lf 3154239495) (lf 8855301943827497287824) (lf 14832803989) (lf 70926889558077)) (node (lf 118209782145171) (lf 106115288719529) (lf 8191345281055680184474) (lf 3391803)) (node (lf 1288081172219478030) (lf 127008023060679) (lf 1884387) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 119860592590926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 101553901350691461164236816) (lf 134706483716275)) (node (lf 114908697059465) (lf 102816619585683) (lf 999917878962176198) (lf 8658067569)) (node (lf 119309428007061) (lf 9150449853405299277976) (lf 139103053766861) (lf 3457359)) (node (lf 4362280977) (lf 14564270279) (lf 1071984270166769830) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 1071953480082866318) (lf 132506252353681) (lf 139104933028083)) (node (lf 82814444134824463330082835) (lf 16443187381) (lf 123709622509781) (lf 3449251)) (node (lf 6107389979) (lf 33539064504349) (lf 1826911) (lf 3539291)) (node (lf 100616656707719) (lf 120410282221707) (lf 136904835670185) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 133057014022256) (lf 112709673787531) (lf 112709673787531)) (lf 97318524493969) (lf 981902380739747986) (lf 70926620893241)) (node (lf 954862087250813074) (lf 101167352037526) (lf 9150593986187843240136) (lf 3326245)) (node (lf 6241361947) (lf 178126521466952) (lf 1843297) (lf 3424627)) (node (lf 11342766217) (lf 14027432077) (lf 16175194319) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 102266125508746) (lf 8781650092566125265038) (lf 1085498367919390896)) (node (lf 113809185431691) (lf 63225610018867) (lf 48934106587207) (lf 14020102025498824900668)) (node (lf 963870386017198226) (lf 136901614297257) (lf 1810525) (lf 3375425)) (node (lf 794653) (lf 118211393151111) (lf 1612345848116297798) (lf 95667175669776))) (node (node (node (lf 110511187370119) (lf 131955220676686) (lf 110511187370119) (lf 110511187370119)) (lf 25841409253391) (lf 123709085573321) (lf 134156727894194)) (node (lf 792713258540826760) (lf 837769598330101906) (lf 999917328870719638) (lf 8658034785)) (node (lf 972878684850667668) (lf 1414163272303001642) (lf 123709890928797) (lf 3244369)) (node (lf 1482921) (lf 15638077641) (lf 66528037642313) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (lf 62125695688749) (lf 50033618231379) (lf 139104664576181)) (node (lf 14161191059) (lf 1396146674501828646) (lf 136904298930391) (lf 3383707)) (node (lf 102814874558603) (lf 68723839311917) (lf 6376087639) (lf 3490145)) (node (lf 127005338427527) (lf 119860459298954) (lf 1117024664621220008) (lf 113260167282716))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 1744981) (lf 13872528070710125068344)) (node (lf 5838675991) (lf 66524279136309) (lf 50033349713947) (lf 3440943)) (node (lf 121506572230805) (lf 14228750536) (lf 123710025212121) (lf 3424633)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 16040714415) (lf 119858981978166)))) (node (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 53331750412361) (lf 64329148555315)) (node (lf 113811198697611) (lf 63225610002451) (lf 12617996333166656798742) (lf 139104597410012)) (node (lf 5973155865) (lf 136901614280857) (lf 68725718605853) (lf 3195205)) (node (lf 532497) (lf 1035941177416278150) (lf 131407277777123) (lf 113259361976336))) (node (node (node (lf 110512261243017) (lf 119861129461846) (lf 110512261243017) (lf 110512261243017)) (lf 1360112928808026126) (lf 123709085573265) (lf 2007157)) (node (lf 936845489248256136) (lf 7852171315) (lf 48934106603545) (lf 8657838145)) (node (lf 1269787) (lf 102816351084699) (lf 139103053717661) (lf 3424599)) (node (lf 30239724216359) (lf 15638012041) (lf 132506789404873) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 12470512451469814947858) (lf 139104664330421)) (node (lf 12013756563) (lf 101717107957927) (lf 136903762043033) (lf 3440927)) (node (lf 120409073868939) (lf 4362575929) (lf 778327) (lf 3342691)) (node (lf 1035927981128999046) (lf 6241787981) (lf 139104396091597) (lf 1277980))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 14564368595) (lf 136905641107641)) (node (lf 3691175943) (lf 66524279136297) (lf 12765570287405265141786) (lf 3244337)) (node (lf 120956816408724) (lf 56630687948871) (lf 1013431976714764496) (lf 3375485)) (node (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 13577380161132188991536) (lf 131953610063926)))) (node (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 62128917192781) (lf 1666395641519816754)) (node (lf 927837190414786694) (lf 100617462112403) (lf 122610110881943) (lf 25636634718)) (node (lf 119307280507017) (lf 136901614182553) (lf 139103322218715) (lf 3211591)) (node (lf 4362313753) (lf 5973286983) (lf 131407143526567) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 123159932829786) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 132505178579089) (lf 68727329415221)) (node (lf 5570224147) (lf 12416622771) (lf 48934106505241) (lf 3285391)) (node (lf 3959644179) (lf 12550750362) (lf 9298167940976811344028) (lf 3359067)) (node (lf 56628003266567) (lf 50033081278475) (lf 128108608430249) (lf 1245208))) (node (node (node (lf 13624500363) (lf 1966192) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 120410819158163) (lf 1135041812513849524)) (node (lf 86321931657363) (lf 828762948696850582) (lf 136904298930377) (lf 3178789)) (node (lf 981886983818403978) (lf 12953518256) (lf 15101321423) (lf 3375473)) (node (lf 3825606697) (lf 15906480331) (lf 138554573168844) (lf 138548935098396))) (node (node (lf 5301739535) (lf 7084346957107568115856) (lf 14832836821) (lf 136905573990584)) (node (lf 118207768879251) (lf 66524816023577) (lf 121510733373595) (lf 3424567)) (node (lf 221207) (lf 12027736550504451858438) (lf 123709958062288) (lf 3383707)) (node (lf 1342097980676988938) (lf 131405666967751) (lf 132507192074417) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 8191291231262545068174) (lf 132506789224625)) (node (lf 5301723143) (lf 8855301943827363070096) (lf 16443416725) (lf 68727329366109)) (node (lf 118209782145159) (lf 106115288719513) (lf 999920078253867162) (lf 3522875)) (node (lf 237593) (lf 118210990497927) (lf 16242229475) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 1062946280693907596) (lf 123709085573325) (lf 134706483585203)) (node (lf 114908697043081) (lf 133603213631667) (lf 999917878962176150) (lf 8658067553)) (node (lf 119309428007049) (lf 1531963) (lf 121510733389981) (lf 3490127)) (node (lf 6510092305) (lf 15638012103) (lf 1071983720075411622) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 1071953480082833550) (lf 8855378520966094717072) (lf 136905641320661)) (node (lf 10134659219) (lf 16443154581) (lf 136903762043093) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 68723570860077) (lf 6510338139) (lf 3244381)) (node (lf 127005875314855) (lf 120410416439435) (lf 1117024664621465768) (lf 100066027552796))) (node (node (node (lf 95118293049483) (lf 136355548954736) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849705) (lf 1089988771796639890) (lf 66527500640313)) (node (lf 954862087519248530) (lf 100617260679318) (lf 8265118743802991411352) (lf 3162411)) (node (lf 6241624093) (lf 1679561) (lf 6510321753) (lf 3342709)) (node (lf 15637749927) (lf 15906611405) (lf 16175194287) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 113262583201856) (lf 1543626759) (lf 1543626759)) (lf 102266259726474) (lf 8781650092016033906830) (lf 1085498367650955440)) (node (lf 96216999387271) (lf 63225878454323) (lf 48934106587159) (lf 14020102025498824769596)) (node (lf 963870386017198214) (lf 136901614297241) (lf 68725987057755) (lf 3522881)) (node (lf 204817) (lf 127007486173319) (lf 1612345848116297766) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 133054732320846) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417126) (lf 132505178595529) (lf 134156727763122)) (node (lf 936828446616682632) (lf 1089973376620331187) (lf 1777753) (lf 8658034753)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 139103322218701) (lf 3162451)) (node (lf 1482925) (lf 14027399305) (lf 66528037642281) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 136354475212896) (lf 11476770955) (lf 11476770955)) (lf 62125695688745) (lf 63228026216531) (lf 139104933028053)) (node (lf 10403111059) (lf 1396146674501828630) (lf 123709622509721) (lf 3391763)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 6376087631) (lf 3514795)) (node (lf 127005875298439) (lf 119860593516682) (lf 1941613) (lf 119857237147676))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 6241820755) (lf 13872528070709319761976)) (node (lf 47832447000599) (lf 35737953558553) (lf 12765570287955625001034) (lf 3457327)) (node (lf 121506572181645) (lf 1630279) (lf 123710025212113) (lf 3449251)) (node (lf 12416524425) (lf 1695823) (lf 1080995317645164718) (lf 123157516910646)))) (node (node (node (node (lf 11208302727) (lf 126456722931776) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 62127843434569) (lf 64329148424243)) (node (lf 113811198697607) (lf 11289668611578937106450) (lf 12617996332616565440534) (lf 16980541676)) (node (lf 101715094462613) (lf 106115288604825) (lf 105181121531399715324264476) (lf 3227973)) (node (lf 794641) (lf 1035945575462789254) (lf 128108608643271) (lf 117657408552976))) (node (node (node (lf 900803498022609030) (lf 1753174) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318524510375) (lf 132505178595473) (lf 68727597867123)) (node (lf 936845489248239752) (lf 4094107701) (lf 66526963769431) (lf 3162371)) (node (lf 3959660571) (lf 102816283967642) (lf 139103053652125) (lf 3473751)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 132506789404841) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 62126769446953) (lf 120410953392339) (lf 1135043461982863572)) (node (lf 14161240211) (lf 101717107957911) (lf 136904298930389) (lf 3473695)) (node (lf 837755303000948874) (lf 4362543153) (lf 778319) (lf 3424615)) (node (lf 1035927981531652230) (lf 7315529805) (lf 139104396091565) (lf 131951865233436))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 14832804051) (lf 136904835801273)) (node (lf 5838659591) (lf 66524279136281) (lf 122610379350227) (lf 3309875)) (node (lf 120956816408716) (lf 47834057990151) (lf 1013431976714764496) (lf 3391869)) (node (lf 1400875) (lf 12322848423588720590862) (lf 13577380161132188794928) (lf 136351656640566)))) (node (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 62127843418129) (lf 1666395641519685682)) (node (lf 927837190347636870) (lf 133602945179827) (lf 119311441649815) (lf 1958111)) (node (lf 119309428007063) (lf 7084382990303170461848) (lf 123709890977949) (lf 3342663)) (node (lf 4362313745) (lf 7047028807) (lf 1071984270166999238) (lf 1179664))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 131403384971431) (lf 132506252353737) (lf 68727597867093)) (node (lf 3422773267) (lf 12148170901) (lf 66526426882073) (lf 3293443)) (node (lf 6107127827) (lf 102816283967642) (lf 9298167940976811278492) (lf 3391835)) (node (lf 100617059377319) (lf 1486230763086635018) (lf 136905372803273) (lf 131951596797976))) (node (node (node (lf 7453250302387237781643) (lf 1982578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 133605361377491) (lf 1135043461982617780)) (node (lf 117108257235091) (lf 101167352135846) (lf 123709622395033) (lf 3227941)) (node (lf 981886983751221386) (lf 1581240) (lf 14967070935) (lf 3457393)) (node (lf 7046897705) (lf 13758980237) (lf 131957301805228) (lf 105564793733166))) (node (node (lf 43433863553039) (lf 8855301943827497320616) (lf 16443449557) (lf 136904768684216)) (node (lf 100615582834823) (lf 106115288719541) (lf 122610245066907) (lf 3473719)) (node (lf 221199) (lf 118211393167559) (lf 123709823844560) (lf 3408255)) (node (lf 1342104577746755594) (lf 131405532717255) (lf 132507191877809) (lf 117660227125306))))) (node (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 102266259734699) (lf 8781587041621250719886) (lf 1085498367919587536)) (node (lf 5301985295) (lf 1466419) (lf 9003002018649834406036) (lf 68727329366077)) (node (lf 819738705199775878) (lf 136902151184567) (lf 999920078253801626) (lf 3277117)) (node (lf 237585) (lf 127007083520135) (lf 1982691) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 126457662455886) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 132505178595533) (lf 133605898215603)) (node (lf 114910844559501) (lf 133602945163411) (lf 972895731106496662) (lf 8658067521)) (node (lf 828746454143238280) (lf 33539064422427) (lf 139103053766813) (lf 3539279)) (node (lf 160532187676712) (lf 13490512009) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 1071952929991475342) (lf 8855446076609772716176) (lf 136905641320629)) (node (lf 10403094675) (lf 1499191) (lf 119311441764505) (lf 3514795)) (node (lf 102814874558611) (lf 68723570860061) (lf 6510338127) (lf 3318163)) (node (lf 100617059360903) (lf 119860593524939) (lf 1080992019110232232) (lf 102265050841116))) (node (node (node (lf 112710479093899) (lf 138554572243056) (lf 112710479093899) (lf 112710479093899)) (lf 106114751783057) (lf 1089990970819895442) (lf 13872528070710125199448)) (node (lf 1237015) (lf 1515577) (lf 9150562459341049888920) (lf 3309867)) (node (lf 51131384569877) (lf 1745097) (lf 6510321745) (lf 3252619)) (node (lf 12416589993) (lf 14832738445) (lf 16040911055) (lf 113261912113206)))) (node (node (node (node (lf 4764852231) (lf 117660629778496) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 1712209) (lf 1085497268139327664)) (node (lf 113809185431687) (lf 32439284424723) (lf 12617996333166656897094) (lf 14020102025498287898684)) (node (lf 963870385950048390) (lf 106115288703129) (lf 53332555816989) (lf 3547567)) (node (lf 532505) (lf 127008023044231) (lf 1612345848116068390) (lf 102264245534736))) (node (node (node (lf 110511187435657) (lf 136353267253326) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417102) (lf 114912858284177) (lf 1099011914909499570)) (node (lf 7674638247921714299016) (lf 1089971177462849682) (lf 53332287348821) (lf 8657969249)) (node (lf 972878684850667656) (lf 1414163272302936090) (lf 123709890863261) (lf 3359063)) (node (lf 12081004712) (lf 15638143177) (lf 13282196226605859799080) (lf 105563317338136))) (node (node (node (lf 13624254603) (lf 138553498501216) (lf 13624254603) (lf 13624254603)) (lf 35737416622097) (lf 50033618214931) (lf 139104933028021)) (node (lf 12013723795) (lf 1396146674501730326) (lf 136903762043081) (lf 3244315)) (node (lf 120409073885339) (lf 95509714830349899516968988) (lf 778331) (lf 3162467)) (node (lf 819750800968704134) (lf 1679437) (lf 68727060930637) (lf 123155772080156))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 7852433491) (lf 136905641238745)) (node (lf 3691175955) (lf 66524816023607) (lf 12765570287955625000986) (lf 3506479)) (node (lf 86321998758028) (lf 47834058006599) (lf 123710025179345) (lf 3187075)) (node (lf 15637881001) (lf 43435743043599) (lf 1974385) (lf 126456051843126)))) (node (node (node (node (lf 10134610055) (lf 1572928) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 62128917192783) (lf 63228563054643)) (node (lf 927820697673220230) (lf 11289920815357093109778) (lf 119311441748167) (lf 16980541660)) (node (lf 119307280507029) (lf 136902151184553) (lf 123709890978005) (lf 3293509)) (node (lf 794689) (lf 1035945575865442438) (lf 128108608643239) (lf 119856431841296))) (node (node (node (lf 900812294115631238) (lf 136353804124246) (lf 900812294115631238) (lf 900812294115631238)) (lf 131403519221931) (lf 132506252353741) (lf 66528306159701)) (node (lf 1204243) (lf 7852204085) (lf 53332287348761) (lf 3187075)) (node (lf 6107144219) (lf 12550815914) (lf 9298167940976811344076) (lf 3490135)) (node (lf 30239724199943) (lf 1663051) (lf 136904835915977) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 62126769446929) (lf 133605092925651) (lf 1135043461982863540)) (node (lf 14161436819) (lf 101717107859607) (lf 123709622493337) (lf 3490079)) (node (lf 981870491076804746) (lf 11806492703664571351088) (lf 15101321435) (lf 3457383)) (node (lf 1384489) (lf 14027432139) (lf 132507057627309) (lf 133051376877596))) (node (node (lf 1171471) (lf 132503030800529) (lf 16443416787) (lf 136905574121688)) (node (lf 5838921751) (lf 66524816023605) (lf 121510733439179) (lf 3359031)) (node (lf 990878240020267148) (lf 12027664488512367419398) (lf 123709958095064) (lf 3416479)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 13577380161131920359472) (lf 138550679928886)))) (node (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 62128917192777) (lf 1666395090623021106)) (node (lf 1187857) (lf 133603213615283) (lf 122609976631447) (lf 1949918)) (node (lf 101715094446217) (lf 9150449853405433594024) (lf 139103053766869) (lf 3162443)) (node (lf 6509797393) (lf 5973352521) (lf 1071984270166999206) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 1785946) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 123709085524113) (lf 68727597867061)) (node (lf 5570256915) (lf 16443154611) (lf 66526963769429) (lf 3326211)) (node (lf 3959644171) (lf 35738222026781) (lf 9298154428528259072156) (lf 3440987)) (node (lf 96218610196615) (lf 120410416455883) (lf 136905372803241) (lf 133051108442136))) (node (node (node (lf 86321394720907) (lf 2031736) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 133605092909203) (lf 2039929)) (node (lf 99516339658901) (lf 101167352135830) (lf 136904298930329) (lf 3260709)) (node (lf 1286173) (lf 1581232) (lf 14967070927) (lf 3482023)) (node (lf 11879653543) (lf 14832771277) (lf 138554371571884) (lf 119858445107246))) (node (node (lf 3154239499) (lf 8855234388183685070992) (lf 14564368533) (lf 1121530463204868280)) (node (lf 118207768879239) (lf 101717107974297) (lf 120410684874907) (lf 3506487)) (node (lf 188431) (lf 127007486189767) (lf 1859683) (lf 3441023)) (node (lf 102816082665643) (lf 113813078204559) (lf 132507057856721) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7612982570fb9 0x1f743c582510f21 0x1f761d4836a8f17 0x21b620683a10811) (w 0x1baa437c079045d 0x16a442648718eda 0x1b243864873908e 0x21d609983388e1b)) (q (w 0xdaa3b5c76d0ed5 0x16a433344d189a2 0x20f40a1880290ef 0x1b2c3bc869a90f3) (w 0x21ee3bd87688d97 0x1de23a4c77b0e91 0x1b143ab487d8ef6 0xb940f082de90ff))) (q (q (w 0x21f643e87689103 0x21ec37b48838d36 0x21ee1d585ca8def 0x102a442c1e50b95) (w 0xf5c3ee4887802e 0x1d6a445c40b1113 0x223e3bc888d8ef6 0x10a6214842f06d5)) (q (w 0x1b62448c3c106d5 0x6e411648938d92 0x225e0fa833a912b 0xb8a44cc22f0266) (w 0xcda44dc0fd038e 0x1e0c34d489d854a 0x1a6c3648784913f 0x3fc25446d98db2)))) (q (q (q (w 0x222e445840c9143 0x65c451c1930f31 0x229e0e585a2914b 0x102a454c2a90011) (w 0xd041ab48ab8866 0x22be161865c915b 0x12a2458c0150071 0xaaa459c3a10752)) (q (w 0x87434a48b58576 0x1aec36f81a6916f 0x204c28d881e8d77 0x11cc44446df9022) (w 0x141c28285770af2 0x1d9c38a48898aae 0x1d161b187450e2b 0x1b9635b86e503f5))) (q (q (w 0x6ba45cc6430c59 0x81400448bb861e 0xce419d82a3117b 0x2306218857a917f) (w 0x1d2a461c309024d 0x1d7c391474b8e9a 0xca619482d08e47 0x15ea462c27506c1)) (q (w 0x1d3439248c7887a 0x1bea464c6ef0e4b 0x52c00446c38d86 0x1cea466c1471197) (w 0x1ddc381473b8ef6 0x233e353884e8e07 0x1b6a39dc73b0ee5 0x1c62372c1a70dca))))) (q (q (q (q (w 0x234637183630d82 0x14a4469c42b06d5 0x23562bb857b0a5a 0x234a46bc3890805) (w 0x1dfc34d48d38a32 0x14b421285788eff 0x235426e84d706d6 0x14a41b548d98ab6)) (q (w 0x8841af48db8a5a 0xc5445d48dd8d32 0x134626384d09177 0xef246fc1c90481) (w 0xd8c38886b70e3e 0x1c7e22e84a2877b 0xb3a470c6c50dd9 0x1c0ac48e385ce))) (q (q (w 0x10941b5415982b6 0x239626e84d702b7 0xcb2473c5770af2 0x1b1c37f48e9850e) (w 0x1cce3b687328dff 0x1dec39748eb8da6 0x1b0c369472f8ed2 0x23be066810e91db)) (q (w 0x1a6c376875f0f01 0x1bc23afc2310ddb 0x96c1af46f18d92 0x23ce0e482e491e3) (w 0x1fd2291c52306d5 0x23d63f687e9096a 0x1b5a47bc7770ee9 0xbbc42646c78d8e)))) (q (q (q (w 0x6ba36bc7ed1026 0x1b0437148f984b6 0x14412346c1834e 0x23ee321867a8dc7) (w 0xcda47cc26111f1 0xf2247ec33900ae 0x17ac34f48ff87b2 0x240e134835a9203)) (q (w 0xb4419687030df1 0x241e1518008920b 0x1c82484c55b0d3d 0x10f446d477b8ef6) (w 0x24363bb873c9217 0x1a8440e490f8e62 0x190c33b49118d4e 0x1a94350884c9227))) (q (q (w 0x1aa4357884c922b 0x204c355881c922f 0x1acc356884c9233 0x16d42d149199232) (w 0x21c437d491b8382 0x21c6137835e8df7 0x247e17e891d835e 0xdaa490c35d0606)) (q (w 0x10942bc840307b2 0x24961e285009247 0x249e0e485e90b45 0x20f2494c1c9048d) (w 0x1f6a495c855089a 0x163a496c341067e 0x1b8c19d492f8b52 0x392371c69d040a)))))) (q (q (q (q (q (w 0x5ae063848302d6 0x3922a4c5491091 0xeac2e44931857a 0x1e0a499c60b0c12) (w 0x1aac43247838e9a 0xcda48bc9171096 0xa8c16f49358532 0xebc306493781f2)) (q (w 0x1b143ae49398752 0xd9c1b484468ebb 0x24f61c6840a9277 0x24fe0d481ad0641) (w 0xcdc19d80d3055d 0x1d8e3b687629283 0x2aa4a1c3d70795 0x177a4a2c04d00a6))) (q (q (w 0x251e306860907c2 0xd941f085c90c19 0xc7a4a4c9330bbe 0x14224a5c1a9035a) (w 0x20f247fc50511fe 0x1be24a6c7eb0372 0x19b237cc7610eee 0xaec19c494f8ed2)) (q (w 0x254e0f381ae92a3 0x2556122824703fe 0x1b6c4abc76f0d69 0x1d824acc1a70002) (w 0x1be416647618eee 0x256e1d880368df3 0x257642f82ef102d 0x1ad635b86b50001)))) (q (q (q (w 0xd6a35bc3a10729 0x102a4afc2090432 0x18d430e4961803e 0x103435b840892c7) (w 0x91410c820a8d6f 0x11d42a04965848e 0xbb417787c08a83 0x25a6216836a92cf)) (q (w 0x1642364c6c90e09 0x1b1437e47058372 0x1c8644687208d8b 0x148a446c6330d2d) (w 0x11f432c451f8a3e 0x25ae0ef82428a47 0xcb2362c6c50ead 0x90c3f047578522))) (q (q (w 0x25be181835a92db 0x1a62301c6030bb9 0x1dbc39649718902 0x145c469472d8e22) (w 0x25ce2bb857b11a7 0x1e7a4bac4310ae5 0x9443f1c7e3049e 0x1e2c3f14977844e)) (q (w 0x25e617a881c8fc7 0x25ee2f585e703a9 0x12ac25283a30725 0x13241be84a892fb) (w 0x260622e850892ff 0xb7a3aac76d0ea9 0xe24206476d8562 0x179c46b49838bce))))) (q (q (q (q (w 0x261628c836a91af 0x100a4c3c47b06d5 0x6b4142498986fa 0x26361eb83c89317) (w 0xdaa4c7c47d06d5 0xdaa4c8c47d0762 0x12aa4c9c4c30992 0x136c1b549958716)) (q (w 0x26660d48322932f 0x196a4cdc47506d5 0x267633b867d0586 0x19aa4cfc5171309) (w 0x6a414049a1897a 0x1b1416742818506 0xaec18e42838b1e 0x19ec0f785c68d8b))) (q (q (w 0x7ac33e49a38cee 0x56a4d3c1e7134b 0x7840e8415b8856 0x26ae17289a985be) (w 0x26b621584251335 0x26be2bd83fb0945 0x6ac0d6827f06bd 0x44ab87109363)) (q (w 0x22d41ae471186c6 0x26ce2f4858292af 0xa26144828f12b1 0x18aa032c06502dd) (w 0x11d42bb49b59366 0x79c19049b7894a 0xdaa4dcc35f06ba 0xa94172443d887a)))) (q (q (q (w 0x15ec1ef85769377 0xd941b484e7137b 0x27062ee8692937f 0xcf24e1c0170011) (w 0x23440d3433d854a 0x27162f0858291a3 0x271e2bc83a90aed 0x207a018c03106d5)) (q (w 0xe424e4c6a50d66 0xda429e49cb8746 0x1344450453b8a76 0x228624086288a7b) (w 0x19ea4e6c51b0d2d 0x14124e7c67703de 0x18c24e8c50907b2 0xa6c16f49d3854a))) (q (q (w 0x275e3bb86d093ab 0x19aa4ecc4390af1 0x18d443ec69b10fa 0x2776486877c93b7) (w 0x277e1dc83bb0e21 0x27861d583a10b45 0x141428080590791 0x27961f285de93c7)) (q (w 0x18324f3c2750c11 0x275c39e49e98b62 0xd8c38a872a8e7b 0x112c38844218842) (w 0x135c1b54715889e 0x13544cb472b89ba 0x10f621b843c932f 0x1834303822113c9))))))) (q (q (q (q (q (q (w 0x279610081ae93af 0x27ae0e581c10012 0x1e9a4f6c2bf066d 0xe24f7c787030e) (w 0x27c605a80b10022 0x27ce2b083890955 0x25ae2f5896b048d 0x18aa0f6c1ed006d)) (q (w 0x1bfc39b49f5854a 0x1cda4fbc2cd0dff 0x124c3c1c69b0f06 0x27ee3be869a93f3) (w 0x27f60e1830905c5 0x1a6c3ba87770ef9 0x1c641b147758d12 0x17fe2ff86768e33))) (q (q (w 0x1d263bc87490ad1 0x27e239bc74d0e6d 0x1b243c2477981ee 0x27e634d83310efb) (w 0x1c024ffc8bb06c1 0xb343c287018e1e 0x3b417a870f8d36 0x128c00f84a49403)) (q (w 0x102400d84029407 0x281e0f78360940b 0xb42504c4311409 0xe4c2514a0b8e02) (w 0x28141ca4a0d9406 0xe542034a0f8806 0x268a508c69d0ac2 0x740e84a138996)))) (q (q (q (w 0x285e16e82df142b 0xb7416f81ab1429 0xf941f08572942b 0x223e447869a9433) (w 0xb9250dc30305b9 0x19f250ec5a5003e 0x287e2dc859f03c2 0x18aa510c1c50b3d)) (q (w 0xe42511c647053a 0x28962ce859f0042 0x1692513c38d0b49 0x19da442c59d110a) (w 0x190c3494a298b62 0x28b60f285c69457 0xd8a517c14309e1 0xafc32e47178e2e))) (q (q (w 0x2832518c6290c62 0x1d2434d4a338996 0x1cb639683628e93 0x14223a0c74d0e81) (w 0x1df434d474d82a6 0x28d607b82cc8efb 0x283251bc0e1090d 0x1df41964a398986)) (q (w 0x1a6c4ee84ee8efb 0x15e423d857a93bb 0x25d62ad89749477 0x128a51ec5a70ccd) (w 0x16c43034a3f8712 0xb7c00e82dc9483 0x2916183867a9487 0x24c2458c1e31161))))) (q (q (q (q (w 0x15744c049318192 0x235e2b088d69303 0x21da3f1c3510fc5 0x157c49248778d52) (w 0x26562b08994924b 0x28224bfc55912fd 0x3f44fe4a098ab6 0x23562ad88d493fb)) (q (w 0x248a523c52b0aed 0x1af4000492386ca 0x1afe35f80008d7b 0x30a000c6b90001) (w 0x1b6c0d340c38d9a 0x1b3636e81a68d73 0xd8a0d3c6e1034d 0x1e1434d43638e26))) (q (q (w 0x1a6e3c0869a8db7 0x1d3a061c7770185 0x1dc41b146dd8ede 0x63b3800086c7) (w 0x1af2366c7670d99 0x1d1c38b46bd8e8e 0x1ba638486e88dc3 0x180a35fc7090d7d)) (q (w 0x178c504460387c2 0x1c4e35388ac8e13 0x1b8238bc5530ef1 0x22d23a3c4b90962) (w 0x540e8474f85aa 0x1dbe1f2860a8ecf 0x8221cfc39f11a1 0x3444d5477180ae)))) (q (q (q (w 0x35419c4777800a 0x1e0635e86f48ef3 0x22823c2c255034d 0x11dc31848a188ea) (w 0x178434f48ad8c56 0x100c02a83ca9357 0x8842ef4a098816 0x28a22efc6070c1a)) (q (w 0xdbc3884a498c8a 0x24344fd4a4b86ea 0x293e0688462949b 0x1d4a528c0d708c5) (w 0x14bc4ec4a538d7e 0x295e13781ae94ab 0xb7252cc4490c59 0x297633c8a5b8b2e))) (q (q (w 0xd6a4ebc5b113ad 0x4140044a5f85ce 0xe3c2554a618206 0x299626a8a4894c7) (w 0x6ba533c2e706b9 0x22534c311062e 0x9d40d74a6b8032 0x29be1b789de94db)) (q (w 0x294c2c04a7186ea 0x29ce07e800894a7 0x17462e885cf11a1 0x2892468c64d0d2d) (w 0x144c2774a758b62 0x35c3bb4a77826e 0x4cc14383388eef 0x29ee3b1873e94f3)))))) (q (q (q (q (q (w 0xd7a53ec30506b9 0x31c0714a7f8492 0x114a540c17902ea 0x105c3a444538e5a) (w 0x14cc29a836a8e5b 0x17dc0ed86688e93 0x3442334a838b5a 0x1672542c4a90946)) (q (w 0x2a1e1c185e10b66 0x181a544c27906bd 0x1822545c3a50742 0x18a2304c60b0756) (w 0x18aa546c64908ae 0x7141714a8f8c96 0xf4c1e883f09523 0xd942d985de9527))) (q (q (w 0x3440044a958bc2 0x2a6613981ae952f 0x298a1eec3dd0159 0xe0c2514a63820a) (w 0x16941d2859e9537 0x2a7e0d481ce953b 0x285632e88af1429 0xcea550c38f0951)) (q (w 0x3542324aa38296 0x10f42bc4aa58a0e 0x2aa61b9848e954f 0x11943bcc0d70ef1) (w 0xbe412a83569557 0x1a3431f863d0ba2 0x173c2f84aad8d1e 0x2a9c2618576955f)))) (q (q (q (w 0xe845424ab18ab2 0xe0c5424ab386ce 0xf242834ab586ce 0x2ade15282dc8793) (w 0x4bc09880c501c9 0x1494290836a818b 0x2ae61c284a88a43 0xd6a55dc31906b9)) (q (w 0x840e74abd860e 0xac255fc59f0b3a 0x2b0617282e30576 0x12524ebc5e113ad) (w 0xdaa228c45101e2 0x13141b54ac38b7a 0x16dc2ce44c5899e 0x138426c836a958b))) (q (q (w 0x2b2618c8360958f 0x16c451484811339 0x11ec1ef87dc9453 0x2a9655285008fbb) (w 0x73a565c3190cf9 0x168400e81e105ae 0x193c34b4acd8952 0xd9c1d5899c959f)) (q (w 0x1dfc3b1861895a3 0x2b562d3858e95a7 0xc0433d4ad78cee 0x2b6e18581ae95b3) (w 0x4ba56ec30b0cf9 0x193c0d74adf805a 0x171c0d5865a95c3 0x2b962ac8a8495c7))))) (q (q (q (q (w 0x1e0e3c1844d1551 0x183a554c64715b1 0xf7c1b54ad984e2 0x2ba6152833895cf) (w 0x2bae323829f0c59 0x1a52576c06b0155 0x175434a4aef8c86 0xdac2e98a2a95e3)) (q (w 0x18a4528862a95e7 0x179c1c4859c94a3 0x100c1d18a0e95eb 0x2bde1df8aa4941f) (w 0x12a257cc6510cf5 0x22443c38b110e 0x2bf60478afb8116 0xdaa57fc64d06d5))) (q (q (w 0x33c19c48d191a2 0x2c0e15f83389603 0x141a33fc6330cfd 0x18d43464b058a42) (w 0xd8e1b1871a960f 0xd7238dc3670a71 0xf644c34b09860e 0xd7c13688ba9617)) (q (w 0x19143144b0d86ba 0xf6e1ed8606961f 0x2622213c42712d1 0x160c450442d885a) (w 0xd941b484e292d3 0x2c46457835c9313 0x279a1edc3db0bbd 0x1cf40c145df8b6a)))) (q (q (q (w 0x266e1ec899a8e7b 0x168a4f3c1cd144d 0x28fa513c1cd071a 0xe242b084a901a2) (w 0x2c562e986989627 0x19f258bc5d5035d 0x2b1258cc5b90636 0x73a562c5e706fe)) (q (w 0xda42ee4b1b83be 0x2c7e2268490963b 0x2822590c44d091d 0x2c961b28b238746) (w 0x2c9e1be845f0945 0x2c92594c8a90671 0x136c46d4b258bc6 0x1a5a595c57b0af2))) (q (q (w 0x192c34a4b2d8c96 0x29b61378a6c965f 0x181a598c6c9065d 0x265a599c36b07ca) (w 0xc5c33e4b35884a 0x2ce62f6869e966f 0x174c349866f0c0d 0x2cee11086948d27)) (q (w 0x19e459ec47d0cb5 0x18fc31e85d0967f 0x2d0e10c82089683 0x19a25a2c13909dd) (w 0x7454b4b478dae 0x2d261c584a8952f 0x222a5a5c2fb0fe9 0x26541c584a908e6)))))))) (q (q (q (q (q (q (q (w 0x16ac2d685d0969b 0x2d4614f81ae969f 0x2d4e09d813f0d7d 0x2d5609e81410d79) (w 0x2d5e297852b06d5 0xcea5acc5290d31 0x8e458d4b5b829e 0x11cc31442398032)) (q (w 0x2341224b1b88fa 0x2d7e12f824296bb 0x118a5b0c0930819 0x74c1234b6388e6) (w 0x11ec4c2496b92d6 0x2d9606888fe930b 0x139a527c473149d 0xa7c19b4b67938e))) (q (q (w 0x2dae219857896d3 0x9cc5b6c31506c1 0x2dc613681ae96df 0xd7a5b9c30f06b9) (w 0xaa419c4b7584da 0x2de652a872a96ef 0x2dee0ba80c702f1 0x2d40f883b313e1)) (q (w 0x2dfe110869896fb 0x2e0614f86470c55 0xcda5c1c1c10481 0xdaa5c2c33b01a6) (w 0x23c2024b8786fe 0x2b8c4d14b898716 0x2a5c2544ae3933a 0x97c4994b8b8946)))) (q (q (q (w 0x33c0044b8d8352 0x141c23a8ae6971f 0xafc1554ae78a12 0x102a5c8c6310c52) (w 0x8740d749439286 0x2e5622e86309727 0x117431482bf0c61 0x2e5c1558630972f)) (q (w 0x81419d4b9788ba 0x2e6e0e389649733 0x73a496c92d1009 0x2e762ce85a503ca) (w 0xe2c4ca84730951 0x24f62f3893c973f 0x16925d0c3af0b45 0xe845734ba38712))) (q (q (w 0x2e725d2c40d0812 0x7843b64ba78712 0x1db656081d10356 0x6d60dd81b512b1) (w 0x1a5c34a83e50a71 0x2ea6129878e8377 0x18725d5c2910c39 0x1bc41164bad8ec2)) (q (w 0x2ebe14882ca845b 0x12a25d8c26f06b5 0x8325d9c3af074a 0x6c2d24bb580a6) (w 0xe0c2544bb78032 0x119423a85069773 0x7e44ac4bbb8e9a 0x11d4232495983ee))))) (q (q (q (q (w 0x2efe2f1869e977b 0x56a5e0c1b9108d 0x15dc5e1c57b0a56 0x2f1e5858578978b) (w 0x2f262f3837f1741 0x1a625e5c4b91681 0x2cd42bc4bcd8bb2 0x2f461ec83ca979f)) (q (w 0xe525e9c6110b0d 0x8940d74bd5874a 0x2f661d1839497af 0x181a5edc64313e9) (w 0x1e43c94bdd8b7a 0x10642fb4bdf810e 0x2f065e087ec97c3 0x1e425f1c0f70921))) (q (q (w 0x2f964528813032a 0xfda5f3c41707e5 0x2fa6415885306e6 0x20325f5c2511019) (w 0x1af43734bed810e 0x8fc2f481d28dcf 0x1445354bef8486 0x6ba535c2430482)) (q (w 0x2e145354bf183fe 0x2fd60ff8bf38676 0x2fde27c847508cd 0x1a6434a84810cb1) (w 0x179412f8a6a97f3 0x71c07e82e497f7 0x18ac45688ae97fb 0x30062f2824097ff)))) (q (q (q (w 0xc7a601c0370251 0xc7e0f082bb05a6 0xe42602c38d0045 0xdcc4074c07953a) (w 0x7841204c09902a 0x11d42314c0b83ce 0x25c64b88658981b 0x16825c6c5e51719)) (q (w 0xc6c0d74c0f8b0e 0x304e15d83369823 0x30560f381e1047d 0x1f8232bc9710cad) (w 0x2ecc2e4497183fe 0x306621e860c982f 0x143e400850f0f8d 0x14bc2bc83e302f1))) (q (q (w 0x305660a8bee9837 0x6ba60ec1c705c9 0xbf40d74c1f8622 0x1e82611c3031843) (w 0x14fa612c7a50c6a 0x6ba613c577137a 0x30ae0f38c298432 0x304a616c3730fcd)) (q (w 0xee438a4c2f8412 0x8dc6094c318776 0x1a541f285dc9867 0x30de1618c358d2e) (w 0x296261cc1e10489 0xd9c29f4a598c66 0x30f64e38c3b86ca 0x18b261fc31706c1)))))) (q (q (q (q (q (w 0xd72620cb7701aa 0x13e46064c37986e 0x155c2ac84629887 0x12945018106988b) (w 0x2edc0e58244988f 0x312e0df8b5c9893 0xdaa626c08d047d 0x912627c439087e)) (q (w 0x1a74628c017003a 0x314e17182dd171e 0x99462ac25f035d 0x236c28f853898af) (w 0x3166240874907be 0x19e433d83af1459 0xd9c516867c98b7 0x317662d865b08fa))) (q (q (w 0x76c15a83d3073d 0x1a2c34485f1042a 0x9021cfc6a30be6 0xf4e34e821d0442) (w 0x1a2e12280530415 0x94462fc5a90be5 0x318e311858498c3 0x2a52632c02f0251)) (q (w 0x183a633c367087a 0x316434c4c698b7a 0x1640aa4c598d2a 0x183c2f085c882ab) (w 0x1dc44a84c6b8c16 0x31be21e8ae298db 0x1412519c5591465 0x141c94c71829e)))) (q (q (q (w 0x172a1c9c467150a 0x19d40f78c73875e 0x31de2dc859e98eb 0xdaa464c8c90461) (w 0x1640ae4c798b6e 0x31f62f3869e98f7 0x156c21980910811 0x101434e840698ff)) (q (w 0x101e1ec8a08880b 0x245442786ab10d5 0x27244678812922b 0x178c2f385c6919f) (w 0x202425e87ac9393 0x1fd425e87aa9903 0x321647881ae9907 0xac2643c3070cf9))) (q (q (w 0x322615f862501ae 0x322e1b383690889 0x32360d782bf05b9 0x22494c5e91251) (w 0xe945064c8f8206 0x12dc3dd4c918946 0x96c1ad44b79092 0x325602982409927)) (q (w 0xb8c16e80cf0561 0xda429489c0992f 0x32661d680369383 0x91264dcb4f0be9) (w 0xfa40394c95992a 0x5cc0bc86990096 0xd9439588c6993b 0x10c42218bde993f))))) (q (q (q (q (w 0x7ac0f282449943 0xd941e5886c9947 0x329e2df8946994b 0x32a625183a50cf9) (w 0x32ae2c181c1035d 0x21da656c5e90d3d 0x9b454c48839106 0x32be28e88889533)) (q (w 0x32c62bc84c302b5 0x9fa659c9930af5 0x17da65ac43d189e 0x37c0984c9b9936) (w 0x32e62648984996f 0x293a301c2210c05 0x3545fb4a4f8932 0x1c7e2ae871e97ef))) (q (q (w 0x260a520c5e11481 0x17842ef49838ac2 0x31fe2f58c7e8bbf 0x28ba51fc561147d) (w 0x178448d4a2f8a9e 0x10b62b0842c9237 0x2e7a5c4c5611711 0x1a845834b9f8ac2)) (q (w 0x2f8e2a98be2960f 0x2e0a58fc54b163d 0x179c5d14b838bd2 0x30760828c1c9747) (w 0x29da4d7c561135d 0xea45594a778a9e 0x221e2b088869567 0x2c92228c55308a1)))) (q (q (q (w 0x1aa46304b258752 0x133e2678ca898c3 0x1e0a491c3691245 0x17ac4b547838a9a) (w 0x2e9e2f38ba692d7 0x329a61bc1ad186d 0x1aa44414ca78352 0x276e35089da9107)) (q (w 0x2a0a396c6af0e59 0x157c5d24a838d52 0x264001809a974b 0x42c002810c8133) (w 0x42e2f1842c8137 0x2c9a086c54b1641 0x151c5f3442d8ac2 0x2c9e1548c409643))) (q (q (w 0x1cb2491c55b1245 0x15845a6472d8a8e 0x2f9e10e85dc969b 0xf2a620c93f06b5) (w 0x1f6a27dc05909f6 0x18aa654c84f0316 0x289265dc8ad0cba 0x112c4ef4cbd8b0e)) (q (w 0x330617e835a997f 0x90464a821d0415 0x33161b9858e9987 0x331e158800503a1) (w 0x3326418837310b1 0xb8a665c5e50fc1 0x1a2c1204ccd802e 0x33461808ada999f))))))) (q (q (q (q (q (q (w 0x334e2cf8a9d0b95 0x335642c85a910d5 0x26fc2bc89870af5 0x33661b9882899af) (w 0xda423a84450ae5 0x2544b04cdb86ce 0x16a443449618bd6 0x16a442f485590aa)) (q (w 0x301c2d24cdd90a2 0x337e15f81ae980f 0x55a670c55b177d 0x330c3054ce3819a) (w 0x1cee39d868c99cb 0x22673c3e900e9 0xb4c19b4ce9828e 0x2af61378abc99d7))) (q (q (w 0x24d43b8c7710671 0x9d44b74935835a 0x33be08082de99db 0x1a62678c2a517fd) (w 0x7142c14cf38baa 0x195c5784cf59976 0x87419b46578baa 0x33de28d869895e3)) (q (w 0x308a67cc52f1325 0x308e1ae835f04da 0x1c62ed80710449 0x2422675cceb047d) (w 0xa640d74cfb8bd6 0x33fe23b865a99fb 0xd6a680c6bb0e0d 0x3ac58f4d0384c2)))) (q (q (q (w 0x320e64187e89a0b 0x141a683c48115c5 0x33f449a4d09829e 0x226c0044d0b835e) (w 0x179413582429a1b 0x9b41398cfc9a1f 0xcd60a383349a23 0xa9455b801d05bd)) (q (w 0x70c67e82de9a27 0xe8c4c34d15803a 0x2c7a68bc4a50956 0x30746474d19897a) (w 0x346e27c8462991f 0x30d45fc8b1d0cb1 0x333268ec2c3163b 0xea433e4ccd8032))) (q (q (w 0x137c0844d1f8756 0x196a691c4cb1a43 0xb7a692c2a50532 0x8845fc4d27819a) (w 0x1c1044d29963a 0x34b608182de9a57 0x33f2697c1c905b9 0x34c616f82e3038a)) (q (w 0x29662778a590d19 0x227c36587410ee6 0x16fc59f8c869a67 0x34d62ae869e967f) (w 0x19f269bc5610d3d 0x16e469cc679167a 0x12e43334d3b862e 0x2d3e35085d1169e))))) (q (q (q (q (w 0x19e269ec5e71211 0xa441664d3f862e 0x19e469f8c1e9a83 0x227c39283f6983f) (w 0x2c4e58980089a7f 0x31226a1c31d0cf5 0x6f41714d458d3a 0x7fc5c24d478612)) (q (w 0x209c0dc87e69a93 0x353609a87cc9a97 0xd6c34a86010cf1 0x353e2d88abe8c03) (w 0x9bc4628ae10c01 0x4d43e9460186b6 0x3546321867895c3 0x30fa6a6c1431a99))) (q (q (w 0x10f42be4d5384ea 0x180653486009aab 0x355e07b80e90f65 0xa0a300c8710c01) (w 0x12c03942838372 0x1fc26acc17902e6 0x3ac3f44d5b859e 0x1e623f4cd570f56)) (q (w 0x1b6a6abc18d0322 0x6e442b422d845a 0x17842cf4d5d8fea 0x274468b85049abf) (w 0x1c7a4e8c55d08ba 0x1c7a6b0c3a5075e 0x1a6a6b1c3a10752 0x21c1fb4d658d46)))) (q (q (q (w 0x3dc1674d6786e6 0x35ae14f8a8e9ad3 0x35b60ec82b7034d 0x2cda6b7c0ff0011) (w 0x21c4124d718b72 0x2eae2268baa9ae7 0x35d61d680a3006d 0x2f5e029804917ad)) (q (w 0x35de1fa837310a1 0x1e2e4bb878b1031 0x8c43f881b910a1 0x35e60f3827c92ef) (w 0x9f26bdc52f0e55 0x7a605880ad03d2 0xd7a6bec18f0f71 0x80c44e4d7f84ce))) (q (q (w 0x30461898c109b03 0x12926c1c2a50c59 0xdcc1fa4d85819e 0x26660d689989b0f) (w 0x6ba20dc41b155d 0xb8a557c25d04c6 0x17ca6c4c1cd01fa 0x90a343c6690d0e)) (q (w 0x2edc6034d8b8126 0x1afc38e837a9b1b 0x363e0e3824486f7 0x364604583c50811) (w 0x19e209fc13f0d69 0x137c33d4d938b62 0x31de0e08c769b2b 0x15ea598cb310db5)))))) (q (q (q (q (q (w 0x2de46cbc55b0866 0x14ac6274b798ab6 0x366e2bd8d998aee 0x1a7a6ceca550e56) (w 0x95c5f04d9f8abe 0x18c445684629b43 0x3696532843c9b47 0x296647b890d14b1)) (q (w 0x2e0a6d3c5e50d3d 0xb046ac468b8d16 0xda428c8af69707 0xc4433d4af78aae) (w 0x3cc35a4da98c8e 0x36ae15d81ae81e7 0x5ba6d6c2bb1205 0xeb43064daf843e))) (q (q (w 0x36c0874db18766 0x15ca6d9c12f0262 0x11bc3204db582b6 0x19062ab850488df) (w 0x15f26dbc5bd1831 0x137c3268db9989e 0x2a9c26a85769b77 0x36fe23f81789b7b)) (q (w 0x15dc2bc84d7189d 0x370e32186969b83 0x16342c8839d0b5d 0x24e41f2836a8b23) (w 0x60416845af8c16 0x4ec09f41818466 0x3be07780f2827f 0x3ce51d85af0af1)))) (q (q (q (w 0x14644cb493984f2 0x6dc0d982889b8b 0x1caa6e3c1f703f2 0x156c4604dc98a32) (w 0x130626085689183 0x6bc6e5c31106b9 0x373e4cb88c69b9b 0x14bc0ad89970af5)) (q (w 0x14bc4cb4dd18a56 0x187a6e9c5790af6 0x1d942c0861b08de 0x11be35c86c10dba) (w 0x1af236ec2490461 0x16ba3b2c08300fe 0x1b640c14dd588f6 0x375e29888888db3))) (q (q (w 0x36526ecc8db0aed 0x50c52c4ddb8632 0x2ffc16f450d8a1a 0x50c474850c94b3) (w 0x18342eb8ac28a1b 0x279412148e98c16 0x316c15f8c5c93cb 0x316e16186949587)) (q (w 0x3162629cc9518a5 0x2262ec60b0c12 0x7bc5104ddd81f2 0x2a3e14e8a8e9443) (w 0xc342db84e10cf9 0x378628e85789bbf 0x16be51d85af0af5 0xdaa6f1c72b0ae5))))) (q (q (q (q (w 0x265c2bb45c18b82 0x379e5ba81ae9bcb 0x2a8a14bc781052d 0xdb42d14781840a) (w 0x436781449bd3 0x516152885c8003 0x301a367c21d0675 0x2ff43f04deb8392)) (q (w 0x37be12287e09bdb 0x92403b81b10452 0xa5e05e82968453 0x1f826f8c0f70fe1) (w 0x34041a64df394d6 0xd8e1b18378869b 0x19f21bcc8bd0fc1 0x25412348bd8b86))) (q (q (w 0x37d648187e09a03 0xcea6fbc647035d 0x37ee1ad8df98432 0x1f826fec1e505c5) (w 0x16e42d14dff91f2 0x380e2408d249c03 0x10d42df82770c19 0x7fc12e82429c0b)) (q (w 0x259c5a587aa9c0f 0x259c4bc87ae9697 0x25e607687ba92cf 0x382613181bd0489) (w 0x382e32783130cf5 0xaba706c64314a1 0x273c0d74d2b9a56 0x223c2fb4e0f8c86)))) (q (q (q (w 0x1d7e0dc875e9c23 0x1e323b8c771066d 0x392709c7a305de 0x24c2072c0c7090a) (w 0x1440ab4e15890a 0xcec5c281569c2f 0x1ace35988489c33 0x23260dc88c91b0d)) (q (w 0x325a70dc2870ef9 0xc9c1174e1d838a 0x387e2d8867c864f 0x388641980f70fd5) (w 0x1dc2711ca0b0e71 0x4dc3e94e25853e 0x38a60e680089c4f 0xcea715ccfd0671))) (q (q (w 0x7346024e2d8406 0x301601280fd011e 0x6ba717ccfd142d 0x1ac0ba4e31805a) (w 0xc00281569c67 0x38de10181ae9c6b 0x57271cce150261 0x19f271dc003000a)) (q (w 0xdc0984e3d8b7e 0xfac5bd8c7a9c7f 0x390606f812698f7 0xb8a721c5351799) (w 0xc2456f4e4583c6 0x391e0cb884895bf 0x368a548c3091521 0x2b2724c2df01f2))))))))) (q (q (q (q (q (q (q (q (w 0x349433d4e4b80be 0x31ee63d81749c9b 0x3632727c2910ef9 0x6943c44d8d8d3a) (w 0x104c26041a18342 0x104e18d8e3c834b 0x130618986470cf5 0x20ba71ec25110b5)) (q (w 0x392a728c7e705de 0x78c3b34e53805e 0x18ac06b88b483c7 0x391409747678c52) (w 0x205a184c3091c8b 0x62c3e44e559c8e 0x2c7c0bd84ee9caf 0x195c0d74e59889a))) (q (q (w 0x39760c587d29cb7 0x217a72fca9906bd 0x3986430885b0c02 0x1f32731c6ab0d4a) (w 0x6543ce4e658316 0xc5418781af04da 0xc3e72a835d06be 0xd840f581df0b3d)) (q (w 0x1e22733c69d062a 0x30d2734c18b032a 0x1aac7304e6b835a 0x39be00e81289cdb) (w 0x39c642d82530f39 0x216a739c1950f1d 0xc3c4244e758bee 0x6ac0d6827e861f)))) (q (q (q (w 0x39e604387fa9cef 0x6ba5d4cba9100d 0x61c3e74e7b96e6 0xb7c5218ddc9cfb) (w 0x6b43258c349bbb 0x231618a88c49cff 0x55a740c31506b9 0x1eba47ec33911fa)) (q (w 0x1e1a741c1970322 0xbf40ca819116e2 0x3a161af835d03ce 0x3a1e0c8818b0f4d) (w 0x3a12744c37310a5 0x38a742c563061e 0x3ac3dd4e8b8192 0x3a3e13983609d1b))) (q (q (w 0x3a460ca81910f0d 0x38a749cc290675 0x3a560b781750906 0x354447d83af1391) (w 0x195e0d686569393 0x25f274bc0171375 0x25f617184ab0042 0x1664457847d0e3d)) (q (w 0x1c7e22e8bff0c5a 0x22bc1b4848113c5 0x3a6e1ef85369d33 0x286e0d58cf51435) (w 0x33c467ac59b0b05 0xa9416f89bb060e 0x3a7e0a685029d3b 0x3a8643389db10c5))))) (q (q (q (q (w 0x38ba70ec1ab1c39 0x24d255ec307157a 0x3a8443249358532 0xc0c0d58b3e9c5f) (w 0x3a861c484a8967f 0x9bc30788b318b1 0x271454781af0baa 0x1a7c2f08601182e)) (q (w 0x253e365894e951f 0x30d260bc6011cb5 0x77c1b04b3b9676 0x3a8e2d4894e9cb7) (w 0x396e16e8e5b142d 0x1ffa158c2bf0561 0x16d44a3450f8a1e 0x1eea2dac1a904ea))) (q (q (w 0x4dc3ff49478322 0x3e44ea4ea58f8e 0x4ac23c893093ab 0x24c60808cef094a) (w 0x223e129888f17c1 0x325a677c5a91c21 0x5ba64bca17198e 0xd82663c04d00ae)) (q (w 0x36040d74e1194da 0x391401b4d818012 0x166c5ff4e45825e 0xeb401c4ea785ca) (w 0x13ea01cc0ab0162 0x88c67344fb87b2 0x35d60088d7499cf 0x1e2a072c2c501c9)))) (q (q (q (w 0x52c716478b844e 0x361e2a88d869c5b 0x2daa6d0c6b11b41 0x17ac6804b6b8ab6) (w 0x38162f18e049a03 0x359a754c6010cad 0x6ac69d45518aa2 0x106e351841a9a77)) (q (w 0x314a62fc6a918bd 0x1aac0d24c538d3a 0x2cfe3008b3e834b 0x336a6b3c5290d2d) (w 0xd9c6db4cdb88e6 0x35de2a58d769b6f 0x34fa6e8c55b1ba1 0x152c72c454d8a9a))) (q (q (w 0x326e3508c9a8a97 0x2ab2286c5450a19 0x151c0d245458d62 0x151e3248d66834b) (w 0x353a556c3a915a1 0x1a942864ad18bc2 0x11d41b483c88a1b 0x21021e4c8ff08ca)) (q (w 0x39dc6604c5f98be 0x25be139896e9983 0x6ba69fc2fd06b9 0x6ba6a7c87119da) (w 0x3a144244d679a7e 0x39de2d3860e9cb3 0x335a755c4bd0f75 0x1ff2756c9bf088a)))))) (q (q (q (q (q (w 0x247c1ae4c819902 0xcec5c288ca923f 0xcd615183349197 0x33564a789db19a9) (w 0x3abe3dd818d0f39 0x36fe2958dbf0aed 0xc0c1af8b711d5d 0x1ed2758c35d05fa)) (q (w 0x1f5a759c797031a 0x1e2275ac7bf030a 0x29f47584eb7831a 0x3ae60c287d49d63) (w 0x313c75dc72b0af5 0x3af66e085170a32 0x27be4f781851d6d 0x15dc75bc4d7154d))) (q (q (w 0x2c7c1b9883c9d7f 0xc0c1ae4ec18926 0x15ec5918cd69d87 0x326c20e86e09647) (w 0x18f42d685ab034e 0x12f44d0894f0c7e 0x218441a879d0f76 0x1b2c3b4875b10be)) (q (w 0x10646c3441d90b6 0x83c136841c8b5b 0xb9c18282491842 0x1076761835f06ba) (w 0x107231fc9bf1645 0x20d220ecec3123e 0x30a41af491f9d56 0x21f2591cd3f113a)))) (q (q (q (w 0xc14173885f123e 0xd7c59d863306ba 0x146c2bc441d883a 0x34fc6a7841c9843) (w 0x1ff425a8800883b 0x253c66a88548ffb 0x6bc0de8cce9937 0x33566d88036999f)) (q (w 0x335e7348e7d0f31 0x32662bd8c990261 0x353e3e881870f35 0xd7a64dcc9b1c5d) (w 0x38be3f08db184d2 0x39f642784b51071 0x1f62755ceb90f79 0x1e8a75cc7c1030a))) (q (q (w 0x24d465d4ec5831a 0x22763c2a50b06 0x15ec4244ec99a5a 0x3a8c2fb84ad081e) (w 0x2144365875b0b52 0xd7412482e71d0a 0xcba765c85b06be 0x3b2c42f4ecd83ea)) (q (w 0xe7e2e8839e9d97 0x36022e8c3031c39 0x286c49a81050206 0x1a7c15285e91d3a) (w 0x18a42cc84aa9437 0x117438f8e9905aa 0xd7418289ee8e3f 0x36061ae82fd1cbe))))) (q (q (q (q (w 0x10e46278993136d 0x397e0c287ba936f 0x2238fc71f1a69 0x21246df846714c6) (w 0xcd474a814f0296 0x29f413f821f0432 0x3a141af830305fa 0xbf41818de706ba)) (q (w 0x3b2c20e8a1b06ba 0xc1475743359b02 0x17446b34a1b86ba 0x286c5ba83351d96) (w 0x264c5dc836a866b 0x117c16a80e31836 0x1746457862917fe 0x1b4448684ef107d))) (q (q (w 0x4cc0bc81830a16 0x18b474a80e30892 0x36fc07382d50206 0x12ac3138ea68207) (w 0x22bc2e885990206 0xbf413f821f1b7e 0x31f438f8bdf060a 0xdaa081c69f0606)) (q (w 0x40c1af427f9536 0x1074742835d1092 0xcd461187e11d96 0x40e7658cad1b02) (w 0xc1618284cd1261 0x27ba081c9210205 0x18ec14a43359512 0x12ae49c857a852b)))) (q (q (q (w 0x28c22e8cc6706d5 0x389c41f463b9142 0x20f462f88428e3f 0x24c65b889ee9243) (w 0x2c8a3fec7fd1011 0xd7c1ae8d290606 0x25bc6f349399a7e 0x107418289ee92df)) (q (w 0x180c34c43059cb2 0x1076298857906be 0x34fc20e896f0609 0xe2081c1031cb2) (w 0x26ea182c2430436 0x368a4b7c2a51352 0x35c56049a98b06 0x5345824a1b85ca))) (q (q (w 0x29f6151833894c7 0x2a6e19d82031c55 0x205a582c9070671 0x17ac2064bb9832e) (w 0x34a60cb8e5698bf 0x205269fc1971019 0x256c0934d81832e 0x40c5dc495b8256)) (q (w 0x38ae01780ac9c4f 0x343a0bbc48502ed 0x178c2064d0f8112 0xa9c3bb86309caf) (w 0x3a1617d89a08eef 0x179413281bd0481 0x3a7615f86969d33 0x100a753cc091019))))))) (q (q (q (q (q (q (w 0x14435b4ecb884e 0x35431846b780b2 0x67c3c84ecf81a6 0x36420cfc1a10f92) (w 0x20d20d0c5e3086a 0x11cc23245538aa6 0x33c66788d128f93 0x20a26c8c9930a91)) (q (w 0x64c3ce45558aaa 0x3b4e0c787b09da3 0xc8a76ac96310c1 0x20fa617c999185e) (w 0x119c4ca454f8a9e 0xb824cac005173e 0x179c31385a318ea 0xf5421042e19746))) (q (q (w 0x3b6602a840a9daf 0x2eea509c6451425 0x14025ddc00702a6 0x2ab422243c38786) (w 0xf0e1e189e29db7 0x387276ec45502b5 0x3a43dd4a219442 0x15242a185789c3b)) (q (w 0x10946c885769dbf 0x15242aa85431dbe 0xf145dd4d918aa6 0x3b862a3815a9dbf) (w 0x15ec2a48cb91b21 0x15222a1c5490a86 0x150c6c8855511a6 0xbd43dd45438aa6)))) (q (q (q (w 0x150e2a1854e8a93 0x268a2a7c37d11b5 0x11644f145539a0e 0x12f43d8455586d2) (w 0x32e610f807493c7 0x20d2683c0ad0166 0x1b143154d9181da 0x1fca362c67b139e)) (q (w 0x3b8e3f3878d1b42 0x16c46af81df194d 0x115c5194ad195a2 0x18ba653c4cb1492) (w 0x2352317c4750902 0x259c3f24ee59326 0x1aa435088669dcf 0xf1e1ec83c69dd3))) (q (q (w 0x1f4a2a4c54910bd 0x1a8c4324eeb868e 0x6243c44eed8d42 0x397c3e947898326) (w 0x3bbe21e857a9cbf 0x3bc62a1814309dd 0x3bce44f8741107e 0x3bc2777c52b1ddd)) (q (w 0x355c3db4a4d949a 0x21c3af47b79d22 0x355e2a187f110a2 0x209277ac7e10492) (w 0x65c4084d3f9a7e 0x3be62248ef09def 0x205c3dd819b0fa5 0x3bee0c487cc8337))))) (q (q (q (q (w 0x216a77ec1890fa5 0x386c6994eff8e5a 0x3bf440b4d338a86 0xd1c3508d329c37) (w 0x3c060a187d310be 0x3c04781cca7184d 0x20fc2ac850b1876 0x15647774f0590c2)) (q (w 0xd9c29b4f059e0a 0x50c6994f0786ca 0x3c141a088cf0a16 0x6e43768232919f) (w 0x233c41f4f098a86 0x3bdc41d48cf902e 0x1dbe1ef876e9def 0x29264eb8a491d35))) (q (q (w 0x21240ca8a890f39 0x3c2e2248a4c9d37 0x233e4678f051d35 0x9e43078ac916f9) (w 0x2df61f383e507be 0x2182782c5bf15b9 0xd0440b48cf919e 0x4e46994f0d9a66)) (q (w 0x3be42514d33868e 0x15ec62784450742 0x34cc3e9852b0a5e 0x3bb428589fb121a) (w 0x34ce2a18559119e 0x27e40c1808703f5 0x1c6406080bb0dd2 0xeec1dc834508a6)))) (q (q (q (w 0x28bc778850d097e 0x217c39681a50286 0x1d2c414884910b6 0x227c44986c9121a) (w 0x184424486db13f6 0x142c69985431dda 0xaaa05dc83f119e 0x6443d840c188be)) (q (w 0x31e433b41a5904a 0x3c320fdc52b0a5e 0x2b321a2c50b0286 0x188433e859d0bd2) (w 0x2d5c13f85b70706 0x1cec778445383f6 0x28cc4d184490c66 0x1d3a25fc50b1876))) (q (q (w 0x133c318850d819e 0x2062267c559094a 0xd14374c6a30d4e 0x164c33b4345919e) (w 0x2b322c9c4811142 0x16dc1c18d1f0c42 0x2dd418c8e908e33 0x1cee42481af06ba)) (q (w 0x309a519c5430d95 0x2ec2ac869f0b26 0x9fc38c857a8b27 0x14ac2978b5703f6) (w 0x2ec2ac8cad0b26 0x164e323873a83f7 0x1c6633b85950c51 0xc6439dc9471091)))))) (q (q (q (q (q (w 0x2aec3dd4acd8cf6 0x1eda63cc8490322 0x164c5664d33861e 0x2ec1a28d7103f6) (w 0x18ac18880c083f7 0x164e522867b0c52 0xd7a25fceeb097d 0x38c71d8a691b5e)) (q (w 0xc1c18c845f020e 0x15ec68f84cf1166 0x164c32384bf16ae 0xd1419285831142) (w 0x156446781fb0176 0xc5c4d28c3e897f 0x23c477a835e899f 0x133c2e38c87035e))) (q (q (w 0x3c1c4d186471052 0xd1446781fb097e 0x1a8c42d40bb8176 0x2ee46780bb03f7) (w 0x11d424087190945 0x2ec41f43458ab2 0x30743f040bb90c2 0x22ce774886a897f)) (q (w 0x20fa467c6a110bd 0x142c2658cf91e02 0x291672a89a58176 0x2912566c261187d) (w 0x20a477f89a51d36 0x2ec25689a51092 0x6443de40bb8a16 0xc5468149a58e5a)))) (q (q (q (w 0x2dcc47881af148b 0x2ee05d8860990f 0x24342a18b450fa5 0x1e5a681c54313f6) (w 0x340c40887cd033a 0x3a4621f857a9ae3 0x3bae40681930f25 0xe8425184491ae1)) (q (w 0x236c2858e910af6 0x217a6b8c0bb0a62 0x3be640b8ef58d5a 0x35c277fc3850a79) (w 0x3a0c4244d719df2 0x34a669488489e03 0x33c3184f0d9ae2 0x404787c4a51722))) (q (q (w 0x9fa788c449094a 0x14d448c850b1e16 0x3a0a299c5430a66 0x24344248ef11e22) (w 0x160c2a1832513f6 0x246405d850b0a66 0x35c477b8f0d1ae2 0x246613582448a67)) (q (w 0x39526b8ce7f035d 0x3ec0944e838ab2 0x3a0c2994f0d81b6 0x1c6e1b2871a8a67) (w 0xd5a55cc1051571 0xeac5954e8384a2 0x3c46321867711b6 0x3c4e05d85331a52))))) (q (q (q (q (w 0x3244315845f0e9d 0x1d242db8bb30b06 0x19dc47d83251e26 0x1d3e05d85330c86) (w 0x127e24f850d1171 0x34a2286c719094d 0xc3478047198ab2 0x1d242db85830ece)) (q (w 0x19dc47d83250e32 0x156405d85330c86 0x39b442445338e9e 0x2a3446d81ba8e33) (w 0x1d3e05d89ab0b06 0x1d3c45cc8c70e35 0x18b407d82aa8e9f 0x11d40dd40fb894a))) (q (q (w 0xc944248e8701f6 0x236c48b85430206 0x2ec299874f1cd6 0x217c354885a951b) (w 0x26d406086289cdb 0x306656869f0b06 0x18b407d80cf020d 0x1b6207dc4a51406)) (q (w 0x340c4118d4d010e 0x12a40738e6d0a86 0xaac31585830706 0x1f8407d844908be) (w 0x30673583250182 0x18a407dc27f0b05 0x40a36cc36706ca 0x2a3406089b59cda)))) (q (q (q (w 0x14cc05d850b0e9e 0x150c77940c18a86 0x142c2f787190e9f 0x1b6422485310d02) (w 0x30405d85330e92 0x1b6659d835e8183 0x30605d85330182 0x2a3641286ab105d)) (q (w 0x31ae6358a070c1d 0x192c3488c5914da 0x22e429980bb0182 0x29b672e88489173) (w 0x29b262cce651075 0x397605d8d0391b6 0x293207dc0fb1e1d 0x61c3cb4a4d8a86))) (q (q (w 0x39b452687cd1d22 0xd9419280fb0892 0x22e472e871b136a 0x30432485330a16) (w 0x212245cc5430176 0x20ea4dac85f0d56 0x1d3a526c8430d56 0x142c07d8449136a)) (q (w 0x14d42988649064a 0x3ee06080bb1172 0x6bc3a7c26f0c1d 0x2a1c2518c910742) (w 0x3bc40a1873c950f 0x2a1c2248a4d0a86 0x1f8454780e7010e 0x2a344e28da719da)))))))) (q (q (q (q (q (q (q (w 0x3ec081869f122e 0x192c45c85310e92 0x14cc28580c10d22 0x2122060c5430176) (w 0x156453640fb9d0e 0x36c4299473d8182 0x177c348862c9173 0x7408381cf019e)) (q (w 0x16cc1c184a70b46 0x16ce2ac830f0d3a 0x1a440678a8b094d 0x160c3148b910c62) (w 0x3c2c34e87490b66 0x14cc05d850b1172 0x150c192873d0182 0x14cc05d86810e32))) (q (q (w 0x20fc2f780c10ab2 0x177e6bf87b68b67 0x16cc73f830f1371 0x2ec29980c10ab2) (w 0x16cc2ac8e588b67 0x129a060c0c10a66 0xdac23a84a3093e 0x160c1f285b70b2a)) (q (w 0x23ec33b859315de 0xc9429980c10c86 0x132446d40c18176 0x2ec0608d29093f) (w 0x14d42688f008a67 0x14cc06080bb0a62 0x30424f88488a67 0x17543a745938176)))) (q (q (q (w 0x14cc5448e688b67 0x1cb43ea47198b26 0x142c38c818b0f96 0x1c662c980c1095a) (w 0x158c39eca890f6d 0x14d426885330b26 0x14ce06087190176 0x14cc2b189a50349)) (q (w 0x142c38c853509a2 0x164c05d80c1095a 0x3061398c3e8177 0x244443586ad103d) (w 0x27d41528a14834b 0x156423a8a388a67 0x1f6c0c4881e8b27 0x1c6605d88048d5b))) (q (q (w 0x24343a7ca770fa5 0x1f6e430854313f6 0x1334635827913dd 0x14fc1ef83e5184e) (w 0x386c61d89ab0b26 0x18ea45cc53b0ab2 0x11d426184a30b32 0x3bb445944c38ab2)) (q (w 0x1f2c0c287b08b33 0x309c2668e5e8c77 0x14ec2ac869f0986 0x28c422487da8987) (w 0x166426185830b26 0x20fc29d8c3b1172 0x205c35388608987 0x1f6e53b87ca8b27))))) (q (q (q (q (w 0x132c2ac8c3b1e05 0x27ea459c4c30a76 0x284a374c5430dd2 0x22cc61384cb068a) (w 0x130c26585591876 0x6e43c643458a76 0x14bc2e844c38f36 0x275c274453b8a56)) (q (w 0x2fc2274cf0708f6 0x361462345d1853e 0x22e63c08b289167 0xce2376c5430dd9) (w 0x2d722e8c33b0ba2 0x4144dd49118396 0x15c67449a5839a 0x13a24fac89d15d2))) (q (q (w 0x11ec269853707be 0x33e446344d39492 0x39541a2855916ae 0x15642658eee89d3) (w 0x36b42da8c849427 0x1204450862d0b06 0x15643b7853708ea 0x28566d382690bca)) (q (w 0x21c451ccb510ee1 0x15ea2dac5e10b6a 0x2ffc15d8321099a 0xd7c1ae82750bfa) (w 0x13ba2fec5590d3e 0x1a6c48688e11132 0x9e43f08bdf13f6 0xf7c1f28c6b0492)))) (q (q (q (w 0x17f478389150a6e 0x3b1c4508a310892 0x142c38c85b50b06 0x16d62a184e9142a) (w 0x1eda269c53b09a5 0x284c29b8b7d1576 0x16d426985831142 0x134e41f84e9068a)) (q (w 0x14ac2978cf904fd 0x21d427744e98ab2 0x142c31389fb121a 0x14ee2a18449034a) (w 0x13a22dac5591959 0x7d411644e98a76 0x2e2c0a585430676 0xeac3c585a10362))) (q (q (w 0x1f840d2857b189e 0xe0c274852b0b6a 0x6962ac8cf916ae 0x13a63c08ce91171) (w 0x2ec40281a51ca9 0x114a0d2c4d3068a 0x1564295852f0996 0x17a40e08e0088a7)) (q (w 0x16d62f48c768a77 0xcdc19d814b1151 0x189e187873a8bfb 0x6961a281a508a6) (w 0x20fa44cce2d035d 0x254471b41a5834a 0x79c4668b290676 0x32d245cc35f06ba)))))) (q (q (q (q (q (w 0x33e429e857b127e 0x79c297852b0ab2 0xd7c1ae88b9071e 0x15640818cad100a) (w 0x281a509c5430b32 0x72c2d185cb04c2 0x17a440284e9071e 0x2ec45c8804871f)) (q (w 0x28e245cc345034a 0xd7c1ae81e7127e 0x201445c89a5061e 0x2ec5098f07071e) (w 0xe3e0d284d3068a 0x6941c7845318f1 0xd243c241a5868a 0x15143438b550696))) (q (q (w 0x16a4177839909de 0x23dc385875b0ed2 0x1fc442d8b57121a 0x1b2c430885f10a2) (w 0x2c678881713f6 0x20142cc850b09d2 0x160c4508a310892 0x2ec1a284d3034a)) (q (w 0x38f46ab43498a86 0x1f84414834b902e 0x20142cc83490a66 0x134c0d285831142) (w 0x30cc47c43498176 0xd7c34f835d0bda 0x69440285590692 0x39541a4c0bb09a6)))) (q (q (q (w 0x23e45b68e94871f 0x4cc19c85d1053e 0x16644fd890d09de 0x6043f344538a86) (w 0x3c243f841819a96 0xa1c0c0808710a2 0x4cc19d833903ea 0x243436188e109de)) (q (w 0x1f844fd877f0d36 0xf9c1c784530a66 0x142c40283490a6e 0x134c2cc83450176) (w 0x2284518845f0892 0x20fc2a181a50b06 0x13bc48686e88303 0x1b1431283390266))) (q (q (w 0xe14501853d0892 0x142c2a1858309d2 0x15642658b570a5e 0x20142ac8b3910c2) (w 0x134c0d281810176 0x2ae44fa4349868a 0x15642658b570692 0xd1405d8181100a)) (q (w 0xd7c47c85ec868b 0x15641a2869f0693 0x2ec26988051702 0x2ee0d285830302) (w 0x60405d8c791caa 0x11ec50640bb907e 0x2f7c117418188ea 0x214c0dc87f2834b))))) (q (q (q (q (w 0x2bac4e78d42868b 0x21321c2c4750902 0x14c4723438f832e 0x114e40b80bb1c36) (w 0x134e61a8b3b1881 0x26e2299cd030175 0x38d419c45379362 0x1b2e26981070c4a)) (q (w 0x2cec1d586210b41 0x3a041af857b039e 0x12a422f86cb1dfe 0xe0c65689ab04fe) (w 0x9fe1b2899306ce 0xd241b28993118d 0x1c6c13f85831ad6 0x114c38c869f0a66))) (q (q (w 0x150c4ee427f8176 0x134c32589b88693 0x17f2299c9ab0707 0x3bfc1af88bb0432) (w 0x1d2429a853306ba 0x160c6b589b88a67 0x2ec229827f0a66 0x86446545338e32)) (q (w 0xd7477f835f1176 0x9fc29a87490a66 0x9fe05d871908a6 0x14ce2a1808707e9) (w 0xd7c4dc82691c49 0x114c1c1835d127e 0x156418780bb0e32 0x132c788427f84fe)))) (q (q (q (w 0xe0e05d827f1a52 0x190c0dd847b0709 0xe0c2ac830f0ab2 0xe0e05d827f0e32) (w 0x236c71a81071765 0x38d408343858ab2 0x6ec4d184750a1a 0xcec5c283850e36)) (q (w 0x273c18883191726 0xf9426288fb0cee 0x1c641c186010d2a 0x6ee05d827f0c86) (w 0x16dc2c1830f0d89 0x14c432184c50cee 0x16f436c87490a6a 0x14d43a484c50cee))) (q (q (w 0x2ec13f86430376 0x2ba402b889c8377 0x824187899884ff 0x227413f8c1d1a26) (w 0xa9470d853113ea 0xe0e0dd80bb0e32 0xe0c49c8ced1645 0xe0e0dd87190176)) (q (w 0x26941c2c27f0011 0x160c3218d8308be 0x6ec1c1871917b6 0x6041c940bb8176) (w 0x2ad20c0c0bb141a 0xb920ddcb5719f2 0x150c2474383991e 0x60e2a181828727))))))) (q (q (q (q (q (q (w 0x13ba229c54309e1 0x150c276445f8a86 0x13b62a18568891f 0x1252249c5430925) (w 0x150c24844958a86 0x13be2a184f28923 0xfd21f9c54307e5 0x150c1f843f58a86)) (q (w 0xfde2a183f687e3 0x1c3a278c54313b5 0x150c50044f38a86 0x15a62a1887c8a1b) (w 0x1dfa2d0c5430db5 0x150c4fd45fd8a86 0x1b162a1889e8c43 0x27e234dc5430d35))) (q (q (w 0x150c54946cb8a86 0x1b6e2a18be88db3 0x2b4a374c5431689 0x150c441470f8a86) (w 0x1c6e2a187748e33 0x35923bac5430ef9 0x150c116477d8a86 0x1d7e2a1875e845b)) (q (w 0x2cc23bfc5431191 0x150c72747858a86 0x21f62a18c9a90a7 0x223a441c5431d45) (w 0x150c760488f8a86 0x22e62a1894e913f 0x389a081c5430205 0x150c67748c98a86)))) (q (q (q (w 0x33f460982de8a87 0x302c17148cb835e 0x24fe34e88cb037a 0x602349c693132d) (w 0x16fc59b4181933e 0x26961888af8929f 0x203a4d8c7370925 0x164a41cc8390d4e)) (q (w 0x29042d885d7183e 0x2bcc21e89970b06 0x155c55349db89b6 0x1fdc35387e493bb) (w 0x27de4fb849093f3 0x27ee3d786a70f85 0x280642c86a71029 0x132c4ed89dd14a1))) (q (q (w 0x27760c6879093b7 0x9d413b8a078f5e 0x68c3d24a0d835e 0x1a9c3e181af04ee) (w 0x306430385d7141a 0x68e26f843d132e 0x2bcc0d1869d154d 0x276c337864709b6)) (q (w 0x181e13788e88347 0x254a337cdf714a1 0x88433b867d0c8e 0x23a66db8bdd0b7a) (w 0x20320d1c1a31aa9 0x27ea4a9c8310d4e 0x3dc07589f9061a 0x68c26a857c93b7))))) (q (q (q (q (w 0x273c4d2891c941b 0x26960d184d50c8a 0xc344fd818f13b9 0x18b416080c90556) (w 0x2776322867b090e 0x1dc65081b11bdd 0x1c8c43f8d870b1e 0x27e24fdc373081e)) (q (w 0x27741438d83146a 0x1cd424a84490c5a 0xdcc4ed89fb0dfa 0x269441c89531402) (w 0x17fc2fc86051456 0xb9c6538a0d0886 0x19dc33d89750b4e 0xd9c3228a6509aa))) (q (q (w 0x19ba0d1c85d0346 0x23ac24a45ff8b06 0x6c00883b48dfb 0x236c4cb88e88e6b) (w 0x146c52889c5087a 0x20e632185290a5a 0x23a633b85bd11b5 0x20e632188390996)) (q (w 0x19dc323894f1239 0x68c41c85930b7a 0x29944b448eb90ba 0x1dbc1b581a310ba) (w 0x23ac4a781af04de 0x68c41c85931b52 0x21c4337476f90ba 0x2714450899f0176)))) (q (q (q (w 0x253c475876f0bc6 0x21740d188390b26 0x2944339835c8edf 0x29042ff48eb938a) (w 0xdac6ea83e504ea 0x20e42c988eb0c0e 0x136c26584d510ba 0x26140d1876f0ae2)) (q (w 0x68e0d1876f09b6 0x9122ffc01903a5 0x181e0e98c95012e 0x20c4411844d0fb5) (w 0x35dc41a476f9042 0x20f46c388328fb7 0x7ec43048398fb6 0x23ae0ff822483f7))) (q (q (w 0x2aca4a7c05f02e1 0x14740dd49538a36 0x25a6161831c8377 0x193418e81e71831) (w 0x34b24c2c2c30c02 0x4145a4429b8536 0x19440d749a58ac2 0x23ae03588ea93b7)) (q (w 0x4224eec5e516bd 0x1c424fcc003000e 0x27a205fc46d017e 0x11b652082210bc2) (w 0x13b24f4c5611d41 0x1aac25a86c50e96 0x1aae053817889db 0x60c3a5c8930b41)))))) (q (q (q (q (q (w 0x2806618845293f7 0x5ae2bb816b0251 0x3a42506c6c70305 0x1dcc2a24a1389ba) (w 0xd042d08a330e1a 0x22c72546a78d4e 0x5c409080b4942b 0x86c1044a2b80da)) (q (w 0x2906395857c9473 0x2042437c25310dd 0x6343d74a49963e 0x250e4a18c5e949b) (w 0x268253bc15116c9 0x1cbe68c86350e5e 0x2682543c1c90b49 0x13ec2024a8b8c6a))) (q (q (w 0x2a3e226834889f7 0x2872549c2ff05bd 0x60a50ec69d039a 0x1acc40b46fd8dfa) (w 0x2a9e37f84928d67 0x2b7433b89850cf9 0x15bc34949858b7e 0x1a4e34e89850ad6)) (q (w 0x117a4c2c44d09dd 0x1ac442d4a019402 0x104a569c8171573 0x6ba349c69309be) (w 0x2f7446d4add959e 0x2bce34e86990ada 0x20d2474c69111d1 0x23a456e4af98ab2)))) (q (q (q (w 0x174c2ea8693132e 0x205c3598ef515e6 0x164c40b86b110b6 0x23a670a812a8d63) (w 0x145256ecc131281 0x2cac2c945158e8a 0x16c5dd47458d62 0x265c77c4b238412)) (q (w 0x2ca635984370d66 0x1d12598cb4b1dcd 0x1d163598ef91652 0x2ae24fbc29113ed) (w 0x15da3a2c8170e8a 0xa441684ab98a62 0x2cde4638dd89653 0x1f8259cc51b107d))) (q (q (w 0x29ec22f4b4598ae 0xa1c099861d14f7 0x2d2e03d879c9693 0x1aca103cb23040d) (w 0x164c3a28ad3166e 0x113422f45938d62 0x1ace22684948d63 0x285a3a2ca330e15)) (q (w 0xa1c51a4a178ce2 0x2c8e2ad882895a7 0x2d4618581bd18a5 0x2d5651283a10b39) (w 0x17d42ed88dd17d5 0x20ac2e683e10bba 0x1d7434d4b5d881e 0x2d965ab857c96bf))))) (q (q (q (q (w 0x1ac05a802f024a 0x236c01780c496fb 0x12f407584909767 0x95e12b85f49777) (w 0x334c6c68ca30b3d 0x3b4c406459f8d3a 0x2f7639b849497b7 0x20fa5f4c1890f95)) (q (w 0x14c446e4beb8aae 0x24e6584893897e3 0x16dc54e82d30cf9 0x2a3c42e4c0b8d3a) (w 0x103c3ed4c1d906a 0x1b1460fc7250afa 0x1f844cb8c0b010e 0x1a741b38bf30cb2))) (q (q (w 0x161c0d685930ab2 0x1b145128c1e984f 0x11f43f085cb010e 0x1a741b588d117e6) (w 0x161c2ad8b230ab2 0x2e4c11085d90d2e 0x176634c81ad0352 0x11345d6cbad0c41)) (q (w 0x2fac2c985d8983f 0x21c0c145d99272 0x60c1f784949867 0x2d5262bc4ef1883) (w 0x940594c6b8b0e 0x2d5c75f4c77811a 0x3f44614c85993e 0x5c09440298052)))) (q (q (q (w 0x9405a80b302d2 0x230e5ba8e7a82d3 0x323e0d581ad04f9 0x326e0ff825b17e5) (w 0x1392653c5e71b3d 0x25a433e4cb5861e 0x13f423149698cee 0xce431888ad01aa)) (q (w 0x17fc12044fd853e 0xefc5c345ff8486 0x2e1e21484090816 0x236a06bc0d7055d) (w 0x340e6e08cef9426 0x8641108aef15b9 0x19345d98dba9a5b 0xdaa5d9ce0b0cf6))) (q (q (w 0x2dac4ec8555138e 0x6b43278c348aab 0x355662d8bf89a87 0x387a6abc7250d89) (w 0x26e259ecd93167a 0x2e0e438835d1706 0x373211cc2390815 0x304a6b2c8711aa6)) (q (w 0x310c3164c1398da 0x2c9c0d5829f0ba2 0x18c47678d1a9887 0x3542314c6d8672) (w 0x1f9268dc47509f2 0x19845d54d6b9dc6 0x1c0407b8be31a82 0x1cfc3b187330e86)))))))))) (q (q (q (q (q (q (q (w 0x39c41184661889a 0xd7c615835c9aef 0x26c64d886c49857 0xe8c5854d8586e6) (w 0x164a6c9c4090816 0x5542824dad86ba 0x136c2bd41558a02 0x14411f45058ab6)) (q (w 0x36de07e82d9171e 0x18826ecc1891031 0x1d40564df78b26 0x389677d88109c03) (w 0x10cc0488d931b2d 0x38de2ad85eb1c4f 0x15e2150c2a110b9 0x38de2ad84331c6e))) (q (q (w 0x38860868e210925 0x10cc2ad84dd178d 0x1f3451787c6978f 0x2f1c5e885749c8f) (w 0x365a5e3c4330ab6 0x2f1c1e08bd18e56 0x1bb63768230978f 0x2f1e5e383bf17a1)) (q (w 0x1f62376c1b10dd9 0x386a5e8c81d0312 0x945ec4b7996f2 0x102405684050bce) (w 0x168437889769c97 0x156c2cc81030fc2 0x392c03b8d3d09be 0x365c266872b07ce)))) (q (q (q (w 0x2f1c5bc8b6b04f2 0x10cc2ad82491c6e 0x282c2d04b7991b2 0x2f1e14886ca9417) (w 0x38de3c382f50f45 0x3b424986ff1a81 0x12403a46ff897a 0xb403ac0b3016a)) (q (w 0xf5e1eb83dc9c97 0x1c0a8877911fd 0x2c060668b0087bb 0x2502727c5310af1) (w 0x385a4f6c69713da 0x22ec1ae4e1781a6 0x4ac1d889869cbb 0x15042844127824e))) (q (q (w 0x1f746ea45418a0e 0x132c6ca8108930f 0x14400b88be9bab 0xd9c1d78e4c9ccb) (w 0xa641528d390b8e 0x3a6462a8c009c9b 0x348465a4c558532 0x2cfc55e449b8936)) (q (w 0x176667985d8957b 0x1ee20d2c78b0349 0xd8259fc8470322 0x34463db8f011a22) (w 0x6444244d2185aa 0x39ae47c835a9cd3 0x37965ab8a551bc9 0x205c738c18f0f75))))) (q (q (q (q (w 0x3a1e226883e9cff 0x1aca74cc251102d 0x28e405746b386e6 0x2c2407e8e7e9473) (w 0x2cd45954ea1920e 0x29244074ea391aa 0x2342524c81b101f 0x16dc0d788db179a)) (q (w 0x2f32760cc0f0b72 0x137c64c4bcd8a5a 0x1804694819b15e6 0x52c072822504e2) (w 0x80c54d86950096 0x2bce00181a90baa 0x2f9421e86931655 0x183a349c2770c02))) (q (q (w 0x264401a85d30876 0x1a4c0f983b10236 0x16fc782867908fa 0xb6414c8af3035e) (w 0xd616a8ea10006 0x42208dc20518a9 0x8920f9c4c5158e 0x126c34f85fb0bae)) (q (w 0xa8c0f9836900d2 0x6bc10185bd0006 0xa9401a8d390b7e 0x1a6750829905aa) (w 0x4c42fc844319a9 0xec60cd8d290afa 0x10ee34f85e31051 0xec655e85bf0761)))) (q (q (q (w 0x1645088bdf13f5 0xcec34f813300a2 0xec413885fb0c0a 0x380c69284851546) (w 0xc07380690cf6 0x6bc10185930b7a 0x2af43f08d390b7e 0xa9414c8035167a)) (q (w 0xb6475082d50236 0x380c0bb8d24806b 0x1e6c6c2879480d3 0x3614495849082ef) (w 0x1b1224dc8350763 0x3a1c30e45f98b26 0x19e644f88228bf7 0x3a840018153117d))) (q (q (w 0x1e5623b84668d27 0x19f43ca8cad1921 0x348426585590cf6 0x42416a82a50d26) (w 0x1f841518ea10006 0x1a4e73587e08213 0x393244fc2d50532 0x3994494823f03d6)) (q (w 0xb5414c82a51a72 0x3a84102803505b2 0x3a843c08d289257 0x326244fc89f0fc2) (w 0x340c6db80e503d6 0x19f437188bf0f02 0x24ac44f8d9509be 0xb6408487e1040a)))))) (q (q (q (q (q (w 0x42616a8ea10006 0xdac64c8691184d 0x3bac32680e5044a 0x66c5d9867b0502) (w 0x12c0a581f31c4a 0x2a6c1018bcd02a6 0xa6415182a5035e 0x4241138ea10006)) (q (w 0x39616a835d006a 0x193433e81f10189 0x4260cd8d9509be 0x5d419d83e917cd) (w 0x424298814b0d32 0xd4750829901ca 0x15f2072c2d506ba 0x19c02f81f31db6))) (q (q (w 0xc0a58b5702ea 0x365426f8e3883e7 0x170c0f881f30336 0x186c2f888628dc7) (w 0x28cc2e687610eb6 0x301c112857f1bee 0x111434e80a9014a 0x15dc1b48131081e)) (q (w 0x34947018e150afa 0x4046ca84df0c66 0x80c2db81f30336 0x169c37181af1c9a) (w 0xa9414380e51a72 0xc16c82990546 0xd742c980351d42 0xc3c688403585aa)))) (q (q (q (w 0x1d2201ac2d5006a 0x5d474a8117117a 0x80c11240e582de 0x1b8e6ec87d483e7) (w 0x21223c0cdd50cf5 0x2ac5f2489f9b02 0x348c7018576917b 0x22f43c0c55b0f02)) (q (w 0xa9469c81f103d6 0x14c01a80030546 0x3a8410181af009a 0x34a2029c29905aa) (w 0x6bc02980e50212 0xa8c1998203009a 0xb541ae8ea10532 0x3962ad8ea280a7))) (q (q (w 0x42619d814b1a52 0xc16a82a30f01 0x19ea3c0c0351d42 0x17c034816f022e) (w 0x34446948be50296 0xd7402981090f02 0xd616a80351d42 0x14e00180610071)) (q (w 0x742030c9dd035d 0x34e2034c2e3167a 0x66a084c30b0b7e 0x1a4183830d1132) (w 0xa6401a80030212 0x39140cd4069854a 0x182c6948437132e 0x97c69c86cf0b7a))))) (q (q (q (q (w 0x22641698bb117f6 0x814687811b127e 0xa8c152810900d2 0xc34e80350532) (w 0xa6456d82e280d3 0x34c45614109806a 0xd4152810905a6 0x365426f88e88213)) (q (w 0x2c2401a8d290336 0x1a40848e2d05a6 0xc1c716819a8237 0x42408d82e3061a) (w 0x2ea034c03500d2 0x42634e8d351a6e 0x228431484f514a1 0xb5614e8a928237))) (q (q (w 0x13d634d875d1ce9 0x1e062c98e990bed 0xfd2236cda508d9 0x137c33e48bd8832) (w 0x99c1b048bf861a 0x24ae3ee840491d3 0x17ac02b89290d6d 0x24a65af85f68d6f)) (q (w 0x2c24081493f881e 0x27763218b3a9323 0x284642d86af1091 0x325a549ce6d1321) (w 0x330434f85e71392 0x3b0c6118829060e 0x350c0d749c99526 0x3b0c4e483071926)))) (q (q (q (w 0x216c35188611526 0x233c43043079322 0xc1e5df8306919f 0x236a48ac9150205) (w 0x23546108579164a 0xc1c41448d58862 0x40c350882e860f 0x2726048840a9323)) (q (w 0xc1c549cb231cb1 0x2a8e28d8156860f 0x355434c8ae90eee 0x16623bbc203043a) (w 0x2c8c18381031272 0xd417149399cb2 0x24e65848938957b 0x15c17e890312bd))) (q (q (w 0x33f419b8339035e 0xc1c48a8ea919da 0x342a48acb091272 0x24e41838bb119da) (w 0x24e24afc9391206 0x257c18182fd182e 0x33844c8883085fb 0x2c2449c891505fa)) (q (w 0x2456438893885fb 0x3a3c3d8818d0f25 0x359c181827516da 0xbf472c855b122a) (w 0x1ddc3b842fd9272 0x32ec20e83371cb6 0x369c4e28935151a 0x1a7c4d58103177e))))))) (q (q (q (q (w 0x2c2417e82a51526 0x26ea081c3071272 0x3a5a17ec021003e 0x2c0400443038032) (w 0x1dde3c48816860f 0x3b3c4d9859b12dd 0x1458082e515d2 0x33d434f459b854a)) (q (w 0x1eda3c4c2a505ca 0x33c4214815b061a 0x346c27f8699080a 0xa944e988ad1b46) (w 0x38d248ac30305fa 0x32ec29e86990a6a 0x269422e86730646 0x22745c985ed122a))) (q (q (w 0x1a7c2cd82fd039a 0x274c17281e115d2 0xa9416f862b0586 0x166c21d8103070a) (w 0x22721c2c7890d3e 0xa941728385047a 0x2fa440643858d3e 0x160c0a78da28877)) (q (w 0x166c15285e70336 0x3f45ed810501fa 0xe14574827f060e 0x285a081c1030d3e) (w 0x6b44a043078b86 0x14d62e08c18870b 0x17722e0c4b510ed 0xb723c4cbe7070a)))) (w 0x155c6564915957a 0x70c1858914926b 0x1273 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(20,824251650810216583),(24,954875282531164297),(26,1121499123834839191),(28,53198934853679317580349574),(41,53199119393181497205833867),(48,8892141387679607881870),(50,779209057533853835),(52,76171514118675878886400139),(56,5111761493000788762842897069506698),(58,62871669684270893469147272),(76,113261375783055),(77,117659959230615),(93,1094496220117393614),(95,28110587807869520008265734),(96,136902151053457),(97,126033542186047456325828627),(98,65289816507438526236926088),(107,1089987120515678387),(114,139104932864207),(119,213858702778378),(121,72846562295392470035988656),(125,15033663640),(129,1094496767792570446),(132,133605629862103),(133,1085485721589465289),(134,12618090910408166268998),(141,9003105606939493245142),(147,8154379716068944035988),(159,213858971246598),(162,102816619585650),(170,67103500542408130997485714),(172,119859250954395),(173,123709286916303),(180,534852967607865303783185719431),(181,557140121031213908621675118728),(187,569517100915863111478911614992),(192,569520428339978032351050055880),(193,157231907782670),(205,12886179992),(207,105563586429025),(208,8892330563055696093323),(209,1121528813466951794),(210,91282754745906969293742122),(211,222104838832168),(218,31131758528153741401669642),(221,73148535495879095664435357),(241,126455515504777),(244,594274090083935937876026572940),(246,900821639964467334),(249,8707705472689860870283),(253,16913399937),(259,73148203427459769927303339),(276,130845172359183),(278,576487143736950822),(284,589326561757607511421084901543),(299,111225898279994890608189457),(319,133603213631627),(320,1080969475564880016),(321,31435871654542306642878486),(324,17833685210871661313736710),(330,757657087291571744494617780242),(331,34456525915544701768908806),(333,968375087236817043),(336,99517816004722),(344,1103514962096447634),(362,1094475326912929942),(368,330794342172799683370721218246018749218966),(382,1094484123408851079),(385,1094477526070321287),(386,4827649293459813953034050209955974),(387,616568194867789449712861855918),(388,972878136168620182),(391,1835161),(399,1116998273120755879),(403,91276150149420264703877134),(404,93693927983656080322551830),(410,132504104435864),(414,1094477526070542490),(418,8855473083357954695207),(420,576511335945879578),(421,72544035543942849479958575),(422,37478951172067865624117276),(433,30830707804499984368852998),(444,842267148361449518),(445,30830781564451929039388678),(449,7932924208295196278922),(450,1089973926376087722),(455,136354475212865),(457,1540279456911474758),(463,4237642504136466491769222900821201007961079848),(472,6937183316949163393809462680215574),(478,3099404326940615180298),(481,8191345281055680217227),(483,121510666289355),(484,599230082477750452835446833290),(489,1067475718978773158),(491,923349533773119624),(493,9298244511517264969931),(494,999919527625449619),(504,1504246261309063238),(505,1504246261309063182),(506,1504246261309030414),(507,1504245711217672206),(514,936862535504150670),(515,589326562237272402432670392518),(521,1121528812863299737),(525,13577366650333038387277),(526,1139534415682609309),(528,29017319088589939268976656),(531,132505379938511),(532,116562259992721),(534,8966090515553747280019),(541,113262583840846),(542,132506252378321),(552,1540294300318351379),(553,1558296054712582170),(559,1558296054712647706),(566,9187573055923462873261),(567,7504798598752878630140239046606888),(583,1558296054712647754),(584,1540279456911474710),(585,1540279456911376406),(586,1540278906820018198),(589,6937183316949163781141020933742614),(591,1139534415615697111),(597,72846562295392469431885969),(603,123155503587415),(607,968374537145081902),(608,1121529912375025817),(609,8486322008206566809616),(610,136903762043084),(615,136903694753961),(616,119311441690777),(617,76473708774696118665003160),(628,1094477525533565062),(630,544988887400505424),(631,1558295504352788506),(632,563016481593032760),(633,576491542320398358),(634,1080934286293073968),(637,8154397743114857177230),(638,8966135555948537143477),(642,1121520016233717961),(646,4722911466257004249113),(647,8265123232005697019962),(650,37480242601796606584487964),(655,139103053766856),(656,121510733349021),(657,1117027414004408500),(665,1504246261309030447),(666,72846562295386971605172393),(667,74962256122557184735379600),(669,1121523314097250473),(670,8191322754810400415879),(672,623989487837070846992120512666),(673,4722911480553876881456),(674,7708107968796173888456230609363004),(675,139104530211029),(676,136349642858551),(677,104584701487576381735501911),(678,4722776353871411855374),(679,9335065932723656450247),(680,12322888959833657655343),(681,623997044361407791259945992392),(682,8966131051799556874385),(692,576527280542253112),(712,891425031574052344718489354278),(713,1572993),(716,138555110064257),(717,1094506113641406611),(719,5030631862748276263157399928823974),(720,3539072),(726,100949475365900790123339790),(727,72846562295392470304424112),(729,9335137996364538454189),(730,1121523315976298665),(736,113643491678320666228826199),(744,1094477525533655194),(748,5132048860713192333393353023873197),(751,123158255755416),(764,3506368),(765,13651572463043227607090),(766,3440768),(767,71939572589096243238879400),(768,139104932995265),(769,15906513073),(771,4827783000353563953551885137477766),(772,1085498367919333552),(784,3408000),(787,224),(791,1094498969097773234),(797,113260167888974),(799,5030626909174582795743768891482264),(800,1013430877135978650),(811,1139547061408899245),(816,104878779481598909382877239),(823,616567590146571189319584022696),(828,6937153602761000305435512970862614),(831,1121523865061097589),(835,62481180045575623294736281731837919280),(837,589329281028905280860004360358),(841,106115221585966),(845,3473536),(851,37783396483980339681173563),(853,8117508742071639507089),(854,138551351279740),(856,12765664863547799822362),(857,103367400792108542871592982),(858,213856219643910),(859,4503224832916148438477140569186438),(860,213308745809960),(861,220455571390504),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,3449143),(866,3506304),(867,3514655),(868,3547451),(869,576493191252230170),(870,218256548134952),(871,130304678666394),(875,9150593972441799458873),(876,1504253408134668358),(877,827016490278240978391219650574),(878,1360184397399375886),(879,8154325639884241059904),(880,222656742391880),(881,131954281513072),(882,1918668573440794230794),(883,164378196393990),(884,12765561280206010277917),(886,752171509736661006),(888,3547439),(891,3088695),(892,1670866251771428886),(893,2548015),(894,3210102802479558344718),(895,299616249334424700353090347033),(896,3547447),(897,3416379),(898,13208332681418425950255),(900,1085491219147604103),(902,3547457),(903,576524531696156754),(904,3099395317538511470598),(905,11806479192865622130736),(906,27506272503542194532073478),(907,576509136654090295),(908,544999334170386520),(909,576529479565672540),(911,14631010331),(912,3023183),(913,3481935),(914,3514703),(917,123709622419609),(918,508960090381549647),(919,2596457950851484363688857282224150),(921,3449175),(922,8560262142083443318919),(923,3514711),(925,1835160),(926,132506185113752),(928,3514715),(930,2629760),(931,1824024375511933004),(932,139103053611165),(933,2351232),(934,8191340772507713495179),(935,1558331241366511698),(938,3449191),(939,11585073225236054728730),(942,3481969),(943,4722830383871055749134),(944,3416435),(945,3449203),(946,222654258888719),(947,9003105606937009922230),(949,3449209),(950,599232499111764944048062873734),(951,856730677555863171585989828686),(952,102816284000428),(954,576493741612089370),(955,12886179984),(956,14161502355),(957,3383631),(958,28455182449),(959,255041945181199821217651351566),(960,13577668391508072071215),(961,38689869442725882091987023),(962,576493741612023834),(964,8929305125891811532982),(965,1080969473349263407),(970,1103514964244193426),(987,15033630864),(996,1089990421198299282),(1005,100953792403915795887415310),(1006,14832836817),(1009,1080959577744744497),(1012,117659959230487),(1022,9150593984536695742522),(1031,846816881224440323224990384150),(1052,100953792421997814362005518),(1065,4722884429816101527578),(1066,9150675058121249792105),(1078,8781650092016033931406),(1079,1360149213027319825),(1080,16174817453),(1081,9150621011627119288416),(1082,12550815771),(1083,13872496542763753201752),(1084,1035947773545725979),(1085,1117024664621293736),(1086,5111781311528574055189794104475704),(1087,3481959),(1088,100617260703894),(1089,4722911480553876947000),(1090,74962256325246109491986630),(1091,8781623074816718921863),(1092,123709823869082),(1093,71939277598836844201033870),(1094,16980344949),(1095,4722875446807444709393),(1096,954876934080757899),(1097,3547423),(1098,11142297321521979711530),(1099,12550619179),(1100,842272097640358027),(1101,828762948495417479),(1102,133603213631658),(1103,126458871152742),(1104,133605831188693),(1105,123154966773825),(1106,15033565249),(1107,8781695141206178521223),(1108,1094477525801844870),(1109,71939388301816535211712654),(1110,133605831123122),(1111,1135043461982617785),(1112,109962371203209),(1113,67103352950441142543343768),(1114,837771247731761298),(1115,139104596893867),(1116,576527279736946744),(1117,106115288629401),(1118,12322933991431280402446),(1119,1121523865665069209),(1120,132506252411087),(1121,106114147623057),(1122,132504104542361),(1123,1085491220154351817),(1124,1117014765660536929),(1125,6899906536868590977174),(1126,102814874558598),(1127,16913465473),(1128,1139547609688015048),(1129,1013431426891784399),(1130,1139543211977195727),(1131,1040449725382910154),(1132,139103322103961),(1133,139103322218696),(1134,139102986444973),(1135,8781690611216795689130),(1136,3481903),(1137,1396217593001721878),(1138,1013429227197423769),(1139,1013431976714690713),(1140,106115221545105),(1141,71333523232276441975726225),(1142,2547999),(1143,963870386218524806),(1144,12953444525),(1145,1040432131183337622),(1146,9150593984536427307062),(1147,3416445),(1148,106114953126063),(1149,1139547611231617208),(1150,981887535050621074),(1151,8191340772507981660298),(1152,14899863727),(1153,132504104665263),(1154,18136064257745605194104854),(1155,842273747645841542),(1156,15973753039),(1157,1139543211977187537),(1158,3416411),(1159,2842967),(1160,8781690607368437637255),(1161,1139547611231748312),(1162,1121499123901980838),(1163,136355549806721),(1164,8892402596457726746766),(1165,1085494517078286505),(1166,132504104632488),(1167,117657945710681),(1168,911198831170329092483483123760),(1169,1071980420265517254),(1170,990912328639307915),(1171,1044962120432017583),(1172,576522881690370096),(1173,8154438275511772299406),(1174,1135009371148263485),(1175,13208413754460270542886),(1176,7121253957702868238488),(1177,74962293218737005958398120),(1178,127008694296751),(1179,842274297670213779),(1180,1121499123834757255),(1181,1080987070167130256),(1182,8523395675534191083655),(1183,941322698448764976),(1184,1089973926376145066),(1185,589326562126542392894805885066),(1186,792727552393306248),(1187,1245281),(1188,623996742093050392252958212264),(1189,1116998273120780461),(1190,8486484158686758821927),(1191,8117274542246028517515),(1192,102816753819802),(1193,626470808192523857961066045641),(1194,71937986182618902122774670),(1195,869296994879168658),(1196,17833574512392270791196678),(1197,55616786497414924738887814),(1198,136352327213111),(1200,8191291231260732743815),(1201,13651153631026661179442),(1202,8781487944834846146698),(1203,1116998270905163831),(1204,75264192533143952200892568),(1205,69520872399639044158505094),(1206,1071953479747092526),(1208,102815948431406),(1209,1013431976647655631),(1210,1085491220020134095),(1211,11142869348493644128270),(1212,83568722632727),(1213,1076474122610204806),(1214,569519521387309359251695526038),(1215,1013428127551529110),(1216,1094495120404332698),(1217,1040449725315760270),(1218,12765664862997775466522),(1219,1085498366912831664),(1220,1117015867454570701),(1221,8855301946026721869968),(1222,114912791191690),(1223,134704738697416),(1225,123709622509772),(1226,8929206034605582499975),(1227,136904298930380),(1228,1116998273120706712),(1229,121510196502728),(1230,9298280542513307254996),(1231,123709890977992),(1232,113643749955257344492765209),(1233,9187577558973267247304),(1234,972895730905047175),(1235,136903694622889),(1236,8966153567598267482258),(1237,16175128798),(1238,1013431426354913487),(1239,8818557095911009960143),(1240,576509136654090262),(1241,16040878255),(1242,16644833409),(1243,8302034750498101444753),(1244,1116998822675251352),(1245,1094477526070509718),(1246,123709958062285),(1247,9150598492536249622680),(1248,9335151511562608091308),(1249,83022926962826),(1251,123709958095049),(1252,71939277558301698171461777),(1253,977398780709625990),(1254,139104597319899),(1255,136905573990569),(1256,1094495120403939478),(1257,1094498968359362743),(1258,828762948898070675),(1259,9298280541963484373200),(1260,1013431976714674321),(1261,1121531011685253288),(1262,1139547611231813809),(1263,27506161805062804009533446),(1264,1071983718934585510),(1265,7600743172038122463310),(1266,71937727887666724293689483),(1267,8781690634858376126599),(1268,1040450275608486038),(1269,8523206506205483950226),(1270,9335142493365686681770),(1271,10470228112),(1272,62871522110316104501043340),(1273,1040449725517127830),(1274,1094477526070435974),(1275,284752808613771781502900035606),(1276,117657945956491),(1277,70370489188366),(1278,100616656593031),(1279,106114684649625),(1280,856682315837033564719473180678),(1281,999917878962176135),(1282,8781650092566125297799),(1283,105563317993536),(1284,71939277603338244805198022),(1285,576490992228941846),(1286,235846989168654),(1287,589328980125800619537413562570),(1288,16107962497),(1289,1013431975439179921),(1290,7674777866107433869448),(1292,1067476821644869837),(1293,8929174493463661822102),(1294,8523413698177427456135),(1295,9187550532427432263849),(1296,73148793777319922036564137),(1297,1121529913046130869),(1298,71939646596776410226475208),(1299,8781695141206782566535),(1300,76171514204273961841959128),(1301,4462667441652123926058495919726737),(1302,1080992019110232231),(1303,1558296054712582203),(1304,9298276039463033012434),(1305,3383424),(1306,1396163716999209010),(1307,73752592536779443454320793),(1308,515036255499018370953050669192),(1309,123709958037712),(1310,13873000952519625441368),(1311,1040450275608510671),(1312,1013430876397731993),(1313,101167352135815),(1314,106114617516185),(1315,1013431976446304413),(1316,846824134927031085112714854422),(1317,26297235985448724523532298),(1318,105563317338129),(1319,119861331779735),(1320,9003105606939157643476),(1321,459421589025406982),(1322,1013431975707648145),(1323,1085473625149415592),(1324,76171477315281164491440278),(1325,8597223194669492920498),(1326,75264635322574957228515506),(1327,12953452601),(1328,118209782145162),(1329,8191340768109532520587),(1330,9187573055923462873301),(1331,1581113),(1332,136902151184556),(1333,8781442908838840983698),(1334,1835164),(1335,225331384385924658206408327174),(1336,27506272508047443628711954),(1337,824242854582960266),(1338,616566986126441793166385987784),(1339,67103463590360541689962634),(1340,12549775387),(1341,1670886045396910106),(1342,102816619380883),(1343,1581105),(1344,8117522254519789093004),(1345,113652604392412726822567977),(1346,73148203422957272563351750),(1347,8781690634857772146863),(1348,16174817425),(1349,930969599781064652067789275161),(1351,4722884447410435317786),(1352,1040432130579177622),(1354,1135039612752363721),(1355,116009685147786),(1356,106114953126033),(1357,842273746907775115),(1358,1071983720075436198),(1359,819750801304248454),(1360,8523395679932774531207),(1361,76472860120839754557309066),(1362,73148203431966121018425546),(1363,1400667868462891030),(1364,1121529912375042229),(1365,1089988771796639931),(1366,1135044011537080521),(1367,98967926202513),(1368,132506252443863),(1369,8929224050653896777929),(1370,73148535482366097423524041),(1371,1094477526137757862),(1372,1139534415682797725),(1373,16711688345),(1375,71939646596776408078729384),(1376,8929061901822569136274),(1378,1121523315976560841),(1379,136903761952921),(1380,136902151110809),(1381,1121523865061171353),(1382,136902151102633),(1383,139104932823221),(1384,623997044324505296463363227822),(1385,1396214296614469687),(1386,1612416766616059942),(1387,108208048433055081739894822),(1388,8892393620597372199057),(1390,1089973926577488042),(1391,7969817691493336531089),(1392,10469466139),(1393,623997044361407791259610415304),(1394,73148314103421714820661446),(1395,8191340771957957787802),(1396,133603213631642),(1397,1121529911972421813),(1398,6494033123002691993736),(1399,139104933011692),(1400,130304678707373),(1402,1044962122311327951),(1403,8929237562002467578061),(1404,15101321302),(1405,932325396946477190),(1406,113809252556943),(1407,1139547611365736648),(1408,12550594707),(1409,134702725243034),(1410,842273745968119942),(1411,14020088512500852293692),(1413,121510599155912),(1414,12953264273),(1415,1121529913046376658),(1416,1135043461982617793),(1417,8523368657784717525126),(1418,139104395952333),(1419,1139543212782157992),(1420,1121523315305160857),(1421,133605831155925),(1422,9335169527061635563692),(1423,12618090910408166268950),(1424,12322934001327489499150),(1425,15101321294),(1427,134156727574675),(1428,11437499272096353927190),(1429,1139547610023706832),(1430,139104530170037),(1431,139104530301109),(1432,1116998272919207993),(1433,72846562326917117336223944),(1434,1121520016837714127),(1435,1139543211977195736),(1436,139103322218586),(1437,139104597442737),(1439,126458870825062),(1440,37783396502006285545832488),(1441,97318457401482),(1442,132503232192558),(1443,62478746394127924395127306217507848288),(1444,54105149440898290397438034),(1445,9664323599),(1446,8781618566815152193671),(1447,62476251402708055010567876863376916520),(1448,9187482952041386860713),(1449,224854087524358),(1450,71939646596776410226499790),(1451,123709890822301),(1452,139104060448981),(1453,120409073991837),(1454,7464521016999644019469331265601583),(1456,71939277553795349765021835),(1457,981904030141407378),(1458,1013428677374443677),(1459,614086269754247219197479911576),(1460,133603213615274),(1461,123709823770769),(1462,106114684625049),(1463,106114214731921),(1464,869293696008650897),(1465,12953493657),(1466,12953428113),(1467,133603213394067),(1468,1013423727491358865),(1469,120956816351372),(1470,557135888647129120346935074961),(1471,139102986313901),(1472,1121529913046163637),(1473,5030634335302997038112891980677264),(1474,12550750355),(1475,589329282357264529294382735502),(1476,7933036814230610911367),(1477,8191327264457341853834),(1478,9150670557827942441133),(1479,98416425255046),(1480,8966135548799832473746),(1481,130304208887976),(1482,1094498968963571890),(1483,73450582456316567458594962),(1484,102816082509963),(1485,71937949280120804455039111),(1486,71939609680754869359984774),(1487,968391031765778567),(1488,8781690629910171271334),(1489,1040455773166624934),(1490,8781636581217151434894),(1491,69823804979453883109982342),(1492,8855274904080005603375),(1493,111829918476942290041921591),(1494,576524531696025650),(1495,11437499272096421175334),(1498,102266259726479),(1499,1071983720074961031),(1500,1572961),(1501,1540297598853333017),(1502,1089992620221554834),(1503,16175055055),(1504,8486511180284925698087),(1505,8302034753797106557085),(1506,1013431976446255261),(1507,4722884429266077171738),(1508,1040450824827379878),(1509,309521584144435491192600977448),(1510,139103322087597),(1511,9187491980684071477455),(1512,136352328024184),(1513,1859699),(1514,1049465171377447046),(1515,8707673947492133757067),(1516,1035947225669755014),(1517,113262583808078),(1518,1932092074401251350),(1519,113259361722383),(1520,111225898279992691517685777),(1521,1540279456911474743),(1522,15033958544),(1525,15101321306),(1526,927847080649941007),(1527,55012618834602977764950150),(1528,1139534413736288413),(1529,1071959527463968938),(1530,1071959527463968941),(1531,133055739748507),(1532,1139547061408858292),(1534,824256600088977543),(1535,9298276039463032791218),(1536,1085464278964977830),(1537,534850549461060152197859377286),(1538,8523328107792261324935),(1539,71939609680763667063554182),(1540,8486466149785069477952),(1541,616563963369134864528970277043),(1542,995415378779332754),(1543,1089998668676251814),(1544,136901614207129),(1545,842274847291981996),(1546,55919534564749182701256838),(1548,8892402627797768110256),(1549,1013431975707648148),(1550,8929187972370599206938),(1551,4722888963654446407730),(1552,1139534415682822352),(1554,9298248963432396005392),(1555,12304603025426813230483029436420375401039351476803153808810063),(1556,98967926169768),(1557,12953485483),(1558,7600878270131204579382),(1559,614076294824805663717574508682),(1560,27506272503543844001349638),(1561,1288072927291588630),(1562,139104597442732),(1563,139104328622261),(1564,8781483441785578791054),(1565,1135028616763613340),(1566,9298172445126194438300),(1567,136902151110825),(1568,846837428277405361447641497622),(1569,73753441109525380443054255),(1570,1013432525933666450),(1571,67103352950441142543122578),(1572,8781690634856295686279),(1573,8781442908838773792903),(1574,6494042137350181625991),(1575,123709286916241),(1576,1071953480082710663),(1577,8228076619823022727334),(1579,7018560560291902968519433935601686),(1580,123159933321306),(1581,139104060121269),(1582,1139543212849725616),(1583,8191286724913870004366),(1584,111225640025577860217970735),(1585,134705611301043),(1586,7969898747490334834833),(1587,1135039612752502985),(1588,9187564045973885362352),(1589,73148793781826272322265294),(1590,73450582465323218702393522),(1591,5111783787408283668599256194359496),(1592,8191345281055680061597),(1593,1117024664621359272),(1594,131957033476281),(1595,7674638264415126954119),(1596,16711942337),(1597,584374197506495571929278423180),(1598,15503966415),(1599,1013423729169260689),(1600,9150548933144977547322),(1601,9150548930945954291766),(1602,1085491220153868441),(1603,12953444505),(1604,134704335896755),(1605,1080981022584717456),(1606,9039733359065974505638),(1607,1080969475833340078),(1610,1071953480082833547),(1613,1071962826737049773),(1614,9335043387783591919760),(1615,1085491220154228889),(1616,1085491219280551951),(1617,1071984816164249742),(1618,71939277603337694646222986),(1619,15503941839),(1620,138553498763388),(1621,1022416083205062823),(1622,15503966383),(1623,123709756252314),(1624,8302034753247417917647),(1625,1013431976379154636),(1626,1008925627905638600),(1627,7969822201690302128264),(1628,918831641232777354),(1630,73148793781826272322240712),(1631,225331384349031170059056332806),(1633,8781717634463827353766),(1634,13208337187767973437478),(1635,94018781479051),(1636,9298194954321929101383),(1637,16175194158),(1638,101167351849095),(1639,71937949280123555516113068),(1640,136901614297260),(1641,74962256325246109491724454),(1643,15033663632),(1644,113256610586695),(1645,72543851211627149206864016),(1646,136354877808745),(1647,134702188298408),(1649,981870491076845706),(1650,72846562218811482409656486),(1651,130302598029450),(1652,842259452384067718),(1653,56524108186546687029100686),(1655,9335065933273814474897),(1656,76171477315281164759916679),(1657,139104395952301),(1659,139104060448987),(1660,1013431426757615773),(1661,15101190319),(1662,842273747646120104),(1663,1135041812513841332),(1664,932341341542989959),(1665,1139534415682281617),(1666,12618090910408166268953),(1667,62871669594184056575180936),(1668,8191345281055143190685),(1670,6789226074074460078218),(1673,1094477526137757831),(1674,6899911046515666509959),(1675,8191349782456284315798),(1676,103367622207080622914215958),(1677,121510397894811),(1678,76473708779200820958142636),(1679,136903225057464),(1683,828762948696760467),(1684,15033958556),(1685,73146727512274246242238635),(1686,76473745411448850015985837),(1687,1040432681274720431),(1689,1835152),(1691,15973671119),(1693,9298280542513239957673),(1694,15503990991),(1695,123159128309838),(1696,11437499272096421175318),(1697,139104932987061),(1698,8523413698176957669511),(1699,824254950418882710),(1700,102816082665619),(1701,8486430115490425069607),(1702,119857236893723),(1703,126454307356774),(1704,1139547611231748280),(1705,136905372475561),(1707,2744448),(1708,8117486221324723585168),(1709,1396215943801389078),(1710,9150620988537844391975),(1711,1085495069049110694),(1712,1094502817254269129),(1713,1094495120404390089),(1714,16712081601),(1716,1396163716999208998),(1717,911196412064140109638250856502),(1718,1819518574713471015),(1719,968358042658816138),(1720,1139544312495046824),(1721,1008919572671488015),(1722,114910240563337),(1723,11142914363599129722894),(1724,8855301948225745174700),(1725,1013431426757140633),(1726,126454038577217),(1727,12953444497),(1728,126456722931809),(1729,1099011913835569335),(1730,4722830402015615115286),(1731,12322888959833724805134),(1732,1040432681274515591),(1733,8781582520977380950155),(1734,69823805015486530030190735),(1735,8781474434586323828871),(1736,117651435364375),(1737,71939277616853991556767886),(1738,1121530462734844057),(1739,123709555335313),(1740,8302034751047857315985),(1741,1013431976445845649),(1742,1013431972486389905),(1743,15973703887),(1744,13577312602188029632529),(1745,8966135553199758000274),(1746,9187573055923462873297),(1747,16175055023),(1748,1121529912375124149),(1749,101716839465128),(1750,1507457),(1751,797232252337733780),(1752,16174817455),(1753,534854781291855221996496420998),(1754,8302034753247350784207),(1756,1013430876934668433),(1757,76473745672679621185970321),(1758,1121528813467713756),(1759,1013431976244519052),(1760,1013431976714248337),(1761,139104933011676),(1762,1121520017106231513),(1763,2176963526717933445159),(1764,1013431426891849881),(1765,16711688373),(1766,136902151078056),(1767,9187564039927510958281),(1768,1121520017106133149),(1769,1121520017173250205),(1771,1139534415480987802),(1773,1121530462734917785),(1774,828762948696744074),(1775,1121523314298642585),(1776,1013431976647590045),(1777,8302034753246813847705),(1778,9187491980682728808593),(1779,106114953052305),(1780,1071984270166507591),(1781,589329282504815960585777045638),(1782,824256598612434990),(1783,1071953479478657070),(1784,12214525975),(1785,8781442906089055207470),(1786,132504104665134),(1787,3408064),(1788,102816216883354),(1789,869297544769151130),(1790,1049439880529387670),(1791,106114953125934),(1792,515044717905901143068024848520),(1794,1121528812259319953),(1795,8781492448434943303822),(1796,8781474434036165386382),(1797,1139547609419391129),(1798,76473745663672971553325268),(1799,9335174031209408135340),(1800,132504104665268),(1801,9150404794861318774800),(1803,981883135527706767),(1804,981887534513750154),(1805,1573020),(1806,10200997911),(1807,1121528813870317752),(1808,846816881224395287228716867654),(1809,1544764912113598486),(1810,119859653607514),(1811,71939388301824232397332625),(1812,1040432130444902538),(1813,7674750842310646415500),(1815,16174817326),(1816,810742501195522185),(1817,990887036314665105),(1818,119857237680263),(1819,9150269686871960772624),(1821,119859250946183),(1822,131945757810735),(1823,534850550051423518200243028102),(1824,6789217056979600720008),(1825,139101979648157),(1826,534850550051491072194787803270),(1827,104580127014836859749089308),(1828,601707171445247327774319198361),(1829,515044718053547166446818369681),(1831,1139534415682732189),(1832,9150512902143969075257),(1833,62871558918227612193112203),(1834,1835200),(1835,8892330556458291216526),(1838,12953419929),(1839,1278104),(1840,106111194562672),(1841,106111530041441),(1843,8523413698178098471065),(1844,1835033),(1846,16644964481),(1847,7969745625102869921927),(1848,1245249),(1849,102264245854266),(1851,1085497266528452713),(1852,927843781712404495),(1853,106114416181401),(1854,9298167937122211668057),(1855,1573016),(1856,12953395353),(1857,96718788444595699669467183),(1858,113643749955257344492838937),(1859,119854485659731),(1860,8855473044873370263623),(1861,954862089062776981),(1862,10201260055),(1864,1013431976446206097),(1865,842272098244427930),(1866,6641535016349532831884),(1868,105560699969583),(1869,16175071425),(1870,139102986346675),(1871,67103500542408132071235723),(1874,981886983817609243),(1875,8486466157489234174016),(1876,1139543762806513837),(1877,131951865561200),(1878,5030631860934739919246071394664592),(1879,1245328),(1880,1581239),(1881,119856969154650),(1882,133051377188978),(1883,8892344075504718651545),(1884,136349912072312),(1885,1013431975909359769),(1886,1013431976647139473),(1887,1085491220154384537),(1888,626472924439938016662775038118),(1890,136349106503705),(1892,7932928714643803816070),(1893,72846562281876172924600518),(1894,1414224295265525786),(1895,133605830647955),(1896,1179713),(1897,113259898847297),(1898,13651725588179337232434),(1899,32946770737707701399781392),(1900,71939277558301698507194507),(1901,623997044361407779714067169424),(1902,8302021239699354034383),(1903,73148203427459772142018699),(1904,1139544311488717007),(1906,1139534415212961996),(1908,138554572284025),(1909,113262583742542),(1912,1558296054712647739),(1915,123159933616218),(1918,1278017),(1920,15033958552),(1924,4722830383870988599310),(1926,7969961800084342595720),(1927,601707171592830304607492587702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b2a4afc1c70fc1 0x38f4118496f8bc6 0x1e740c988169323 0x285e16189b8938b) (w 0x682546cc4f0eed 0x10ac28241a18abe 0x426084811a8a0b 0x2d8208dc2ff13a9)) (q (w 0x17a448849d58bd6 0x2a4e53485929223 0xf0a55ec5571841 0x157c76f43c3924a) (w 0x24c6498819a924b 0x29da545c6a11515 0x6a40294a77800e 0x23562ad88d480a7))) (q (q (w 0x1cba561c5931191 0x17ac4a1472f8d42 0x2b6e2ac8cb29287 0x1bfa579c1ad1825) (w 0x14435b46ff85ea 0xc1e2db83068d6f 0x150a4dbc559136d 0x179467245438d52)) (q (w 0x2c962448e209613 0xc12317c62f18d9 0xb844f943058352 0xd2e2c9834a85c3) (w 0x21f2343c6a90d0d 0x2a4c2cc487d9dd2 0x220e354888293e7 0x2b4235bc0030d6d)))) (q (q (q (w 0x9741824a938bc2 0xb861c482e0860b 0x15520c0c5590301 0x197c43e45558aae) (w 0x2b461c0836a90fb 0x2bba59ec5eb1b3d 0x16dc1b5869707ca 0x26401143e58c86)) (q (w 0x2d863ee88d696bf 0x96636686f304b1 0x1b363d186a90f3d 0x20f2379c1870f99) (w 0x20cc3cb88410b5a 0x1f6435487d49763 0x6f60de87e09767 0x39525f3cd571071))) (q (q (w 0x20e47754be99d62 0x17ee3b085fa97f7 0x6ba609c5eb1b15 0x5cc0cd4c179d3a) (w 0x308e2ac830e9843 0x5740ac804b02f1 0x1eb417d880898ab 0x324617a856898db)) (q (w 0x1fea578caf10d31 0x3082649c8230286 0x1ac05a4c2198aa 0x3266028815c992f) (w 0x1a744b28201048d 0x1400380969967 0x1f840ff82469977 0x251a660c07717be))))) (q (q (q (q (w 0x308e2ac88491846 0x212c4268873168d 0xe3c40e4b47922e 0x2064177886499ab) (w 0x50c3c248658fe6 0x338661583368f0b 0x312a23ec47d0cb9 0x1a2a625c2630d3a)) (q (w 0x6a434e85831956 0x32ae161835c8d17 0x1a7400a80110489 0x315662a8172802b) (w 0x128a672ce1709f5 0x17ac3f0454f8a9e 0x141c5de850899db 0x33d65b987b6977b))) (q (q (w 0x3432531c3c514c5 0x20aa08dc2ff0236 0x3dc3f74d0b9d12 0xce01980c49a1b) (w 0x2cca563cac71595 0x1e623eec47b0fba 0x67c3e78813033a 0x67e20b8806833b)) (q (w 0xe4c5f18c2d1a19 0x3b6408547cf8922 0x42e2f1837d084e 0x2cce13f82091139) (w 0x32ba616cd1313e9 0x12147454d0f829e 0x3792688c1730672 0x2c2a690cdd3087e)))) (q (q (q (w 0x31fc6cb8dc11426 0x271c4c74c7f8ab6 0x36624c7c5311572 0x348e52a8adb1326) (w 0x16c42f087dd1451 0x34961868d949453 0x34c626588c10301 0x16a46c387210bed)) (q (w 0x94c5ef877e8e43 0x34e646c89ee9a6b 0x14c42ad85eb1c4e 0x359e1318e4a9aab) (w 0xed434a86710b89 0x2d41cb808919ce 0x2b6c63b80c50166 0x14c446d8c4f005e))) (q (q (w 0x6a40d6852d0a52 0x1cd47004c7784ba 0x17141da83970006 0xbc6b381af1c16) (w 0x2b6c46d872b18ee 0x14b42988529189e 0x31dc6bf819a98ef 0x1dda63bcd550a62)) (q (w 0x14c463b89ef190e 0x1cac01988da98ef 0x14a429881ab062a 0x3dc14140338a5a) (w 0x2acc56d428386e6 0x146c29685590176 0x1dfc3c9431591b6 0x1f62559c78d0f36)))))) (q (q (q (q (q (w 0x1f543e88bb30e42 0x61c3e54721830e 0x1ddc7588ab30e42 0x61c3ea472197be) (w 0x16a414147cb8832 0x1e343cd879f0f46 0x103c2bd8b230f96 0x1c82141c7771d62)) (q (w 0xc5441a828314fe 0x1cac1ae82e70632 0x27bc69c87770fc2 0xa0e63b852d0a62) (w 0x1f603e82530efd 0x6a41d58aff10f5 0x4dc6d68a8e862b 0x1f4c28586950ce2))) (q (q (w 0xcec40247218a62 0x1c823bfc1330272 0x146c41f8b7f0442 0x884577885d16fe) (w 0x1c8457288348e43 0x2bbc29488db074a 0x1c865bf851b0442 0x8843e5caef10b9)) (q (w 0x1d8c5d587f094ff 0x20fc22686e90e7e 0xa4437c8baa9567 0x1e9c3e687c501da) (w 0xc6433b86331566 0x146c298850b05ce 0x19f4758872116fe 0xd5a37cca7f0e42)))) (q (q (q (w 0x92433e82e70e8a 0x164c40b833f0e42 0x11341488bac867f 0x14c419f87cd0f8a) (w 0x19dc3198b7f0a36 0x24c219fc5930e42 0x2dfc29881a9035a 0x1be4390833f117e)) (q (w 0x2ce45bf433f94fe 0xa1c19b88048df3 0x1dfc22f47458c3a 0x1cfc3b187448eff) (w 0x86437c844d0efe 0x2dfc33b86330a16 0x11345a446f98e42 0x1f1c3e6833b066e))) (q (q (w 0x14c428582190df2 0x1c8433b86330a36 0x20d453f833f16fe 0x236c1d0857a867f) (w 0x2bbc19f8559150a 0x2dfc28d85290442 0x6b41108bf9067f 0x1be477280ba8df3)) (q (w 0x1be65bf851b0a5a 0x1c8609782c10251 0x205c0c485310fa5 0x1dfe58088fc8e8b) (w 0x50c3e389511d25 0x24c60f38133026e 0x1b365ba88710d99 0x6ba53fcd4d1d49))))) (q (q (q (q (w 0x1d14019cb730066 0x2b960c387d29567 0x2acc5ba8aff8f3a 0x26e23a2c7450a62) (w 0x3ac40d6835f067e 0x21c6bf87a89567 0x60c5dd89ef0c76 0x1d0c39f88930e66)) (q (w 0x1fa441a850b08be 0x156429887451d62 0x113475a473f8ab6 0x14c43a288350e7e) (w 0x24c41888eb90ab2 0x14c41af874506ba 0x112439f8eb88e87 0x1d1449887430c5a))) (q (q (w 0xb0c15d835f0a62 0x1ed239fc35d0622 0x1cfc3e68743830a 0x1cfe2ab85310e8a) (w 0x27bc139803100e9 0x2acc2b6873f035e 0x14a4296856b0e8a 0x14c43a2819b0a62)) (q (w 0x1cfe32189ce80eb 0xb7c4ef84b90fe9 0x39c07b80f501e2 0x1d161c9849508e2) (w 0x25b23d4ce9910b5 0x24c634e8077010e 0x29024b6cc4f1481 0x174c29a4ab38886)))) (q (q (q (w 0x2c0603a88dc8a6b 0xd7259cc35f1c35 0x6bc59c8b4983ce 0x386c03a8b2d1602) (w 0x1b0c52f8d409673 0x34643fa4a5f8da6 0x1ccc7588a5f0fd6 0xfbc0c147f58da6)) (q (w 0x1fd433086ff09de 0x1f5c3ec87c5089a 0x1eec75881850f9a 0x155c59c8a7f106a) (w 0x2c8c2ac8eb10fd2 0x1bfe70d860116da 0x1f5e3d681850f8d 0x1bfe70d8b6d0dfe))) (q (q (w 0x1f5e70d8b6d0fad 0x1f643e282910a19 0x20d461f81851766 0x3ad2286c5591d62) (w 0x59442947c596da 0x113433086a91de2 0x1e9c3de87ab0f82 0x1f1461f850d0f6a)) (q (w 0x3ac45b686ff0fae 0x2ce42ab8a7f1c36 0x399a0b2c559106a 0x1b5447089770b0e) (w 0x21c12489ef0306 0x9cc59182610fc2 0x3ac453f8b3902ca 0x20d46f885571c36))))))) (q (q (q (q (q (q (w 0x59670d8eb10ab2 0x1d45b988dd035d 0x59672f81651c36 0x14363b0888d1755) (w 0x1b1c3f88eb10bf1 0x1bfe0a1883e8d53 0x1fac758818f1021 0x1f923e2c5570286)) (q (w 0xd7462a81731a4e 0x6bc34b82c3058a 0x237440b47d7982e 0x1e4470487e08feb) (w 0x223603b87e517da 0x3ac41af8a990f19 0x1fd43eb81ab111a 0x1f140c78183031a))) (q (q (w 0x155c2ad869d0d52 0x5ca354c16500ea 0xb1416f8c55019a 0x6bc60b86970586) (w 0x38cc71d83048f8b 0x1e1c3f08e090f8a 0x60c0c98077010e 0x3ac43d787b50286)) (q (w 0x1eac75885930e96 0x156c34e86a90f62 0x3a342ab816500ea 0x26e2182c559106a) (w 0x1d45968dc31d62 0x1eec4d0885e8d53 0x18cc4b385fd0ed6 0xc1403a86971b86)))) (q (q (q (w 0x1aa42c98559106a 0x1efc0c7881a8e97 0x1eae2c984f30522 0x1eaa3e2c18f102d) (w 0x20d44bc874b12ce 0x1a5a3ebc3050ab2 0x1d43eb835d142e 0x15f23ebc305058e)) (q (w 0x1a5c33987f58c06 0x1d41af835d0d32 0x25e417387aa911b 0xbb43df49a1906a) (w 0x297e5d58817142f 0xbb63da82ed1021 0x37dc3d5876114be 0x156441a855712f2))) (q (q (w 0x1f5c446874b060a 0x2c7c50b4a5f8c66 0x1eac39b82ed1492 0x268433d84ad0d8a) (w 0x1f5c446859314be 0x155c18289790e96 0xbb64028559106a 0xbb41ae8bf11175)) (q (w 0x38c4094430582ca 0x1c066822300e6 0x38462a817302f2 0x1d2e32c852306d2) (w 0x5e464e806d12d9 0x1eae0b282ed00ea 0x48c2be83e10bb9 0x79c0f78c190f56))))) (q (q (q (q (w 0x1a64176869d0352 0x1f5e03a86970c92 0xeac5f386ed0b45 0xe845ef878b081e) (w 0x2ac1b587e10afa 0x3264535811f0246 0x2c8c0ba8b7b02f2 0x33cc72182210446)) (q (w 0x1a743eb81af1726 0xc142c985590ab6 0xbb434c874b0c92 0x1d434b855702ca) (w 0x8c450686ee8157 0x4bc2d180e70362 0x103c1d583ad17ce 0x15f41d08bdf0f16))) (q (q (w 0x1cac1b5896d0fc2 0x5d45bd813314d6 0x884111821d1646 0x156c34e8cf31c86) (w 0x59417685570ab2 0x192434c83050b26 0x168a08fc0750d2e 0x8c40d8885f147a)) (q (w 0x16842fe86f10ed6 0x5d42568e3b0722 0xd941f083e90afa 0x156434e85dd0f16) (w 0x2f7c31985930aae 0x10f452041238ab6 0x1a6418281230ba6 0x1d417686970c92)))) (q (q (q (w 0x38ec0ba412382ca 0x177426e839107d2 0x7ac132857d0b46 0x1f840e08cc30c06) (w 0x15642ad869d0246 0x1a640b282ed0aae 0x45c3fa412380ea 0x88e34e8d47199e)) (q (w 0x174c17181b11aed 0x2f7c176872b022e 0x2f9c5ae44dd8ab6 0x13742be840f087a) (w 0x2e4411187e117be 0x36c622855b0b06 0x16843788649193a 0x164c091869b0eba))) (q (q (w 0x2ac08f81af060a 0x1a6434b874b0ab2 0x155c03a816505da 0x5d45bd8c988247) (w 0x25b41f083e9015a 0x47c0d78123005a 0x1a5c3a586490156 0xbb403a85570d32)) (q (w 0x64c3cf40ab82ca 0x64c3c6411f9032 0x64c3cb41238fca 0x194c3d542239022) (w 0x1d40d680df0d2e 0x17720b2c16505da 0x15f434c83e1087a 0x1a5c32682ed09be)))))) (q (q (q (q (q (w 0xfa60b280ab00ea 0xc544988b550fb5 0x2c8c2c386c50e4a 0xfa4679833f043a) (w 0x1a6434b8dc307c2 0x164c2ac855b0d3a 0x103c2ab883f060a 0x59405584df0afa)) (q (w 0x1f82055c2ed00ea 0x36843cd41659946 0xbb61b98ea71a16 0x206c4318da10f41) (w 0xb242c78d0c860b 0xc142268bad092a 0x20d46dd8d6b05da 0x245439b87550eba))) (q (q (w 0x79436285fd0d36 0x2c8c31985930b4e 0x104c4e7835d0cfa 0x15642ad831b1632) (w 0x155c03a883f0156 0xc2c6fe867c8593 0xd619b8941006a 0xc164e783331a21)) (q (w 0x38c6dc80751939 0xd41828339028e 0x273c3268e0f0592 0x1d40558acf035e) (w 0x59603b8164806b 0x383c0d782c90335 0xd601a8075159e 0x1a5a164c31706b9)))) (q (q (q (w 0x160a182c0750ce6 0x15647068d5107ca 0x1cdc1d843158aae 0x245436288350fd2) (w 0x1ee21d8c5b903ca 0x3ac3da87bf0f06 0x1b1439b849b106a 0x12b426f84d5062a)) (q (w 0x15642ab82c90b26 0x156c34e8cbd060a 0x135418a83b109b6 0x164c25684df060a) (w 0x15642ab80ab0592 0x6bc16480351646 0x27b201ac075159e 0x6243ea42c99d62))) (q (q (w 0xdcc3a284ee860b 0x21744288a8f089a 0x1cdc6fb890d106a 0x289441f85930d8a) (w 0xd9419c85cb0266 0x177416181ab1d3a 0x1a7434c8697163a 0x2c8c03a80ab0b0e)) (q (w 0x156c2ac8557006a 0x1a5c6558b1c862b 0xc5601a8075062a 0x32ec1618c390641) (w 0x23f46bf890304d2 0x155c2ad869d0ee2 0x3a7461543219d62 0x35fc5c143b180ea))))) (q (q (q (q (w 0x22ec3b88eb10642 0xb241d887711206 0xd418a8b150156 0x2712164c0750d2e) (w 0xb2403a8b151566 0x307c4164315862a 0x1ed2190c8211046 0x20cc40888431d0a)) (q (w 0x34143dd43b18b26 0x217c41a885d123e 0x18cc51987690762 0x1cdc18a80750d2e) (w 0x155c16485930d8a 0xe42164c559006a 0x7bc2d142fd85fa 0x1aa218ac1c5156e))) (q (q (w 0x192c0d78b4916da 0xec603a82c90d2e 0xf96152877f1101 0x3dc11786fb0599) (w 0x217c3f8808705de 0x126e476818287d3 0x21c17780f7146a 0x137641a885f0fe2)) (q (w 0x1f845f982631da1 0x156434e8b2309ba 0xcec0998337050e 0x1a5c32581af102e) (w 0xd416483b100ea 0x10643ce464d8156 0x2c8c42d85f50ca7 0x95a2fac24904ca)))) (q (q (q (w 0x14d434c42578832 0x1a5c32581af0c92 0x14d6164869d00ea 0x2c8c42d82570f39) (w 0x1a642e685f50a6a 0x1a6c3ae8771102e 0xb2434b864b035e 0xec42c980750156)) (q (w 0x312c2748efc8beb 0x205c19987710bea 0x1d434b864b035e 0x193405582c90762) (w 0x81462580088beb 0x216c12883e88d53 0x1bb63f08559106a 0x192c0d782770a69))) (q (q (w 0x9de03a82c90d2e 0x1aa413b86ed1645 0x1a5c32581af102e 0x7d401a83b100ea) (w 0xa1c1648b770c9a 0x9de05585f50672 0x20d43ce824f07d1 0x99429a424f9dd6)) (q (w 0xb2434b864b035e 0x1ec41c43e980ea 0x95c20c875b0ef6 0x2c8c42d859f0f3a) (w 0x81400481bf07d2 0x188c13b824f0fc2 0x17d419c8b77050e 0x1a642e6864d03ea)))))))) (q (q (q (q (q (q (q (w 0x192c0d788170b26 0xec42ad80750d2e 0x155c05580350592 0x79c62840358ab2) (w 0x2ccc1f28c2d13ea 0x6bc01a82a51102 0x1a7416486970c96 0xd605580750aae)) (q (w 0xd457882a50bb1 0x2fd20dfc0750156 0x2ac34c82210d3a 0x205a127c03500ea) (w 0x370c3f08b0109ba 0x2c8c5e685590f12 0x4cc578828719e6 0xd403a86990d9e))) (q (q (w 0x20fa127c24f0156 0x3ac415281bf184e 0x1a64110821d049e 0x1a5c5788bcd1646) (w 0x155c03a80ab006a 0xd44e388d0806b 0x148c2bb4075979a 0x1a5c0d6803500ea)) (q (w 0x20d4547892080eb 0x13ec5ec867710aa 0x17cc2d38e351c2e 0x1d7440b885b04a2) (w 0x142c75885930d36 0x33ec3f081330d22 0x173410e833b066e 0x1d4298851b18fa)))) (q (q (q (w 0x127467240ab806a 0x2f340558d170a9e 0xcec19b852908ce 0x14c428d821d170a) (w 0x14a40ad803500ea 0xd42bd40ab80ea 0x265c03a852902b6 0x2f340d680ab17f2)) (q (w 0x265c19f81f28157 0x55c025cbcd0096 0x17b46a481ff0676 0x6b401a8bf90d3e) (w 0x2ac03a851b0a62 0x25f460e883e837f 0x17b411f8ceb05b2 0xcdc28585930d3e))) (q (q (w 0x386419d80510266 0x8742948b8508ce 0x146c05581bf0442 0x3ac401a80750a62) (w 0x7ce4c98ab4837f 0x22dc14386330641 0x2a3c099833b0672 0x20b446d81f31042)) (q (w 0x142c5e680351046 0x29e45d6423f8a36 0x142c127c44d151e 0x1d43198eb10b26) (w 0x2a3c41a4277906a 0x9dc45b833b0266 0x1d475885930a16 0x3b045fc427790ba))))) (q (q (q (q (w 0x2410e81cd070e 0x6b419d8a9b14fa 0x1d446d81bf0352 0x7d4043822e8593) (w 0xb4c1c38ec08643 0x16dc025867d0012 0x2f340d68bf9132e 0xb2403a88db037e)) (q (w 0xb260c787b48097 0x173412b87971a06 0xc8419b8b850096 0x94434d875d11c2) (w 0x9dc36f88410fbe 0x17a428d85630d02 0x6fc11f80350d3e 0x3ac42c980750156))) (q (q (w 0x12c0f988da8097 0x146c5e68035037e 0x10f4634404b80ea 0x265c19f852911b6) (w 0x1d402586570baa 0x14c4551404b979a 0x2ba42cd821d0d32 0x12c34f889d04fe)) (q (w 0x2b4140404b806a 0x1545894075843e 0x15644388d70816 0x2272055c30d1b11) (w 0x243c37441bf8436 0x30aa11fc44d163e 0x95e19c833b053e 0xb9213bc72507ed)))) (q (q (q (w 0x1474504427f99fa 0x2642ad85e70aea 0x252c07e81cd0046 0x5bc09989fa853f) (w 0x1cc39080df01ce 0xecc1d2829f035e 0x17142e5887b06ca 0xa7e0f780030b26)) (q (w 0x164c169c93f0af9 0x3744447880c867f 0x89c2c9829f067e 0x1e2c40c879100f2) (w 0x106469a429f8b4e 0x1e4440c88150fca 0x1e6c3af878c867f 0x2f7c19f83878326))) (q (q (w 0x156c591883501fa 0x16dc6e98adb025e 0x164c1b283ab0766 0xcfe5f2878b0eee) (w 0x137c2d38b5705a5 0x156c5ef838685a7 0xcfc6e9829f061a 0x137c16983ab0b6e)) (q (w 0x1e2c5f287770b26 0x3214526429f823e 0x32143c342d38f22 0xb4e169818f0326) (w 0xcfe22686611de1 0x5d21c3c0251cdd 0x179c51343b180be 0xfa6758881687cb)))))) (q (q (q (q (q (w 0x28ea1fbceb11e01 0x50c27744dd8866 0x179c4f34523889a 0x153e76883e88a6b) (w 0x3842e6c4730251 0x34a407e802518e2 0x10cc758842907ee 0x148469445d98abe)) (q (w 0x3ac421784330bb2 0x15d43e486408bb3 0x40c0a788490a3a 0x341a2bac3ed0abe) (w 0x34a40cd8af7004a 0x23c75881970aea 0x17641f6855f0206 0x28e2081c3e90a9e))) (q (q (w 0x157c5df45759686 0xc00281028bb3 0x17241d788c08207 0x3ac45f245c58b8a) (w 0x374459a85768beb 0x17ec31046419ba6 0x344c18a8c2e8bf7 0x3ac41c685350b0e)) (q (w 0x156c187869d0006 0x1415289a88c97 0x10cc1fb464d8206 0x1f02348c54f0cc3) (w 0x20dc43488431a0a 0xf5431b84208d53 0x150c630887706e2 0x31821b8c10d04a2)))) (q (q (q (w 0x12c412885431dae 0xf563d987bd0972 0xdc2210c18f0f81 0x63c3da87bd07aa) (w 0x20d442e8d7d0842 0x1d6c3b483f70ac6 0x164c2fc8a330e6e 0x153c04f83e91d62)) (q (w 0x40c32683ed0fc2 0x156c6c985788207 0x23c2f183f71182 0x40e34881030a9e) (w 0xf5c6834371861e 0xdc42ad8709190a 0x940478003086a 0x2ca1b8c54f0206))) (q (q (w 0x18de21983d596f2 0x8c4c4847f15a1 0x9f40ef802915be 0x18dc07e80b300ea) (w 0xdc4758808f004a 0x21ca13ec1030a9e 0x94449485431b02 0x212a23fc38f0b26)) (q (w 0x103c23fc47f032e 0x941b8863704fa 0x23c1f48eb10206 0x1982081c7e10a9e) (w 0x9f62a78103180a 0x40c13e864b1279 0x9fa081c54f011e 0x3824219855b12c2))))) (q (q (q (q (w 0x23c2f58e07038e 0x9f6081854f07ee 0x30a467e82ff05b5 0x914703827d01fa) (w 0x17ac0e38d011c12 0x40e2a7808f0206 0x137c27084d91969 0x3f42a78025025e)) (q (w 0x348213ec103061a 0x3ac41fb819b0ab6 0x40e13e81030a9e 0x9f61ef83d91409) (w 0xf921b8c18f0f79 0x1cdc24844d98b62 0x2a84170899489c3 0x734001856114c2))) (q (q (w 0x111c047840c85c3 0x13941b483cb1412 0xe342f38003061e 0x329c17083e50b6e) (w 0x179c491444789b2 0x111e1c68447132e 0x111c2ad8d8907ed 0x111e26c83e518ea)) (q (w 0x156c2b9827d1411 0xa04523807084fb 0xf2c2068095176a 0x10cc0ad84250a8e) (w 0x156c55481af04fa 0x179c758844717d2 0xc1f285b9071a 0x136465382e10206)))) (q (q (q (w 0xb7a038c5350b0e 0x15ea13ec30d01fa 0x32241588b0f02b6 0x365426f827d18c6) (w 0x156c0388005061a 0x3ac4320819a80e3 0x2692038c0710ab6 0x40c038427d8996)) (q (w 0x4145a6407184fa 0x1c60388be8820b 0x14f421483d71711 0x94047838b0ac2) (w 0x390213ec0fd173e 0x11ec35542b185fe 0x2b421480e10252 0x138a170caed00d6))) (q (q (w 0x2b7c01180e10702 0xb840d781c30052 0x9413e8d290562 0x1c475885f5011e) (w 0x11e42e6402981fa 0xe0401583b480e3 0xa601483f68057 0x274c6d180d515d1)) (q (w 0x398c2c941c3854a 0x7fc12f8c0084fb 0x26dc2bd42a5838e 0x66c26685590eee) (w 0x3ac40cd81011a52 0x66c5098d288563 0x100a170ceb10eee 0x29fc53d4381880e))))))) (q (q (q (q (q (q (w 0xe2e14382a312c6 0xf96758857b1a51 0xf9c05a812505bd 0x10cc15383e50e56) (w 0x34a43bb8b7901f2 0x5621fbceb10336 0x4941c580d9126e 0x389405a844d0242)) (q (w 0x267c1f3846117a2 0xb8439584d709be 0x10cc158883507ca 0x340c3568b7901f2) (w 0x3ac43bb819b1a52 0x37041fb885d0a16 0x3ac43bb8d290336 0x23c01283d481b3))) (q (q (w 0x18c75d408f8866 0x240458b790162 0x34a421980d9011e 0x18e75887770336) (w 0x262a047c0351a05 0x7c42e540d98356 0x19941cf41258766 0x27da0acc2f705f2)) (q (w 0x308c34f42b1889a 0x2e8c302823885c3 0x8e62f0838915ea 0x1d4431c85810e1d) (w 0xbde1dd86bd13be 0x270217cc5e9150d 0x313c4c78dbf00d6 0x14c401a857914aa)))) (q (q (q (w 0xe7e2ab830e8717 0xf562bb89d9132d 0xce21f2cdcb1855 0x267c75f43e7829e) (w 0x267a1fbc557193e 0x155c6de85191b9e 0x10962938d08880f 0x15e2079c0f31181)) (q (w 0x2de44c344478b5e 0x11862ad8dc11b2e 0x246223dc16d0261 0xbd416744d78bca) (w 0x138e2ad88e689b3 0x13962ad8d930af5 0x3c622780f118ad 0x14d662f805b1285))) (q (q (w 0x266229ec5eb1391 0x3ac4105800901f2 0x16be0a181828ae7 0x5860b18161160d) (w 0x152085c3670215 0x358c4cf40558712 0x36a45c9833a82c7 0x10b44bf81071c6a)) (q (w 0x3ac405d8aef0e7e 0x58c05d442d8a36 0x3b6c4a9844482c7 0x1521efc3df0ab2) (w 0x2e5442e40558bce 0x173668e8c348b63 0x18de3c6807b0fcd 0x9a4130825b1ae1))))) (q (q (q (q (w 0x30dc0d7463986be 0x19061af826904c2 0x18e432081ff0709 0x30ac1c246399d62) (w 0x26e21c2c1ad1d62 0x3ac41ae835f1a5a 0xeb40b54641835a 0x43c75d88db0e56)) (q (w 0x14c428d8b851c6a 0x3ac412b88dd1856 0x2f3401a8385035a 0x654426416b8c82) (w 0x1bdc51a464b8f46 0x65425a878d0cd6 0x3dc03c849a8c9b 0x19343f68799146a))) (q (q (w 0x1a5414386330c96 0x8840998337122e 0x2dd461582e70632 0xd741af887104ae) (w 0x5ac1c281ad106a 0x190431c8eb10fc2 0x5ac3218c3482d7 0x34ac3b842218c02)) (q (w 0x18e4758864f1282 0x5ac61a822102d6 0x3ac429b42218c02 0xd7457989b8870b) (w 0x1ed425e88428937 0x14de2498495089a 0x18e475882210935 0x28420b5c16b1cba)))) (q (q (q (w 0x39b2110c9b50c02 0x143442e8dc31356 0x217a24dc035106a 0x11246e18be30cc6) (w 0x57c30d815510ba 0x1d4c05b834f0b02 0x1b0431986bd0e0e 0xad44e681a70d76)) (q (w 0x1ccc36887610d02 0x222205bc0350da6 0x20fc05b832d0266 0x1c0c41a83510936) (w 0x1fc40fb82890da2 0x8843f081f91d62 0x375c41f40b782d6 0x4cc09a81430fa6))) (q (q (w 0x76c11841358306 0x1b4c36181b31ad2 0x2da0aac6d511c2 0x2de42882210a36) (w 0x30c1a781670dd1 0x1aec35e8707089e 0x50c19682b5034e 0x28d40dc80b7107e)) (q (w 0x1a041a8828905a2 0x12243f081f903ee 0x1b0c368890d0e06 0x23643dd40b78da6) (w 0x35a404382f11052 0x1b0c05b81b302aa 0x2de11087e10da6 0x10cc59588d51cd9)))))) (q (q (q (q (q (w 0x21c03c88290f3a 0x127c6e140c3806a 0x2dc42e883511f6 0x197c430846f0442) (w 0x60c36887610372 0x6cc35c813f0456 0x1fc46e381b703ee 0x2de2c98eb10fc2)) (q (w 0x212442d861b0345 0x2dc35286a30d06 0x1b443818761065a 0x1d4c09f85810306) (w 0x8ac0fb86c10d72 0x371c0dc81b70366 0x164c75887e10fe2 0x4fe357827c816f))) (q (q (w 0x1bf20aacabb0b25 0x11341b98143010e 0x156c41a88290fd2 0x21242c98eb10ab2) (w 0x10f46e94167827e 0x364448241f98a56 0x30f409c83471a62 0x59c6de81f90fa6)) (q (w 0x2a4c3dd88510372 0x101c2c38155107e 0x68c73086110522 0x1fc4113865f0c02) (w 0x4fc42485931d62 0x23b409a413990b6 0x1fc406180e91a82 0x4fc42485931d62)))) (q (q (q (w 0x2cdc24f8ab082ab 0x3b41584167806a 0x2cdc2568167106a 0xbd409f8849006a) (w 0x68e2c98eb10fe2 0x3ac43f882f502a9 0x2a9c16741558b26 0x26ac42881b906e6)) (q (w 0x20a4256883501da 0xbd446a8b3702ce 0xd42c98eb10fe2 0x3ada110c13f1092) (w 0x9f664f8b3711b6 0x218401a82210f76 0x201409c885f0d42 0x4e642d813f1092))) (q (q (w 0x4fc424816702d5 0x217a0b3c59310b6 0x59c43086a11aca 0x4e62c9885b0272) (w 0x25046e1842d11b5 0x107455d8d430996 0x59e01a8eb102d6 0x2de17382e9016d)) (q (w 0x21746bb8547189d 0x3ac43f882911b8e 0x164c0fa8167100a 0xd42f78e6d1656) (w 0x212409c86a310c2 0x2dc1664221827e 0x1b0c470822105a2 0x3a409a86d30daa))))) (q (q (q (q (w 0x3ac43f882270186 0x1a8c4308167100a 0x212409c85ef1cda 0x1eec2c981f5027e) (w 0x4e42f78e6d1576 0x133437c40b78b26 0x6040b18a288187 0x1e94351879e826b)) (q (w 0x1fdc35187f28273 0x21220b3c5931d62 0x36ac1ae413f827e 0x6062c9827504de) (w 0x1bac3618e1d0599 0x9b409c8079045e 0xa1c1ae82e713e6 0x2dc55d81670492))) (q (q (w 0x2de0c085990b26 0x3ac44ee8dcb0559 0x61c5d941398b26 0x3240d78daf0d9a) (w 0x255c15d81e701a6 0x164c758813906ba 0x22ea09cc0b70302 0x3ac41ae89b90186)) (q (w 0x22ca061c59302d6 0x277455d84cb01ae 0x5ac59d82bf0186 0x6042c98eb10272) (w 0x2de09f80b7006a 0x2dc061c35f0b25 0x4e65ff885c816f 0x3ce2ad843101e5)))) (q (q (q (w 0x59e2f184310811 0x9bc2c98a6906b9 0x21720c0c5930186 0x60446742218c62) (w 0x2cbc52b80c28303 0x3aec4f7426d8b26 0x6bc59685310513 0xd42c982790c06)) (q (w 0x4fc13685d30baa 0x602061c0c30302 0xb0c1ad426d962e 0x9e60c085930d2e) (w 0x180442f81a30f75 0x68e41f85930302 0x3aec0d187711009 0x9e428d8529087a))) (q (q (w 0x175401a80b7044e 0x9b409f81810ba6 0x1eea0d1c0c310ba 0x604300885f02aa) (w 0x4fc01a8ebb0b26 0x30c0c085d310ba 0x1dc440281a30c06 0x60405b82270baa)) (q (w 0x196462d835c816f 0x4fc3008b590d2a 0x30c05b85930302 0x164c13a835e816f) (w 0x6143d640b7816e 0x15fc30b82208187 0x6643ce41558892 0x236c4cb87d31d22))))))))) (q (q (q (q (q (q (q (q (w 0x1eec01a852d0a62 0x60609f85931576 0x6040c683d50f39 0x4fc01a8abb0f76) (w 0x2dc73681818b26 0x10cc2728b6a8333 0x2dc0cc81fa8347 0xd0c146832c816f)) (q (w 0x9b622484e08333 0x20d213cc0870b5d 0xab625684cb163e 0x16b2158ccfb0fc1) (w 0x369c73642e980f6 0x2dc3f080350302 0x36c42c9413f827e 0x4fc0fd80b70fc2))) (q (q (w 0x1f620c807c816f 0x1f044268c7f0f45 0x1f640c2818b030e 0x20745b687c0827f) (w 0x6063d18193031a 0x4942e581ef0261 0x7ee34e8c9a824b 0x17c178c0e102f1)) (q (w 0x2d541a543438ada 0x1d6c3c085a7117e 0x156434e8a330dc6 0x156c5918587081e) (w 0x276c6ca4347816e 0x8044a28c11005a 0xd0c1a387e10486 0x313c221869d1592)))) (q (q (q (w 0xc4c3288d948697 0x110c54c8346869f 0x29c1788aaf0fc2 0x1f82203c34f0ada) (w 0xd0c1a583470112 0x110c62784071592 0x1dbc5a588388687 0x37dc486840f0ab2)) (q (w 0x156c2ab86c50e4a 0x5e21a5c0b7006a 0x107634e82430436 0x4c400b830d021d) (w 0x10b665d8d750252 0x2fea20ec41d035d 0x1074237c7e117be 0x1c941a580e1085a))) (q (q (w 0x21742c38a750d8a 0x15b420785590d3a 0x322c209834f06ce 0x155c564856f0ab6) (w 0x1c94237434b816e 0x38421686c5083a 0x155c1a58a651c36 0xd3c2b6840f0ab2)) (q (w 0x15bc2ad8c8b0826 0x1dda1a5c0b71592 0x15b413d821f02f2 0x19dc242842d00c2) (w 0xd2c3028c291596 0x156c1a78c8b0826 0x18da030c56f0ab2 0x20e466081b10596))))) (q (q (q (q (w 0x17f436286c30e4a 0x2d543188b91050e 0x103c2ac855b0d3a 0x48a13dc0b70aae) (w 0x2dc2fe86c31ad2 0x32cc1a5c1b10247 0x188c19b834f9932 0x20d4591855704f6)) (q (w 0x2dec0ba8c450ab2 0xc6c61481af043e 0x130470d828105ce 0x2674565867d0cee) (w 0x15bc2b68035117e 0x13ca209c061087a 0x18b414387f101ee 0x2dc6228559106a))) (q (q (w 0x10b44a0834e885b 0xd3e2ab8559106a 0x1406680c71805 0x31e1d5856f069e) (w 0xa1406381750eed 0xc643388c290502 0xf8c0f5856d0626 0x10f420983ab088a)) (q (w 0x32ca063c55b00c2 0x155c64c8b910b2e 0x72c5db8246869f 0xd3c19b84e90c46) (w 0x386c5bd8175188a 0x3641428c290cb6 0x15b401a869d0502 0x11141f181eb0b8e)))) (q (q (q (w 0x365455d855b0756 0xa162098061087a 0x31e14282e7018d 0x34bc32d862305f1) (w 0x362414080d90722 0x31c7588d25061a 0x104c0f583ab0b8e 0x156401a855b087a)) (q (w 0x188c52d40c780c2 0x18c416c85a481b3 0x391407c8c4501b2 0x156c34e8d890722) (w 0x3e61d5856f0ab2 0x4cc39388930305 0x39c5ef81751072 0x171c5a883090fc2))) (q (q (w 0x155c32d8e1b01f2 0x15b420780350ab2 0x31c56480610ade 0xf8c591830d1a4a) (w 0x156c45f83ab088a 0xb145218e3e81f3 0x3e2140c1ab057e 0xc341d58281087a)) (q (w 0x1842b788bf1a4a 0xa0614f87e081f3 0x36c087828598a2 0x386c0f88131025e) (w 0x31c564869d0b8e 0x15bc33e843d1a3e 0x7c6030855901f2 0xa02142c69d0509)))))) (q (q (q (q (q (w 0x2b24142812f002a 0x15bc33e843d018e 0xdc6d9401580c2 0x31c5648e1b002a) (w 0x2c6468f855901f2 0x351200ac56f03e2 0x31c56482810b0e 0xd42b7899d087a)) (q (w 0x35a46b5403780c2 0x28cc2fe875b0d86 0x1a7464a81f18362 0x2dc2ac88350ab6) (w 0x25c0f882448503 0x20d42ad869d0502 0x47a04bc0b70ab2 0x1f840f8c78b1252))) (q (q (w 0x169c21e8037012e 0x15bc2078035133a 0x3e40638ac900c2 0xde05b801505ce) (w 0x91204bc0b703e1 0x25c3f0842d1976 0x169c3388a510b2e 0x15642ab855b0d3a)) (q (w 0x25e23682e7081e 0x6c42ac81231069 0xd941c885a30247 0x7c634e85590ab6) (w 0x7c41b5812313c1 0x355c1fa41238d3a 0x9143f08bdf03e3 0x1a742d1836d0036)))) (q (q (q (w 0xd2c05b8b230ab6 0xdc0d780970246 0x31c5648061081e 0xb9c2ac80f9106a) (w 0xde00a831b0626 0x140ff8c451721 0x2f7c3f086070bfe 0x160c36287251072)) (q (w 0x2c8c2ac85570d3a 0x103c0d780b70ab6 0x25c5568c6e812f 0x54189831b006e) (w 0xd403080c701f2 0xe1c0e940158ade 0x91403b8838806f 0x1f842ac85570d3a))) (q (q (w 0xdc41c8087080e 0x1214591840f0636 0x15bc21f8ae31346 0x5422186c50e4a) (w 0x2dc2ac80350aae 0x4c401685c6806f 0xc3401b40618cfa 0x2b8c4d1848500c2)) (q (w 0x10fc221856f006a 0x19c46354037802a 0x156401b855b0d3a 0x1b8c74c892880c3) (w 0x25e05b85a70fc2 0x205c49687851009 0x90c0fa8e25016e 0x2a40518097018f))))) (q (q (q (q (w 0x34419c812902e6 0x121c23480d701aa 0xd434e80610cee 0x54221856d081e) (w 0xc64189856f0aae 0x22030c559061a 0x101c1a387e11a8a 0x38418c85870686)) (q (w 0xdc1b5806101ba 0x5421f84390886 0xce40b880c680c3 0x246ee80cd173a) (w 0xe442c38343171e 0x28c01280a51592 0x121409581310152 0x15642ad869d0cb6))) (q (q (w 0x5421f856d006a 0x1846ca80370aae 0x194462740378ade 0x540308d95006e) (w 0x1863228c4e806f 0x25e01b80151b2a 0x386c03582f1189d 0x25c18d8319035e)) (q (w 0x15b400a80370982 0x2dd418e40158ade 0x15bc4e781af002a 0x25e1b88818806f) (w 0x3a0a051c69d11bd 0x2dc49440a9816e 0x14c124885b018f 0x2dec0ba8c9902ba)))) (q (q (q (w 0x542b6840f0aae 0x15bc33b85a70886 0x14e7588e1b00d6 0x14c6c1847902f1) (w 0xdc7588e1b00d6 0x15b432289cf035e 0x38a01bcc4f0ade 0xf8c6ac8073000e)) (q (w 0x386c2b680539502 0x6bc26789cf0c8a 0x1ce01b80150ade 0x160c6d28c8b1501) (w 0x386c18e81c3037e 0x15b42ac85570ab6 0x1cc0d48037002a 0x9ec311867681af))) (q (q (w 0x169c27a40dd8ade 0xaa41248c4501ba 0x33841af8b231916 0x1cc06b8eb110e2) (w 0x156c01b82e7081e 0x87c5404073816e 0x3764f7835f01af 0x1d9a07cc0150ada)) (q (w 0x322c3228a650b06 0xdc2ad8eb101f2 0x1ce01b89c500e6 0x273c70d864500a5) (w 0xdc03981af099e 0xde00a856f0ada 0x156c1378c8b01b9 0x271400a835f0ada))))))) (q (q (q (q (q (q (w 0x15bc4e284cf035e 0x15bc2678de680a7 0x2dc362407380a6 0x22c45768e1a81bb) (w 0xb941998e3a81f3 0x5d411280390026 0x15b42ab806b15da 0x176c07c819b0352)) (q (w 0xe62218439006a 0x12140048a1d1345 0x5d40bc8c990666 0x8940cd8a8116f6) (w 0x155c01c80a117ae 0x6a418e856f0ada 0x110c21c85db0b0e 0xd4556805300e6))) (q (q (w 0x25a01cc015006e 0x19dc2d380b71252 0x103c5408179090a 0x66c00a856f0ada) (w 0x110c01c8249014e 0xe600a807300a6 0x1f8436287250a65 0x303c1b683911222)) (q (w 0x2dc2ac855b0b0a 0x1dc0438dee80e7 0x287c36287251072 0x7bc0f081e700e6) (w 0x14c5918039035e 0x155c34e8037155a 0x15bc20780350ab2 0x1e0404b4037816e)))) (q (q (q (w 0x2dc519875b0fc2 0x301c0d88d5a8073 0x216c2fb82491892 0x17f43ad86c30072) (w 0x1fa434e85871466 0xe605b855b0ab2 0x29406a80230011 0x165c2ca805f0142)) (q (w 0x18ac316817902e6 0x268c01c856d1c36 0xc44173840f0886 0xc0404d82c10576) (w 0xeac2d380150ab2 0x15bc01b82c30cee 0xf8c0bc8e1a8047 0xc442b6855b088a))) (q (q (w 0xb0c33b83ab0582 0x14e011856f006e 0x14c21b8d5913dd 0xdc0d682c10046) (w 0x1f82011c0150ada 0x15b403b8ca1083a 0x10f4328848517ce 0x15642ab855b1dd6)) (q (w 0x387c221867b081e 0x19f430283610b7e 0x386c05b80230ade 0x8c33e860506c2) (w 0x21c4c840378ade 0x2dc2d086f11646 0x14c3c0881880a7 0x7243f08a330eb6))))) (q (q (q (q (w 0x103c48a81b1145a 0x8c33e85a71a3e 0x14e05b80370ade 0x169c51683550071) (w 0x1dc6c688388073 0x155c2ad869d048a 0x9443f080390ab2 0x5420780c70492)) (q (w 0x8c33e85a71a3e 0x14c01b8b230ade 0x2dc3628725102e 0xe62c3803710b6) (w 0x1fe440880eb04f1 0x25c06382510f5e 0x169c3f086c50d8e 0x31044c24053816e))) (q (q (w 0x20440758143089a 0x243442e87af0ff2 0x1b1c2fe87331bee 0x1b92039c0b70d8a) (w 0x1dd44c28047051a 0x1ed41a08143065e 0x21740c787ad0f86 0x24343818053044e)) (q (w 0x1d6c2f882171bee 0x31c03982551466 0x8c33e85a71646 0xd404b840f0ade) (w 0xdc2ac8039106a 0xd7405b8557002a 0x8c1ae40398046 0x1bc035844480a7)))) (q (q (q (w 0x15b42ad81af1502 0x191c01b8d1f002a 0x15bc011867b0c8a 0x5601c80531c36) (w 0xbb41fa853302c9 0x28cc362875b0e4a 0x169c20785590d3a 0x542dc80531646)) (q (w 0xdc2b780230cfa 0x156441a80b70ab6 0x19ec0308038802b 0x5600a856f0046) (w 0x8e0c9818f0f0d 0xde3d28193103d 0x4f44ef84b10921 0x14e05b81f08073))) (q (q (w 0xee40c187150071 0x37c41b783750776 0x1b1c39283f507e6 0x217c2fe86c50e66) (w 0x542ac8835081e 0x2fac05b879d00f6 0x1862a780399646 0x216a039c02307d1)) (q (w 0x169c5aa80a199ba 0x542ac855b0d3a 0x163a07cc0610886 0x31c1b987550452) (w 0x2f9c42d88510bfa 0x103c2ac85570d3a 0x3e403084431646 0x21c02940c7816e)))))) (q (q (q (q (q (w 0x7941b6859f0fc2 0x31c5aa85cb110a 0x103c2ac855b0d3a 0x110c591843f002a) (w 0x14e2ac883500c2 0x2dc22686350e1d 0x50c1a0832c818f 0x14442e7871a81f3)) (q (w 0xeec2774123816e 0x4f407841658282 0x6fe53883f281e3 0x27d20e9c0870a66) (w 0xc5443d85a3039a 0x1a7475882fd1c36 0x110c00a85590ab6 0x160c2c38061087e))) (q (q (w 0x23a440b41e180a6 0x277a0f2c2e705de 0xfc438b800b0972 0x7c605b836d0722) (w 0x19a445c81d71795 0x168c2d385cb0be2 0x7946b481b103e2 0x1d0407881d30fc2)) (q (w 0x1b0c39986c70e4a 0x1b1442f875b0ed2 0x10fc3f88a330bfa 0x110c5918c4f08d6) (w 0x1564207801500c2 0x14c2c1869d0ab6 0xe420ebc0b715f2 0x4943f0892717fa)))) (q (q (q (w 0x39c407880e103a6 0x1ccc3638741050e 0x17f436287750e46 0x20141a081430efa) (w 0x2dc758846b102e 0x75c75881e11c36 0x2c8c627843f0ade 0x103c00a80610886)) (q (w 0x14c2c1855b0ab2 0x216c2ab883f15f2 0xd443080610886 0x157c2908e9e802b) (w 0x8ac5054053878a 0x18605b8bc70522 0x2172092c45d10b9 0x191c42e41d3853a))) (q (q (w 0x786315885c83af 0x21720f2c62910b9 0x184432a41f18c5a 0x896454885c842f) (w 0xd5a114c62310b9 0x1844157422b816e 0x95630884668487 0x19aa13dc64910b9)) (q (w 0x2dc3364281816e 0xa3605b8666850b 0x217214ec0b70cd1 0x116442e429f88ae) (w 0xb663088464855f 0x17c2176c62510b9 0x2dc34442f1816e 0xc2605b868e85fb))))) (q (q (q (q (w 0x1a32189c0b70be5 0x191442e4315816e 0xaa6154885c863b 0x2172153c2a710b9) (w 0x28c442e432f9302 0xd1e05b84f28687 0x1c5a1a5c9bb10b9 0x1844542434f816e)) (q (w 0xdc605b8a3286af 0x16821c3c0b70ad1 0x2dc2fe4391816e 0xeee05b86208773) (w 0x1b2a1f1c0b70d35 0x228442e43f1816e 0x104e456885c880f 0x2ab220ec6111549))) (q (q (w 0x294442e442d8c22 0x10e6554885c886f 0x217221ec0b70f05 0x2e5c42e44579636) (w 0x1176308876c88b3 0x2b8a232c6111581 0x2e0442e44678c22 0x11ae3088bf688d3)) (q (w 0x3092236c0b717c1 0x184432b446f8c22 0x126e44e885c890f 0x2c7224fcab710b9) (w 0x184469d44c18c22 0x13d6575885c89e7 0x2172286cb9110b9 0x274442e45479ac6)))) (q (q (q (w 0x15b6593885c8ad3 0x21722a6c0b70a99 0x288c42e456f9ac2 0x161e6d1885c8b0b) (w 0x8b22c9ca5910b9 0x2dc3af422d816e 0x165e724885c8b2b 0x21f22ccc0b710a5)) (q (w 0x1844754459f8c22 0x16b605b88b88b43 0x286a2d7c0b71191 0x33c442e45b98c22) (w 0x171e3088a208b7f 0x21722e7c6111249 0x2ec42e45d39d9e 0x13a6274885c8177))) (q (q (w 0x21722f8c0b71e11 0x27d442e45f39e1e 0x17462e8885c8bef 0x154a1a4c0b70691) (w 0x184455545538c22 0x180e05b8a8e8bfb 0x2172302c611181d 0x1844103433d867a)) (q (w 0xf2630883c8840f 0x2502303c61115b9 0x19bc42e46218c22 0x1896489885c8c47) (w 0x33fa314cda910b9 0x13f442e462b8c22 0x15562aa885c89fb 0x2172316c0b71b09)))))))) (q (q (q (q (q (q (w 0x18bc42e46319886 0x18de05b89fa8c5f 0x5da31cc0b71361 0x42442e4177816e) (w 0x166e2cd885c8213 0x2172321c0b71759 0x18443ca43038606 0x191e3088bbc8c8b)) (q (w 0x7ca324c0b717cd 0x95c42e41f38c22 0x192e05b8c9084af 0x2172127c0b7049d) (w 0x2dc2fd464d96d2 0x193e30886a88bf7 0x217205bc0b705ed 0x70c42e42f79dc2))) (q (q (w 0x6ee30881ba8387 0xf7a0b1c16310b9 0x18442e643df8c22 0xb5616a885c8b9b) (w 0x1e4206cc0d910b9 0xe42be46119c26 0xb0c64640398aee 0x952328c1ad0356)) (q (w 0x18d414e425599b6 0x20ec25a88428cab 0x21604281828caf 0x196628084730839) (w 0x2c7c32dc7330771 0xda424181268cc3 0x1cac23d857c824f 0x3840b68db888f7)))) (q (q (q (w 0x1b40528a4081c3 0x11ea052c02f16ae 0x2b4059806d03ce 0x384094416d805a) (w 0x3112070c06d0e56 0xa1c0f8412981aa 0x198e2ac8d2288f7 0x15da332c8f112d1)) (q (w 0x10ac56d46679962 0x199e3338b570a5e 0x2cd4334cbc30071 0x2ea335c55b1ba6) (w 0xf8434c466d8a3a 0x6721f0c0351c9e 0x146c293827104de 0x103c73b858e84df))) (q (q (w 0xdcc1dc84ed0eaa 0x17943f081b90a16 0x214428f85d50c12 0x178442f88491052) (w 0x20d413786090bc6 0x9be28f851b0baa 0x16cc30782710339 0x147c137856f0a8e)) (q (w 0x1a6428d85270baa 0x9be2ea87cb0baa 0x674220c44115b1 0x146c2ea851f0b7a) (w 0x1a6413785a10a4e 0x67613784870baa 0x3172137c55d0945 0x2f942ea869d04e2))))) (q (q (q (q (w 0xe1a2a3c03510e2 0x18cc41a8849096a 0x21c42ea869519aa 0x15be296836a8abb) (w 0x14c42b78c9f0335 0x1a5413d88710aba 0x121c2a385d50d32 0x1a642f180ba84f7)) (q (w 0x9ec2ea848705c2 0x2ee436b40bb833a 0x9f416388710176 0x2ec43889670a8e) (w 0x36f44858b2a8177 0x2ec3008d28833b 0x9f62de844084f7 0x175413e874919e5))) (q (q (w 0x205c05d827b114a 0x67213dc0bb0c02 0x67605d827b006a 0x17fa13dc0790b29) (w 0x9f60d485e503fe 0x325a170ccf517c9 0x94098427184e2 0x2ec72e44419176)) (q (w 0x1cf475887f10c02 0x121e0dc8d808177 0x1e7205dc0bb1ca9 0xe8c5d0454796ea) (w 0x157603086368747 0x20040a185df0fc2 0x14c42938f011076 0x1f1c19f87d88adf)))) (q (q (q (w 0x8fc3da45a18f9a 0x12b42d081850f5a 0x27bc21f8e911656 0x3ac43f88e1d006a) (w 0x66c0b5883501f6 0x3ec28d850b11b6 0x8fc6278ada847f 0x27bc07d85290a5a)) (q (w 0xf9416184d2847f 0xd740f38607035e 0x6442b7864106be 0x3ac43f880bb01d2) (w 0x1eec11f85311e02 0x198414887fe8177 0x6c4302423f868e 0xe4417387011ad2))) (q (q (w 0xeb40f980c5106a 0x3aec14183ab0742 0x6b443888db0e56 0x14b429480350176) (w 0x3ac43f88cd70a36 0xcc05d40c58eee 0xce66b80c50eee 0xcc01a8cef0175)) (q (w 0x6cc1268230818b 0x3be0bf80ef0d72 0x7ce2c08d6d0c35 0xcc0628b0d1a51) (w 0x33c2b440338176 0x2ee22c85b10ba6 0x123a062c63308f5 0x37c0b7424d94de)))))) (q (q (q (q (q (w 0x8060268201035e 0x1fc458f82911c45 0xe8c4b44283895a 0x2ca43f843a38b6e) (w 0xe44386822a87cb 0x22f420c81be8457 0x11ee28986b088b3 0x134e2ab851d18e1)) (q (w 0x9ea294c40f0af9 0x155c6f0425384a6 0x14b657d8be484f7 0x25ba2b4c65b0921) (w 0x42e2b0810b1122 0x15be04584290809 0x268c2d0c5af1091 0x10cc214842f08ee))) (q (q (w 0x158472b84051306 0x16c624c80d115fa 0x16c440b81010045 0x8c50345b19d62) (w 0x1ce08080728b67 0x34424c89a50011 0xfe42bd8f008b7b 0x3c021fcc5611d62)) (q (w 0x3ac41fc840b0866 0x22c08084990ac2 0x1ce2d885bd00e6 0x366c219827b16c5) (w 0x3c040cd80230ab6 0x3441f48a7301a2 0x239a080c0731d62 0x2b9a1fcc55f0a3a)))) (q (q (q (w 0x14b45f28405085e 0xf14031814d07f2 0x16c60018eb10abe 0x103c2d7847f1025) (w 0x395c20285e71346 0x1adc02c87e1081a 0x14b45f2805f02e2 0x16f67588e1b0006)) (q (w 0x1756027805902e1 0xc3a2dec5770b79 0x11e423b85bd0ab6 0x2d8c606846306ce) (w 0x1cc08089f90b62 0x2f7406e407381a2 0x20d41b684490203 0x1ce03984a101ce))) (q (q (w 0x20622d8c4330af9 0x239401c45bd832e 0x177e2af8ebd11a6 0x101427b83bf1bc5) (w 0x7c2af809b0bbe 0x1cc068810f002e 0x8240d682428bbf 0x21aa2f0c33b0672)) (q (w 0x65442445ff9cfa 0x18260b98cd68c03 0x4e2307c47502e5 0x4c412b8ac7116a) (w 0x149420283ab0752 0x5cc27b85210a4e 0xd721d5c60f05b2 0x237432e4115822a))))) (q (q (w 0x12b409883191176 0x3740f087370922 0x10144ab893b05b2 0xeac68d84ff029e) (w 0x2f9466b82e1022a 0x26c41a844901ce 0x160c2f185df0026 0x3440878017003e)) (w 0xeae0398d9f0bce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970889757340920266758),(10,15101321425),(17,10201727041),(20,123159195345031),(21,70125667467950870095929479),(24,954875282531164297),(25,139103053250675),(26,16980386015),(27,138551351181436),(28,1013430876934422672),(37,1139534413333717165),(41,8080619774019407945867),(42,8523395679932775006415),(48,34758794277445106273533967),(49,122059683717276),(50,779209057533853835),(52,76171514118675878886400139),(56,959382729375531144),(57,116012369764503),(58,594274090083949449776299360392),(62,34155954825249060334985233),(66,1288072925882269703),(71,139103321661585),(75,131954281480304),(76,113261375783055),(77,117659959230615),(80,136355549855849),(81,8523400165387843002538),(82,8301741982433166860425),(84,11806425149670160793647),(85,1121523313090437255),(91,20771520163811004558456401839370944518),(93,8338914727845095194738),(95,28110587807869520008265734),(96,136902151053457),(97,102264782405661),(98,115456573587507),(99,4612231017210795745367),(107,66498742309037108775592088),(108,74055303674590706443673714),(110,428),(112,68007870320095251968139400),(114,139104932864207),(119,747749937912149860443406655498),(120,104584702257691367991533587),(121,1085498367181185200),(124,11585118278275161350194),(125,15033663640),(128,47834259308566),(129,963884132261617799),(130,8781618566817366786183),(132,1099002568859426930),(133,8892299034010014236811),(134,12618090910408166268998),(138,106113140973717),(141,824258249356419210),(143,131954281414768),(145,563013732679770189),(146,120410953375858),(147,995412627986522262),(148,1013432525933666459),(154,41875732783971268429745876967517438152),(156,9298276030114432434290),(159,1117006518786687096),(162,102816619585650),(170,97863179329587),(172,517290344743233387603466977292448157933625),(173,123709286916303),(176,14020088512500851777563),(177,8302030246898474532978),(178,1558295504352829451),(179,8892344075503846113422),(180,534852967607865303783185719431),(181,139102583791803),(182,68009751960052213207933070),(187,69521130482871455388450832),(192,1116989475953705080),(193,157231907782670),(204,11585073224685896048666),(205,12886179992),(206,139104395567159),(207,8855274878243026100282),(208,1085487920612253835),(209,1071980420265025678),(210,91282754745906969293742122),(211,222104838832168),(218,31131758528153741401669642),(221,69823768117498631878320243),(222,100616656707630),(223,6774550139004043850762386988482574),(225,8338910223695779127410),(233,100617462112370),(235,136905640812658),(240,134155586650226),(241,126455515504777),(242,134155586912370),(244,594274090083935937876026572940),(246,900821639964467334),(248,134154512908402),(249,8195009662498524279108251458830375),(252,9187564039927511097501),(253,1004408832326492333),(256,52896814151304294457090187),(259,67103463626382193292828787),(267,1135043461982617715),(272,124258908258418),(273,119859653509210),(274,842271545871089778),(276,134705409581170),(277,35738154893360),(278,26391433527334),(284,596756922740564275981603750065),(287,539798076422185381665561829398),(289,819754100241612915),(294,57490977024712531842706829708556910598),(295,6899604764352240640087),(297,508963386433069073),(298,4868335444997506042271882347151475),(299,106115422699634),(300,33852284366665173325643792),(310,1932160244524965910),(311,986407080080064710),(312,8892267487368790024328),(315,1932087675817869326),(316,10551947481162623344662),(317,123709756670109),(318,72846266976328511858794669),(319,6899906536868456743062),(320,1693419988130136120),(321,537320987417808517285672173590),(322,1693419987324829752),(324,8302034746649475252368),(326,1693419988130267224),(330,757657087291571744494617780242),(331,34456525915544701768908806),(333,968375087236817043),(334,1693419988130267192),(335,118211795902578),(336,99517816004722),(338,8892172917275381571719),(339,100617327632498),(340,102816350888050),(342,103372345069028722682322966),(343,120410819158130),(344,15101190190),(356,119856968712257),(361,8892344075502839111824),(362,824258247879999602),(364,963886882650996851),(368,15033868432),(372,12322934004626561294353),(374,134704335839346),(376,1657386792527921232),(379,1139534414810308722),(380,1040455772025577647),(382,1711436585663037532),(385,842273745229897842),(386,131951865233473),(387,75264672225056010184048814),(388,1711436585126035516),(391,1835161),(393,1657386792527921200),(394,1711436585662906428),(398,136905641074802),(399,1116998273120755879),(400,1360181101012058159),(403,91276150149420264703877134),(404,93693927983656080322551830),(407,986406529451376754),(410,132504104435864),(414,842273747041992818),(415,36574249208860685067837495),(417,9298276030116244635762),(418,8855473083357954695207),(419,30790016974870),(420,50583642456090),(421,842273746773524594),(422,37478951172067865624117276),(423,48384350666807),(427,67103426741923787801411699),(433,30830707804499984368852998),(440,413),(444,842267148361449518),(445,30830781564451929039388678),(448,71939277616854541312581830),(449,7932924208295196278922),(450,9150666030585056788624),(451,66528238829624),(453,1139542662220849297),(455,136354475212865),(456,432),(457,1540279456911474758),(463,14967070873),(465,5050909320590848315227378921291928),(469,8080637790617410396304),(472,990878240020242571),(476,420),(477,416),(478,3099404326940615180298),(481,999920078253867147),(483,121510666289355),(484,549711574027467032745647095923),(489,1067475718978773158),(490,1121520017173348497),(491,923349533773119624),(493,9298244511517264969931),(494,999919527625449619),(495,5050914270538354700687120524247155),(496,1139534415548489885),(497,424),(498,11437801044057981763606),(499,120409074057373),(500,1499200),(504,32438948806682),(505,1504246261309063182),(506,1504246261309030414),(507,132506252435609),(508,1013430326574424217),(514,936862535504150670),(515,124259646742642),(521,124259109585010),(525,13577366650333038387277),(526,67103500542410331765948531),(528,136349643374657),(530,9335052420824390131869),(531,132505379938511),(532,116562259992721),(534,1135044009322422387),(539,9003029041347177382002),(540,1121515066753458290),(541,113262583840846),(542,4243215057748501389391),(544,65289115477105685801607303),(547,8892402623949276053680),(552,1540294300318351379),(553,1558296054712582170),(555,124259378307186),(556,6774604609574808925587948934668302),(558,569508639874179046496250413171),(559,1558296054712647706),(560,8892402623948268970129),(562,6863013045421294633075),(563,623997044287575771271648575603),(564,1121520564580032626),(565,121510196109427),(566,13577312602188029493265),(567,9297807598024261525520),(573,104576695600647841765367834),(574,1135043461982658740),(575,614090803521236679881858228271),(579,8486367018364854198311),(583,1558296054712647754),(584,1540279456911474710),(585,1540279456911376406),(586,1540278906820018198),(589,102816619511922),(591,842274297670320242),(597,72846562295392469431885969),(603,123155503587415),(607,968374537145081902),(608,9335169525958097338483),(609,8486322008206566809616),(610,136903762043084),(615,136903694753961),(616,119311441690777),(617,1013430326775996573),(619,1085463728604979342),(620,11437526291493953937430),(622,1013431976244928657),(624,1932092624492707862),(625,123709823770777),(626,8781663610511900139662),(628,842269348122902642),(630,544988887400505424),(631,1558295504352788506),(632,563016481593032760),(633,9298280536463375671411),(634,1121511768487010418),(637,8154397743114857177230),(638,8338932741693915963506),(642,136904298848457),(646,8338874179505261527154),(647,8265123232005697019962),(650,37480242601796606584487964),(655,139103053766856),(656,121510733349021),(657,12765664862997775466555),(660,123709823844433),(662,8265073695707660148870),(665,1504246261309030447),(666,67103426701382042822992014),(667,846825948315481241548315213846),(669,1121523314097250473),(670,8191291231262276444305),(672,623989487837070846992120512666),(673,544997684231667760),(674,7708107968796173888456230609363004),(675,12953427984),(676,136349642858551),(677,104584701487576381735501911),(678,409871001766641678),(679,1499280),(680,12322888959833657655343),(681,623997044287575774020696080499),(682,1013430877135446130),(686,4243016879570935824406),(692,48384350765078),(694,134152969150578),(695,7822351843439678726283),(697,614074481362280256629311094918),(698,62870562857093628412641416),(706,1121520564311597170),(707,8338910223695174844530),(712,891425031574052344718489354278),(713,76171477238696330990370930),(714,463901001410535438),(715,559614792110196108040810471538),(716,517946946456313882),(717,1076463127560872050),(719,76171182108771461058199608),(720,136354476048567),(726,66527433523256),(727,136354341511265),(728,1013430876934627473),(729,12886147216),(730,1121523315976298665),(732,7785363769252576936051),(734,131954281152609),(735,76171477238698530349047922),(736,113643491678320666228826199),(738,9150634525732053311656),(739,71939609680748272357286003),(742,9335169525958432882803),(743,8080637788417044865139),(744,842269348861263986),(745,124255217016946),(746,990903528989032587),(748,16175030479),(751,8302021239149598204055),(752,56523997465537751551131763),(760,463901001343385614),(761,559616001109942325397215953010),(762,15033884816),(763,842273746169413746),(764,3506368),(765,981848498159411250),(766,963886882651332723),(767,9298276029016866521177),(768,1835025),(769,517964540790104090),(770,1044962120431878259),(771,842274847359058035),(772,1008927273146024080),(776,9150449851753615007760),(784,842273197957398643),(785,616562451916671906465533198450),(786,1139547610493419634),(787,224),(788,1121515067424546930),(789,1135041810433212531),(790,463919145969901590),(791,8338923734494661197938),(792,73752629421246096021512306),(795,1745010702),(796,48384350666774),(797,113260167888974),(799,5030626909174582795743768891482264),(801,63779392602162),(802,1103501769634365555),(803,67103463626397585247453299),(804,8486484176278274039822),(805,544999332492271641),(806,102816485294194),(807,846825948315760485068392259672),(808,134702456807590),(809,79172421165135),(810,13872514559911175979064),(811,9150593986729276547159),(812,67103500542411981167607923),(816,517963990832963606),(817,123709487816849),(818,616564265231470216585483190424),(819,1013431976379146397),(820,68010268680582949298741392),(821,9187491972435183640720),(822,8302030246898272804978),(828,6937153602761000305435512970862614),(831,1121523865061097589),(835,7627097172625338603273428251639856),(837,68614768348755578674602153),(841,106115221585966),(851,37783396483980339681173563),(853,8117508742071639507089),(854,138551351279740),(856,12765664863547799822362),(857,103367400792108542871592982),(858,213856219643910),(859,67103279127421206809239691),(862,222652312666118),(863,224851335921670),(865,3449143),(867,3514655),(868,3547451),(871,130304678666394),(875,9150593972441799458873),(876,1504253408134668358),(877,827016490278240978391219650574),(878,1360184397399375886),(880,222656742391880),(882,1918668573440794230794),(883,164378196393990),(888,3547439),(889,119857237147665),(895,14630215707),(896,3547447),(897,3416379),(898,13208332681418425950255),(902,3547457),(904,3099395317538511470598),(905,11806479192865622130736),(906,27506272503542194532073478),(908,544999334170386520),(911,14631010331),(913,3481935),(914,3514703),(917,123709622419609),(918,508960090381549647),(919,309521584070549423609117614102),(921,3449175),(922,8560262142083443318919),(923,3514711),(925,1835160),(928,3514715),(929,119856968712221),(931,1824024375511933004),(934,8191340772507713495179),(935,1558331241366511698),(938,3449191),(939,11585073225236054728730),(945,3449203),(946,222654258888719),(949,3449209),(951,856730677555863171585989828686),(952,102816284000428),(955,12886179984),(956,14161502355),(965,1080969473349263407),(980,131954280636463),(987,15033630864),(994,1572889),(999,103371644007166285533864018),(1006,8892402627797499715784),(1009,1080959577744744497),(1012,117659959230487),(1022,9150593984536695742522),(1031,846816881224440323224990384150),(1052,100953792421997814362005518),(1074,9150666030035837517881),(1078,8781650092016033931406),(1079,1360149213027319825),(1080,16174817453),(1082,12550815771),(1084,1035947773545725979),(1085,1117024664621293736),(1087,3481959),(1089,544997684231733304),(1090,74962256325246109491986630),(1093,71939277598836844201033870),(1097,3547423),(1098,11142297321521979711530),(1099,12550619179),(1100,842272097640358027),(1101,828762948495417479),(1103,126458871152742),(1105,123154966773825),(1106,15033565249),(1107,8781695141206178521223),(1109,71939388301816535211712654),(1111,1135043461982617785),(1114,837771247731761298),(1117,106115288629401),(1118,12322933991431280402446),(1119,1121523865665069209),(1120,132506252411087),(1121,106114147623057),(1122,132504104542361),(1123,1085491220154351817),(1125,6899906536868590977174),(1126,102814874558598),(1129,1013431426891784399),(1131,1040449725382910154),(1132,139103322103961),(1136,3481903),(1137,1396217593001721878),(1139,1013431976714690713),(1140,106115221545105),(1141,71333523232276441975726225),(1143,963870386218524806),(1144,12953444525),(1145,1040432131183337622),(1146,9150593984536427307062),(1147,3416445),(1148,106114953126063),(1151,8191340772507981660298),(1152,14899863727),(1155,842273747645841542),(1156,15973753039),(1158,3416411),(1160,1040428282691068039),(1162,1121499123901980838),(1165,1085494517078286505),(1166,132504104632488),(1169,1071980420265517254),(1173,8154438275511772299406),(1175,13208413754460270542886),(1177,74962293218737005958398120),(1178,127008694296751),(1180,1121499123834757255),(1181,1080987070167130256),(1185,67103426701382042822754442),(1187,1245281),(1188,623996742093050392252958212264),(1190,8486484158686758821927),(1191,8117274542246028517515),(1192,102816753819802),(1194,71937986182618902122774670),(1195,869296994879168658),(1196,17833574512392270791196678),(1197,55616786497414924738887814),(1198,136352327213111),(1199,100616522227758),(1201,13651153631026661179442),(1202,8781487944834846146698),(1204,75264192533143952200892568),(1205,69520872399639044158505094),(1207,8892330559207405863110),(1208,102815948431406),(1209,1013431976647655631),(1210,1085491220020134095),(1211,11142869348493644128270),(1213,1076474122610204806),(1215,1013428127551529110),(1217,1040449725315760270),(1218,12765664862997775466522),(1222,114912791191690),(1224,11142914320168420425742),(1227,136904298930380),(1228,1116998273120706712),(1229,121510196502728),(1231,123709890977992),(1233,9187577558973267247304),(1235,136903694622889),(1237,16175128798),(1238,1013431426354913487),(1239,8818557095911009960143),(1241,16040878255),(1246,123709958062285),(1247,9150598492536249622680),(1249,83022926962826),(1250,1573008),(1251,123709958095049),(1253,977398780709625990),(1255,136905573990569),(1258,8191286724913870004363),(1259,9298280541963484373200),(1260,1013431976714674321),(1263,27506161805062804009533446),(1265,7600743172038122463310),(1266,71937727887666724293689483),(1268,1040450275608486038),(1269,8523206506205483950226),(1271,10470228112),(1272,62871522110316104501043340),(1278,100616656593031),(1279,106114684649625),(1280,856682315837033564719473180678),(1281,999917878962176135),(1284,71939277603338244805198022),(1287,589328980125800619537413562570),(1290,7674777866107433869448),(1292,1067476821644869837),(1295,9187550532427432263849),(1298,71939646596776410226475208),(1301,4462667441652123926058495919726737),(1303,1558296054712582203),(1306,1396163716999209010),(1307,73752592536779443454320793),(1311,1040450275608510671),(1313,101167352135815),(1314,106114617516185),(1317,26297235985448724523532298),(1319,119861331779735),(1321,459421589025406982),(1326,75264635322574957228515506),(1329,8191340770858311590027),(1331,1581113),(1332,136902151184556),(1334,1835164),(1339,8191340770307683311763),(1343,119859250954267),(1344,8117522254519789093004),(1345,113652604392412726822567977),(1348,16174817425),(1349,113643639274792352479641625),(1350,1013426478418231452),(1352,1040432130579177622),(1354,1135039612752363721),(1355,116009685147786),(1357,842273746907775115),(1358,1071983720075436198),(1359,819750801304248454),(1367,98967926202513),(1368,132506252443863),(1372,1139534415682797725),(1373,16711688345),(1374,139103322202320),(1375,71939646596776408078729384),(1377,1117014766264967265),(1378,1121523315976560841),(1382,136902151102633),(1385,1396214296614469687),(1386,1612416766616059942),(1387,108208048433055081739894822),(1389,123709488234700),(1392,10469466139),(1394,1277969),(1398,6494033123002691993736),(1407,1278096),(1409,134702725243034),(1410,842273745968119942),(1412,8892267494516890919078),(1413,121510599155912),(1414,12953264273),(1416,1135043461982617793),(1423,12618090910408166268950),(1424,12322934001327489499150),(1425,15101321294),(1426,103371201177185291808202822),(1428,11437499272096353927190),(1432,1116998272919207993),(1435,1139543211977195736),(1438,14698537135),(1439,126458870825062),(1440,37783396502006285545832488),(1441,97318457401482),(1442,132503232192558),(1443,7626800101776549316084055187292256),(1447,62476251402708055010567876863376916520),(1448,9187482952041386860713),(1449,224854087524358),(1451,123709890822301),(1453,120409073991837),(1455,510091144433862215064691474567),(1456,8523391176882903441610),(1457,981904030141407378),(1458,1013428677374443677),(1459,614086269754247219197479911576),(1461,123709823770769),(1463,106114214731921),(1464,869293696008650897),(1465,12953493657),(1466,12953428113),(1470,557135888647129120346935074961),(1475,589329282357264529294382735502),(1476,7933036814230610911367),(1477,8191327264457341853834),(1478,9150670557827942441133),(1484,102816082509963),(1485,71937949280120804455039111),(1486,71939609680754869359984774),(1489,1040455773166624934),(1490,8781636581217151434894),(1491,69823804979453883109982342),(1492,8855274904080005603375),(1495,11437499272096421175334),(1496,6774919088359793276237139554197518),(1503,16175055055),(1504,8486511180284925698087),(1506,1013431976446255261),(1508,1040450824827379878),(1511,9187491980684071477455),(1513,1859699),(1514,1049465171377447046),(1516,1035947225669755014),(1517,113262583808078),(1519,113259361722383),(1521,1540279456911474743),(1522,15033958544),(1524,1835191),(1525,15101321306),(1526,927847080649941007),(1527,55012618834602977764950150),(1534,824256600088977543),(1539,71939609680763667063554182),(1540,8486466149785069477952),(1541,616563963369134864528970277043),(1542,995415378779332754),(1545,932341891634380939),(1546,55919534564749182701256838),(1549,1013431975707648148),(1552,66498963724014135211622546),(1553,1827031),(1556,98967926169768),(1557,12953485483),(1560,27506272503543844001349638),(1561,1288072927291588630),(1562,139104597442732),(1565,1135028616763613340),(1571,67103352950441142543122578),(1573,1004398935513636999),(1574,6494042137350181625991),(1575,123709286916241),(1577,8228076619823022727334),(1578,8117549279416088166546),(1580,123159933321306),(1586,7969898747490334834833),(1587,1135039612752502985),(1590,9150422813657874776121),(1593,1117024664621359272),(1594,131957033476281),(1596,16711942337),(1597,584374197506495571929278423180),(1600,9150548933144977547322),(1601,9150548930945954291766),(1602,1085491220153868441),(1603,12953444505),(1605,1080981022584717456),(1607,1080969475833340078),(1609,981897980947316763),(1610,1071953480082833547),(1611,7674638263315883761800),(1612,981886983751221391),(1616,1085491219280551951),(1618,71939277603337694646222986),(1620,138553498763388),(1622,15503966383),(1623,123709756252314),(1627,7969822201690302128264),(1628,918831641232777354),(1629,113259563843727),(1631,225331384349031170059056332806),(1634,13208337187767973437478),(1635,94018781479051),(1636,9298194954321929101383),(1637,16175194158),(1638,101167351849095),(1640,136901614297260),(1641,74962256325246109491724454),(1642,136354475802744),(1643,15033663632),(1644,113256610586695),(1647,134702188298408),(1648,106115422912690),(1649,981870491076845706),(1652,842259452384067718),(1654,16040714286),(1659,139104060448987),(1660,1013431426757615773),(1662,842273747646120104),(1669,8855473096552094556231),(1671,123709756498077),(1674,6899911046515666509959),(1676,103367622207080622914215958),(1679,136903225057464),(1680,1121520017172832401),(1682,1121530462734835865),(1684,15033958556),(1689,1835152),(1691,15973671119),(1694,15503990991),(1695,123159128309838),(1696,11437499272096421175318),(1697,139104932987061),(1701,8486430115490425069607),(1703,126454307356774),(1705,136905372475561),(1708,8117486221324723585168),(1710,9150620988537844391975),(1711,1085495069049110694),(1714,16712081601),(1716,1396163716999208998),(1719,968358042658816138),(1721,1008919572671488015),(1723,11142914363599129722894),(1724,8855301948225745174700),(1725,1013431426757140633),(1726,126454038577217),(1727,12953444497),(1728,126456722931809),(1732,1040432681274515591),(1735,8781474434586323828871),(1739,123709555335313),(1741,1013431976445845649),(1742,1013431972486389905),(1743,15973703887),(1744,13577312602188029632529),(1747,16175055023),(1754,8302034753247350784207),(1758,1121528813467713756),(1762,1121520017106231513),(1764,1013431426891849881),(1765,16711688373),(1766,136902151078056),(1768,1121520017106133149),(1769,1121520017173250205),(1773,1121530462734917785),(1775,1121523314298642585),(1778,9187491980682728808593),(1779,106114953052305),(1780,1071984270166507591),(1781,589329282504815960585777045638),(1782,824256598612434990),(1785,8781442906089055207470),(1786,132504104665134),(1787,3408064),(1788,102816216883354),(1789,869297544769151130),(1791,106114953125934),(1794,1121528812259319953),(1796,8781474434036165386382),(1800,132504104665268),(1805,1573020),(1806,10200997911),(1810,119859653607514),(1812,1040432130444902538),(1813,7674750842310646415500),(1815,16174817326),(1818,119857237680263),(1819,9150269686871960772624),(1821,119859250946183),(1822,131945757810735),(1827,104580127014836859749089308),(1832,9150512902143969075257),(1833,62871558918227612193112203),(1834,1835200),(1835,8892330556458291216526),(1838,12953419929),(1839,1278104),(1844,1835033),(1848,1245249),(1849,102264245854266),(1852,927843781712404495),(1853,106114416181401),(1855,1573016),(1856,12953395353),(1859,119854485659731),(1864,1013431976446206097),(1866,6641535016349532831884),(1869,16175071425),(1875,8486466157489234174016),(1877,131951865561200),(1878,5030631860934739919246071394664592),(1879,1245328),(1880,1581239),(1881,119856969154650),(1885,1013431975909359769),(1886,1013431976647139473),(1890,136349106503705),(1892,7932928714643803816070),(1894,1414224295265525786),(1896,1179713),(1897,113259898847297),(1898,13651725588179337232434),(1902,8302021239699354034383),(1909,113262583742542),(1912,1558296054712647739),(1915,123159933616218),(1918,1278017),(1920,15033958552),(1926,7969961800084342595720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c6ae84b51781 0xe4439b87010922 0x4c44d182e701ba 0x10bc239847908ee) (w 0x35e2217c4490852 0x11e4220c1310882 0x12b42b444f788e6 0x20d422480e70882)) (q (w 0x344087809b0026 0x6bc0f5802a8883 0xdac22080df022e 0xefc65c821f09ee) (w 0x10bc20280ad0166 0x20d407387f10756 0x7c00980030136 0x177c068810f002e))) (q (q (w 0x179c2f587e10bc6 0x24ea015c0731b3e 0xda41e584050072 0x43c00b801f0006) (w 0x118c6068b6300e6 0xc3a00fc0d10056 0x1cc04d801f12ea 0x3440158c0d16c6)) (q (w 0x7c2d8830e803f 0x26c0158b63181a 0x1eb200fc07301a2 0x3444e1402b8322) (w 0x2407f87b68137 0x26c20284290323 0x7c250845501a2 0xefe129879c8757)))) (q (q (q (w 0x10be3cf81951095 0x6563cd8195108d 0x10bc0ca83bf0fe1 0x27543f08ba70883) (w 0x25bc1d580030ade 0x1154250856100e6 0xeae00f812517a6 0xf140c8c0d10321)) (q (w 0x357227bc01f0756 0x18cc3dc867b05ea 0xb4430e82e70372 0x3fc40282911a82) (w 0x17ac2f087e10012 0x1c043b1809b0816 0x10a41c883b90fe2 0x34422480e709ee))) (q (q (w 0x13fc25084990ac2 0xf1454b8ba308aa 0x4940398bd30756 0x14d4609409b803e) (w 0x15845d382390126 0x14d44b5412597a6 0x2e2c09281d50126 0x2e9c0ea41258ac2)) (q (w 0x34a41338c1283ab 0x16c02c894f03aa 0x49449d808b081a 0x2e2c00e897b1412) (w 0x11e41b48bd300e6 0x1264250835708ea 0x16604d801f0ac2 0x17ac0498535048d))))) (q (q (q (q (w 0x101472b893a80b7 0x5c44a785d50092 0x117c030850e824b 0x49453f8c590306) (w 0x18440241d58fe2 0x75409981830fe2 0x1f8406e86c70e82 0x11e422480e700b6)) (q (w 0x1264250835708ea 0x7c02c809b0ac2 0x238c1b0405b80e6 0xe44053870103ab) (w 0x3c043f081b902e2 0x2e244a18b3f01f6 0x1824004801701fe 0x11d423c80e70fe2))) (q (q (w 0x1cc5e980591746 0x12841ab83690796 0x57400f85610932 0x16604d80d100b6) (w 0x3ec78086ab06bd 0x5c07f84050f6e 0xda406883cb0012 0x12841ab847508f2)) (q (w 0x7c04d85610932 0x29e0a5812480b7 0x29c62c874f1951 0x16c06e87410d2e) (w 0x191423c847500b2 0x1584068844906ae 0x7c04d84a10932 0x17c715899a80b3)))) (q (q (q (w 0x16e214808b0ade 0x175460980df11f1 0x29e04989d50a6a 0x16414f84291a65) (w 0xefc21740ff803e 0x335c05387e1032a 0x38ac1b540a797ca 0x22c2b783c1009e)) (q (w 0x3fc02a80a7009f 0x42c04d84990ac2 0x7c2508059053e 0x1fc40688003020e) (w 0xf0429c405580e6 0x1e5a02dc56f00b6 0x1d04300878f1de2 0x154285805b01ba))) (q (q (w 0x16414f809b0892 0xc083801f0942 0x95a02ac0d100e6 0x16e5f28cd70296) (w 0x152027c429009d 0xc083804f00b6 0xa7c250807301a2 0x644027c01f00b2)) (q (w 0x4c0044055803e 0x34420283cb07ae 0x10a4027809b0942 0x7c02c829f00aa) (w 0x13e02780d11386 0x10cc0ad84750071 0x138c4d6857a80ab 0x1cc02a857a80b3)))))) (q (q (q (q (q (w 0x7c2b08499009e 0x17410181e8803f 0x52c12b8be500be 0x17cc5018221044a) (w 0xff451f85eb0b06 0x7c25183fb0802 0xf94402404f8ac2 0x2f0424387f080ab)) (q (w 0x323c10c862100aa 0x2c401688c303d2 0x39c02f8c47142a 0xee436183fb0802) (w 0x1f84251804f0012 0x28fc2b08a030bd6 0x17ac3f08441003e 0x802016c01f147e))) (q (q (w 0x28fc4b58057148a 0x24c00f80031d62 0x1274263888a809f 0x17ac049804f0ac2) (w 0xa447398800809f 0x6543f881b905a2 0x2efa02ac3b90d86 0xb434f405b8ac2)) (q (w 0x16c2b086671d62 0xb67588003021e 0x143202dc06702dd 0x52c4c180550b06) (w 0xf042b7805b00a2 0x127408b84d1098e 0x199c02787e1005a 0x43c073801f0ac2)))) (q (q (q (w 0xb67588003020e 0xc083811d06b9 0x4641ae404f9d62 0x1567588003020e) (w 0x15409880651175 0x13c7588003020e 0x3ac40018107022a 0x1f845ef8636809f)) (q (w 0x4cc073863680ab 0x96c72e405b809e 0x1760018eb117de 0x1743f08bdf00b5) (w 0x14402b802d1d02 0x3ac40018107009e 0x13e6bf87e0805b 0x41c74088c30059))) (q (q (w 0xb66b78eb10006 0xa7414286350bfd 0x24cc2eb894880b7 0x19607684d880bb) (w 0x19e1a98ad30671 0x28d2039c25d11d5 0x6fc1fa409b8dae 0xc0468a8914814f)) (q (w 0x125c5ec40ff835a 0x28fc00f89e8820f 0x4563aa83b88217 0x42a08bc457086d) (w 0x24e40d7411996c2 0x321422240ff81fe 0x23c46c83e10af2 0x4762988035138e))))) (q (q (q (q (w 0x83410481c3153d 0x73c4e58a1e824b 0x377c74a4131973a 0x3ac470d817516ae) (w 0xafc1a189eb0262 0x15c026858708c6 0x242421b8003000e 0x70c0e4820c809b)) (q (w 0x4c65ab8e1a80af 0x19c41b58dfb07d6 0x87410d8abf0b6e 0x5421b82090352) (w 0x7042e8415d80ae 0xd0c286833302ba 0x24241e6858708c6 0x57602680570d3e))) (q (q (w 0x6462e982a90671 0x19c45ab835b1c35 0x541b58a2507d6 0x6fe0b7853e832b) (w 0x83606582018072 0x83411080c90401 0x16dc2ce83a7015e 0x19740ca836509b6)) (q (w 0x82c0d6821d0436 0x49411a823b0322 0x15c0ae80050ba6 0x1341e6869f002a) (w 0x25a2026c4371212 0x38a428640578b6e 0x87c65d8c14815f 0x36c0df812b18ca)))) (q (q (q (w 0xdac002856b0ab6 0xdac2db86650a5e 0x1406782a7039e 0xd0c50f8cdf015e) (w 0xcec297856b0442 0x4ac2db8b30815f 0xdb4173859d06ba 0x3dc38081011ad2)) (q (w 0x33e5ab87f10722 0xd7458886711449 0x308c34e8e1b1876 0x496084855b0aae) (w 0x27120aec31510c1 0x16741d380750166 0x164c04e83070c46 0x33c75881c9038a))) (q (q (w 0x6c40928b5718ce 0x1400380cb180e 0x112423182ed01a2 0x156c00a869d080e) (w 0x42461188350ad6 0x13405740cb8aae 0x1c2e98c07024a 0x156c2ab8c23000a)) (q (w 0x1a7420380cb0212 0x86c54e8194815f 0xcec367804d1852 0x156c2ab8c230d3a) (w 0x2d5c71a404d835e 0x386a067ca9d180e 0x28945ab867106ba 0x4242ad8c230d3a))))))) (q (q (q (q (q (q (w 0x16740108224824b 0x49461d85b71132 0x156c2ab8c23019e 0x1a7450f8109057e) (w 0xf1c286804d0ad6 0x42411082bf0ab6 0xd0c2b5869d143e 0x2bc2ab84070196)) (q (w 0x3ac460581308043 0x32c11083430042 0xdea010c4070ad6 0x4bc071404d808a) (w 0x32e7588e7e815f 0x1e6a067c25d1899 0x131433e40e38326 0x4c62c181c2824b))) (q (q (w 0x2d5a0c8c2c91021 0x137c33e857d0b86 0x5da0cac31b1c36 0x29c2d186db0832) (w 0xdb41ba836f13be 0x1244249844f0896 0xee41f187330e46 0x156c59187e917be)) (q (w 0x77c0f587e10f6e 0xd841398acd095a 0x3ac418b8d53099e 0x308c41a883f0d3a) (w 0x265c0368a8082ef 0x269c26a856b0b66 0x17c04e41bf8356 0xed405980b50036)))) (q (q (q (w 0x14bc5ab80310b86 0x544e7857d063a 0x1441d841c58ab6 0x2d40588027013a) (w 0x7142b5899700da 0x156c70d85b3037e 0x5dc7808177002a 0x2763168d7c804f)) (q (w 0x14ec5a887e9102e 0x2f6c1318c4b1396 0x12b4780855b0b66 0x9c0bb8c23106a) (w 0x16d4274868a8163 0xc42e183b5072e 0x16cc2978b571896 0x156c70d857d134e))) (q (q (w 0xc740d58c23002a 0x9c0588f01139e 0x540ca402782ee 0xc601384cf061e) (w 0x9c01884df061d 0xc64518812804f 0x45a058c62d10a1 0xd3c41a40b59846)) (q (w 0xa1208bc36d0712 0x1b6438841778b52 0x153424784ef007a 0x113425c84b113be) (w 0x45608a858c807b 0x1e7c0cac5571d79 0x3aac0c581871096 0x29407041bf8faa))))) (q (q (q (q (w 0x37439280a6814b 0x192070c40f014f 0x35ec47341c58372 0x8062cd869e839f) (w 0x2c120e7c1cf1789 0x82e0038005028e 0xc74627815b0889 0x376c2bd89bd1a3e)) (q (w 0x248a106c4df0632 0x3141a3421b86da 0xa5c27740c5870e 0x3141c384490566) (w 0x308c27e421d868e 0x89675889568443 0x118211ac035166d 0x156c26e42398bc6))) (q (q (w 0x9ce2ac86668477 0x36d2142c1ab0d15 0x15640dd42978ab6 0x35e0d680d68377) (w 0x165a0fcc1f91b79 0x53470d429f9846 0x14b42148e528553 0x298c28e88a51e02)) (q (w 0x1c001855f1c36 0x141c28482af07d2 0xace758855f078a 0xaca164c08b1a65) (w 0x1dda154ceb10552 0x18a159cbe505a6 0x157c32340638abe 0x1172169c3c5000e)))) (q (q (q (w 0x157c28482ed803e 0xaa41e280070006 0x119c2d78030860f 0x41c22a82970852) (w 0x7c2dc81c905a6 0x21b420480530a42 0x157c04985eb13aa 0xaa475883c50006)) (q (w 0xc6031814d0bb2 0x1672049c14d060d 0xdfc562840310f6 0x22c6bb42978bce) (w 0x73c01142d380ee 0x10244a7893b102e 0x16e423c81b105a6 0x14c290801f05b2))) (q (q (w 0x171c1c886f1052e 0xf14003855f17a6 0x1f840a682a91d62 0x18c01880930bce) (w 0x1240ba40238bb2 0x24c01189830232 0xf14031814d0062 0x41c2a985a08047)) (q (w 0xc2fa856f06fa 0x25fc4cf40318232 0x11542ec803080a7 0x141c3a6801f00a6) (w 0x173c2af8153078a 0x141a011c2a90046 0x157c0a984250066 0xc601182a9078a)))))) (q (q (q (q (q (w 0x191c2838119060d 0xaa41e280070abe 0xea413740638062 0x11ac28f837d09f6) (w 0x24c17685008127 0x1c001855f1306 0xc401182a9078a 0x1a5a018c06300a2)) (q (w 0x8c280841d08ee 0xf142af82a90062 0xaa4031814d0066 0x8e2af89010046) (w 0x11e403881ed0255 0x3dc080403188e6 0x1c623787a280c7 0x1f82049cbd91255))) (q (q (w 0x179c2f18b3d0882 0x41e1e28023174a 0x20d41b687e90201 0x146402984051d76) (w 0x112400f810711a6 0xf142af85090a0e 0x1484536401f8046 0x14e1e2855f0a0e)) (q (w 0xf142af899f0a0d 0xdf4323405380a6 0x157c02983670ade 0x14e00f83c5000e) (w 0x24c6cb8a150a81 0xe9c1b284290a0e 0x179c1978003072a 0x1424157856f174a)))) (q (q (q (w 0xf1400f80530abe 0x1cdc47a8392820f 0x112408080dd01ee 0xcbc284836d106a) (w 0x41c31285070a36 0xabc049856f17aa 0x2e9428485070bce 0x157c00f8053065e)) (q (w 0x7e01183c50006 0x11e45b340538592 0x140c0b885770cd6 0xf142af83f90a3a) (w 0x7c024808b0046 0x146475d404980a6 0x1244f784e311a6 0x7c045855f00a6))) (q (q (w 0x234c28c82888093 0x15e2049c55f0a3a 0x14c04985031dba 0x22c1e2855f0092) (w 0x59c66b401f803e 0x5341e2855f0342 0x335a024c01f00a2 0x12b41b685770ade)) (q (w 0x13e439b8be30202 0x143420980dd0892 0x386c41a822501ee 0xf14003855f0176) (w 0x54c3f88583029a 0x2012029c023003e 0x664077408b8aba 0x25dc40287d30496))))) (q (q (q (q (w 0x1bc4364808b02fe 0x1fc40df80530722 0x1f84011803b0092 0x54c0a68133167a) (w 0x10cc400403b803e 0x1e43e3878f0316 0x54c099863700c2 0x5342af85e70812)) (q (w 0x1fc407b8b3d0fc2 0xf1401d8983106a 0x126011801f00a2 0x120409388b503e1) (w 0x3ec5c382af0786 0x534003855f19ae 0x260c47785e702a6 0xf14001802300a2))) (q (q (w 0x27ba003c03b003e 0x1c219809309c6 0xec2f38409029a 0xf1400f80510abe) (w 0x156c4b940078092 0x37430a84e0803f 0xbd4076864b068e 0xa0430a82cc8047)) (q (w 0x1a1c404403b85de 0x8ac3ad87690682 0x205c024c86106e2 0xb9c5be824910b6) (w 0x1e3c35387a280a3 0xdc43ad8da110c2 0x142c02883e9023e 0x31d42e5857d0732)))) (q (q (q (w 0x169c00a80351646 0xc8c00d869d0b46 0x33340d482e50576 0x3ac400b80191c36) (w 0x26412f8b0880a3 0x156c00a805104e2 0x3ac400c8e1b0022 0x19d42db8b648023)) (q (w 0x1a742c185a30022 0x386c666801b002a 0x3a52008ceb10032 0x1e3a028c5b300d6) (w 0x47c20c87a501f2 0x1c0c06e87251762 0x22bc08440538776 0x1ac0b781750906))) (q (q (w 0x205c02986488117 0x2641e98b8d1646 0x1694028830d0116 0x15642ad869d0022) (w 0x1dc2ab8e3b006a 0xb9415d82870036 0x642328e1b199a 0x467588005002e)) (q (w 0x10846be85a90091 0x312c3f0881704a2 0x168c30680970b66 0x79c0f789fd004e) (w 0xb9c15d8011035e 0x5c66682e508ca 0x1475880190036 0x155c01a80150d3a)))))))) (q (q (q (q (q (q (q (w 0x320407c87c28023 0x6446be8883097a 0x3ac404b88350842 0x2b200bc3bb0e06) (w 0x97403a401b814a 0x27f417f80b3035e 0x12600a8eb1004a 0x63c2d486870f85)) (q (w 0x1d6c11584211afa 0x1f82028c3710ed2 0x14412482511b1e 0x207425e888280a3) (w 0x25c02888150f5e 0xba43c840519d62 0x1f8a029c8151032 0x3e4389828717fa))) (q (q (w 0x64c01b878f0f2e 0x1c0c1b8870b1d62 0x14402480530776 0x20d434e8eb105ce) (w 0x1c9459180110ab2 0xde01a855701ba 0x8c412480b30fc5 0xb8c0d881e3010e)) (q (w 0x5444d80fd0fc2 0x3e43da40519646 0x31b403ac18f0f86 0x442ac8051002e) (w 0xeec38183e311c2 0x290c14380350aae 0x30cc3f04017806e 0xb8c0fa80e7048e)))) (q (q (q (w 0x24bc0a181b107e2 0x205440c881d1022 0xa1c00b8c090ff2 0x1b1c43f80371486) (w 0x1a7475880dd07c6 0x2c8c00885570ab2 0xa1c07c8860802f 0x1c0c0e6803785ca)) (q (w 0x91a028c0350776 0x1f0c3f083411d9a 0x14407380fd1866 0xeec3638703031e) (w 0x4401a869d01ba 0x22e5918143039a 0x1e3a04bc3e9002e 0x1eb40c98d890092))) (q (q (w 0x5c0088097031e 0x1246c4409787d2 0x25c0c987970322 0x5c00885571d62) (w 0x22c1f4401787d2 0x38a024cbeb100a 0x2cc2d38793198a 0x29421d408b8c1a)) (q (w 0x2f7c04380ad1da6 0x7404582490462 0x5434e81b103c6 0x22e0c9855b044e) (w 0x3f400dc0250035 0x3ac4769843b1dd6 0xda04bc55b002a 0x22c04b827901ce))))) (q (q (q (q (w 0x20d40088017107e 0x3ac42fc86c70ab2 0x1c0c1f1887f11c2 0xd42ab80490776) (w 0x16ca01bceb1102e 0x135c1328c290236 0x1f840e38247048a 0x1a740018eb1006e)) (q (w 0x1e3a00bc0170022 0x6240c987c70036 0x1fe40c787ad01fa 0x4400a8eb1002e) (w 0x226c0f1812e802f 0x2ac07e84df05c6 0x2ca00bc017061a 0x2f6c2d980870dba))) (q (q (w 0x541f188e11d62 0x5c2ad81b10022 0xde0c787ac8037 0x6e3f081e30035) (w 0x6c172828700e9 0x155c1dd8703006e 0x2e6a00dc017006a 0xda024c69d0006)) (q (w 0x12400d8beb00a2 0xda00dc0170022 0x2fac06e86c704f2 0x2c8c07380170fc2) (w 0x1a7400189650036 0xfa400d801d0022 0x594529861e8023 0x1cdc3a0876301e2)))) (q (q (q (w 0x113406e83b90d8e 0x3f417282871646 0x5e0e685890016 0x187a00dc18f0f85) (w 0x1bd42c08619052a 0x59435f86bd0ea6 0x1cdc363844d01e2 0xee43b180dd0e82)) (q (w 0x44192800b058e 0xfa400b801b0b12 0x156441a8b23006a 0x169c6af8cd28017) (w 0xa1c30d829d0afe 0x210c17282e70c6a 0x27f405580fd1b12 0x1da43b1818f0f6a))) (q (q (w 0x2c42283710772 0xfa40e680350d3a 0x293c2be400b8aae 0x255432881f10c62) (w 0xc0c0a280150d3a 0x155c0e6849f0696 0x5e00580110ab2 0x3f400b85750b65)) (q (w 0xd2c181849b0026 0xc75881cd0016 0x642005c011002a 0x1cdc41a8bdb0d66) (w 0x160c0e1885101ba 0x155c07380fd1d62 0x156c00580110ab2 0x15642ab81308027)))))) (q (q (q (q (q (w 0x39fa00bc00b0022 0x3ac410488cb13fa 0x4c11380110006 0x64c5be80708037) (w 0x20d419d85fb02ae 0x5401a80050006 0x6c17189990022 0x4c1728287102e)) (q (w 0x155c00b85591d62 0xecc0b48b5e803b 0x17243958157074a 0x182c306805d0d9e) (w 0xd434e80050006 0x6a42ad80150aae 0x38f4190801c806f 0x1bc41138011006e))) (q (q (w 0x6c17189990722 0x4c4148eb1102e 0x6d200ec00b0ab6 0x11441178231008e) (w 0xdcc15c80870aa2 0x92411588350bf6 0xa1c40b8829003a 0x3ac417182e505ce)) (q (w 0x1c941c886f10026 0x6c10780dd0e6e 0x155c2ac801710a2 0x2f7a00bc55b0016) (w 0x92410f8231015a 0x156c1c886f1002a 0xde0598bde803b 0xe4437880150462)))) (q (q (q (w 0x5401b40478ab6 0x5405940378ab6 0x39c4057812c8093 0xd9c1d7831f102e) (w 0x1e2c30685c9066e 0xdc11981f50092 0x78c00c801d008e 0x1475880170362)) (q (w 0x89c00880150d3a 0x2c1c886f10026 0x1600d81a9035a 0x4c171830d0195) (w 0x336441a4013800a 0x1e2c30685a70b1e 0x6400e80470092 0x214400981b103c6))) (q (q (w 0xf8c43f800501fe 0x5434e8eb1044e 0x2c00885590ab6 0x1dc3298838800b) (w 0x2c8c42d8247019e 0x71c34e82a503fe 0x37439280050fc2 0x155c00585590022)) (q (w 0x234704827e8027 0x20d4359854f01ce 0x71c34e8b23107e 0x1cdc42880050fc2) (w 0x15642c181c301ba 0x4400985570016 0x2e04684d6800b 0x4619580430659))))) (q (q (q (q (w 0x63c4258d9d0f79 0x2064182811f032e 0x20bc17a87b08027 0x660cb881e802f) (w 0x250a00dc50b0c05 0x43c097401d8ab6 0xdcc13b80dc806f 0x20440a187f88087)) (q (w 0xa840eb81f0808f 0xa4453383468093 0xb0c15d81f080a3 0x9d446b85c480bb) (w 0x132426587dd1616 0x23042f18ab1088e 0x220a038cc230862 0x4d41ef407585ea))) (q (q (w 0x198c72f408b885a 0x6ec2a1879a811b 0x2b6c6ac840f0cda 0xc4416087a31836) (w 0x98413481af0f3e 0x6341af835d0492 0x1eec13988f11846 0x251c424808d13de)) (q (w 0x397c331873a811b 0x231c0458384812f 0x14bc67c853115b6 0x9cc611866d16ae) (w 0x23404b87b713de 0x16ac0db804c8117 0x2f41fa83f31106 0x1e4c3cf82cd059e)))) (q (q (q (w 0x16b40c680e90c6e 0x1c0406e872505ea 0x3b145ef84890722 0x2ac425684cb081e) (w 0x9cc04585770af2 0x1f8404b89ef0f6e 0x1fc461187bb011a 0xb4253404d9d62)) (q (w 0xe841d68f0d04aa 0x9cc6428b570cda 0x13342bb851d0af6 0xb60268aff1846) (w 0x58c02c89af1a6d 0x308c266857b0aee 0x157473c863680b3 0x134586802c8117))) (q (q (w 0x34cc586804c805b 0x174c004402d805a 0x2360168e54809b 0x205a00cc019109d) (w 0x198c70d4097805a 0x212a016ced1005a 0x2144ef40998b7a 0x2ae04887e0814b)) (q (w 0x1e72057c4211039 0x32641d840b3917a 0x1f82056c05f015a 0xfa459840bb84d6) (w 0xa1c1a340bd85f6 0x25c016808c8197 0x2360c98610805b 0x69c2b382150611))))))) (q (q (q (q (q (q (w 0x2d0437082f10626 0xbc204bc63d0836 0x25c20f84ed0d0a 0x1da417982eb051a) (w 0xdc42d688f70eb6 0x168a04bc4b50776 0x6ba067c1df03d6 0x3040d740e3833a)) (q (w 0x3be611883481d3 0x1a448340f9896e 0x2264674833880d3 0x2544581867a81f7) (w 0x41e1ba824c81fb 0x20bc29b844d01e2 0x12f425981111086 0x18d41278c80821f))) (q (q (w 0x1ed43e1844d1de2 0x156c01a810f0f82 0x12b400a857d0a16 0x3743a087370d8e) (w 0x308c41a80f90aae 0x4663018810821f 0x379c3c74047808e 0xc4426787f11a82)) (q (w 0x142c0238eb106ba 0x308c41a83910e02 0x1a443a86b0808f 0xd475880051022) (w 0x12b400a857d0a16 0x308c41a80dd0e82 0x1a608780f90aae 0x3f46e581330231)))) (q (q (q (w 0x180c670819081fb 0xa1c07e83390266 0x11c03487f1068e 0x20d42ab818f031a) (w 0x542be850b1846 0x44408784ad01f2 0x386a023c7bb0226 0x1421c814501f6)) (q (w 0x1a62ab80271d62 0x40207dc28702a9 0x7c40788449020e 0xa1c36387370e82) (w 0x14ac1a380dd1622 0x61475887d91906 0x155c421882f015e 0x142c023855b006a))) (q (q (w 0x12b407c80150afa 0x12cc25e81130222 0xfa2057cc23106a 0x21461840fd831e) (w 0x20140a18a2f1de2 0x1b1c00a857d0a16 0x379a083c0dd0e82 0x1fe43c7810f8c52)) (q (w 0x50c0528a2e8233 0x12b400a857d0a16 0xa3c06e87410d8e 0x6440878eb2814b) (w 0x3e42ab8027095a 0x294591410f808e 0x1fc41a38119021e 0x12b40c7818d01fa))))) (q (q (q (q (w 0x12cc25d81130222 0x155c0138c23106a 0x296057804701f2 0x15f470d83a316ad) (w 0x1a42ab8027002a 0x3e402380af014a 0x3382087c69d095a 0x3ec08041198c52)) (q (w 0x169c40a8ea70b16 0x6c408c8969021e 0xa1c3808755059e 0x63c1a383910772) (w 0x9c08981110ab6 0x29403487f10aae 0x12b407c8047015e 0x212023cc23106a))) (q (q (w 0x28bc7788c31091a 0x11c3dd40698286 0x29658f8842808f 0x1f9c3f5843d0fdd) (w 0x37413680c4815f 0x20343168814818b 0x2f605e872e81f3 0x2765ed809d01f1)) (q (w 0x217c41f80bd10c1 0xbd439740bd81d6 0x1fa43f8883f10c2 0x308c42f80bd1d62) (w 0x189c07780350aae 0x1fc417a80c4817b 0x11c077885f017a 0x308c3e28eb10fd2)))) (q (q (q (w 0x1ccc01d8490817b 0x1eea01dc76b0d86 0x74c52e40bd817a 0x33440d781d70b0a) (w 0x11c075866081df 0x3ee0c88c23106a 0x19ec15e856b1841 0x13d402e804903e2)) (q (w 0xee439984910892 0x6bc07781d70fd2 0x9c6118835008e 0x27c2024cf01017a) (w 0x15f426d84d501ae 0x3f402b406b80d6 0x124035856b16ae 0x3c040cd85b3002a))) (q (q (w 0x12605e80fb004e 0x12602485571e01 0x39a42ad80eb0139 0x1246118835008e) (w 0x15e33086788093 0x2bc1dc80ed0e66 0x3acc5ba8dcc80d7 0x19842ab8049017a)) (q (w 0x3b405e804709e6 0x12475888350fe2 0x1ac31380351846 0x11c31385570ab6) (w 0x308c0248eb1106a 0x6bc0c68546808f 0x11c01380491b96 0x1eec05e86270aae)))))) (q (q (q (q (q (w 0x1ccc01d80a4808f 0x126399880f0077 0x9f2035c0f71651 0x1ea411840a584be) (w 0x6c2be40af810e 0x43408084ad02f6 0x6e22680dd0e6e 0x3c453f80b71309)) (q (w 0x1d0422687370d8e 0x144421140bd81ba 0x2dc394848f07e6 0x3743a087250d6a) (w 0x2dc0c9898502fa 0xdcc1ba836f102e 0x1cdc36380f102ca 0x2c8c22680dd0e82))) (q (q (w 0xd443085630bde 0x5461188350036 0x2bc3f040d79caa 0x214460382f90362) (w 0xdb406b8b2306e6 0xe44378869d0036 0x308c41a8bd3000a 0x20fc72a80150ab6)) (q (w 0x2da057ce550aae 0x37439b86b306ea 0x2c8c22686610736 0x142c301848f027a) (w 0x6c33084ad0afa 0x218406e8741089a 0x5401a8c23106a 0x1fc407b80d7907e)))) (q (q (q (w 0x155c6118835015e 0x146f540af9caa 0x3ae2ad8c230d3a 0x35a076cc87008d) (w 0x3dc023830f073e 0x2bc75888350fe2 0x74c16e40af9846 0x2bc02381c905fe)) (q (w 0x25e2d4809681af 0x242b982a711e5 0x325462980a31222 0x1a740e481af04ba) (w 0x38244f240a3815e 0x2434e8089155e 0x28c13182848113 0x74c15380888147))) (q (q (w 0x2263138005015e 0x2bc0238139053d 0x3be31380350aae 0x2bc31380050bed) (w 0x29140fd8e7a81f7 0x28c07540fd808e 0xfa476880d70c4e 0x22fc18680d88147)) (q (w 0x11c07580a31a4a 0x256a051c627015e 0x5e471d80cd00da 0x112402e817318aa) (w 0x15f4256872b0922 0x189c00a8557015e 0x37c0d58c23106a 0x151442f406d808e))))) (q (q (q (q (w 0x1c34402885b0682 0x189c01a88610722 0x2d5c1cc8a95102e 0x23dc70d80150a16) (w 0x33631380351bee 0xaac06480d302e5 0x11f4248844903e2 0x542be806d095a)) (q (w 0x189c0578e1b006a 0x334064cc23106a 0x1fc406e873701ee 0x20fa066cc23106a) (w 0x2d5c5918399020e 0x3dc06684df0afa 0x20d400a80470fe2 0x189c2ab8e1b1846))) (q (q (w 0xb54073806c819b 0x3b42036c0af008e 0x36c0908009015a 0x11c619813302e6) (w 0x205c06e86c7000a 0x3342ab80a30fc2 0x189c00a857d1c36 0x175c0378c7a815b)) (q (w 0x2b40738a91035e 0x2d5c2be872b00da 0x386c00a8047152a 0x155c06680dd0e6e) (w 0x2012036c627006a 0x3d4500406f84f2 0xe6441f806f02f6 0x308c41a850b16ae)))) (q (q (q (w 0x1b1c6fb890d1c36 0x1f84313855701ba 0x2642069c0cd0146 0x2a4463985a30362) (w 0x15f405689cb01ce 0xe44378806d01a6 0x11c611869d010e 0x205c002855b002a)) (q (w 0x33405187e10c4e 0x1b6313855b1052 0xc342be80d90041 0x1b426f8d25117e) (w 0x540578047019a 0x422036c627006a 0xd4057852b0cba 0x11f405a40a38c4e))) (q (q (w 0x74c056c0a30afa 0x542ab80af01de 0x386c2c18627006a 0x1a407c40b580da) (w 0x161c068812a80d3 0xafc16282c30686 0x424051856b0a56 0x1fc407b85830192)) (q (w 0x11c06e8737016a 0x2bc70d8c23106a 0x1b431380350aae 0xa7c04489c48147) (w 0x189c2ab806d0b06 0x2bc0518047061a 0x1b1c037883e8113 0x74417180e701ba))))))))) (q (q (q (q (q (q (q (q (w 0x9c03680890fc2 0x189c0028557015e 0x2c8c0518047061a 0xd0403440058c4e) (w 0x18cc18a883f100a 0x156c2c188610212 0x20d43f880f70a16 0x137c2be8b570732)) (q (w 0x386c00a80470146 0x37dc47b890d015e 0x308c00280dd0d8e 0x189c01a855700da) (w 0x88a002c6271646 0x2c30887a3043a 0x72c040807b07de 0x174409988cd0c6e))) (q (q (w 0xd3c1b683751236 0x2a545ab857d095a 0x243407b8325002a 0x1fc42ab80351bee) (w 0x2bc70d800501f6 0x2e61188350c4e 0x37a2013c0851401 0x174405981c10b76)) (q (w 0x47c013813302fa 0x243407b869d0446 0x37439286c71bee 0x1407d87f10aae) (w 0x20d431380af1c36 0x32da013c3991846 0x17440d7812900ba 0x17631380af008e)))) (q (q (q (w 0xbc02e8c4b09d1 0x2d5c2ed802700e6 0x142c2b5852b0a5e 0x1470d8035008e) (w 0x2332013c0af0c4e 0x2bc2e88c73114e 0x2574062405d8d3a 0x17406780f70302)) (q (w 0x15f4256834f06da 0x1fc400a800b004e 0x20d470d800501f6 0x1a7405786271846) (w 0x9040f883331456 0x6ac0e080cf08fa 0x2f8c1b6844900ba 0x15f4256872b069e))) (q (q (w 0x11c34e800b004e 0xd406e8737002a 0x386c00280fb0fe2 0x308c41a8627015e) (w 0x20fc0a087148017 0x2f8c1e7836f06ea 0x11c256872b069e 0x189c2ab80dd0e6e)) (q (w 0x69202ecc23106a 0xe44378855b112e 0x189c01a8015152a 0x11c4a88cb680d3) (w 0x546fc8c9680db 0xb9c01b40738c4e 0x16ec0b683470e6a 0x1cc0f881af050e))))) (q (q (q (q (w 0x1b432e856d181a 0x14ac5ab8069005e 0x30cc099805d0afa 0x54023800b0fc2) (w 0xd406e86c701ee 0x1407d87f10aae 0x20d431380af1c36 0x2e3138b231846)) (q (w 0x155c05782210159 0x160c3138035002a 0x2e0028e1b0016 0x19dc619822910e9) (w 0x2d5c01385b70fc2 0x275c01080dd0d8e 0x3ec3f880f7006a 0x11c26f857d106a))) (q (q (w 0x386c0058c23002a 0x860578627000a 0xd1c40b835302b9 0x37dc319828711ee) (w 0x842c181090c5e 0x3ec3f880f7006a 0x137c2be850b106a 0x2c6118015008e)) (q (w 0x2bc31380051c36 0x189a002c6271646 0x3b43f0806f17d6 0x20d407b80dd0d8e) (w 0x1475887f11846 0x95a005c6271646 0x3dc05786370266 0x3ac43f88c23106a)))) (q (q (q (w 0x2c8c07e87e1010e 0x160058627000a 0x146d3400b9356 0x860028380802b) (w 0x2f6c69f8c850875 0x42c3fe4027800a 0x14c45b5402f895a 0x1af41ba810c806b)) (q (w 0x5942c087510e8e 0x18d4063812301e2 0x202c44987370e82 0x1eb4047839101ba) (w 0x11343fd88090f1e 0x3c2588362806f 0x40433081830736 0xf441c888931866))) (q (q (w 0x113406e874109de 0x36743dd400f8c06 0x140c78e1b1da2 0x1a7a023c8171caa) (w 0x14656405d800a 0x19640a6898c80d3 0x14742bc8577195e 0xbdc55e406d800a)) (q (w 0x7c40d5847c80df 0x2f8c2d184490b96 0x35a40d88bc9022e 0xd1c39b86c3050e) (w 0x179c07b80dd0772 0x2dac2d94073895a 0x14f203dc005039e 0x32143dc4081800a)))))) (q (q (q (q (q (w 0x102a044c0050fa2 0x211a051c005084e 0x543f040898112 0x1ee4047879a802b) (w 0x3d401e40ad908e 0x10f41b980f10d66 0x1d0439b87250d8e 0x5fc070403d81ba)) (q (w 0x3c421e801b08e2 0x20bc1b986030d66 0x1b1c41a88571086 0xb406e87410e6e) (w 0x12e42588158815f 0x1411c82b28167 0x10c2758494816b 0x14009404386e6))) (q (q (w 0x1456188128027 0x31e0cf87fa818b 0x267a064c3010535 0x33600285771d22) (w 0x33e08b88ab0f39 0x3460028d210cd5 0x33e00285e7019d 0x18fa069c9e3105d)) (q (w 0x35e0028431190a 0x169400f84ad022d 0x2f4c03581b10bce 0xb441a83b90d86) (w 0x20143138eb10fe2 0x404226865681b3 0x36e07b836d022e 0x179c03581b10b49)))) (q (q (q (w 0xbc33040df97a6 0x3dc06d80df0ffe 0xb441a83b90d86 0x402017ceb10fe2) (w 0x20d407b836d1d0e 0x36e75887f1005a 0x10cc53f84ad0cd1 0x1ffc504800f0cc2)) (q (w 0x36c06f89231012 0xee436180d9005e 0x3ac43f880f70b12 0x1f842f3802d106a) (w 0x267c5e7400f800a 0xbe2828005003e 0x1f1a06dc00f0c4e 0x1843ff880b08f6))) (q (q (w 0x3dc06e86370e82 0x189c07280d114fe 0x20d43f0800f01b6 0x3e75887f1005a) (w 0x99c12d82e1035d 0x68a030c36104c2 0x73c57240918122 0x36e0028eb30f2e)) (q (w 0x1b9206fc005039d 0x1040ec82b50426 0x35043ab83310a46 0x1c04364890d0306) (w 0x2c7c39c87311126 0x20d407b84ad0506 0x50c3f88291005a 0x3860028bc48083))))) (q (q (q (q (w 0x384285833f027d 0xb441a80410072 0xe61138eb10fe2 0x61c3d681cf0f8d) (w 0x396002878f031a 0x39406c803901b5 0x189c2f3800f0122 0x1e5c06886f28073)) (q (w 0x2aec4f740eb9d62 0x3ac02080e101db 0x189c04880e50072 0x179c007822701b2) (w 0x2564117400f9d62 0xd6201cc3910de2 0xadc30d40418492 0x1d4c02080390b02))) (q (q (w 0x1ac0db81b316a6 0x4ec361876305ce 0x22c1dc834702fa 0x1fc407b85890522) (w 0x3c01688351d62 0x2f8c1e880be8073 0xd3c396836f06ea 0x24602280dd0e6e)) (q (w 0x19ec14986330c85 0x122c1ba83190002 0x24429984ad0ffa 0x3743928b21008a) (w 0x105c0c5802b0116 0x1fec4038e791002 0x3ac43f880f70072 0x6007802d106a)))) (q (q (q (w 0xa441a382e700c1 0x20d475887f101ee 0x321c0154045805a 0x29a015c0451002) (w 0x31c330813d095e 0x22c3fd8e791002 0x1fc407b80390002 0x3c01688351d62)) (q (w 0x401587e08003 0x12b401187ac8003 0xb441a80cd032a 0x1812011ceb10fe2) (w 0x22f40d885a706da 0x2ea43c7823108da 0x1fec00080230057 0x1d6c01c8e79100e))) (q (q (w 0x1bc406e872506e2 0xda022c00f0722 0x346409e84b108b2 0x1cdc02287ff0cc2) (w 0x162404580dd0e4a 0x20d475887f101ee 0x201c3fd8001005a 0xe4404800f1cf2)) (q (w 0x3346e283d4806f 0xac4034045800a 0x34840228a7e8057 0x1d6c39286f10056) (w 0x22c1b880dd0722 0xe43fd8e79006e 0x20d475887f101ee 0x14000800f005a))))))) (q (q (q (q (q (q (w 0xae07b8050801f 0x3ac43f8802d106a 0x15e44e38444806f 0x321c3d64039800a) (w 0x1144044051831a 0x29fc30140238046 0x12b42bb8d9b0a16 0xb9c011823f0ffe)) (q (w 0xdc028878f11d2 0x3dc000800f0fc2 0xb441a8eb10fe2 0x1d4c0f94001800a) (w 0x4ec5a981f70d7a 0xa442cc80110656 0xe4436483b90ec6 0x5f4193400f836e))) (q (q (w 0x1bc4020800f0aba 0x3dc1a382e70722 0xee4361806b0522 0x3ac43f8802d106a) (w 0xd1c1738df5001f 0xa44016883501ee 0x42c48eb10fe2 0x1f1c221827a8023)) (q (w 0x1eb40c681850f1e 0xdd405e402387ee 0x8d43fd8b571016 0xe6c46088c70aee) (w 0x16243308101095a 0x113475887f101ee 0x431380230ffe 0x1401688350022)))) (q (q (q (w 0x9457689fe8003 0x265c2a480728023 0x12b408b89230e56 0xb441a806f003e) (w 0x8e75885e70fe2 0x33c3ce84ad1b2d 0x1bfc31b807700f2 0xb441a87f101ee)) (q (w 0x3ac400080230fc2 0x32bc57f40238c4e 0x20d407b80550266 0x2b846194025805a) (w 0x15540ca851d0c76 0x1f8400080f7004a 0x20d431380dd0d8e 0x8c75887f1005a))) (q (q (w 0x1bfc61988288003 0x20d406e86c701ee 0x8c0008025805a 0x675887f10fc2) (w 0x259412382c1198d 0x35a403b81b1035e 0xd740a182e70c6e 0x23c413082671d66)) (q (w 0x24d42f480f706be 0x20d431383b90d86 0x8e75887f1005a 0x321c0118d7f13dd) (w 0x201400289ab0002 0x3c0dc806a8003 0x3ac401688350fe2 0x6e419485f0801f))))) (q (q (q (q (w 0x9140d881d48047 0x20d201bc3b90d86 0x5da020c02d012e 0x209c417801701a6) (w 0x110c25540179056 0x1443c74061800a 0xd2465f8a2e80a3 0x3c41cc850b010a)) (q (w 0x5c75680390286 0x20d407b89bf1d66 0x1d0439b86c7005a 0x141b8876901ba) (w 0x1fec03e878e8073 0x2dac757406b9006 0x1ce313851d07f2 0x3943e381950185))) (q (q (w 0xd74339834280fb 0x3c03781e508ae 0x2f8c224807300fa 0x20d43f8801f095a) (w 0x1cdc2f587e1005a 0x189c1c8870101ba 0x1740008eb10b06 0x143422487ce80df)) (q (w 0x1b42bb8149095a 0x37439b851d195e 0x189c75880010b06 0x14016883500de) (w 0x1bc6bf85ec80e7 0x1cc57f800100ba 0xfdc039833480df 0x2022037c62700de)))) (q (q (q (w 0x200c40387ad00ea 0x1f84007834280e7 0x10cc01a823b0102 0x14d4001896a801f) (w 0xe0028eb1003a 0x1e42618e37059d 0x18dc03b80030fc2 0x1cc00780db0286)) (q (w 0x1c041b68be30892 0x3741c8834f0e6e 0x9cc70e84ad106a 0x1fc406881cf178a) (w 0x1bc3138eb10b06 0x1d0a001c0050002 0xf642298e470e56 0xd3c1b68405076e))) (q (q (w 0x365c5b584ad0a16 0x29fc31b80770866 0x20d43f880f700de 0x3ac401680dd0e82) (w 0xe0018aff0c4e 0x366c00b84ad0161 0x1da40018d9d1a42 0x20d407b800106e2)) (q (w 0x189c75887f1005a 0x1ac3f0400f800a 0x20d4000880700a2 0x8c43c401d805a) (w 0x1c043f0805517be 0x2b3431140238722 0xe46e9802b1916 0x7401188f1190e)))))) (q (q (q (q (q (w 0xb441a80f7001e 0x189c75885830fe2 0x14001800100de 0x1f840128e78801f) (w 0x20d407b86371afe 0x3ac43f8802d14fe 0x2bfc037800f0006 0x9cc06b4003801e)) (q (w 0x3e00281f90bc6 0x5f443c80431925 0xda00ec02d106a 0x2f7c3f085e504d2) (w 0x7431b80770047 0x3c06e87371d66 0x1fc46428e1d1512 0x1bc3138eb10002))) (q (q (w 0x283a007c0050006 0x15e401084e507fe 0x10c42f180711182 0x2a24011401d800a) (w 0x1fc407b863700ee 0x400e802d106a 0x29fc00186271d62 0x12a2000c06f001e)) (q (w 0x142bd4003800a 0x76002840a801f 0x15e2010c0050aed 0x142064023800a) (w 0xae0028408804b 0x276201bc0050949 0x144de4039800a 0x1460028a188087)))) (q (q (q (w 0x23fa02ac0051411 0x14652406b800a 0x1c60028dd280df 0x18fa039c0051b39) (w 0x141034075800a 0x20600283c880fb 0x29da042c0051285 0x141ee408b800a)) (q (w 0x25e0028de48123 0x3482058c0050d6d 0x1422340bd800a 0x30e0028d9a817f) (w 0x832063c0050401 0x1415940cd800a 0x160028ab8819f 0x1f8206ccdc909c5))) (q (q (w 0x8143f04095812a 0x39611e87e081b7 0x1f82077c2370fc1 0x2e643f040f99366) (w 0x1a603487e081f7 0x1f8207ec22703d1 0xe0c3f0410791e2 0x1f6113807c8213)) (q (w 0x1dc2042c0850fc1 0x89c5a1410b844e 0x2c605887e0821b 0x1f82052c0a50fc1) (w 0xb441a410f959a 0x1524278885e8223 0x7c01784ad01b2 0x1470d401f90c2))))) (q (q (q (q (w 0x7f405c86e6800b 0xb3c01f800d0426 0x165444a8baf0596 0x3612880a90372) (w 0x163c32185a70cfd 0xc01b836d0892 0xe4438082d101ce 0x154a017c3b90eaa)) (q (w 0x374403d403f885a 0x11a06cce1b0173 0x2f43ce40018002 0x205c089ce1b0326) (w 0x4662e08b46822f 0xac1b68ad507b5 0xae2f184270146 0x332c22180bb017d))) (q (q (w 0x21403783948147 0xd40cd406f99da 0x7201ac8d90b66 0x142c010401d86da) (w 0x15a05dc4ad010b 0x202bc0dd0e6e 0x257432a40bf864a 0x1fc442f88610142)) (q (w 0x2050c3710ed2 0xcec000411b96b6 0x48614c8000823f 0x2093c1510001) (w 0xccc0004129829e 0x4b60a580008257 0x2097c1470001 0xce40004131866e)))) (q (q (q (w 0x4e60a28000826b 0x209dc9710001 0xa8c00040db81b6 0x4fe1018000827b) (w 0x20a1c7790001 0x3ec000414588d2 0x51e4a8800081f7 0x20a4ccfd0001)) (q (w 0x2fc1a6414b8936 0x5364668000817f 0x20a7ca9b0001 0x17f400041518b7e) (w 0x55619e800082a7 0x20abc6070001 0x22c00041598c42 0x42e08580008117))) (q (q (w 0x2048c0910001 0x12c000415d922a 0x58e12b80008097 0x20b3cd0f0001) (w 0xf9c00041698c9a 0x5be0e1800082db 0x2081c1030001 0xde4000416b82d6)) (q (w 0x296052800082e3 0x20bac4d30001 0x241c000406780ce 0x3fe07f800082ef) (w 0x2063c0c70001 0x25408240018416 0xb6a04acced0206 0x6f40ae41058b9a)))))))) (q (q (q (q (q (w 0x12b401b415d8616 0x5f65348df482f3 0x3fe09d80ff02e1 0xd20c0c2b10c4d) (w 0x16ca01ac02d02d6 0x15c403a418381be 0xb403d80e101be 0x174077835e80eb)) (q (w 0x2a34007407b823e 0x12b4036c02d00da 0x1ac224845b0f9e 0xb431380fb0102) (w 0x60406e87370222 0x28c067406b80f6 0x12b400280a10147 0x189c40b80f70076))) (q (q (w 0x1ec1dc87f10222 0x13c57f406b80d6 0x2d3a027c06b0252 0x103c17e8a830516) (w 0x3c31a89630a16 0x12c46858cc90042 0x3a1c02b8101095a 0x5ac07b804f015e)) (q (w 0x44401686271c5e 0x1dcc3b4875b0fe2 0x6041dc876306e2 0x386a027c06b0266) (w 0x14050407b8252 0x1ec74387cf095a 0x1cdc035804f0146 0x604088862701ba)))) (q (q (q (w 0x4741c585b2809f 0x1cc256809c80d7 0x3dc4e281110186 0x27670d87f10222) (w 0x13c0c0862702c6 0xd7416181e08187 0xd7a077c12b1856 0x160c07781691bfe)) (q (w 0x60404e80c3009e 0x1acc428404f8c4e 0x268a04ec83f1052 0x30e627843f063a) (w 0x145c21f80ed00d9 0x3c01088d3133e 0xe44f7406d82ce 0x136c26f8997133e))) (q (q (w 0xfa01cc16700da 0x3c016811702d6 0x5f4051403f8042 0x13c01f806d814a) (w 0x33b410d40a38c4e 0x189a052c0570c72 0x292036c04f00da 0x12b426f89970fd2)) (q (w 0x189c02780a30072 0x27ba01cc02d0222 0x59c70d8045019a 0x43c08386228147) (w 0x3bac0898052814b 0x840618407014a 0xb41588111001e 0x3e405180dd0e4a))))) (q (q (q (w 0x16ca010c62700ba 0x19cc349819b017a 0x8426a84df086e 0x17407c81450146) (w 0x13c016806d0072 0x37b427340218c4e 0x13e0b387d28073 0x3ac440b86270312)) (q (w 0x130409c40538042 0x4ec01081350242 0x218401e80b680db 0x192427780af082a) (w 0x11340bf817b01ea 0x1d0439b8111013a 0x3c441f882901ba 0x1b1c414883f0222))) (q (q (w 0xf606e87410e6e 0x189c036802d02de 0x8442d81810b06 0x20d2036c11f00a6) (w 0x39c0458737013a 0xc0406482df01ba 0x3fc0d78149018e 0x22e010815d0276)) (q (w 0x137c3c380970f4d 0x63c0c4819309b6 0xfe40b8627007e 0x3ac4036808b02aa) (w 0x1b600a81810042 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12282208403),(1,118761685827734),(2,139103322177728),(3,14698537099),(5,1974503),(6,53175408126124311449095379844820557871),(7,15101264080),(8,58337164757469067310383239),(9,16107700336),(10,1974318),(11,7626800101776549234997265286414391),(12,138553499058300),(13,8301971645119817506886),(14,1071971074416164935),(15,9298172443476188094519),(16,15436529710),(17,15101296848),(18,1071970524325265550),(19,132504977145934),(20,123159195345031),(21,886441239347253518923769634854),(22,215),(23,5050854846392788943917650935169062),(24,64383085321282157165019270),(25,139103053250675),(26,16980385999),(27,118761685926038),(28,5030574912368017789868680970035246),(29,8539508527287539113596986302324758),(30,5111781307901243140027784469831793),(31,1121528264047198323),(32,4612231016111619711031),(33,15101264077),(34,136904298946705),(35,192),(36,69955653855569445169670854628402978838),(37,139103321907373),(38,1017898737199005810),(39,15101288476),(40,130307229155533),(41,15436832814),(42,8781632078167615832262),(43,69521278336062065973321750),(44,123709487784050),(45,7626810007714493832351594782195768),(46,238),(48,1085498367181070481),(49,47834259308599),(50,11437526309087280939033),(51,11437674927875655442487),(52,1892398),(53,1139542662221136029),(54,15436300334),(55,569518312424582710488760107054),(56,136904298856605),(57,123705595469969),(58,74962182479715871397249181),(61,14698414235),(62,8080637769174517440559),(64,66196584758190690435940467),(66,15101263965),(68,8892366527523834789912),(69,1121522764878274606),(70,9150449851753615073337),(71,139103321661585),(72,14698528915),(73,1013431426891767952),(74,113811735502894),(76,131956429291632),(77,6288161063098433647891450694131762),(80,76171477301772565236596851),(83,27506272508047993652527118),(84,11806425149670160793647),(85,113809185431598),(86,9335088385292863995920),(87,614087781022193188673327882266),(88,7896138809286270738478),(89,63145794036039231885188840001720819769),(90,1085491219147522201),(91,20771520163811004558456401839370944518),(92,1121520016166486173),(93,15100256345),(94,136904298438801),(95,4575067278447493840924),(96,136902151053457),(98,1117015865776595008),(101,98410049232918),(103,16174809232),(104,1121520016166404253),(105,9150512885652033036366),(107,614091106047844006620777013405),(108,136904298848448),(109,11476754478),(110,428),(111,123708950945945),(112,123709555335325),(113,1139543208956854327),(114,131403116503086),(116,1121502422168338577),(117,75263934287742366597120090),(118,136902150946960),(120,104584702257691367991533587),(121,1085498367181185200),(126,594274090083926915833163513903),(128,47834259308566),(129,117661637206151),(130,5132063720525659652819035532476531),(132,7932924208294592069678),(133,11946786863),(134,97318255804463),(136,86),(137,136904298725441),(138,57181517660198),(140,4192877697313248103975959528531891473036927063),(141,14698234013),(143,1392794),(144,12282405043),(145,563013732679770189),(146,1121523864994152632),(147,14698111123),(148,14698127515),(149,12013887643),(150,10537361547),(151,10537361555),(152,1458346),(154,1458330),(157,11611234350),(158,12282388627),(159,11611234443),(161,1728659),(163,12416622746),(165,12282314866),(166,10537361542),(167,100616589492363),(168,9298276030114297864306),(169,117661972979827),(171,101717040775283),(172,100067639115891),(173,123709286916303),(176,14020088512500851777563),(177,12953272434),(178,1558295504352829451),(181,16980295873),(182,14698299549),(183,1017933376915955826),(184,94018043166766),(186,123709756686493),(187,100617327558790),(188,118211594076249),(193,1013423728498024592),(202,123709756219537),(205,12886179992),(226,93696215596118192817561625),(267,1135043461982617715),(277,35738154893360),(278,26391433527334),(289,819754100241612915),(297,508963386433069073),(300,33852284366665173325643792),(342,103372345069028722682322966),(344,15101190190),(418,8855473083357954695207),(419,30790016974870),(420,50583642456090),(440,413),(455,136354475212865),(456,432),(457,1540279456911474758),(476,420),(478,3099404326940615180298),(497,424),(500,1499200),(505,1504246261309063182),(507,132506252435609),(534,1135044009322422387),(541,113262583840846),(575,614090803521236679881858228271),(583,1558296054712647754),(607,968374537145081902),(608,9335169525958097338483),(609,8486322008206566809616),(610,136903762043084),(631,1558295504352788506),(632,563016481593032760),(633,9298280536463375671411),(650,37480242601796606584487964),(660,123709823844433),(662,8265073695707660148870),(677,104584701487576381735501911),(712,891425031574052344718489354278),(714,463901001410535438),(719,76171182108771461058199608),(729,12886147216),(736,113643491678320666228826199),(760,463901001343385614),(767,9298276029016866521177),(787,224),(789,1135041810433212531),(795,1745010702),(797,113260167888974),(807,846825948315760485068392259672),(811,9150593986729276547159),(816,517963990832963606),(854,138551351279740),(856,12765664863547799822362),(863,224851335921670),(865,3449143),(867,3514655),(875,9150593972441799458873),(896,3547447),(898,13208332681418425950255),(902,3547457),(908,544999334170386520),(911,14631010331),(914,3514703),(923,3514711),(928,3514715),(945,3449203),(946,222654258888719),(951,856730677555863171585989828686),(955,12886179984),(1012,117659959230487),(1074,9150666030035837517881),(1079,1360149213027319825),(1080,16174817453),(1087,3481959),(1090,74962256325246109491986630),(1103,126458871152742),(1122,132504104542361),(1136,3481903),(1146,9150593984536427307062),(1166,132504104632488),(1190,8486484158686758821927),(1198,136352327213111),(1199,100616522227758),(1218,12765664862997775466522),(1271,10470228112),(1307,73752592536779443454320793),(1317,26297235985448724523532298),(1331,1581113),(1349,113643639274792352479641625),(1373,16711688345),(1387,108208048433055081739894822),(1414,12953264273),(1423,12618090910408166268950),(1426,103371201177185291808202822),(1432,1116998272919207993),(1442,132503232192558),(1451,123709890822301),(1461,123709823770769),(1463,106114214731921),(1464,869293696008650897),(1465,12953493657),(1466,12953428113),(1513,1859699),(1519,113259361722383),(1521,1540279456911474743),(1522,15033958544),(1524,1835191),(1526,927847080649941007),(1557,12953485483),(1561,1288072927291588630),(1562,139104597442732),(1596,16711942337),(1616,1085491219280551951),(1620,138553498763388),(1637,16175194158),(1642,136354475802744),(1643,15033663632),(1649,981870491076845706),(1659,139104060448987),(1676,103367622207080622914215958),(1684,15033958556),(1694,15503990991),(1695,123159128309838),(1697,139104932987061),(1701,8486430115490425069607),(1703,126454307356774),(1705,136905372475561),(1714,16712081601),(1716,1396163716999208998),(1721,1008919572671488015),(1728,126456722931809),(1739,123709555335313),(1765,16711688373),(1779,106114953052305),(1785,8781442906089055207470),(1794,1121528812259319953),(1800,132504104665268),(1805,1573020),(1810,119859653607514),(1832,9150512902143969075257),(1834,1835200),(1839,1278104),(1853,106114416181401),(1855,1573016),(1859,119854485659731),(1869,16175071425),(1880,1581239),(1881,119856969154650),(1892,7932928714643803816070),(1898,13651725588179337232434),(1915,123159933616218),(1918,1278017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd941b4803900a1 0x33dc0b885dd097e 0x4ac09d8021024e 0x3b2201cc62700da) (w 0x1ac6714097897e 0x2144256871880d7 0x1462ee805110be 0x14434c814d0065)) (q (w 0x3ac4035810512be 0x8442d812b01b6 0x1b409d8c350c66 0x422019c0390c4e) (w 0xcc0b7805d01ca 0x36c2c180210072 0x167a019c06d0256 0xb9c16b80d502f2))) (q (q (w 0x12fc084809702e2 0x1b409580db0042 0x2ac09787768073 0x3ac404a806f02e2) (w 0xf406d806d0042 0x189c029885f0072 0x13201cc03310b6 0x84019803902a2)) (q (w 0x5403680db0b06 0x4c409084c08067 0x189c010804b0066 0xe601080330296) (w 0x2c201ec0330261 0x1b404a8177005a 0x2ba025c021007a 0x44403d8e871daa)))) (q (q (q (w 0x1d8c01e82870096 0x8475886270772 0x52c01c806d0266 0x37ca01cc0330042) (w 0xf4090813d168a 0x8401980391996 0xac4045403380da 0xfa01cc0330c4e)) (q (w 0x52c01980211d62 0x5600a80390042 0x195c47a844d00c5 0x37439b8835164a) (w 0x5603480148043 0x2122019c09b0fd9 0x205c01cc1970226 0xd1443784c2807b))) (q (q (w 0xf8c4708bdf0466 0x12e17380ca807f 0x562026cb7501d1 0x21946b440519856) (w 0x1440504053868a 0x184c047811880bb 0xb443c881150f5e 0x94c0dc85a9038a)) (q (w 0x1da440a881d01ee 0x541dc86c306e2 0x23404786d680c7 0x63c056800d1662) (w 0x1fc400a8193032e 0x1c2c47086c300c6 0x4441b883e30772 0x1b0c006c0530fe2))))) (q (q (q (q (w 0x5408887f10772 0xf2029c05d00a2 0x72028c05300a2 0x1314017401d886a) (w 0xb4417380f7106a 0xee436181b90596 0x7746b4402f802a 0x16342c8839d06ee)) (q (w 0x2b5a029c1b90e0a 0xdc001862b06da 0x39c07b8835098a 0x20d2001c0150372) (w 0x163c08085a7024a 0x1e7400e83e310fe 0x1d6438e80530c2e 0xa4c17387650d7e))) (q (q (w 0xda4001802f059e 0x197c2f785e30056 0xee436183e310fe 0x21c04180770372) (w 0xe00a807900fe 0xd540ed821104b1 0x22200ec5950be2 0x20546c08189031e)) (q (w 0x33c04f801c8057 0x17bc2ca824906c2 0x3814071401d85ce 0x33c013895d0006) (w 0xa2c00e80871c22 0x6e416782d105ce 0x1b0c08887f101ee 0x2a2a001c0150772)))) (q (q (q (w 0xd843dc885705ce 0x6bc13a88c51aa6 0xac0b5887110b2 0x1441b887690006) (w 0x8b2001c111005a 0x2384117401d8372 0x51c1ae402787c6 0xde0fa811e805f)) (q (w 0x54017802b003a 0x205a00ec0030fe2 0xac0dc8d6906aa 0x541dc86c30222) (w 0x1fc4001801d005e 0xbc01e80a0803b 0x32015c01d0006 0x1b0c015816b1a86))) (q (q (w 0x4443f8801d0772 0xe00a8003005a 0x1e8a006cdcb0099 0x17fc58f401d832a) (w 0x34643e1402b908a 0x4d2017c84510d6 0x30ca026c00702ee 0x62c426882502c2)) (q (w 0x1e92028cca90fa6 0x1f02029c7c3032a 0x48c525401d803a 0x4042088a4a80bb) (w 0x11340788141014e 0x1244088c330962 0x20345f6881d1032 0x1d0439b86c701ee)))))) (q (q (q (q (q (w 0x29a031c3b901ba 0x5942588a4b0822 0x198407880870202 0x219c4358831089a) (w 0x1d0439b86c7108a 0x19c115406981ba 0x9c10980be80cf 0x944054828b0366)) (q (w 0x212c6b980331ad2 0x1fc434080050dae 0x1c340c4819706a2 0xce08883910e02) (w 0x30cc078814100b9 0x4c77b86350962 0xb41c780211a7e 0x1d0439b86c706a2))) (q (q (w 0x12b4019806901ba 0x1fc407b83b90076 0xbbc03340338222 0x54420884304a2) (w 0x1761c887010222 0x123c1f9850b0a51 0x4041cd8375016e 0x4cc02e844d01e2)) (q (w 0x1c9436380871866 0x5406e87410e6e 0x3dc1dc803b095a 0x379c66b405d8222) (w 0x11602280ec80cf 0x244121816d00ce 0x205c0b58dcb09e6 0x4fc03e4067805a)))) (q (q (q (w 0x244094811b0102 0x2f7c0ca863a80d7 0x740b086371866 0x1440c2818700a6) (w 0x205c0b5806b0fa6 0x1fc407b802d00ce 0xdc43b980dd0d8e 0x30ca00ec0150222)) (q (w 0x1b1c016876f0e3e 0x10a029c0dd0e82 0x10b47598445055a 0x14c0388abb017a) (w 0xb440b816b18f2 0x37439b87f101ee 0x10e00e80150222 0xa1c085821902ad))) (q (q (w 0xd7c1ae82e7068e 0xb400e804300c6 0x5408887f101ee 0x4a401b8026803b) (w 0x9440278d291ae6 0x6240cb83510026 0xe2009c015003a 0x174414402786a2)) (q (w 0xcc256800500d2 0xd4400980270076 0x3dc00a83b9003a 0x2c2c481110fe2) (w 0x3dc5f68636800b 0x1dcc00680508017 0x335c06e83710d8e 0xb40b5811101ee))))) (q (q (q (q (w 0x21c0ca80168027 0xdc431b876917be 0x3dc0948013008a 0x4cc00a81110fe2) (w 0x2dc2009c0050006 0x5340088b7316de 0x21c3b7800d01a6 0x18dc3a0807717be)) (q (w 0x5ac009805701ba 0x4443f880f7005a 0x140018133002a 0x35a405e8e50801b) (w 0x21c6b98d4b0876 0xe4431b870117be 0x1fc407b800b032e 0xc09980150222))) (q (q (w 0x21c31b400b800a 0x3dc09483f70c76 0x4cc00a81110fe2 0x12b4650800e8023) (w 0x3a6c00880570c6e 0xc099800b001a 0x543f880f7000a 0x2e1f480058222)) (q (w 0x64c3dd80730f39 0x2c5f48efd031e 0xe344424005800a 0x54c0a183670012) (w 0x386c05c817517a6 0x14003802d0bce 0x40c02640079caa 0x1c70d81290006)))) (q (q (q (w 0x189a003c005005a 0xb40b58005003e 0x1e0038eb10fe2 0x13bc03b83b70049) (w 0x2e06e87410c6e 0xd22006c12d0219 0x1f4c22681370a26 0x1c0888e250d5a)) (q (w 0x382007c005006a 0xb41dc8049095a 0x1c08887f101ee 0x189c007800501b2) (w 0x16cc0188a368023 0x39c256843302b6 0x4041c9801b16ae 0x1cdc002836d06fe))) (q (q (w 0x4e088844d01ba 0x2d5c10b848502e5 0x36401a837f0026 0x10ac02a4013800a) (w 0x5e2f3888506ca 0x20fc00b814d0025 0x3c06c800717a6 0xb400281030c4e)) (q (w 0x379c07540118022 0xc644f740139b96 0x4c156835d1b2e 0x1401a84f301a2) (w 0x44475887f101ee 0x1ed45868796802f 0x4041b6800a8037 0x61c00d844d026e))))))) (q (q (q (q (q (w 0x3ac43f880f7030a 0x13c4327400b8222 0xd74256802f05ce 0x2c3e980e101be) (w 0xb406e8737002e 0x1401a85e7000e 0x3ac43f880f70c4e 0x1452005c1110022)) (q (w 0xe6c2b2847107a2 0x4cc08086b1130a 0x1fc400180f717c6 0x2c06e87410e6e) (w 0x3f2008c111089a 0x103c02f814f0352 0x11fc004852d029a 0x4401480c50002))) (q (q (w 0x2c00280150d02 0x57c0038ef717ca 0x204a000c03d1a52 0x18d42e087190166) (w 0x16a4000801900b6 0x227c04c803d19aa 0xdc43b987690eb6 0x6088800b005a)) (q (w 0x12b42a5850b16d5 0x3743a0873701c2 0x3c41f81830222 0x600380050002) (w 0x210441d80411085 0x14441de4009907a 0x1ac44c2839b08e2 0x8401580090cc2)))) (q (q (q (w 0x3743a0873718f2 0x18dc03f802d02d6 0x44475887f101ee 0x3ac06080128013) (w 0x1ac41568084801f 0x3ac43f880f7001e 0x19400d400f8222 0x1fc4088894d1086)) (q (w 0x2ec35840119d62 0x2400780110cc2 0x3dc099863700f2 0x475887f10006) (w 0xe4439b87410e02 0x54003800b01ba 0x600283ed0222 0x8c0cd851d00e9))) (q (q (w 0x10d431380b501b2 0x1400085e3019e 0x1e73d89ee8007 0x178c0168d6501ad) (w 0x8c13a8093000e 0x3a6c079843100c2 0x42f1800310e2 0x12c0984001800a)) (q (w 0x58c1af800d06ba 0x1fc400080151cbe 0x39fc758802d0fd2 0xc58680468007) (w 0x18dc0998162800b 0x2dcc462891c800f 0x1a004c003008e 0x3dc00a8d3d17be))))) (q (q (w 0x1402c88350fe2 0x3ac400180010c4e 0x4cc08f4007808e 0x2f7c01f863703ea) (w 0x1fc407b8009002a 0x189c0028059106a 0x11c75880030002 0x299c6b44009800e)) (q (w 0x2406f8d4f0372 0xe4438087f1000e 0x540028059106a 0xc3138eb10002) (w 0x8e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h53 h55 h59 h61 h79 h94 h95 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1052,Z2003,Z2898⟩,⟨(R u15 Z315 15),Z1232,(R u98 Z2160 98),Z3177⟩,⟨Z548,Z1424,(R Z2323 u125 125),Z3579⟩,⟨(R u15 Z735 15),Z1779,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2033,Z2946⟩,⟨Z383,Z1271,Z2211,(R u63 Z3265 63)⟩,⟨Z606,Z1444,Z2362,Z3680⟩,⟨(R u16 Z793 16),(R u98 Z1826 98),(R Z2644 u123 123),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1177 u95 95),Z2056,(R Z2991 u50 50)⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),Z2240,Z3328⟩,⟨(R u15 Z633 15),Z1504,Z2381,Z3739⟩,⟨Z950,Z1882,Z2692,Z3938⟩⟩,⟨⟨⟨Z276,(R (R Z4161 u53 53) u117 117),Z276,Z276⟩,Z1213,(R Z2111 u97 97),Z3087⟩,⟨Z498,(R Z1391 u123 123),Z2269,Z3495⟩,⟨(R u16 Z674 16),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2425 127),Z3835⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u127 Z2837 127),(R (R Z4029 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4063,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1072 u81 81) u117 117),Z2008,(R Z2907 u128 128)⟩,⟨Z329,Z1236,Z2170,(R Z3198 u61 61)⟩,⟨(R Z560 u79 79),Z1428,(R Z2328 u125 125),Z3613⟩,⟨(R u16 (R u15 Z780 15) 16),Z1789,Z2594,Z3896⟩⟩,⟨⟨⟨Z175,(R (R Z4109 u53 53) u117 117),Z175,Z175⟩,Z1135,Z2041,(R (R Z2959 u123 123) u125 125)⟩,⟨Z398,Z1280,(R Z2221 u123 123),(R u63 Z3269 63)⟩,⟨(R Z613 u80 80),Z1464,Z2367,Z3689⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2652,Z3922⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4136 u53 53) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2064,Z2997⟩,⟨(R u65 Z440 65),Z1355,Z2254,Z3339⟩,⟨Z651,Z1513,(R u63 (R u15 Z2392 15) 63),Z3758⟩,⟨Z961,(R (R Z1901 u97 97) u117 117),(R Z2697 u114 114),Z3946⟩⟩,⟨⟨⟨Z283,Z4165,Z283,Z283⟩,Z1217,(R Z2116 u97 97),(R Z3093 u59 59)⟩,⟨(R u15 Z518 15),Z1397,Z2275,Z3525⟩,⟨Z702,(R u98 Z1739 98),Z2456,Z3858⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R u127 Z2850 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4069,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),Z2014,Z2912⟩,⟨Z336,Z1248,(R Z2193 u59 59),Z3220⟩,⟨(R u16 Z572 16),Z1433,Z2337,Z3632⟩,⟨(R u16 (R u15 Z784 15) 16),(R Z1794 u97 97),(R (R Z2620 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,(R (R Z1154 u31 31) u55 55),Z2045,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z403 u80 80),(R Z1286 u81 81),Z2226,(R u63 Z3273 63)⟩,⟨(R Z617 u80 80),(R (R Z1473 u31 31) u61 61),Z2371,Z3718⟩,⟨Z917,(R u98 Z1840 98),Z2678,Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4153 u53 53) u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1191,Z2080,Z3007⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u59 59),Z2258,Z3462⟩,⟨Z663,Z1606,(R u63 Z2399 63),Z3773⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),Z2768,Z3955⟩⟩,⟨⟨(R Z295 u66 66),Z1224,(R u34 Z2128 34),Z3112⟩,⟨(R u15 Z525 15),Z1402,(R Z2300 u61 61),Z3543⟩,⟨(R Z719 u80 80),Z1754,Z2472,Z3868⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),(R Z2880 u55 55),(R (R Z4045 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2021,(R (R Z2933 u59 59) u61 61)⟩,⟨(R Z350 u79 79),Z1262,Z2200,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z599,Z1439,Z2357,Z3641⟩,⟨(R u16 Z788 16),Z1799,Z2632,Z3909⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4123,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,Z2052,Z2971⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),Z2231,Z3321⟩,⟨Z628,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2377,Z3724⟩,⟨Z935,Z1854,Z2682,Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1208,Z2096,(R Z3015 u114 114)⟩,⟨Z455,Z1381,Z2265,Z3467⟩,⟨(R Z667 u79 79),(R (R (R Z1653 u80 80) u94 94) u95 95),(R u127 Z2414 127),Z3799⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2799,Z3959⟩⟩,⟨⟨(R u15 Z308 15),Z1228,(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z541,Z1412,Z2309,Z3574⟩,⟨(R (R Z723 u80 80) u94 94),(R Z1769 u33 33),(R (R Z2485 u80 80) u128 128),Z3880⟩,⟨Z1037,Z1987,Z2891,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,Z2005,Z2901⟩,⟨(R u15 Z317 15),Z1233,(R u98 Z2161 98),Z3190⟩,⟨Z554,Z1425,Z2324,Z3591⟩,⟨(R (R u15 Z750 15) u31 31),Z1780,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3885⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,(R u82 Z1121 82),Z2037,Z2947⟩,⟨Z386,Z1273,(R Z2217 u123 123),(R u63 Z3266 63)⟩,⟨Z607,Z1446,Z2363,Z3684⟩,⟨(R u16 Z794 16),(R u98 Z1827 98),(R Z2645 u123 123),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1179 u95 95),Z2057,Z2992⟩,⟨Z429,(R u82 Z1329 82),Z2250,Z3333⟩,⟨(R u15 Z634 15),Z1506,Z2382,Z3741⟩,⟨Z951,Z1887,Z2693,Z3939⟩⟩,⟨⟨⟨Z277,Z4162,Z277,Z277⟩,Z1214,(R Z2112 u97 97),Z3090⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),Z2270,Z3496⟩,⟨(R u16 Z675 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2435,Z3837⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R u127 Z2840 127),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R (R Z1074 u81 81) u117 117),Z2009,(R Z2909 u128 128)⟩,⟨Z330,Z1239,Z2172,(R Z3199 u61 61)⟩,⟨(R Z561 u79 79),Z1429,Z2329,Z3614⟩,⟨(R u16 (R u15 Z781 15) 16),Z1790,(R (R Z2615 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z176,Z4110,Z176,Z176⟩,Z1141,Z2042,(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z400 u80 80),(R Z1282 u81 81),(R Z2222 u123 123),(R u63 Z3270 63)⟩,⟨(R Z614 u80 80),(R (R Z1469 u31 31) u61 61),Z2368,Z3691⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2664,Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4137,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1186,Z2065,Z2998⟩,⟨(R u65 Z441 65),(R (R Z1363 u31 31) u59 59),Z2255,Z3341⟩,⟨Z652,Z1515,(R u63 Z2394 63),Z3762⟩,⟨Z962,(R (R Z1903 u97 97) u117 117),(R Z2699 u114 114),Z3949⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,Z1218,Z2117,(R Z3094 u59 59)⟩,⟨(R u15 Z519 15),Z1398,Z2294,Z3539⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2462,Z3860⟩,⟨(R u82 Z1009 82),Z1955,(R u127 Z2852 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4070,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),Z2016,Z2921⟩,⟨Z342,Z1251,(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u16 Z584 16),Z1436,Z2339,Z3633⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z1795 u97 97),Z2621,Z3906⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R (R Z1155 u31 31) u55 55),Z2046,Z2965⟩,⟨(R Z404 u80 80),(R u18 Z1297 18),Z2227,(R u63 Z3274 63)⟩,⟨Z618,Z1490,Z2374,Z3719⟩,⟨Z922,(R u98 Z1841 98),Z2679,Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,(R Z2088 u33 33),Z3010⟩,⟨(R u65 Z449 65),Z1369,Z2259,Z3463⟩,⟨Z664,(R u16 Z1618 16),(R u63 (R u15 Z2401 15) 63),Z3774⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z2793,(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1225,(R u98 Z2145 98),Z3113⟩,⟨(R u15 Z529 15),Z1403,(R Z2302 u61 61),Z3547⟩,⟨(R (R Z720 u80 80) u94 94),Z1763,(R Z2482 u128 128),Z3873⟩,⟨Z1021,(R Z1982 u55 55),(R Z2881 u55 55),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2025,(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z351 u79 79),Z1264,Z2203,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z600,Z1440,Z2358,Z3644⟩,⟨(R u16 Z789 16),(R u34 Z1801 34),Z2633,Z3912⟩⟩,⟨⟨⟨Z194,Z4124,Z194,Z194⟩,Z1167,Z2053,Z2972⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2232,Z3324⟩,⟨(R u15 Z630 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2378,Z3733⟩,⟨Z936,Z1867,Z2683,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4158 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2097,(R Z3016 u114 114)⟩,⟨Z486,(R Z1388 u95 95),Z2266,Z3488⟩,⟨(R Z668 u79 79),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2416 127),Z3826⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R (R Z2800 u114 114) u117 117),Z3960⟩⟩,⟨⟨(R u15 Z309 15),Z1229,(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z542,Z1413,Z2311,Z3575⟩,⟨(R u16 (R u15 Z725 15) 16),(R Z1770 u33 33),(R (R Z2486 u80 80) u128 128),Z3881⟩,⟨(R (R Z1046 u17 17) u53 53),Z1990,Z2892,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4060 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,Z2006,Z2904⟩,⟨(R u15 Z318 15),Z1234,(R u98 Z2163 98),Z3194⟩,⟨Z558,Z1426,(R Z2325 u125 125),Z3596⟩,⟨(R u16 (R u15 Z778 15) 16),Z1781,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3886⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,(R Z1126 u94 94),Z2039,Z2948⟩,⟨Z392,Z1274,(R Z2219 u123 123),(R u63 Z3267 63)⟩,⟨Z611,Z1447,Z2364,Z3686⟩,⟨(R u16 Z797 16),(R u98 Z1828 98),(R Z2646 u123 123),Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1180 u95 95),Z2060,Z2994⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),Z2252,Z3335⟩,⟨Z643,Z1509,(R u63 Z2385 63),Z3745⟩,⟨Z952,Z1893,(R Z2695 u114 114),Z3944⟩⟩,⟨⟨⟨Z281,Z4163,Z281,Z281⟩,Z1215,(R Z2114 u97 97),Z3091⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),Z2271,Z3517⟩,⟨(R u16 Z687 16),(R u98 Z1735 98),(R u16 Z2448 16),Z3849⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R u127 Z2841 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4067,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1075 u81 81) u117 117),Z2010,(R Z2910 u128 128)⟩,⟨Z332,Z1242,Z2174,(R Z3200 u61 61)⟩,⟨(R Z563 u79 79),Z1430,Z2332,Z3619⟩,⟨(R u16 (R u15 Z782 15) 16),Z1791,(R (R Z2616 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z184,Z4111,Z184,Z184⟩,(R (R Z1151 u31 31) u55 55),Z2043,(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z401 u80 80),(R Z1283 u81 81),Z2223,(R u63 Z3271 63)⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),Z2369,Z3697⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2665,Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4139,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1189,Z2076,Z3003⟩,⟨(R u65 Z443 65),(R (R Z1364 u31 31) u59 59),Z2256,Z3403⟩,⟨Z653,Z1525,(R u63 Z2396 63),Z3763⟩,⟨Z963,(R (R Z1904 u97 97) u117 117),Z2753,Z3951⟩⟩,⟨⟨Z288,Z1222,(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨Z522,Z1400,(R Z2297 u61 61),Z3540⟩,⟨Z715,Z1746,Z2463,Z3861⟩,⟨(R u82 Z1010 82),Z1958,(R Z2855 u117 117),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2017,Z2922⟩,⟨Z345,(R Z1256 u17 17),(R Z2196 u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z594,Z1437,Z2355,Z3635⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z1796 u97 97),Z2623,Z3907⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4119 u53 53) u117 117),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1156,Z2047,Z2966⟩,⟨(R Z405 u80 80),(R u18 Z1299 18),Z2229,Z3317⟩,⟨(R u15 Z621 15),(R (R Z1494 u94 94) u95 95),Z2375,Z3721⟩,⟨Z924,Z1850,Z2680,Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1200,Z2091,(R Z3012 u114 114)⟩,⟨(R u65 Z450 65),Z1370,Z2261,Z3464⟩,⟨(R Z665 u79 79),(R u16 Z1623 16),(R u63 (R u15 Z2402 15) 63),Z3787⟩,⟨(R Z969 u81 81),(R u34 Z1917 34),Z2794,Z3957⟩⟩,⟨⟨(R Z298 u66 66),Z1226,(R u98 Z2148 98),Z3117⟩,⟨(R u15 Z530 15),Z1404,Z2303,Z3560⟩,⟨(R (R Z721 u80 80) u94 94),Z1764,(R Z2483 u80 80),Z3874⟩,⟨Z1023,(R Z1983 u55 55),(R Z2883 u55 55),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2027,(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z352 u79 79),Z1265,Z2205,(R u127 Z3260 127)⟩,⟨Z601,Z1441,Z2359,Z3651⟩,⟨(R u16 Z791 16),(R u34 Z1802 34),(R Z2641 u123 123),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1168,Z2054,Z2977⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2233,Z3325⟩,⟨(R u15 Z631 15),(R (R Z1499 u95 95) u125 125),Z2379,Z3735⟩,⟨Z948,(R (R Z1875 u33 33) u53 53),Z2690,Z3936⟩⟩,⟨⟨⟨Z244,(R (R Z4159 u53 53) u117 117),Z244,Z244⟩,Z1211,Z2102,(R Z3017 u114 114)⟩,⟨Z489,(R (R Z1389 u95 95) u123 123),Z2267,Z3491⟩,⟨(R Z670 u79 79),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R u127 Z2420 127),Z3829⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R (R Z2802 u114 114) u117 117),Z4019⟩⟩,⟨⟨Z310,Z1230,(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z546,Z1421,Z2315,Z3577⟩,⟨(R u16 (R u15 Z726 15) 16),Z1777,(R (R Z2487 u80 80) u128 128),Z3882⟩,⟨(R (R Z1048 u17 17) u53 53),Z1996,Z2895,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1071 u81 81) u117 117),Z2007,(R Z2906 u128 128)⟩,⟨(R u15 Z320 15),Z1235,Z2166,Z3195⟩,⟨(R Z559 u79 79),Z1427,(R Z2326 u125 125),Z3602⟩,⟨(R u16 (R u15 Z779 15) 16),Z1782,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3895⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,Z1129,Z2040,Z2958⟩,⟨Z395,Z1277,(R Z2220 u123 123),(R u63 Z3268 63)⟩,⟨(R Z612 u80 80),Z1455,Z2365,Z3688⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),Z2647,Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1181 u95 95),Z2063,Z2995⟩,⟨(R u65 Z437 65),Z1341,Z2253,Z3337⟩,⟨Z650,Z1510,(R u63 Z2390 63),Z3756⟩,⟨Z960,(R (R Z1899 u97 97) u117 117),(R Z2696 u114 114),Z3945⟩⟩,⟨⟨⟨Z282,Z4164,Z282,Z282⟩,Z1216,(R Z2115 u97 97),(R Z3092 u59 59)⟩,⟨Z512,Z1394,Z2273,Z3524⟩,⟨Z690,(R u98 Z1736 98),(R u16 Z2450 16),Z3854⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R u127 Z2849 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2011,(R Z2911 u128 128)⟩,⟨Z333,Z1247,(R Z2191 u59 59),(R Z3201 u61 61)⟩,⟨(R Z564 u79 79),Z1432,Z2333,Z3620⟩,⟨(R u16 (R u15 Z783 15) 16),Z1792,(R (R Z2619 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R (R Z1153 u31 31) u55 55),Z2044,(R Z2962 u123 123)⟩,⟨Z402,(R Z1285 u81 81),Z2224,(R u63 Z3272 63)⟩,⟨(R Z616 u80 80),(R (R Z1471 u31 31) u61 61),Z2370,Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),(R Z2673 u50 50),Z3925⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1190,Z2077,Z3004⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u59 59),Z2257,Z3445⟩,⟨Z654,Z1526,(R u63 (R u15 Z2398 15) 63),Z3765⟩,⟨(R Z964 u81 81),Z1905,Z2767,Z3952⟩⟩,⟨⟨Z293,Z1223,(R u34 Z2125 34),Z3111⟩,⟨(R u15 Z524 15),Z1401,(R Z2299 u61 61),Z3542⟩,⟨(R (R Z718 u80 80) u94 94),Z1751,Z2466,Z3866⟩,⟨(R u82 Z1011 82),Z1971,Z2859,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4074 u53 53) u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),Z2019,Z2932⟩,⟨(R Z348 u79 79),(R Z1260 u17 17),Z2198,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z595,Z1438,Z2356,Z3639⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z1798 u97 97),Z2624,Z3908⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4122,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1159,Z2051,Z2968⟩,⟨Z406,(R u18 Z1303 18),Z2230,Z3318⟩,⟨(R u15 Z622 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2376,Z3722⟩,⟨Z934,Z1852,Z2681,Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1202,Z2093,(R Z3013 u114 114)⟩,⟨(R u65 Z452 65),Z1375,Z2262,Z3465⟩,⟨(R Z666 u79 79),(R Z1628 u31 31),(R u127 Z2411 127),Z3789⟩,⟨Z970,(R u98 Z1932 98),Z2795,Z3958⟩⟩,⟨⟨Z300,Z1227,(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z531 15),Z1407,Z2307,Z3572⟩,⟨(R Z722 u94 94),(R Z1768 u33 33),(R (R Z2484 u80 80) u128 128),Z3875⟩,⟨Z1025,(R Z1984 u55 55),(R Z2884 u55 55),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),Z2028,(R (R Z2938 u59 59) u61 61)⟩,⟨Z353,Z1268,Z2209,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z605,Z1442,Z2361,Z3661⟩,⟨(R u16 Z792 16),(R u34 Z1810 34),(R Z2642 u123 123),Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4128 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2055,Z2978⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2235,Z3327⟩,⟨(R u15 Z632 15),Z1503,Z2380,Z3737⟩,⟨Z949,Z1880,Z2691,Z3937⟩⟩,⟨⟨⟨Z275,(R (R Z4160 u53 53) u117 117),Z275,Z275⟩,Z1212,Z2106,Z3071⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),Z2268,Z3493⟩,⟨Z671,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R u127 Z2422 127),Z3830⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R Z2804 u114 114) u117 117),Z4024⟩⟩,⟨⟨(R u15 Z314 15),Z1231,(R u98 Z2158 98),(R Z3123 u128 128)⟩,⟨Z547,Z1423,Z2320,Z3578⟩,⟨(R u16 (R u15 Z729 15) 16),Z1778,Z2488,Z3883⟩,⟨Z1051,Z1997,Z2897,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
