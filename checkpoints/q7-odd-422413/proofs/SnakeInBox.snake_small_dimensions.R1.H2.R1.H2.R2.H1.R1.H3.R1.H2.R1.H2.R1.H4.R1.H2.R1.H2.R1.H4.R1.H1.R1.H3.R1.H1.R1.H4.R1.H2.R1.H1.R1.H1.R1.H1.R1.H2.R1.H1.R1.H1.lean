import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 85772107743256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 126458200129735) (lf 132507057660081)) (node (node (lf 17043571204107) (lf 1335374) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510375) (lf 53331750395921) (lf 16980476124)) (node (node (lf 30238650327059) (lf 126456722931776) (lf 30238650327059) (lf 30238650327059)) (lf 8929061901273685835922) (lf 14832787611) (lf 3309875)) (node (node (lf 53328528793629) (lf 133057014022256) (lf 53328528793629) (lf 53328528793629)) (lf 1414162721943142426) (lf 1908841) (lf 3506535))) (node (node (node (lf 4764917767) (lf 133051108442136) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 13490512009) (lf 134706483585203)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 16309182611) (lf 3350935)) (node (node (lf 84122774184073) (lf 14362001486) (lf 84122774184073) (lf 84122774184073)) (lf 1098979476296319124) (lf 14832803997) (lf 3277117)) (node (lf 106113677893785) (lf 68723570860061) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 6241755211) (lf 9298276040563618513076)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 16443449557) (lf 3244315)) (node (node (lf 10404224881745549475850) (lf 133055269191766) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 31339772813337) (lf 53332287299617) (lf 3342663)) (node (lf 10773348927599370633250) (lf 11806492703664571285536) (lf 68726792478797) (lf 3187075))) (node (node (node (lf 10403045515) (lf 1875998) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 44535523139655) (lf 16712016057)) (node (node (lf 14161436819) (lf 117660227125306) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 1777753) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 16108003440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614280857) (lf 860261) (lf 3490135)) (node (lf 56628540203047) (lf 1876169) (lf 132507057627309) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 95667712540696) (lf 1204363) (lf 1204363)) (lf 3825541129) (lf 1646665) (lf 132506722107568)) (node (node (lf 43433863553039) (lf 1335392) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 132505178579089) (lf 8658067553)) (node (node (lf 47830836371463) (lf 16644571200) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 14765670554) (lf 3473719)) (node (node (lf 35736342749201) (lf 138554706460786) (lf 35736342749201) (lf 35736342749201)) (lf 12550815898) (lf 13282160193960214593576) (lf 3309929))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 14564270217) (lf 1099011914909499570)) (node (node (lf 88520417992845) (lf 11677491246) (lf 88520417992845) (lf 88520417992845)) (lf 62126769446953) (lf 6241820755) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 15435874382) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772698647) (lf 139103053717661) (lf 3473729)) (node (lf 105563922071704) (lf 68723839311917) (lf 130307900334251) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 138548935098396) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695816810658) (lf 5436448781) (lf 2040023)) (node (node (lf 5570224147) (lf 12214599734) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 16443416725) (lf 3359007)) (node (node (lf 10537361547) (lf 1876064) (lf 10537361547) (lf 10537361547)) (lf 35737953542169) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 1417385) (lf 12953518256) (lf 62129722466349) (lf 3416479))) (node (node (node (lf 13624369291) (lf 16241279006) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 12322848423588720623686) (lf 68727329366109)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3244331)) (node (node (lf 18144022454295) (lf 2031845) (lf 18144022454295) (lf 18144022454295)) (lf 136901614182553) (lf 1908965) (lf 3342685)) (node (lf 100617059377319) (lf 1630279) (lf 9298226494919463764140) (lf 9664225296)))) (node (node (node (node (lf 1105927) (lf 10201186328) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 5973352521) (lf 63228563054643)) (node (node (lf 25840603750407) (lf 15704342563) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 63227757764691) (lf 8657838145)) (node (node (lf 118207768879251) (lf 786499) (lf 118207768879251) (lf 118207768879251)) (lf 4094074901) (lf 1810525) (lf 3211577)) (node (lf 53328528777241) (lf 35738222026805) (lf 136905372803273) (lf 3457387))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 12175202411205714526218) (lf 13724904574675183108148)) (node (node (lf 114910844559501) (lf 11677769774) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783085) (lf 5973385237) (lf 3178765)) (node (node (lf 7969822190145161560200) (lf 2031694) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501730326) (lf 6510338127) (lf 3178821)) (node (lf 352291) (lf 95509714830349899516968988) (lf 129758144512170) (lf 3539315))) (node (node (node (lf 2885804043) (lf 12214255646) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 15906480331) (lf 1990839)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 47834326425623) (lf 3490079)) (node (node (lf 1286173) (lf 16241279072) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3539279)) (node (lf 1876141) (lf 581699) (lf 110016824881924623227781164) (lf 3441023))) (node (node (node (lf 9887797121271134789642) (lf 11678277678) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189349415) (lf 12322848423038629232654) (lf 14020102025498824900700)) (node (node (lf 954848893111279762) (lf 16644522042) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617462112403) (lf 119311441764505) (lf 3408175)) (node (node (lf 10551960966121102983190) (lf 131956831289446) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1531963) (lf 57731273482311) (lf 3490145)) (node (lf 127005875364007) (lf 56630687948871) (lf 62129722695729) (lf 9664503824)))) (node (node (node (node (lf 1543626759) (lf 15369175064) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 7047028745) (lf 1666395090623021106)) (node (node (lf 81605370723237347941498886) (lf 16241279011) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622121) (lf 12470512450370236071954) (lf 3227907)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 53332555702301) (lf 3359035)) (node (lf 53328528744465) (lf 33539064504349) (lf 9150634525732254580904) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 10469769244) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361732267) (lf 15772246155) (lf 139104933028053)) (node (node (lf 7674638256168252850316) (lf 133052584837166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 14832804051) (lf 3490065)) (node (node (lf 32437673631771) (lf 15369683030) (lf 32437673631771) (lf 32437673631771)) (lf 12282388647) (lf 6375989279) (lf 3293509)) (node (lf 1400995) (lf 35738221944865) (lf 1941613) (lf 3309941))) (node (node (node (lf 5033517067) (lf 639006) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 15906611405) (lf 1117025763931635894)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3227941)) (node (node (lf 121506840682651) (lf 15436914790) (lf 121506840682651) (lf 121506840682651)) (lf 101717107875993) (lf 1089997568963535010) (lf 3359063)) (node (lf 30239724216359) (lf 630857) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 112711552966797) (lf 12483584058) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417126) (lf 62128917192783) (lf 139104664527069)) (node (node (lf 17044108140551) (lf 117660629778496) (lf 17044108140551) (lf 17044108140551)) (lf 133603213631667) (lf 136903762026649) (lf 3522863)) (node (node (lf 1318945) (lf 131957099724906) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 1612345848116068390) (lf 3309923)) (node (lf 8486322024707295297670) (lf 98530627489893313900199942) (lf 13577380161132188794928) (lf 131951059927056))))) (node (node (node (node (node (lf 1138823) (lf 10200793112) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 117661167575174) (lf 132506990739664)) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 62128917192777) (lf 139104597410012)) (node (node (lf 47830836371475) (lf 128655746220096) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 14832722075) (lf 3359031)) (node (node (lf 18144022437905) (lf 16644964464) (lf 18144022437905) (lf 18144022437905)) (lf 102816351084699) (lf 62129454243913) (lf 3178857))) (node (node (node (lf 4765048839) (lf 16644243480) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 14564335817) (lf 16309313715)) (node (node (lf 82209907429036952849072140) (lf 16912769148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605713) (lf 1089988771796639890) (lf 3449251)) (node (node (lf 101715094462613) (lf 786510) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 16980353229) (lf 3309885)) (node (lf 106113677893777) (lf 35738221977629) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 7315497035) (lf 9150688575524852891828)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 14564368533) (lf 3277083)) (node (node (lf 102814874558611) (lf 16644751446) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 1384611) (lf 11806492703664302850080) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 11476787339) (lf 15435874334) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 44535523139599) (lf 136905641238745)) (node (node (lf 7748434236364146507923) (lf 12483035194) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 53332287348821) (lf 3211559)) (node (node (lf 990879889489084564) (lf 16241279077) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115288604825) (lf 893029) (lf 3539287)) (node (lf 56628003266567) (lf 1745101) (lf 9298240007368016167116) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 5436416071) (lf 1085497268139327664)) (node (node (lf 25840603750411) (lf 1876003) (lf 25840603750411) (lf 25840603750411)) (lf 96768768688270) (lf 132505178546321) (lf 8658067521)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 14765605018) (lf 3506487)) (node (node (lf 53328528793617) (lf 16913465468) (lf 53328528793617) (lf 53328528793617)) (lf 12550750362) (lf 136905372803303) (lf 3342697))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 8560262142083443769480) (lf 2007157)) (node (node (lf 97316511015053) (lf 11677581358) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446929) (lf 7852433491) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 15704342606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 139103053652125) (lf 3506497)) (node (lf 105563922071696) (lf 68723839311901) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 1006739467) (lf 286750) (lf 1006739467) (lf 1006739467)) (lf 8633859947400709554314) (lf 7315628109) (lf 2039991)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 1761367) (lf 3408159)) (node (node (lf 12550643867) (lf 15435874400) (lf 12550643867) (lf 12550643867)) (lf 11511025036863824265240) (lf 106390194929471083827036192) (lf 3408207)) (node (lf 1482921) (lf 12953518240) (lf 68726792233005) (lf 3359103))) (node (node (node (lf 13624500363) (lf 2031646) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 100948774286038799349235726) (lf 68727329366077)) (node (node (lf 117108257235091) (lf 128655343566906) (lf 117108257235091) (lf 117108257235091)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3309867)) (node (node (lf 18144022454287) (lf 16912449637) (lf 18144022454287) (lf 18144022454287)) (lf 7084382990303170461848) (lf 1941733) (lf 3318163)) (node (lf 96218610196615) (lf 47834058006599) (lf 9298240007367613317292) (lf 9664315408)))) (node (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 7047094345) (lf 1666395641519816786)) (node (node (lf 43432789794823) (lf 15704809578) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622125) (lf 63227623530515) (lf 3162371)) (node (node (lf 100615582834823) (lf 1876035) (lf 100615582834823) (lf 100615582834823)) (lf 7852236853) (lf 68725987057749) (lf 3277113)) (node (lf 35736342732817) (lf 35738222026797) (lf 136905372803241) (lf 3506539))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 12175328511995280900106) (lf 13724936101521842143284)) (node (node (lf 6493974569610265067656) (lf 15369355310) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 7852499029) (lf 3244303)) (node (node (lf 1269787) (lf 16912449614) (lf 1269787) (lf 1269787)) (lf 1396146124410372118) (lf 6510338079) (lf 3195205)) (node (lf 417827) (lf 1581121) (lf 129758144315562) (lf 3178869))) (node (node (node (lf 5033287691) (lf 12482723870) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 14832771277) (lf 1892567)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 12617996333166656897094) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 2031712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 1876149) (lf 614467) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 86321394720907) (lf 12214255651) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 1712209) (lf 14020102025498824900668)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 102816485367955) (lf 136903762043081) (lf 3440943)) (node (node (lf 10551960966121102983182) (lf 133056342933606) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 33539064487979) (lf 57731273482279) (lf 3514795)) (node (lf 127005338427527) (lf 47834057990151) (lf 62129722499121) (lf 15369109520)))) (node (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 14027399367) (lf 16443662563)) (node (node (lf 96216999387275) (lf 16241680498) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688745) (lf 118211795902611) (lf 3260675)) (node (node (lf 31338296188951) (lf 16241279043) (lf 31338296188951) (lf 31338296188951)) (lf 12416622741) (lf 68725987057693) (lf 3391803)) (node (lf 53330676293657) (lf 68723570860085) (lf 1925227) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 10469810204) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 128656552321162) (lf 139104933028021)) (node (node (lf 7674638256168252850312) (lf 16644423726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 16443416787) (lf 3277077)) (node (node (lf 32437673615379) (lf 126458199326806) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 53332555800657) (lf 3342661)) (node (lf 1466531) (lf 35737953509409) (lf 68727060930667) (lf 3342709))) (node (node (node (lf 9597722763) (lf 14362001438) (lf 9597722763) (lf 9597722763)) (lf 3288702989) (lf 14832738445) (lf 16712114409)) (node (node (lf 14161207443) (lf 105565599039546) (lf 14161207443) (lf 14161207443)) (lf 63225610018867) (lf 14564384979) (lf 3260709)) (node (node (lf 86322065875085) (lf 15704342629) (lf 86322065875085) (lf 86322065875085)) (lf 136901614297241) (lf 1089999767986790562) (lf 3408215)) (node (lf 56628003282983) (lf 11953940565911115726914) (lf 139104127639725) (lf 85771570872336))) (node (node (node (lf 918820095555379338) (lf 12885426211) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899417102) (lf 53331750412305) (lf 139104597410012)) (node (node (lf 30238650343447) (lf 12885688384) (lf 30238650343447) (lf 30238650343447)) (lf 133603213598867) (lf 136903761928345) (lf 3178801)) (node (node (lf 18144022470681) (lf 133056611369066) (lf 18144022470681) (lf 18144022470681)) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3342691)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 13577380161131920359472) (lf 133050571571216))))) (node (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 126457260597382) (lf 132506990739632)) (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 53331750363153) (lf 25636634718)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 3825639475) (lf 14765670602) (lf 3408183)) (node (node (lf 35736342749209) (lf 138554572243056) (lf 35736342749209) (lf 35736342749209)) (lf 102816283967642) (lf 62129454243881) (lf 3211625))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 15638077641) (lf 16309182643)) (node (node (lf 82209907429036952849072136) (lf 100067235512366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 1744981) (lf 3482023)) (node (node (lf 119307280490633) (lf 827470) (lf 119307280490633) (lf 119307280490633)) (lf 31339772796967) (lf 14832738461) (lf 3350935)) (node (lf 106113677861009) (lf 68723839311925) (lf 1630362445917274154) (lf 3506545))) (node (node (node (lf 110512261177481) (lf 133051376877596) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022219) (lf 6241787981) (lf 2040051)) (node (node (lf 1812127763) (lf 12214452278) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 16443482325) (lf 3293467)) (node (node (lf 10537361555) (lf 138552827412566) (lf 10537361555) (lf 10537361555)) (lf 35737953558553) (lf 106389051217826615441096736) (lf 3244363)) (node (lf 1417379) (lf 106115288670369) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 13624270987) (lf 15704342558) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 44535523106831) (lf 1121530463204868280)) (node (node (lf 46732801187861) (lf 12483076154) (lf 46732801187861) (lf 46732801187861)) (lf 63225610002451) (lf 53332287348809) (lf 3309863)) (node (node (lf 990879889489084556) (lf 16242221170) (lf 990879889489084556) (lf 990879889489084556)) (lf 136902151184553) (lf 958565) (lf 3211609)) (node (lf 56628540137479) (lf 1876181) (lf 9298240007368016167084) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 7046766601) (lf 5973286983) (lf 1990771)) (node (node (lf 43432789794827) (lf 15435874339) (lf 43432789794827) (lf 43432789794827)) (lf 96768768655502) (lf 114912656949392) (lf 8657969249)) (node (node (lf 47832446984199) (lf 639043) (lf 47832446984199) (lf 47832446984199)) (lf 3825639445) (lf 120960373571738) (lf 3522871)) (node (lf 53330676293663) (lf 102816283967642) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 1663051) (lf 68727329415253)) (node (node (lf 114909770817679) (lf 117659421818926) (lf 114909770817679) (lf 114909770817679)) (lf 91882494582086001678942224) (lf 6241853525) (lf 3178761)) (node (node (lf 7969822186296669536392) (lf 16107044942) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501828646) (lf 1135028616360984732) (lf 3522881)) (node (lf 864779649611399312) (lf 68723570745373) (lf 129207851638955) (lf 3473779))) (node (node (node (lf 1812045835) (lf 1335326) (lf 1812045835) (lf 1812045835)) (lf 8633913990596238000266) (lf 14027432139) (lf 1990887)) (node (node (lf 5570256915) (lf 15369420854) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 48934106587207) (lf 3440927)) (node (node (lf 12550627475) (lf 15704342624) (lf 12550627475) (lf 12550627475)) (lf 11511056563710483300376) (lf 1859683) (lf 3457359)) (node (lf 1876137) (lf 12953452704) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 16912449566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1062946280693907596) (lf 12322848423588720623630) (lf 68727329235005)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 92487031319405306755432466) (lf 12691760790363645214744) (lf 3326251)) (node (node (lf 18144022421519) (lf 16913309820) (lf 18144022421519) (lf 18144022421519)) (lf 9150449853405433594024) (lf 2007269) (lf 3375457)) (node (lf 127005338443943) (lf 56630151028807) (lf 1974385) (lf 117657408552976)))) (node (node (node (node (lf 1543577607) (lf 10201333784) (lf 1543577607) (lf 1543577607)) (lf 12416589993) (lf 7047159881) (lf 1666395641519816754)) (node (node (lf 43433863536647) (lf 16107044899) (lf 43433863536647) (lf 43433863536647)) (lf 26941189365777) (lf 63227757748243) (lf 3187075)) (node (node (lf 118207768879239) (lf 15435874371) (lf 118207768879239) (lf 118207768879239)) (lf 12416622771) (lf 53332555767837) (lf 3309881)) (node (lf 53328528777233) (lf 35738222026781) (lf 132506789159081) (lf 3539307))) (node (node (node (lf 13356032135) (lf 10469621788) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 15772262603) (lf 139104933028083)) (node (node (lf 7674566190327676371080) (lf 126455514972206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849709) (lf 7852433429) (lf 3375377)) (node (node (lf 17044376608787) (lf 14362083414) (lf 17044376608787) (lf 17044376608787)) (lf 101717107957927) (lf 6376054863) (lf 3227973)) (node (lf 811043) (lf 35738222010417) (lf 1062978719843958954) (lf 3195253))) (node (node (node (lf 2885902347) (lf 12885426206) (lf 2885902347) (lf 2885902347)) (lf 3020251149) (lf 15906513101) (lf 1892535)) (node (node (lf 14161191059) (lf 133053121708086) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 12617996333166656897046) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 16912449632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288719513) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 1026919682631073954) (lf 680003) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 12215148598) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 53331750412365) (lf 14020102025498824769596)) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (lf 133603213615283) (lf 119311441666201) (lf 3457327)) (node (node (lf 10551960966121102950414) (lf 16644882534) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 33539064487963) (lf 1612345848116297798) (lf 3539297)) (node (lf 8486322024707362447522) (lf 56630151012359) (lf 13577380161132188991568) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 128653061865496) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 14564270279) (lf 16443662547)) (node (node (lf 96216999387271) (lf 2031651) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 16309215443) (lf 3293443)) (node (node (lf 84628054252200188107210772) (lf 2031683) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443187381) (lf 12839492372788570325020) (lf 3506491)) (node (lf 53330676293649) (lf 33539064438813) (lf 59930565173323) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 15369207836) (lf 92919001325703) (lf 92919001325703)) (lf 129205167038635) (lf 1679437) (lf 139104664330421)) (node (node (lf 7674638256168252833928) (lf 138550143057966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 14295916693) (lf 3211543)) (node (node (lf 32437673615371) (lf 128657222615126) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 53332555800609) (lf 3162439)) (node (lf 1859747) (lf 11806492703664571351088) (lf 62129722712141) (lf 3252619))) (node (node (node (lf 11476770955) (lf 786462) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 15906480269) (lf 16712114393)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 14430134423) (lf 3309861)) (node (node (lf 121506840682637) (lf 15705350250) (lf 121506840682637) (lf 121506840682637)) (lf 106115288703129) (lf 1876069) (lf 3424599)) (node (lf 56628540153895) (lf 1679561) (lf 139104396091597) (lf 9663922192))) (node (node (node (lf 918828892453707914) (lf 12886237248) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 62127843434513) (lf 16980541676)) (node (node (lf 47830836387863) (lf 12885729344) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273753084066) (lf 1117012018962530504) (lf 3211569)) (node (node (lf 18144022470673) (lf 16644915306) (lf 18144022470673) (lf 18144022470673)) (lf 1414163272303001626) (lf 15503777959) (lf 3424615)) (node (lf 3288670247) (lf 118210990497927) (lf 132507057856721) (lf 16644177936))))) (node (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 126458200121478) (lf 132506990543024)) (node (node (lf 43432789811215) (lf 786467) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688294) (lf 62128917192721) (lf 8658067569)) (node (node (lf 30238650327047) (lf 133053792796736) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 120960373571738) (lf 3424567)) (node (node (lf 53328528793625) (lf 16644980850) (lf 53328528793625) (lf 53328528793625)) (lf 12550815914) (lf 13282128667113555558440) (lf 3260777))) (node (node (node (lf 10134560903) (lf 10469228572) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 15638143177) (lf 133605898215603)) (node (node (lf 79724190736521) (lf 105564793733166) (lf 79724190736521) (lf 79724190736521)) (lf 35737416572945) (lf 5973385299) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 1876046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772796951) (lf 16980353181) (lf 3375425)) (node (lf 88521156264080) (lf 35738221912093) (lf 1630361895557480490) (lf 3539313))) (node (node (node (lf 756688309946753158) (lf 16644276252) (lf 756688309946753158) (lf 756688309946753158)) (lf 6862972516324592599178) (lf 7315529805) (lf 2040039)) (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 14832803989) (lf 3490077)) (node (node (lf 102814874558603) (lf 827488) (lf 102814874558603) (lf 102814874558603)) (lf 31339772715033) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 1482915) (lf 106115221553312) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 11476885643) (lf 16107044894) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 43435743043599) (lf 2072701)) (node (node (lf 10182981059645284720658) (lf 15369453626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225878437907) (lf 53332287348761) (lf 3162411)) (node (node (lf 990879889489035404) (lf 2031717) (lf 990879889489035404) (lf 990879889489035404)) (lf 136902151184537) (lf 1876195) (lf 3244381)) (node (lf 88859811084653856798556166) (lf 125358554317000) (lf 8855504637150434525356) (lf 105562780467216)))) (node (node (node (node (lf 89070240874630) (lf 105563317338136) (lf 89070240874630) (lf 89070240874630)) (lf 11879653543) (lf 7047028807) (lf 64329148555315)) (node (node (lf 43433863536651) (lf 15436374118) (lf 43433863536651) (lf 43433863536651)) (lf 96218677297294) (lf 1728595) (lf 8657969217)) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 14094516378) (lf 3178809)) (node (lf 18143888220177) (lf 102816283967642) (lf 132506789404841) (lf 3441003))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 58829174300683) (lf 68727329415221)) (node (node (lf 97316510998665) (lf 11677728814) (lf 97316510998665) (lf 97316510998665)) (lf 91882494649641645356941328) (lf 7852466261) (lf 3326217)) (node (node (lf 7969822190145161576584) (lf 16241279054) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146674501828630) (lf 6510338135) (lf 3547567)) (node (lf 319523) (lf 95509714816837451367415836) (lf 129758144512202) (lf 3506547))) (node (node (node (lf 1812062219) (lf 11677319198) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 14832738507) (lf 1990871)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 48934106488855) (lf 3473695)) (node (node (lf 12550627467) (lf 16107044960) (lf 12550627467) (lf 12550627467)) (lf 106115288719541) (lf 63229100089443) (lf 3490127)) (node (lf 1482925) (lf 106115221553312) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 9887797121270329483274) (lf 11677319203) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1433647) (lf 12322848423588720590862) (lf 68726792364093)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 102816619602099) (lf 136903762043093) (lf 3359023)) (node (node (lf 17044242358287) (lf 128658296356966) (lf 17044242358287) (lf 17044242358287)) (lf 9150418326558640242840) (lf 1892455) (lf 3408225)) (node (lf 100617059360903) (lf 43435608825863) (lf 62129722695761) (lf 9664462864)))) (node (node (node (node (lf 4764803079) (lf 10201374744) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 5973286921) (lf 1666395641519685682)) (node (node (lf 43433863667727) (lf 16107462768) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688749) (lf 12470386349580669698066) (lf 3195139)) (node (node (lf 963870385950048390) (lf 15704342595) (lf 963870385950048390) (lf 963870385950048390)) (lf 12148170901) (lf 68725987057741) (lf 3326265)) (node (lf 53330676293661) (lf 68723839311931) (lf 9150666052579048063176) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 13758980235) (lf 139104664576181)) (node (node (lf 7674638247921714299016) (lf 131953073193006) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 14564368595) (lf 3457297)) (node (node (lf 17044376608779) (lf 14362124374) (lf 17044376608779) (lf 17044376608779)) (lf 12416639155) (lf 6376054815) (lf 3260741)) (node (lf 1368227) (lf 35738222010401) (lf 129207784521898) (lf 3277173))) (node (node (node (lf 5033385995) (lf 548894) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 14027432077) (lf 1761463)) (node (node (lf 10403111059) (lf 16644489270) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 12617996333166656798742) (lf 3195173)) (node (node (lf 85837127663781805736230924) (lf 15435874405) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136902151184567) (lf 1053968771944571042) (lf 3342675)) (node (lf 1368103) (lf 811075) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 12482723875) (lf 112710479126669) (lf 112710479126669)) (lf 25841409253391) (lf 53331750412361) (lf 14020102025498287898684)) (node (node (lf 30238247673875) (lf 12885540928) (lf 30238247673875) (lf 30238247673875)) (lf 102816619585683) (lf 136903762043033) (lf 3506479)) (node (node (lf 10551960965571011592206) (lf 138553901154406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 33539064422427) (lf 1612345848116297766) (lf 3162467)) (node (lf 8486322021408760414342) (lf 56630687883271) (lf 13577380161132188991536) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 15638012103) (lf 16443662515)) (node (node (lf 79174434898054) (lf 2031779) (lf 79174434898054) (lf 79174434898054)) (lf 62126769446959) (lf 14430134419) (lf 3326211)) (node (node (lf 84628054252200188107210760) (lf 16912449603) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443154581) (lf 16980353237) (lf 3522875)) (node (lf 88521223381137) (lf 68723570860077) (lf 58830516477995) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 126454307012636) (lf 110511187370119) (lf 110511187370119)) (lf 102816082649227) (lf 5436448843) (lf 9298276040563618513108)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 14832836821) (lf 3490073)) (node (node (lf 10404098780955983101962) (lf 131955757547606) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 35737953558581) (lf 53332555735073) (lf 3211591)) (node (lf 434221) (lf 11806492703664571351072) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 13624254603) (lf 827422) (lf 13624254603) (lf 13624254603)) (lf 4094009357) (lf 8707854109071898132620) (lf 16712114361)) (node (node (lf 14161240211) (lf 12482887738) (lf 14161240211) (lf 14161240211)) (lf 63225475784723) (lf 972895731106496662) (lf 3326245)) (node (node (lf 720662262378037388) (lf 16107044965) (lf 720662262378037388) (lf 720662262378037388)) (lf 136902151184565) (lf 827491) (lf 3473751)) (node (lf 30239724199943) (lf 1745097) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 1171471) (lf 639011) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 62128917192781) (lf 16980541660)) (node (node (lf 47832447000599) (lf 15369502784) (lf 47832447000599) (lf 47832447000599)) (lf 8929043885775664726162) (lf 977398781112287384) (lf 3244337)) (node (node (lf 35736342749213) (lf 138554169589866) (lf 35736342749213) (lf 35736342749213)) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3457383)) (node (lf 3825541159) (lf 127007083520135) (lf 132507057856689) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229a2e7c5630b9d 0x1f9a4c6c2a10556 0x26364c687e1053e 0x263e23c853108d1) (w 0x9ea4c8c42307cd 0x1f343644993810a 0x1bca4cac7270d93 0x1f3439349978f7e)) (q (w 0x1cb6354872c9333 0x1bba4cdc4f507cd 0x14cc2a546ef8f9a 0x1b243b6499d831a) (w 0x1a124d0c175133f 0x1f2a355c6ab0f96 0x268e342876d0f9a 0x1f3438c49a58a96))) (q (q (w 0x25c424387f48e33 0x219c24387dc934f 0x1dfe352877e9353 0x11344c849ab8af6) (w 0x1f2c3e6879e935b 0x26c635486d2935f 0xa3a35cc7730d71 0x78413c49b38482)) (q (w 0x26de10f838a936b 0xe1a4dcc6ef0f3d 0xa7c1e149bb85f2 0x26fe3ea8684937b) (w 0x1b4c34286a90fad 0x1bd43d186ce8da7 0x270e1ca88429383 0x2716427824110a5)))) (q (q (q (w 0x1fba4e3c22904f5 0x3a4e4c18d0312 0xef217dc1bb05f6 0x106c20249cb872e) (w 0xa2c03285b2939b 0x27464e08172939f 0x274e0c380fb02e9 0x1c9a4eac2650cf9)) (q (w 0xe5c1df837b0e32 0x180a4ebc689031a 0x174c2d749d98ba6 0x27761ae81d493b7) (w 0x277e3e387c90edd 0x49a4f0c885001d 0x1dcc3b849e386b2 0x1d324f3c72b13cb))) (q (q (w 0xde419949e98f46 0x27b616583ce93d7 0x27be42e869110a9 0x27c640786911029) (w 0x1bdc3a7c7730e9d 0x27d6351870693e7 0x3a4fbc99f0a91 0x1c6a4fcc1450292)) (q (w 0x27ee365871b8f92 0x27f646d869111c5 0x27e24ffc68b12a9 0x3a4fcc14b10f2) (w 0x2224007487d90fa 0x21e643c800e9113 0x1b7c1ed86a10e75 0x1f463e886849403))))) (q (q (q (q (w 0x280e34082690799 0x266a4eec36313b9 0x1a9437a499b89e2 0x281e394827d140b) (w 0x282629885351269 0x282442c85371241 0x1c0e3e687029413 0x1a9c3854a0b8e4e)) (q (w 0x283e3688331141b 0x28462b5856d0cf5 0x1b343aec7bf0eb9 0x1d6250ac4d71427) (w 0x27d436647598f9a 0x17ec35487a6942f 0x286e06b81169433 0x1f4a43ac875001d))) (q (q (w 0x1bd634286f50f46 0x1aa437c4a1d84fa 0xf32510c27d143f 0x148c1f34a238562) (w 0x289e3ac876c944b 0x1f243e34a2989ae 0x28b61b381309457 0x1b5a368c6a70da1)) (q (w 0x1c460e087110f86 0x1a9e35387710a91 0x221649c888503a9 0xe1a517c73107b5) (w 0x19f2518c1b90376 0x2774519c56b0ada 0x228c0ea49dd9462 0xd8c4ee88a392da)))) (q (q (q (w 0x1a8436f496d86ba 0xc3439d86a18382 0x904143430d87b6 0x28c615f83c88dbf) (w 0x1d2251aca070781 0x1b3a3a4c76d0f9a 0x162c49d47cd93d2 0x1a244a94a37927e)) (q (w 0x28ee34689529473 0x28f6484869112a5 0xf324cbc9970e0d 0x28540ba4a3f858a) (w 0x22ac29c884e9483 0xf044cc87ca9487 0x26661d587cb8d0a 0x2916422839511dd))) (q (q (w 0xd2e4b387110695 0x3a438c871001d 0x153c43248819102 0x2532524c869148f) (w 0x8fc1454a4b8a9e 0x9f44e08174949b 0x27364e68608949f 0x181c30284250b31)) (q (w 0x7a415b828c94a3 0x218c09c883e94a7 0x1dcc3ea4a5591d2 0x295e36981748fab) (w 0xe1a51dca3b1305 0x109c3044a5985de 0x1a943d04a5b8846 0x7240e7836e8d4b)))))) (q (q (q (q (q (w 0x217429c89228f43 0x1eae3df87aa94bb 0x2ca52fc14b034d 0x181202ec05d00c6) (w 0x11542f44a618b72 0x73410d86090c0a 0x14cc298885894c7 0x8541684a5d94ba)) (q (w 0x299e16b838694cb 0x17a2534c21b0855 0xc541c445e98ad6 0x29b610a888494d7) (w 0x29be13f89970659 0x1a4a538c99704fd 0x436a8a738f82 0x88c1158a758382))) (q (q (w 0x29e63e487a894ef 0x12253dc22904fd 0x194c4a14a7d8852 0x192449d4a7f92ea) (w 0x250253fca7f0c8e 0x2a0e3228a818c92 0x2a0c4c3864f1285 0x1a543498000950b)) (q (w 0x1a56131824c8d27 0xa32543c7c90de1 0xa3a34ac28f0d2a 0x1a5634a81b70372) (w 0x7d2544c3451045 0x8a445d41f5836e 0x1aa438f4a8b91e2 0x248432489308d53)))) (q (q (q (w 0x2a360f0857a8e3f 0x2a3e0de85670ab1 0x2a4603380690b6d 0x181430384250919) (w 0x18c03285b69527 0x2a5e2e985b0952b 0xa2a54cc62b0cf5 0x18ac33f4a9b8482)) (q (w 0x2a7e2e9867a953b 0x2a863258649118d 0x1562551c2e30c31 0x2892552c6470c8a) (w 0x2a9e2828a258a3e 0x2a623d4ca870f51 0x142254cc6130b72 0x1e8c3c84aa9829a))) (q (q (w 0x994134828a8f23 0xb8c1be4aab8d02 0x2abe3e4878c955b 0x12ec2514ab18e0a) (w 0x2ad61a983c89567 0x2a1255bc6010bcd 0x1a0255cca7f0a9e 0x1aa41bd4abb8b72)) (q (w 0x2afe2c68602957b 0x15fa4dcc9b904f5 0x2a1c3c64ac183ae 0x1a8c383832c8f1b) (w 0x1c1e2dc86028d47 0x1a02543c2910c11 0x1f043a14ac3898a 0x2b1614885f88e87))))) (q (q (q (q (w 0xa7c45b829d0ff1 0x16ec33b4ac784de 0x2b2e24e850e9593 0x1df2566c5bb0bf1) (w 0x12fc1f3477d8f7e 0xb560e782d48f7f 0x10ea567c4510875 0x265c13c4ad180d2)) (q (w 0x2b4e2db8902932f 0x2b56480854f1205 0x17e254cca990b41 0x281413d49b99372) (w 0x1be650c86f895af 0xf3a403c807001d 0x29cc3984a198522 0x29d2398c3db0002))) (q (q (w 0x3a539c2d905c2 0x8541b741c38386 0xe3a56cc3cd0796 0x28040e042f985f2) (w 0x1306260867a9403 0x155a4cbc9970665 0x1141f345578ace 0x1a444854045839a)) (q (w 0x121c2a54adb8d12 0x1e963b987a495bb 0x229456fc0850fc5 0x143c227850895c3) (w 0x14dc07e817095c7 0xdf44fd817295cb 0x151a573c3970312 0x194c2ac4ae99346)))) (q (q (q (w 0x2b4428245598c9e 0x285c0ba4ad18a12 0xeac1df4aeb865e 0x18843214aed8d16) (w 0xde430c46218632 0xb2c3024aef8b4e 0x2bce2dd85a095e3 0x152a57ac58b0c11)) (q (w 0xf2a513c4d7144e 0x16043044af78342 0x2bee18c838695f3 0x200257ec13902e1) (w 0x16ba57fc7d902fa 0x1e943b845d98bb2 0x160c24185f48ee3 0x1e9621c85b68b07))) (q (q (w 0xcba506ca0d0ec1 0x11e42fa4b01942e 0x285650a81709607 0xf3a582c07300d9) (w 0x1f543b04b078592 0x1a123eac4d70d0a 0x146c5744b098f9e 0x1f1c3e487ce9617)) (q (w 0xf6a3e3c6710d0a 0x1f14339473b8e76 0x1d863b987608f93 0x1f5a3e7c10b0fa9) (w 0x1a141c087d58d52 0x1c36397870c961b 0x1cbe342832f0fae 0xf22587c19b15d1))))))) (q (q (q (q (q (q (w 0x1c341994b118596 0x22f434488ae9627 0x2c5e23c85f8962b 0x1a1258cc10b02e1) (w 0x10b42db49af935e 0x1cd639a83da9637 0xf6a58ec6350cf5 0x8042c447398e72)) (q (w 0x5ca58fc5750af6 0x1d363a687a30d9e 0x62c45382cf0fc1 0x53c2874b21831a) (w 0x1f563ea86849647 0xdf2592c10b065d 0xfc44c747d58faa 0x2ca62c58602964f))) (q (q (w 0x155a595c08702e5 0x6dc0fc4557837a 0x18fe2b6863e83f3 0x156a321c56d0c85) (w 0x6ec17f455b837a 0x91e0dc824685ff 0x932124c1b90491 0x6e4125424d8372)) (q (w 0x7de0db81f68497 0x1902180c1bb0601 0x6ec17e46418ada 0x179e2b585e685fb) (w 0x17aa2cbc5690b2d 0x15ac2f145eb8ad6 0x17962b585e48bc7 0x2a922ccc5690b31)))) (q (q (q (w 0x15b43104aa5837a 0x15660de85588c43 0x2672118c1b10461 0xf4c219499d8d22) (w 0x10c61e984308867 0x161a119c1b10465 0x15842c445878ac2 0x18ce2b286328b13)) (q (w 0xbb2318c5650c61 0x6cc17542ed8366 0xba60d982e885d7 0x17322e8c5630ba1) (w 0xf5424c45cd8ac6 0x125e1ea84968933 0x79a117c1b1045d 0xf441fd41e7835e))) (q (q (w 0xfe61e883f887f7 0x15422a9c1b50aa5 0x6d42aa4551836a 0x274e29989d28aab) (w 0x2b7255bc56b156d 0x22741a54add8d1a 0x29de0d88a768697 0x2662513c52f144d)) (q (w 0x1a7400049998d16 0x1a7e34f80008d3b 0x234bc6970001 0x1a6c00046998d32) (w 0x1a6e36a81c08003 0x70236ac6d70381 0x1b6c0e046d78db2 0x70636e81c08db3))))) (q (q (q (q (w 0xf6a36dc73307b5 0x1f5c34243db8e6e 0x1a163e986848dbb 0x1afa35bc7a30d6d) (w 0x1dcc36346bf8ee6 0x1cce3e087768d8f 0x1b8239bc7c10e79 0x1f0437346e18f82)) (q (w 0x1cf63e187b48dcf 0x1b5234bc7c30d2d 0x1f0c36d46d58f86 0x1a663de86988db7) (w 0x1cd236bc7bd0dad 0x1e743c347358f7a 0x63ce80008ee7 0xf6a36cc79d0db1))) (q (q (w 0x1dac36243db8f3a 0x1d563b587548d8b 0x1ce234ec76b0d39 0x1c9435747398ed6) (w 0x1bb639286ec8d5f 0x1a7a38bc7250e2d 0x6dc007469f8e4a 0x71e0e3800e836f)) (q (w 0x3a0dec1bd001d 0x6ec00741b98372 0x7160e2800e8377 0x3a392c84d001d) (w 0x226c007476b911e 0x1e1e44b800e8eef 0x3a3cec82b001d 0x224c00747a3913e)))) (q (q (q (w 0x3e3ef800e8f6b 0x752003c00703a9 0x340ea400b8016 0x7561eb8552801b) (w 0x15522a8c3d70aa1 0x157c0ea455387ae 0x15462af855083ab 0x156a2a9c55f0aa5)) (q (w 0x12ec31045558ace 0x188622a8ab68ab7 0x2c623dec68b1395 0x14dc3e747c18a6e) (w 0x2c00381ba8f87 0x1f4e1ca83be8f9f 0xe223ebc0670495 0x1aac39347df81be))) (q (q (w 0x21364d785f89057 0x1a7a447c69d0e01 0x224e0ba81090206 0x17e244bc3a90d41) (w 0x20ac1e1489b8d4a 0x272e34f8756913f 0x2c006800710e1 0x11f43a6846c90e3)) (q (w 0x894500474d810e 0x2ade19e83c89403 0x142258cc5bb1099 0x1354596c133091e) (w 0x26fc3688170965f 0x2cce39683be9663 0x21c259ac33d0795 0x2cde459835f06ca)))))) (q (q (q (q (q (w 0xf32415c82b077d 0x2b12058c1650162 0x12ec33f4ac58b72 0x2cee13285ea9673) (w 0x1e2259ec02f036d 0x26bc2fa4b3f8e72 0x2d0e31c867e9683 0x142a5a2c1330a11)) (q (w 0x19ea5a3c42d0266 0x10b42824b498c72 0x13642348b4b891e 0x1f444df875d0e9e) (w 0x2d3e09987c0969b 0xe225a8c5d70c09 0xd5457b4b5385ae 0x21c6459887096ab))) (q (q (w 0xf9a5abc0930e61 0x1e6a295c5290a56 0x12fc2604b598d42 0x2d6e0cd83be8983) (w 0x1c1a2e6c7990b99 0xb3c1e647078b02 0x66445387e116bb 0x18525afc1790336)) (q (w 0x106c3014b618aa2 0x1094302441f883e 0xb3c3044b638c0e 0x135c00c847096cb) (w 0x11042344b6787e6 0x6434f4b69888a 0x2dae237846900a6 0x1472174c32705d1)))) (q (q (q (w 0x125a3b3c7350ece 0x2db630a8613019e 0x2dbe2ea84350b5d 0x10ca5b8c2cf079d) (w 0x2dce237846900a6 0x16825bac5d30d01 0x1e2a5bbc44b0882 0x177c33e4b798d42)) (q (w 0x2df618c864296f7 0xe225bfc5030711 0x11cc3014b818296 0x2e1604687309707) (w 0x27625c3c9f702e1 0xf0a5c4c423084e 0x51c1c54b8b8e4e 0x128a5c7c245171b))) (q (q (w 0x1f2a5c8c50b01be 0x3f452b4b93872e 0x1f7e07087de972b 0x98c3eb4b978946) (w 0x8f41c54b998712 0x2e76216850a9737 0x37c5cfc43b0a15 0x37e56884a30012)) (q (w 0xf9a5d0c33d077d 0x2cea5d1c5250a42 0x2cee2d785b708b2 0x2e9636b86e90461) (w 0x2e9e5b98743145d 0x161a353c6a7137d 0x19a42d04ba9967e 0x15244ef86768cd3))))) (q (q (q (q (w 0x2a624efc51b0742 0x1424285848f085a 0x125408184d89533 0x11dc23a8b849757) (w 0x134c23484710922 0x2d9e1f88b671756 0x13be27984ef07cd 0x150a5c2c6471175)) (q (w 0xf9a5d6c51309c6 0x1f0227cc4fb09f2 0x13642a0848f168a 0x229408587c3169a) (w 0x1d7445d83f10c96 0x2d164df86d10fa2 0x22b25a6c367079d 0x22bc45d8b450c92))) (q (q (w 0x2d165c288b5109e 0x11c4271808d16ad 0x11dc1f88bab16ce 0x114c4c84b5788ea) (w 0x150452b4991897e 0xfc45ab84d708c6 0x192445288ad0216 0x21bc45488b10c96)) (q (w 0x1f443ae88b91176 0x2e1445a868513d2 0x20245a688a68a83 0x5e40c3818d1642) (w 0x22ec28885410a92 0xf2a2a0c9bf13ca 0x2024453886f86ce 0x15240bc8187031a)))) (q (q (q (w 0x22dc23c89bf13ca 0x144445788bb0a82 0x14122a0c84f168a 0xe5c1df48b19722) (w 0x2d161cb83c09643 0xfc4230866916d9 0x10d42ec4669963e 0x2d5e2ed86808bb3)) (q (w 0xbfa5b3c63b0cfd 0x2db61c3838b01ba 0x234049869f0e8d 0xfc45d5846f16e6) (w 0x1a6c373822e96e7 0x1f443d58612970b 0x2ebe31d88709723 0x181a2dac42d0b69))) (q (q (w 0xb1c3054bb188e6 0x2ed607d81709767 0x180a5dbc45307cd 0x1d40594bb9889a) (w 0xf9c2ee8b1c9777 0x22ec3228540963b 0xf661ec83fa8a83 0xfee15686d50df9)) (q (w 0x184c30c83090c65 0x2ef631c83e68dfb 0xf9a5dfc5db0cf9 0x2d241f34bc19686) (w 0x3641c44b49944a 0x2f1631586649787 0x142a5e3c7710bf1 0x156c3414bc99746)))))))) (q (q (q (q (q (q (q (w 0x38e07580e28d07 0x1a82075c6db0e7d 0x5d25e5c2a50552 0x68c1e54bcd8216) (w 0x2f461ab83ca979f 0x1ee639c87b90c61 0xf2c1e682c312d9 0xc4c25787b897a7)) (q (w 0x1a4a338c6770ce2 0xf9a5eac69b0196 0x13062e98b890982 0x2bc227ec42709f9) (w 0x8b42d34bd78b1e 0x1ebe3b087ae97b3 0x179a5edc5dd0d01 0x1dc42fd4bdd87c6))) (q (q (w 0x22aa3b8c48715ba 0x198c33f45418a82 0xb2c5b3887097bf 0x2f7c30186090bbe) (w 0xf9c22c867c97bf 0x12fc45984270cc6 0x19fc2ee8bbc97c3 0x2ef645985910d02)) (q (w 0x2cdc438863b0cc9 0x180c30485df0596 0x19f41628bae97c7 0xf225f2c607175f) (w 0x2f942ef85ff166e 0xf9a5f1cbe30b26 0x2ef4229867d098a 0x2ef645984250bfa)))) (q (q (q (w 0x2eba5f2c63b0cf9 0x2baa5d7c60515e2 0x2cdc3324be781f6 0x18dc33e4be98cf2) (w 0x1e4e3a7879297d7 0xcc25f6c6a906fd 0x11643014bef8e1a 0x3fc5144bf187ce)) (q (w 0x22d4452854507e2 0x1f84323864b08f6 0x1a4445384e116ca 0x20245af84f3115a) (w 0x1a3445b88bb09f6 0x2f7c2888a2517c2 0x22ec34888a71166 0x1a2445e868d116e))) (q (q (w 0xf9c25b8ad08a8b 0x2ebc2ee85d30fc3 0x15142118991177a 0x229c45d88b7117a) (w 0x22cc348868d0d12 0x128a2a2c8ab0a82 0x1514457480981c2 0x22dc5f188bc8a8b)) (q (w 0x1a3434488a71176 0x15142a088af0d22 0x22ae58a8540914b 0x17742e9864901bd) (w 0x19fc31a86390d02 0x2ebc2ef8be89167 0x229c45b8bbd1166 0x150445786910d1a))))) (q (q (q (q (w 0x22ec45588a50a8a 0x19ec33186028a83 0x9a433e45458bba 0x229e14883c8914b) (w 0x22ae2438bc715b9 0x8ca459c21f0b45 0xe2a45ac69b0dce 0x12c418648b7847e)) (q (w 0x54c101825b0892 0x9041c7430d82aa 0x22f61d086768963 0x1a7a514c0971189) (w 0x19d258ac13b027a 0x2d7e1d283bf061e 0x2ebe14982990d35 0x2ef614982990381))) (q (q (w 0x2334006800b10e9 0x2f7e0a5838a978f 0xa1a0e3c145038d 0x1c5e34be1857e) (w 0x2f8e04e828c978f 0xa2a5f4c2410715 0x3f45204bf3856a 0x2fd60bc83cc9483)) (q (w 0xe1a5d8c5b91761 0x23345e34bf785ea 0xb241b183ce978f 0x2fee1ae83ca97f3) (w 0x58a5fec2c30799 0x1a444df4bff8286 0x300e55088d69803 0x15f40fb4c0589ce)))) (q (q (q (w 0x301e13486808afb 0x2312109c21303ed 0x7b41434c0988f2 0xe2c06e83869817) (w 0x303e3b68546981b 0x30461ae8363178d 0x187630e84bb0c85 0x14220cac195104d)) (q (w 0x2ac41984c13944a 0x305e18c82fe982b 0x294260cc5b90bf1 0x9ea60dc1c9056a) (w 0x1be413e4c1d943e 0x307e226848c8df3 0x2eda610c0d90375 0x2ede287850b0972))) (q (q (w 0x29d2611c5c30ce5 0x6dc1474c2584a6 0xafc0d64c278372 0x30a61148278835b) (w 0xf02615c2291299 0x238a616c3950326 0x121c3f64c2b9856 0xe542938836985f)) (q (w 0x30ce1f4857a9863 0x30d60f181db14e9 0x1a6a61bc54f0c25 0x3ac1fc4c398dce) (w 0x16042bb40eb87a2 0x30f653c86169877 0xcb261fca1f04f1 0x157c53a4c4185c6)))))) (q (q (q (q (q (w 0xb141e44c4387ae 0x311e0f08550988b 0x2602624c6630cf5 0x149c2854c4b890e) (w 0x128c25c850a989b 0x12e42514b239646 0x31460f0894a989f 0xf7c28f8b391825)) (q (w 0x2be62398af898a7 0x315616c839b06f5 0x180a62bc54f0c29 0x11442db4c598b22) (w 0x25c3ee4c5b8b62 0x2143f54c5d8112 0x150262ecc5d10b2 0xfc42374a439486))) (q (q (w 0x318623e85fa98bf 0x2322631c09714ad 0x42c26a4c5198a2 0x21540c587e698cb) (w 0x25c42d4c6791f6 0x31ae0c3885a98d3 0x237c42c81391069 0x219c09c884298db)) (q (w 0x175c2d84c6f91da 0x31ce0858aea98e3 0x2c0a63ac47908d9 0x2af436e4b038d1a) (w 0x215263bc397157b 0x1baa63cc8f7012e 0x241a117c22f0d3a 0x1dda63dc7fb057a)))) (q (q (q (w 0x31f64b2800b000e 0x16e463fc5110d01 0xadc15880069903 0xadc15887ce9907) (w 0x2c0038878990b 0x6dc1434c8791ce 0x322600580070372 0x1a645c8610015)) (q (w 0x322c3924c8d90c2 0x18459e4c8b991a 0x321a59ec28b050e 0x303459e4c87801a) (w 0x32260068c88991b 0x8d4647cc8d0715 0x324e4308c891923 0x322e430800d1915))) (q (q (w 0x325633e84c50c85 0x3443e4c978d02 0x326647f80070016 0x181430484550bd1) (w 0x24041f888f89937 0x327e326864f193b 0x328610a8211050d 0x2d5e2ed8c9516ad)) (q (w 0x1a52561cac30c85 0x306a64ac28f0472 0x176c2d84c1b8bbe 0xc541c34ca38472) (w 0x19065618640994b 0x2b0e23d84871259 0x752653c5d30c09 0x2b8c21d4ca98ef6))))) (q (q (q (q (w 0xbfc1c44cab8a1e 0x1ff2657ca6b195b 0xe2a658c93108f6 0x18d433e4cb380c6) (w 0x32de1f888c4996b 0x1f265cc54f119d 0x115e05980bb08ae 0x179a65dc0890fc5)) (q (w 0x19f41208cbd88b2 0xc746528cbf8cfe 0x330e12085b69983 0x53428780e10711) (w 0x331e1b283ce998b 0x32f633e8cbd0cfd 0x33041e54cc9863a 0x332e28086289983))) (q (q (w 0x322c5f1c1eb17c5 0x333611a823f0372 0xa1c04e809b036d 0xa32666cccd0516) (w 0x322a667c02d0066 0x1a02668c2bb056a 0x8e46384cd3944a 0x335e0a4850a99ab)) (q (w 0x33661ef83e30919 0x152266dc3f1163d 0x18c1264cdd88f2 0x8440e48ca1051a) (w 0xb346454cdf842a 0x10c0944ce1858e 0xc1406382e899c7 0x105c00b803885d3)))) (q (q (q (w 0x11ec052854b08de 0x105e2c58604802f 0x2892672c527034d 0x2d9c43086090b22) (w 0x66c27389a499cf 0x216c42a88030d22 0x2174324835f06c2 0x17f44c8866514ba)) (q (w 0x303a674c86108e6 0x1a44355819b09ce 0xd7c1b088551006 0x1a445874c0f94ba) (w 0x2d946724b0f94ba 0x200c58788550796 0x303c33284e109f2 0x18ec430864910b6))) (q (q (w 0x339c2ff885d0a22 0x2d9c5f2845919d2 0x8543324c0f8c76 0x164c30186090cf2) (w 0x2154587880299cf 0x18242ee82cb09f2 0x218427089910c06 0x33a642e85110b26)) (q (w 0x15243ba8c5d1441 0x21540ce81e10d22 0x334416587dd109e 0x11cc428829119c2) (w 0x200c2738b0e9443 0x19941b2836910aa 0x339c51086050cf2 0x191c42d886319d2))))))) (q (q (q (q (q (q (w 0x297442e864b0c92 0x19fa510c5930a22 0xda409883e70992 0x1f74401848b0082) (w 0x21840bc819d0336 0x1bf42668b1e8993 0xf6c39c87b70f12 0x269422084ad09ca)) (q (w 0x1db42d084c90a92 0x1aac3bf879114f2 0x215434886851612 0x17b4333885f10ae) (w 0x181422a85b908e6 0x19144348a490c12 0x218c2c98ca710ca 0x192442d852f0c8e))) (q (q (w 0x339e1b283c88993 0x132667384c910b9 0x1a14215877f1865 0x180c52485dd07ce) (w 0x1a02524c86113b2 0x21743488a490c02 0x19940f0863914ba 0x85410b884f10aa)) (q (w 0x164c2648cd10596 0x192c42886451442 0x19fa264c64710c6 0x322c51084c90cba) (w 0x289433f44c9981e 0x28862e9867c909f 0xf9a524c63b0cf5 0x52c2844c0f8916)))) (q (q (q (w 0x1a1c2dd8b409867 0x334611485a29683 0x262a674c9f304f9 0x27fc47d4a399472) (w 0xd1444f49ff95b6 0x1a1256dc19b0d22 0x216a4d5c54f1356 0x139c4a94ceb8cae)) (q (w 0xd4c1e74ced9046 0x33b44a14cef856e 0x2044273892099e3 0x2534273881c99e7) (w 0x2084273895099eb 0x33e615883c899ef 0x21aa67dc063050d 0x90c4e74cfd8c96))) (q (q (w 0x33ee67d828c939f 0x33fe16582c51915 0x34061b2835f1915 0x2132681c5931935) (w 0x2ed2682c68f0556 0x14442844bb582f6 0x1a344f486849a0f 0x281402c827a9a13)) (q (w 0x28bc3a186850866 0x17144d183d3175a 0x1a342fd85f90ac2 0x11b423783eb135e) (w 0x11e434685311a12 0xf441f58ba88b8b 0x67442e47438ac2 0x17e20cec9c90fba))))) (q (q (q (q (w 0x59a4d1c5111576 0xb145e349af9746 0x10d42d949c98596 0x30244694ba98baa) (w 0x30260768130975b 0x3022684c63d07cd 0x2a92685c4f906c2 0x159c2ac4aa58ace)) (q (w 0x188613486208ab3 0x319a608c3551821 0x6845fd419d833a 0x2fe60d28bf898cf) (w 0x21ba2bec0350af9 0x1a2c5a24d0d8342 0x2b363438acc968b 0x2b223e7c00d0f9d))) (q (q (w 0x14dc6324ac98d0e 0x306e0e88c1a98cb 0x2eaa595c5391655 0x14dc5e64bab8a6e) (w 0x30062998c00979b 0x3372621c1b51885 0x73c5ab4cdd8d1a 0x2d6e3488b5a96af)) (q (w 0x8ba3dcc5650f71 0xf94629422f8362 0x33060e78cc098a7 0x1d0a681c1c91a05) (w 0x74c685474387e2 0x1d3629c874c9a17 0x2d7a455c68d1155 0x6bc61a4b5f8d16)))) (q (q (q (w 0x290629b8a40986b 0x2dca449c5371125 0x14c400b4b738a72 0x160e3468582802f) (w 0x337263ac53118e9 0x68c0584cdd8a62 0x277e34489de8163 0x31da5c9c68b1725)) (q (w 0xe543e54c778d16 0x11ec044846e9a1f 0x262688c52f07e2 0xf22689c6990d66) (w 0x187c5be4d158f42 0x25540c0884896fb 0x321e4738c869a2f 0x93268cc54f0aed))) (q (q (w 0x16ac0358d1b84ca 0xa1c67d8d1a9a3b 0x347e1a783c89a37 0x11ec42c4d219912) (w 0x17a61ee85e89a47 0xa32692c3f10af1 0x1812693c07f03ae 0x2942694c5690ad6)) (q (w 0x1662695c1f103d2 0xfc442c45998bd2 0x34b623c88588bd3 0x91a697c33d079d) (w 0x91e2d885af00d6 0x248a2c3cb790b0d 0x17aa5bcc7ef08fa 0x309a698c5b118b6)))))) (q (q (q (q (q (w 0xadc641800b001a 0x343d14d338562 0x34d64b480070016 0x16ba69bc6a51831) (w 0x9046474d398a06 0x34f6293867e9a77 0xe1a69fc159034d 0x35c1c44335866a)) (q (w 0x350e3eb83889a83 0x2ad26a2c1cf14b2 0x177c3404d478596 0x177c3208b7a9a93) (w 0xeb61d681c08c83 0x6f219ac3350509 0x159c003800b001a 0x352e17787ce96f7))) (q (q (w 0x11f63fd847d125d 0x353652c82810791 0x6c402c82531709 0x353e04388c4970b) (w 0x2f7a390c6d90e41 0x354e4328d518482 0xf226aac5810cc9 0x35661b28d57856e)) (q (w 0x1a7a6adc1f3151d 0x1a7a6aec137026a 0x52c28540f981f2 0x3586160828a9abf) (w 0x16ca6b1c09d051d 0xb246a54d65885a 0x1bc0ab4d678586 0x35a65e5873a80df)))) (q (q (q (w 0x1c926b5c09d0e49 0x73c6644d6d999e 0x156c280867e9993 0x325c5ee86429adf) (w 0x1ebc30b4bdd997a 0x2f741348c968f5f 0x34c413485b09ae3 0x35d615087dc9ae7)) (q (w 0x326a6bbc42d0a1d 0x123c68345998b32 0x302e15b8c0a9a0f 0xcba54aca95013d) (w 0x32845bd4d7985c6 0x344034d7b994a 0x206400388190016 0x2c00387b4900f))) (q (q (w 0x30323dac95d001a 0x1c0dc4d7d846a 0x1c4404d7f801a 0x3606493800d0016) (w 0x360e16581eb050d 0x361649481e11189 0x199427c8ce50cfd 0x19f42b585dd0bfe)) (q (w 0x361e1e482cf0796 0x1ea630a87a904f1 0x1dac171854f03c2 0x8a43258647178e) (w 0x2a5c3da838710f2 0x1c4388c7d0372 0x2dec3e7800d0016 0x18ac2b686350c76))))) (q (q (q (q (w 0xa445888a311b0e 0xf9a438c3c9058a 0x78460a48798912 0xe1c59b8c8719a2) (w 0x6e407f8be10a9e 0x31f444281b70ed6 0x1c3da8bc7100e 0x177c00587cf001a)) (q (w 0xcf42b585b90ba6 0xd941b3835706be 0x191c324864510e2 0x21c6438865f0cfa) (w 0x7846688ab10659 0x2cfa558c2e30a9e 0x81c2c484430956 0x169c30c8615081e))) (q (q (w 0x2ac413c85770af6 0x1dfc502854f0452 0x1c1453c87090f22 0x2ac60f082e3065a) (w 0x204a588c0e11955 0x234259bc10b01f6 0x222259fc8bf0452 0x2f86005800d000e)) (q (w 0xc017824d0515 0x3f44704c1583ee 0x231a6c3c80d10a6 0x2cde59b880b01fa) (w 0x36260c181870fdd 0x2f826c5c00b001d 0x1c3b54be19292 0x1dae4ac800b001a)))) (q (q (q (w 0x11b24acc00d18f9 0x169263ec27b13e6 0x1b726c6c5b9085a 0x7844ba4c3f987e) (w 0x25c4d04d8f91ae 0x1a1c34249a199ba 0x364e08583309b23 0x9f413c80511849)) (q (w 0x5e4697832c9b2b 0xddc3e8817313ea 0x366609c8bb49b2f 0x1f026cdc17f10b9) (w 0x25c4914d9d82fe 0xa7c1e04d9f90ba 0x368e17083329b43 0xdec1be80550461))) (q (q (w 0x17ae22e85ea9b4b 0x15940ff830f0381 0x44408a81b89b4f 0x27fc31d8a3c9b53) (w 0x36b604b8a4e9b57 0x20da6d7c1d904f9 0x1f5269ec9451a7a 0x282642d8a090272)) (q (w 0x2636563898d1209 0x271c46881e112dd 0x16ec6684ac784fa 0x36ce15e83cc9b63) (w 0x36d613582690171 0x216a6dbc1eb0519 0x29743554db9810a 0x36f623c89209b77))))))))) (q (q (q (q (q (q (q (q (w 0x36fe49084791269 0x23e449a818d10b5 0x370e28987389b83 0x1cea44bc3a5112d) (w 0x87c2d24dc588fe 0x372602882329b8f 0x372e28b85130e75 0x372613c8dc904f9)) (q (w 0x7526e1c5171b85 0x33744904dcd8ef2 0x37462888d5e9b9f 0x79a6e9c2f30711) (w 0x95c2e74dd5803e 0x375e2fd85f708fe 0x2482634cc691241 0x27826ecc42d18ea))) (q (q (w 0x25c4904ddb8286 0x377e2508aa89bbb 0x37862fc866f0a91 0x29326f1c3ed1241) (w 0x1e442d14a4d8136 0x379e0c5885a9bcb 0x1a4a6f4ca5d1725 0x297463b4deb827a)) (q (w 0x173636b85cc9bdb 0x37be20b82651935 0x37c62dd8de51b21 0x22125f6cbed0db9) (w 0x20aa6f9c2bb056a 0x24d4415c533031a 0x37de10f8dec9beb 0x37d2530c58114c1)))) (q (q (q (w 0x250a6fac3970d16 0x37d447c4df98c8a 0x1ba46d24df590b6 0x1aa45c982510dae) (w 0x24d436e8c77031a 0x1a2c441893714ba 0x37d41a1833f072e 0x2504171885b11f2)) (q (w 0x37ee1378df9118e 0x1b643168753092d 0x89409d86150c32 0x2c2463b87d514f2) (w 0x295a6fec3970d16 0x310c08383330036 0x1c3411682250276 0x31dc3ea8dfd031a))) (q (q (w 0x24dc52e89350dba 0xb8c1cb868b1106 0x25046fa8343067e 0x23e44638dfb1bf2) (w 0x24d263bc85b11c2 0xc9c5984df5831a 0xafc1e64dfb8faa 0x37fe1b188849bfb)) (q (w 0xa32700c1a10799 0x18345424e0380fe 0x381e6e181c09c0b 0x2212704c0871241) (w 0x380463382b70562 0x1cec37682309c17 0x12b428b84150b8e 0x2b342fd85f906f6))))) (q (q (q (q (w 0x1a9435489a50d4e 0x364436e8487027a 0x243c52e89350faa 0x24fc3f68687126e) (w 0x9bc14882bf057a 0x2504463885b05c6 0x75c14246ed91c2 0x2cdc4e9833300fe)) (q (w 0xdec705821f1026 0x26c438686a9106e 0x1a243ea86dd0272 0x25041718a5d126a) (w 0x238442d86ed118e 0x1a944f28de0850b 0x24d46c889bf090e 0x24fc3f6868714ba))) (q (q (w 0x1bb614882bf057a 0x297449a86890e5d 0x2cdc37683c9067a 0xa141d088371c16) (w 0x231c4a082e310b6 0xa1663b8e0511c2 0x61c41b8e0b1025 0xa1449a86ed8302)) (q (w 0x1a9a142cc7710b6 0x297449a84870a36 0x41c3494c778d0e 0xa2610f82889bc3) (w 0x30400c84110e61 0x19d4224804b096a 0x5cc0b885470a92 0x27943e2815502a6)))) (q (q (q (w 0x1c7438c86c70da2 0xe8409c851b06fa 0x28c2060c6890a66 0x163c6534153862a) (w 0x12d659589208893 0x17e4702c4871269 0x383e07481169c1b 0x84a6b4c47f1ad1)) (q (w 0x2344904213805e 0x382670487ec9c23 0x1a6a709c4ab0c65 0x121c68246e18dc2) (w 0xaec15c893f0fda 0x1a042dc8269110a 0x24d44a18d3d0c76 0x23e40a8894514ba))) (q (q (w 0x385634889349a0b 0x2cf270bc07f0515 0x141428485ab028a 0x185c2478ab9127a) (w 0x1a045848a790c2a 0x2504171867f0c56 0xa144a28e15118e 0x297468288e111f2)) (q (w 0x2822682cdf9050a 0xe54463894105c6 0x341441b8e1511f2 0x28264708df911f2) (w 0xb8c682cdf91281 0xdf270cc8c711c2 0x386e09c87270e32 0x404083804b0d25)))))) (q (q (q (q (q (w 0x1a6c09c8afd02e6 0x1b1c368815504b6 0xd0c19f837d0e3a 0x24dc48783c1077e) (w 0x144447c88c71106 0x20dc70d8e150272 0x297442d88f90a4e 0x386450488f91862)) (q (w 0x37d4142894511c2 0x17e2025c8f910b6 0x18d433f4155890e 0x20dc09c84b49413) (w 0x15243ba89b10a4e 0x30c618e867e896b 0x337e10d8ca719bd 0x113622680ad1525))) (q (q (w 0x24846fac6d31655 0xac45b388849c2b 0x297470a4e19856e 0x386e49a868d1c2b) (w 0x250459b82e30e5d 0xf24504833d06ce 0x238470c88c710b6 0x24fc49a868d14ba)) (q (w 0xa144a2894310e2 0x121c25a4e198096 0x297428882bd0fda 0x1bb4438893f0d1a) (w 0x2e1a25ac85b126a 0x149c41b81391b7a 0x12d41e48367166e 0x238449a868d0dda)))) (q (q (q (w 0x12c4a18871127e 0x386452e885b0a22 0x5d2025c285128a 0x4f43498091020e) (w 0x37ec5d786d10276 0x63441587cb1802 0xa1419f882a850b 0x12d614f8b92850b)) (q (w 0x243c52e82851269 0x22b44638883126e 0x251447c83970d16 0x1bb602588e110b6) (w 0x15dc2bd840f0b11 0x296c22c83e69727 0x18bc30a4c018c0e 0x1a743bd81c10aa2))) (q (q (w 0x77c0ec80c50d3e 0x37ee1718c411af2 0xcca700c2911c01 0x37aa70cc27f02de) (w 0xa446d74deb8276 0xd9c34983c70d36 0x204c080810702f2 0x243c4e9817702e6)) (q (w 0xddc6ee8883126e 0x37ac34d4daf8736 0xe7c0ef81d91c3b 0x2c341bd8c551c32) (w 0x1b74354870d143e 0x287c700827c9c3f 0x1aa45568139106e 0x2d82700c85b0dba))))) (q (q (q (q (w 0x2c5434e877b1b4e 0x38040f081df1bf6 0x4ec6ee89d31026 0x1c344df86d1155a) (w 0x1f443d586dd0d52 0x387c1148221044e 0x220c42d868905c6 0x8846d7890f126e)) (q (w 0x1b4450f8e1f044e 0x250417189bf0dba 0x24d434489430c8a 0x220c49b890f14ba) (w 0x251402588ad118e 0x1bb642d86ed11c2 0xf2a5b0c1011bc1 0x8a455e4daf86be))) (q (q (w 0x216c3488284957b 0x29744418937121e 0x238446388f9126a 0x1862142c04b115a) (w 0x15446f0c6151c26 0x1a6c35087330f76 0x38061a1833f1bf7 0x34f2709c5271411)) (q (w 0x32469ec6170c56 0x9f411380190d3a 0xd0c1da81c104f2 0x25041718c410666) (w 0x29e450f870d1c26 0x243c0f08b090dba 0x29743338883126e 0xe441c989350d22)))) (q (q (q (w 0x3802710c395106e 0xe4c19683b51852 0x149c55d4c2985c6 0x34f2700c0570b4a) (w 0x2c34700869d019a 0x1eec6f085510452 0x70434d86a10e66 0x1c3461481df03b2)) (q (w 0x1b745578a79143e 0x384c4a082e31612 0x220c49b890f1c42 0x24d43488a5d0cce) (w 0xe5441b83910726 0x238447c82851286 0x1bb402588ad118e 0x30a60b7885a850b))) (q (q (w 0x24f410f8dd90b6d 0x2af41bd83331852 0x250454782e3155a 0x1d3c38d870d0c8a) (w 0x7844df8b090dba 0x24fc34688c70ade 0x29744708a7f10e2 0x1bb44a1804b115a)) (q (w 0x1a7269ec935050a 0x9e26ecc0910116 0x384e12c8e018442 0x287c5868c2904fd) (w 0x1cdc1fc4c298dba 0x375c23c84830f2e 0x1cde34685790bf6 0x365438980f70699))))))) (q (q (q (q (q (q (w 0x6439b85850db2 0x3de18581e104fa 0xa441398d9710b5 0xccc614822901ee) (w 0x1df43cf8e131882 0x1aac3688a1f0e1a 0x1a344df86dd0fa2 0xb8c4a18871127e)) (q (w 0x243c0f08df91282 0x231c4708883126e 0x1bb4333804b115a 0xa141d9893514ba) (w 0x191c4a1404b9a7a 0x12c142c93b01ef 0x1bb62e986068097 0x300239bcb3710b5))) (q (q (w 0x270413d4c01897e 0x20ae348882a9853 0x13b269ec5931109 0x303a276c6db0eca) (w 0x192c4a146db8912 0xdea607c04b0ecb 0xb1c4424d978452 0x11dc2344dd7859a)) (q (w 0x1d1c39d843307da 0x337e15d8cde9c27 0x1a02710c31d0cf9 0x9341434e238a4e) (w 0x38960f4824d99f6 0x227e52e8291113d 0x2afa713c0430259 0x36e43f64e298916)))) (q (q (q (w 0x2d665ac85d09b73 0x1822715c4430ba1 0x2d22716c58d0916 0x2abc2d34e2f8912) (w 0x2e4a718c54f1612 0x38d63508e338f16 0x2ef271bcaaf19a1 0xd446044e399bb2)) (q (w 0xbb644782ec9c77 0x24c2447c0871799 0x21c4984e3d88f6 0x390611f8b8c9c7f) (w 0x24c271ece3d0a91 0x1b040a04e4399ba 0x1b0606581418d32 0x9fa722c0971261))) (q (q (w 0xe2a4e0c1751382 0x164c4694e4784ca 0xf5426c4e49978e 0xa342a04e4b87a2) (w 0xa4403f81d704ea 0x6cc06582ec9c9b 0x393e6148bcc85db 0x39461a182a70785)) (q (w 0x2c060858b010f81 0xeba360c04f0d81 0xfc454643af8e42 0x1a6a729c77d0e43) (w 0x24c0a04e55867e 0x9046b14e57811a 0x139423b8a269ac7 0x21c52b43eb87d6))))) (q (q (q (q (w 0x38f671e87fc944f 0x3966423851b1315 0x11e43fc4e5b9c7a 0x260a561cac30fd6) (w 0x253a72ec549090e 0x28a44284e5f8d0e 0x398654488d69453 0x200a544ca891211)) (q (w 0x398e2658b3701fe 0x5d2732c23d18e1 0xa7c3e54e67812e 0x35fe0058d7e9cd3) (w 0x2872735cd5d0e75 0x174c3fb4a1d83c2 0x92c6064e6d8ff2 0x26aa737c2ff0012))) (q (q (w 0xe1a738c1e107e2 0x25944ac4d439a86 0x1ac2d5824a92b3 0x1a042ad8e470a1a) (w 0x149c0a5867f0712 0x226c367455b97be 0x1ac2d58ace9137 0x2c5e14f8b16959f)) (q (w 0x391e47b80890fcd 0x2612739c29f18f1 0x26f273ac8430756 0x1cea4f3ccdd13ce) (w 0x23e273bc5190a2a 0x317a73cc9350d22 0x3122674c1e119d2 0x82434d4c498bba)))) (q (q (q (w 0x8ec1c542098d26 0x376e0a38dda9cf7 0x372a73ec07502c9 0x346c54e7f912e) (w 0xc643e74d8b800e 0x148407781609d03 0x3a1607681269d07 0x2dd2743c0ed02c5)) (q (w 0x2a2c4be4e898a22 0x43e35e810e9517 0x4aa35ec3950fb5 0xc141a54e8b81da) (w 0x1ee620987b89d1b 0x19ca538ca710665 0x1a3c7344e8f861e 0x3a4617187d49cd3))) (q (q (w 0x4a2692c1e11a49 0x15ea749c4bf098e 0xbd41c44e9587e2 0x3a66028869c9d2f) (w 0x3a6e49585bb1259 0x2c003800d0f39 0x1c00687869d3b 0x65c41a47878016)) (q (w 0x1a440cb8d0e9d3f 0x1c46388834c9d43 0x3a8e1c382d70665 0x1cc2752c48f0a19) (w 0x6044184ea78922 0x3aae1318d7e9d53 0x3462756c181105d 0x21c44be4eaf83c2)))))) (q (q (q (q (q (w 0x1f6a758c97f12f2 0x32f2759c1810316 0x35d44334eb5839e 0x1a3434489849aeb) (w 0x345e68b886c9d6f 0x3ae6476822912f1 0x3aee0e581cf05a5 0x1f7275ec1a516e1)) (q (w 0x214a0caceb3032a 0x21b2759c8df012e 0x4e45954ebf812e 0x5e40d0883910ba) (w 0x3b0e0c08afc9d83 0x1fb23a6c42d0e99 0x16e44dc4ec58112 0x5f441c49b9843e))) (q (q (w 0x3b0676087ee9d8f 0x3342764c4390385 0x66c4824ecb8a9e 0x61c4074ecd903e) (w 0x66c4014ecf831a 0xb0c4034ed1831a 0x3b4e0c581870fb2 0x3b560c381811001)) (q (w 0x3b544018191104d 0x3b662e98bd69daf 0xf2c1e482cf034d 0x1e1e4b087869db7) (w 0x25c276ecc6d1661 0x35fc1c34edf87e2 0x3b8e5198d4b1dc3 0x210a3f9c7f31b15)))) (q (q (q (w 0x331a6c5c9850a36 0xf3a772c2c90346 0x11e44c14ee78346 0x3bae2a48ee99262) (w 0x3bb60c581991005 0x3bb43ee81870fb1 0x3bbe1a989ec9ddb 0x24ca778c4e71035)) (q (w 0xb0c1e34e9b9d36 0x2cba77ac1a31de7 0x3f43e88b310eba 0x3bde0d18b5c965f) (w 0x2cba76ecc631db9 0x139c0c38ae90a22 0x3be61f88a40965f 0x91a320c1cf0c81))) (q (q (w 0x19045478efb8ba6 0xf2c0ac8eda9dfb 0x35fc1a78d4516ea 0x19046a583870712) (w 0x2cea76dca3310e2 0x189e285850f0c4e 0x30cc1c48c531011 0x2692619c14b0a4e)) (q (w 0xb240d34c5388f2 0x3c060d18bfc9dff 0x3c0e497847b0ff5 0x25fa782cac31349) (w 0x1d92783c8f30452 0x2cbe59787658cae 0x11fc24184e90e75 0x396478087fc9e13))))) (q (q (q (q (w 0x24c44d28ae908f6 0x35161778d449e17 0x32f276dcd471db5 0x68c0b148a5914a) (w 0x2cbe5978cfc9e1b 0xf2a787c2970381 0x34b44334f1182f2 0x3c4e13482d29a5b)) (q (w 0xf2a78acc5d04f5 0x121c5664f17834a 0x3c6e32588229e33 0x20425aacb2f16aa) (w 0x3c7e0b98f1d812e 0x200409c89bf0da2 0x2cbc401880d1daa 0x39140b94ed596aa))) (q (q (w 0x211c09c89bf0da2 0x3c445aa864b11e2 0x2d5667e8ed506aa 0x1f1a76acb2f1e35) (w 0x39647214f1b8b76 0x3ba475e8cb09e43 0x2bdc3258e590d4e 0x208a658ced506aa)) (q (w 0x211a5e8c17917a2 0x2f441aa864b15ee 0x2f465978cb10302 0x3a724e8c9d104f5) (w 0x2cec4584cb1907a 0xf1a74ec3e3086a 0x174c69c4ed58342 0x35fc6a28ee996ea)))) (q (q (q (w 0x31146a583870712 0x192c64b4f239466 0x2a3c7918ebb1e26 0xf2413786510caa) (w 0x260a791cb5517a2 0x5ca0aac7fd02aa 0x87c1c5813318ba 0x1e9c50f89b104f6)) (q (w 0xa443fe8155010a 0x16e41e581790792 0xb2c328864b192e 0x2f441e48f230396) (w 0x3c744e8415596aa 0xe1c1c4821f0266 0x5e40aa81a51ace 0x2cbc1e483cb0522))) (q (q (w 0x5565e88b551466 0x16e415084871099 0x194476d8c97103e 0x2d541a7835704de) (w 0x2cbc0aa835517a2 0x1b440998f1e8f4f 0x325c13289bf0716 0x1f647808ed70ca2)) (q (w 0xd5c1a988070f4e 0x2f440aa834f06aa 0x55667e8b55165e 0xd5e40f84e7127d) (w 0x23823d3ccf51279 0x36d23ecc80d09ce 0x178e2f285e308aa 0x17963fe80891261)))))))) (q (q (q (q (q (q (q (w 0x26322f5c26b0bd5 0x6bc6d3484d84de 0x26361918e6291c3 0x3b0a597c53518bd) (w 0x21c43204b558a66 0x317e06c8d4097a3 0x26f267ac5391b59 0x3b4c76749bd8d1e)) (q (w 0x29466948a509a83 0x31ca2c3c5610b0d 0x158c2e645378a6e 0x2d662b18b588b9b) (w 0x1dc2299c533170d 0x14c44d047718d1a 0x3060c080c09343 0x279a539c1b314e5))) (q (q (w 0x14e463149e78d22 0x318e2978e5c970f 0xe2a29ac5351ce1 0x14e46fa4c738a06) (w 0x14be2978e5a8a73 0x353258bc68f162d 0x1a1c58c4d4d869e 0x30066948c009633)) (q (w 0x384a6b3cb6f1d39 0x11ec23645318a62 0x36b623d8b2e9b4f 0x16c41c3856b0f9d) (w 0xf8c5cf4db594b2 0x2e7e65584a30972 0x3b826fac2651afd 0x2f6c6844e138f9e)))) (q (q (q (w 0x34260e98a250cfe 0xf2a72dc2630495 0x16ec4a64e5d869e 0x39c60aa89529cc7) (w 0x69a2f4c5e910c5 0x3f457e4e9d9866 0x39c63258e709d87 0x1f6a769c9e9165d)) (q (w 0x2bfc40141838306 0x2bfc0bd818295ff 0x3b6e725890e8307 0x32aa770c2b71485) (w 0x39c477040db81b6 0x1b7e0f486de9e3f 0x69a55acf1f1569 0x53c0a581c5013a))) (q (q (w 0x8d46be83350716 0x36d61208db4866b 0x1a9c6768af71cb1 0x260c3fe8487134a) (w 0xf2415e89531286 0x3c2c69a4e5982f2 0xd3c1aa8cf112a6 0x290c55a81791cb2)) (q (w 0x3c844c14ab59ce2 0xd5451885409cb3 0x208c5ca886a9e17 0x994145807f1286) (w 0xd3c5288d291912 0x5e42a08a31057e 0x39c455a8f0b1a8e 0x16645284ab58caa))))) (q (q (q (q (w 0xf2c1a78d348b33 0xf3415882b7069f 0x29467388ab51486 0x6543f78ec710b9) (w 0x2e566fe8540956b 0x23c44238ec310d5 0x3aa761c9431046 0x20e2011c5770046)) (q (w 0xa843fa40eb82f6 0x195c528417b92e2 0x3b1e042886694a3 0xe84785c13906f9) (w 0x150673885409e3f 0x1e8a738c2bd1d39 0x296411f8e710226 0xf146a6833b01ae))) (q (q (w 0xac46a58d710712 0x29445198541056e 0xd4c19a8ee294b3 0x29641e48d1f06aa) (w 0x1b7a19ac54114a2 0xd4e5ab8db5056e 0xcd41e68e5d1ae1 0x150454783530cae)) (q (w 0x306c690433594a2 0xcd21a9cd47057e 0x28cc2a083530ca2 0x63c3ee433594a2) (w 0x60e0c18aff104e 0x254a0c7c2b71c49 0x5e467886df9e0a 0x2bfe15e83c894b3)))) (q (q (q (w 0x1a7a52cc54114b2 0x4240818e770102 0x4e45aa8c6302e6 0x211c43587fd09ca) (w 0x227448e896711e2 0x68436f89531286 0x1b440bc8a59034a 0x20619a89bf13ca)) (q (w 0x260c4a98add0ff9 0x5e46788ec30346 0xd544df89e50da2 0x69a040c3350102) (w 0x1b4c761435595fe 0x1b7e15b83ce8da7 0x15045118cef1a69 0x20632b80811cba))) (q (q (w 0x16ba34ac1d70d29 0x63c2e986ed089a 0x32245ca8a8f14a6 0x306c6948d1f0ca2) (w 0x2042a0826f057e 0x20632a8a51066a 0x34c20c7c2351afd 0x11e459743358372)) (q (w 0x3b3c7688854889b 0x9e4739827e8a83 0x294e64e88f694a3 0x23da52cc18d10cd) (w 0x34dc2d94add88f2 0x3a40cf812695ff 0x2e56754885496af 0x24b260dc0971251)))))) (q (q (q (q (q (w 0x90c3d24c63812e 0x1e960cf815e8487 0x33be12082f7071d 0x2e540cb818d104d) (w 0x347e0c68724972b 0x348647b818d10b1 0x218a69bc5270a11 0x21f26a6c901031a)) (q (w 0x29f4093487d9a3e 0x6474c4a7d8256 0x2c9c3b24d1f8382 0x35c6288850b085a) (w 0x33726dace8f077d 0x1db43a789311ae2 0x260c4ba86ab137e 0x3a326b8c14f0d57))) (q (q (w 0x20ac712c2a50552 0x2b941ca8ea10faa 0x1b440a4886b108e 0x23c40998943137e) (w 0x260c1918d710cae 0x2b9635580811212 0x1aac572814d0f45 0x1f5408c8e249ae3)) (q (w 0x21ac3698ea11056 0x195c4788847072a 0x2b943d18d71028a 0x20448489830646) (w 0x21aa355c6ab0266 0x242435586d3831a 0xfc449746ab8102 0x6cc0da861895cb)))) (q (q (q (w 0x389604d8d609ae3 0x33bc12081bb071d 0x241c4d5890299df 0x190477d4e5d9202) (w 0xaec0f482869ce3 0x3a3618c867e9ce7 0x107620e84210259 0x1162ca80450855)) (q (w 0x241a210cab30cfd 0x240c48088db1d96 0x2ace5d181628b2b 0x3a3e430818d11fd) (w 0x3a0c05c804310f1 0x3894039809b00ba 0x125475348798582 0xa3c10a818e9c4b))) (q (q (w 0x53c5914e99851a 0x11c2154b238012 0x3a760eb8cfa808f 0x3a861f184511161) (w 0x3a9e2b4856b0c05 0x281e4de829f140d 0x1412754c49f1551 0x1cda761cad10872)) (q (w 0xb146bf4737931a 0x6f40e28334931b 0x25141d58ac8838b 0xcd641b893d127e) (w 0x1992765c64516d9 0x7342b6856906d6 0xcf4332436b83a6 0x2a2654488c09dc7))))) (q (q (q (q (w 0x1f6a782cd1b0c0d 0x1ffa790c18902fe 0x362442e4f23810e 0x248a6c4ceed102a) (w 0x6344814d219a42 0x331a776c865129a 0x1bd413f4f258596 0x322a37aca5d03c2)) (q (w 0x182430385930bae 0x11ec4fb8b2a8baf 0x319c45149f794ba 0x398c4a74f2797f2) (w 0x1b7e1b186de9cc7 0x2e5447d8d9b1071 0x3ca6160828c9b37 0x3cae52e8a0f02e1))) (q (q (w 0x4a2796c2c11c59 0x2d8a797c0e90222 0xa7c1de4f318ba6 0x3cd604d887c9e67) (w 0x3cde34686911209 0x3ce616582c51a69 0x182a79dc3711515 0x346c3024f3d858a)) (q (w 0x3d060d18db29e7f 0x241274fce9f11ed 0x39841e149c39386 0x3cf62ef8f3c9e87) (w 0x331a766c4791d99 0x25c37a4cc78592 0x1fd40f087e29e8b 0x240437a88c09e8f)))) (q (q (q (w 0x8d43e74f4998f2 0x3d2e1c5838905ea 0x92a7a6c2fb0711 0x24ca7a7c07300ea) (w 0x6f27a8c9230d12 0x25520dec1470286 0xd8c76a4e639cc6 0x3d4e11f81b89dab)) (q (w 0x234a7aac291191d 0x219a7abc97103c2 0x3d164b888d31e8a 0x397e75b8e5f12a9) (w 0x399a75bc12302bd 0x3ec7acca5d141e 0x209c0c987dc9eb7 0x3d567aa83c28327))) (q (q (w 0x253a74fce9f1245 0x254a0cbc843032e 0x7847ad46d38da6 0x2636165898c9ebb) (w 0x28cc7afc5d319a5 0x64e79081929ec3 0x5d20b8ca5d02e1 0x2974269417594ba)) (q (w 0x152e52e854a89a7 0x5ca2a3ca5d0a8d 0x29740bb417394ba 0x152652e854882ef) (w 0x135a2a1ca5d0a85 0x297426c44d794ba 0x135652e84d489b3 0x11ba236ca5d08d9))))))) (q (q (q (q (q (q (w 0x2974235446f94ba 0x11a652e846888d7 0x295a238ca5d08e1 0x29745274a5794ba) (w 0x266652e8998949f 0x2ba2575ca5d15d5 0x29745734ae994ba 0x2bf652e8afc95cf)) (q (w 0x1b72397ca5d0e5d 0x29743e846dd94ba 0x2c2652e8b088fa3 0x1a124dfca5d137d) (w 0x29745b5468594ba 0x2c3652e8b0c96d7 0x2da2598ca5d1661 0x29744ef4b6994ba))) (q (q (w 0x2e9e52e8ba693bf 0x2692455ca5d1155 0x29745a049a594ba 0x26ae52e89aa9683) (w 0x2b6a5c8ca5d1721 0x29746874adb94ba 0x1a9e52e86a69a1f 0x31f25daca5d1769)) (q (w 0x29743e34c7d94ba 0x1dc652e87708f8f 0x36623eaca5d0fa9 0x29746c84d9994ba) (w 0x37c652e8df09b23 0x2c6255eca5d1579 0x297425a4b1994ba 0x1f2e52e87ca896b)))) (q (q (q (w 0x38c270fca5d1c3d 0x297461f4e3194ba 0x287652e8a1c987f 0x3932674ca5d19d1) (w 0x29745f64e4d94ba 0x392e52e8e4a97db 0x38f2513ca5d144d 0x29747754e3d94ba)) (q (w 0x2f9e52e8be69dd7 0x3a42734ca5d1cd1 0x29744e84e9194ba 0x55652e815493a3) (w 0x270278dca5d1e35 0x29746d349c194ba 0x3b7652e8edc9b4f 0x3b6a585ca5d1615))) (q (q (w 0x29740404edb94ba 0x397652e8e5c8103 0x314a355ca5d0d55 0x297450a4c5394ba) (w 0x297652e8e66942b 0x1a244c088711311 0x7845274e678d1a 0x2c765088b1c9e43)) (q (w 0x21427b1c76109ad 0x290239bcb370e6e 0x284c26c4b37812e 0x3d961f884d89427) (w 0x10aa023c407008d 0x202a203c031004a 0x7da7b3c8030a6e 0xd7c6444f69805e))))) (q (q (q (q (w 0x84c1454f6b86ca 0x3c8449d4213850e 0x2db2790c85b118e 0x22127b6c3c906be) (w 0x28cc0c74f6f846a 0xf246738f6d06be 0x3dc60438174831f 0x1cea4cfc99f0a91)) (q (w 0x5ca7b9c4e909d6 0x30b609c8c2d132a 0x17e27bac097125d 0x1db43cf85490896) (w 0x3dd4434444b88fe 0x3de623c892e9eef 0x2927bdc09708dd 0x3de44c04f7d890e))) (q (q (w 0x3dfe29581669ef3 0x5ca7c0c7cd08dd 0x3d434f4f838272 0x372c02b869e9f0b) (w 0x21a27c3c54908da 0x30a40ba4f89831a 0x152a7c5c0851853 0x11e47c6c6c90eda)) (q (w 0x3343984f8f94ba 0x7fc13c47318952 0x97c00a82089f23 0x2940b980c5009a) (w 0xc2c04281750146 0x7c0ff8c24802b 0x9f413d80c500aa 0x26c450f817502e6)))) (q (q (q (w 0x225c6da404d8616 0x1522052cdcb0d42 0x82c2c342098e92 0x19bc340898884bf) (w 0xf022c3c5110b72 0x13639683c3009a 0x3d408e80c302e1 0xcfc1c883bc8187)) (q (w 0x884113869d0382 0x9f413d81d903be 0x2d21dec72d143e 0x1d2609080ef0db6) (w 0x2562612c64712e5 0x3b40598ef50592 0x2562090c1210246 0xb240988db586ba))) (q (q (w 0x2cc0b389910586 0x59e4b28121016a 0xb244ac835d179d 0x36d27c9c84500ea) (w 0x3e561e38db586c6 0x9c0b380751f26 0x35c0a48777005a 0x21143fd8821120e)) (q (w 0x59e03a8f94804f 0x166c49780970b89 0x364180838b1e9e 0x149c4c4863f0642) (w 0x3c3425f899b1282 0x3b46858c0902aa 0x22e44c089590d1a 0xaf416782c9015e)))))) (q (q (q (q (q (w 0x1dc6da81670522 0x2114434896500ea 0x364090815e81b3 0x264409840d9908a) (w 0x556076815e8243 0x3e5405582c912b2 0x1d475b8ef48157 0x211401380d90156)) (q (w 0x62c0c088210ff6 0x241c0bc8869030e 0x26b45db40279f12 0x10409780bd0846) (w 0x3bc07689590592 0x57c7808db512ca 0x3b458389588157 0xf1a0b3cdb501b3))) (q (q (w 0x59c180c127015e 0x21147808db50156 0x21a40c581810ff6 0x9c7c4890702f2) (w 0x56e0ad83008157 0x25940938043135d 0x36d40ad80d91b6a 0x4a44c880bc81b3)) (q (w 0x211478080d882b7 0x5e40c581810ff6 0x2ac0138f89120e 0x61c434402790d2) (w 0x5da013c0271042 0x26c436e40ab8266 0x25420b3c17701b3 0x28ac5844027804e)))) (q (q (q (w 0x58409280bc8603 0x2c3231fc0770b8b 0x27d46c949af8452 0xa844c94b078d9a) (w 0x399e73389869327 0x225a75bc2590d41 0x3bd61e183bf03fa 0x38ba06dc14d01b5)) (q (w 0xa345214e2f8916 0xb8c09c8b009e1b 0x3e26264886a9e9f 0x10aa7c9c54f12f9) (w 0x15f60fb80290afa 0x3e563a889b102e5 0x1d842348b4b09b1 0x3e5e384870b13d2))) (q (q (w 0x3e060438f811ee1 0x3e6664c869117c1 0x3cdc4a7868f11f5 0x241c55888c09e6f) (w 0x23f447a89011206 0x254455888c89f37 0x251c488894b129a 0x2ac43488f9a9563)) (q (w 0x7340e88f989563 0x19f44ff4f9b83a6 0x252c34889009f3b 0xda41b08d7e9f3f) (w 0x253434889029f43 0x3e966528b6c9f47 0x192c3228ab113fa 0x1a444a84ab1867a))))) (q (q (q (q (w 0x3e7c2d185950a9e 0x16564fe8fa30452 0x3e9e46486911181 0x5d27d4c2e311d9) (w 0x3eae0ce89ef0e6e 0x3eb66d583610cc9 0x3ebe4a88691120d 0x3ec60ce817313dd)) (q (w 0x3ece47b86911245 0x23f27dac7970ba1 0x1f827dbc9470d22 0x32ea3f0ca250a8a) (w 0x287c3be89c70e42 0x290c2ca87950f1e 0x3ecc79b82cd0576 0x3e7c7d7854f06e2))) (q (q (w 0x1b522cac2911f46 0x6bc1008785044a 0x15d42bd8b1f0b46 0x135c3af877f0f22) (w 0x16547cc83030e6e 0x3edc79b85ed0c96 0x13ec7d18faf0a9e 0x39e47d98f9f07e2)) (q (w 0x13842048a3d09e6 0x296c62c85b90bbe 0x28f44ff86450fc2 0x1512279cf9b1e6e) (w 0x13cc5c484c1144a 0x3e6c79b8a3d13fe 0x16563318f9c89e7 0x28f44ff85d313b2)))) (q (q (q (w 0x165430146639e6e 0x37822cacf37147a 0x87c39e838705ae 0x29e458f85a30f0a) (w 0x1d7c3ad877f0f22 0x199c181873709ae 0x3edc79b85ed09c2 0x10247d98e7907e2)) (q (w 0x3ebc2a789ff0c96 0x1cf67d18a3d0c8a 0x1e3e125806b1645 0x1cf47cc8b6d0576) (w 0x177c2dc864b0c8a 0x3cdc2ee84ef09f2 0x1cf67cd8a3d13fe 0x2e2631a867901bd))) (q (q (w 0x16543f0873d14b5 0x3e7c27989fd0cc6 0x3e6c79b8a3d13fe 0x1ea2279ca3d0c8e) (w 0x1fba2cac1e105c6 0x3ecc0448e470d22 0x180432e867a8cc7 0x26444ff8a3d1e6e)) (q (w 0x2b4232ecf9b09e6 0x1b6c24484b70982 0x264479b89ff0e7b 0x3ec23d4cf9b09e6) (w 0x153c30987b11362 0x3e8c24781330c56 0x2dbc2828bb70cf6 0x123422a8c1f1f36)))))))))) (q (q (q (q (q (q (w 0x3cdc66c8b1d1f5e 0x3e7c5478a3d13fe 0x123458e8455082e 0x27fc32e87a919b2) (w 0x3e6c4c88f37147a 0x198a32ec4f30846 0x3cdc4ff865d0e7a 0x19767cd84f31322)) (q (w 0xad415d8a491f31 0x198e79b8a3d13fe 0x11543318c490c09 0x197452187a9091a) (w 0x3e6c27989910846 0x11564ff8a3d1e6e 0x2a22279c9f304fd 0xb8c199465d9cc2))) (q (q (w 0x1cf60858f808cc7 0x1ea62ee85d315a1 0x1f3623687cd1655 0x1f9a3f0cf9508d9) (w 0x364a348c7ef0d22 0x3e5c2fe86391dc6 0x42c2398e2f0db6 0x164c5b38c888bfb)) (q (w 0x75c1f885fd0c12 0xa347d38f9f1cf2 0x192c32386491556 0x1a441608f9b00fe) (w 0x27bc04b8a43010e 0x3cdc4ff8455147a 0x1b6c2c886088bfb 0xb042fe851f144a)))) (q (q (q (w 0x25c0438a430d22 0x3cdc4ff8f9b13de 0x1e3c12445fd947a 0x19943248ab10493) (w 0x290c3238f991b56 0x17b416082c7059a 0x1644304864513b2 0x3e6c291851f07ce)) (q (w 0x27fc22a8f37147a 0x19245c4841e8f1f 0x299410b86650856 0x164430489d905a2) (w 0x3e6c291851f07ce 0x27fc22a8f37147a 0x177c62c42178f1e 0x147c1f3821705a3))) (q (q (w 0x3cdc51e8f9b0a46 0x2abc459421793fe 0x3eac20386cb051e 0x3e7c324854f008e) (w 0x3eb432586470afa 0xad462c8f990b72 0x18243c782170576 0x3ebc2fe89d91f46)) (q (w 0x147c1f385910c8a 0x115479b8f9b0a46 0x1cf2023c9ff147a 0x3e9c7cf8e7907e2) (w 0x28f432586470c92 0x11cc245869113de 0x3e6c6cd83e7008e 0x3cdc29185270a3e))))) (q (q (q (q (w 0x192c51e404793fe 0x13645a58470842f 0x1b34367875d13d2 0x5ca203cbcd0216) (w 0x85c7d3441f8266 0x191c7cf83f1080e 0x27bc02385fd147a 0x85c3248e78842f)) (q (w 0x61447d4217947a 0x27bc4f881858a82 0x4bc0198e0e880f 0x104324821d0262) (w 0x164c32582cd06d2 0x3e646d5867e8afb 0x366c6a484070afa 0x115410b8179033a))) (q (q (w 0x11c4ff8a3d1e6e 0x36ec5c540479f66 0x101e0428172842f 0x2b1c4748a1d117d) (w 0x17f615a8c9088ab 0x1a4630a87ab0fa1 0x2e8233dc7a90cf5 0x20d474f8665072a)) (q (w 0x19ec51285270b22 0x185430c862b091e 0x1f443d5892705c6 0x23dc4628dbb0e4e) (w 0x85a33dc0470c96 0x1a9c19e8473150e 0x16444918e9f0cca 0x249c0238511144a)))) (q (q (q (w 0x367442c478f91ee 0x20d43c78a990266 0x2abc3e887ab1866 0x11c4df86d11612) (w 0x237c47b864b118a 0x192438f892f0cf6 0x1a9a459c62b0e3f 0x27be28886791706)) (q (w 0x1ea42828bb915a1 0x196c4918e9f13de 0x2e442478c330e3e 0x166c02386491166) (w 0x19ee497867b11be 0x248c74f84730d4d 0x19ea38fc52718b2 0x24a4322892f0a9e))) (q (q (w 0x149c3c7467b8c8e 0x1e3e33d892b153e 0x1444227871f07cd 0x18e43408927008e) (w 0x24ac2e985af0f1e 0x152233dcaa50cf6 0x9047aa471f8a22 0x22ce3b084d88f1f)) (q (w 0x169a4f7cc3d1611 0x5da4f8c1b1036a 0xbd46ad49f3812e 0xafc64749fd9ac6) (w 0x2ccc36e49ff8482 0x27401d80ba947b 0x27846ed8dd294cb 0x204c6358934950f)))))) (q (q (q (q (w 0x2a260bc83cb06ba 0x2a2444282c90799 0x2a266e0817917fa 0x2a243f68de71269) (w 0xf408989e29513 0x44e0a58c0e807b 0x2bda4f1c25d0ced 0x375c05e4a9986c6)) (q (w 0x52c0254ab1927e 0x2c761b48942958f 0x37444f34b338262 0x248445686db127e) (w 0x19419e8215017a 0x70c09780730136 0x23e45448939022e 0x3a4077804b1532))) (q (q (w 0x67c49a80411666 0xb458e812e9697 0x2c76020819f1696 0x18fc5a5c4f91285) (w 0x11e4288893f1bae 0x1dd42a5854708e6 0x243c4418937009a 0x24d40cf8a891272)) (q (w 0x2a6447c80470396 0x18225c1c4e1158e 0x122405e4b898b1e 0x1dc5a5448980ee) (w 0x5925c5cb1d1272 0x24e45c580bd1322 0x2c745638041033e 0x22b45c189209717)))) (q (q (q (w 0x2c745c582910572 0x152a58ec85b00fe 0x11c49a8a891b7a 0x37740264b839532) (w 0x220c49b8b830eea 0x23e40238a89121e 0x22b4148885b1532 0x19146564b838572)) (q (w 0x3a45c5c04b1286 0x2a244de833d0262 0x48c10e4ba191f2 0x109420d81eb006e) (w 0x3bc07483e70386 0x24e45d08a431666 0x26743ba872d0396 0x48e54c88f908e6))) (q (q (w 0x108c1f380ef02c5 0x1cc03b81231322 0x24e45c180bb0166 0x2b1c0208935033e) (w 0x58a091cb1d10b6 0x290a599c9391322 0x8440798a5d1d32 0x26c459981310252)) (q (w 0x267407789210eea 0x375c05d84730db6 0x2a2449c8123127e 0x1040e58935033e) (w 0x2b1c0258a9911f2 0x91cb1d10b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,26127374804763130214761429541334613198299161944081),(11,32156760615999101144776266769758340247714883837966),(17,487301631484064890391735115939970007236679),(19,16241279009),(30,6752269527285920596103),(34,4888595568657767060404891605606545),(35,1572993),(37,117660227911766),(38,589390329183402365469699661432475378507790),(46,6494024117452704669832),(55,386605299826214757733571640212996262854666),(64,136352395354240),(82,2329632686237818402079537309984024668240984465563009171488),(85,1288114707659669518),(88,8117508750867732578449),(96,2535548817783202240660741470543901),(97,708186330525489717430808944659),(108,2351232),(109,1053945127276535946),(111,8929278094948869767372),(113,64383048328715367900954771),(117,702614320642777113),(123,15503900758),(124,1012654900665982928595003260938),(135,118477903405421912725274630),(137,117658281533526),(144,564567458777234886729130999944),(145,529893349174641869461970944086),(160,163425615864559321056148537350),(169,1085473625216540847),(170,6678442016945235763340),(173,37887480728195765903539943364824760456),(179,576477796478664718),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(189,8855473062466562695215),(193,85772108693537),(194,864774693553692697),(199,626472924439766858985140256943),(201,85771571175457),(202,85771571437601),(203,1080949679992610849),(206,12886081569),(214,72844311567401956903420048),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,1022419930287661190),(224,14905419600110310195234),(225,92918531571846),(226,9298240006262598221958),(227,815237854619844742),(234,194621209362531),(243,10847144907794660253702),(250,1035927981531660455),(251,1035927981128999046),(252,1035927981531652230),(260,12359895043470191624224),(265,8597218666330316988586),(267,576496490189815840),(279,163425616307353245215308726278),(280,10994736874783114616842),(281,10994736881380184383498),(289,129207784300683),(291,8707921672960638042284),(292,8929278091647650201771),(293,1053937981860438154),(294,8633913992795529773222),(303,31738066224965565326655522),(322,14362132566),(324,792729752825872427),(360,9335174030109359808685),(362,8855301946026721869968),(372,1378133375638200343),(373,11289920813158069854226),(374,282270278373146871828672757766),(380,1094477526070542490),(381,1094477525801844870),(382,1089973376620331187),(383,1089971177462849682),(384,3121280),(390,212523165492200682788326650029407069528578917757329434),(410,7707939643711617809718839538794561),(421,74955503988154381854113816),(423,9150454355904878149792),(425,626472622171585122907366809775),(426,7121271971001396330648),(427,8855401009271242760281),(437,9187509991782166741144),(470,1000293334364073782189368819741),(471,2515266397298923014271456770277404),(478,4828285576670432177931104467669742351640838158),(492,12027736546106740891654),(493,14794739153262386675778),(501,38689205287875036433350678),(508,12027664488512367419398),(509,2271877479334687806636249575604240),(515,10551749296938616569873),(523,1121528814205984944),(526,7416487435122425118868),(527,1288114707726852110),(528,9335142493367498858642),(536,1486230763086635018),(537,1486246156249423882),(548,9335137998015349260457),(549,124524082295749764014538784),(550,100949475365906288218857486),(554,6125867125761287662362824324538382),(555,435806883542358030672054009992),(564,1504246261309063238),(565,12322785372643846045710),(566,1504246261309063182),(567,1504246261309030414),(568,1504245711217672206),(574,1089950282312196177),(580,72845344589573134576918664),(587,1522263958689046546),(588,1522279351851835410),(600,1058448728716075162),(602,4612194960923368480800),(608,9335137998015148269772),(612,1139547611097038878),(617,1540279456911474758),(618,1540279456911474710),(619,1540279456911376406),(620,1540278906820018198),(630,247614909629780805311978291224),(631,1121521666105204940),(633,1508731716511252494),(636,1121521666105114777),(638,1117020815256895700),(661,1139536064882999453),(663,7140032177224344669734709418975264),(664,555396320233986056471815483610283811291146),(665,316941969902744220258676195350),(666,316947410622438421332469669935),(667,26296202859679909463449614),(668,4722722284834474115089),(672,105563317608481),(673,12987084341976316444752),(674,76473745654662473696542925),(675,12987084341976316444704),(676,12987084341976316379168),(677,12987084341976047943712),(680,194620672491619),(681,194621209395299),(682,16242262243),(683,15705358563),(684,1859799),(685,1139547057717362845),(702,616566985314505794458559389841),(705,13577312604388663763017),(707,1089933789302071357),(708,1621357445551554600),(714,2353044271366085089298874074783786),(715,1117024664621465800),(716,623996742093032377854448730280),(730,1062978719843696715),(738,36558171682005433899783182154179158156),(742,277331515939561726010775109666),(743,13429788191944845393964),(744,13429788193594314162220),(747,75264524660114467851730974),(748,139103993348301),(753,76171182140358783877128334),(754,136349105905679),(755,1080994218401956012),(756,126449676247070),(757,138554573168781),(766,132503701938349),(782,136355885244596),(784,130307833077937),(787,76171292834334577591214234),(792,1675403390463148084),(793,1675407238955171892),(799,36558171682014199202284711022618157201),(800,1139547061408899245),(801,1117027414004367540),(814,1116998272919207993),(817,11437499272096353927190),(820,152227352245898735853438920788771769869130442695315309354298237000),(824,517250467903342506548398626695164291776578),(829,9335174030109896605774),(833,9335169523761758757043),(834,3473536),(840,576524531696156722),(841,14351864145614343323654),(842,8633913992243559088167),(843,14499438098204019736582),(844,14647012050793696149510),(845,14315123789751604543522),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,1896046233139953702),(850,3481969),(851,576514084792041504),(852,3547451),(853,74962256289190918019350625),(855,3350793),(859,3481873),(860,3514641),(862,5756032705081943482384),(863,3514649),(864,163425616491775641710397349894),(866,3318043),(867,3514653),(868,3383583),(872,3514655),(873,16643530785),(874,14499591230488700059682),(875,14647165183078376472610),(876,14794739135668052885538),(877,1085492868750647441),(878,3539072),(879,869290946692645017),(880,10884029392041627942946),(883,3186987),(886,1139543212648169648),(887,3383599),(890,4722830383870988599310),(892,316946806048744545341571121166),(894,112443752373284640605765714),(897,3383607),(899,132505110683753),(902,3547447),(904,247607352773352924822072737816),(907,3350841),(908,3383611),(909,3416379),(911,12987503193784427610144),(912,108202661326189092844003375),(914,80273610948638),(918,3547457),(919,576491542320398358),(920,16617236416925606785221221818539524102),(921,3187043),(922,14647165200672710262850),(923,117659959230487),(924,14942313105852063088706),(925,15052993570294320398402),(926,215425748266949306274684330001),(929,31737512876698645807292456),(932,40047618158598491807209221849269518476),(934,61357154665405053803905041),(935,3514703),(938,3318099),(940,3383639),(942,3449175),(944,3514711),(946,1499222),(947,307039356319737415769300418588),(949,1035926881885814886),(952,34155991763778151360233489),(953,3285353),(955,1089951383434608754),(958,3449191),(959,3481959),(963,1080962878159519856),(966,2973999),(967,792352656434416219274722344992),(968,3481963),(969,2974031),(974,702641815480746012),(976,1116994424628682904),(977,136349240868998),(978,5792971277609987088524),(979,1053959970750283865),(980,1139543212782485714),(981,3449203),(983,1544798451580682290),(986,1053941280395296874),(988,289712427452832603640900894772),(990,11806479192865622130736),(991,1026942225639637192),(992,10551929453568162258970),(993,4722762847470307696671),(995,576529479565672540),(996,15200693646216236204092),(997,576496490458251296),(998,198094285300860488051325018126),(999,1026919683100868776),(1000,3440768),(1001,96718788228419618752167965),(1002,576493741612089370),(1003,1053937981860438171),(1004,7896044216647773003834),(1007,14161502355),(1008,24181431311140196295327758),(1017,810742502202146832),(1027,810742502202212376),(1028,1089988771796639923),(1045,436884902009831455),(1062,1080969473349263407),(1063,139104597344456),(1079,136902150979737),(1080,139104932995265),(1082,819735405792378934),(1084,4888625268034374978970069171839115),(1086,7084207325725359611937),(1088,80273610948686),(1090,963869287847886934),(1092,80273610948704),(1095,86441406191729420733243409),(1097,8296213655892576140887563882840074),(1099,123617277192009961460531234),(1101,10589007621191241433136),(1103,797207507151290400),(1105,1135006073687965820),(1106,1139544862251368625),(1107,12953518129),(1109,34156139337730741036646417),(1112,1089992070465749194),(1113,1932092074401251350),(1114,2150183023526277184971203076702218),(1115,102816082509963),(1118,114852675792881974466011165),(1136,1819518574713471015),(1196,1089970077414260850),(1206,7121285487298574753916),(1222,8892357570357997478059),(1223,12322934001327489499206),(1224,125359158403281),(1225,11142342353119804121105),(1226,2629919),(1227,16624574910307145563291670),(1228,562985690770702365),(1229,1026940026482163865),(1230,12986944725439260139551),(1231,10589007612394074669088),(1232,279803768724178316658479456278),(1233,111230510033570062058258480),(1234,576514084523606048),(1235,8855473062466563088465),(1236,1080943081916342302),(1237,4722884455657577693222),(1238,1026940026280878283),(1239,4722848400468722704410),(1240,3547423),(1241,1058448728514674830),(1242,11142297321521979711530),(1243,12550619179),(1244,586835264922934209310628372494),(1245,133603213631658),(1246,11806425149669892284448),(1247,3506304),(1248,14206428078128464511811598),(1249,8855301932278463569979),(1250,1058439924568932382),(1251,11142315338119512449038),(1252,8892199938323725557814),(1253,12507189738243388162054),(1254,8892375605098747134086),(1255,1062978716488294539),(1256,14508844018487257410519054),(1257,10551974489564368805902),(1258,139104596893867),(1259,309514328670813196232205615135),(1260,1139543212648366288),(1261,1139543212648317130),(1262,9334921798841869369497),(1263,37782916796570231252451357),(1264,963850593868234838),(1265,114852675792873176225423405),(1266,3514721),(1267,279803768724178326555694850080),(1268,3481935),(1269,93693927983656080322551830),(1270,1085473625417785504),(1271,576524531696025650),(1272,199018785882147),(1273,10551893420373029634070),(1274,3449143),(1275,316941969902739716659048824849),(1276,86322065752122),(1277,2580767),(1278,581900431904289392926215250055),(1279,1085496715766096047),(1280,145657470096019569166547312004427082432546),(1281,1139531664957218976),(1282,3481903),(1283,34154552733070276633559054),(1284,139104933011676),(1285,2629943),(1286,2810167),(1287,1292563883072208918),(1288,16980418780),(1289,1292580927314640918),(1290,26599578080260235488083990),(1291,2547999),(1292,106115221422129),(1293,963870386218524806),(1294,4722830383871055749134),(1295,3547439),(1296,139104597450987),(1297,106114617548960),(1298,139103523545288),(1299,4722722284834474082321),(1300,100059182391311),(1301,3416445),(1302,75263602133733207933354120),(1303,14315123807345938333762),(1304,132504104665263),(1305,2072805),(1306,316932297315451575566598406158),(1307,9187528005075795230806),(1308,16913465473),(1309,16644964481),(1310,576496490458316832),(1311,132504104575136),(1312,26599578080260235488075790),(1313,1425454),(1314,8929061886975671803965),(1315,1053905541636317214),(1316,1139547610761887925),(1317,1053905541636317280),(1318,842269899086766219),(1319,14508844000472858901004302),(1320,11142698173774585741350),(1321,1035945574924869696),(1322,1035930179346415643),(1323,576478346570022926),(1324,1080925489730166817),(1325,132505715417264),(1326,10551893420373096783894),(1327,842261651407437968),(1328,132502963200105),(1329,76171219020309195453202601),(1330,62870636662092568835793031),(1331,12550750259),(1332,65289669010057027776749704),(1333,102816753819802),(1334,7896039728446677811286),(1335,16926990841658739207225358),(1336,16624574905800796888285198),(1337,2028404386284037923462673126735878),(1338,2028404384168011861222355525255174),(1339,2170465435547780508135207559380998),(1340,3416435),(1341,11142315338119445266446),(1342,455612715245090992391564951686),(1343,835670),(1344,136905438937174),(1345,16711041110),(1346,933974),(1347,64684431246904081698046038),(1348,14362001441),(1349,1117021362932006955),(1350,13208332681418425950255),(1351,16242229475),(1352,129207784136843),(1353,1085497266260017296),(1354,1058470166910853254),(1355,1139543212648317098),(1356,106114214764697),(1357,1058448728581857422),(1358,16980344949),(1359,1139544862318485724),(1360,16710811702),(1361,13651108582383788974135),(1362,2040035),(1363,1139536064144818376),(1364,120960373448851),(1365,1139531663749259406),(1366,11585073225236054728730),(1367,3416427),(1368,4340950692645365682779890639568982),(1369,8412616105508497211540),(1370,10470162465),(1371,12953452601),(1372,7181459542),(1373,16980344941),(1374,4722848401019082522671),(1375,1085497268072218825),(1376,1044962122311188519),(1377,131951059804241),(1378,13577871088677286715472),(1379,963870386352775254),(1380,14020088508102268911676),(1381,133605092835482),(1382,13577366650333239574576),(1383,15906463915),(1384,128657626120396),(1385,8338838154005971812416),(1386,8634112159971199967296),(1387,1914056233065988110),(1388,9150454355355659141272),(1389,436884901674221593),(1390,864753257372328000),(1391,6715263390866586460175),(1392,6715398548333900587023),(1393,14094540954),(1394,1089933788899369031),(1395,309504657042854804172140847118),(1396,576514084792107040),(1397,16926990841650492131688462),(1398,11806479192865420607517),(1399,7505387856700126030729720984199195),(1400,1085497268139204777),(1401,13356005721448725102666),(1402,1121528813870252208),(1403,106115221397657),(1404,132502963167313),(1405,134702725243050),(1406,10551803340134145040406),(1407,1052320065237725881219909550128),(1408,26296202859679909463449626),(1409,13577312604388730871887),(1410,61057026490673648194666635),(1411,10588822942266880737311),(1412,3408000),(1413,4722929486155286315037),(1414,576493191252230170),(1415,436899747295928345),(1416,1053940729431351434),(1417,1950088878576943126),(1418,123615100291544634567647238),(1419,111225344855148633803726895),(1420,563012083009585200),(1421,129207784259659),(1422,529893349174641869461971394646),(1423,891425031278863905493223014470),(1424,96718788498638895130804256),(1425,1089988771125354635),(1426,11437373169657520209951),(1427,100949475365906288218857546),(1428,1121528814205984976),(1429,10551893412126692425745),(1430,14764630043),(1431,12322888959833724805134),(1432,576478346570055702),(1434,12953321529),(1435,217903743965704388027491803161),(1436,139102986608851),(1437,9298240006267967611082),(1438,792729753094414482),(1439,8633913996085943459883),(1440,563012083009781840),(1441,139104932823253),(1442,11806479192865622065184),(1443,14764564507),(1444,9335174027361922941128),(1445,8412692696392130568278),(1446,1121502421899804825),(1447,10552235715936553009183),(1448,1085496718383251629),(1449,12550619187),(1450,10551974491763392094230),(1451,55616380669045303061651592),(1452,307042983687456028022492430370),(1453,11806353092076122865689),(1454,132504104468625),(1455,114859759342597481028821024),(1456,117570471175457090184601610),(1457,132506990485680),(1458,1085495067505336465),(1459,139104932823221),(1460,1504253408134668358),(1461,8296332496021207130562548075782162),(1462,1089973926376145066),(1463,132506923581645),(1464,1085473625417711761),(1465,3813882065300745560857892824355396323750723615),(1466,139104396075228),(1467,1630361895557636173),(1468,79172421288017),(1469,124806650757288),(1470,136355885252787),(1471,121509659500722),(1472,12550815901),(1474,247610677466957843638193053736),(1475,4722722293080878473238),(1476,1085494517749383337),(1477,7896026217646251982934),(1478,102815746990219),(1479,129205166907531),(1480,576524531696156754),(1481,108816532138533191453835302),(1482,105563586043937),(1483,1089988771796639931),(1484,8633918497494803005611),(1485,129205167038618),(1486,14765211723),(1487,8929278091646307811466),(1489,125359158263965),(1490,2150183021712667094620374800023562),(1491,55497419007051623021921723318199173186),(1492,132506923409578),(1493,12618090908207934595091),(1494,1080963972637270070),(1495,117269494144196338226946082),(1496,132502963200081),(1497,8892393620597372199057),(1498,10551785325185745502233),(1501,53199119357155448965939336),(1502,122105197422654854925770786),(1503,139104597401773),(1504,9335174022963339559112),(1505,102814673199251),(1506,1121523865061097589),(1507,819754099772031030),(1508,1026931779137937562),(1509,123616834470152191827386402),(1510,10551929453568162258958),(1511,106115221397649),(1512,1139543762806513837),(1513,7121285473553404272764),(1514,16616688715106468934918845048620662790),(1515,1085497268072095913),(1516,13355924648406880313355),(1517,139104395952333),(1518,76473708765688922161709228),(1519,12550750365),(1520,98967590600800),(1521,792729753027223687),(1522,139104932954293),(1523,16926990841650492131713038),(1524,129205167055002),(1525,139104530301109),(1526,576493741612023834),(1527,1950089428668301334),(1528,72846340947973834312122568),(1529,1085463729074946190),(1530,12953452577),(1531,133603213615274),(1532,106114214731921),(1533,106115020095641),(1534,106114483224721),(1535,8117409653533988520083),(1536,1085489020795486384),(1537,12214517814),(1538,819708464468508697),(1539,139102986313901),(1540,65288783476248604570755208),(1541,1040437628540108969),(1542,12550750355),(1543,14362820694),(1544,869296444452053046),(1545,1139536064144801946),(1546,4746653355894328173782950527434919),(1547,1103514961828012178),(1548,13577871061738244931632),(1549,1035883992542601231),(1550,1950085030084952078),(1552,98416425255046),(1553,114852675792886373519163437),(1554,136905438937190),(1555,788210208669253766),(1556,14508844018487257410486286),(1557,1053944573828915243),(1558,2596309379305947784580073947013134),(1559,7895855044022946676817),(1560,139102986379445),(1562,2089335797133173826439968242941962),(1563,13651113095330943262802),(1564,11031603344631304355874),(1565,1612416766616289318),(1567,576487143736950822),(1568,11437499272096421175334),(1569,29922832695026112912244742),(1570,132504104665261),(1571,13060772240176380764199),(1573,8929305058264664907793),(1574,139101778190490),(1575,1089992620221554834),(1576,1035927976296177703),(1577,4722875442959758254112),(1578,11585118260682304167978),(1579,13651113095330943262770),(1580,1121528814205796553),(1581,129207784546474),(1582,9664061455),(1583,12550594707),(1584,111225898279992691517685777),(1585,1080925486374445071),(1586,12617969311018801094687),(1587,106115020071065),(1588,117653515919375),(1590,102265051004955),(1591,1080966175620202523),(1592,1085496717980573866),(1593,121509659500714),(1594,12322934001327489499150),(1595,64682143544355127275266065),(1596,105557411618831),(1597,8929021365024385925136),(1598,24181431311148993462222862),(1599,16980475997),(1600,16979435613),(1601,8412584591307564245127),(1602,68915892971992665942253714),(1603,837768498281513018),(1604,8412526042313250930856),(1605,98967590600734),(1606,842269899086971035),(1607,102816149790890),(1609,6899893028269067665438),(1610,6862977020473640075402),(1611,1139547061408858292),(1612,864790096045736000),(1613,9298244509318241452204),(1614,8486466149785069477952),(1615,1094480267869478976),(1616,101716571013289),(1617,1139539913509036205),(1618,102816753819818),(1619,1139543212648366256),(1620,224308023312483),(1621,128656954572938),(1623,8929066406522781909138),(1624,810742502202245148),(1625,102814673133707),(1626,139104933011692),(1627,819711762869313590),(1628,8486321992267675230262),(1630,1139544862251368620),(1631,76473561182699992212930731),(1632,76473413397078220452782240),(1633,1058470170803527855),(1634,13557522579),(1635,1121502421430042769),(1636,1139542662825058485),(1637,9003105606939358675099),(1638,56523923687580200839815198),(1639,96768768532615),(1640,13355929156955920621615),(1641,139104060473544),(1642,1085496717980590253),(1643,120959836332171),(1644,14295900304),(1645,7302553856236453113800483941245000),(1646,12987016787981905813536),(1647,9335137971074227364009),(1648,1085466478122246174),(1649,65289410570967669760229521),(1650,1139532212565377168),(1651,136902151110825),(1652,255041945181199821217651351566),(1653,12281626654),(1654,136349643120727),(1655,71031291808897980798419078),(1656,136353804386393),(1657,963853889651286094),(1658,23878056036510077672480790),(1659,1089954680358510679),(1660,106115221545133),(1661,96768768655499),(1662,1499166),(1663,1085473625149415454),(1664,1121502422503882782),(1665,9298280541963685331113),(1666,14362230870),(1667,10335526995),(1668,139104395788469),(1669,75263159357832243644145800),(1670,136902150955161),(1671,4722659249284238802973),(1672,100949106403997718168330257),(1673,1582191371073917348503010435743750),(1674,9150454355355390812312),(1675,138548935098401),(1676,13208386729564038815782),(1677,8744810635517526139046),(1678,130305752514731),(1679,16616688715104353277841031299877453839),(1680,12885540897),(1681,53331750010897),(1682,108202698242195238399959087),(1683,96768767614991),(1684,16175112368),(1685,614091105974070521880817033383),(1686,131947905556510),(1687,106114684551225),(1688,9298240006267967209642),(1689,8412584591307564245134),(1690,136351522848936),(1691,139102315061402),(1692,1062978719844114587),(1693,129205167063215),(1694,75264524651110567131840598),(1695,995384038738034832),(1696,54408192786748712834834463),(1697,1053945129088696492),(1698,1053945129424298158),(1699,132504104657065),(1701,8412557571359201657000),(1702,1035933474257379361),(1703,819684821075894287),(1704,129205167055005),(1705,842269348122673182),(1706,1121530462130864233),(1707,106115221545129),(1708,136902151102633),(1710,123615100178952994481725446),(1711,120959836577949),(1712,1085463728873414798),(1713,8670811983992216232071),(1714,129758144053323),(1715,9298249013467222294733),(1716,153824247165813226898073070772647151149090),(1717,6457018031068129869854),(1718,6494042126903478927390),(1719,1139547059328016539),(1720,203417369329699),(1721,9298240006267967250602),(1722,1080943078694838302),(1723,14094123083),(1724,11437499272096421175318),(1725,8375664084311025746090),(1726,102816082665619),(1727,1026919682631098536),(1728,98967590600782),(1729,8892199934474763706503),(1730,1035927975088218151),(1731,963872585039691799),(1732,10201727009),(1733,9298239962829606887517),(1734,1630433370859986986),(1735,1117019163639275559),(1736,28455182449),(1737,11437373169657520111647),(1738,3367548648892260790728930442054176270729756678),(1739,11585037196439035723823),(1740,10551803352778528759833),(1741,12886179873),(1743,6442835983),(1744,96718788444595699669393440),(1745,11437247068317056942099),(1746,777516413555760094553181634604),(1747,12322861933837510909966),(1748,968367938397724810),(1750,100949106403997718168084494),(1751,136902151151776),(1752,109412398870107956040917039),(1753,106114617442449),(1754,8929093428119875035250),(1755,792729753027199111),(1756,963849490866233359),(1757,3383424),(1759,117655328178257),(1761,122408351372412926619615298),(1762,1010193227901060127682560852034),(1763,1630397080600928330),(1764,747805852612901954708832616486),(1765,123315045737123898500644930),(1766,222109000056931),(1767,106393367841511005443768352),(1770,10847144907794660253719),(1771,8892294512816187121750),(1772,122406174417886809864421391),(1773,7896048723000072126550),(1775,133605428256915),(1776,112443752373284640605503538),(1777,963826950878076999),(1778,1914089222441812010),(1780,562985691509030944),(1781,117570471193471488694116358),(1782,562985691509047338),(1783,623997044324487282614945054891),(1784,563012083009732650),(1785,8892294512816187367510),(1786,1067478468093370536),(1787,770184260119650354),(1788,16309207126),(1789,503638508409663170661393010583121042931746),(1790,132504104591520),(1791,64684652625860011387723862),(1792,11142099159290017587238),(1793,96768768655375),(1794,963832448436281361),(1795,20771215915288153484462606280588328994),(1796,963849490866102287),(1797,7896075754493575372886),(1798,911188551168264713993539944465),(1800,963817601337778187),(1801,1026923531458674856),(1802,64682254103192692712488977),(1803,96768768688143),(1804,6288294709540321106910483858055195),(1805,64681700700870481425940497),(1806,16616688732437931716369072554770653190),(1807,174245343079359018887799839951105105870879),(1808,139104060121269),(1809,16980476061),(1810,19109680895795185690677187267669344262),(1811,65289410679054060817121425),(1812,1085497268072161425),(1813,13429788193594314154028),(1814,1085494517279621265),(1815,76473745654671270527770769),(1816,4722884455657577725994),(1817,123323641973908741550309414),(1818,59485224696296469153607600217912557602),(1819,15385071005063971299375),(1820,16616688747293212372292601788047179791),(1821,65288746582760457151651976),(1822,106394622359736648907587616),(1823,136341522358287),(1824,102816082534539),(1825,12987624782728029503520),(1826,136342596214799),(1828,75264229273503114548084790),(1829,188022327369750),(1830,3288653839),(1831,215418191336774992334095114254),(1832,96718788228417418722279441),(1833,127243242985119502345625647),(1834,960671696029278924051612762146),(1835,1602473784304346536324238242103311),(1836,106394770402125176441151520),(1837,1053939631262097546),(1838,599233709660938544266187636774),(1839,16913399937),(1840,1116992773347090489),(1841,1135039063197065312),(1842,1085496717980688557),(1843,1089977221353717857),(1844,508942496047685664),(1845,16617053857906804222867422093791944710),(1846,9335119933581074186256),(1847,599233708074473546525510582444),(1848,626472622208528154501192302766),(1849,1085468127255675049),(1850,9298239962829606625341),(1851,123314123386407213708361757),(1853,102815948292235),(1854,8117346603139205382289),(1855,20771215915288153484462613428554760226),(1856,1103507265045233832),(1857,7859033637662647066764),(1858,55617266144289887205113992),(1859,8117382631936224346265),(1860,139104396075101),(1861,65288783476248604570755222),(1862,139102986346675),(1863,125906967076897),(1864,4722884429816101527578),(1865,8154420235271450837128),(1866,13208332681419566997542),(1867,133603213615258),(1868,68915671633582329186009230),(1869,1135039063197065294),(1870,96768768434215),(1872,1090001416717254861),(1873,11437823592292419944470),(1874,120959836307539),(1875,16175112400),(1876,120960708993171),(1877,1026919682966642856),(1878,6862891410292029530143),(1879,108203104088588605979025455),(1880,1053948423999193194),(1881,102258474082319),(1882,1139544862251368629),(1883,123616354679158742884614178),(1884,8855491099955487432747),(1885,1080963428250927248),(1886,1085473625417654417),(1887,1134975281120272399),(1888,708160039082574644748722233403),(1889,120960373588107),(1890,7895855029178331422735),(1891,1080925486374330383),(1892,1058457524204880006),(1893,1121499123767738538),(1894,72542633411202530060918817),(1895,864774697848676383),(1896,83569393803297),(1897,15680196381248863199246),(1898,869291496448434329),(1899,85772108308513),(1900,9335137998015349399721),(1901,188030850195478),(1902,56220806572717846978355222),(1903,8855473044873370263623),(1904,106114751733806),(1906,1121502421430018193),(1907,869295894964707473),(1908,1139543212648317083),(1909,106394622792082213135155232),(1910,128655746220065),(1911,1085473625350676640),(1912,8486186877131357364311),(1913,869295894763405457),(1914,67963271972527425215304686119762018336),(1915,132504104444049),(1916,255042247670909129261354000398),(1917,76473450479738993033724076),(1918,626472622208528154501460738222),(1919,7121240442505469853848),(1920,106114483200145),(1921,1089950282312065105),(1922,72846414644858892733243558),(1923,9298212957725321977899),(1924,1010193227901060130431339872281),(1925,11584825526706189361181),(1926,96768164479022),(1927,1000289707586574404256400736290),(1928,12953518113),(1929,8855504605810728960144),(1930,1360166255524700202),(1931,106115221364881),(1932,111225787599529899735777297),(1933,4722929496602325114972),(1934,684572983964139535),(1935,11585118260681968443421),(1936,4665484102185996188910452897660942),(1937,9297807599670978142223),(1938,1121528811319795872),(1939,76169447853639547732762748),(1940,1085463728604979342),(1941,16926990787607296603275286),(1942,1085494517279613073),(1943,65289927079803932852248712),(1944,1139543212648112304),(1945,96718788444595699669467183),(1946,475421870977296535680889659425),(1948,1117025211692515505),(1949,1117021362125758507),(1950,9335137996364538454189),(1951,72846414752945283790135462),(1952,106114617417873),(1953,792356585258758943291015036960),(1954,594280738806801738289658585130),(1955,8486322008206566809616),(1956,69520318997290987234385962),(1957,8966144543353965183130),(1958,1094477524124123270),(1959,284752505349182113926925770781),(1960,16912490574),(1961,842269349062525062),(1963,8855473083357954695207),(1964,195611453197918226425913270294),(1965,195611453197918226425913270297),(1966,255039526444008785631066185753),(1967,1139543212648333512),(1968,139104396075208),(1969,1932092624492609558),(1970,12618036865013211848726),(1971,450656116691009473866453155854),(1972,1035927981128999055),(1973,75264044855604722401665196),(1974,75264561364439886183399594),(1975,64684431242410379890196566),(1976,10551893412126692392977),(1977,123314123386405014953541657),(1978,1089933785140813839),(1979,133048557756431),(1980,1090003058870198353),(1981,12322785372643577421855),(1982,673473537104535523494402834440),(1983,76472970706730803797328012),(1985,10551803340134145040398),(1986,1012654900665982928595003195398),(1987,17678365996683880259305353872605144617234569127132264407351302),(1988,139104395558942),(1989,14508844018487257410486289),(1990,10589007612393806233632),(1991,2596428233035990418629316967653398),(1992,11142090152090762821673),(1993,1117021358166696035),(2000,9187505471138766872729),(2002,1089973926577488042),(2004,8855274888140710928435),(2010,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c027830717a9 0x1c340ba832f0662 0x152429987751362 0xefc12c81630a22) (w 0x6c36045338786 0x5d40b8832f0662 0x14cc39386c90e06 0x85407980bb08e6)) (q (w 0x24dc0988129067a 0x231c544890f1106 0x24d40cf815106e2 0x23e4023804103f6) (w 0x216c563804b1532 0x48e09184e1163a 0x3a456381cb1715 0x138457441238246))) (q (q (w 0x29ac0b18c090a22 0xbfc076804b1512 0x24d449c83891e96 0x48c0cf8db3008e) (w 0x44c01d80050096 0xe2c5438f6e8a67 0x48c08985331c82 0xcf44f345338096)) (q (w 0x3a473d89e08d83 0x44c025807502be 0x1cc54349e7833e 0x44c44280ed02be) (w 0x279c0258123033e 0x2214685894293cf 0x58c0af845b00ea 0xec0cf81130246)))) (q (q (q (w 0x26844904a8793ce 0x5943a48511127e 0x2a1c076888500ea 0x24d4544893901e6) (w 0x44c456812310b6 0x23e23a4c19f0a66 0x4bc49f89210d82 0x14444c886db0586)) (q (w 0x1d40b280b50166 0x24e407780ed110a 0x2d2a360c19f1512 0x58c0af812908b6) (w 0x279c01d87490d82 0x22b409189351272 0x44e0cf85330226 0xb46ed8bc3022d))) (q (q (w 0x26fa22dc1130096 0x11c574453393ca 0x4a4093835d09c2 0x144403a80a7110a) (w 0x67c544816302be 0x116c0898123126a 0x11cc23c8ab0814f 0x2f436d893e88b7)) (q (w 0x1dd40268291053e 0x22b4490845b0a92 0x220c49b803b013a 0x1fc5448939121e) (w 0x116c65989e088b7 0x1444780804711f2 0x3b4442807502ca 0x2b1c05380ef01d2))))) (q (q (q (q (w 0x24d4091885b0226 0x204c053c04b033e 0x8d41588c8e8227 0x116e01884028247) (w 0x1a12360c35f0791 0x36ec3e447498f22 0x2c623e4c5bb0d0e 0xa1a4f3c93d1b7e)) (q (w 0x7e2543c28b1ed2 0x31a445641f9805e 0x2ac678485489533 0x3c840b9813716c1) (w 0x2a24487888310b6 0xe9c34d8ac7918e 0x204c36880a7106e 0xd141a1833f0dee))) (q (q (w 0xa7c503827d146a 0x220c49b804711f2 0x231c0f0856f1512 0x229c7904b1d915a) (w 0x2c741e581a50e6e 0x2a64456856f1512 0x83420c8038914f 0x1ae42438f7d0df2)) (q (w 0x1a34150827d0dee 0x1b4456386ad126a 0x41c0f0827d0dee 0xa8454c8f2101f6) (w 0x15bc45688a70fda 0xe642d88c71512 0x281c51a8e050029 0x20dc57b804711f2)))) (q (q (q (w 0x216c79087370072 0x2a244878883126e 0x1bdc36886b90ade 0x229c3f682a104fa) (w 0x2a6445688c703c2 0x2446ae8dc4802b 0x44a01cc41109d2 0x266410b8837068a)) (q (w 0xbfa089c8c71512 0x54142420d81c2 0x10662438548802b 0x1a3c356c29f042d) (w 0x22b400a833d0d73 0x6945fe46f99512 0x193410f8fa4914f 0x545448f211852))) (q (q (w 0x1fb41508db90096 0x99464b4a07915a 0xd9c4a14a359f4a 0x1cdc7ac89209533) (w 0x193449d81e11532 0xcf445688c71512 0x2b1e37c88f9002a 0x2cc4353803915d1)) (q (w 0x20dc49a868d14ae 0x35fc3408f010a22 0x250c1b2835f1bea 0x24dc4098737140e) (w 0x24e4544890f1106 0x545638fa5115a 0xe602586f911f2 0xd9c1ae8a3512d9)))))) (q (q (q (q (q (w 0x199c00a8ac70072 0xe602586f911f2 0x98c1348cb51f49 0xe601c885a8df3) (w 0x3d62503c35d1bfd 0x231c544885b0e6e 0x2a6654c8014958f 0x9d442d873714ad)) (q (w 0x2a644a286871512 0x279a58ec039115a 0xd941af8d7f047a 0x193458e8fa51286) (w 0x24e446381e11276 0xe44a28015115a 0x2b1c49049e78096 0xcf44568a9913ce))) (q (q (w 0x1ab447c49e7802a 0xe44a2868713ce 0x2a244568015067a 0xe623c854a802b) (w 0x1ab654484e1126a 0x36ea4f3caa50b61 0x2a946984a99808e 0x2c760e78b6c958f)) (q (w 0x542f68241158e 0x30ea563c9430096 0x2cce3328a7f1572 0x7042098dc31269) (w 0xed41d485f90bee 0x2ccc3158f1b0ce6 0x24f42dd87d10efa 0x243c4418937158e)))) (q (q (q (w 0xd0c4a1833d008e 0x1e7c47c88c7067e 0x18344a28a990f8a 0x1ab44904ac79a0a) (w 0x2a643b68047158e 0x26ac323893a8d5b 0x9745e5879b0b9e 0x10542068b030bf6)) (q (w 0x248423c854b09da 0x220c49b85150a32 0x1e7c19f8a89121e 0x2a643b686ad0cce) (w 0x23e446383451a0a 0x24d46e780471286 0x20dc54c876d1512 0xebc1308e0c8b9f))) (q (q (w 0x29c3f682ab0782 0x1ab433385cf02a2 0x204c54c87270f3e 0x24dc1a28343067e) (w 0xdc44638a891106 0x173e47c80470096 0xebc3e883070d45 0xefc1e182590552)) (q (w 0x24dc0a88dbb0e4e 0x199c1b88a891106 0x5cc7088b608d47 0x2a24487888310b6) (w 0xcc416b83890266 0x26fc4fa86d1065a 0xe8c154869b0fa2 0x1c9c1df83c304b2))))) (q (q (q (q (w 0x20dc5448883126e 0x11c47c85cf0d46 0x11c6dd804b118e 0xcc405387368d47) (w 0xaac38688370fda 0x1c9c10b86dd15da 0x173c35189451b76 0x231c544804711f2)) (q (w 0x1a8e70587368b9f 0x1fb4356c1a51b65 0x106254cca8918ee 0x1fb44d1c4871346) (w 0x27741e48291057a 0x2a644a28387046a 0x1a8c41b8737126a 0x12c196833105ae))) (q (q (w 0x173c00a88c71512 0x1a1435287d113ea 0x250a351c9bf13ca 0xadc563c8850c76) (w 0x33e42f683c9197a 0x30bc5664b33867a 0x25141e48291057a 0x24d419e893d1666)) (q (w 0x5434286a50d46 0x1a3449a46a38b9e 0x29b2351c6a31667 0xf2c1e68a231982) (w 0x2a2470a885a94db 0xaf43f68be90266 0x1a8c5998241191e 0x173e2e7804b002a)))) (q (q (q (w 0x1fb40998e1b10b5 0x90414382bd17d2 0x75c02580151512 0x69470446a38b9e) (w 0x20dc54c894514da 0x1b4439b81731c16 0x216c59989bf1662 0x12c00a85ed1512)) (q (w 0x380c5f34a6d8266 0xf2419e8a071026 0x231c5448f4b056e 0xb5c2e781d71272) (w 0x29b41c582350712 0x281e42d804b002a 0xc645ee8d591afd 0x3a9254cc235197a))) (q (q (w 0x153c1424b4b8a22 0x2a644a285bb0b46 0x250459986850f22 0xe241c5821f140e) (w 0x542f6893914da 0x1a8e351893d0096 0x20dc4a2851b0669 0x24ec3158c56866b)) (q (w 0x166c0e48647197a 0x85c2f98548940f 0x281c34083250a22 0x8d42d188850b72) (w 0x231c5448b6d043e 0x23e42e780150bda 0x1f443d586850f22 0x250435180470096))))))) (q (q (q (q (q (q (w 0x73c31d8cbc940f 0x29b455c8a0694db 0x281e32285ed0b36 0x152a558cab1161d) (w 0x250a55cc48309d6 0x3c62503c76d140e 0x2ae40524b0f8556 0x3bd415482a51562)) (q (w 0x29c409834515b6 0xcd42dd8b0f0fda 0x220c49b8a07128a 0x17b44638a89121e) (w 0x1a8c47c80470b9e 0x1e7c3b687270b36 0x11c6dd89350f8a 0x2d9c76540a58d46))) (q (q (w 0x29449e804b0482 0x2a946b94335802a 0x75c12082870bda 0x542e780a5127a) (w 0x140c5f445cf8096 0xcd455282410b6e 0x24f402580150b9e 0x19f200ac943014a)) (q (w 0x90454b40a595f6 0x173e7108c96866b 0xa342bf841b08b5 0x7b62c781ed1712) (w 0x16e45f28d3d0c09 0x116e10f82350b46 0x204c351c4f90cc9 0x12c22d8c8e940f)))) (q (q (q (w 0x21c402386850f22 0x281a22dc015127e 0xcf41a285dd0bfe 0x37cc1e1863b17ca) (w 0x36ec393845b0522 0x231c544893b0a9e 0x23e4023893d1272 0x191c00a893f10e2)) (q (w 0x12c4a083351286 0x29fa19ac015127e 0x2b454a445b8ade 0x32843048c9b079e) (w 0x84c14581c91b06 0x204a503c2bf150e 0x199449a84f915b6 0x16c46528afb0bfe))) (q (q (w 0x37cc148893918b6 0x2ae61928b929563 0xd0c44b86150f16 0x85c3e5877f0f56) (w 0x24f42a786850fa2 0x24ec5448883126e 0x2c3c1208ab0961f 0x2cce4a1893f0522)) (q (w 0x11b45c1c74f137d 0x16dc239842d1242 0xa2c681860900fe 0x5449f8a870426) (w 0xcac0ba885a9717 0x1eac2bb86151c9a 0x1f442c089b10efe 0x2c3c2a786dd0d0a))))) (q (q (q (q (w 0x90411a893d1936 0x11c47c8b331716 0x12c4a088c71512 0xcd44a28015127e) (w 0x2c3e4a1845b1276 0x2cce11a8f6b0791 0x281e50382bf1272 0x24fc0258943161e)) (q (w 0x2c3e22d8335002a 0x5449f8a070095 0x1a846f1873a940f 0x168c0ee85c30b82) (w 0x1dfc3c885750aee 0x326c2a786850b02 0x87c1208235127a 0x220c49b804b1716))) (q (q (w 0x5449f88c7121e 0x11c316862f1276 0x17064a28943140e 0x1f2c3c8866b0b45) (w 0x90449e854f0d0a 0x2e2e49d8a89043e 0x19ac2d08b850b45 0x85c3e587910686)) (q (w 0x2ac449e854f0d0a 0x23e42e082911716 0x18bc4a18a07008e 0x251422d893b161e) (w 0x231c5448937066a 0x5449f804b06e2 0x2a3a19ac26f1282 0x19f207bc33501ee)))) (q (q (q (w 0x5449f85d3158e 0x17064388942866b 0x2d6a22dc45b151d 0x204c1a28f73112e) (w 0x145c28d8837014e 0x231c4878883126e 0x25145a18942814f 0x22b414c80a7140f)) (q (w 0x24fc49a89390db6 0x281a053c511002a 0x36ec39380a70226 0x1a9c28889390db6) (w 0x5449f8935134a 0x29e07b84731512 0x21c45e889dd19e1 0x52c0584a078792))) (q (q (w 0x281c4a2851b106e 0x144405388f9059e 0x12c49a86a7134a 0x11cc00a893f1512) (w 0xe24404850c814f 0x144428d88370296 0x2a2449a8cd90d4e 0x11b4216894508e6)) (q (w 0x26fc3a787ed0112 0x31fa058c92108e6 0x24d450386a70c02 0x11cc49f8a890162) (w 0x1806560893a8163 0xa747288adb002d 0x2c439d88f90d5e 0x26942568441081a)))))) (q (q (q (q (q (w 0x11b423789350d4e 0x1d3c05387ed0112 0x26fc39386b50eda 0x24dc02589211b76) (w 0x544638a89121e 0x5e23980f7115a 0x276411e82190669 0x24fc0258a970dda)) (q (w 0x9ea053c45b002a 0xa4416780b19d8a 0xf241af8942866b 0x86c1e446af910a) (w 0xcd430486af8d5e 0xda19ac6dd143e 0xd1407988130076 0xb944f0832d0666))) (q (q (w 0xa4c3f68c43017e 0x23c04a80890532 0xc0c13c857700fe 0x78437a840103ea) (w 0x28dc2c58591110a 0x231c2c089430b26 0x287c4a08015127e 0x1a143bf86dd0e1a)) (q (w 0x23e407b88ad1242 0x2c608980b083eb 0x23e40fa86090522 0x87c122823d066a) (w 0x251400a893f0096 0x22b436e8a1f014e 0xcd600b892101ee 0x2c607b80b11159)))) (q (q (q (w 0xa44304843903e9 0x287c05389450162 0x31c400b89210dba 0xcd42db8015127e) (w 0xcb2058c8f908b6 0x1f1c33b860f076a 0x2ef42368739088a 0x1c346dd87c504e6)) (q (w 0x7d64df874f0dba 0x7d40898ec51439 0x15e42bb84a507da 0x22140f083e70606) (w 0x250c2c98a370b22 0x243c44189370b02 0x5449f8939118e 0x22b4342877f1282))) (q (q (w 0x7d647c894501ee 0x1fb4044804d10b5 0x44e30482910226 0x24dc47c80b103ea) (w 0x2514544890f1106 0x3dc45686dd014e 0x24fc63880171242 0x16dc2168c5b002a)) (q (w 0x116c19a85b10b72 0x2c62ff86ae814f 0xfa413e8a1d0c01 0x2d9476241f588e2) (w 0x2c4304829103ea 0x16dc2d8842d014e 0x287c3a7833518e2 0x24fc46386dd137e))))) (q (q (q (q (w 0x248400b845b002a 0xa12053c0f7115a 0x7d63f68089143a 0x24fc4638291059e) (w 0xa1607b88ad002a 0x2c40e7826516d9 0x24fc14286090c0e 0x12c4908017002a)) (q (w 0x11642ff86a28097 0x2c65b3863b17ca 0x204c0588dd703e9 0x85c4a1833d068a) (w 0x24fc49c8a890522 0x163468488848163 0x177c757893b1712 0x2c430486070b02))) (q (q (w 0x250400a893f118e 0x1a143bf893d002e 0x3dc4568921014e 0x250a058c04b11f2) (w 0x231c2c08eaf146e 0x1dfc4568941002a 0x251408980f70d0a 0x1b7402588f90162)) (q (w 0x24dc49080a7127a 0x24fc544890f1106 0x5c07b88ad002a 0x12e3448934802f) (w 0x329453585d30fad 0x17044a240a79c42 0x11c00a893f0096 0x5ca00acdf9002e)))) (q (q (q (w 0xd74518401781b2 0x2c618086768097 0x14400c822514e9 0x1b44598817306fe) (w 0x3de584871b137e 0x44e27184e50e75 0x3aaa0fac0870f99 0xa161e683cb042a)) (q (w 0x15fa180c87111b1 0x1a9a19ac64d0aaa 0x36da200c6890a36 0x3d8c4df445b8576) (w 0x3dfa2e0c3f1094b 0x29d2057c043015e 0x81400982590622 0x47c1e180c3023a))) (q (q (w 0xe5c058401382ea 0x12042428a2e8163 0x4760bf87d28187 0x20208fc339071d) (w 0x192c4c142059476 0xce64ca8b2a8623 0xefa242ccc917b9 0x6344a740138026)) (q (w 0x1a8e0238b088c03 0x169a357c17f1331 0x9c5e646b58e92 0x23ea3a4c8d510d2) (w 0x187c1c447c79d9e 0x1f4e58986dc8f9b 0x290a3ebc64512a5 0x192c04047ed856a)))))))) (q (q (q (q (q (q (q (w 0x1f5e3eb89509013 0x204e2c081d71e7d 0x290a441c48f0a09 0xb8c58648ad950e) (w 0x9e614f8278918f 0x3c7a1ffc3ff0afd 0x28346bc492193f6 0x16a41c3493789ae)) (q (w 0x186c31185570cfa 0x130433d461b8c9a 0x35e45058b208c47 0xf5c2d089169273) (w 0x129c24c499587a6 0x18c24ccc4d709b2 0xe5c05886730966 0x5ca318cdbb0f8a))) (q (q (w 0xcfc1a183931c3a 0x85c3e589b1020e 0xecc02386dd14ae 0xdf41c8869a93b3) (w 0x39524f0c16f16c2 0x2784598872f1bd6 0x11c36e86a914e6 0x23404989e18766)) (q (w 0xf0c4ec83930686 0x11c6dd87270782 0x16c03e49d98766 0x5343ef8caa80b7) (w 0x149c6af47df8012 0x281e0cf8ce293f7 0x31f2505c28f1485 0x83c4d94a0d843e)))) (q (q (q (w 0x199251bc2410516 0xaec4c04a7589c2 0xf2c18a82849563 0x4ac21487be9583) (w 0x50c0af4429824e 0x2b1e04b84708f7f 0xcc2587c085149d 0x69405e4b13868a)) (q (w 0x42c5098bcc9687 0x2d6e4c88c009427 0xa1c5c2c2b50f9d 0x1a425c5c2ef1ce6) (w 0x1ebc26a46918a9e 0x24d477c88148f5f 0x217249ac94b10ba 0x1f725d0c8670d1a))) (q (q (w 0x2cda5dbc86718c2 0x206a59bc3f1030e 0x2ee6431894b030e 0x150440a818510b9) (w 0x292e525894a830b 0x1d745748d0709a9 0xa7c5664bc38fa2 0x300602389be97ab)) (q (w 0x2f02604c357129d 0x39d41e043e387c6 0x25c4314bc1920a 0x30be7478948983f) (w 0x30ce5618b79129d 0x16c261dc55b034d 0x3f40ba4c3d8482 0x24c44388f509893))))) (q (q (q (q (w 0x3186344886c98af 0x35fa12fc41304bd 0x135a634c21114d6 0xa2a635c4e701fe) (w 0x31cc7464b339666 0x18d44524c71870e 0x24864908afc98ef 0x200441b80851891)) (q (w 0x248a3edc8270fb6 0x202441bc92d0d1a 0x361c7c187da9893 0x28e404047db82ea) (w 0x3bbc51f834e98ff 0x194477e434f90e2 0x2022648c8710caa 0x241a404cc4918ae))) (q (q (w 0x11c48189010d22 0x2f6e2918bda8d23 0x31260a6814f0eed 0x213e1ef8639109d) (w 0x182264dc2c10c11 0x7bc5214ca18b26 0x2dc01d81a8995b 0x15ac6fa40b78172)) (q (w 0x9f414f8eb89967 0x34dc6cd4cbb84fe 0x21540be87e69993 0x11a0c9c1931062) (w 0x21c433d4ce39cce 0x315e62b80468cf7 0x3682590c68b1641 0x1a3420c468f8d1e)))) (q (q (q (w 0xd3e1a780468833 0xe2427c3e5109d 0x116475040398d1a 0x112e346844a9a0b) (w 0x3b2a06dc00901b5 0x34a45ad4d3d8c96 0x334e5198cd296b7 0x27da6a4c5d91acd)) (q (w 0x6c45d249f78316 0x30b60bf8c2c974b 0x24e2053c1cf014d 0x21c431149398d16) (w 0x2c2e3448b0a8c47 0x15f2022c3df0089 0x1a347c7457d833e 0x1cc61ea87309ab7))) (q (q (w 0x7b231fc19f0c7d 0xf5471241ed8576 0x2f060238bc09acf 0x2a6243cc19f10f1) (w 0x1a247c34a998482 0xecc02383c09b07 0x5d436487271b0f 0x36860238e5c9b3b)) (q (w 0x314a058c68b0161 0x122c022468b8d1a 0x21e60a48878808b 0x28d2629c0471e91) (w 0xd740034a35839e 0x25c5214dab86c6 0x1f363e686289b73 0xe2433f861b1995)))))) (q (q (q (q (q (w 0x70e0a681c29997 0x308a6dec10b1ec9 0x19541a94c23873e 0x38dc3a5435398fe) (w 0x153c5498d110b72 0x19444c38bdb0eca 0x32444be865512ea 0x23c44b483531176)) (q (w 0x1ff44048c7f12a6 0x1d3c68887648e97 0x1d2c148827b0dee 0x254c40485e50ffa) (w 0x23c479d88bb12ea 0x31fc4b483531922 0x1bfc157474b8caa 0xe740ed86d78dae))) (q (q (w 0xdfc1c0827f060e 0x1b2c367871b140a 0x4e404b8f8313a2 0x2840d1886b108e) (w 0x23c46488f3b0e96 0x259c44e88090766 0x5e432a89750bda 0x22ec63f8081069e)) (q (w 0x1902040c96906a6 0x2a3c774434f8ca2 0x352c3288d450712 0x2046a3834f1a6a) (w 0x25a463f865506a6 0x28cc7094081840a 0x2063258080840b 0x21b21a7c1e91485)))) (q (q (q (w 0x16ec4ef43539e46 0x3ac40a437f88f2 0x3a343e740eb9dae 0x1d2e10d836c8dff) (w 0x4b409581a50091 0x20260d08a228f9f 0x27a45dc239150d 0x217204fc0050012)) (q (w 0x11ec35349df98c2 0xc141764c618316 0x5e40b28d9a98ff 0x351636989089923) (w 0x2b163408ac50791 0x177436d841b0919 0x260a246c6050c12 0x25b46ab4d478d16))) (q (q (w 0x14cc7754d578392 0x11b463a8b788a67 0x1e4e3c9846c9b7f 0x2d5a6e0cf8d02e5) (w 0x266c7974dc58222 0xaae15587ca9b9f 0x1fba631cc6310cd 0xaec5c24dd19ee2)) (q (w 0x374e1f884d2970b 0x313e2858c4f0a1d 0x375e6c48c671569 0x24b21d6c30b0759) (w 0x42c4314ddb9dbe 0x7845054ddd919e 0x26445f84de383ae 0x3b342a14bf1897e))))) (q (q (q (q (w 0x2b744824de78a8e 0x37ce049817495bb 0x32826fac47911d9 0xf4c5d34ca18576) (w 0x37fe2348df98882 0x25c2701c10b15f9 0x3772702c92d19d2 0x13542698c65196e)) (q (w 0x372a269c4d30bd2 0x32de2a3854b08ee 0x11e46e589e30559 0x9445d242ad88ee) (w 0x278e1be837b00aa 0x55a186c4110619 0x1aec35080e704b6 0x322a073c3db0e76))) (q (q (w 0x6120abc2b30572 0x2ffa12dc1791b66 0x21aa35dc0e90a4e 0x191c435436986d2) (w 0x13842e08863174b 0x371409880f310b6 0x11c020836916ae 0x5e45fc8d9b01d2)) (q (w 0x27404d872510b2 0x844090816286d3 0x3334146814301d2 0x55c02080bb10c2) (w 0x5e45fc8d9b06d2 0xda676b885c8243 0x48612d81cb0241 0x216e0bc8db31b35)))) (q (q (q (w 0xe1c39289fd1ae5 0x2e3c60682c102ae 0xdc413789c51a76 0x14fe29f885c93fb) (w 0xeec1db8b191592 0x27d409380f3065e 0x2c243e8803b1456 0xbcc18a88510e4a)) (q (w 0x11c0bc82d705de 0x219c5c080ed10aa 0x219443681791b66 0x96c42d8e4113fa) (w 0xbcc6b6842885df 0xe24535816300ee 0xbbc160814b02be 0x96c430817901da))) (q (q (w 0x178a0afc85b1c82 0x9b46be85fd1ad6 0x55c645823500ea 0x27f40bc8e4102be) (w 0x1efa0afc85b0242 0x29b443542ef81d2 0x49c0198d628bc7 0x27146068ca50e4a)) (q (w 0x2bc2f1837104de 0x3b472088610582 0x32f418c8b80815f 0x45a2f1cd3b039e) (w 0x38ec53286bb1b52 0x2d6c36d8043140e 0x3b443085290a56 0x1c9436d8a64822f))))))) (q (q (q (q (q (q (w 0x45c33f8bff0c7a 0x3b405785e3191e 0x2eea057ce4110c2 0x35f4392809d0076) (w 0x390405781571916 0x96c090885b02be 0x87c6b240af82f2 0x2241508ce8822f)) (q (w 0x55e04386bc8243 0x57e34289e908e1 0x96e097831b0251 0x2afa02dc05b0175) (w 0xe5447b431b8bbe 0x2cac3f14529906a 0x42c368852b918a 0x2fb22f1cb31137e))) (q (q (w 0x2adc6bc46bb8452 0x13235ec6cd13ea 0x11c42687f90312 0x241444a895f1232) (w 0x213614f85f88f7f 0x254a011c0230ae9 0x39da42dc9311a8e 0x27162a4899d09ca)) (q (w 0xe241c582f50509 0x2ebc700869a93fb 0x1bd255bc33f0686 0x368a5abc227011e) (w 0x111c2d04b8f820a 0x7fc2bb4bbb887e 0x153c4744bff8416 0x32e44684ccd91d6)))) (q (q (q (w 0x21c76986ce9973 0x26d26a3cf7108f6 0x1e2c2c44d658452 0x35ae3a784708b13) (w 0x1bd43e8859f1ca5 0x2e0e1f88b8308e2 0x57e0238c9d02bd 0x12c264ec6eb0465)) (q (w 0x10342a14d6d85f6 0x27a44f2816b08de 0x11dc34289bf0d4e 0x10b42a68ad28a87) (w 0x23e40af857b1706 0x1dfc47b864f193e 0x87c0f0856f0d0a 0x3682569c0470dea))) (q (q (w 0x132c1f8815f1636 0x24220afc56f151e 0x87c0af88f90c92 0x11c47b86f515a6) (w 0x194c4808c7903c2 0x16da0afc6571182 0xa324dcc5af1372 0x6644d24ad39a56)) (q (w 0x214026419988f6 0x3b1c3fc4b1b853a 0x180630088669707 0x255258dcb1b0db9) (w 0x327e471894f096a 0x5921a8c3511d09 0x1e603c826d08b2 0x116602386891d61))))) (q (q (q (q (w 0x3ada16ac1cb05a9 0x34ae33985f90616 0x271c4da8dd91b99 0x1bd40ea4d7d8452) (w 0x1a6c0e087331bb2 0x36c46be82970536 0x3bc44a541d58452 0x1c1e23987069afb)) (q (w 0x2f2c30787bb0c61 0x16ec62a85a31bda 0x1b743548d910f22 0x17da318c3970f92) (w 0x37b4318860f0f72 0x1e443528c550b46 0x12cc36e86a91b22 0x2c422283970f92))) (q (q (w 0x104c50046318b76 0x17dc1a184450c62 0x364435287bd1632 0x1f2425986dd0e5a) (w 0x104e2dd80b1072e 0x5d40b880831bd5 0x9046b98d3a8c63 0x1fec19c83c08f73)) (q (w 0x358c0bf83ab125e 0x3124434884503e6 0x2a3c4c486870296 0x5fe120838b0266) (w 0x7d4367842d15fd 0x5f4497847d1656 0x4cc0a58869108a 0xaf463d82410716)))) (q (q (q (w 0x1a1c1d98d3b0522 0x2a120bec9811312 0x338c57481f599ee 0x784612433992a2) (w 0x1a1e671895088fb 0xf2a500cc25130d 0x2bfe0d28bfd1b6a 0x30940408a1d11a9)) (q (w 0xa446718869010a 0x2bfc3fd89510792 0x2bfe4c383671172 0x20446a80fb14ad) (w 0x312657f88691042 0x31226b9cdaf0509 0x61c4a846878d0e 0x2bfc34388691042))) (q (q (w 0x2972343c8b91eee 0x3d6c4344aff81f6 0xd140cd88b908fa 0x24bc4c38687120e) (w 0x20844c3864b11aa 0x2e7463a419b92a2 0x3dd4026447d8a22 0x246c44c829f0dba)) (q (w 0x9c02388b912c6 0x13f2410c687120e 0xf41ac821d01de 0x2f41a8807512b2) (w 0x66c0cf803b005e 0xd460cf85c4807b 0x4943bb803d0175 0x58c0cd819f01d2)))))) (q (q (q (q (q (w 0x25043a4835100e6 0x259431f899b09f2 0x1341488b8701e6 0x258c44c86dd1236) (w 0x22e404b81730266 0x11cc0cd819f0da2 0x151c288892f134a 0x11c4df89e512a2)) (q (w 0xf63438907004e 0xc403a804512b1 0x122405d80bd07ce 0x1160cf89650076) (w 0xf9c4ac85e108bd 0x2f403280430082 0x1143bb80730172 0x58c07480ef01da))) (q (q (w 0x151c2398511007a 0x26044a88965134a 0x13414889e51042 0x258c44c86dd1236) (w 0x24bc04b81730266 0x1b4448380271172 0x67c3438047137e 0x1e44ac403d8336)) (q (w 0x18c021804107ce 0x1ddc03980b9017a 0x3bc07686db008a 0x1160cf896501d2) (w 0x13840228a071565 0x66c4b2819f007a 0x2e1c07988211302 0x1b7448d804d0522)))) (q (q (q (w 0x5cc09989631132 0x9c45c892f012e 0x11c4df86d1120e 0xe8c037403d8d0e) (w 0x39dc5de86b101ca 0x357434e86930e76 0x11b4205802108ea 0x3141498097158e)) (q (w 0x12bc0734045826e 0x1be5af83ab0cea 0x1e613f859f0af5 0x78446a8657172d) (w 0x38b44bd897300f2 0x1bc4c48a251e62 0x1a9c2a1847508c2 0x143c28884b915d2))) (q (q (w 0x23bc022842d0a16 0x31401e88451f06 0x5cc14882990266 0x24bc04b8b87009a) (w 0x1df45028a2b0e4e 0x1b7436386d10e9e 0x1f443428b091b76 0x258c48d8899137e)) (q (w 0x46402388b912ca 0x1a1c483802712a2 0x20844c080a10336 0x1444104846c807b) (w 0x1162878509085a 0x10b43b6871f0a09 0x4cc0b987e10d92 0x226458d4045808a))))) (q (q (q (q (w 0x11c45c89631236 0x1fec3438907004e 0x1b1c186403d807a 0x26fc5858401147a) (w 0xf4434406f8a36 0x1e63238986807b 0x9046618c7116d9 0x213c45840e58102)) (q (w 0x39e4c386490a4e 0x2354092c64b130d 0x330c0738a448337 0x241c03c8a8f007a) (w 0x826567868081cf 0xdd419985271bc6 0x1fc5f488ef148a 0x42c3e087490266))) (q (q (w 0x39c3258a8511aa 0x1b744d8870d130e 0x9c01e8047120e 0x39e03c897310d2) (w 0x6b61468f290359 0x11e42fc85870781 0x26041488c7b19ba 0x1e7c03f8d61149a)) (q (w 0x295c3fd87270eda 0x9c4978a271b76 0x8fc4348ce301e6 0x30841c2430d807a) (w 0x4cc03f828f0066 0x3cc01e8b3114ae 0x36c3bb435199c6 0xb044c04359861a)))) (q (q (q (w 0x1a9c4978f0319ba 0x36ec3b68027007a 0x2aec2d2438599c6 0xe14288850b085a) (w 0x1a1459887910266 0x87c4bd8ce301e6 0x9c434830d06a2 0xf0601e8359199e)) (q (w 0x26043e582bf120d 0x10b42d285bb0cde 0x14441e0850b1312 0x2cc41c287910266) (w 0xd6466782910d0a 0x25ec67180f3007a 0x21a41868351043e 0xb44d94351804e))) (q (q (w 0x35c25840338066 0xd4401987771842 0x35e4a8803d061a 0x3db2186c4790801) (w 0xd46040803d0482 0x334a1accf311ebd 0x133c237438596c6 0x31ec15f8c4a8783)) (q (w 0xf02244c03d120e 0x3dca1e0c68b08f2 0xf7c1f144af9f0a 0x24bc593842d1162) (w 0x25cc4c38a830c92 0x1a144f4896500f2 0x338c01386a70a22 0xcf45e28d2a87c7))))))))) (q (q (q (q (q (q (q (q (w 0x1d240858e4d0662 0x2a0c32588d510d2 0x1f444fa89631132 0x1b446dd87c50f3e) (w 0x338c4d284e1137e 0xc3c51e44b9804e 0x13f65e588970f92 0x372c2c085bb0971)) (q (w 0x246c35389a5082a 0x1e7c5668b41040e 0x25ec1f189891b76 0x261c4b1802719c6) (w 0x1a842c28a0087c7 0x23544778da505b2 0x1f2c483808102fa 0x22642fc866f0b8e))) (q (q (w 0x9c01e826f12c6 0x2c2438d8dbb0f3e 0x150e4c4859b0bda 0x81c2f884b9130d) (w 0x372c1f185810a86 0x1a9c48d8dc30dd6 0x26244b18ce3004e 0x23bc16c8da48973)) (q (w 0x9bc040817d11aa 0x23ba0bec59b007a 0x28f41828da51a76 0x9c137817d120e) (w 0xf42cd8b090e36 0x261c2bb8c2482fb 0x9740be86a103fa 0x12e42fa85fb0cde)))) (q (q (q (w 0x372c3bc86eb0aa6 0x258c48d88991b86 0x36ec3cf87d10efa 0x17b467180270d4e) (w 0x5f64c483e30b36 0x139425cca81130d 0x338c01389a502fa 0x1104593892e82fb)) (q (w 0xaa419f86a10226 0x22643e58a3d054a 0x1a144f489631236 0x192c46a864712e6) (w 0x269435384b9130e 0x21a22c3c02719c6 0x23bc0d088451c06 0xd460138351169a))) (q (q (w 0xd4448380e70b0d 0x12e44c3864b11aa 0x1b441f1817d03ea 0x9c67189a5137e) (w 0x329c32d8a9e81cf 0x25cc5728b1e82fb 0x1de43c486470aa6 0x261c0be89891b86)) (q (w 0x1df44b1891b09ca 0x1a9c28889a50fa2 0x39c4c08ce3004e 0x35520bec4b90b36) (w 0x75c45885790c72 0xa34555842d1f42 0xfc403f84690516 0x19244b98cf7165e))))) (q (q (q (q (w 0x261c33d80791506 0x27a43e8877d12ca 0x14444d284e10d0a 0x260467180270d4e) (w 0xbb20fac03d01ce 0xccc00883051bd6 0xa340eb81f71b26 0x42c3e0807f009e)) (q (w 0x235451788690e92 0x1e4541864b09ca 0xf44b1891b1132 0x162c6f74079804e) (w 0x5f4681807886a3 0x1b444d284ad0a2e 0x26043e889f5137e 0x1a9c0fa898901ce))) (q (q (w 0x1b7a03ccce3004e 0x1e44c340e78342 0x150c566897a80f3 0x1cec52486e71312) (w 0x112c20a85b9145e 0x26044ac85fb0bf2 0x246c15f82b1056e 0x36ec3cf803d12c6)) (q (w 0x269435384ad0a22 0x1e4148802719c6 0x2ac44ac417d930e 0x19fc2dc863b0bf2) (w 0x39fc4c48681180e 0x192c27288d50686 0x258c48d88991506 0xa442888ce3007a)))) (q (q (q (w 0x5f448387cb042e 0x1a9c03c8291130e 0x36ec3cf8027134a 0x5fc3dc407999c6) (w 0x112c33885bb12f6 0xf44b1891b1302 0x26245a288ef0f8a 0x9c6718dbb0e4e)) (q (w 0x5f603c853b0822 0x44c0cf84810ff5 0xd0c07688970256 0x192c2fe88d512b2) (w 0x5f465083391506 0xf44b1891b1132 0x211410b833d08e6 0x23bc06b87cb0756))) (q (q (w 0x36ec3938989168a 0x14ec270802719c6 0x25ea06bc98700f2 0x10b45f4838b1b8e) (w 0x14443378d5f0296 0x211447780d715d2 0xf44c483ab168a 0x1a143c88dbb0e4e)) (q (w 0x35e0138ce30f96 0x3de2095c3430335 0xf45b389591942 0x93c4c3817d88e6) (w 0x22640a8812b075e 0x1f2c185807912c6 0x199c0138ce3042e 0x34f2095c0d706e2)))))) (q (q (q (q (q (w 0x2d9c0be868104ca 0x2ba428880d7130e 0x5f603c8ce3004e 0x235443489d9125d) (w 0x246c44c864b02ff 0x9c0be88ef12c6 0x4940bf417d930e 0x258c48d889911de)) (q (w 0x149c095417f804e 0x2602095c0d702fe 0x5fe23a847f0cf6 0x1a840bf81131505) (w 0x261c0958845074e 0x246c44c88d50686 0x1f2c185807912c6 0x13840138ce3042e))) (q (q (w 0x35e09280d702fa 0x16442ee884f07cd 0x11cc4b286070c12 0x1e47bc829100f2) (w 0x2a0a092c0d7130e 0xa4457a897307e2 0x1e4497847301ae 0x96437d82ac8257)) (q (w 0x7c62186930d3e 0x2fc0b98a5700ae 0x274181877710d2 0x33ec14684711966) (w 0x75c0fe8e4d050e 0x11ec09585790aea 0x25cc2c0892f1e06 0x328457a86070c12)))) (q (q (q (w 0x9bc4b1891b1132 0x1f143e8877d004e 0x1b4434289e91b76 0x1e42398ce3137e) (w 0x4944c480d70522 0x1e47bc8987007a 0x9947b58a30803f 0x182457a86070426)) (q (w 0x3de4040803d12ca 0x241c03c848908e6 0x358a00fc987003e 0xdd4397402783e6) (w 0xecc0238b31147a 0x1e63ab8998807b 0x254206bc5ff0425 0x10b4577401f803e))) (q (q (w 0x34dc293848f0a16 0x16ec4db85a2824b 0xb7c24986188257 0x1e5c3cc86930e6a) (w 0x81c2f885d116b2 0x103c029801d04ba 0x287c68c827f187e 0x29e4342877f0dba)) (q (w 0x153c35a84431612 0x16fc11285a282fb 0x66e326801e82ff 0xdea0fac645003d) (w 0xab61718c4104e2 0x387a16fced11029 0xb840ea43398452 0x287c3c882e305b2))))) (q (q (q (q (w 0x75636e86850672 0x207a1d3c64f003d 0xebe346882310e2 0xb8c4638b2d13dd) (w 0x5e46d7882287c7 0xf32208c2df101e 0x2b640bc8ee51a82 0x5e440180810822)) (q (w 0x362440a82df101e 0x209216fc8151dae 0x1a6a1d7c689075e 0x1db44d144118616) (w 0x194c0f644158f3e 0x155451a836f17ba 0x18240568a5e83db 0x332c18e836f0436))) (q (q (w 0x48c7b583cd0102 0x323c1c183c91466 0x1fc51d81668913 0x48c7b584890266) (w 0x20439b83c91466 0xf245198f6b10d6 0x235a244c64f0246 0x3d9c5198f6b17ce)) (q (w 0x5e4327801505ae 0x2041e4833d079a 0x1fc244838910d6 0xf2451981231ed6) (w 0x81431b8cca8913 0x28cc63482110706 0x124c244828c8927 0x12261e48123191e)))) (q (q (q (w 0x1ff2249cd4f0fc5 0x25b424444b99c7e 0x12261e486670246 0x8145fb8637197d) (w 0x122415f82b70562 0x14ee0a78be88913 0x1f022a1c4e11b81 0x150c464894f1136)) (q (w 0x219c455885c8a87 0x28ec27085430fba 0x69c6198647025a 0x7cc4d9807f004a) (w 0x2a3c29d81bb0066 0xe1c606831701ca 0x2fa4120813302b2 0x19f433f8cbd0b72))) (q (q (w 0xa442448081002a 0x33041e28179057a 0x39615f82b7040a 0x5451d85e310d5) (w 0x33040bc82bd0102 0xc641c481330c76 0xadc10280e5057e 0x69c7168d0881cb)) (q (w 0x29ac18e867f02b2 0x199c4b683cd03da 0x63c7d28241090a 0x122407283c90102) (w 0x204072818f0cb2 0x8d458e40e58912 0x396040848901ca 0x63e469868d1191))))))) (q (q (q (q (q (q (w 0x99464b865f13a9 0x2c7413183c9039e 0xebc40a44898102 0x98c31a8d14875f) (w 0x2b6229dc08113aa 0x2041e583cd0df2 0x3c4c68a4543839e 0x72404086811412)) (q (w 0x235c580886a8af3 0x1ff40c589528b0f 0xb5c2c3858b90d6 0xcf41b38133070e) (w 0xf2c4fe8bfd050a 0x12240e78a33002a 0x2b840b945878102 0x364c3268d8e8b3f))) (q (q (w 0x2140ba86cd13ea 0x235c43587fd0216 0x122400a833d06ce 0x5e407280811486) (w 0x3622e2c587034a 0x1f042cf40d99476 0x1a9a06cc08101b2 0x28ec06c885d1352)) (q (w 0x1a0465a81330a22 0x311413182690716 0x5e40d285c50792 0x39404080150b0e) (w 0x34fc2bc40d98912 0x3941e48c450586 0x36429d838b0a86 0x19141b742698912)))) (q (q (q (w 0x36413481c9039e 0x339206cc0810912 0x3641028ce70592 0x19140408b6d050a) (w 0x3312134c63b1466 0x19145b682ff0b56 0x9a465e867d0102 0x313a244c87101b2)) (q (w 0x16da29dc5ab0706 0x1224179853b18e2 0x32f433e8aa50c8a 0x122643880d904d2) (w 0x34626380d101e1 0x339a078c35f0641 0x34407882051dfe 0xe241c38d7302b2))) (q (q (w 0x36451982690912 0xa1452f838881a3 0x19140408b6d1466 0x2d9c1028ce70592) (w 0x248a134c0d901a2 0x23243f7894f0242 0x48661988af1296 0x2412585ab0a19)) (q (w 0x9a460b820d0706 0x19fc3408b6716da 0x394040864501a2 0x3aec1e440d181b2) (w 0x9a60408b6d1f4a 0x293a244c0850ff9 0x364a29dc4891b1e 0xf240f089f5067a))))) (q (q (q (q (w 0x5d4148817b0d9a 0x20443584890a76 0x87c4fa8ea282f7 0x7840ba89c10d9a) (w 0xc5466586588913 0xf2c56c853b863a 0x14ea2a1c0d10102 0x332a29dc0d10102)) (q (w 0x27422bcc63705ea 0xe1c099821f1c8a 0x3d5a2c3ca430712 0x25c67a89351342) (w 0x161c74685111262 0xa4439b8a4310d6 0x33c4040853b0792 0x394068854302f2))) (q (q (w 0x161e6ad89308a77 0x2baa2cfc61f0cb1 0xb241e4833d1c8a 0x234a0bdc86b02f6) (w 0x33c416b817b0b0e 0x14ec102854302f2 0x21ac39b895301b2 0x5406880e51486)) (q (w 0x356c6ed417b8102 0xe240998a151262 0x33c439b886b02f6 0x290c4a9854302f2) (w 0x20400a80d101ca 0x207c07f88d282f7 0x161e04087368a77 0x24c22e2c0d112a5)))) (q (q (q (w 0x2bfc7c445c781a2 0xfc426b87631362 0x5e406c85c712ea 0x33c42a1817b1486) (w 0x394040801501a2 0x3c74244417b8b0e 0x5e40bd881b1006 0x161c07285431486)) (q (w 0x214459b88c482f7 0x39400a8cf11486 0x233c40580d10b8a 0x32f20bdc08102f6) (w 0x150e6a18bdd0632 0x161e04080d111ad 0x1d8426b83e90669 0x350c16b832f0e16))) (q (q (w 0x187c24244498892 0x12922e2cd43197a 0x173c2d4857f07d2 0x28ec2e2864d1f4a) (w 0xcf4108821b0892 0x112604082c90792 0x313a2e2c5ab18e1 0x8142bc838905e6)) (q (w 0x4cc59845c781b2 0x171e0688a3b0b8e 0x1a0433e831916fd 0x150c2e385c58b8a) (w 0x1cdc22482050af2 0x5ec2c3817919e2 0x20400a80e501a2 0x171e068886b01b2)))))) (q (q (q (q (q (w 0x171c16780a70791 0x33c439b8449040a 0x34406c80e5002a 0x30ec2c3817b0102) (w 0x254a0bdc0d101ca 0x1f04364876d0a8e 0x542ad886b01d6 0x144453581330b0e)) (q (w 0x28ec678831d0cfe 0x3440408ad9014e 0x29e072817b0796 0x1b44068c17310d5) (w 0x16ba0bdc27d0dee 0x5ea224c5d30b8a 0x83c169887118ba 0xf241488a4303ae))) (q (q (w 0x27741e581a502f2 0x4cc05380e501b2 0x83e1ff8d0882f7 0x286c20e8bf10f9d) (w 0x2942ff857f041e 0x350c1c18e8d062e 0x8142bc86590892 0x28cc04088710596)) (q (w 0x3644ee817b0792 0x15fa107c0a701ca 0x219a201c6590806 0x87c2d589d11372) (w 0x303476485b68893 0x290c6198c5d0892 0x167c65e455b8266 0x100c326855b1a86)))) (q (q (q (w 0x2a440e144039476 0x70e20183dd0bce 0x11244e8868d10cd 0x396c6198c5d0242) (w 0x191c69e821f00ce 0xa4452180150386 0xb4c10c8ebb0266 0x141433c866480cf)) (q (w 0x396c25184f90b56 0x191469e884f1a0a 0xb4c10c8ebb1466 0xf2407283cb034a) (w 0x70e06c80a713ba 0xffc5128421154d 0x1451980810cb2 0x187433c850487ff))) (q (q (w 0xe0c2d583ff1996 0x70c16982191d76 0x5ec0338003000a 0x2041e48179034a) (w 0x3644ee83cb041e 0x19fa10cc0a701ca 0x2db42db861f18e6 0x3aec0408219070e)) (q (w 0x6941e480e5041e 0x29c06c89dd0796 0x32f430f85428433 0x140e182191a86) (w 0xf2404080670006 0xf2c0bd81a502f2 0x29c07280d913ba 0x187c60b4067841e))))) (q (q (q (q (w 0x34e46a1417b81ba 0x19c340867d02f6 0x19e07280d90102 0x87c62e89d110d5) (w 0x290c33e8c9715f6 0x6940bc83c90522 0x39406c89dd0796 0x16a4134417b814e)) (q (w 0x1554552817b0ba6 0xf2c0d280670c36 0x29c07280d913ba 0x1bbc20a40678266) (w 0x30a20bdc68d1326 0x70e3f1810b18ba 0x1a3420a86ef1e29 0x87c3ee886710ba))) (q (q (w 0x5ec0e1420f8716 0xe2c10f8a430102 0x234c5c18e4e82f7 0x87c521808102f6) (w 0x42c7c5417b8716 0x83c0bd88c90fde 0x87c1488a430102 0x2884124417b8716)) (q (w 0x5ec4c685790632 0x694033838b0712 0x27741e483cb02f2 0x28cc07280d9014e) (w 0x30aa033c081002a 0x2a2c4388eb90d1a 0x21c43fc40a79486 0x3e2c3f7868d0ffa)))) (q (q (q (w 0x116206cca43014e 0x3c1a0bdc94d0d1a 0x11c05388e30d12 0x29e0bd822904de) (w 0x24c42f28ce912e9 0x22470241c391ae 0x29da107c8d30ff2 0x7640ef82e505b6)) (q (w 0x228a10cc331065e 0x36bc134cbe10d12 0x11c51f88711e4a 0x329410a820485a7) (w 0xb4c51c83cb079a 0x2db2169c047147e 0x28ec53683cd18ee 0x20405382d31cbe))) (q (q (w 0x2db2169c21f008e 0x28ec0338a6d0c9e 0xffe02380811cbe 0x25da201c0a7043e) (w 0x244220ac94b0d12 0x11c438891f0d12 0x1126563890c8843 0x27a422cc3d107a6)) (q (w 0x1a244a345438d9e 0x66c628455b92d6 0x11c04083310432 0x1e1418286d48af3) (w 0x2ffc5c983330b0f 0x191c4a58a4b18a2 0x2042bc8645003e 0x17b40bd82230362)))))))) (q (q (q (q (q (w 0x21c42ad877d13ea 0x2e4a2bcc0470806 0x153c199820b0b0e 0x191c4bb81e11d5e) (w 0x88c0d8801f0432 0x21c42ad85ed02f6 0x5210cc0470806 0x3d44688855b8c92)) (q (w 0x1a2410c864d12ee 0x100c04088710af2 0x15e63be89f5008e 0x19c244865312e9) (w 0x27a42a185791472 0x2140ba86cd0d9e 0x11c05382d302f2 0xf2416787fc8a87))) (q (q (w 0x27d41978579867a 0xb5c09981710d9a 0x11c1c3838b10e2 0x1a243f7458782f2) (w 0xf2410c82cf0b3f 0x100c21080470c8a 0x161c51c877d13ea 0xb4c20180a70a86)) (q (w 0x299c1974219843e 0x29c4fa8219067a 0x167c3ff4219843e 0x1b3452e8f508843) (w 0x150c2c381790432 0x87c1698403014e 0x235c34483008433 0xc0602380811192)))) (q (q (q (w 0x1222a1c6491471 0x137c096841d0056 0x5642ee81a71336 0x1bfc6b780a5062e) (w 0xf2416582cf040a 0x21c41c58387188a 0x5ca015c0471466 0x78404b832d142e)) (q (w 0x3e94326897518ae 0xb5c099802b067a 0x150c1c3838b10e2 0x42c00a80f302f2) (w 0xb4c20183010432 0x29c0238081043e 0x277a024c86b0057 0x100c02488710056))) (q (q (w 0xebc023402b808e 0x232434488d88093 0x52052c0470102 0x18642bd864909a2) (w 0x29e402380810a9e 0x27d4199877d0de2 0x29e0f089b50de6 0x816052810b13bd)) (q (w 0x1bcc4fa83330ab6 0x105405289b503c2 0xb5c0408a390c8e 0x25d210cc0470522) (w 0x194c2d1801f0a9e 0x21c433e85b90c9e 0x3c543788aaf008e 0x5ec10c82cf0522))))) (q (q (q (q (w 0xb4e18c80470056 0x20446b810b10d5 0xb4c00a8301808e 0x8644388d350102) (w 0x11c16582c50056 0x5e406c886a85a7 0xa4413780670796 0x21c469a8315059e)) (q (w 0xb2c162802b0432 0x25d432982d3008e 0x235c169899703c2 0xac040821910e2) (w 0x366023829105ae 0x397a10cc56d1d01 0x2472d42d381b2 0x22945368b6d182e))) (q (q (w 0xebe63b80470102 0x31dc1d78a6d05f9 0x9bc02380811476 0x39ba06cc2d301b2) (w 0x11c04082fd146a 0x25c43542d3862a 0x14dc04b8c56875f 0xb4c327801510d6)) (q (w 0x9bc040887111ae 0xcf41e6817905ae 0xb4e06c80470792 0x19a201c6451475) (w 0x100c17e841d8c92 0xc5404082d31476 0xb4e06c80470792 0x2f9c201c0971ea1)))) (q (q (q (w 0xd9c02489df014a 0xf240bc833d1472 0x36416b8047079a 0x60c3ed40d985a6) (w 0xb4e20189de8307 0x100e471868911e5 0x3d422a1c5430029 0xcf41b380491eb6)) (q (w 0x277c1e683c902f2 0x11c51c80a503c2 0x167e04284208b0f 0x2046eb8bcd0a85) (w 0x108404280a5008e 0x9a437b86d113be 0xb2c16782c5136a 0xac02385870522))) (q (q (w 0x28e43238415014a 0xf9c31e867e8a87 0x21c42ef85dd1a6a 0x5c22c3ca11008e) (w 0x193c03345a98d7a 0x3d6c43545c7808e 0x5e419e83630092 0x78416583cd0792)) (w 0x21c446b8bd712ea 0x150c62b80470102 0xb9f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1961808328493801414585879240304365356576652273703064879114),(10,14362787926),(11,576478346570055694),(15,1982578),(17,59485062437019639940397353020015870024),(19,8671010148973494280327),(21,128651517878315),(25,1058448728514551943),(28,12987016787981637378080),(30,19647221536770239666315286),(34,519973505705116065293922459662),(35,1572993),(36,10201604120),(37,1085473625216508057),(38,589390329183402365469699661432475378507790),(45,4219246330294658346999938901188744),(46,6494024117452704669832),(51,139102583791803),(55,1427417850506737854760752724150840088873639962),(60,123323051687096784127180818),(64,1581239),(79,9866182799),(82,16912490550),(83,41374838084402929211204843158548897834),(85,1288114707659669518),(87,842269347316768798),(88,563009333223759931),(91,515041091276016251770177159303),(96,2535548817783202240660741470543901),(97,117269494288329120636485649),(104,1288165835017502734),(107,72846525437937515333279914),(108,128654873993263),(109,128655411044499),(111,8929278094948869767372),(113,64383048328715367900954771),(114,1139528366422450351),(115,869290946692620441),(117,85772107784223),(120,9187577533131455348884),(123,11693206324639258850398830625206598190873434079250),(124,1012654900665982928595003260938),(135,118477903405421912725274630),(137,123314123386405015691821122),(139,129758143275051),(142,96718788228419618752159773),(143,842273747042099354),(144,72544035498902456233623639),(145,106115422871725),(146,61484137663773996925431986227134291995),(149,109414686451030577359183970),(160,163425615864559321056148537350),(169,1085473625216540847),(170,6678442016945235763340),(171,386280816501423103579768741903),(173,37887480728195765903539943364824760456),(175,118210385412143),(179,576477796478664718),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(189,15704531050),(190,11693395901397533929811390012770551132068507861026),(191,13355951674954057474093),(193,5801299041201998564864136048795662),(194,12886147105),(199,131953610203190),(201,105563586428961),(202,85771571437601),(203,1080949679992610849),(204,4722803380417313579025),(205,1892466),(206,12886081569),(214,72844237739893265418879118),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,1022419930287661190),(224,14905419600110310195234),(225,614087779435439866538254270511),(226,9298240006262598221958),(227,815237854619844742),(234,174245343343131867210388476601326780039199),(243,10847144907794660253702),(246,344406966300781607261450919598106636312728),(250,2039922),(251,1035927981128999046),(252,1035927981531652239),(258,138547122855959),(260,139102986526891),(262,1089987120515678387),(263,39881505278410015833158796054064660527),(265,8597218666330316988586),(267,576496490189815840),(268,134702188298408),(279,163425616307353245215308726278),(280,10994736874783114616842),(281,10994736881380184383498),(289,129207784300683),(291,8707921672960638042284),(292,8929278091647650201771),(293,1053937981860438154),(294,8633913992795529773222),(301,7969808679346279465096),(303,31738066265497961972989986),(308,1135006073687965825),(316,11142342363015744405542),(322,1026926829993549984),(324,792729752825872427),(341,4722875425365692776465),(342,6369444173129812637842476311650351),(360,9335174030109359808685),(361,138547122528271),(362,1080969475833340048),(367,10200817688),(372,1378133375638200343),(373,11289920813158069854226),(374,282270278373146871828672757766),(375,6899802945829683224716),(380,1094477526070542490),(381,1094477525801844870),(382,1089973376620331187),(383,1089971177462849682),(384,136348099600407),(390,4612194978516896579613),(392,16107626608),(397,9335137995814782705837),(410,1053969871657287846),(412,174245343221420068151800719575267477307423),(421,74955503988154381854113816),(423,100616656707630),(424,76171514199766513923522731),(425,1134986279256711183),(426,7121271971001396330648),(427,8855401009271242760281),(428,1139543212648333488),(436,85772107784222),(437,9187509991782166741144),(447,309519165923789306371334471709),(450,139104396083376),(467,1761394),(470,1000293334364073784938147889181),(471,136344743829519),(478,4828285576670432177931104467669742351640838158),(480,826978101976098343806891646990),(492,12027736546106740891654),(493,14794739153262386675778),(497,66495642967768256907501610),(501,38689205287875036433350678),(508,12027664488512367419398),(509,2271877479334687806636249575604240),(511,1080992565980119169),(512,563003285104230429),(513,138550948405306),(515,10551749296938616569873),(520,117269494126184688160931874),(521,1427417852666936256187502621697016664359829538),(522,138553901195366),(523,1121528814205984944),(524,12987016787981905428497),(526,139104932602043),(527,1288114707726852110),(528,138548129832976),(532,564567458592767445992035500180),(536,1486230763086635018),(537,1486246156249423882),(548,12322758346097809547295),(549,15200626076826045120544),(550,100949475365906288218857486),(554,6125867125761287662362824324538382),(555,435806883542358030672054009992),(556,183622938517535),(557,1085463728806281351),(564,1504246261309063238),(565,12322785372643846045710),(566,1504246261309063182),(567,1504246261309030414),(568,1504245711217672206),(574,100950988043956329078448142),(578,76473708765688922161750188),(580,463020706561940834398324834318),(582,76473450466229295408275632),(585,819734300642762767),(587,1522263958689046546),(588,1522279351851835410),(594,576509136654090262),(599,136129065463146919049809389030130734678022),(600,1058448728716075162),(602,4612194960923368480800),(604,136349105774607),(608,9335137998015148269772),(612,1139547611097038878),(617,12618608874393092939858),(618,1540279456911474710),(619,1540279456911376406),(620,1540278906820018198),(630,247614909629780805311978291224),(631,1121521666105204940),(633,1508731716511252494),(636,1121521666105114777),(638,556723222466168892127839933873859724591136),(660,864776895597092923),(661,86444911365836851571318810),(663,7140032177224344669734709418975264),(664,555396320233986056471815483610283811291146),(665,9150665994845761011744),(666,316947410622438421332469669935),(667,26296202859679909463449614),(668,4722722284834474115089),(669,8855256894083166822423),(671,51132726779934),(672,105563317608481),(673,1135039612953042991),(674,76473745654662473696542925),(675,12987084341976316444704),(676,12987084341976316379168),(677,12987084341976047943712),(680,194620672491619),(681,194621209395299),(682,16242262243),(683,15705358563),(684,1859799),(685,16711598166),(700,1117025211691507728),(702,75264524574524632911257745),(705,13577312604388663763017),(707,76473450488742894693056641),(708,1837530227665338408),(709,16644177953),(714,2353044271366085089298874074783786),(715,1117024664621465800),(716,623996742093032377854448730280),(719,9297807602417609728015),(724,3914940843157395123115444261830678),(730,1062978719843696715),(736,4722830402015615115286),(738,1139539911965630645),(739,139104529899649),(742,277331515939561726010775109666),(743,8892393621694266220591),(744,13429788193594314162220),(747,75264524660114467851730974),(748,139103993348301),(753,55011438031267439006965786),(755,1080994218401956012),(756,126449676247070),(757,138554573168781),(768,131948912058401),(782,136355885244596),(784,130307833077937),(785,76473745654670720771915854),(787,76171292834334577591214234),(792,7890565457472423925014783756255249),(793,1675407238955171892),(800,1139547061408899245),(801,1117027414004367540),(814,1116998272919207993),(817,11437499272096353927190),(820,152227352245898735853438920788771769869130442695315309354298237000),(824,517250467903342506548398626695164291776578),(829,1139547611097399374),(833,9335169523761758757043),(834,3473536),(837,508960090113040416),(839,11806425149670160719904),(840,73148646198845036336513074),(841,14351864145614343323654),(842,8633913992243559088167),(843,14499438098204019736582),(844,14647012050793696149510),(845,14315123789751604543522),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,3408064),(850,3481969),(851,576514084792041504),(852,3547451),(853,74962256289190918019350625),(854,106114617385105),(855,562985690770694173),(858,576519582752784426),(859,3481873),(860,508942495779250208),(861,4722848401019082498074),(862,86747548793258855467769878),(863,3514649),(864,136902151151792),(866,3318043),(868,3383583),(872,3514655),(873,16643530785),(875,2271877482961575959455378239143952),(876,14794739135668052885538),(877,1085492868750647441),(878,3539072),(879,869290946692645017),(880,10884029392041627942946),(883,3186987),(886,1139543212648169648),(890,4722830383870988599310),(894,112443752373284640605765714),(897,3383607),(899,132498466873425),(902,3547447),(904,247607352773352924822072737816),(907,3350841),(908,3383611),(909,3416379),(912,108202661326189092844003375),(914,80273610948638),(918,3547457),(919,576491542320398358),(920,2028471242300489109506482273075206),(921,3187043),(923,117659959230487),(924,14942313105852063088706),(926,215425748266949306274684330001),(929,31737512876698645807292456),(933,9150634504838647824564),(934,61357154665405053803905041),(935,3514703),(938,3318099),(940,3383639),(942,3449175),(944,3514711),(946,1499222),(947,307039356319737415769300418588),(949,1035926881885814886),(952,34155991763778151360233489),(953,3285353),(958,3449191),(959,3481959),(963,1080962878159519856),(966,2973999),(967,792352656434416219274722344992),(968,3481963),(969,1634850650502807566),(974,702641815480746012),(976,1116994424628682904),(977,136349240868998),(978,5792971277609987088524),(979,1053959970750283865),(980,1139543212782485714),(981,3449203),(983,35063091916325800731099158),(986,1053941280395296874),(988,9298240006267967332527),(990,11806479192865622130736),(991,1072128616654514500039738646542),(992,10551929453568162258970),(993,4722762847470307696671),(995,864774695634083871),(996,563013732679901244),(997,576496490458251296),(998,8966135548799899549850),(1000,3440768),(1001,576490992228941846),(1002,576493741612089370),(1003,933984),(1004,7896044216647773003834),(1007,15705006227),(1014,132503030833198),(1017,810742502202146832),(1027,810742502202212376),(1028,869290946961055897),(1033,72846414545774203305271335),(1045,436884902009831455),(1051,16107184206),(1062,111225898279994890608189487),(1063,16980582613),(1069,136355548692512),(1079,136902150979737),(1080,139104932995265),(1082,819735405792378934),(1084,72846193135295276053045387),(1086,7084207325725359611937),(1088,80273610948686),(1089,14765604947),(1090,963869287847886934),(1092,80273610948704),(1095,86441406191729420733243409),(1097,8296213655892576140887563882840074),(1099,123617277192009961460531234),(1103,797207507151290400),(1105,1135006073687965820),(1107,106114483167377),(1110,8486322025807008301102),(1112,1089992070465749194),(1113,1932092074401251350),(1114,2150183023526277184971203076702218),(1115,102816082509963),(1117,71032878224385271357874344),(1118,114852675792881974466011165),(1123,4722884429266077171738),(1136,1819518574713471015),(1168,37781108803955435071840278),(1179,284752808613717738307371589654),(1180,309519768837001462063827255318),(1222,8892357570357997478059),(1223,12322934001327489499206),(1224,125359158403281),(1226,199027308986435),(1227,16624574910307145563291670),(1228,103375628089502813068115986),(1229,1026940026482163865),(1230,12986944725439260139551),(1231,10589007612394074669088),(1234,576514084523606048),(1235,8855473062466563088465),(1236,1080943081916342302),(1237,4722884455657577693222),(1238,1026940026280878283),(1239,4722848400468722704410),(1240,3547423),(1241,1058448728514674830),(1242,11142297321521979711530),(1245,133603213631658),(1246,11806425149669892284448),(1247,3506304),(1248,14206428078128464511811598),(1249,8855301932278463569979),(1250,4549831159342548215935526802287553986666160157),(1251,11142315338119512449038),(1252,8892199938323725557814),(1253,12507189738243388162054),(1254,8892375605098747134086),(1255,1062978716488294539),(1256,14508844018487257410519054),(1257,10551974489564368805902),(1259,309514328670813196232205615135),(1260,16616952421097869300463539164922773535),(1261,1139543212648317130),(1263,16912490526),(1264,9135121246392914320891094153031535434934031302662),(1265,52174349017582079009859655311515041832),(1266,3514721),(1267,136905037275306),(1268,3481935),(1269,93693927983656080322551830),(1270,1085473625417785504),(1271,576524531696025650),(1272,199018785882147),(1273,10551893420373029634070),(1274,3449143),(1275,38689205310393031751581713),(1276,86322065752122),(1277,139101778436253),(1279,1085496715766096047),(1281,1139531664957218976),(1282,3481903),(1283,65289410557456870878118033),(1284,139104933011676),(1285,93469629595694),(1286,51684530623402246461054990),(1287,1292563883072208918),(1289,26297162157928485549760526),(1292,106115221422129),(1294,4722830383871055749134),(1295,3547439),(1296,139104597450987),(1297,106114617548960),(1298,139103523545288),(1300,100059182391311),(1301,3416445),(1302,75263602133733207933354120),(1303,14315123807345938333762),(1304,132504104665263),(1305,2072805),(1307,1058448728514699406),(1308,16913465473),(1309,16644964481),(1310,576496490458316832),(1311,132504104575136),(1312,26599578080260235488075790),(1313,1425454),(1315,1053905541636317214),(1317,1053968764360220768),(1320,11142698173774585741350),(1321,1035945574924869696),(1322,1035930179346415643),(1323,576478346570022926),(1324,1080925489730166817),(1325,132505715417264),(1326,10551893420373096783894),(1328,132502963200105),(1329,76171219020309195453202601),(1330,62870636662092568835793031),(1332,65289669010057027776749704),(1333,102816753819802),(1334,1139547611030438069),(1335,16926990841658739207225358),(1336,16624574905800796888285198),(1337,2028404386284037923462673126735878),(1338,1121530463204606041),(1339,2170465435547780508135207559380998),(1340,3416435),(1341,11142315338119445266446),(1342,455612715245090992391564951686),(1343,835670),(1347,8486322025807343861928),(1348,14362001441),(1349,1117021362932006955),(1350,13208332681418425950255),(1351,16242229475),(1353,1085497266260017296),(1354,1058470166910853254),(1355,1139543212648317098),(1356,5132048865246848502784612223017131),(1357,1058448728581857422),(1358,16980344949),(1360,16710811702),(1361,13651108582383788974135),(1362,2040035),(1364,120960373448851),(1366,11585073225236054728730),(1367,3416427),(1370,10470162465),(1371,64473683330876377718920003313610309666),(1372,7302553856236453104770742550421544),(1374,4722848401019082522671),(1375,1085497268072218825),(1376,1026926829926441120),(1377,131951059804241),(1378,911200341589567195945001427024),(1380,14020088508102268911676),(1381,133605092835482),(1383,15906463915),(1384,128657626120396),(1385,614091105974070521880817033358),(1386,8634112159971199967296),(1387,1914056233065988110),(1389,436884901674221593),(1390,1080969470195408960),(1391,6715263390866586460175),(1392,6715398548333900587023),(1393,14094540954),(1395,309504657042854804172140847118),(1396,576514084792107040),(1397,16926990841650492131688462),(1398,11806479192865420607517),(1400,1085497268139204777),(1401,13356005721448725102666),(1403,106115221397657),(1404,132502963167313),(1406,10551803340134145040406),(1408,26296202859679909463449626),(1409,13577312604388730871887),(1410,61057026490673648194666635),(1411,10588822942266880737311),(1412,3408000),(1413,563003285641101341),(1414,576493191252230170),(1415,14508844000472858901004305),(1416,1053940729431351434),(1417,11437274089914821189654),(1418,123615100291544634567647238),(1419,111225344855148633803726895),(1420,563012083009585200),(1421,2596396037224945202379067945639953),(1422,1089973926376087722),(1423,891425031278863905493223014470),(1424,11806479192865622130720),(1425,1089988771125354635),(1426,11437373169657520209951),(1427,100949475365906288218857546),(1428,1121528814205984976),(1429,10551893412126692425745),(1431,12322888959833724805134),(1432,576478346570055702),(1433,75264044855605821913292942),(1434,12953321529),(1436,139102986608851),(1437,9298240006267967611082),(1438,792729753094414482),(1439,8633913996085943459883),(1441,62871263855890825760309384),(1442,11806479192865622065184),(1443,14764564507),(1444,9335174027361922941128),(1445,111061009932371),(1446,1121502421899804825),(1447,10552235715936553009183),(1448,1085496718383251629),(1449,12550619187),(1450,10551974491763392094230),(1451,38689426612764127604891659),(1453,132505983983792),(1454,132504104468625),(1455,114859759342597481028821024),(1456,117570471175457090184601610),(1457,132506990485680),(1458,1085495067505336465),(1459,139104932823221),(1460,1504253408134668358),(1461,8296332496021207130562548075782162),(1462,1089973926376145066),(1463,132506923581645),(1464,1085473625417711761),(1465,3813882065300745560857892824355396323750723615),(1466,139104396075228),(1467,1630361895557636173),(1468,79172421288017),(1469,124806650757288),(1470,136355885252787),(1471,121509659500722),(1472,12550815901),(1473,1080943082922696719),(1474,8892357563211104788655),(1475,4722722293080878473238),(1476,1085494517749383337),(1477,596756014607177867081553363110),(1478,102815746990219),(1479,11437373171306787553299),(1480,576524531696156754),(1481,108816532138533191453835302),(1482,105563586043937),(1484,8633918497494803005611),(1485,129205167038618),(1487,8929278091646307811466),(1488,16107184158),(1489,125359158263965),(1490,1892382),(1491,55497419007051623021921723318199173186),(1492,132506923409578),(1493,12618090908207934595091),(1494,1080963972637270070),(1495,117269494144196338226946082),(1496,132502963200081),(1497,8892393620597372199057),(1498,10551785325185745502233),(1499,911196409776455571236798726174),(1500,126454038577185),(1501,1630361895557537869),(1502,122105197422654854925770786),(1503,139104597401773),(1504,792357796324581029851909455904),(1505,46548366858543641076695062),(1507,819754099772031030),(1508,1026931779137937562),(1510,10551929453568162258958),(1511,106115221397649),(1512,1139543762806513837),(1513,7121285473553404272764),(1514,111225787599529898595065903),(1516,13355924648406880313355),(1517,16980517069),(1519,12550750365),(1520,98967590600800),(1521,792729753027223687),(1522,139104932954293),(1523,16926990841650492131713038),(1524,129205167055002),(1525,139104530301109),(1526,576493741612023834),(1527,1950089428668301334),(1529,1085463729074946190),(1530,12953452577),(1531,133603213615274),(1532,106114214731921),(1533,106115020095641),(1534,106114483224721),(1535,1612345298024603689),(1536,3506368),(1537,12214517814),(1538,819708464468508697),(1540,1080981568514555993),(1541,1040437628540108969),(1542,12550750355),(1543,14362820694),(1544,869296444452053046),(1545,1139536064144801946),(1546,4746653355894328173782950527434919),(1547,1103514961828012178),(1548,13577871061738244931632),(1549,1035883992542601231),(1550,1950085030084952078),(1551,1035883994690215951),(1552,98416425255046),(1553,114852675792886373519155245),(1555,788210208669253766),(1558,316932297278558078622482178062),(1559,15369502753),(1560,139102986379445),(1561,16107307089),(1562,2089335797133173826439968242941962),(1563,13651113095330943262802),(1564,11031603344631304355874),(1566,1062978719843836079),(1567,576487143736950822),(1568,11437499272096421175334),(1569,29922832695026112912244742),(1570,132504104665261),(1571,13060772240176380764199),(1574,139101778190490),(1575,1089988771125084306),(1576,1035927976296177703),(1577,8486367065094702358570),(1578,11585118260682304167978),(1579,16174293070),(1580,1121528814205796553),(1581,129207784546474),(1582,9664061455),(1583,12550594707),(1584,4722803382616336883729),(1585,131948911910927),(1586,12617969311018801094687),(1587,106115020071065),(1589,12618009843414642122777),(1590,102265051004955),(1591,1080966175620202523),(1594,12322934001327489499150),(1595,9335174031211019190449),(1596,105557411618831),(1598,24181431311148993462222862),(1599,282270278373169389826809610246),(1600,16979435613),(1601,8412584591307564245127),(1602,68915892971992665942253714),(1603,837768498281513018),(1604,8412526042313250930856),(1605,98967590600734),(1606,842269899086971035),(1608,990897481473687585),(1609,6899893028269067665438),(1610,6862977020473640075402),(1611,1139547061408858292),(1612,864790096045736000),(1613,1085495067505189009),(1614,14905446625006609326090),(1615,76171181910599330202771488),(1617,1139539913509036205),(1618,102816753819818),(1620,224308023312483),(1621,128656954572938),(1622,100616522227758),(1623,8929066406522781909138),(1624,810742502202245148),(1626,139104933011692),(1627,67797767510161627584789409332214644768),(1628,8634112154473641828406),(1629,747788327911460495553596801038),(1630,1139544862251368620),(1633,1058470170803527855),(1634,13557522579),(1635,1121502421430042769),(1636,1139526167331815457),(1638,8634112156672665083962),(1639,96768768532615),(1640,13355929156955920621615),(1641,16980476104),(1642,1085496717980590253),(1643,120959836332171),(1644,14295900304),(1645,7302553856236453113800483941245000),(1646,12987016787981905813536),(1647,9335137971074227364009),(1648,1085466478122246174),(1650,1139532212565377168),(1651,136902151110825),(1653,12281626654),(1654,136349643120727),(1655,71031291808897980798419078),(1656,136353804386393),(1657,963853889651286094),(1660,106115221545133),(1662,1499166),(1663,1085473625149415454),(1664,1121502422503882782),(1665,9298280541963685331113),(1666,133056813514957),(1667,10335526995),(1668,139104395788469),(1669,75263159357832243644145800),(1670,136902150955161),(1671,4722659249284238802973),(1672,100949106403997718168330257),(1673,1582191371073917348503010435743750),(1675,138548935098401),(1676,13208386729564038815782),(1677,8744810635517526139046),(1678,130305752514731),(1679,16616688715104353277841031299877453839),(1680,12885540897),(1681,53331750010897),(1682,108202698242195238399959087),(1683,96768767614991),(1684,16175112368),(1686,131947905556510),(1687,106114684551225),(1688,9298240006267967209642),(1689,8412584591307564245134),(1690,136351522848936),(1691,139102315061402),(1693,129205167063215),(1695,995384038738034832),(1697,1053945129088696492),(1698,16644571169),(1699,255044967754003262176997064721),(1700,1090000317608280269),(1701,8412557571359201657000),(1702,1035933474257379361),(1704,129205167055005),(1705,842269348122673182),(1707,7121285481800815288444),(1708,136902151102633),(1710,123615100178952994481725446),(1711,120959836577949),(1712,1085463728873414798),(1714,91277847448039477437923375),(1715,2332724718724998253256490438705158),(1716,153824247165813226898073070772647151149090),(1717,1932087675817869326),(1718,73450914353572713774268550),(1720,203417369329699),(1721,1121521664494231712),(1722,1080943078694838302),(1723,14094123083),(1724,11437499272096421175318),(1725,8375664084311025746090),(1726,1035911484024758359),(1727,1026919682631098536),(1728,98967590600782),(1729,2158003661430264906565246617357488003359393888857611157510),(1730,1035927975088218151),(1731,1441187618913386528),(1732,10201727009),(1733,9298239962829606887517),(1734,1630433370859986986),(1735,1117019163639275559),(1737,11437373169657520111647),(1738,3367548648892260790728930442054176270729756678),(1739,11585037196439035723823),(1740,10551803352778528759833),(1741,12886179873),(1742,19647258394216945615552526),(1743,6442835983),(1744,73148646198845033249505318),(1747,12322861933837510909966),(1748,968367938397724810),(1749,8412584594056007590023),(1750,100949106403997718168084494),(1751,136902151151776),(1753,106114617442449),(1755,792729753027199111),(1756,95662813470735),(1757,3383424),(1758,103366957998188231465033759),(1759,12323073621712031006734),(1761,122408351372412926619615298),(1762,64986551913254707258335368),(1764,747805852612901954708832616486),(1765,123315045737123898500644930),(1767,564565645203929936007949082760),(1768,86443509197128211426959382),(1769,12618036865563303231567),(1770,10847144907794660253719),(1771,106115019964449),(1772,122406174417886809864421391),(1773,1080990361923018823),(1774,1035927976699158551),(1775,133605428256915),(1776,112443752373284640605503538),(1778,1914089222441812010),(1779,7140002449738292699976076913999951),(1780,562985691509030944),(1781,117570471193471488694116358),(1782,562985691509047338),(1784,563012083009732650),(1785,10551893412126692392967),(1786,8855274878243026100282),(1787,770184260119650354),(1788,55497419007054343252594314072614830150),(1789,503638508409663170661393010583121042931746),(1790,132504104591520),(1791,6774587281134563385326454354542662),(1793,86441406101657428185833501),(1795,20771215915288153484462606280588328994),(1803,96768768688143),(1804,6288294709540321106910483858055195),(1807,174245343079359018887799839951105105870879),(1809,16980476061),(1811,65289410679054060817121425),(1812,1085497268072161425),(1813,13429788193594314154028),(1815,76473745654671270527770769),(1816,4722884455657577725994),(1817,123323641973908741550309414),(1818,59485224696296469153607600217912557602),(1820,16616688747293212372292601788047179791),(1822,106394622359736648907587616),(1825,12987624782728029503520),(1826,136342596214799),(1828,75264229273503114548084790),(1829,188022327369750),(1830,3288653839),(1832,96718788228417418722279441),(1835,1602473784304346536324238242103311),(1836,106394770402125176441151520),(1839,16913399937),(1840,1116992773347090489),(1841,1135039063197065312),(1842,1085496717980688557),(1844,508942496047685664),(1845,16617053857906804222867422093791944710),(1846,9335119933581074186256),(1848,626472622208528154501192302766),(1849,1085468127255675049),(1851,123314123386407213708361757),(1853,102815948292235),(1854,8117346603139205382289),(1857,7859033637662647066764),(1859,8117382631936224346265),(1860,139104396075101),(1861,65288783476248604570755222),(1862,139102986346675),(1864,4722884429816101527578),(1865,8154420235271450837128),(1866,13208332681419566997542),(1867,133603213615258),(1868,68915671633582329186009230),(1869,1135039063197065294),(1870,96768768434215),(1875,16175112400),(1876,120960708993171),(1877,1026919682966642856),(1878,6862891410292029530143),(1879,108203104088588605979025455),(1881,102258474082319),(1882,1139544862251368629),(1885,1080963428250927248),(1886,1085473625417654417),(1887,1134975281120272399),(1888,708160039082574644748722233403),(1889,120960373588107),(1898,869291496448434329),(1899,85772108308513),(1900,9335137998015349399721),(1901,188030850195478),(1902,56220806572717846978355222),(1904,106114751733806),(1907,869295894964707473),(1908,1139543212648317083),(1910,128655746220065),(1913,869295894763405457),(1915,132504104444049),(1917,76473450479738993033724076),(1920,106114483200145),(1922,72846414644858892733243558),(1925,11584825526706189361181),(1926,96768164479022),(1927,1000289707586574404256400736290),(1928,12953518113),(1931,106115221364881),(1938,1121528811319795872),(1939,76169447853639547732762748),(1940,1085463728604979342),(1941,16926990787607296603275286),(1942,1085494517279613073),(1944,1139543212648112304),(1945,96718788444595699669467183),(1946,475421870977296535680889659425),(1948,1117025211692515505),(1950,9335137996364538454189),(1952,106114617417873),(1953,792356585258758943291015036960),(1954,594280738806801738289658585130),(1955,8486322008206566809616),(1958,1094477524124123270),(1959,284752505349182113926925770781),(1960,16912490574),(1961,842269349062525062),(1963,8855473083357954695207),(1966,255039526444008785631066185753),(1968,139104396075208),(1973,75264044855604722401665196),(1976,10551893412126692392977),(1977,123314123386405014953541657),(1981,12322785372643577421855),(1985,10551803340134145040398),(1988,139104395558942),(1992,11142090152090762821673),(1993,1117021358166696035),(2002,1089973926577488042),(2004,8855274888140710928435),(2010,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x546928af9165d 0x1bdc3be874f0c9e 0xac1d7827f0de6 0x235c0f082cb18ae) (w 0x11c040854310e2 0x178432689748bc3 0x17862a1804710e2 0xf222f2c7930b49)) (q (w 0x17ee02383350422 0x12ec07d80ab0a19 0x19fc4d8804910d6 0x336428f875117f2) (w 0x235c1f4848d08de 0xb2c0e6808110e2 0x1e342d140ab808e 0x12360f0854f04fe))) (q (q (w 0x11cc2f2842d0155 0x25d42c78b890bf6 0x178400f83af091a 0xac16585cf0b72) (w 0x21c446b817b18ae 0x2ae02380810a86 0x12ee6698a250b0d 0xb8c537450d9466)) (q (w 0x19c1e488f1067a 0x25d419a865303ae 0x106c04088d7091a 0x21c40bd802b0a1a) (w 0x161e2a180ab008e 0x25d40f084f3165d 0x7c32780150c9a 0x20446b86210b0e)))) (q (q (q (w 0x21c462b802b08e6 0x23c2279c543008e 0x19c0eb83010cc6 0x25d4329857f002a) (w 0x27d400f8555091a 0x9ec69a86f30c6e 0x19f41c28291058a 0x106c04088d709e6)) (q (w 0x21c40bd802b0a1a 0x10942a180ab008e 0x106e2a180ab0a1a 0x18a4247830109b1) (w 0x160479e8d350c6e 0x193c00a83f11a4a 0x7c379875d0efa 0x25d40f0848d04fe))) (q (q (w 0x315c06c802b0aae 0x2ac04088d702f6 0x106c2a1804710e2 0xd740c1886a8603) (w 0x143c62780d50642 0x19e429383810266 0x23c406f801f05c6 0x10b432980670c9a)) (q (w 0x1c6c55786d10b4a 0xa4413d86f10dee 0x16343048b651a6a 0xf741ef831b157e) (w 0x235c0bd80d90056 0x11c43880ab0102 0x356180841b0a86 0x35405584bb0a85))))) (q (q (q (q (w 0x342206ac41b1d4e 0x21c41628d35157e 0x16544784183808e 0x153c33e862b1a86) (w 0x364137818312ea 0xa4404088d702f6 0x34d45f5801f0056 0xebc06a85b9058a)) (q (w 0x11c43880ab18ae 0x350c47841838a86 0x19f4315861505c6 0x60c2398c7d0b3a) (w 0x1bc453c8beb003e 0xa44162827b1a6a 0x5ec06c802b04de 0x3542dc808111ae))) (q (q (w 0x21c462b80ab075e 0x16e41c280470a86 0x150c43883af01aa 0xe1a055cc57008e) (w 0x1a3447140d59732 0x1a3441c418391da 0x29cc1bd43019086 0xc8630881f48637)) (q (w 0xf763c3868d17c1 0x9ec7a382a11ead 0x1a345c142a184fe 0x106e5d080850fde) (w 0x25c2053c2e3014d 0x2e82212c94b0d1a 0x191c212448d8272 0xa440158183014e)))) (q (q (q (w 0x3540558c77003e 0x11a053c26f01b2 0x12341c040d5883a 0xb8c6bc87050e36) (w 0x68c20d40d981fe 0xb8c06c8aeb0602 0x3fc5d08645003e 0x3540c18649002a)) (q (w 0x5e419e83670092 0x20405383cd0792 0x5ec055802b008e 0x2ac0238081031e) (w 0x2ac72f80ab1476 0xe6416e837c8057 0x34941488af8814f 0x27a43bf827d165e))) (q (q (w 0x7843b1875f143e 0x3561e480468157 0x16bc2d8842d1419 0x1236329806681b3) (w 0x2ac26b44bb808e 0xd7c1ee40ab87e2 0x143658789de89e7 0x150e02382c516a1)) (q (w 0x11c1b2835f04d1 0x5e428684208aab 0x8141e58291059e 0x20432480150792) (w 0x1554323841503c2 0x294015865b0a86 0x3c2210c04710e2 0x814261899705ae)))))) (q (q (q (q (q (w 0x108c10f81d307ce 0x180c4f382690522 0x10540f08af10c0a 0x5433280a50c8e) (w 0x19145528d490102 0x21c421085550c92 0x2aa078c02b008e 0x191c20a8f5105a6)) (q (w 0x13e402480ff09c2 0x2a946a480f10ad6 0x54332802b0c8a 0x20421085550c92) (w 0x2ae0238871014a 0x11c12385ff0791 0x167a078c02b04de 0x3c406a8489059e))) (q (q (w 0x3c4420a80a5008e 0x54102804713be 0x191c0558649154a 0x11c43880810aaa) (w 0x19840238c450157 0x2ae01580ab0a86 0x356023836509e5 0x484346820f1259)) (q (w 0x9bc14882c31866 0x20432480150156 0x3d3c5d040f1808e 0xf241e6833d02f2) (w 0x20400a818f01e2 0x7c32480670306 0x149c1808bbf0c6a 0x11c01585db0d02)))) (q (q (q (w 0x3c632380ab1cbe 0x2bf420d8bcf0601 0x397c0338183179a 0x2e8408580f101aa) (w 0x192400a80ab031e 0x1b4478880470102 0x2e8408583330e16 0xb8c07880d5002a)) (q (w 0x19c0c18645003e 0x2ac0c78e5f0c92 0x10940f080470102 0x11c0558081031e) (w 0x3d8451d40ab8c8e 0x3c60558a390056 0x27a413d811708d9 0xa443d887ad143e))) (q (q (w 0x315c1d78abf08e6 0x174c519835901e2 0x2ac51d8a390056 0xb8c25d88f0822f) (w 0x18ac04088d70c2a 0x34d45f5801f1442 0x3b645198359058a 0xac51c85d3008e)) (q (w 0x45e08b80ab1476 0xebc08b854d01b1 0x3c455f847318ae 0x174c51983590522) (w 0x2ac51d802b1472 0x8645bf824681b3 0xd6451082c50596 0x11c1378a330d02))))) (q (q (q (q (w 0x28e451d89db0ba6 0x3ce2078c02b0156 0x159c547835917d6 0x28e42e980d901e2) (w 0x11c01580ab1476 0x28ec15f83848057 0x2ae023802b1486 0x11c15f8d291449)) (q (w 0x36651d802b1486 0xf3406c8f2d19c9 0x177c69a804b057e 0xac52180470156) (w 0x28c418e867f1476 0x11c05585df1a6a 0x36651d802b1486 0x290c0408c151a35))) (q (q (w 0x137a078c0470056 0x2040fb8ccf006a 0xac5218047057e 0x34603f80d0806b) (w 0x1e544d88035035a 0x5645ad854f0b46 0x19fc00f81330a02 0x3c407285c70712)) (q (w 0x3644ba8a87043e 0x34d40a9804b063a 0xf340bc8a310102 0xafc694835902f6) (w 0x16e40158a43008e 0xd651d80ab0bbe 0x317c10689cd09bd 0x34fc6578389000a)))) (q (q (q (w 0x394518808116b6 0xf3430480ad0b8e 0x11c0158a43057e 0x19fc66c86428097) (w 0x3a640f680ad0096 0x86c10885c70c12 0xd40e58cdf1aae 0x28c469483cd06b2)) (q (w 0x290c0408a3b057e 0xd633380470056 0x7c0eb8d1b1969 0x366409c86bd1e56) (w 0x288c0bc82b10306 0xd9c02480fb067a 0x356453683dd19f2 0x21c40c7802b1486))) (q (q (w 0x12e0238081006a 0xac521823507fd 0xb8c70b8be68157 0x2824340801f04ca) (w 0x60c02583010a4e 0xcf41b380490156 0x288c1588cf902f2 0x2040c78a6d07ba)) (q (w 0x21c40158a431ab2 0x21c45d08047006a 0x352025c047006a 0x2ae023803510e2) (w 0x356736868d0fdd 0x5e45d0873d1259 0x11c0408015031e 0x1a346ed8ac30d1a))))))) (q (q (q (q (q (q (w 0x540158a43057a 0x36632380470102 0x20dc1f8873d1741 0x35406c894f16f2) (w 0x192400a8647084a 0x166c31d867d031e 0xf241e58179057a 0x21c4055802b1486)) (q (w 0x11c040804b006a 0xd44388d5907ba 0xd60158a43008e 0x574054844f00f5) (w 0x9b44e785b30d02 0xac411c85db0516 0x290c02580351446 0x156a01ac0470056))) (q (q (w 0xd451c404b8f82 0x2a601a8e5e80f7 0x340c0568aa51529 0x2041098a870c12) (w 0xa1c017807b006a 0xac52182bf0516 0xf3403d8647008e 0xac5218047057e)) (q (w 0x29ca017c0351cbe 0x11a055c1dd03ca 0x2b60158a431bfa 0x325206ac64500f5) (w 0x1dfc03f8d1903ae 0x35e4171870917ce 0x8d4201823702f2 0x160419e823902f6)))) (q (q (q (w 0x99420b84150c0a 0xd9c02480fb057e 0xac521802f1462 0x1ec05680a5008e) (w 0x35400f402f806a 0xf22017c0a9005e 0xafc01a802f0aaa 0x2a40158a43008e)) (q (w 0xae01a89df00f6 0x5a017c2bd0ff9 0xac0a989090312 0x29fc0bc85e2806b) (w 0x34ec01a82d50796 0x2db47d2856f0ffa 0x195401582410c9a 0xd45c2404790d6))) (q (q (w 0x2fa469d813312d2 0x330c2e287b8806b 0x1261208a8f16da 0x321448481890a71) (w 0x25a401a804905ea 0x34ec06e89310266 0xac3fe886b17d2 0x6243a68cc2806b)) (q (w 0x2e2c4848a8f1306 0x11c01a80811376 0xa0c04e886b0ffa 0x1fc06e8d3b0f46) (w 0x2fa4030813312d2 0x9041c382411262 0x26c3d140358fbe 0x2d1c5954047813a))))) (q (q (q (q (w 0x14444f486d11b4e 0x11ec3538685137e 0x24c4435807f12a6 0xd4023858b0ffa) (w 0x65c3e540358056 0xac47689051386 0xac04b8016808f 0x5e451187c6802f)) (q (w 0x18615e8b4c8093 0x173203dc02b1e65 0x6bc53840a584ba 0x278a054c1b10366) (w 0x2b610182e3067e 0xac23d899f1ee1 0x26e04d8b0481ab 0x231c17182770fa5))) (q (q (w 0x2246c240d98056 0x42c2ad40f19e8e 0x19f46968c18822f 0xac433863b1b3e) (w 0x36ec3cf830d1d7e 0x21644338d9f02f2 0x48601581a3104e 0x13a4275844b1cd5)) (q (w 0xac5858dbb1662 0x24cc20e8edc82a7 0x20d440880fb02a6 0x2434492887f125a) (w 0x367c09080970122 0x36bc0bc81a3034a 0xa4404082cf1452 0x24c2090cc5d0056)))) (q (q (q (w 0x7a0a9c121075e 0x194400f4159893a 0x5ee31b801e82bb 0x190a0c1c629003d) (w 0xbec00f418f8c1a 0x7b601583c2835b 0x152a102c60d05fd 0xac2a3420f8056)) (q (w 0x84e30684a28423 0x7a10cc4a1003d 0xac2fc421b8c4a 0x8e601585f4846f) (w 0x17da123c02b0ced 0xac339425d8056 0x9b6015854884d3 0x1962141c02b0ce9))) (q (q (w 0x183417e42d38c1a 0xbee01583be85eb 0x7a17ec02b14ad 0x183454742ff9596) (w 0xc760158ae88603 0x1f0a1d7c02b0e5d 0xac6dd43bf8056 0xf3601586dc8787)) (q (w 0x2c221eec02b0fa1 0xac4df43ff8056 0x105601586848807 0x2cc220bc02b1619) (w 0xac338441b8056 0x37e30680de8843 0x2692211c60d1161 0xac4d544258056)))))) (q (q (q (q (q (w 0x12260158b90889f 0x1a9a24ec02b1a1d 0x183432044a18056 0x12ee3068c968947) (w 0x2af2261c02b0fa9 0xac3e544e98056 0x13ce0158e1e89d7 0x14e2286cddf003d)) (q (w 0xac71845398056 0x151e0158c3e8a87 0x2e1a2a4c02b1439 0xac5f6454b8056) (w 0x15fe0158e508aab 0x14ba1f5c02b07d5 0xac29a452f8056 0x161e0158e3c8a6b))) (q (q (w 0x3a422c6c60d16d9 0x189c00f458f8056 0x16763068bd08b2b 0x36822cfc02b1179) (w 0xac35545b38c1a 0x171e3068e708b8b 0x2c8a2e6c60d1a09 0xac4fb45cf8c1a)) (q (w 0x178601586f48bb7 0x3d122f2c02b1e85 0x3d3400f45f58056 0x136015804c8bef) (w 0x92217cc2f9003d 0x18345cf42498c1a 0x17ee3068fa48bf3 0xef210bc02b042d)))) (q (q (q (w 0xac22a43bd8056 0x17f63068c1688ab 0x30b208ec02b0239 0xac46345ff8056) (w 0x3de01580f68c23 0x1702009c02b0025 0xac35a45c18056 0x187e015878e8c37)) (q (w 0x2f0a310c60d1531 0xac0b346258056 0x129601584a482cf 0x2eda313c60d0d21) (w 0xac4f746298056 0x18de3e6801e8c6b 0x2c7231cc02b1845 0x1834627463d8c1a))) (q (q (w 0x178e01585e28c7f 0x379a299c02b0a65 0xac15546418056 0x190e0158a3c8557) (w 0x32da322c02b135d 0xac4e2464d8056 0x19460158ac48c9f 0x227a32cc02b16ad)) (q (w 0xac58d465b8056 0x198674b801e8cbf 0x1aea337cbf7003d 0xac63046718056) (w 0x104e01584128ce7 0x213200fcd6d003d 0x183410646758056 0x6660158198841b))))) (q (q (q (q (w 0x112037c02b00dd 0xac27e40458056 0x5f6015817c89fb 0x75219cc02b0671) (w 0xac1f141d58056 0xf8e30684848057 0x389a242c9c311d9 0x327c47d44fb89f6)) (q (w 0x19de0e48a628c1b 0xace15c82b30015 0x3792342ce61042d 0x24ac343c4150a9e) (w 0x113c47446899252 0x97c12e468d91d6 0x3abc45f425f846e 0x35a2348c8eb11d2))) (q (q (w 0xb8c31346a78906 0x3abc46046ab9182 0x237a35ac9011206 0x1aee47688e30d16) (w 0x219235ec2e3075d 0x1912363c8410302 0x140426f46cf85c6 0x1b5604981768a03)) (q (w 0xc7436ec18110a1 0x187e30f8a428ddf 0x23120c8c1911615 0x192446b46f18d16) (w 0x36bc1af83548deb 0xe601c88c486ab 0x1be6462868b11a5 0x12de56884b701bd)))) (q (q (q (w 0x2ca44678cb919b5 0x12dc1ee85cd0efa 0x234c37a80151196 0x151426044b7918a) (w 0x1ce43c484b68983 0x230c46588c508ee 0x235c26085150a32 0x1384107847311a6)) (q (w 0x12de4668511105a 0x130646787370b81 0xe62708039096d 0x1b7401c83c30ed9) (w 0x13843774039905a 0xe64648039105a 0x138446486dd1615 0xe601c88d9105a))) (q (q (w 0x230225bc75d07b9 0x61c0c6880b10de 0x173637c88c88a8b 0x5e4428854511ad) (w 0x11ec0e145459192 0x2afc4a987fd1262 0x254a0e1cb630522 0x540e184730942)) (q (w 0xad40c98a43074e 0xc8c5b182c7058a 0x289429385110bbe 0x7d42ef868103a2) (w 0x12842398c588387 0x290c0448548858b 0x1fbc1c28291056a 0xb144a582d10db6)))))))) (q (q (q (q (q (q (q (w 0x1444512851f0cf6 0x196a044c5df03a2 0x182c40a88fb068a 0x13844c884f90422) (w 0x28942c885230112 0x1db40e885df0a22 0x2260e1859d0786 0x222162c48b1765)) (q (w 0x28942c882c50326 0x167429385df03a2 0x177c34086470386 0x214a044c1c30946) (w 0x37820e1cd931882 0x1a843db878b1572 0xb1619f83430db2 0x2a1a163c2991c69))) (q (q (w 0x1942168c1c9046a 0x105425086a50a22 0x148e2e582468947 0x16461978dd50659) (w 0x20f22e5cdd70339 0x177e4a488610302 0x1b6c1f380431685 0x147e28f860b859e)) (q (w 0x181a32dc00900fa 0x114e16785dd08a6 0x114c2ef865b01d5 0x2042a28089156a) (w 0x3b5a2eec5271b36 0x1f42ee885d0a3e 0x151404485df08a6 0x149c6cd8ab50102)))) (q (q (q (w 0xec098451f8012 0xd8c00545dd9b56 0x1c9432dc3c706ba 0x131e25f84c70bba) (w 0xf9c305804300b5 0x217476b84c70db6 0x114c16785df0a3e 0x15140448179156a)) (q (w 0x1e7202dcd9b0102 0x115a263c8890302 0xec3058e93005a 0x3ac32d807d098e) (w 0x114c2a2808900b6 0x2ad42ef8081059e 0x16e28f81791b36 0x3e444818b001d))) (q (q (w 0x322a02dc52700b5 0x3640b344538dbe 0x131e29380ea81b3 0x131e263852706d1) (w 0x9f228fc66717a5 0x2d8434d81d90536 0x89c06c816d82da 0x184450f839d0732)) (q (w 0x36cc45783cd0b1e 0x24444a788e30272 0x15140c08887128e 0xe660bc851f0102) (w 0xc2c1d8825904f5 0x238430a43b186ee 0x13a411085dd8aa2 0x1de439183b106f6))))) (q (q (q (q (w 0x4ec0f081df0d3a 0xebc199813d02d6 0x1c3450f82e301b2 0xf743d583cd0d52) (w 0x310462386148763 0x5b43bc830b0626 0x184411082270d3a 0x4040b486450b1e)) (q (w 0x1c343d583b1020e 0xb8c1e683dd143e 0xec66d98a4282db 0x20cc417884302da) (w 0x199c1cc88291076 0x147c04085450766 0xd7478b416d82f2 0xe662638ab51b36))) (q (q (w 0x2fe41cc8bfd1915 0x5e402d8d9b02da 0x105202dcab5098e 0x7d446b416d93d2) (w 0x131e32388d68733 0x191c27084c10029 0x231446684f909de 0x131c65c44c191ae)) (q (w 0x184c2a685d909df 0x232c3b384b30952 0xe421e81511186 0x232418e88d90982) (w 0xf743d5854509c2 0x12cc23b88c48967 0x23242a284e1084a 0x13842a286f08967)))) (q (q (q (w 0x2dbc27745d99192 0x176446984c10a9a 0x131c33488ce89df 0xf743d5877d11a2) (w 0x1e2427783ff155e 0x11dc1ed87531b86 0x232c21285d9118a 0x1514270831d0a26)) (q (w 0x130421e84b31192 0x175422f443d9186 0x1f8c03b843d086a 0x176446988c508f6) (w 0xc74212851108e6 0x232401c854509c2 0x34c10240398982 0x10d61c48163062e))) (q (q (w 0x161a21ec5450b99 0x1eac1ee445f8a22 0x130638683cc8967 0x33cc49144ef8666) (w 0x173651583fe8a9b 0x191c27385c10ed5 0x7440e681d31292 0x206407f89271032)) (q (w 0x15b42b4866506ce 0x175619e8a7481ff 0x84421285130d4d 0x199469484e112c2) (w 0x1db419e833f0522 0x15b41e1864309d6 0x244c44585690aba 0x74c51988a31292)))))) (q (q (q (q (q (w 0x192c46681d1039a 0x10942ea82168abb 0x180c69484730522 0x25242b585690ada) (w 0x15b62dd86868ad3 0x30f4521829f1369 0x15a44b0856d12ba 0xe5c473858d043e)) (q (w 0x159c1e6855d143e 0x28cc0fa88a30ad6 0x7340e886470ed6 0x157632588cd03a6) (w 0x252421284e101fd 0x74c0e88649110a 0x23fc32588cd039a 0x11e4493455d8aba))) (q (q (w 0x11cc753894912c2 0x21ba2aec9690aba 0x30bc4b4855d02f2 0x3fc1b5455d8aba) (w 0x2214466855d09fe 0x74c4b486490c96 0xf940e881cd07c2 0x73612b823281ff)) (q (w 0x236a0e8c87d1111 0x5820e9c8ed0d72 0x100a02fc05f00d2 0x3c39240699166) (w 0x214c0c3880c801f 0x5e402f8d9a86d7 0xd8e1b189ec80bf 0xf8607f88091911)))) (q (q (q (w 0x30721f2c2bf1485 0x3c62a383cd01e2 0x26b21f3c0ff07cd 0x3fc4cd44ff81fe) (w 0x3607f800c8abb 0x1a005c0ff0015 0x3fc5a4400781fe 0x15a607f89908acf)) (q (w 0x13e22b5c0ff1745 0x3fc60944f981fe 0x176607f8c828bab 0x34ca2efc0ff1911) (w 0x3fc6a5460381fe 0x196e07f8d7e8c17 0x21e2334c0ff1791 0x3fc4c646a581fe))) (q (q (w 0x1b7607f8e2e8d4f 0x56a36dc0ff0db5 0x3fc7b5415b81fe 0xa1607f82848ddf) (w 0x10a2378c0ff1d55 0x3fc310442981fe 0x188e07f86228c43 0x2e2a37cc0ff1665)) (q (w 0x3fc6d546ff81fe 0xd6607f83588e0b 0x2b02384c0ff15a5 0x3fc6b9471f81fe) (w 0xace07f82b28e47 0xcc207fc0ff1b9d 0x288c5f040ab8156 0x254c1e5835f06ca))))) (q (q (q (q (w 0x27d409e80aa8e5f 0x238c1ee83af0836 0x251c488894b05a2 0x5d2055c24f1192) (w 0xa1c03f81d7141e 0x3ec055835117e6 0xcf43778367102a 0x5e442e80811192)) (q (w 0x28c443882bf0e5e 0x39632980e48157 0x1662055c0ab12a5 0x1bbc4a943518cee) (w 0xf14168872f078a 0xf161e4872f0102 0x255433bcc331631 0x254a377c94d129e))) (q (q (w 0xa4415e86ef083a 0xbf21e2c0ab078a 0x1be440a807f01f6 0x23241e4895306ce) (w 0x1cbc0bc885d0102 0xa4415e86768ddf 0x25544a6894f0dde 0x21c6df46778156)) (q (w 0x19da377c9230fde 0x248a072c3c501ca 0x4e441c81a31ba2 0x42c201841b0da2) (w 0x217404088c9002a 0x1cbc07288e302f2 0x1a6c2a7817e878b 0xccc1a3834103ce)))) (q (q (q (w 0x1b8c1d382e31af2 0x1fbc31880830d2e 0x20e40d081a3102a 0xbf457e813d0276) (w 0x251c48888870836 0x238c0bc80811192 0xf744fa84030da2 0x25344a783ff155e)) (q (w 0x20540d28ec082ff 0x100c0bf86d101f6 0x248c47180811192 0x217413780e5078a) (w 0x1262055c0ab0e5e 0x1a425380cd1396 0x13c04983f10b82 0x114a066c2fd0836))) (q (q (w 0x3960d0880918ce 0x48c0bfcd010795 0xd5464941a7834e 0xd066ac82bd1e82) (w 0x26a44368b191aa5 0x28c420e829110ce 0x48c0d38d010792 0x21b20d3c34110ba)) (q (w 0x26a420e83418802 0xf2c51882bd02f2 0xd9c07288270792 0x69e42e8853034e) (w 0xca410b435590d6 0x1d3c22c8856878b 0x16e4594891c88a7 0x2abc234899508e6))))))) (q (q (q (q (q (q (w 0xf4420183ff0e9e 0x1166486859b07a6 0xafc0738c6707c1 0x15ac0a2816281cf) (w 0x6346fe88f487c3 0xf5c551449982f2 0x66c46e867787aa 0x29e43f482c11536)) (q (w 0x284c3ad807f010e 0x194c487810b1c96 0xf541e889110932 0xf564868459122e) (w 0x3b6c3af89e90891 0x22a4329890f0216 0x215c1e983d107aa 0x160464d87e887ab))) (q (q (w 0x11a42ba808708e6 0x1d7c4f4877f08e2 0xf4c1e8810b1db6 0xf5448a890f07ae) (w 0x11261d3890d10ae 0x116622484b30ced 0x1fa410b818910ad 0xa4415f82c111ea)) (q (w 0x90461e80d70c12 0xc04191845911ba 0x11a20c4c3d50892 0xf4c1e8890d02da) (w 0x1e020c4c18908e6 0xf441eb857b08a6 0x24540c488a903c2 0x192476d418987aa)))) (q (q (q (w 0xf743be857b0652 0x24541eb83d1123a 0x6260c484b707aa 0x1682224c77f0829) (w 0x1e442ba84690e0e 0xf7420a877d13d2 0x24541eb83d307a2 0x24340c4891707aa)) (q (w 0x16e293805a8313 0x263a1eac2531169 0x24441e983d102da 0x5b60c48919121a) (w 0x24720c4c3951e15 0x5b60b688c30c96 0x90c677814d036d 0x3d407c41b783de))) (q (q (w 0x2b5430d40f582da 0x1b6c30340f98b36 0x217407d841a83df 0x123c26f43d1902a) (w 0xf4e2ba861907d2 0x290a1ebc47504d9 0x309c6dc43e99d66 0x114e03f88810e4a)) (q (w 0x290c4d98a3703ed 0x116660f8d8483ef 0x38a24cce8d0409 0x72445d40e38936) (w 0x364c0278c7e8937 0x1c343e08bcd0666 0x3c9a259c16d1362 0x232c02646079e02))))) (q (q (q (q (w 0x25c13e81af078a 0x105450283cd0a96 0xa7c43583c582da 0x23c34946779262) (w 0x2d82371c16d012a 0x1be60b6801700aa 0x223233bc6771305 0x1c1e0d781b51d2a)) (q (w 0x1f72397cd7d1275 0xf0417e47359a22 0x1cee4d883cc8783 0xe1a030c1a500c1) (w 0x1d3c600473d8c16 0x6044a747499ef6 0x190a3a6c84310ce 0x3e0a3a8c905090a))) (q (q (w 0xb7412882031a3e 0x15543a880470da2 0x2254201841b0986 0x210c476886712be) (w 0x5b44828197090a 0x2fc040815d008f 0x65e0a2814d0266 0x24fc3a8c6491305)) (q (w 0x100c368874d0f82 0x234c0a288670266 0x18044824197832e 0x219c0c3894e8eb7) (w 0x14ec1ab86248ebf 0xd5e1d3893f032e 0x1d8e0b686310185 0x4c410a82670f0d)))) (q (q (q (w 0x10c05d80b51a16 0x3a43b187f9033e 0x138c03f8c6f0ad6 0xbf420d86d108e6) (w 0x225420184a1063a 0x13e4476851112be 0x253c433810b10ce 0x2b8c28483a7127e)) (q (w 0x253c1ab8219032e 0x10c51640bb91a6 0x62c0c687f9120a 0x207c4a784f901d2) (w 0x219c3a6875f0ad6 0x142457180bb02f2 0x5744c18219032e 0x18dc2d6838e8177))) (q (q (w 0x143c05d8005035a 0x32ac00481970432 0x2ee10c81970012 0x1092098c0770f49) (w 0x30240d6c4a508ca 0x24fc40f80fd05fa 0x130a10cc94f031a 0x204476848518de)) (q (w 0x149419b842884cf 0x3084069819f02c6 0xcde0cb80050012 0x100c3a78c33165d) (w 0x32521abc92d12e2 0x7c6004835703e2 0x1e1c0f48df7051d 0x1fe404f808703e2)))))) (q (q (q (q (q (w 0x99c69b8985066e 0x23b407082d7032e 0x2414178893f125a 0x260a04fc8670102) (w 0x58c292842906b6 0x1efc0c48843033e 0x318c1ff83cd0e36 0x65c433809f1486)) (q (w 0x2461080d305ae 0x20448288ed000a 0x253c28885da813f 0x24b44338c6f0a12) (w 0xa9c70341e98ff2 0x36741f580d50546 0x253c0858087072e 0x6844338985120a))) (q (q (w 0x29f40bc81e91a6e 0x257c44a80050ff2 0x234c49688ed032e 0x248442140d582da) (w 0x24820f4c179033e 0x10c1f088430e9a 0x34c16b81e9024e 0x219c00280091842)) (q (w 0x175427d898283d3 0x219c08581e9130a 0x3084069819701aa 0x23b407080050012) (w 0xc5418181cb11a6 0x24fc04f80bb05ea 0xccc3238f56813f 0x290c1ee89f51306)))) (q (q (q (w 0x27c29d88d305ae 0x6643fc40d3927e 0xf2415e894f1812 0x190206ac92d103e) (w 0x7a6288894f1812 0xcbc385850913ca 0x34c06a8905068a 0x234c17a853b062a)) (q (w 0x2ec07082d7032e 0x27c40f893f125a 0x2040f4850881a7 0x3840cb83c30eda) (w 0x1d44069809f125a 0x23840f2869c813f 0x5b40858b250666 0xe2c567867c81a7))) (q (q (w 0x87c63185e081ab 0x3543dc8d311486 0x194c4b883011736 0xbdc469850f0176) (w 0x65c07080091956 0x5e450c40d5813e 0x2c945e6827b067a 0x28144fa886718c6)) (q (w 0x100c20a83dd0da2 0xb5c10f82411486 0x2465582f711a6 0xbf20f4c19701c2) (w 0x7a41c541f18216 0x318c0f841e9832e 0x234c5f48a4310ce 0x24143008cab05ee))))) (q (q (q (q (w 0x3540f4c93f03d2 0x65c00480e1013e 0x11e6378046813f 0x281453d8e390a8d) (w 0x2df206ac16d082a 0x7a475484c50c92 0x65c00480e1013e 0x25e204fc1970712)) (q (w 0x6b44e941978a9e 0x241404088d30e76 0x86460480fd030e 0x24fc433892d103e) (w 0x2da425040fd929e 0x44c0f3847507e2 0x6b434e869f0dca 0x106c17e813d0126))) (q (q (w 0x5b4201874f0a96 0x63457b890483d3 0xccc42181ff03d2 0x1b444fa833d16aa) (w 0x2fc20183dd075e 0x253c496895f112a 0x27c47682e301fa 0x219c49f810b0176)) (q (w 0x195432585c48177 0x144a780bb11a6 0x5b453b40bb8ea2 0x7c60b6869881fb) (w 0x1a72000c16d0001 0x5b434f421982da 0xbc60b6889284cf 0xf6a17ac16d0ecd)))) (q (q (q (w 0x5b439c432f82da 0xd5e0b68a2e866f 0x1a5a1adc16d0d25 0x5b45b5438f82da) (w 0xf860b6842087b7 0x2e9a210c16d16e5 0x5b458a442982da 0x8be0b6822e890b)) (q (w 0x3572262c16d1869 0x5b46e144fb82da 0x16b60b68d948a77 0x302300c16d1b95) (w 0x5b429840c182da 0x13ce0b684f28a63 0x2d8231bc16d1bb1 0x5b4539464182da))) (q (q (w 0x1a4e0b68dea8cfb 0x50234bc16d1ced 0x5b4176414182da 0x1a660b68e5685db) (w 0x3dca026c16d0099 0x5b46c1469d82da 0xef60b683bc8d3f 0x278207bc16d01ed)) (q (w 0x5b4009473982da 0x1d7e0b689d88027 0x44a276c16d09d9 0x5b4061411382da) (w 0x1d8e0b68d128187 0x193a326c16d0c99 0x5b432f464f82da 0x104e0b684128cbf))))))))) (q (q (q (q (q (q (q (q (w 0x18c2037c16d00dd 0x5b40ea463182da 0x5f60b6817c83ab 0x12ba18dc16d0635) (w 0x5b419c44af82da 0x3360b680cc8673 0x290c7ab8bef0799 0x2964482416d91a6)) (q (w 0x1dde23181728ecf 0xda23c0c0811391 0x24413340eb81d6 0x1e161bb827a86d3) (w 0x287c0b987879b0e 0x30041e686d10e5a 0x1e3e24780688f1b 0x209a2aac1390aa9))) (q (q (w 0xcca1a0c85d0682 0x138c17a479385ca 0x12844ce8b6909ca 0xf0c3b6841513d2) (w 0x5660ac850885eb 0x1ffc48586071049 0x345c0c5818d030e 0x8ba303c86d12aa)) (q (w 0x112468c479584ae 0x21b40858d468893 0x192c4c54799928a 0x44a3ccc79911b2) (w 0x133c1ed879d96d2 0x111439847ad820a 0x27479447b18816 0xfc452a81728f7f)))) (q (q (q (w 0x20d23e1c4710bd2 0x1f0c46f88591f06 0xfc45d586988f87 0x1f1e2178bd88d33) (w 0x1f2e1bd805506f9 0xc9e26183270835 0xace15980ed0f49 0x3cd23d2c35b0d35)) (q (w 0x63442947cd813a 0x63448547cf91b6 0x1cc43e47d190da 0x15040bc80b914ca) (w 0x1b6c0ce87cd172a 0xedc1bd40b9833a 0xf344fa86a91af2 0x1122a0c2e307ba))) (q (q (w 0x5f4343404588f2 0xfc42738a408f9b 0xeac03784ea8fa7 0xeae0eb844e80df) (w 0x1f561f88d6b0805 0xcb23edcfa911a5 0xf24143833d03ae 0x1c2c38e8381043e)) (q (w 0x1104250438185c6 0x100c3a7847508da 0x43e1c7810e8883 0x1f8608a803b04b5) (w 0x214a05cc2c10171 0x61c43547e99d5a 0x130462047fb9046 0x310408d83329033))))) (q (q (q (q (w 0x2cd41d7411b85c6 0x3c040bf482185c6 0x1fec6c48ed71067 0xb7e16f8179030e) (w 0x18541ad85650d35 0x6c41718221044e 0x20f662884ee906f 0xb245f08daf12a5)) (q (w 0x5e416f8bf50586 0x21161c7873e85bf 0x59a16fc2df1b11 0x59a426c0d91d66) (w 0x78440c48578c82 0x1634521833d190e 0x1dac32d8db315ee 0xe9c6338f0117f2))) (q (q (w 0x2042a281790ca6 0x6045f0481985be 0x21865fe8cb11916 0x206416f817917f2) (w 0x1b1e363894c9033 0x5e416f8bfb1031 0x1a6c34988569033 0x89c11081d903be)) (q (w 0xf3450f827b04fa 0x1c005800e844f 0x215e324858a801f 0x19243a548199032) (w 0xff43f0812f0856 0x15ac01d84f50cae 0x6146cd819d022a 0x1152215c81902f2)))) (q (q (q (w 0x194c32b855918b6 0xf3450f827b043e 0x2f4148807f0296 0x1dc05a809d1486) (w 0xec0bc8d9b0aba 0x59440c819d030a 0x10ac0bc855d00ee 0x20640c2819d1b36)) (q (w 0x1c1fe8a688857 0x156603b807507ce 0x192410a865706d9 0x4bc0778559017a) (w 0xec21587e10252 0x6146cd819d022a 0x252a094c81902f2 0x1f3c471442b9a9a))) (q (q (w 0x215c01d81848ab3 0x1b4c0af474b9032 0xdb410a8be31486 0x4bc3f086570c92) (w 0x6143a58179022a 0x1d6a08ac819033a 0x15a4282436d9632 0x61408a84f109fe)) (q (w 0x45426d88190252 0x4a6329842a822b 0x136e24f81450a0d 0x45426d8cd703a1) (w 0x290a26dc8191b36 0x26c18783bb044e 0x5a410f82830d7a 0x130c6f687c502d6)))))) (q (q (q (q (q (w 0x23ec1cb82e30786 0x366c443894710ba 0x5a640c819d0ab2 0xa44094c5490251) (w 0x2d405e8a4300fe 0x1cc0bc86db0172 0x10c6cd811503a2 0x2e640c819d030a)) (q (w 0x57a05ec8190251 0x37dc0364129853e 0x4a405e807f18f2 0x20640ce8d9b00e6) (w 0x26c159805c80db 0x2e43b3806d1486 0x15640bc82e302d2 0x366c08a81d100e6))) (q (q (w 0x20640ce81850086 0x1b432b854480db 0xbfc2b585210a22 0x4540e8814909b6) (w 0x281a036c8191b36 0x444074856b0aba 0x61426d852500da 0x1b640c819d1b36)) (q (w 0x127c0a28cc90c0d 0x255204dc8191b36 0x52462680b98fa2 0x454036809b03a2) (w 0x4ba036c8191b36 0x10c059821509ba 0x39f42ae83e70016 0x10dc76180ed01de)))) (q (q (q (w 0x1cc02f814900ca 0x26c05c81d10a4e 0x366c0c2811502f2 0x17e0368819033a) (w 0x11cc36d829106d9 0xf9c02180b50166 0x19421b8e831dda 0x6140bc80730872)) (q (w 0x19640c819d1b36 0x14942b5804301fd 0x1940e880e902c6 0x366c0c2811502f2) (w 0x742021c819033a 0x17c0218149028a 0x45440c8d9b00da 0x17e0ff87108087))) (q (q (w 0x39ea032c2c11485 0x1d417781d1028e 0x614021811502f2 0x1b640c819d1b36) (w 0x10c40c8b8d1b35 0x2c644fd80b880eb 0x11cc40c8d9b0086 0x2d414882cd0eb6)) (q (w 0x1ac031805d1dda 0x2c0208075048a 0x10c0bc814702aa 0x20640ce8d9b030a) (w 0x8540ad405d80da 0x58400680411b8a 0x50c08880e902aa 0x4540bc805d03a2))))) (q (q (q (q (w 0x6746cd81850086 0x38a02ec06d1032 0x1041f3800d05e6 0x50c08880e9140e) (w 0x1dc0e8855d01fe 0x674036805d00e6 0x20640bc81851b36 0xf32020c043022a)) (q (w 0x1ed2021c29f009a 0x20747808c6717f2 0x1b1c0c581870fee 0xdea02eceed10ca) (w 0x1a6c55b8221064a 0xcfc1db83bd0dc6 0x18e50f83bb0686 0x18d2036c64712f9))) (q (q (w 0x19244be4073891e 0x7c43a2843280eb 0x42c02e841a80ef 0x23444328075127a) (w 0x21c42f3409b8102 0x3bc135845d031e 0x58c0b286810cfe 0x4e442081a11d0e)) (q (w 0x23ac432809b0266 0xccc1ce805e8167 0x1c6c4fa8aad014e 0x2d547a786cb0d9a) (w 0x2cc29388410272 0xecc02e895b1122 0x1d449e810b0232 0x234447582e310ca)))) (q (q (q (w 0x148c197405f8102 0xd343888713073e 0x2ce1878282814f 0x1eba053c0a70616) (w 0x2d6248862d09c6 0x42c02e83eb1255 0x2044688075127a 0x7fc27740bd90ca)) (q (w 0x4642e680bd014e 0x17c4bf80b50766 0x24f408588eb05c6 0x204468886500ea) (w 0xb8c1d7889112b6 0x204468810b11d6 0x2f603a893d10ca 0x1fdc071c0611485))) (q (q (w 0x1214318809101df 0x2244272811306ae 0x24f4085805d12b6 0x219404088d100ea) (w 0x102c00e873081ff 0x24dc6328111841e 0x2c0429b804f0216 0x2c9438589e50ec2)) (q (w 0x3fc4be411585c6 0x2c0438586d1022a 0x256c4488b250a6e 0x23ac17180b500ba) (w 0x219404088d10216 0x2f428b8075127a 0x1f0208ac05f12fe 0x204468805d01fe))))))) (q (q (q (q (q (q (w 0x1d449e897d10ca 0x23ac17180b50e76 0x219404088d10216 0x2f428b8075127a) (w 0x24aa07fc05f12fe 0x1db426b820f08ca 0x17436686c90eba 0x319408884d68253)) (q (w 0x4f4201876113ca 0x17407f81290f82 0x219403a893d0216 0x2344475895b1122) (w 0x25fc05e85170102 0x102c10740ff80be 0x145c300811309ae 0x794036896e8223))) (q (q (w 0x1a82036c08111a2 0x1214556839f0736 0xccc0ff811100da 0x1c6c4fa875d0eda) (w 0x2f3436586cd0d92 0x25fc05e811501fe 0x224447582e300be 0x24f4085805d12b6)) (q (w 0x219404088d100ea 0x25e475e87f680bf 0xcca036c47f0902 0x1b243818bcd0036) (w 0xeb405940bd8216 0x2c9419981ff069a 0x20c07740b38216 0xcdc05940838122)))) (q (q (q (w 0x9b4366806d13ea 0x1f14041876d179a 0x210427d8b53017a 0x138c272897d1a1a) (w 0xecc02e895b1122 0x219408c808111a2 0x17c033897f127a 0x1c5c04d813300ea)) (q (w 0x125400e8266817b 0x2f3463284d7009e 0x1dd43b689b10eb2 0x25f2077c10b0422) (w 0x3bc05e80ff86ce 0x204468805d1122 0x26c03a893d10ca 0x3be02e831c817b))) (q (q (w 0x8643878b530165 0x28ac5e6808306b6 0x1dd43b789b10e1a 0x3bc089806d04da) (w 0x34344208137026a 0x224405e80ff12fa 0x23441d9805d12b6 0x24f443281190102)) (q (w 0x1d402f806712fe 0x10d2036c09b0266 0x144428d88410342 0x25fc04d813300da) (w 0x1d4040805f00ce 0x1e9a02fc97d03ea 0x1b602f897d0c92 0xcca03ac0930909))))) (q (q (q (q (w 0xbf4386807f0d2a 0x6b43e94083879a 0x192449e864712de 0x234402e886501f6) (w 0x1b402f881d0102 0x113a02fc97d1256 0x186a036c01b003a 0x3e4204dc05500ae)) (q (w 0x133c1ed40b38406 0x48c52140bd8206 0x3fe11a8a4281df 0x78439083210665) (w 0x4562c086288223 0x254a091c1ad05f9 0x149c41c41298ff6 0x5265f48a42828b))) (q (q (w 0x1094492887f0f61 0x13c00e8123063a 0x1d8426a841b05fa 0x556252801d8806) (w 0x1d84491801d09ad 0x252a00ec4030b82 0x7600e89290246 0x1afc36887270025)) (q (w 0x56e2e089228027 0x57e00e85e90949 0x58604082b10935 0x2340b980570fa9) (w 0x2da423b8dd31ace 0x4244d8875d13d2 0xf7420a831d084a 0x5961f885c1079a)))) (q (q (q (w 0x5a60f382190dc9 0x35e4056c3b50159 0x6b61b08e8a831f 0x10820e8c10b0cc5) (w 0x337423c83f116d2 0x233c44787f483cf 0x1f8c2498dac841f 0x7743f881e88423)) (q (w 0x84408581d11a8e 0x1c343be8707041e 0xf7409d86d10e9e 0x83e2f18403079a) (w 0x11e427184e51bf1 0x1aec59383f119ba 0x23b447488df11ca 0x42c0c7875e8423))) (q (q (w 0x251c49188e31192 0xffc38d88fb110e 0x231210ac3cd0e1a 0x42c439822782ca) (w 0xb4211ac10b1196 0x2da46b34245856a 0x33741f8809300d2 0x260c498889d12ce)) (q (w 0x100c3a783c30eda 0xbf420d804f09ca 0x24a4345897084d7 0x2f43ce8cdc8567) (w 0x259c23c84cf056b 0x260c1358931113a 0x100c3a783c30eda 0xb3611a815e84d7)))))) (q (q (q (q (q (w 0x15d41ad856106ad 0x10bc597854f0126 0x11e40f38b691756 0x1c1c66e83f1164e) (w 0xbbe1ad878285a3 0x8d60af82350565 0xdec1dc816b10a9 0x112217fc2e30c22)) (q (w 0x87c0eb868714c2 0x37a40568b20864b 0xffc38d83c30e4e 0x9fa1abc4b5065f) (w 0x3a1b0c1b1035e 0xb040f7400f801a 0xdb6085841a83df 0x20b4468837f11a5))) (q (q (w 0xd021bfc8c5117e 0x12e45e6439d9a5a 0x303c20186d111ae 0x21ac57387fc875b) (w 0xeb443543b991e2 0x24c47b887fc875b 0xef620186d110d6 0x11ba1edc4b905f9)) (q (w 0x133c43589310972 0x100c1de84250e9e 0xf9e0858398877b 0x25d41f5c0cd1261) (w 0x9a2210c89d0817 0x1b842c84433861e 0x2f605e8112886b 0x1dea21bcb071799)))) (q (q (q (w 0x2ab222ec55304ce 0x242446b898b072e 0x12061d38c0e88cb 0x18dc380449b8216) (w 0x190434d449f85d6 0x163c1db83ae894b 0x158c12e44cf85c6 0x145c13644d58ac2)) (q (w 0x1a74326426d88ea 0x9b41a486a109af 0x136e16e834b0693 0x254c3fe8e890ce5) (w 0x95403844dd9262 0xdec051826d0d62 0x1c6435b89e50c82 0x1c9c394872b027a))) (q (q (w 0xe5c5a283b91b3a 0x262c171847b0bfe 0x227446b87fd0972 0x190431840719262) (w 0x1c7434d86d10147 0xa9c15180ad067e 0xa9e10c86ea84ab 0x275c08382318462)) (q (w 0x4f409d82551272 0x262c17182a30772 0x227446b87fd0972 0x194c607425592ce) (w 0xeb632983ac8547 0x23c426e825500e1 0x1ff2038c59b0caa 0x1c44b3889d0cbe))))) (q (q (q (q (w 0x38a47b0407192a6 0xfbc23542558ba6 0x86429d809308ee 0x10b430c85510ef2) (w 0x1444284850b091e 0x166c19743b98b36 0xfbe46b898b12ce 0xca450f86f9156d)) (q (w 0x152c1e686431bda 0x262c171839707de 0x259c44e893111ae 0x195403888f104aa) (w 0x37ec1c8864280e3 0xaa43548a79015a 0xf34351829f054a 0x235c4c182e30ebe))) (q (q (w 0x15bc32a8967113a 0x199c47880710b36 0xd5c4c542559262 0x19544b388d71306) (w 0x95447880710b36 0x956136811280e3 0x106c049876d090a 0x48e17e81230786)) (q (w 0x1ce2038c0710335 0xa94154808d0126 0x2422194c75f05fa 0x6344a9407180e2) (w 0x1c6484807106af 0x1b4446b8e03108d 0x23c43298c0f0806 0x42c09143ef8caa)))) (q (q (q (w 0x235c4a9898b08d7 0x23c44988967113a 0x11de3298655181e 0x11da23dce431305) (w 0xfbe6a283ef0a4e 0x62223bc1130c99 0x23c446b884705c6 0xfec05083ac8313)) (q (w 0x37b4101833f044a 0x1d7c1cb8b2109d2 0x23c446b898b05c6 0x24c42f68967113a) (w 0x1c41e1872712fa 0x2ce406f43ad8caa 0xeb45ed8ad101bf 0xeb61f780710ca6))) (q (q (w 0x260c194810b14fd 0x227449888f111ae 0x2c0a1f7c56f12ce 0xfba277c5610ac6) (w 0x24241ab83ad0caa 0xfbe112837a875b 0x4721d6c3ad0335 0x1c9c09c8395064e)) (q (w 0x41c0ba411d8786 0x6bc13c8894864f 0xbf403a841a89e3 0x41c080826680eb) (w 0x25c02144ff80ea 0x227449889830a0f 0x1a4c5d7452192ce 0x148e0b9878706c2)))))))) (q (q (q (q (q (q (w 0x14a20acc159181d 0xa4416084eb02ae 0x1d3c3e1807f0e12 0x10b41d684030da2) (w 0x195c60785d30b5e 0x55e1d683010b8e 0x55c292c52716e9 0xe561ca855482af)) (q (w 0x55c1ca85251059 0xc0454b821f11e2 0x4e44234157875a 0x153c5dd8112872b) (w 0x25d442381650c9e 0x1c1c1e1876d12ce 0x99c4be83dd0efa 0x5cc0848103011a))) (q (q (w 0x1b4438383950836 0x303c1ee877d0806 0x1a8c55789310cae 0x39342bd4395875a) (w 0x20e41f8849d1f06 0xe54525894b1246 0x100c3688657181e 0x55c47883dd0efa)) (q (w 0x195c06f4395875a 0x55c1ca852715a2 0x369a06fc8d717b6 0xb0426e4157810e) (w 0xeb418085c706b2 0xcdc34b83d6872b 0xe8e1d181c10d42 0xf3435483230311)))) (q (q (q (w 0x123c54e86168313 0xf5e1ee87ab15a2 0xb8c1eb85270311 0x37c1ca8bdb11e2) (w 0x6261448a4281bf 0x1a4c144c08d02e5 0x190c1c8869b0c82 0x2b415282a9020e)) (q (w 0x195c46b875f0652 0x24c429081e7181e 0x23c44ba889d12ce 0x1b441e1876d1306) (w 0x1aa420187610e9e 0x166c4a980ad879a 0x1f52152c3ad01be 0x123c216806902de))) (q (q (w 0x20e42938d370a16 0xca61f881330272 0x216c32b826b181d 0x9ae06f83ad12ea) (w 0x2ddc28e84ff0ed1 0x3374256811d0f8e 0x24c442d88d70a9e 0x22744ba897d1306)) (q (w 0x9ac47883c30eda 0xa943518aaf0cce 0x37e4a983ad01be 0x195c0eb8e95181d) (w 0x195c607426b8676 0x22744b380f30246 0x18bc4f142a59262 0x1df413582d70c2a))))) (q (q (q (q (w 0xf3435483dd0f56 0x183c052826884d7 0x87c73940a593c6 0xc0c16e8d351bda) (w 0x3354152826b014a 0x17b42cd830104de 0x259c1e686a90f8a 0x24c41368975113a)) (q (w 0x80c19e83970eda 0x37a41e187271642 0x2d7c6838634814b 0xd241a5862f05ba) (w 0x290c00b82930266 0x2c846f48203014a 0x259c44e898b1262 0xf0c3e2876d0e4e))) (q (q (w 0x1e643ff40a58646 0x152c37c8bae84d7 0xb8c197833f1bda 0x262c46b8b211bd2) (w 0xf0c3938967113a 0x37c47880a51262 0x2964a983ad0b36 0x2b2152c6930d35)) (q (w 0x254c052859b075a 0x1e5c14985d0814b 0x5c04b86930f1a 0xe5606f898a815b) (w 0x259c31c84db0c29 0x170c2d143d7913a 0x18bc1a5449d844a 0x22744b383d70692)))) (q (q (q (w 0xb7426280d48697 0x19c4274813d0276 0x22744b38a431516 0xd2c49840d592fa) (w 0x80c1ee87ab0646 0xd2e6f483970c86 0x4f434d80a307f5 0xd2c46b8465067e)) (q (w 0x80c24e80d504de 0x27943e286a9155e 0x1a8c6f486430da2 0x100c1e1854f079a) (w 0x259c44e897512fa 0x23c41ca83970bda 0x28e1d680df014a 0x13f42dd85830c01))) (q (q (w 0x25d44be89831592 0x1f143cf8967113a 0x37a459082030786 0xf0c393898b072e) (w 0x37c1d688f10146 0x186a051c953014a 0x37841b985a31c56 0xe4c350879b0f76)) (q (w 0x2961ee87ab0722 0x29410381fd0891 0x3562a78643042e 0x186c00c80530431) (w 0xdd41b9841b02e6 0x7043dd8de105ce 0x1b441c883930d42 0x37e1ee87ab0806)))))) (q (q (q (q (q (w 0xb9e5dd85bd0471 0x4cc09c81251061 0x2abc1ee87ab11b6 0xa440c441258d46) (w 0x28e05189088313 0xd2e46b810b07d5 0x5721cacd371071 0x126c45f43d78146)) (q (w 0x7be0f78a4287d7 0x254a1f3c3e70901 0x290a022c983008a 0x15c03b409d813a) (w 0x4245978471087e 0x15942b1826880ef 0x22741a5897484d3 0xeb41eb83a7181e))) (q (q (w 0x111411c40a38146 0xca469042398b7a 0x1e2194c0411512 0x136404680cf04ce) (w 0x1d8436881770daa 0x28e6a280a280f3 0x33e50f83610099 0x5de3b484410a39)) (q (w 0x37ca0f6c2a903d9 0x3d609e848501ea 0x7b2154cdf511bd 0x24c19341ed8686) (w 0x4f409d84c4864f 0xf5e59d850a8697 0x9b4084848508ed 0x22544af89850246)))) (q (q (q (w 0x3bec1318358887f 0x44c0b24263952e 0x100c3a783c082cb 0x12144af81648783) (w 0xbf40b983c10212 0x111620186d10882 0x5940a8847505e9 0xfc45d5895f008e)) (q (w 0xbd2023c4030ec2 0x11c23c84ef0c9e 0xfc41e1879f0eda 0x9b41348164808f) (w 0x2341338047072e 0xfc45d584450126 0x1d841e187c50eda 0x138c37e40478806))) (q (q (w 0x34dc00e87b3091e 0x4cc636816f0d26 0xf743d5887f11be 0xad434542f58cce) (w 0x23b415483f1019a 0xf0c3b688e511d2 0x1df438384030e9e 0x192c05142b587ba)) (q (w 0x119632380a2888b 0x11c62e986dd0dd9 0x99c6b384750c9d 0x2eac034808d0d32) (w 0x2f343e0832709ca 0x22fc16683f10216 0x239443b88e911be 0x1d8436883c30eda))))) (q (q (q (w 0x157c6f044758806 0x7fc19f87bb03d2 0x74459280750276 0x1b44171810b0f82) (w 0xf743d589f50806 0x113c409857480eb 0x233c4688cb907e2 0x83c160847100ea)) (q (w 0x199c1ee877d0e0e 0x19ec27082cc83d3 0x424056420f9252 0x32e42a5844119a2) (w 0x290c1318a2911a2 0x83c38381e900ea 0x199c3248c0f08ea 0x2abc1ee877d0bda))) (w 0x111423283010d46 0xad8146 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,810742502202146849),(9,4784070647042639330752900292227786498428289034),(10,14362787926),(11,355810211233259546),(14,8485898638504505892886),(15,71031291772857637833588850),(17,59485062437019639940397353020015870024),(19,8671010148973494280327),(21,8117089873214856159274),(23,1116998822339665936),(25,1058448728514551943),(26,136351992635535),(28,119309226369078),(30,19647221536770239666315286),(32,1761313),(33,279804674422274725315143262222),(34,74962256199061744021397518),(35,21924665684691793443822860742916992081412267180063),(36,6457139632101057110047),(37,86447383400680064247128090),(38,8782530966035846037480816169443342),(45,139103052914721),(46,128649974784033),(47,128655813328993),(48,1121502421832638609),(49,4828538746751685027472768763911684393686802450),(50,132503030603822),(51,139102583791803),(52,47834259308566),(54,517972787932028935),(55,309515236545796537423426199578),(56,9150643533478849101855),(57,116006262300722),(58,168799163612834043043237764664489693937695),(59,3724368744993763753526966644780789643459313678),(60,71282163684086375678262412946939527190),(61,11806425149670160793647),(64,1581239),(65,4746544413844701197895758948589590),(68,139104395567159),(77,58830448975883),(78,79724190687278),(79,131953945895024),(81,136352328269855),(82,4036603680097959908329012669650698692985159714),(83,4237311745521495003114192150229430630665699352),(84,247723820377620494),(85,128655813894240),(86,5132046374858110218816064116228127),(87,842269347316768798),(88,563009333223759931),(89,1360118426701742121),(90,37783175050991113221849110),(91,515041091276016251770177159303),(92,138551351017505),(93,16107331696),(94,454633859523935209813773013425043617865751),(96,309515236545769524621889232925),(97,14315123814493300858897),(102,282281462007011051268118667286),(103,1072086299564922611997035716622),(104,1288165842466635802),(105,421969577030705656456758333513648002187274),(106,4036603680097959908329919437802384859991392288),(107,72846525437937515333279914),(108,34758794277445106609111062),(109,128655411044499),(111,1382802749978135193707917647626214150538264607),(113,1121502420356177966),(114,869290945887281182),(115,1085473624813707417),(117,10470228001),(119,106115422855214),(120,8486322008206633984042),(122,8296213653474466247241273599811609),(123,145657469609199642671983077534381105168402),(124,69520318695538267999698986),(126,264949393471234821048244518918),(127,102815948431406),(135,212942008510136900825406062598),(136,59489240974877389944358554225391034390),(137,15052993577442018517068),(138,111230030891119147974262814),(139,1121496366464622615),(141,93695994037013331371630617),(142,2398342472198974070813),(143,842273747042099354),(144,9187347842953120178191),(145,20771215915286340353956066274958368790),(146,5131925054918252048440466153398299),(148,16644243489),(149,109414686451030577359183970),(152,7563872220035077537937),(160,17530678889124769464139782),(162,139103052759068),(164,129205166882862),(169,869294245763473423),(170,3579064714897765163030),(171,12322861933837511024657),(172,990894182938591318),(173,463923544083587094),(174,1499250),(175,1035876298645569558),(176,1058472369222705325),(178,555359932556746787041540696226421193048095),(179,17044175241230),(180,252553672137058329290067755014),(182,72544035498902454085812246),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,8275530156739506905676922526859278),(189,139104664068210),(190,168799163856272483143475468774585410043938),(191,1121502421631369246),(193,1099002567986659442),(194,12886147105),(196,747675606757785643),(199,427446162770274953533887961668028731867158),(200,563003285641076761),(201,105563586428961),(202,85771571437601),(203,8855491060922825105507),(204,436897547668365329),(205,1892466),(206,12886081569),(211,1121502421831860254),(214,75263602079690012673384598),(219,8670987630975894544551),(220,94018043199622),(221,98416089710726),(222,1022419930287661190),(224,14905419600110310195234),(225,93698613726890970654892070),(226,9298240006262598221958),(227,815237854619844742),(230,10994750418568285085706),(232,93695994163116321102151711),(233,72542633564303475236790304),(234,2535581007247792588184223685558303),(243,32156849903345165088026223914710490865501382901791),(246,11806425149669825126432),(247,1085497266796634158),(248,1787947744971800582),(250,2039922),(251,71032878246906565814698030),(252,1035927981531652239),(258,819754100241612915),(260,139102986526891),(262,950359589014364275),(264,58492806733624657019965712475997290528),(265,963886882650996851),(266,31905244877669194988724701310017077279),(267,35737886392352),(268,1823976541990764550),(269,14161436786),(275,247744672860218416070686980612952540053535),(279,17531121683048928624328710),(280,262457192598933338477446643718),(281,10994736881380184383498),(282,4868347812304840157173922757083167),(283,1657386792527724592),(284,13577312603838975025229),(289,129207784300683),(290,8892366574258851537069),(291,1711436585126035516),(292,8634040092485383184499),(293,1053937981860438154),(294,8633913992795529773222),(298,8276094665860160089354009089531936),(301,7969808679346279465096),(302,1657386792527921200),(303,7464206541237453734074509424951330),(305,9335137998015013798062),(307,1841990940500246534),(308,208915598712892),(309,623986462644401837423509233696),(310,12987070831176561827872),(316,11142342363015744405542),(321,1711436585662906428),(322,106114953076896),(324,10551893412126692425739),(336,747788327763868571996120236046),(337,15503671382),(338,2028387053007461865898507810070534),(339,1346594981489491974),(340,1080966171660525626),(341,508942496047562769),(342,6369444173129812637842476311650351),(345,8855473039376483287072),(346,39881505288304468650392405771995578399),(354,33801217365466830882112354177482867187114928603170),(355,3991985854153201052113576856492454261295464482),(358,4665404853774601856025252222730271),(360,2194797043434361205291775286313058706965465491044688986143),(361,1117019165787865203),(362,1080969475833340048),(367,12953255969),(371,111234531356220838533414989),(372,1378133375638200343),(373,11289920813158069854226),(374,34456525915544701768908806),(375,1625818158386462726),(376,1012721393541430119660534218762),(378,23112559479181924045290995829850758111686314549254),(380,842273747041992818),(381,1441187618913452064),(382,17594266599438),(383,6369152019280504376591205026504719),(384,15436898419),(390,4612194978516896579613),(392,16107626608),(397,52174227224088951577941800193437548550),(398,53332488683552),(400,136895842115635),(402,72844274655902706757886055),(403,10551893424771143294983),(404,626455692118205578485545820187),(407,2535585958705718301825463312826400),(410,1053969871657287846),(411,1824012830304206920),(412,2535566149850188328264132368547871),(416,1134992873373302814),(420,3925101312742167678799194081404364583195639833),(421,2089335795017553642114367187312667),(423,100616656707630),(424,623996742093032377855052742828),(425,1134986279256711183),(426,106114616606750),(427,136343804190751),(428,139104396075184),(429,1751918947952836614),(432,166029410197518),(433,1085473624411078809),(436,123614399202678192780468234),(437,837753100084658209),(438,391843406298734618),(447,4868357717036552389269347855941664),(448,1059735010793124028277760385050),(450,139104396083376),(455,1769933346462318598),(458,1139526164781203484),(460,12214747190),(462,9298239962828599722014),(465,32154151190583307593406650247561024454675923206173),(467,1761394),(469,752164366870962246),(470,1117019714067316767),(471,30790016974870),(472,106113610686510),(476,18582268726649117239335374249811040389366506306598502574211082),(478,9150233632238432026656),(479,396364600662482975),(480,34155733464320174276730894),(481,413),(482,55009039670789640770813983),(486,432),(488,684599923609698330),(489,61484056442545548688442607980019204146),(490,2150183024433192946639856491315210),(491,9298240006267967455386),(492,12027736546106740891654),(493,1116971874572820502),(494,420),(496,7707625168855826912316079257256008),(497,76473708756678421083684979),(498,132504104607790),(499,837769593899704343),(500,102266258800655),(501,6863008513228189982743),(503,11585037196439035723821),(508,12027664488512367419398),(509,2271877479334687806636249575604240),(511,416),(512,563003285104230429),(513,428),(515,10551749296938616569873),(517,614087776926425938194715631638),(520,117269494126184688160931874),(521,20771479611373917103784108114372329506),(522,424),(523,32438948806682),(524,12987016787981905428497),(525,17594266632214),(526,139104932602043),(527,1288114707726852110),(528,74961886831839103649308694),(529,990909579994415219),(530,53332220182560),(532,6774587281134231325918179115991110),(533,126456722931745),(536,1486230763086635018),(537,14020088505350335438901),(538,421967084667289578646179748031015021772834),(539,26296202859673312393682958),(542,131953609867318),(543,479159448174604214171289959055637436686363),(544,436892599731879950),(546,105565600014367),(548,517972787999858726),(549,15200626076826045120544),(550,100949475365906288218857486),(551,517972787932479526),(553,80273610948623),(554,747786514375157185341655736334),(555,435806883542358030672054009992),(556,8486321985116822626319),(557,1085463728806281351),(558,34458297014635613919461382),(559,12987624842104811560992),(562,127006479433759),(564,1504246261309063238),(565,20771215915286340353956077819964686367),(566,1504246261309063182),(567,1504246261309030414),(568,9335174030111171543185),(570,38219077857647545052935847029107851295),(573,12987624852547017867296),(574,100950988043956329078448142),(576,12483182678),(578,15089702383366206349318),(580,63779392733266),(582,139103724642491),(585,819734300642762767),(587,1522263958689046546),(588,9335043393282626437235),(589,837732206544936983),(590,13356005718149585920045),(591,2312328408058450683973249662074895),(592,53332488618016),(593,76471679362562207540445216),(594,2028377149487147582856308617043978),(599,16617317561419300461217300369379508230),(600,1058448728716075162),(601,71946777681972486200700469567958466566),(602,4612194960923368480800),(603,343),(604,136349105774607),(605,1139547061005746291),(608,311),(609,32989308665882),(610,255045873156951779398740230154),(611,15503638582),(612,1139547611097038878),(615,34759015656392787813941270),(617,12618608874393092939858),(618,202317723639856),(619,8276094665860160089348510792810521),(620,1540278906820018198),(628,481918149437308975),(629,35738154827808),(630,30226429398166602210934808),(631,1657386792058101839),(632,11142914320168420458531),(633,2535548806298001085418097323819039),(636,136903761952921),(637,15089589791726120427526),(639,1012658830597341971164761939978),(640,8154433776309922652310),(643,279804674938864631319263182879),(646,120958829617266),(655,9334921798840191492241),(657,3568530340386069447530724985114834506866606086),(661,86444911365836851571318810),(663,871585959133831136440144814112),(664,67797402372312751034157163526645973002),(665,1117024655493529632),(666,34760565381070958293868591),(667,26296202859679909463449614),(668,355801964828901393),(671,51132726779934),(672,34759015656392788417978390),(673,517972787932512298),(674,12214255649),(675,26391433527334),(676,463901001410535438),(677,355810211233259542),(678,117657945448526),(680,194620672491619),(683,15705358563),(684,105565598990369),(685,16711598166),(691,1139547610761756872),(694,4612203994514123972650),(700,1117025211691507728),(702,75264524574524632911257745),(703,11806208971389213605905),(705,13577312604388663763017),(707,12987624799770459734048),(708,1837530227665338408),(709,16644177953),(710,842273197957398643),(711,517946946456313882),(714,76171182131333993711485042),(715,1117024664621465800),(716,623996742093032377854448730280),(718,1139543209829310579),(719,14020088505352482938909),(724,3914940843157395123115444261830678),(726,411077715827796721407849408258558233034758),(729,70730646814484068185931814),(730,1062978719843696715),(738,9150666050926625734753),(741,12147884065),(743,963881383482187891),(746,139102315413658),(747,75264524660114467851730974),(748,869293696008708231),(749,3579082724898160984081),(750,67133519155187911042231414372339908647),(751,810744701695393960),(752,463901001343385614),(753,6715263409007521685530),(754,96723215973969593341706272),(755,1080994218401956012),(756,126449676247070),(757,138554573168781),(762,72544035498868367010684970),(763,842257801975742578),(764,8634040081488521805939),(765,842274847359058035),(766,1103481976277581939),(768,15053106169082507141192),(769,869293696008708238),(773,842273747646120104),(774,76171181937670408070619168),(776,517946396431958042),(781,58830449360938),(782,136355885244596),(783,96722736381093845670412320),(784,626470202548864780849680572531),(785,9335174030111171772494),(786,5682034072250747191318),(787,70730646814484620961644594),(793,1675407238955171892),(794,63779392602162),(795,14942074387581001416719),(798,842273197487636595),(799,963881381267652723),(800,14351814606019314769930),(801,35738154893344),(802,481917599077490714),(806,1010265462141132823407404638240),(808,111230510447945214348632144),(812,3800385095994014294027),(813,98967590625448),(814,1116998272919207993),(815,30225543778783187941187601),(816,102816485163122),(820,111064097464474),(823,102816485294194),(824,481918149437284378),(825,436899746691670033),(826,13577312604387119996975),(827,9150666024530427109408),(829,1139547611097399374),(830,247605841542286926641138581510),(833,9335169523761758757043),(834,9150404799259365212192),(835,517973337956999210),(836,8634112117639532363818),(837,508960090113040416),(838,70730646787462470421659686),(839,11806425149670160719904),(840,7261682063565781206096727329161263),(841,14351832620417824284678),(843,15052993577442286829597),(845,14315123789751604543522),(846,15052993577442018426905),(847,263428181326936634102202956220395304184451595774312454),(848,15089887040847405711394),(849,3408064),(850,8892118859784725340299),(851,1085473625149415595),(852,3547451),(853,579425458704555253046377447483),(854,106114617385105),(855,562985690770694173),(858,7261682063566002567025611843829807),(860,508942495779250208),(861,1080966171056357408),(864,136902151151792),(866,3318043),(871,4243233054552609906714),(872,3514655),(873,16643530785),(875,2271877482961575959455378239143952),(876,14794739135668052885538),(877,132505379938449),(879,869290946692645017),(881,14351922699557398528015),(883,3186987),(887,12323073621713171857439),(888,98967926169768),(890,14429896758),(892,7890052946971171092316472484290583),(894,112443752373284640605765714),(895,72844680538322124993282214),(897,3383607),(898,869296444452053127),(899,1612415116274950179),(902,3547447),(904,247607352773352924822072737816),(909,3416379),(911,106114885968032),(913,136902151069856),(914,80273610948638),(918,3547457),(919,1035945572240769113),(921,3187043),(922,826987471372606326464984768542),(923,117659959230487),(926,842273747176341672),(929,31737512876698645807292456),(932,7083910055710064762911),(934,131951865233441),(935,3514703),(936,16107888752),(938,3318099),(941,131954281152545),(944,3514711),(945,193132550029904561722414415878),(946,1499222),(949,1035926881885814886),(952,34155991763778151360233489),(953,3285353),(955,86441184830811531334901786),(958,3449191),(959,3481959),(960,1085473625149415478),(962,91276150149420264703877134),(967,116004315774998),(968,3481963),(969,11437499269896189689875),(970,32945368614000418885812230),(976,1116994424628682904),(977,136349240868998),(978,247603725516224686323537100806),(980,1139543212782485714),(981,3449203),(982,454633859523945113938808465196839636058135),(988,9298240006267967332527),(990,11806479192865622130736),(991,1085463728604979335),(992,10551929453568162258970),(995,13355924648407215857675),(996,563013732679901244),(997,1414163272303001611),(998,20605366676720917908702815054700265506),(1002,463918595677175822),(1003,933984),(1004,7896044216647773003834),(1005,8855274924974552252467),(1007,15705006227),(1012,837755299107913761),(1014,132503030833198),(1017,810742502202146832),(1027,810742502202212376),(1028,869290946961055897),(1040,7121163851618144673814),(1045,436884902009831455),(1049,9187347831406906712094),(1051,503637012683250568798615480422418822086662),(1054,69519949675059811975553046),(1058,1472695771055865862),(1062,56219293610941029929926678),(1063,16980582613),(1072,58337312380965101916790817),(1080,139104932995265),(1082,819735405792378934),(1089,14765604947),(1099,123617277192009961460531234),(1107,106114483167377),(1110,8486322025807008301102),(1115,102816082509963),(1136,1819518574713471015),(1223,12322934001327489499206),(1228,103375628089502813068115986),(1235,8855473062466563088465),(1240,3547423),(1241,1058448728514674830),(1242,11142297321521979711530),(1246,11806425149669892284448),(1248,14206428078128464511811598),(1251,11142315338119512449038),(1256,14508844018487257410519054),(1257,10551974489564368805902),(1261,1139543212648317130),(1266,3514721),(1267,136905037275306),(1268,3481935),(1269,93693927983656080322551830),(1272,199018785882147),(1273,10551893420373029634070),(1274,3449143),(1276,86322065752122),(1277,139101778436253),(1279,1085496715766096047),(1281,1139531664957218976),(1282,3481903),(1285,93469629595694),(1292,106115221422129),(1295,3547439),(1296,139104597450987),(1297,106114617548960),(1300,100059182391311),(1301,3416445),(1304,132504104665263),(1311,132504104575136),(1313,1425454),(1315,1053905541636317214),(1317,1053968764360220768),(1320,11142698173774585741350),(1321,1035945574924869696),(1322,1035930179346415643),(1325,132505715417264),(1326,10551893420373096783894),(1328,132502963200105),(1333,102816753819802),(1334,1139547611030438069),(1340,3416435),(1341,11142315338119445266446),(1343,835670),(1348,14362001441),(1350,13208332681418425950255),(1353,1085497266260017296),(1355,1139543212648317098),(1358,16980344949),(1360,16710811702),(1364,120960373448851),(1367,3416427),(1370,10470162465),(1371,64473683330876377718920003313610309666),(1380,14020088508102268911676),(1383,15906463915),(1386,8634112159971199967296),(1387,1914056233065988110),(1389,436884901674221593),(1390,1080969470195408960),(1391,6715263390866586460175),(1392,6715398548333900587023),(1393,14094540954),(1398,11806479192865420607517),(1401,13356005721448725102666),(1406,10551803340134145040406),(1409,13577312604388730871887),(1413,563003285641101341),(1416,1053940729431351434),(1417,11437274089914821189654),(1419,111225344855148633803726895),(1423,891425031278863905493223014470),(1424,11806479192865622130720),(1426,11437373169657520209951),(1427,100949475365906288218857546),(1429,10551893412126692425745),(1434,12953321529),(1437,9298240006267967611082),(1438,792729753094414482),(1439,8633913996085943459883),(1445,111061009932371),(1446,1121502421899804825),(1447,10552235715936553009183),(1454,132504104468625),(1455,114859759342597481028821024),(1459,139104932823221),(1463,132506923581645),(1464,1085473625417711761),(1467,1630361895557636173),(1469,124806650757288),(1472,12550815901),(1479,11437373171306787553299),(1481,108816532138533191453835302),(1485,129205167038618),(1490,1892382),(1492,132506923409578),(1493,12618090908207934595091),(1494,1080963972637270070),(1495,117269494144196338226946082),(1496,132502963200081),(1498,10551785325185745502233),(1500,126454038577185),(1502,122105197422654854925770786),(1504,792357796324581029851909455904),(1507,819754099772031030),(1510,10551929453568162258958),(1514,111225787599529898595065903),(1517,16980517069),(1519,12550750365),(1521,792729753027223687),(1522,139104932954293),(1532,106114214731921),(1533,106115020095641),(1534,106114483224721),(1535,1612345298024603689),(1536,3506368),(1537,12214517814),(1538,819708464468508697),(1541,1040437628540108969),(1542,12550750355),(1543,14362820694),(1544,869296444452053046),(1549,1035883992542601231),(1560,139102986379445),(1561,16107307089),(1563,13651113095330943262802),(1564,11031603344631304355874),(1566,1062978719843836079),(1568,11437499272096421175334),(1569,29922832695026112912244742),(1570,132504104665261),(1576,1035927976296177703),(1577,8486367065094702358570),(1578,11585118260682304167978),(1582,9664061455),(1583,12550594707),(1585,131948911910927),(1586,12617969311018801094687),(1587,106115020071065),(1589,12618009843414642122777),(1591,1080966175620202523),(1594,12322934001327489499150),(1596,105557411618831),(1600,16979435613),(1605,98967590600734),(1606,842269899086971035),(1608,990897481473687585),(1612,864790096045736000),(1614,14905446625006609326090),(1617,1139539913509036205),(1618,102816753819818),(1620,224308023312483),(1621,128656954572938),(1622,100616522227758),(1628,8634112154473641828406),(1629,747788327911460495553596801038),(1630,1139544862251368620),(1634,13557522579),(1635,1121502421430042769),(1638,8634112156672665083962),(1639,96768768532615),(1640,13355929156955920621615),(1646,12987016787981905813536),(1648,1085466478122246174),(1651,136902151110825),(1653,12281626654),(1654,136349643120727),(1656,136353804386393),(1660,106115221545133),(1662,1499166),(1663,1085473625149415454),(1664,1121502422503882782),(1665,9298280541963685331113),(1668,139104395788469),(1670,136902150955161),(1676,13208386729564038815782),(1678,130305752514731),(1680,12885540897),(1681,53331750010897),(1682,108202698242195238399959087),(1683,96768767614991),(1686,131947905556510),(1687,106114684551225),(1688,9298240006267967209642),(1691,139102315061402),(1697,1053945129088696492),(1698,16644571169),(1704,129205167055005),(1711,120959836577949),(1712,1085463728873414798),(1714,91277847448039477437923375),(1715,2332724718724998253256490438705158),(1720,203417369329699),(1722,1080943078694838302),(1723,14094123083),(1724,11437499272096421175318),(1725,8375664084311025746090),(1728,98967590600782),(1730,1035927975088218151),(1731,1441187618913386528),(1732,10201727009),(1733,9298239962829606887517),(1734,1630433370859986986),(1735,1117019163639275559),(1737,11437373169657520111647),(1739,11585037196439035723823),(1741,12886179873),(1743,6442835983),(1748,968367938397724810),(1751,136902151151776),(1753,106114617442449),(1755,792729753027199111),(1758,103366957998188231465033759),(1764,747805852612901954708832616486),(1774,1035927976699158551),(1776,112443752373284640605503538),(1780,562985691509030944),(1782,562985691509047338),(1784,563012083009732650),(1789,503638508409663170661393010583121042931746),(1790,132504104591520),(1791,6774587281134563385326454354542662),(1804,6288294709540321106910483858055195),(1809,16980476061),(1817,123323641973908741550309414),(1818,59485224696296469153607600217912557602),(1826,136342596214799),(1828,75264229273503114548084790),(1836,106394770402125176441151520),(1841,1135039063197065312),(1842,1085496717980688557),(1844,508942496047685664),(1846,9335119933581074186256),(1849,1085468127255675049),(1869,1135039063197065294),(1870,96768768434215),(1879,108203104088588605979025455),(1881,102258474082319),(1882,1139544862251368629),(1885,1080963428250927248),(1886,1085473625417654417),(1898,869291496448434329),(1904,106114751733806),(1907,869295894964707473),(1908,1139543212648317083),(1910,128655746220065),(1913,869295894763405457),(1915,132504104444049),(1922,72846414644858892733243558),(1926,96768164479022),(1927,1000289707586574404256400736290),(1931,106115221364881),(1938,1121528811319795872),(1940,1085463728604979342),(1944,1139543212648112304),(1952,106114617417873),(1961,842269349062525062),(1963,8855473083357954695207),(1966,255039526444008785631066185753),(1976,10551893412126692392977),(1985,10551803340134145040398),(1988,139104395558942),(1993,1117021358166696035),(2010,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a64ad832f12fd 0x48a107cded12ed 0x42c03a839704d2 0x99a03ac3c30f8a) (w 0x2eac08484850512 0xfc413681230226 0x233c46588d9059a 0xf0c3b6870700ea)) (q (w 0x1df420187610da2 0x36140c4428987ba 0x37a46f6807f03ae 0x24cc1718bcd03a2) (w 0x303c23a8289118a 0x1b444fa80ad0c92 0x28c232840307ba 0x192405140ad888a))) (q (q (w 0x5de25681768313 0x11a160ca9d0c29 0x11e46788c510e6 0x44c0c785c904b9) (w 0x36142a785731886 0xbd44948925125a 0x6c19f826700ea 0x13c09d81af03fe)) (q (w 0x2f343e081d1007a 0x8d423a80470216 0x27d43548189181e 0xf741e6879f0da2) (w 0x111423283c30806 0x37c44504047815a 0x6260d881b51122 0x2eb4091826d0179)))) (q (q (q (w 0x22fc43988d9087a 0xf0c3b688c51196 0x1d8a05ec4030e9e 0x13c09d83970556) (w 0x24cc496801b1b0a 0x7445e687c110fe 0x303c23a80bd0512 0xf7436889f50c92)) (q (w 0x2b402384650806 0x5a2091c4450146 0x290a0b4c1ff035e 0x42c151418f8156) (w 0x20a4073880484bb 0xbc1464289912a 0x21c521833303ae 0xbf42a589f500fe))) (q (q (w 0x97447882e307ba 0x2002017c19b1262 0x209440b88050182 0x4ec0b483328183) (w 0xba0b4c2e31af2 0x20446b402f8c8e 0x32a2017c647005e 0x8a44f8861b04ce)) (q (w 0x3a12ec3ff155e 0xadc15e82b10b96 0x177a151c179079e 0x319c36f800f057a) (w 0x20da007c1791446 0x1eac13d89c70aa2 0xaae1e68a1f07ba 0xaac2a8830f0c29))))) (q (q (q (q (w 0x12143bd8a19138e 0x2a40e881df03b2 0x27d43d58a1f067a 0xf341d7816b0276) (w 0x15bc171884d07ba 0x2042a2810b02f2 0xaae01780411512 0x23c2158c62b0c69)) (q (w 0xa8a155c2ab0c8e 0x42c17183af067a 0x10454480810a8a 0xbd635687e4856f) (w 0xadc471818b06d6 0xbe1558a43005e 0x88410c877b0bb9 0x1f2c1bd813b090a))) (q (q (w 0x1eac171858f1b2e 0x6bc1e686a907ba 0x5ac3c242ab83be 0x5e450c82ab01b2) (w 0xebc19e83cd143e 0x27d40e882e30216 0x15140208a8907ba 0x1744a640d98102)) (q (w 0x1a4c2088b2480bb 0xa5c0ef867d0636 0x9ec53d883b03fa 0x5ac09c813d0152) (w 0x287c1ee89f50216 0x10454483cd0d52 0x142c293874d0452 0x29ec0ef825d085a)))) (q (q (q (w 0x4cc0b5813d0276 0x66a155c3cd143e 0x34bc1d7402f805e 0x2cfc6f888d8856f) (w 0xc6e65c88d111a6 0x25da02fc05f1299 0x6bc0f089570672 0xc6c17186cf1c32)) (q (w 0x287c1ee89f50452 0x388c416431b879a 0x28a43438f830b72 0x10461148081119e) (w 0xacc66e809702ed 0x3d5c0f08d8509fe 0x4e409e81af18a2 0x104417186cf1c32))) (q (q (w 0x1b441e1876d0452 0x287c1ee89f50806 0x17c18d8667079a 0x7420bbc081005e) (w 0x151406c82b383c2 0x36604080411512 0x5de1ee89f502ee 0x2f61d380bd181d)) (q (w 0x5dc18dc0810731 0x7544bb44119486 0x9a44b541d592ae 0xa5c19983750cfa) (w 0x7546b281e10536 0xd32134c13d0312 0x315438a837589ce 0x261431b86250166)))))) (q (q (q (q (q (w 0x9a444a894f02da 0x17c11480810766 0xf744fa83c30f8a 0x42c1e686a9143e) (w 0x2443e0813b0266 0x290c20186d1179a 0x388c6c6850a82db 0xa5c33e42698a4e)) (q (w 0xccc63782978536 0x20fc41d8d6503c2 0x4f4048816d04d2 0x1f045e68afd0266) (w 0x17c11484110216 0x290c0bb83a7181e 0xf744fa84030da2 0xffc55783cd143e))) (q (q (w 0x7544b8416d805e 0x8a42f080a903ab 0xa6e69783308153 0x10466b281e10522) (w 0x5ac32281b303aa 0x287c1ee89f50152 0x2042a28179079a 0x5ac2f082aa8153)) (q (w 0xf6421841d58452 0x1d1439f825d1332 0x7c41c784110ea6 0x22c0d982e10002) (w 0x27cc0b386450122 0x151408580a903aa 0x27d450f816d02f2 0xf741e686d10ec2)))) (q (q (q (w 0x2041d38c0f0806 0x290c0bb805f005e 0x18645a58ac88153 0x2bcc1bc8377085a) (w 0x4cc4678cb90ada 0x2a4055805f017a 0x1eac1e187c511a6 0xbc1ff8aaf07ba)) (q (w 0x235a0b6c08111b2 0xaf40d1880b169a 0x124c1bf826d095e 0x15b411688c5087a) (w 0x233c05480ab00be 0x20446988731196 0x6401783c30eda 0x5b420d8173017a))) (q (q (w 0x1b4405480ab11b2 0xe6205ec0810806 0x123c1bc862b0c6a 0x149c69b82690cfe) (w 0x2abc0998139105a 0xc720b6c08107fe 0x1a0413385110226 0x150c2dc844300a6)) (q (w 0xc4c31941778d0e 0xdf430c86150922 0x44c3b8876283ab 0x112417381fd02ca) (w 0x75416e869b0b0a 0x8941ad82670f66 0x1e7c0818177045a 0x1aa41ee87ab0786))))) (q (q (q (q (w 0x199c1ff8aaf079a 0x100c36881730032 0x12bc18e41038836 0x14c340810f0a22) (w 0x169c2dc8443018e 0x21cc4658687082e 0x641ff8aaf0102 0x106c20186d102e6)) (q (w 0xc4c2c287a482ef 0x186430a83d30192 0xf743d5877d06fa 0x75607983cd0d52) (w 0x161422481d7051d 0x31c16e837301ee 0x87c116822503aa 0xe40818c0f02ee))) (q (q (w 0xbc467826f1972 0x1fc04088731196 0x100c36881730032 0x2f40b683990836) (w 0x234c05480ab00be 0x12ac24b40bd8102 0x153c07bc6190c2a 0x12143ab810394fe)) (q (w 0xf743d5810b020e 0x5b60c482e30276 0x23842df82250d0d 0x8640b4854f0c2a) (w 0xbf46bc83330036 0x27d4137818902da 0x4ec09e83dd0f56 0x1924607416985c6)))) (q (q (q (w 0x127430a80d302db 0x22544c289830a9e 0x27d4171816912e2 0xffc55783dd0f56) (w 0x5a609d813d005e 0xbc0bbc1f512e9 0x128423f83e083ab 0x157c216850b0a22)) (q (w 0xf0c3e28df10b4a 0x9762dd83ff155e 0xddc11280d30f91 0xf744fa825d06f2) (w 0x1894272813b027a 0x33449981330216 0x2ac085805f0312 0x62421f892c8313))) (q (q (w 0x5a41d38c0f03aa 0x1db405480ab00be 0x40a0b4c0bd0786 0x6c411680010ea6) (w 0x1eac1d382e30c22 0x262081cc0f07ba 0x1acc3008cdd0832 0x40a04cc1f104ce)) (q (w 0x1f0420d8101020e 0x1b4402f81690207 0x1e820b4c0bd0806 0x194431a81f51012) (w 0x11444d3862b0bce 0x123c7a0850b0cfe 0x34dc2938e2306f2 0x2044b88a5504d2))))))) (q (q (q (q (q (q (w 0xffc55783c30f3e 0x8a0c4c133005e 0x89422385ef01a6 0x169c2d084a119ba) (w 0x20a4204842d0a22 0x34dc2ea850f0a12 0x185424785650956 0x1db4171854f0c32)) (q (w 0x1eac3be89f50786 0x8e1ff8aaf07ba 0x14745bb85710471 0x1d5c3b484191332) (w 0x1e7c3b684850ec6 0x2abc20187610786 0x4ec09e813907fe 0x9a44234239819a))) (q (q (w 0x15ec03483790642 0x27d40f283f70666 0xffc55783dd0efa 0x9a4414425d8266) (w 0x138c11c428f8362 0x42c5e6862504ba 0x1b4401183a7181e 0x4ec09e86670806)) (q (w 0x2abc0998139051e 0x7d41b7402387fe 0x72467c88090c6a 0x11442f3862b039e) (w 0xde4247867f0a16 0x9a469b85271c46 0x2040c4802318de 0x4cc1ff8aaf04de)))) (q (q (q (w 0x68436f876a8047 0x3da0c4cc671012 0x6c411680010ea6 0x1eac17186110a9e) (w 0x100c36887c107ba 0x72620d81070202 0x1b440b480230205 0x2ac02f80bd0806)) (q (w 0x10b42a140238152 0x2ee40c4883e817b 0x5a608588208207 0xd941af8049100d) (w 0x12615183b306ce 0x124094800f108d 0x8c05581870302 0xee466e40238152))) (q (q (w 0x4f409982e31252 0x25c444689570276 0x100c3a783c30eda 0x2a64bb83dd0f56) (w 0x4a633f848f0561 0xb8c05485271a6e 0x233c52a813303aa 0xbc4a5802f0102)) (q (w 0x19b44c540a98046 0xdec29985110056 0xf3435482e3043e 0x139404c402b8c92) (w 0x6bc00d8933124a 0x2f340e88b27059a 0x4f4137802b181e 0xf0c3b680a90276))))) (q (q (q (q (w 0x27d4201874f0da2 0x584698808107ba 0xc0409983d7085a 0x303a015c023005e) (w 0xac496843f0ea2 0x262015c3c30eda 0x31d4049898f081a 0xf5c21688c5087a)) (q (w 0x232c43988d311b2 0x100c3b6874f0056 0xbc04083010786 0x4f4099802304de) (w 0x42c210402b8276 0x7d41d38c0f0127 0xac116c02f0313 0x20401581f511ae))) (q (q (w 0x319c30e867e8057 0x211c41185271a6e 0x8e609c813301f6 0xa3415e8c330945) (w 0xccc03f833d03ae 0x27d411c82fd1af2 0x55a11cc2e307ba 0x3d042858e6d085a)) (q (w 0x31bc2938e23125a 0x166c60786490472 0xac09984030e9e 0xc0c1a641578046) (w 0xa3434986030e1e 0x6bc00d81ff09ce 0x2c940aa807f03ae 0x55c0858bcd03a2)))) (q (q (q (w 0x100c36883b305c6 0x11b20abc3dd13ea 0x10b424388c50926 0x149c7a0850b0fc6) (w 0x2040ab88d3105a 0x100c3a781390266 0x8b446b402b8056 0x204015815783ea)) (q (w 0xcf40ee8c408057 0xe7c1e386930d36 0xdec15e81a3064e 0x87c377892318aa) (w 0x25541eb8d31085a 0x253c44389470266 0x232417181391072 0x4a41ca42398102))) (q (q (w 0xc041718239028a 0x4e4464813302c2 0x27d4201874f0da2 0x2041e686a907ba) (w 0x42c06689228253 0x221c09483a7181e 0xbc040802b1192 0x8c2015c0a90046)) (q (w 0x4040d8805104a6 0x2a600c858f0c22 0x234c60181e71189 0x5cc05488cf10e6) (w 0x1db4368874f0ec2 0x2041e184030836 0x8c137859b005e 0xf9c20d40cd8056)))))) (q (q (q (q (q (w 0x3360158081019a 0x303c0b980a9074d 0x100c20d810b0da2 0x166c04080cd1192) (w 0xae015802304de 0x3362a58d850665 0xc3c49880730089 0x310411082031886)) (q (w 0x15440f085e10a92 0x19243bd875701ee 0x4ec0b78361090a 0x287c3d5859b027a) (w 0x42c6078107079a 0x27d41718023019a 0xbc0158a4307ba 0x48449840458102))) (q (q (w 0xcf41e382c31b02 0x1fac62081a517f2 0x101c0b98d851022 0x33407d8045002e) (w 0x100c3688a430102 0xbc01583dd13ea 0xa5c4da404585c6 0x24a4492892d06f2)) (q (w 0xbf42a58091019a 0xf744fa813d0936 0x1202039c3cd143e 0x1b4403981298f82) (w 0x6d422e40738806 0x2040228072836b 0x116017802b1486 0x2314514847d19b9)))) (q (q (q (w 0x2312039ca430266 0x1d3c0398231802e 0x290c1e184030eda 0x114464808111a6) (w 0x5a2015c02b0102 0x15140208a8902f2 0x130406c40458102 0x3c41a40739486)) (q (w 0x104544844d1022 0x25d44c184030e9e 0x7d40b581870302 0x40e0c0810281b3) (w 0xaf41f88079056d 0x5e444e858b1262 0x15140208a890216 0x36408184030102))) (q (q (w 0xbc015804503ea 0x7844f585e080f3 0x42c0b581d501b3 0x290c02285451512) (w 0x10403c83dd13ea 0xd32081c0810056 0x18dc0da871517fe 0xccc1988b8f05b2)) (q (w 0xecc494887f1b0a 0xf743be89f50102 0x24420186d113e6 0x40c08581670116) (w 0x61c02280791486 0x2a2401780230b36 0x20401585450082 0x42c0b580d88047))))) (q (q (q (q (w 0x1f5a03cc0411512 0x8e0158023008a 0x153c52a80e71035 0xa24242875701ee) (w 0x17b4085810701f6 0x4ec09c82e3005e 0x20c74e83328057 0xf744fa87ab0056)) (q (w 0x17c015c2e3057e 0x87c20b40458046 0x5cc03f828b01b3 0xb8c02283810da2) (w 0x1a72022c023057e 0x124c220819901ea 0x1f8c43988cb118a 0x39c40584030da2))) (q (q (w 0x14ac0408139105a 0x20402284030da2 0x7d41ed40458046 0x106a07ac0450936) (w 0x3d418d41038936 0x3646b04045808a 0xe04368817300fe 0xae15f82e30056)) (q (w 0x358206cca610d0d 0x3e0c03f8f29064a 0x100c3688f41105a 0xbc040802b119e) (w 0xcf4518402b857e 0x1fc79481d70662 0x126c1ee82fd13ea 0x8c022802b0636)))) (q (q (q (w 0x9a44bb402b80be 0x7844ab8a550672 0xb8c0998e19035e 0xf744fa82290d9e) (w 0xffc55783cd143e 0x1c3c1ba4045805e 0x1a4c1018c0f02aa 0x35941d382d90662)) (q (w 0x24a40668d8510fe 0xf744fa80810766 0x1b4452e83cd143e 0x126c17e80910806) (w 0x114094802f008a 0x3d652184030da2 0x290c0408a2914f5 0x594257810e8253))) (q (q (w 0x10c446c854b0c9a 0x1214416874704d2 0x4cc09c813d0276 0xf0c3b688731196) (w 0x8a446786870886 0xbc04083ff155e 0x287c09481e30462 0x8a465c83cd0c36)) (q (w 0xbc07a88cf1486 0x44c212410f8102 0xa0c28985170186 0x1a4c1cd84e90612) (w 0xbc414a81090696 0x2b8422a82fd14f6 0x232c4678a430fc6 0xf0c3e2813d10e6)))))))) (q (q (q (q (q (q (q (w 0xf3450f84030da2 0xe7c17584e88187 0x1bec38082af037e 0x29ec349821903b6) (w 0xecc0b7810908aa 0x4ec09e8873119e 0xf3450f83a7181e 0xffc557826911b2)) (q (w 0x4cc09c882d005e 0x2312084c0810452 0x30c050810914ba 0x1b44557826911b2) (w 0xe9c607840307fe 0x2040998139105a 0x290c114802f0bda 0x5ca061c10f01ea))) (q (q (w 0x1b440638307093e 0x100c32286710836 0x3d4439810f0186 0x20402f802b1486) (w 0x117c285402b8046 0x31040eb82871a3a 0x19245498a31067a 0x42c60782bf16de)) (q (w 0x1db4099802b0046 0xc041ee89f50786 0x349c19940c3805e 0x3d61ee89f505fa) (w 0x3d046d981a50181 0x3ec061835905c6 0xafc01582e301ea 0x30601781890046)))) (q (q (q (w 0x1b44054c0a902e5 0x166c061c5a90702 0x8c15f826f0056 0x30606081030182) (w 0x303a084c0810de9 0xbc4678109044e 0x202c60288731196 0x20409c882d01ce)) (q (w 0x30401180810732 0x4260608108821f 0x236428d85db1189 0x3af43f180e7105a) (w 0xb4a094c0811822 0x1cda0b4c08110e2 0x5a420d80810252 0xac0b080230212))) (q (q (w 0xe64087802f0182 0xc72060c0810182 0x18d424b84a70952 0x88410181c1061e) (w 0x7842f085491882 0x1d5c07b855f0aa2 0xd8424282190ef6 0x4f4171810702de)) (q (w 0xf743d589f50276 0x290a084c3cd143e 0x42c084410f819a 0x166c1ee89f5021e) (w 0x3102084c2e31486 0x101c0b982770af2 0xf7430886d113ea 0x42c60786490806))))) (q (q (q (q (w 0x30452180810212 0x106c01780230056 0x30401580810212 0x2a82015c22d005e) (w 0xbc40b2410f8996 0x110446b810f181e 0x232c09e88c51452 0x233c20186d110e6)) (q (w 0x55c52182311486 0x20401780c10056 0x2ac0228a428057 0x11604088c900be) (w 0x39c40a80fb01e9 0x2ae04088c9057e 0x16c434d85b90865 0xddc1108c410406))) (q (q (w 0x1f144fa8549043e 0xf746cf864109e6 0x20f462889550786 0x20e40558a4304c6) (w 0x221c4a38139027a 0xb8c01783011296 0xac02280811192 0xafc06140ab8046)) (q (w 0x166c04088c904de 0x2ac011802b008a 0xcf40d08b708183 0x101c62088390fde) (w 0xf4436889f50742 0x255420183dd0986 0x304521826318a2 0xc0417180450156)))) (q (q (q (w 0xac04088c90046 0x367c5214045805e 0x56c60740ab85fa 0x39c0fa83a719e2) (w 0x232424d802f1296 0x20e424d80ab0102 0x20446480230272 0x2322055c0450056)) (q (w 0x2ac01580810206 0xafc15b402b808a 0x104544810b02f2 0xb8c03980810a8a) (w 0xac01180810a8a 0x1ce0bc8dfc808b 0xf744fa807902ed 0x1cc52180810a8a))) (q (q (w 0xac0118045005e 0x3614167829a808b 0xf744fa808118ba 0x42c0bc8167012e) (w 0x2042a280411512 0xbc0398a43008a 0x1a5a011c02b0046 0x33740a0846f081a)) (q (w 0x239446f82a90d76 0x1d3c1e1876d11c6 0x99c0b788ed0806 0x26c45f8101020e) (w 0xae43b88eb199a 0x186c2d082e50f29 0x142c247842d0c32 0x237c66e85110a12)))))) (q (q (q (q (q (w 0xf0c3b688e3117e 0xffc55783dd0f56 0xbf40368ccd11da 0x8c47488eb0102) (w 0x333404d802b005e 0x8c017808111d6 0x562015c13304de 0x237c66e8511056a)) (q (w 0x4cc47683c30eda 0x8c0fa88f0808b 0x238c015804480f3 0x23c2015c023005e) (w 0x14e417a404580c2 0x106c07d880d11be 0x8c04088bf0056 0x40442283f88057))) (q (q (w 0x1f32030c10b020e 0xb6c07e40ab8ada 0xccc04880c185ca 0x30e1ee89f505fa) (w 0x2ac061810b02d9 0x1a44346858511e2 0x1df4475887711ca 0x20445f81e107ba)) (q (w 0xfaa081c02f11d2 0xac52181030102 0xbb2087c02311da 0x2440458129860a) (w 0x106c17e83330662 0x290c0f08103021e 0x27d445f88e90056 0x23b4017808107ba)))) (q (q (q (w 0x114521402b8046 0x2ac1fb80fc808b 0x1a342c282e505b6 0x23940f086910666) (w 0x23ac45f88e910ee 0x2ae1ee877d13ea 0x42c3f28079008a 0x104544818b06d6)) (q (w 0x20445f88ed0056 0xae017802311c6 0x19ca022c1290661 0x99c37d82af0d2e) (w 0x88c37c82070282 0x5c2f085490136 0x1a3420788df1d66 0x23941d981e10d22))) (q (q (w 0x23ac47188e910ee 0xac2f683dd0efa 0x41c0178079199a 0x20401188bf0202) (w 0x22420088f28207 0x43e782824d08e6 0x168434b805904cd 0x11cc2dc84a10d0e)) (q (w 0x103c2c086090c0a 0x43c0eb868d1a32 0x290c15f80e7105e 0x3ec080880d0206) (w 0x23a443b88e5020e 0x1df447588e3117e 0x2041ff8aaf07ba 0xbc03c8ccd0056))))) (q (q (q (q (w 0x36468c40598046 0xa3414581d7043e 0x1fc7598a43057e 0x23a403c805905fa) (w 0x8c1ee877d11d6 0xa6a02cc02b005e 0x1f9452182cf03c2 0x2a240c580730216)) (q (w 0xac02c81790082 0xbc47483dd13ea 0x8c4718081117e 0x24402283328057) (w 0x3272022c04f03c2 0x152402a82510432 0x404083816f0bc2 0x5cc02b8c7480b3))) (q (q (w 0x19244784073811a 0x238c108808d981e 0xf0c3b6802b0b36 0xbc01184030e9e) (w 0x23c475980e28057 0xdac3f288df089a 0xac0208a890316 0x23a447684030e9e)) (q (w 0xae01188e3005e 0x20445f810b0119 0x1f64632408d8046 0x2e4c3248321181e) (w 0x1e24406834711e2 0xc9c3f28219034a 0xcf41e788df1ee2 0xa3417281d70662)))) (q (q (q (w 0x23a443b82bf01ea 0x17b403c88e3117e 0x100c3b086d10056 0x1fc1ee877d13ea) (w 0x23420d82fd009e 0xfa401780810046 0x1e6011808d05fa 0x7841ee89f50535)) (q (w 0x42c3f28a43059e 0x62c3f4836b001e 0x1e40bc80411512 0x22fc01788e90056) (w 0x3e01188e30102 0x1c340b8804502e9 0x28c452140239362 0xbe2738c0e8057))) (q (q (w 0x21aa03cc17d1519 0x12842888a0302fe 0x19240178802811b 0xbe007886b01ca) (w 0x290c0f08b351881 0xf343868853005e 0x1a2c0468341001e 0x216443188671a5a)) (q (w 0x37fa017c00f10ba 0x11e466e83f109de 0x290a046c4e509c6 0x2d3415f82cf0e6a) (w 0x303c2f48c6b1006 0x1d3c3b0886b0c92 0x217442c88630806 0xbe01780d9801e))))))) (q (q (q (q (q (q (w 0x191c072c00f10d5 0x359a017c02f01cf 0x303c22684e500da 0x1f1c5bb86190c92) (w 0xb8c3458cdd148e 0x214c42c886310ce 0x27943a7885f1096 0x2abc1ee87ab0806)) (q (w 0x1e466840f587fe 0x40e07a886a80f3 0x21aa087cdfd1485 0xbc094c00f03ea) (w 0xbe007808110a2 0x109209cc51b0b3d 0x18620abc72f134e 0x10a43bc84cd0aa2))) (q (q (w 0x303c04684e5066e 0x209c28c886b0c92 0x27943a7885f0342 0x1eac1e1879f0806) (w 0x34b425084ad07ba 0x3c42c88670d16 0x139c0b641598b36 0x564401886b02b7)) (q (w 0x219c345885305c6 0x2174017800f10b2 0x2e940814159801e 0x3c42e815900be) (w 0x2247c441038252 0x56600781030253 0x209c1a08bb10271 0x1f1443682cf0346)))) (q (q (q (w 0x66442c41398786 0x200c435815b001e 0x214c0ac81390fba 0x56e007802f0206) (w 0x56c0d08d230681 0x214c0ac81390fba 0xbe007802f0206 0x18642478d770c35)) (q (w 0x161a081c3dd0f56 0x4e6423898b0a36 0xbe007802f10b9 0x5666ba8c5d0a91) (w 0x16d20adc2bd1485 0x90452141618b72 0x5a60f98a4282cb 0x290a0b6c1eb1485))) (q (q (w 0xaec521416f850e 0x5de137824a82eb 0x290a0bec23f1485 0xa04521417f8572) (w 0x62e45b8a428313 0x290a0ccc5d91485 0x26cc52141a1967a 0x6fe6678a42836b)) (q (w 0x290a0eacdb71485 0x35ec52141db9aa2 0x7ce6468a4283d7 0x290a108c26f1d75) (w 0x9bc13142279ce6 0x8e65118a42845b 0x290a11fc2431485 0x9bc12442418d4a))))) (q (q (q (q (w 0x9262588a428487 0x290a125cf411485 0x9bc6a1424d93fe 0x98e61e8a4284bb) (w 0x7e2134cca31485 0x188452141f984de 0xa0622d8a4284ef 0x290a141c6ff1485)) (q (w 0x2f8c52140af815e 0x7e00f8a42850f 0x290a144c7b91485 0x35c52140338066) (w 0x9e0138a4281af 0x290a01ac0351485 0x914521428b9ea6 0x69e0d38a42848b))) (q (q (w 0x290a146c3551485 0x20c52141b7836e 0xa3e6058a428107 0x42214ac7bf1485) (w 0x124521410984de 0x9be1518a428093 0x9ba14bc0411511 0x8e60bc82391a02)) (q (w 0x56419e8f171005 0x7844298c410236 0x8e40fa800f10c6 0x39401783cd0e1a) (w 0xbc0bc80d9001e 0x3c040885101ce 0x3c051886a801f 0x3665c78062805f)))) (q (q (q (w 0x7d432481e70029 0x21542cd832311ee 0x241447d890110f6 0x1d843a783c30eda) (w 0x396017800f0806 0x123c0fa805b0a09 0x294c5938069085a 0x10414b810b1a42)) (q (w 0x2414201874f01ca 0x3c42a890111f6 0x11c47140e5805e 0xba073c00f10a6) (w 0x11c10a411b8c92 0x2343454159801e 0x2174431886710b2 0xc8c08d801502b2))) (q (q (w 0x1e7c3b680e50b36 0x7d4201874f0786 0xca4267411b805e 0xa5c007818d0216) (w 0x16e417f823682b3 0x10b42db85af043e 0x21646968b27089a 0x394180815910ba)) (q (w 0x1a8c38d8559052e 0x100c3a783c30f3e 0x3c08d842b0eb6 0x16b2072c02f03ea) (w 0xccc5c781b1021a 0xdcc08dc1e1136a 0x26d402883d482b3 0x85643b88e90a92)))))) (q (q (q (q (q (w 0xe4c08d888d1bf5 0x1ae4185821505c6 0x1c9c14f8e6903da 0xf343868a1f0786) (w 0x156a08dc3dd0f56 0x337419982398f5a 0x2b7417181e10d16 0x240447d890511ee)) (q (w 0x3c46d887b11fa 0x1c341e1876d0646 0x9be201874f079a 0xa6e2b2855f0c29) (w 0x15844ab8d251249 0xc8c32480150236 0x9bc1ee877d0cce 0xaa6086835a8547))) (q (q (w 0x192400a82ab971e 0x31041998ab70cb2 0x23b47ab892d0fb6 0xa8c44a895f12e2) (w 0x1c3450f832304de 0x3942cd81f5079a 0x7840e1426f805e 0x70e14b800f0856)) (q (w 0x94c11980c7054d 0xcc402880190362 0x15244da8c41065a 0x7646fd42a383c2) (w 0xb8c1c98c410722 0x1ec15188e9111a 0x8846fd42a7853e 0x31e422642af86f6)))) (q (q (q (w 0x240447d890511ee 0xac6201874f001e 0x1ee14f82a300f5 0x237c58b8161164d) (w 0xaa434d416191c6 0x2e3c110829b0666 0xd0c19f816105c6 0x1440d8821f00f6)) (q (w 0x166c0f08549136a 0xaba0b0c29f0602 0xa9c1db8343067e 0x23a4446895705c6) (w 0xa5c333859b02c2 0x36606c8c4082c3 0x257c4768f57125a 0xc8c1588161112a))) (q (q (w 0x287c1e1879f0e4e 0x1d3c1e686a90e1a 0x3941ee87ab0806 0xbc0fa826f052e) (w 0x6c0d782a481cb 0x5865e681d10f82 0x39a40f6833f0429 0x236c47681d3053e)) (q (w 0xf0c393800f11ca 0xd6a0e9c3cd143e 0x15245c783330032 0x8846fd869b03c2) (w 0xcfc3e5837b0362 0xa7c15383b70686 0x856171829b052e 0x236c471812310a5))))) (q (q (q (q (w 0x13fc2984221801e 0x9b466e80730a26 0x2414485885511ee 0x3c43d890111f6) (w 0xf0c3b680e50b36 0x100c3a783cd1362 0xb8c1ee87ab0536 0x1a4c054426f8442)) (q (w 0x9641c881070d36 0x26c44158217007a 0xf743d5829b079a 0x48c4aa403d85c6) (w 0xa6c137832f10da 0x166c00783dd0f56 0x2a611082e301ca 0x215447b8109002d))) (q (q (w 0x21b2084c323001e 0x4240918867096a 0x74c072800f0c1a 0x156a054c59b0152) (w 0xa6c19184b50236 0x46e17183dd0f56 0x10b40348b3b1105 0x241442a898f0216)) (q (w 0x1a6201874f11f6 0x17ac05885111921 0x87c09985b10b72 0x1a41cb8ded0b1e) (w 0x2e414b8d2107e2 0x3c215855905c6 0x1a6054830101ca 0x2e3c08687cb06b5)))) (q (q (q (w 0x2152054cab70666 0x7d2072c9010566 0x562034c02f00d2 0x85c4da830b0686) (w 0xf343868a1f09d6 0x236c056885282b3 0x2882056c00f11c6 0x3cc40ba86f10c76)) (q (w 0x2dbc2e98a970ace 0x2154235890a83a7 0x9be43d88fb11ee 0x21b4450807512a9) (w 0x54137832f1266 0x1eac14d81d30c92 0xc042cd832307ba 0xbc00780ad05c6))) (q (q (w 0x7fc053407580d2 0x2c9405a853d09ca 0x215408583bf03a2 0x61408c829711f6) (w 0xf3438683c30f8a 0xb8c1ee87ab0536 0x11a40b5853e814f 0x16e421680b10faa)) (q (w 0x163c10f85b10b6e 0x1c1c05383971bda 0xf7405c874f0efa 0xb8c03284710806) (w 0x15640ce8d2107e2 0x3c03a82970856 0x7d41808069005e 0x43614075805e))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c082810d027e 0xf3435483af0986 0x3c08488fa8003 0x29e03480ad00ea) (w 0x196455b82ab0665 0x21b442c81e11642 0xf0c393884b10c6 0x2c61e6870d143e)) (q (w 0x54058810b0199 0xbc1e6870d0c92 0x29c1918069045a 0x1eac05682e30536) (w 0x1d4034830107ba 0x3c07288da80d3 0x29e14b83cd0e1a 0x2e3a058c00f0ab1))) (q (q (w 0x3484425806303c2 0x1c3400781c30856 0xa6c14b83cd0d52 0x2c41ee87ab05c6) (w 0x1a403a80a7031a 0x248c62880d880c7 0x18c4718887128e 0xc8c0348297014e)) (q (w 0x1d41e686a90e1a 0x10d2031c02f03ea 0xe4c1c881fd035e 0x1c3432182171882) (w 0xf743d5829b079a 0x1c4435406985c6 0x52038c00f00c6 0xab43de40758ca6)))) (q (q (q (w 0xe5c396870d0d52 0x18c3238070814f 0x3c2ac822080c7 0x18c085808280e3) (w 0x217407a88648107 0x282a05ac02f00c6 0x75c004863f00d6 0x744041807f0266)) (q (w 0x2d408582fd0f82 0x192400a807105c6 0xf3438689b10646 0x4940e4406b805e) (w 0x3c480890315aa 0x292c160408380c6 0x20c091811d028a 0xf743d5800f016a))) (q (q (w 0x1c6031807105c6 0x34c388813d099d 0x74459281af03fe 0xa5c1e6870d0216) (w 0xf743d582e30536 0x104c1dd8000816b 0x2154433884b072e 0x2abc24e862f016a)) (q (w 0x125414d861507fe 0xf743d5854f0c32 0xb02069c29705c6 0x46406980b900b6) (w 0x6142a782e302a2 0x3bb421580b11b36 0xf743d5800f00d6 0x65c4b8405b80c6))))) (q (q (q (q (w 0x8040f287a480d7 0x18bc2278575092a 0x294c24e87c70c32 0x23dc4818ad50d56) (w 0xc8c43d89011216 0xa6c1ff8aaf0efa 0x34e1ee87ab05c6 0x1ad46b285f119a1)) (q (w 0x2404482890315aa 0xed462040d98646 0xb8c27481e11aca 0x3c06c88da81cb) (w 0xf743be83cd143e 0x16c03183ff155e 0x1864184848881b3 0x41413c84d101fa))) (q (q (w 0x7845468585021a 0x1a4447588ed0156 0xc8c47288e9199a 0x1eac3be83cd143e) (w 0x36402d806307ba 0x1c9c10a89788157 0x1aa43868a1f0786 0x18c1ee87ab079a)) (q (w 0x2ac33380d900b6 0x150207ac071052e 0x3d411480e51bba 0xc8c03882970156) (w 0x16c1e6870d143e 0x119c46f407181b2 0x7845468af31976 0x333447588ed11e6)))) (q (q (q (w 0x1df41e68a1f11d2 0x18c1ff8aaf07ba 0x2ae03880d900b6 0x18c4bc811b12f9) (w 0x3d605580d900b6 0xb8c11480e5041d 0x78405482968213 0x25bc07a80a7072e)) (q (w 0xa6c084889112fe 0x36403880ab05c6 0x1c3435487ab00b6 0x18c1e683dd143e) (w 0x3c1d6886a80b7 0x16e02d80718c8e 0x97a054c1b109e1 0x84a055c5bb0752))) (q (q (w 0x34dc0b184bd01d2 0x16c0fa40d98a4e 0x39c46d405b805e 0x39e01781f5001e) (w 0x3a611182931369 0xbc04480830991 0x2532041c05b01ce 0x6bc0ee80d5007a)) (q (w 0xf343868c4100d2 0xb8c14d83ff155e 0x253201ec3dd0f56 0x2247c4800f008e) (w 0xb12034c06300b6 0x153c06f80d587de 0xa6c3be83cd0d52 0xd0c1ee87ab05c6)))))) (q (q (q (q (q (w 0x3c023894a81bf 0x20c02d80891f12 0x1edc3b98b92808f 0x153c06f8de1035e) (w 0xcfc1a18069008e 0x17b40318f89007a 0x1eac3be80890cce 0x39c171805b07ba)) (q (w 0x29406a40478106 0x1df41e686a90a9e 0xb8c14d83ff155e 0x1a61a183dd0f56) (w 0x191c017804703e9 0x78403c4047805e 0x240c4808ad50452 0xffc557877d10f6))) (q (q (w 0xf743d582e30536 0x9d429184c880f3 0x190c10b81df0722 0xf0c39380891882) (w 0xf3438689b1143e 0xf743d582e30536 0x39c02d804700f2 0x3c0318667005e)) (q (w 0x7840e8855a8107 0x3561e6870d0646 0x77c4468c430149 0x4ec09e8e190726) (w 0x25bc114864509d2 0xf343868a1f01aa 0xb8c14d83ff155e 0x1f2a052c3dd0f56)))) (q (q (q (w 0x2e3c0ac835b076a 0x2adc3248015021a 0x78407283331122 0x1aa43868a1f0646) (w 0x1eac171829b079a 0x29426440d587ba 0x1e4041833f0686 0x199c2f68063001e)) (q (w 0xbc02d80e70112 0x191c01781f5008e 0x9841bd4047805e 0x1edc36c82250d0e) (w 0x2b541878de117fe 0x21ec48186271202 0xa6c3be83cd0d52 0x11a041c3dd0f56))) (q (q (w 0x2c9426440a58162 0xf34386805b0112 0xb8c0238297005e 0x1a421540df814a) (w 0x20c1db837b0362 0x1aa405282e301be 0x16c2f6800f079a 0x11c031805d0cce)) (q (w 0x11e038802f03ea 0x156a041c0ad00b5 0x2961718323164a 0x1d5420d813b092d) (w 0x1c440b081c101f6 0x127430c80a517fe 0x242c42a862d0c5e 0x240c313890115aa))))) (q (q (q (q (w 0xf3438689b110f6 0xa6c1ff8aaf0efa 0x2961ee87ab05c6 0x1c9c590803d10d9) (w 0x1a44bb403d8786 0x340c45640699142 0x37a46f68291043e 0x2940f4803d00d2)) (q (w 0x20c17185ed0646 0x18c023805b001e 0xe94163403d805e 0xf0c39382fb042e) (w 0x38d2034c3dd0efa 0x1a419f80838686 0x23a447981e101d2 0x239447588db199a))) (q (q (w 0x16c2f6800f10ee 0xf743be83cd143e 0x334202dc063008e 0x2b5403c84e90cd6) (w 0xffc55789030c4e 0x354053407985c6 0x1e4084897f12de 0x1c34017803d00b6)) (q (w 0x11c00783cd143e 0x16e058803d80c6 0x163c47086c5027d 0xe5c05a8001089e) (w 0x125438387c707e2 0x186469080d30c5e 0x54408c849d0c2a 0x10ac6cd81850a9e)))) (q (q (q (w 0xa5c020800f0172 0x1eac3be803d00ba 0x11c1ff8aaf07ba 0x7d402d82e300c6) (w 0x2aa000c071005e 0x48c464403d8616 0x400788c110a2 0x21440fa80a2808f)) (q (w 0x16e0ae8001001e 0x11c007844519f9 0x10b4211400f80b6 0x3c3258544808f) (w 0x135a000c02f0002 0x2c2c499400f84da 0x25da017c923106a 0xdc4000405b84d6))) (q (q (w 0xe2c20f872480c7 0xa5c60680718002 0x8fc0fb807f0faa 0x59418085b7085a) (w 0x12641c340798002 0x141c585030147 0x5942db828900f2 0x1e600083011262)) (q (w 0x11e40c085fb0945 0x2404431894b107e 0x26c4498807912e2 0xc041448bdf079a) (w 0x126203cc00102ca 0xe2c1c380dd0a06 0x41d38066814b 0x1652055c909014f))))))) (q (q (q (q (q (q (w 0x5b400f82490872 0x2dec770816f03e6 0xa240b280ef0cde 0x1e405589090002) (w 0x1e60408908803f 0x1d0c276401f803e 0x145411b840f040e 0x337408c84ef0a32)) (q (w 0x11e4581898f0d16 0x24c432e8953108e 0x1e7c4f4861f1306 0xf0c20a87270eda) (w 0x10b46cd80010766 0x98c2db85b917be 0x7c1d981650602 0x2344a140ab8002))) (q (q (w 0x254c498868b074e 0x166c5ef8d9b1306 0x1e7c3b683b302ca 0x420a89e90786) (w 0x40b28386811b 0x7c0468974815b 0x5fc619401f8156 0x2b43cf860b046e)) (q (w 0x414883110786 0xa2413485b902de 0x5941808263036e 0x7c0ae8001003e) (w 0xa2405285b6803f 0x7d400081650602 0x7e00f864b003e 0x128c4968b2b0ff1)))) (q (q (q (w 0x4cc0ad828d1866 0x9dc1f183890792 0x19c020818f01fe 0x32f2046c00100c6) (w 0x18f41c38c0d0bfa 0x14ca046c001011a 0x1a1c2dc86810a22 0x25f44a98975043e)) (q (w 0x34dc5678682814b 0x52c4fd8b810a4e 0x7c05240ab8002 0x2940558d9a814b) (w 0x7c1e689b1011a 0x337428880a2814b 0x41c58931029a 0x254c4c183c30eda))) (q (q (w 0x2940008bdf1b36 0x7c1e689b1011a 0x25d42b6898a811b 0x2960c080ae8147) (w 0x652055c0a31305 0x398c34340a5814a 0x2ac4be40ad9296 0x2f7c00040ab843e)) (q (w 0x29605280008163 0x63c05888471cb2 0x23405583c30eda 0xc3442340b5803e) (w 0x24c44a9898b0296 0x4055838b1a8a 0x7c04680b51306 0x55c2a78102811b))))) (q (q (q (q (w 0x34345c0824b05ae 0x122055c0010296 0x10740004049830e 0x17c32480aa816b) (w 0x2092055c21f031e 0x2ed43918353034a 0x10b4285813302e6 0x33742a785110c36)) (q (w 0x236449989771092 0xf344d883c30eda 0xc3441f40d3843e 0x34c06ac56d1252) (w 0x274c40f40d3843e 0x1004619846301c6 0x261403588430c36 0x2ac06988d3125a))) (q (q (w 0xf344d8821f016a 0x7c0c7804900be 0x2ae031808d034e 0x106c37e86410f65) (w 0x142c2828133091e 0x1444256861b085a 0x1a2c66e80730a9e 0x2364450893312ee)) (q (w 0xf344d883c30eda 0xf743d5841513d2 0x2069c0d500e7 0x38c41240d58716) (w 0x236449980fb06a6 0x266080809881bb 0x37e00c882d1076 0xc3446289250131)))) (q (q (q (w 0x20fa04cc01901be 0x2642c184830802 0x34c0d880510b76 0x2661e1879f0eda) (w 0x2cac40f80e30ff1 0x264469892d01f6 0x4cc0b9841b01ba 0x2ac05880b501aa)) (q (w 0x69c02f818f0092 0x23400f83cd1362 0xcfc6c9409980c6 0x44c27d86a10036) (w 0x16fc3e08bcd02aa 0x255c41f8ddd0b7a 0x150c2d289f1119e 0xf3438689b101f2))) (q (q (w 0x6e00a84150f22 0x27c4b880bd0c7d 0x15b4436409f8002 0x2f643388630157) (w 0x2056c0ad1299 0x8f400040dd85e6 0x3960b2800081bf 0x2073c14f0001)) (q (w 0x52c00040f5829a 0x4261c1800081f3 0x2086c1470001 0xe1c00041138286) (w 0x46e1c680008233 0x8ca08ec3890001 0x3fc000412380c6 0x4960be800081ff)))))) (q (q (q (q (q (w 0x209dc2f70001 0x18c4fc413d8476 0x50e5cd8000827f 0x20a2caa90001) (w 0x18c11741478316 0x53603182e88297 0x20a7c1b50001 0x3294000415594d6)) (q (w 0x566305800082af 0x20b0cc5f0001 0x18c6e44163998a 0x5ae0ed800082cb) (w 0x20b6c1eb0001 0x1434000417d83e6 0x5060318140830f 0x20c5c5cf0001))) (q (q (w 0x17dc0004197837a 0x6f66af8000836b 0x20e1c2f90001 0x163400041c98bf6) (w 0x5260a4800083a3 0x20e9c2490001 0x93400040db81b6 0x76e12e800083af)) (q (w 0x20eec7df0001 0x47c00040ef81de 0x77e5c08000823f 0x20f2c2830001) (w 0x2bc00041e99cca 0x7ae3308000815f 0x20f9c66f0001 0xcc00041f78512)))) (q (q (q (w 0x19e03380008067 0x2013c0270001 0xd4000412b8256 0x7f61458000806b) (w 0x20e6c0630399 0x147c00041ff848a 0x69e03181a68403 0x2107c0630519)) (q (w 0x6dc0004213891a 0x8564fd8000836f 0x2110c0630965 0x18c02240018e7a) (w 0x1660318058808b 0x24f2011c0630045 0x24ac4b781e70c92 0x25344bc889110ca))) (q (q (w 0x10544f483c30eda 0x23400f84030ec2 0x854293820880c7 0x70419f821683cf) (w 0x23dc462887f0be6 0x138c66e84a1066e 0x108c11a851109ca 0x196c0fd8649002a)) (q (w 0x16f42df842d17ca 0x1a1c30d85b90ac6 0x87c1e1876d0a9e 0x1924023801a8383) (w 0x24a40f68cdd0a22 0x1c9c0e088cf1202 0x87c04c83c30eda 0x79c427806301fe))))) (q (q (q (q (w 0x3204343401b811a 0x6c42c886319ba 0x18c10f83c30eda 0x545a7809e8037) (w 0x26c446988670c92 0x32aa023c21f079a 0xfc409984d9091e 0x192400a87c10216)) (q (w 0x232442e894b1246 0xf344d880470036 0x23400f84030ec2 0x6f200dc063024a) (w 0x169466e842d0a22 0x34c03985bb0d12 0x10543c883c30eda 0x12840a08776808f))) (q (q (w 0x6f4081851105ca 0x26c4193815101f2 0x186c217842d079a 0x19cc1a183fa80e7) (w 0x362c5e08aed16be 0x1a1c2e180731086 0x24b44b8898500d6 0x234c44a895f120a)) (q (w 0xf0c3e28727008e 0x18c00d80ad017a 0x6e10f8099003e 0x15b421682150171) (w 0x1746cd842b0a86 0x7c10f801b0eb6 0xb44462401b8132 0x1f046ee84e509c6)))) (q (q (q (w 0x26c41e1876d046a 0x10543bf89e9079a 0x18e20d84030ec2 0x94c11b84eb15b9) (w 0xf0c3cf85bf04a2 0x32465c861880e7 0x52a04fc101018e 0x156a039c05100e6)) (q (w 0x366c06a813300c6 0x12c46440638162 0x234a056c3cd1362 0x26c405680630096) (w 0x366c06a8133079a 0x2d9c0e8404b8162 0x216442e8cdd0a22 0x2c46cd804b10ce))) (q (q (w 0x24aa025c3c30eda 0x18e4bf8841061a 0x2b40318073008d 0x5cc00c80f90096) (w 0x106c04f83cd1362 0xf743d580d50266 0x261403788428033 0x22544af8905129e)) (q (w 0x641ce885c808f 0x35409980f9008e 0x23404c801b0096 0x153c0954019803e) (w 0x366c21580b901f2 0x12c00c875b00ba 0x1e4404680990036 0x21aa00cc01f082a)))))))) (q (q (q (q (w 0x6e00a88d70126 0x6a023c17f050d 0x102a00dc019074e 0xf340858221035e) (w 0x61c0dc801110d6 0xf0c3b6847b0a22 0x640fa801a8023 0xbe345802e8037)) (q (w 0x5c42f180e30e6d 0xf344d88015034e 0x33b476a88468097 0x123c32d84d31dc2) (w 0x49407f8cab03d6 0x3e41d8819480bb 0x63c14b817900ba 0x1ce0a880a480bb))) (q (q (w 0x63c03984b700b9 0x17600c801b003e 0xfc4655810b0f1d 0x10ac69080f9015e) (w 0x49402e8d9b033a 0x6c00f8545052e 0x1ce039884680bb 0x1746a2818f0162)) (q (w 0x63a00dc01b003e 0x6a024c1a70092 0x17e200cc01903ea 0x14092801b8cae) (w 0xf8c19d405d8b8a 0x3cc20d886a811b 0x4cc084808d0127 0x171465680ff00ba)))) (q (q (q (w 0x3e40518062811b 0x87c188808d00ba 0x6400f895302ba 0x30cc1de8cea80bb) (w 0x26c403f809d02e6 0x6c0998a0b079a 0x17140018005195a 0x6402e815d12a6)) (q (w 0x351400c864b003e 0x6432580190102 0x25d46de89308033 0x6e00a88d710d6) (w 0x30c200fc06f10a9 0xac0df8a5b0a02 0x1f9a015c3fd07ca 0x168c59585b903de))) (w 0x2b54481885511ee 0x2ec0e5043e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100616858058920),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1010265462141132823406800273433),(8,41210936217141373202798046093324509216),(9,4784070647042639330752900292227786498428289034),(10,14362787926),(11,355810211233259546),(12,16108011566),(13,12618689965583121170514),(14,8485898638504505892886),(15,3894532159137666378322607578783770),(17,1072090532207275337998464704534),(19,1058472915756965934),(21,5132046381809987435249349621243950),(23,9297861636820401061920),(25,129202750808110),(26,16644169774),(28,119309226369078),(30,61147023387113378019977310188389924898),(32,1761313),(33,279804674422274725315143262222),(34,6287829258592844106737360927113231),(35,92918464438318),(36,1121524963028090913),(37,75263528346769000541454362),(38,8782530966035846037480816169443342),(44,262474420197709230964178378775),(45,623991300930314549796964786208),(46,4036824204009459194394209068972112045045710874),(47,15705055338),(48,193140409412957761349448032266),(50,132503030603822),(51,16980295873),(52,1393949038524383456124665825293863886600290336),(53,8855491124144945102947),(54,517972787932028935),(56,86444468653032468130299918),(57,1116978476004786209),(58,15503638614),(59,3724368744993763753526966644780789643459313678),(60,16644497472),(61,435612943369210359391100203294945976967215),(64,1581239),(65,3991985854153201052113577040986919344934273058),(68,139104395567159),(73,136349575544858),(77,58830448975883),(78,79724190687278),(79,916146359717950851494646571027),(82,702614871271022621),(83,16980123762),(84,1360219033223684131),(85,76166569895824179880869918),(87,79717680291870),(88,1392797),(89,1360118426701742121),(90,16980582593),(91,515041091276016251770177159303),(93,16107331696),(96,2332742053813524032056022133964806),(97,156547669236452464418905822690118446866454),(102,6288116484558243265869659035131926),(103,1072086299564922611997035716622),(104,1288165842466635802),(106,1392794),(107,72846525437937515333238830),(108,76472454017751105366335603),(109,15704711315),(110,12148170899),(111,15772000427),(114,15771983918),(115,1269899),(116,91277847448042775972798509),(117,10470228001),(119,12953428014),(120,8486322008206633984042),(122,1269907),(123,111838108831314865306353682),(124,1286299),(126,264949393471234821048244518918),(127,11611234350),(132,12013887643),(134,10537361547),(135,132504104468526),(136,59489240974877389944358554225391034390),(137,10537361555),(138,111230030891119147974262814),(139,1121496366464622615),(140,1458346),(141,11946770586),(142,1458330),(143,100616723816602),(144,9187347842953120178191),(145,1342130966025822218),(146,11476754478),(148,139104394600478),(152,7563872220035077537937),(156,106394770402078996147478560),(157,12282388627),(158,11611234443),(159,10537361542),(160,1254504712646430900230),(161,15772000410),(162,14765670547),(163,10335903790),(164,15771844654),(166,168229104672791),(167,129203757498414),(169,869294245763473423),(170,12416622746),(171,12416622762),(172,100617327837352),(173,106114751537198),(174,1499250),(175,1035876298645569558),(176,1237139),(177,1654931),(178,91284894117780385517895718),(179,17044175241230),(180,127004801294382),(181,15771869230),(182,1022418831782789166),(183,96768433111086),(185,1288047087694594062),(186,132503030800430),(187,1053936882281431087),(189,139104664068210),(190,96768433020974),(193,1099002567986659442),(194,12886147105),(196,97318256042030),(197,117661301301363),(199,128655813247022),(200,563003285641076761),(201,105563586428961),(203,124805107114118),(204,869293696008380462),(205,1892466),(206,12886081569),(208,792727003308638254),(214,75263602079690012673384598),(218,84671657459826),(219,1058470169528295470),(220,94018043199622),(221,98416089710726),(223,96767157788718),(225,100616723710066),(226,9298240006262598221958),(227,815237854619844742),(228,101717040775283),(230,1342132619454013450),(232,100067639115891),(233,129204562903086),(234,792726452680319022),(235,132506923311150),(237,128654807236655),(238,1917075),(239,1458333),(242,8892154900677513232430),(244,132506923581613),(245,12147966066),(246,11806425149669825126432),(248,1787947744971800582),(249,12148097138),(250,2039922),(251,1135039063265132590),(252,1035927981061693487),(254,94018043166766),(255,1085493966248714286),(256,1139516819335487633),(258,819754100241612915),(262,950359589014364275),(263,12952387614),(264,1080963428250681391),(265,16980435137),(267,35737886392352),(268,1823976541990764550),(269,14161436786),(275,1085468126920122414),(280,6714858063050825785370),(284,3724563399634032704601754178795873742776188951),(288,8892037792791872495662),(289,8634040091385803989039),(291,1711436585126035516),(298,8276094665860160089354009089531936),(301,7969808679346279465096),(307,1841990940500246534),(316,11142342363015744405542),(320,1085460428459401262),(322,106114953076896),(327,1040437628204556334),(330,1085458779393286190),(331,704545),(336,747788327763868571996120236046),(354,33801217365466830882112354177482867187114928603170),(361,1117019165787865203),(362,1080969475833340048),(367,12953255969),(375,1625818158386462726),(381,1441187618913452064),(382,17594266599438),(384,15436898419),(410,1053969871657287846),(416,1134992873373302814),(420,3925101312742167678799194081404364583195639833),(423,100616656707630),(424,623996742093032377855052742828),(427,136343804190751),(428,139104396075184),(429,1751918947952836614),(432,166029410197518),(433,1085473624411078809),(436,123614399202678192780468234),(438,391843406298734618),(450,139104396083376),(465,32154151190583307593406650247561024454675923206173),(467,1761394),(469,752164366870962246),(480,34155733464320174276730894),(481,413),(482,55009039670789640770813983),(486,432),(494,420),(508,12027664488512367419398),(513,428),(515,10551749296938616569873),(522,424),(525,17594266632214),(530,53332220182560),(533,126456722931745),(539,26296202859673312393682958),(548,517972787999858726),(549,15200626076826045120544),(551,517972787932479526),(553,80273610948623),(555,435806883542358030672054009992),(556,8486321985116822626319),(566,1504246261309063182),(592,53332488618016),(594,2028377149487147582856308617043978),(604,136349105774607),(605,1139547061005746291),(610,255045873156951779398740230154),(611,15503638582),(612,1139547611097038878),(618,202317723639856),(620,1540278906820018198),(629,35738154827808),(632,11142914320168420458531),(636,136903761952921),(640,8154433776309922652310),(643,279804674938864631319263182879),(663,871585959133831136440144814112),(666,34760565381070958293868591),(667,26296202859679909463449614),(671,51132726779934),(674,12214255649),(675,26391433527334),(676,463901001410535438),(677,355810211233259542),(678,117657945448526),(680,194620672491619),(683,15705358563),(685,16711598166),(691,1139547610761756872),(694,4612203994514123972650),(702,75264524574524632911257745),(703,11806208971389213605905),(707,12987624799770459734048),(708,1837530227665338408),(715,1117024664621465800),(716,623996742093032377854448730280),(718,1139543209829310579),(729,70730646814484068185931814),(747,75264524660114467851730974),(752,463901001343385614),(753,6715263409007521685530),(754,96723215973969593341706272),(756,126449676247070),(762,72544035498868367010684970),(764,8634040081488521805939),(766,1103481976277581939),(781,58830449360938),(785,9335174030111171772494),(795,14942074387581001416719),(799,963881381267652723),(800,14351814606019314769930),(801,35738154893344),(806,1010265462141132823407404638240),(813,98967590625448),(814,1116998272919207993),(815,30225543778783187941187601),(820,111064097464474),(826,13577312604387119996975),(827,9150666024530427109408),(829,1139547611097399374),(834,9150404799259365212192),(835,517973337956999210),(836,8634112117639532363818),(839,11806425149670160719904),(845,14315123789751604543522),(846,15052993577442018426905),(847,263428181326936634102202956220395304184451595774312454),(849,3408064),(851,1085473625149415595),(855,562985690770694173),(858,7261682063566002567025611843829807),(860,508942495779250208),(864,136902151151792),(872,3514655),(873,16643530785),(875,2271877482961575959455378239143952),(877,132505379938449),(881,14351922699557398528015),(883,3186987),(888,98967926169768),(897,3383607),(898,869296444452053127),(911,106114885968032),(921,3187043),(923,117659959230487),(932,7083910055710064762911),(935,3514703),(938,3318099),(941,131954281152545),(944,3514711),(946,1499222),(949,1035926881885814886),(959,3481959),(960,1085473625149415478),(967,116004315774998),(968,3481963),(969,11437499269896189689875),(977,136349240868998),(978,247603725516224686323537100806),(980,1139543212782485714),(981,3449203),(992,10551929453568162258970),(998,20605366676720917908702815054700265506),(1002,463918595677175822),(1014,132503030833198),(1017,810742502202146832),(1049,9187347831406906712094),(1072,58337312380965101916790817),(1082,819735405792378934),(1099,123617277192009961460531234),(1107,106114483167377),(1240,3547423),(1242,11142297321521979711530),(1246,11806425149669892284448),(1248,14206428078128464511811598),(1256,14508844018487257410519054),(1257,10551974489564368805902),(1261,1139543212648317130),(1266,3514721),(1267,136905037275306),(1273,10551893420373029634070),(1274,3449143),(1282,3481903),(1285,93469629595694),(1295,3547439),(1300,100059182391311),(1301,3416445),(1311,132504104575136),(1315,1053905541636317214),(1320,11142698173774585741350),(1325,132505715417264),(1334,1139547611030438069),(1340,3416435),(1343,835670),(1350,13208332681418425950255),(1355,1139543212648317098),(1367,3416427),(1370,10470162465),(1386,8634112159971199967296),(1387,1914056233065988110),(1389,436884901674221593),(1391,6715263390866586460175),(1393,14094540954),(1401,13356005721448725102666),(1416,1053940729431351434),(1417,11437274089914821189654),(1423,891425031278863905493223014470),(1454,132504104468625),(1463,132506923581645),(1469,124806650757288),(1481,108816532138533191453835302),(1490,1892382),(1492,132506923409578),(1495,117269494144196338226946082),(1498,10551785325185745502233),(1502,122105197422654854925770786),(1507,819754099772031030),(1510,10551929453568162258958),(1514,111225787599529898595065903),(1517,16980517069),(1532,106114214731921),(1533,106115020095641),(1534,106114483224721),(1535,1612345298024603689),(1536,3506368),(1549,1035883992542601231),(1560,139102986379445),(1563,13651113095330943262802),(1564,11031603344631304355874),(1569,29922832695026112912244742),(1570,132504104665261),(1576,1035927976296177703),(1577,8486367065094702358570),(1582,9664061455),(1585,131948911910927),(1594,12322934001327489499150),(1596,105557411618831),(1605,98967590600734),(1612,864790096045736000),(1621,128656954572938),(1622,100616522227758),(1628,8634112154473641828406),(1635,1121502421430042769),(1648,1085466478122246174),(1651,136902151110825),(1656,136353804386393),(1662,1499166),(1663,1085473625149415454),(1665,9298280541963685331113),(1668,139104395788469),(1670,136902150955161),(1680,12885540897),(1698,16644571169),(1720,203417369329699),(1722,1080943078694838302),(1728,98967590600782),(1730,1035927975088218151),(1731,1441187618913386528),(1732,10201727009),(1735,1117019163639275559),(1737,11437373169657520111647),(1741,12886179873),(1743,6442835983),(1748,968367938397724810),(1751,136902151151776),(1774,1035927976699158551),(1817,123323641973908741550309414),(1818,59485224696296469153607600217912557602),(1826,136342596214799),(1828,75264229273503114548084790),(1844,508942496047685664),(1869,1135039063197065294),(1879,108203104088588605979025455),(1882,1139544862251368629),(1907,869295894964707473),(1908,1139543212648317083),(1910,128655746220065),(1913,869295894763405457),(1915,132504104444049),(1926,96768164479022),(1927,1000289707586574404256400736290),(1938,1121528811319795872),(1944,1139543212648112304),(1963,8855473083357954695207),(1966,255039526444008785631066185753),(1988,139104395558942),(1993,1117021358166696035),(2010,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21c3fe86db016d 0x5cc498829100fe 0xf344d8886b09d6 0xe8c2bf87fc80c7) (w 0x96442385870a2a 0x32e40d485e508ae 0x35c4309812d0abe 0x30c4247862b063e)) (q (w 0x137c01486890cfe 0x296c78685b90a02 0x1c9c10f8385037e 0xf743d583c30eda) (w 0x17403183fd0812 0xf344d884150f22 0x34241ef82d30056 0x3940ff8bdb00fa))) (q (q (w 0x3e409280f50372 0x96a031c0190266 0x6ac6d4803f09ea 0x49414880650d0a) (w 0x218c61b8864807f 0x19fc24781730c56 0x18c28084df00fe 0x17401f81bf14b6)) (q (w 0x34241ef83fd0056 0x10543c883cd1362 0x3d40dc83dd0f56 0x39409980f9024a) (w 0x2192015c01905a6 0x1fc0b988630d0e 0x196c25d82810b72 0x87c00c81ff0056)))) (q (q (q (w 0x3d40dc83cd1362 0xae0728133024a 0x26c40ba80d103a9 0x12e40b9403f879a) (w 0x1664031c06510d6 0x640ff802b007e 0x3d40dc83cd1362 0x254c0728133024a)) (q (w 0x19e43d4402b823a 0x5ec32d8175070a 0x1940238598807f 0x123c0c1803f0a5e) (w 0x3e41d380150036 0x100c3b083c30eda 0x49408e80f50372 0x640ff85570056))) (q (q (w 0x1f0442e403f81ca 0xf344d8803f1192 0xe9c00a811d0266 0x3e4c4ba402b8056) (w 0xf743d58619007f 0x4940728cab091e 0x11e015810905ae 0x424023821b1955)) (q (w 0xae07281250056 0x11e1e1876d0271 0x5f420186d100c5 0xac00c80d50266) (w 0x75c0b58d9a8057 0x10416940638032 0x32ac1f8878e80df 0x904057810b1a42))))) (q (q (q (q (w 0x366c0ce842b01f2 0x1514031810f030a 0x640158179052e 0x255402d89328057) (w 0x13e439b815e80b7 0x4642fe866509c2 0x35c0a480f50392 0x3945d489e700c6)) (q (w 0x640fa8649002a 0x7c41340638056 0x38408e401f90da 0x19240a385f91956) (w 0x18c015807d83ea 0xfc41d58294810f 0x377446888c510ea 0x26c42f1841b0f82))) (q (q (w 0x132400f408d879a 0x234425885f10ba 0x3e407380f50096 0x540ff80870266) (w 0xac00c81f50c92 0x3e403e401f80c6 0x18c00f80491b36 0xc040db401f8056)) (q (w 0x3940e981c303ca 0x5f43f680008057 0xae07282270056 0x49421d81630bf1) (w 0x47c0b7404997b6 0x12601586570092 0x16641a8834f0675 0x195c2fc813b01b6)))) (q (q (q (w 0x192c01580ff024a 0x472015c0d50092 0x1fb40ba804982b2 0x7c00c815d0056) (w 0x32b401a8f0c8057 0xac07a81a103fa 0xcea01ac01f0c96 0x17410b833d0126)) (q (w 0x6243788d0907be 0x20407c8d9b0266 0x10543c883cd1362 0x1fb40ac82910056) (w 0x64325803502ea 0x5d43f68001003e 0x600c801f006a 0x217447d86af1071))) (q (q (w 0x195c000805b008e 0x366c01a829100ca 0x192c015808101f2 0x7c0ae801f0032) (w 0x233c2b688d88003 0xcc0ab81268033 0x1e0c58f401f81ca 0x1a22015c64100c2)) (q (w 0x4340e340339d36 0x218c0558864806b 0x81418a83c8808f 0x234400c88d28097) (w 0x11e02388668033 0x960128029029d 0xa60c781df00e5 0x49400086530bf1)))))) (q (q (q (q (q (w 0x4940728b1101ca 0x354000819b023a 0x1761b688d680b7 0x17400a406390d6) (w 0x194c031801480bb 0x1ce02d81330002 0xa203ec0f91b35 0x3e46cd810901ca)) (q (w 0x21aa014c05b00e6 0xda039c0150bc6 0x1b44079817300fe 0x63a01bc4030836) (w 0x6ec08c407f814a 0x16c07380f50052 0xb5401b820e810f 0x94505803103a2))) (q (q (w 0x5f4043802702d2 0xa402d81330002 0xde2298070804f 0x17419a811510b1) (w 0x194c5058031013a 0x1b443cf803702d2 0x5f414884030786 0x4cc00080f501ce)) (q (w 0x9e013802900b6 0x5f4032865300e5 0xa4013805b0266 0xd40e840278002) (w 0x65c012801e8063 0x56c18b8d89156a 0x2dec0b683c70232 0x84c14780ef03ee)))) (q (q (q (w 0x16c03e81790002 0xf2a00fc0270052 0xc40d0819902ae 0x1fc42340258226) (w 0x9c0bc8029004a 0x114a00fc05b003e 0x42c0b380f501ce 0x4cc09f8193015e)) (q (w 0x2740ce4025852e 0x7c01281691416 0x1514014805b0002 0x44c0d0401f804e) (w 0x43c0ce8d9b00ca 0x16c0138179003e 0x1954000819b0052 0x600086470002))) (q (q (w 0x10545028c5d0541 0x5dc2d58162803f 0x2400084bb04ca 0x47403382050c92) (w 0x9e102811c804b 0x87c00f81a30509 0x33c401789528053 0x12fc1ef840509be)) (q (w 0x2ec0a28ae30a5a 0x2fe4014800501d6 0x87c00f80df001a 0x9408e820d02c2) (w 0x9c0ee80270002 0xd9416483c8800b 0x37c32d801f004f 0x7e002821f0002))))) (q (q (q (q (w 0x19240ee818b0bf1 0x25dc2dd85a5085a 0x17d404b85e112de 0x11c20a87910066) (w 0x94002801f0032 0x1606a8001043e 0x19dc00fcc530001 0x26d422c40258002)) (q (w 0xa614f827904f6 0x151401485f51259 0x314c20a8025140a 0x9610f80050002) (w 0xbe17e805902e5 0x9406a403198f2 0xce16b811a804b 0x3004368859b0061))) (q (q (w 0x2304480887b10aa 0x30a01ac001000a 0x16cc2c287cd022e 0x78401a89030d6a) (w 0x2404460887b11fa 0x199c012800510aa 0xd600084150efe 0x35201bc0290001)) (q (w 0x281401b8047843e 0x231401a8037882a 0x401a829f078a 0x94c61c816480b3) (w 0x17602389b480b7 0xa7c02c886310a2 0x420a8a05006a 0x16608b89c0806b)))) (q (q (q (w 0x19612b8c390399 0x162038cc63005d 0x219c012821f18c6 0xd40008f5711a6) (w 0x21ec018402581aa 0x3004368859b1202 0x105450280288063 0xd601b80308053)) (q (w 0xde4608a290085 0xd4021c8731196 0x1663738122806b 0xea41d2869b00a2) (w 0x39a40f6827904fa 0x21b442a81e1053e 0x212c42f886310a2 0x10543938a05006a))) (q (q (w 0x3da01ac59b0786 0x3f413382db0eae 0x30c04f81070216 0x7842b685850456) (w 0x242c48186b515aa 0x1dfc480887b11fa 0xf44bb4073882a 0x2a402e803d92de)) (q (w 0x1cc14f8e690d72 0x105450283c30f3e 0x10e3518a790086 0x2f54579846110b1) (w 0x21540f08a47089e 0x218c428886510da 0xf0c557879f0086 0xcb201ac0350d46))))))) (q (q (q (q (q (q (w 0x1c2021c2db067e 0x17643388950b36 0x25e4074808300d1 0x10c02e806980d6) (w 0x1b44502877f13ea 0x2414600841507ba 0x234c4b889851eae 0x9401a889512be)) (q (w 0x366a012c0050002 0x5e40c2804101b2 0x2cc31b8f0e806b 0x105450285e10a8e) (w 0x87c08d406b83c2 0xb9416d806b00e3 0x7846c9833305ae 0x27d4480887b11fa))) (q (q (w 0x2035c10b07ba 0xb5c038407f98a2 0x63403f833304f2 0x151414b810b00d6) (w 0xf744fa8415140a 0x14fc123406b8002 0xd0c02880650cea 0x10c13c827d076e)) (q (w 0x21540f0807b053e 0x212c42f886310da 0x1d6c2a2859b00d6 0x1e7c39386a31456) (w 0x27d420a8a050786 0x302032c00107ba 0x113c2c2833307ee 0x240c35a81e10ada)))) (q (q (q (w 0x1ae48088fd1216 0xb9404880fd1dd9 0x9e4199827d0686 0x135403f8d930086) (w 0x42c035829f031a 0x1e7c2a282970002 0x10543bf8a050786 0x113a035c3dd13ea)) (q (w 0x218c43281e10bd2 0x401a806500d6 0x943ad8545052e 0x240bb4005800a) (w 0x1674353820506b2 0x12ea004c0d5023a 0x2012c0050ba6 0x21fc3e6406b9b1e))) (q (q (w 0x113c22480718ac2 0x1ee2f0809712fa 0xa64224856101f9 0x1524017809f020e) (w 0x1eac20186d105fa 0x6c41ee89f50086 0x259c01f82c480ff 0x9cc10b84eb04a6)) (q (w 0x17b403d81b100fe 0xf743d584150efe 0x4333806b12ea 0x94484886b11ae) (w 0x9600080050012 0x7c1e282911e61 0x132410f86230ace 0x7a454b8b6f0ba6))))) (q (q (q (q (w 0x19043c1401f8002 0x7ec061822b1726 0x2245468c990f9a 0x23f44818ad503c2) (w 0x215448088c110f6 0x10543bf86670bda 0x3abc038844e80d7 0x7842f080971256)) (q (w 0x3a42b082c480e3 0x24ac10b854f1d5e 0x6c403f809704e6 0x28142f681e100e2) (w 0xf743d584150efe 0x24a408b854a80e3 0x1c6333807100f7 0x78c221835b1f69))) (q (q (w 0x281413f86870c36 0xfd41774083882a 0x20c138844f1726 0x31404d82990526) (w 0x5c2a58097078a 0xe465c88d10cf6 0x17b40388873119e 0xe620a877f0cce)) (q (w 0x1ac01c812910a1 0x40048025003e 0x1782004c0050602 0xba00fc0011c8a) (w 0x400f81b11c8a 0x25d420186d10b36 0xba00fc86b11ae 0x281420186d106c2)))) (q (q (q (w 0x1540914025882a 0x99c719402f84fe 0x27c08382070456 0x1eac17e85490bc2) (w 0x1dfc0f0857707ba 0x25f47228039882a 0x42f6889d007e 0x14c3d2405592ea)) (q (w 0x1a1c30d806d0b86 0x15443540538bc2 0x1400f88d700ab 0x1ae16b811c803f) (w 0x192400a810b0666 0x1c61ee89f503c2 0x27d40f081170665 0x364a043c00107ba))) (q (q (w 0x2e4c20783f90416 0x2260f08a8d0aee 0x403d80710001 0x11b442c4071803e) (w 0x175c2db8473085a 0x15242f08291043e 0x8e4212407b90c6 0x175c2398d9f0942)) (q (w 0x212c62e885919c2 0x100c3a7807b10be 0xc04002801f00e2 0x16ac334408d8002) (w 0x11cc24583410236 0x317467085d70c0a 0x1ec046833305ae 0x100c1ee874f13ea)))))) (q (q (q (q (q (w 0x218c64581e10b26 0xc0400081e900e2 0x1c6002801f0012 0xd84012854f0071) (w 0x14a01cc415140a 0x32c1828bff01fa 0xac20d83310666 0x153c757844f081e)) (q (w 0x24ac499892510fe 0xe404880970116 0x10543bf85ed03c2 0xae00083dd13ea) (w 0x100c3688bcd14fd 0x40158c1b0056 0x14e2f4855a8057 0xac4318a47151a))) (q (q (w 0x403884150efe 0xae002801f0012 0x1a7a038c78119cd 0x1d2446483ed0042) (w 0x33c148860908e6 0xf3417e8173018a 0x100c4f2874f0da2 0x28a443988cb1182)) (q (w 0x2f1c7248071118a 0x1ee42885ed03d2 0x1314317806b0c29 0xf743d588cb049e) (w 0xa4402688c080d7 0x21cc5e38d0300e2 0x99c2c440719196 0x9f4010840f040e)))) (q (q (q (w 0x1c2010c44f0892 0x27c04d802100d6 0x21cc2f682fd02e6 0x100c36883cd11b2) (w 0xf743d58415140a 0x28a44688cb9119e 0x233c42888d900f6 0x4004801f0056)) (q (w 0x1b5a004c0050602 0xeec101825111fa 0x348200fc5490bc2 0x28400f402b812e) (w 0x152414883cf033a 0x7e19e81790bda 0xf3c16782cb0fe5 0x25c0428d21188a))) (q (q (w 0xcf40d982db003e 0x5e40f083310666 0x27d414b85450216 0x25d2035c00107ba) (w 0x10ac51f876b1e4a 0x240bc800500d6 0x61427c857c80d7 0x2dbc792819d1b36)) (q (w 0xc040f48c8b00de 0x14d442c406f82f2 0x1ac431806f10ca 0x400482970a8a) (w 0x54c13d4005800a 0x55410f83c90522 0x2814002800981aa 0xc2035c001082a))))) (q (q (q (q (w 0x1b4402e40298052 0x87c01489710806 0xa6035800101aa 0x9e2018c0590d35) (w 0x39a44de834300b6 0x21540f08059853e 0x212c42f886310ce 0x14181806b0052)) (q (w 0x105450283c30e4e 0x22014c59b0002 0x234c01b8415140a 0xa443988cb10a2) (w 0x3ad2004c001000a 0xa60e781db0632 0x262c023856d00bd 0xde4ba89830052))) (q (q (w 0x1b0414881210a91 0x4d41b4869c80b7 0x64422589d3009e 0x206c4a5883f176a) (w 0x22344ab897112ee 0x8440d281a300b6 0xdc6d786c10522 0x100c36883c30052)) (q (w 0x29b433b8908806f 0x141c03080c2809f 0xf743d580730b0a 0x103c2b0822b0362) (w 0x113c20a877f1d5e 0x22c018405d83c2 0x1fc26a825300ba 0x26f4054834304f2)))) (q (q (q (w 0x1c9c039829f1cd2 0x105450283c30f3e 0xc60f083dd0f56 0x257c4c280691209) (w 0x7840278031112a 0x10543bf8a050606 0xf453689748063 0x240414f8e69137a)) (q (w 0xdc018888d12e2 0xc61e1879f0e4e 0xb9419980c90c31 0x9e42a4806d01fa) (w 0x21ac02d8855053e 0x291c0f08eaf0b0a 0x217c431886710ca 0x1dfc50283030062))) (q (q (w 0xf743d589f5082a 0xa402380188063 0x1400080090062 0x660f085468013) (w 0x3c2014cad70829 0x3740258291059e 0x406a811d043e 0x24a2018c009000a)) (q (w 0x24044318001078a 0xcac07b40378062 0x9d417e8bcd0202 0x1eac20186d10eaa) (w 0x19043c9403d87ba 0xf413f808b0c6e 0x10541ee8a0513ea 0x2ef45d787330aa2)))))))) (q (q (q (q (q (q (q (w 0x141818001006e 0x218c4ab888d0b36 0xde02380311202 0x6410f8033010d) (w 0x31e400040338002 0x190417280cc807b 0x24945de8baf0c6e 0xc0c019803d10fe)) (q (w 0xf744fa8031000a 0xdc012808b012e 0x1e4a019c0010b36 0xcc498403d8202) (w 0xdc2cd8025012e 0x11c00c40258002 0x156a023c0010067 0x1b8c1728333020a))) (q (q (w 0x35410f85e110b2 0x141818047175e 0xdc1ee89f503c2 0x215442f884b0002) (w 0x944358031004a 0xb3c56f827a804b 0xc606a86c1043e 0xc44608a29019d)) (q (w 0x28141e688511196 0x52018c001082a 0x15c46286490faa 0x233c4658001098a) (w 0xbf40b980c5005e 0x281420186d10b36 0x1b9c5148001082a 0x1b044608baf0526)))) (q (q (q (w 0x1418180310522 0x214446588730012 0x9446b8001004a 0x8ac0ec84a4804b) (w 0xa413e82fd0446 0x1b02017c415140a 0x306c0174031859e 0x255c44683030002)) (q (w 0x20fc0cf81ac805f 0x5440d813709ee 0x5cc07980fb0c82 0x100c36882fd179a) (w 0xf431b4037911a 0x2ebc3fa803704ea 0x1b04480865f177a 0xc0c02a802f0522))) (q (q (w 0xf744fa8009000a 0x218c4ab888d0002 0x240a017c02512de 0x48c01882531b0e) (w 0x1e2c044854f0fee 0x7c413386e90e82 0xf40488097010a 0x1440d881e10bda)) (q (w 0x2194029844e8063 0x1400c85490062 0x10543bf83c30e4e 0xbc0f083dd13ea) (w 0x2401280550002 0x1e0c43f835a8063 0xa641498c431726 0x24404b808b18f2))))) (q (q (q (q (w 0x17b4181803d0072 0xf744fa84150efe 0xa4c71a403783c2 0x217c52388550532) (w 0xa4436080371096 0x1418180550062 0x10543bf80090bda 0x401781e1004a)) (q (w 0x88c04f84c4805f 0xa413e82fd0456 0xf743d58415140a 0x230414984c48053) (w 0x17b418186c10042 0x235c14888cb10e6 0x5cc014809f0136 0x1b441818a2905fa))) (q (q (w 0x1eac20a8a050806 0x214446788cb07ba 0x9401788d11972 0x2600280010012) (w 0x1522012c1550795 0xa6000842b0056 0x4014803310c5 0x240bc80250a8a)) (q (w 0x31e400f4029800a 0x364c19983bb0366 0x10ac0f083dd13ea 0xa5c18180010216) (w 0x240bc80250a8a 0x13e40d6401f800a 0x366c076886b0262 0x27d419880f30e6e)))) (q (q (q (w 0xa741dd83dd0fba 0x7c431885503c2 0x5e40028001004a 0xa400485450082) (w 0x140128064803f 0x7e00f800902f2 0x7c02080670069 0x90c06a401f8012)) (q (w 0x24020801f039e 0x24a2002c001000a 0x4cc0008863002e 0x54c1e44009800a) (w 0x642a4821f02ae 0x3ec408401f8002 0xd74198886b002e 0xa441e486c1067a))) (q (q (w 0x7841ee89f5003e 0x1409980010012 0x7e11888508013 0x1409980010012) (w 0x106c08b8e448013 0x420186d102e6 0x2314012c0050266 0x40028133002e)) (q (w 0x7a46738c8a8053 0x24014886b19fe 0x2ff46c040298602 0x694498802b998e) (w 0x2407d87eb1022 0x1b44203841b002e 0x400281330806 0x140998017118a)))))) (q (q (q (q (q (w 0x9c435402f8002 0x37c00c865b1aea 0x21440e88863043e 0x40148009005e) (w 0x54324886a8013 0x16dc21687d50033 0x216418085e1043e 0x9e012800110c6)) (q (w 0x1932014c11109b1 0x414133885d04aa 0x21aa017c85f1096 0x218c2f4802f0052) (w 0x23c04a801910b2 0x1dfc4fa8859004e 0x10541ee876113ca 0x4012886d1802))) (q (q (w 0x4cc000801f0012 0xc047744009800a 0xa60d28200804f 0x294434782530245) (w 0x18dc375802918f2 0x318c3f5881110fe 0x101c0b9808b1b0a 0x1c9c50280fb0202)) (q (w 0xf0c20a841b0da2 0x400b80270806 0x242cd80050266 0x9c05a886a804f) (w 0x7a47c440298012 0x27d4021805910ce 0x10541ee8727140a 0x217c425859b0786)))) (q (q (q (w 0x218c0f0802910aa 0x241808001004e 0x214409982308013 0x2600480050002) (w 0x219422785e90031 0x24012886303c2 0x13c443d40098002 0x2400f40198362)) (q (w 0x2600080050266 0x2400086471c89 0xbf40858074803f 0x2200fc009003e) (w 0x2200fc01f174a 0xaa004c01f098e 0x1954004401f9b5e 0x9e32b8008804b))) (q (q (w 0x23e2014c64b0011 0x23dc63c88fb0782 0x141c498402b920a 0xf0c3cf829f09aa) (w 0xac50f80191306 0x40048081079a 0x2200cc029004e 0x6600c802799fa)) (q (w 0x26c04182710041 0x287c1b080c50a9e 0xfc403b402b879a 0xd2444b82fa805f) (w 0x1db400782930532 0x1e4004400f8e4e 0x10b43ea40318052 0x262c4ba89db0eca))))) (q (q (q (q (w 0xce00080970602 0x174c02481cb0975 0x7a401989331dd2 0xc0401480190012) (w 0xa4c0154033804a 0x259c4be8975009a 0x25c1b080170a96 0x42f683cd143e)) (q (w 0x9400c80331262 0xba015c0310052 0x195c4a1402f818a 0x404b859b005e) (w 0x287c1b084030e9e 0x25c2a5801712ea 0xbe4988001079a 0x1c0430a814d0c85))) (q (q (w 0x131410c862f074a 0x26c149802103c6 0x25f44ba803f009a 0xd841ee87ab12ce) (w 0x3141e68a1f012e 0xbc498854b002e 0xa401280310056 0x642f680090002)) (q (w 0x2fc0a04009804e 0x10b402b83f30c7e 0x54423c8c750e92 0xa5c0208d9b11f6) (w 0x24144f9813310f6 0x1d3c36888f718f2 0x1c7c05840178806 0x860bc801983be)))) (q (q (q (w 0x96423818112a5 0x151408580170042 0x400482970c8e 0x5c3238356802f) (w 0x218455a40178012 0x191c484402182f2 0x5e45ae8ab4804f 0x240bc80270032)) (q (w 0x191c3694017802e 0x9200bc009002e 0x2ad40b38097003e 0x3e414b810b02f2) (w 0x1409980010a8a 0x2200fc009002e 0x7c00b800500fa 0x18fa00fc655002f))) (q (q (w 0x3e43ea842d02c6 0x25c14b80411b36 0x348400f842b0002 0x5e00b80810012) (w 0x192c002401f974a 0x366c42a80f90da6 0x1600f80170012 0x36bc55a8cc70041)) (q (w 0x34346c4401f82f2 0x21ac0bc801f1066 0x160048017000a 0x266c28b131021) (w 0x57200bc00503e9 0x141d3401f800a 0x9e002819a804b 0x230447b8f5d1201))))))) (q (q (q (q (q (w 0x2312014c80f10aa 0x1972015c811068a 0x4013802903ea 0x2014c185000a) (w 0x4a017c7370a96 0x10dc38587030116 0x3614015854d0012 0x249443f8811118a)) (q (w 0x9400a8737005e 0xa40c28001004e 0xf0c0078ada8013 0x3e42f884b10da) (w 0x1ae4007812910cd 0x216442e8851068a 0x61401480091006 0x29a004c01f0002))) (q (q (w 0x8c494400f800a 0x400283cd0a96 0x33c400e886a8027 0x9400a8737002e) (w 0x7601380090102 0x7200fc13d01a9 0x4a004c00905be 0x9c01280150216)) (q (w 0x5c46b801710d6 0x1f02009c00502ba 0x1bdc4fa86d1008a 0x42c00280010de6) (w 0x4c00b8d44803b 0x2a007c00f0047 0x2e00280e703d6 0x87409784270b2d)))) (q (q (q (w 0x2400081f9005a 0x115a014c0230102 0x1c16480291dce 0x694001803b0e0a) (w 0x712001c0090046 0xc5fc800d0016 0x24002814303d6 0x229c00440078046)) (q (w 0x744da400d8046 0x274404b8a291252 0x7cc1e3821f0522 0x400287050006) (w 0x8c0408009034a 0x20400a800d0f46 0x39c07a81330046 0x9c00b8025000e))) (q (q (w 0x2d7400b886b001e 0x360118009034a 0x6945fc8bfb0041 0x3e400ec0090046) (w 0x5c00780070043 0x72003c00d004e 0x8c00680071dee 0x21746cf8536800f)) (q (w 0x47419e801105ae 0x4cc779801f01aa 0x5446b800100c6 0x240d28017074e) (w 0x8c0408005004e 0x6d45fc800a8003 0x7ac00080038006 0xe9c00a80630266))))) (q (q (w 0x140138009002e 0x6a000c0230102 0x1d8400f8cab091e 0x5c00283a70806) (w 0x8c0408027000e 0x2400b81eb0006 0x840118005004e 0xb3c2cc40018002)) (q (w 0x5c0008363147e 0x8c00481a5000e 0x2ad2000c027001e 0x400981790032) (w 0x46 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h59 h60 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3918,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R (R Z1793 u97 97) u103 103),Z2901⟩,⟨⟨Z302,(R Z3994 u103 103),Z302,Z302⟩,Z1156,Z2026,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z524,Z4073,Z524,Z524⟩,Z1287,(R u109 Z2309 109),Z3560⟩,⟨⟨Z781,Z4162,Z781,Z781⟩,(R (R Z1473 u31 31) u61 61),Z2647,Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u98 Z1829 98),Z2948⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,Z1192,(R u109 Z2109 109),Z3328⟩,⟨⟨Z593,(R Z4103 u103 103),Z593,Z593⟩,(R Z1337 u94 94),(R u109 Z2362 109),Z3602⟩,⟨Z815,Z1510,(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,Z1064,(R u34 Z1910 34),Z3013⟩,⟨⟨(R u1 Z408 1),Z4035,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,(R u98 Z2157 98),Z3445⟩,⟨⟨(R Z643 u45 45),Z4121,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1397,Z2453,Z3651⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1630 u31 31),Z2761,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3974 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),Z1959,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z452 65),Z4054,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,Z2223,Z3498⟩,⟨⟨Z719,Z4146,Z719,Z719⟩,Z1436,(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨Z935,(R u98 Z1737 98),Z2795,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z984 18),Z1799,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z310,(R Z4000 u112 112),Z310,Z310⟩,(R Z1178 u119 119),Z2053,(R u63 Z3267 63)⟩,⟨⟨Z530,(R Z4077 u60 60),Z530,Z530⟩,(R u18 Z1297 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3577⟩,⟨⟨Z785,Z4166,Z785,Z785⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2673 u60 60),Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1840 98),(R Z2963 u125 125)⟩,⟨⟨Z381,Z4020,Z381,Z381⟩,Z1200,(R u34 Z2122 34),Z3339⟩,⟨⟨Z613,(R Z4108 u103 103),Z613,Z613⟩,Z1349,Z2374,Z3617⟩,⟨(R (R Z826 u79 79) u112 112),Z1515,Z2733,Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3960,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1071,(R u34 Z1918 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z421 1),(R Z4041 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R u98 Z2163 98),Z3460⟩,⟨⟨(R u109 Z653 109),(R Z4134 u112 112),(R u109 Z653 109),(R u109 Z653 109)⟩,Z1406,Z2459,Z3680⟩,⟨(R u82 Z906 82),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2769,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3978 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R Z1979 u55 55),Z3194⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,Z1256,Z2236,Z3521⟩,⟨⟨Z725,(R Z4150 u60 60),Z725,Z725⟩,Z1440,(R u98 (R u82 Z2583 82) 98),Z3749⟩,⟨Z948,Z1746,Z2804,Z3904⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3928 u103 103),Z88,Z88⟩,(R u82 Z998 82),(R u34 Z1810 34),Z2932⟩,⟨⟨Z317,Z4007,Z317,Z317⟩,Z1182,Z2067,(R u63 Z3274 63)⟩,⟨⟨Z542,(R Z4085 u112 112),Z542,Z542⟩,(R u18 Z1305 18),Z2329,Z3582⟩,⟨Z790,Z1501,Z2690,Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,(R Z1874 u45 45),(R Z2989 u60 60)⟩,⟨⟨Z395,Z4026,Z395,Z395⟩,Z1210,(R u34 Z2132 34),Z3372⟩,⟨⟨Z617,(R (R Z4112 u60 60) u103 103),Z617,Z617⟩,(R (R Z1366 u31 31) u59 59),(R u63 Z2390 63),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),Z1526,(R (R Z2748 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3964 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R u98 Z1937 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,Z2185,Z3465⟩,⟨⟨Z671,(R Z4138 u112 112),Z671,Z671⟩,Z1423,Z2511,Z3688⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1663 1) 34),Z2779,Z3883⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3982,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1130,(R Z1984 u55 55),(R Z3198 u61 61)⟩,⟨⟨(R Z507 u66 66),(R Z4063 u60 60),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1264,Z2253,Z3538⟩,⟨⟨(R Z747 u31 31),Z4154,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1447,Z2597,Z3762⟩,⟨Z961,Z1763,Z2872,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3933,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u34 Z1815 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z323,Z4011,Z323,Z323⟩,Z1187,(R Z2089 u45 45),Z3321⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,(R u82 Z1323 82),Z2344,Z3589⟩,⟨Z795,Z1506,Z2697,Z3813⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3952 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1053,(R u109 Z1898 109),Z3003⟩,⟨⟨Z403,Z4031,Z403,Z403⟩,Z1214,(R u98 Z2148 98),Z3397⟩,⟨⟨Z621,Z4117,Z621,Z621⟩,(R u123 Z1382 123),(R u63 Z2402 63),Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1620,Z2753,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3969 u79 79) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u123 Z3068 123)⟩,⟨⟨(R u65 Z446 65),Z4049,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1236,(R Z2196 u59 59),Z3491⟩,⟨⟨Z701,Z4142,Z701,Z701⟩,Z1428,(R Z2538 u97 97),Z3716⟩,⟨Z922,(R u34 Z1719 34),Z2787,Z3895⟩⟩,⟨⟨⟨Z293,Z3986,Z293,Z293⟩,(R (R Z1151 u31 31) u55 55),Z2019,Z3220⟩,⟨⟨Z517,Z4068,Z517,Z517⟩,Z1274,Z2265,Z3543⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1464,(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨Z969,Z1768,(R Z2883 u55 55),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3919 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R (R Z1794 u97 97) u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z305,Z3995,Z305,Z305⟩,Z1161,Z2028,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,Z1288,(R u109 Z2311 109),Z3572⟩,⟨⟨Z782,(R Z4163 u60 60),Z782,Z782⟩,Z1490,Z2653,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3938 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u98 Z1836 98),(R u123 Z2953 123)⟩,⟨⟨Z377,Z4016,Z377,Z377⟩,Z1196,(R Z2114 u97 97),Z3333⟩,⟨⟨Z594,(R (R Z4105 u103 103) u112 112),Z594,Z594⟩,Z1341,(R u109 Z2363 109),Z3603⟩,⟨Z817,Z1512,(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,Z1065,(R u34 Z1911 34),Z3015⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R u98 Z2158 98),Z3446⟩,⟨⟨Z650,(R Z4122 u60 60),Z650,Z650⟩,Z1399,Z2456,Z3661⟩,⟨(R u82 Z901 82),(R Z1631 u31 31),Z2762,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3975 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z1962,Z3111⟩,⟨⟨Z455,(R Z4056 u112 112),Z455,Z455⟩,Z1248,Z2224,Z3500⟩,⟨⟨(R Z720 u94 94),Z4147,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1437,(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨Z936,(R u98 Z1739 98),Z2800,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3923,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u34 Z1800 34),(R Z2911 u128 128)⟩,⟨⟨Z314,Z4002,Z314,Z314⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R u63 Z3268 63)⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,(R u18 Z1299 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3578⟩,⟨⟨Z786,(R Z4167 u60 60),Z786,Z786⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2678,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1850,Z2965⟩,⟨⟨Z382,(R Z4022 u103 103),Z382,Z382⟩,Z1202,(R u34 Z2125 34),Z3341⟩,⟨⟨Z614,(R Z4109 u103 103),Z614,Z614⟩,Z1355,Z2375,Z3618⟩,⟨(R (R Z827 u79 79) u112 112),Z1516,Z2736,Z3837⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3961 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1072,(R u34 Z1922 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,Z2170,Z3462⟩,⟨⟨(R u109 Z654 109),(R Z4135 u112 112),(R u109 Z654 109),(R u109 Z654 109)⟩,(R Z1418 u60 60),Z2460,Z3682⟩,⟨(R u82 Z907 82),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2773,Z3880⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3979 u60 60) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z1980,Z3195⟩,⟨⟨Z489,Z4060,Z489,Z489⟩,Z1259,Z2241,Z3524⟩,⟨⟨Z726,Z4151,Z726,Z726⟩,Z1441,(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨Z949,Z1751,Z2805,(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3929,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z318,Z4008,Z318,Z318⟩,Z1184,Z2074,Z3317⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,(R u18 Z1306 18),Z2341,Z3585⟩,⟨Z791,Z1502,Z2691,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,(R Z1877 u45 45),(R Z2991 u60 60)⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,Z1211,(R u34 Z2134 34),Z3385⟩,⟨⟨Z618,(R Z4113 u103 103),Z618,Z618⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2392 63),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),Z1606,(R (R Z2750 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3965 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R u98 Z1942 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1231,(R Z2191 u59 59),Z3467⟩,⟨⟨Z694,(R (R Z4139 u60 60) u112 112),Z694,Z694⟩,Z1425,Z2512,Z3703⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1666 1) 34),Z2781,Z3884⟩⟩,⟨⟨⟨Z275,Z3983,Z275,Z275⟩,Z1132,Z2011,(R Z3199 u61 61)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1267,Z2257,Z3539⟩,⟨⟨(R Z748 u31 31),Z4155,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1452,Z2598,Z3763⟩,⟨Z962,Z1764,Z2875,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u98 Z1826 98),(R u123 Z2940 123)⟩,⟨⟨Z329,Z4012,Z329,Z329⟩,Z1189,Z2094,Z3323⟩,⟨⟨Z571,Z4097,Z571,Z571⟩,(R u82 Z1328 82),Z2345,Z3591⟩,⟨Z796,Z1507,Z2700,Z3817⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,Z1057,(R (R Z1901 u97 97) u103 103),Z3004⟩,⟨⟨Z404,(R Z4032 u60 60),Z404,Z404⟩,Z1215,(R u98 Z2151 98),Z3417⟩,⟨⟨Z630,Z4118,Z630,Z630⟩,(R Z1388 u95 95),Z2446,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),Z1623,Z2755,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3970 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R u123 Z3099 123)⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1239,(R u123 Z2199 123),Z3493⟩,⟨⟨Z702,Z4143,Z702,Z702⟩,Z1430,(R Z2539 u97 97),Z3718⟩,⟨Z924,(R u34 (R Z1729 u2 2) 34),Z2788,Z3896⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3987,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2020,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z518,(R Z4070 u112 112),Z518,Z518⟩,Z1280,Z2269,Z3545⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨Z970,Z1769,(R Z2884 u55 55),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),(R (R Z1795 u97 97) u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z308,Z3996,Z308,Z308⟩,(R Z1176 u95 95),Z2029,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,(R u18 Z1290 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3574⟩,⟨⟨Z783,Z4164,Z783,Z783⟩,(R (R Z1494 u94 94) u95 95),Z2654,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R u98 Z1837 98),(R u123 Z2954 123)⟩,⟨⟨Z378,Z4017,Z378,Z378⟩,Z1197,Z2117,Z3335⟩,⟨⟨Z606,(R Z4106 u103 103),Z606,Z606⟩,Z1343,(R u109 Z2364 109),Z3613⟩,⟨Z820,Z1513,(R (R Z2724 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨Z186,Z3958,Z186,Z186⟩,Z1069,(R u34 Z1916 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z417 1),(R Z4038 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R u98 Z2160 98),Z3447⟩,⟨⟨(R u109 Z651 109),Z4123,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1400,Z2457,Z3665⟩,⟨(R u82 Z902 82),Z1649,Z2767,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3976 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z1965,(R Z3123 u128 128)⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,Z1251,Z2228,Z3505⟩,⟨⟨(R Z721 u94 94),Z4148,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1438,(R u34 (R u18 Z2561 18) 34),Z3726⟩,⟨Z937,(R u98 Z1742 98),Z2801,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z986 18),(R u34 Z1801 34),Z2912⟩,⟨⟨Z315,Z4005,Z315,Z315⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2059 u103 103) u112 112),(R u63 Z3272 63)⟩,⟨⟨Z532,(R Z4079 u103 103),Z532,Z532⟩,(R u18 Z1302 18),(R (R u109 Z2327 109) u125 125),Z3579⟩,⟨Z787,(R (R Z1498 u94 94) u125 125),Z2679,Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,Z1852,Z2971⟩,⟨⟨Z388,Z4023,Z388,Z388⟩,Z1205,(R u34 Z2128 34),Z3351⟩,⟨⟨Z615,(R Z4110 u103 103),Z615,Z615⟩,(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3619⟩,⟨(R Z829 u112 112),Z1520,Z2745,Z3839⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3962 u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1074,(R u98 Z1932 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4043,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,Z2172,Z3463⟩,⟨⟨(R u109 Z663 109),(R Z4136 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1420 u60 60),Z2488,Z3684⟩,⟨(R u82 Z909 82),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2776,Z3881⟩⟩,⟨⟨⟨Z244,(R Z3980 u79 79),Z244,Z244⟩,(R Z1126 u94 94),(R Z1982 u55 55),Z3196⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1260,(R Z2247 u60 60),Z3525⟩,⟨⟨Z729,Z4152,Z729,Z729⟩,Z1442,(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨Z950,Z1752,Z2859,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3931 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1007 82),(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z319,Z4009,Z319,Z319⟩,Z1185,Z2080,Z3318⟩,⟨⟨Z547,Z4091,Z547,Z547⟩,(R u82 Z1316 82),Z2342,Z3586⟩,⟨Z792,Z1503,Z2692,Z3809⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3949 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u109 Z1886 109),Z2992⟩,⟨⟨Z401,Z4028,Z401,Z401⟩,Z1212,(R u34 Z2137 34),Z3392⟩,⟨⟨Z619,(R Z4115 u112 112),Z619,Z619⟩,Z1369,(R u63 Z2399 63),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),Z1617,(R Z2751 u125 125),Z3843⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3966 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1082 18),(R u98 Z1943 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,(R Z2193 u59 59),Z3488⟩,⟨⟨Z695,(R Z4140 u112 112),Z695,Z695⟩,Z1426,Z2513,Z3704⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1668 1) 34),Z2782,Z3885⟩⟩,⟨⟨⟨Z287,Z3984,Z287,Z287⟩,Z1135,Z2013,(R Z3200 u61 61)⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,Z1268,Z2258,Z3540⟩,⟨⟨(R Z749 u31 31),(R Z4156 u60 60),(R Z749 u31 31),(R Z749 u31 31)⟩,Z1453,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨Z965,Z1765,(R Z2880 u55 55),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3935,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u98 Z1827 98),(R u123 Z2941 123)⟩,⟨⟨Z332,(R Z4013 u60 60),Z332,Z332⟩,Z1190,(R u109 Z2102 109),Z3325⟩,⟨⟨Z588,(R Z4099 u60 60),Z588,Z588⟩,(R u82 Z1329 82),(R Z2354 u45 45),Z3595⟩,⟨Z797,Z1508,Z2706,Z3823⟩⟩,⟨⟨⟨Z175,Z3954,Z175,Z175⟩,Z1058,Z1905,Z3010⟩,⟨⟨Z405,Z4033,Z405,Z405⟩,Z1216,(R u98 Z2152 98),Z3424⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,Z1394,Z2448,Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1628 u31 31),Z2756,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3972 u79 79) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R u123 Z3100 123)⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,(R u123 Z2212 123),Z3495⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,Z1432,Z2541,Z3719⟩,⟨Z926,(R u98 Z1735 98),Z2793,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3988,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2021,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,Z1283,(R Z2270 u112 112),Z3546⟩,⟨⟨Z779,(R Z4160 u60 60),Z779,Z779⟩,(R (R Z1470 u31 31) u61 61),(R u123 Z2640 123),Z3787⟩,⟨(R u18 Z971 18),Z1781,Z2897,(R Z3916 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R (R Z1798 u97 97) u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z309,(R Z3999 u112 112),Z309,Z309⟩,(R (R Z1177 u95 95) u119 119),Z2031,(R u63 Z3266 63)⟩,⟨⟨Z529,Z4076,Z529,Z529⟩,(R u18 Z1293 18),(R (R u109 Z2324 109) u111 111),Z3575⟩,⟨⟨Z784,(R Z4165 u60 60),Z784,Z784⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2671 u60 60),Z3797⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3940 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u98 Z1839 98),Z2958⟩,⟨⟨Z380,Z4019,Z380,Z380⟩,Z1199,(R u34 Z2119 34),Z3337⟩,⟨⟨Z612,(R Z4107 u103 103),Z612,Z612⟩,Z1344,(R u109 Z2365 109),Z3614⟩,⟨(R (R Z825 u79 79) u112 112),Z1514,(R (R Z2726 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3959 u60 60),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1070,(R u34 Z1917 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4039,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,(R u98 Z2161 98),Z3456⟩,⟨⟨Z652,(R Z4133 u112 112),Z652,Z652⟩,Z1402,Z2458,Z3670⟩,⟨(R u82 Z903 82),(R (R Z1653 u94 94) u95 95),Z2768,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3977 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z1971,Z3177⟩,⟨⟨(R Z483 u2 2),Z4058,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1254,Z2230,Z3517⟩,⟨⟨(R Z723 u94 94),(R Z4149 u60 60),(R Z723 u94 94),(R Z723 u94 94)⟩,Z1439,(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨Z940,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3925,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z997 82),(R u34 Z1802 34),Z2921⟩,⟨⟨Z316,Z4006,Z316,Z316⟩,(R (R Z1181 u95 95) u119 119),Z2064,(R u63 Z3273 63)⟩,⟨⟨Z536,Z4081,Z536,Z536⟩,(R u18 Z1303 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3581⟩,⟨Z788,(R (R Z1499 u95 95) u125 125),Z2680,Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,Z1868,Z2972⟩,⟨⟨Z391,(R Z4025 u112 112),Z391,Z391⟩,Z1208,(R u34 Z2131 34),Z3359⟩,⟨⟨Z616,(R Z4111 u103 103),Z616,Z616⟩,(R (R Z1364 u31 31) u59 59),(R u63 Z2388 63),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),Z1525,(R (R Z2747 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3963 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R u98 Z1936 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,Z2179,Z3464⟩,⟨⟨(R u109 Z664 109),(R Z4137 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1421,Z2499,Z3686⟩,⟨(R u82 Z910 82),(R (R Z1657 u95 95) u128 128),Z2778,Z3882⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3981,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1129,(R Z1983 u55 55),Z3197⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,Z1262,Z2252,Z3536⟩,⟨⟨Z735,Z4153,Z735,Z735⟩,Z1444,Z2594,Z3759⟩,⟨Z960,Z1753,Z2871,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3932,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1008 82),(R u34 Z1814 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z320,Z4010,Z320,Z320⟩,Z1186,(R Z2086 u45 45),Z3319⟩,⟨⟨(R Z564 u79 79),Z4093,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1322 82),Z2343,Z3587⟩,⟨Z793,Z1504,Z2694,Z3810⟩⟩,⟨⟨⟨Z139,Z3950,Z139,Z139⟩,Z1052,(R u109 Z1887 109),Z2998⟩,⟨⟨Z402,Z4030,Z402,Z402⟩,Z1213,(R u98 Z2145 98),Z3395⟩,⟨⟨Z620,Z4116,Z620,Z620⟩,(R u123 Z1371 123),(R u63 Z2401 63),Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),Z1618,(R (R Z2752 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3967 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4048 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R Z2195 u59 59),Z3489⟩,⟨⟨Z697,Z4141,Z697,Z697⟩,Z1427,(R Z2537 u97 97),Z3706⟩,⟨Z917,(R u34 (R u1 Z1669 1) 34),Z2783,Z3886⟩⟩,⟨⟨⟨Z288,Z3985,Z288,Z288⟩,Z1141,Z2016,(R Z3201 u61 61)⟩,⟨⟨Z515,(R Z4067 u103 103),Z515,Z515⟩,Z1273,Z2259,Z3542⟩,⟨⟨(R Z750 u31 31),Z4157,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1455,(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨Z967,Z1766,(R Z2881 u55 55),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u98 Z1828 98),(R u123 Z2942 123)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4014 u60 60),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1191,(R u109 Z2103 109),Z3327⟩,⟨⟨Z590,Z4101,Z590,Z590⟩,(R u82 Z1334 82),(R u109 Z2361 109),Z3596⟩,⟨Z814,Z1509,Z2719,Z3826⟩⟩,⟨⟨⟨Z176,Z3955,Z176,Z176⟩,Z1063,(R u34 Z1906 34),Z3012⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,Z1217,(R u98 Z2154 98),Z3437⟩,⟨⟨(R Z640 u45 45),Z4120,(R Z640 u45 45),(R Z640 u45 45)⟩,Z1395,Z2450,Z3644⟩,⟨(R u18 Z894 18),(R Z1629 u31 31),Z2757,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3973 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1093 18),Z1955,(R u123 Z3101 123)⟩,⟨⟨(R u65 Z450 65),(R Z4053 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1245,(R Z2218 u111 111),Z3496⟩,⟨⟨(R Z718 u94 94),Z4145,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1433,(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨Z934,(R u98 Z1736 98),Z2794,Z3899⟩⟩,⟨⟨⟨Z300,(R Z3993 u103 103),Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),Z2025,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,Z1285,(R Z2271 u112 112),Z3547⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3789⟩,⟨(R u18 Z972 18),Z1782,Z2898,Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
