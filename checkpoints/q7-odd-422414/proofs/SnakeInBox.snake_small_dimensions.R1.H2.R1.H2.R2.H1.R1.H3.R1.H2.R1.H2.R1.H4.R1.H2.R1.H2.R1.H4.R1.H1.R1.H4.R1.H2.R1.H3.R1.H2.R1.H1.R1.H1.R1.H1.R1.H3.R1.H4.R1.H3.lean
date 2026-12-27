import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435874332) (lf 155655) (lf 155655)) (lf 26941189349391) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 26939175854093) (lf 12214640694) (lf 26939175854093) (lf 26939175854093)) (lf 9002857885867424759956) (lf 51133398278219) (lf 3375385)) (node (node (lf 10330573028832560988168) (lf 16912449637) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 614467) (lf 127558852821190) (lf 3490127)) (node (lf 100617059377319) (lf 120410416439435) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 79187223900077411688054791) (lf 1875998) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96768768655502) (lf 5704933397) (lf 1135040162709586106)) (node (node (lf 5570224147) (lf 16107651184) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 51133398294557) (lf 3195173)) (node (node (lf 15944730714125) (lf 138555109113976) (lf 15944730714125) (lf 15944730714125)) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3277145)) (node (lf 2751782921) (lf 15906513101) (lf 132506722107568) (lf 3506559))) (node (node (node (lf 5033517067) (lf 14362632278) (lf 5033517067) (lf 5033517067)) (lf 1080961229026328744) (lf 52232775721031) (lf 139104664527037)) (node (node (lf 46731190542357) (lf 15369617486) (lf 46731190542357) (lf 46731190542357)) (lf 12416639145) (lf 6376054863) (lf 3457327)) (node (lf 86441664369572064459407374) (lf 1035941177416278150) (lf 59930565173291) (lf 3457383)) (node (lf 10994466657705893576714) (lf 114912858267791) (lf 2007157) (lf 15704342544))) (node (node (node (lf 43431850270727) (lf 113261375242286) (lf 43431850270727) (lf 43431850270727)) (lf 8929061900174174208146) (lf 1777753) (lf 3293443)) (node (node (lf 118209782145159) (lf 15369715802) (lf 118209782145159) (lf 118209782145159)) (lf 1423205656064065580) (lf 860261) (lf 3227973)) (node (lf 1482925) (lf 15638143177) (lf 62129722712109) (lf 3441009)) (node (lf 3288703019) (lf 14027448521) (lf 9298276040563618513108) (lf 827416)))) (node (node (node (node (lf 1335431) (lf 16643981340) (lf 1335431) (lf 1335431)) (lf 11142049619144025096206) (lf 118211795902611) (lf 136904768684216)) (node (node (lf 44531361882121) (lf 131953610063926) (lf 44531361882121) (lf 44531361882121)) (lf 34638441930775) (lf 12765570287955625001034) (lf 3244315)) (node (node (lf 17044376608779) (lf 133056342933606) (lf 17044376608779) (lf 17044376608779)) (lf 11953940565911115726914) (lf 127558852591782) (lf 3244369)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 70926084153393) (lf 3375485))) (node (node (node (lf 11208417415) (lf 16241279006) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 14564368595) (lf 68727329235005)) (node (node (lf 82814444134824463330082835) (lf 13825065027) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617260679318) (lf 68725718556701) (lf 3326245)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3473755)) (node (lf 7046897705) (lf 1695823) (lf 63228563054643) (lf 196624))) (node (node (node (lf 11476787339) (lf 15704809578) (lf 11476787339) (lf 11476787339)) (lf 11289650596080848748562) (lf 12617969311018801217558) (lf 1056831)) (node (node (lf 47830433718291) (lf 133054732320846) (lf 47830433718291) (lf 47830433718291)) (lf 16711622825) (lf 1810649) (lf 3309875)) (node (lf 811043) (lf 5973286983) (lf 1630361895557480490) (lf 3211625)) (node (lf 102815948431499) (lf 114363102478478) (lf 68727329415253) (lf 16912449552))) (node (node (node (lf 25840603750411) (lf 15369355310) (lf 25840603750411) (lf 25840603750411)) (lf 7852171315) (lf 66526426865689) (lf 3482023)) (node (node (lf 117659959222406) (lf 133055537627226) (lf 117659959222406) (lf 117659959222406)) (lf 16980091061) (lf 1908965) (lf 3211591)) (node (lf 1368103) (lf 58829979623499) (lf 68727060930605) (lf 3539313)) (node (lf 4094042157) (lf 16174948553) (lf 9298276040562678857908) (lf 16107044888)))) (node (node (node (node (lf 89070240874630) (lf 11677319198) (lf 89070240874630) (lf 89070240874630)) (lf 97318524510375) (lf 1089990970954121427) (lf 2072795)) (node (node (lf 10035389073414974177288) (lf 1523779) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11437260579666835947558) (lf 121510733439179) (lf 3522845)) (node (node (lf 50029859659795) (lf 133056611369066) (lf 50029859659795) (lf 50029859659795)) (lf 1745101) (lf 62129454243913) (lf 3342675)) (node (lf 127005875298439) (lf 5436448843) (lf 13577380161131920359472) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 11678277678) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 16443449557) (lf 14020102025498287898684)) (node (node (lf 12013723795) (lf 15704342595) (lf 12013723795) (lf 12013723795)) (lf 31339772715033) (lf 14832853197) (lf 3162411)) (node (lf 10478164998020038606860) (lf 113812943986823) (lf 136905372803241) (lf 3318163)) (node (lf 15637749927) (lf 43435743043599) (lf 1666395090623021106) (lf 11677319184))) (node (node (node (lf 13624500363) (lf 16241680498) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 119311441748119) (lf 8658067569)) (node (node (lf 30238247673863) (lf 14362124374) (lf 30238247673863) (lf 30238247673863)) (lf 12685107371) (lf 1859683) (lf 3506487)) (node (lf 1859747) (lf 5436416009) (lf 130307900137643) (lf 3391851)) (node (lf 129204361715851) (lf 44535523155985) (lf 139104933028083) (lf 1335320))) (node (node (node (lf 43433863667727) (lf 133052584837166) (lf 43433863667727) (lf 43433863667727)) (lf 12416622771) (lf 136903762043093) (lf 3408135)) (node (node (lf 48929945346057) (lf 15436914790) (lf 48929945346057) (lf 48929945346057)) (lf 4228309023) (lf 57731273482311) (lf 3244363)) (node (lf 56628540153895) (lf 58829979607051) (lf 130307900154029) (lf 3473779)) (node (lf 12684992683) (lf 63227757764691) (lf 13872528070710125199416) (lf 245788)))) (node (node (node (node (lf 2617368583) (lf 13825064990) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 1089990970954113170) (lf 1990843)) (node (node (lf 1204243) (lf 1523813) (lf 1204243) (lf 1204243)) (lf 101717107957927) (lf 14698504347) (lf 3473695)) (node (node (lf 120409073868947) (lf 136355548954736) (lf 120409073868947) (lf 120409073868947)) (lf 1630279) (lf 66528037642313) (lf 3424599)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 132506789224625) (lf 3383707))) (node (node (node (lf 2885804043) (lf 1523875) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 1761367) (lf 16980549821)) (node (node (lf 14161436819) (lf 16912449603) (lf 14161436819) (lf 14161436819)) (lf 66524279021593) (lf 1135028616763703500) (lf 3522861)) (node (lf 10551960965571011592206) (lf 118211393151111) (lf 9150634525732254580904) (lf 3309923)) (node (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 16309313747) (lf 14362001424))) (node (node (node (lf 11543879818) (lf 16912769148) (lf 11543879818) (lf 11543879818)) (lf 133603213631667) (lf 972895731106496662) (lf 3187075)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 846779546229620890) (lf 1053968771944571042) (lf 3350935)) (node (lf 1482915) (lf 15638012103) (lf 1062978719843958954) (lf 3539307)) (node (lf 8633859947400709554314) (lf 62127843385361) (lf 139104933028053) (lf 548888))) (node (node (node (lf 95667109314694) (lf 12214362166) (lf 95667109314694) (lf 95667109314694)) (lf 12416622741) (lf 16711885013) (lf 3457297)) (node (node (lf 48932092846089) (lf 16241279077) (lf 48932092846089) (lf 48932092846089)) (lf 1548465) (lf 1612345848116068390) (lf 3359055)) (node (lf 56628540137479) (lf 120410416455883) (lf 139104127393965) (lf 3375481)) (node (lf 15906349229) (lf 50033618214931) (lf 136905641238745) (lf 1523740))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342556) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 34637770743847) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 44531361898509) (lf 15369420854) (lf 44531361898509) (lf 44531361898509)) (lf 1499191) (lf 51133398278171) (lf 3424537)) (node (node (lf 10330573028832560971784) (lf 16913309820) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 680003) (lf 127558852821158) (lf 3539279)) (node (lf 96218610196615) (lf 129206509461643) (lf 9298240007367613317292) (lf 3539321))) (node (node (node (lf 10134610055) (lf 15435874334) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 7852466261) (lf 2072701)) (node (node (lf 3422773267) (lf 16241868914) (lf 3422773267) (lf 3422773267)) (lf 101167352135846) (lf 68725718605901) (lf 3227941)) (node (lf 33537051025429) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3359067)) (node (lf 7046766631) (lf 14027432077) (lf 1085497268139327664) (lf 3539327))) (node (node (node (lf 9597722763) (lf 14631067738) (lf 9597722763) (lf 9597722763)) (lf 1466419) (lf 52232641470535) (lf 139104664395965)) (node (node (lf 14228299922) (lf 126457662455886) (lf 14228299922) (lf 14228299922)) (lf 16711622839) (lf 6376054815) (lf 3506479)) (node (lf 319523) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3506535)) (node (lf 10994736873683535806474) (lf 113813078204559) (lf 68727597867123) (lf 16107044880))) (node (node (node (lf 25840603766799) (lf 117659421818926) (lf 25840603766799) (lf 25840603766799)) (lf 1482805) (lf 48934106603545) (lf 3326211)) (node (node (lf 100065692762246) (lf 126458467762266) (lf 100065692762246) (lf 100065692762246)) (lf 12685107381) (lf 893029) (lf 3260741)) (node (lf 1876141) (lf 1663051) (lf 68726792478797) (lf 3457393)) (node (lf 4094009387) (lf 132505178595529) (lf 9298276040563618513076) (lf 1875992)))) (node (node (node (node (lf 1204363) (lf 16912449564) (lf 1204363) (lf 1204363)) (lf 11142112670088899674126) (lf 133605361377491) (lf 1121530463204868280)) (node (node (lf 44533509398541) (lf 133053121708086) (lf 44533509398541) (lf 44533509398541)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3277083)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (lf 1679561) (lf 127008761233574) (lf 3293521)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 13577380161132188991568) (lf 3391869))) (node (node (node (lf 13355901063) (lf 16643981342) (lf 13355901063) (lf 13355901063)) (lf 62125695688745) (lf 14832804051) (lf 14020102025498824900700)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 68725718491165) (lf 3211559)) (node (lf 10478020865789331144716) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3490139)) (node (lf 89464347826477860678582280) (lf 44535523139655) (lf 1666395641519816786) (lf 229392))) (node (node (node (lf 13624270987) (lf 16107044899) (lf 13624270987) (lf 13624270987)) (lf 11289920812058490978322) (lf 12617996333166656798742) (lf 778303)) (node (node (lf 17044108140551) (lf 136353267253326) (lf 17044108140551) (lf 17044108140551)) (lf 1116994424628740264) (lf 1810641) (lf 3522869)) (node (lf 1368227) (lf 7047028807) (lf 15906726115) (lf 3309929)) (node (lf 129205167038635) (lf 114363102445710) (lf 68727329415221) (lf 229400))) (node (node (node (lf 43432789794827) (lf 126455514972206) (lf 43432789794827) (lf 43432789794827)) (lf 4094107701) (lf 66526426767385) (lf 3514795)) (node (node (lf 13745439023113) (lf 136354072559706) (lf 13745439023113) (lf 13745439023113)) (lf 16980091053) (lf 1941733) (lf 3293511)) (node (lf 30239724216359) (lf 58829979639883) (lf 139104396091627) (lf 3359091)) (node (lf 7315267629) (lf 1080978823360118984) (lf 2039929) (lf 16241279000)))) (node (node (node (node (lf 1105927) (lf 12214255646) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 981902380739747986) (lf 2072763)) (node (node (lf 10035389090457605750796) (lf 13825949774) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11437260579666835947542) (lf 14832853203) (lf 3359007)) (node (node (lf 50029859659787) (lf 136355146301546) (lf 50029859659787) (lf 50029859659787)) (lf 1876173) (lf 62129454243881) (lf 3375445)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 132507057856721) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 12214255651) (lf 40133852274697) (lf 40133852274697)) (lf 11879702701) (lf 14564368533) (lf 14020088509751603462204)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 16980353243) (lf 3244331)) (node (lf 10478164998020038557708) (lf 127008023060679) (lf 132506789159081) (lf 3514795)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 16443662547) (lf 12214255632))) (node (node (node (lf 15944059559947) (lf 16643981347) (lf 15944059559947) (lf 15944059559947)) (lf 102816485367955) (lf 119311441649815) (lf 8658034801)) (node (node (lf 47830433718279) (lf 15369683030) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 63229100089443) (lf 3522871)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 15772442827) (lf 3441003)) (node (lf 129205167022219) (lf 44535523123217) (lf 136905641320661) (lf 11677319192))) (node (node (node (lf 81605370723245044522893318) (lf 136351119769646) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12685058227) (lf 14564384969) (lf 3424519)) (node (node (lf 31337759285257) (lf 15705350250) (lf 31337759285257) (lf 31337759285257)) (lf 4228243487) (lf 57731273252903) (lf 3293515)) (node (lf 30239724199943) (lf 99739700883462732043010058) (lf 139104396091597) (lf 3506547)) (node (lf 15906218155) (lf 47834460741651) (lf 13872528070710125068344) (lf 1335324)))) (node (node (node (node (lf 4764852231) (lf 14362001438) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 1744981) (lf 1925339)) (node (node (lf 5570207763) (lf 1876154) (lf 5570207763) (lf 5570207763)) (lf 101717107957911) (lf 990912328639266970) (lf 3490079)) (node (node (lf 120409073868939) (lf 138554572243056) (lf 120409073868939) (lf 120409073868939)) (lf 47834058006599) (lf 66528037642281) (lf 3473751)) (node (lf 1384489) (lf 14832738507) (lf 132506990739664) (lf 3408255))) (node (node (node (lf 5033287691) (lf 13825064995) (lf 5033287691) (lf 5033287691)) (lf 16174686383) (lf 52232775721043) (lf 16980484317)) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11511308765289750364200) (lf 6376087639) (lf 3359023)) (node (lf 10551960982613777399830) (lf 127007486173319) (lf 9150666052578913616040) (lf 3359079)) (node (lf 1400875) (lf 12322848423038629232654) (lf 16309313715) (lf 14630469648))) (node (node (node (lf 13691363466) (lf 100067235512366) (lf 13691363466) (lf 13691363466)) (lf 133602945163411) (lf 118761685926038) (lf 3195139)) (node (node (lf 47832447049751) (lf 133055269191766) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 1089997568963535010) (lf 3547567)) (node (lf 1417385) (lf 13490512009) (lf 1941613) (lf 3285391)) (node (lf 8633913990596238000266) (lf 12396716465226540220488) (lf 139104933028021) (lf 13825064984))) (node (node (node (lf 113259295359110) (lf 113261912113206) (lf 113259295359110) (lf 113259295359110)) (lf 16443187381) (lf 16711885001) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 16242221170) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515697) (lf 1612345298024710182) (lf 3408207)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 9298240007368016167116) (lf 3408249)) (node (lf 8707709976289488486540) (lf 63227757748243) (lf 136905641238713) (lf 13825064988))))) (node (node (node (node (node (lf 1138823) (lf 16107044892) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 44533509398543) (lf 126456051843126) (lf 44533509398543) (lf 44533509398543)) (lf 31339772796967) (lf 51133398212635) (lf 3490073)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 811075) (lf 1044962122311188646) (lf 3178833)) (node (lf 127005338443943) (lf 1053962173398221003) (lf 1974385) (lf 3187075))) (node (node (node (lf 11208351879) (lf 15704342558) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 7852499029) (lf 70926889361469)) (node (node (lf 5570256915) (lf 16644522104) (lf 5570256915) (lf 5570256915)) (lf 101167352135830) (lf 51133398229021) (lf 3260709)) (node (lf 33537051025421) (lf 56630151012359) (lf 136905372803303) (lf 3391835)) (node (lf 3825606697) (lf 15906611405) (lf 1990771) (lf 3277185))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 63225610018867) (lf 12617996333166656897094) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 128656685744206) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 6375989279) (lf 3522863)) (node (lf 352291) (lf 1646665) (lf 1630362445917470762) (lf 3539303)) (node (lf 102816082665643) (lf 114363102478534) (lf 66528306159701) (lf 16241278992))) (node (node (node (lf 43432789811215) (lf 119858445107246) (lf 43432789811215) (lf 43432789811215)) (lf 3825639475) (lf 48934106505241) (lf 3350935)) (node (node (lf 117657878806662) (lf 128657491050586) (lf 117657878806662) (lf 117657878806662)) (lf 12685107373) (lf 958565) (lf 3293509)) (node (lf 1876149) (lf 50033081294923) (lf 68726792478765) (lf 3482023)) (node (lf 3020251149) (lf 16174948559) (lf 9150688575524852891828) (lf 15435874328)))) (node (node (node (node (lf 1335435) (lf 286750) (lf 1335435) (lf 1335435)) (lf 11142112670088899641358) (lf 120410953375891) (lf 2072819)) (node (node (lf 44533509398537) (lf 136351656640566) (lf 44533509398537) (lf 44533509398537)) (lf 34638307680279) (lf 12765570287955624935450) (lf 3391773)) (node (node (lf 50029725442067) (lf 138553901154406) (lf 50029725442067) (lf 50029725442067)) (lf 1745097) (lf 1908841) (lf 3162451)) (node (lf 127005875364007) (lf 1053962173398212746) (lf 13577380161132188991536) (lf 3416479))) (node (node (node (lf 13356032135) (lf 16912449566) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 16443416787) (lf 14020102025498824900668)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 31339772813337) (lf 12839492372788973043788) (lf 3309863)) (node (lf 10478164980977407000588) (lf 118211393167559) (lf 136904835915945) (lf 3539291)) (node (lf 11879653543) (lf 44535523106831) (lf 1666395641519816754) (lf 245776))) (node (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 12617996332616565440534) (lf 210015311609918)) (node (node (lf 30238650343447) (lf 138552290541646) (lf 30238650343447) (lf 30238650343447)) (lf 103916399648939) (lf 1777873) (lf 3424567)) (node (lf 1400995) (lf 5973352521) (lf 15906726091) (lf 3342697)) (node (lf 102816082649227) (lf 113813011087502) (lf 68727597867093) (lf 245784))) (node (node (node (lf 25840603750407) (lf 128654538260526) (lf 25840603750407) (lf 25840603750407)) (lf 7852171285) (lf 12691900403601495457864) (lf 3547567)) (node (node (lf 48929945346069) (lf 138553095848026) (lf 48929945346069) (lf 48929945346069)) (lf 1135011022429913260) (lf 2007269) (lf 3342663)) (node (lf 56628003282983) (lf 50033081278475) (lf 132507057873101) (lf 3391859)) (node (lf 90673421238059478307651596) (lf 1728595) (lf 66528306077785) (lf 16643981336)))) (node (node (node (node (lf 4764803079) (lf 1523742) (lf 4764803079) (lf 4764803079)) (lf 97318524477583) (lf 1089988771796639890) (lf 1990891)) (node (node (lf 10035389090457605750792) (lf 14362820694) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11437260579666835849238) (lf 14832853195) (lf 3408159)) (node (node (lf 10404098780955983101962) (lf 138554169589866) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1876181) (lf 66527500755017) (lf 3359063)) (node (lf 8486322024707362447522) (lf 7315628109) (lf 132507057856689) (lf 3539325))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 16443482325) (lf 16980549869)) (node (node (lf 12013756563) (lf 16241279043) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 16980353237) (lf 3309867)) (node (lf 17044242358287) (lf 118210990497927) (lf 136904835670185) (lf 3162467)) (node (lf 15637815465) (lf 100948774286038799349235726) (lf 16443662515) (lf 1523728))) (node (node (node (lf 24740957921293) (lf 16644333688) (lf 24740957921293) (lf 24740957921293)) (lf 133602810945683) (lf 118211661586583) (lf 1729453183732744304)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 12550824107) (lf 106994141370980030466244642) (lf 3211577)) (node (lf 1384611) (lf 14027399367) (lf 15772442795) (lf 3457387)) (node (lf 6862972516324592599178) (lf 62127843434513) (lf 136905641320629) (lf 12214255640))) (node (node (node (lf 113811198697611) (lf 138550143057966) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 16711885015) (lf 3211535)) (node (node (lf 48929945329673) (lf 16107044965) (lf 48929945329673) (lf 48929945329673)) (lf 12685090993) (lf 1612345848116297798) (lf 3342667)) (node (lf 56628540203047) (lf 99740291179273090748661770) (lf 139104396091565) (lf 3539315)) (node (lf 12685025453) (lf 63228026200147) (lf 13872496542763149099064) (lf 11677319196)))) (node (node (node (node (lf 4764917767) (lf 14630469662) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 5973385299) (lf 1925307)) (node (node (lf 1812127763) (lf 15436562534) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 1810525) (lf 3522847)) (node (node (lf 102264984453258) (lf 136355683172466) (lf 102264984453258) (lf 102264984453258)) (lf 56630151028807) (lf 62129453998121) (lf 3490135)) (node (lf 3288670247) (lf 15906480331) (lf 132506990739632) (lf 3441023))) (node (node (node (lf 2885902347) (lf 13825761358) (lf 2885902347) (lf 2885902347)) (lf 16174686381) (lf 48934106587207) (lf 16980484285)) (node (node (lf 15944596496403) (lf 119860592590926) (lf 15944596496403) (lf 15944596496403)) (lf 12416639157) (lf 6376087631) (lf 3408175)) (node (lf 10551960982613777399822) (lf 127008023044231) (lf 1925227) (lf 3408231)) (node (lf 58827026571307) (lf 114912858300615) (lf 16309182643) (lf 1875984))) (node (node (node (lf 1171471) (lf 12483674158) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 118761685827734) (lf 3227907)) (node (node (lf 47832446984199) (lf 136353804124246) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 1089999767986790562) (lf 3178821)) (node (lf 1482921) (lf 14564335817) (lf 68727060930667) (lf 3375473)) (node (lf 8633913991695749628042) (lf 14027448525) (lf 136905641074869) (lf 14362001432))) (node (node (node (lf 113261375774858) (lf 117659958689846) (lf 113261375774858) (lf 113261375774858)) (lf 12685058197) (lf 1117012018962530504) (lf 3522833)) (node (node (lf 10330573011789929414664) (lf 16643981413) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12617973936) (lf 128108608643239) (lf 3440975)) (node (lf 88859811084653856798556166) (lf 113813212455051) (lf 9298240007368016167084) (lf 3424633)) (node (lf 1433647) (lf 63228026183699) (lf 136905641107641) (lf 14362001436))))) (node (node (node (node (node (lf 1204359) (lf 16241279004) (lf 1204359) (lf 1204359)) (lf 11142112670088899674150) (lf 133605092925651) (lf 1121530463204868280)) (node (node (lf 26939175837705) (lf 128655075131446) (lf 26939175837705) (lf 26939175837705)) (lf 34638441930791) (lf 50033349713947) (lf 3522841)) (node (node (lf 17044376608787) (lf 131956831289446) (lf 17044376608787) (lf 17044376608787)) (lf 696393) (lf 1044962122311188646) (lf 3211601)) (node (lf 100616656707719) (lf 981897982156300426) (lf 70926084153425) (lf 3219847))) (node (node (node (lf 13355835527) (lf 16107044894) (lf 13355835527) (lf 13355835527)) (lf 26941189365777) (lf 102762974726248130400632852) (lf 68727329366109)) (node (node (lf 5570453523) (lf 16912957564) (lf 5570453523) (lf 5570453523)) (lf 101167352037526) (lf 68725718605853) (lf 3309861)) (node (lf 51129237069837) (lf 56630687883271) (lf 132506789404873) (lf 3440987)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 64329148424243) (lf 3309953))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 12617996333166656897046) (lf 1056863)) (node (node (lf 17044108140563) (lf 131955220676686) (lf 17044108140563) (lf 17044108140563)) (lf 16711622837) (lf 14832836817) (lf 3277107)) (node (lf 417827) (lf 5436416071) (lf 1630362445917274154) (lf 3178857)) (node (lf 129204361732267) (lf 936862535504150670) (lf 66528306159669) (lf 16643981328))) (node (node (node (lf 43433863553039) (lf 11677769774) (lf 43433863553039) (lf 43433863553039)) (lf 4094074931) (lf 66526426882073) (lf 3449251)) (node (node (lf 117659959222418) (lf 131956025983066) (lf 117659959222418) (lf 117659959222418)) (lf 16980091067) (lf 1876195) (lf 3342661)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 68727060930637) (lf 3506545)) (node (lf 7315234859) (lf 16174948557) (lf 9298262528114529304756) (lf 15704342552)))) (node (node (node (node (lf 1335443) (lf 1335326) (lf 1335443) (lf 1335443)) (lf 11142112669538808283150) (lf 133605092909203) (lf 2072811)) (node (node (lf 10035244958226898321416) (lf 138550679928886) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3490077)) (node (node (lf 50029725442059) (lf 131957099724906) (lf 50029725442059) (lf 50029725442059)) (lf 1876169) (lf 66528037642343) (lf 3227987)) (node (lf 127005338427527) (lf 1679437) (lf 13577380161132188794928) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 11677319203) (lf 13745036271623) (lf 13745036271623)) (lf 62125695672337) (lf 14832836821) (lf 14020102025498824769596)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 14832853205) (lf 3424553)) (node (lf 10478164998020038606868) (lf 127007486189767) (lf 136905372803273) (lf 3293533)) (node (lf 12416524455) (lf 52232104534087) (lf 1666395641519685682) (lf 1335312))) (node (node (node (lf 13624369291) (lf 16241279011) (lf 13624369291) (lf 13624369291)) (lf 100617462112403) (lf 119311441748167) (lf 8658067577)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 12685107379) (lf 14765719760) (lf 3473719)) (node (lf 1466531) (lf 7047094345) (lf 15906726059) (lf 3359083)) (node (lf 129205167055019) (lf 1712209) (lf 68727597867061) (lf 286744))) (node (node (node (lf 43432789794823) (lf 131953073193006) (lf 43432789794823) (lf 43432789794823)) (lf 93091568025198314593337364) (lf 14564384981) (lf 3383707)) (node (node (lf 31337759301641) (lf 15435874405) (lf 31337759301641) (lf 31337759301641)) (lf 4228309039) (lf 1892455) (lf 3162443)) (node (lf 30239321546759) (lf 58829174300683) (lf 132507057873069) (lf 3424627)) (node (lf 11879686315) (lf 50033618231379) (lf 13872528070710125199448) (lf 16912449560)))) (node (node (node (node (lf 1543626759) (lf 548894) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 1089990970819895442) (lf 1990875)) (node (node (lf 10035389090457605734408) (lf 14631256154) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11437260579116744491030) (lf 14698569931) (lf 3440927)) (node (node (lf 10404368998033136959498) (lf 133057014022256) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 125358554317000) (lf 66527500754985) (lf 3408215)) (node (lf 8486285992611741450374) (lf 100344827939109294114947084) (lf 132507057660081) (lf 3359103))) (node (node (node (lf 1812062219) (lf 1523747) (lf 1812062219) (lf 1812062219)) (lf 11879702697) (lf 9003002018649834406036) (lf 16980549853)) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 16980353229) (lf 3326251)) (node (lf 10551816850382935736334) (lf 127008023109831) (lf 8855486620552901755048) (lf 3228003)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 134706483585203) (lf 13825064976))) (node (node (node (lf 42333143965709) (lf 16912449571) (lf 42333143965709) (lf 42333143965709)) (lf 102816619585683) (lf 118761685926086) (lf 3162371)) (node (node (lf 30238650327059) (lf 128657222615126) (lf 30238650327059) (lf 30238650327059)) (lf 12550758555) (lf 133606435250403) (lf 3277117)) (node (lf 1417379) (lf 14564270279) (lf 15772246187) (lf 3506539)) (node (lf 8633913991695816810658) (lf 62127843418129) (lf 134706483601589) (lf 1523736))) (node (node (node (lf 113811198697607) (lf 12483739702) (lf 113811198697607) (lf 113811198697607)) (lf 12685090997) (lf 136903762043081) (lf 3375377)) (node (node (lf 48932092846101) (lf 16108003440) (lf 48932092846101) (lf 48932092846101)) (lf 1548473) (lf 1612345848116297766) (lf 3457357)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 132507057627309) (lf 3252619)) (node (lf 15906250925) (lf 63228026216531) (lf 13872528070709319761976) (lf 12214255644)))) (node (node (node (node (lf 4765048839) (lf 827422) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 6241820755) (lf 1794235)) (node (node (lf 3422740499) (lf 15704997994) (lf 3422740499) (lf 3422740499)) (lf 100617327796375) (lf 68725718605909) (lf 3178789)) (node (node (lf 119857170497674) (lf 138554706460786) (lf 119857170497674) (lf 119857170497674)) (lf 47833655336967) (lf 108807456308923179341512744) (lf 3539287)) (node (lf 3825541159) (lf 14832771277) (lf 132506990543024) (lf 3473791))) (node (node (node (lf 5033385995) (lf 14362001443) (lf 5033385995) (lf 5033385995)) (lf 16174686377) (lf 48934106587159) (lf 139104664527069)) (node (node (lf 29139004497941) (lf 13825253454) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297269) (lf 6376087583) (lf 3440943)) (node (lf 10551960982613777367054) (lf 963883583378350214) (lf 59930565173323) (lf 3424615)) (node (lf 58827026554891) (lf 114912858300559) (lf 1099011914909499570) (lf 15435874320))) (node (node (node (lf 17043571204103) (lf 11677491246) (lf 17043571204103) (lf 17043571204103)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3260675)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 68723570745373) (lf 827491) (lf 3195205)) (node (lf 1876137) (lf 15638077641) (lf 62129722712141) (lf 3408241)) (node (lf 1417261) (lf 132505178595533) (lf 139104664330421) (lf 14630469656))) (node (node (node (lf 113261375774854) (lf 119858981978166) (lf 113261375774854) (lf 113261375774854)) (lf 16443220149) (lf 1794139) (lf 3424531)) (node (node (lf 10330573028832560988180) (lf 16644874360) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 581699) (lf 128108608413863) (lf 3457359)) (node (lf 88859811120682653817520134) (lf 129207314800843) (lf 8855504637150434525356) (lf 3449251)) (node (lf 26941189349415) (lf 102157552558725185994768402) (lf 136904835801273) (lf 1875996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248e17f830509e9 0x24960a1814909ed 0xf22493c35d062d 0xd541e44929879e) (w 0xc6427a492b879a 0x24be031820a925b 0x1a4a498c7990e75 0x1dfc35f49338f32)) (q (w 0x24de0248078926b 0x1d042f886690f01 0x1cfc3bf86969273 0x24f63bf877c9277) (w 0x24fe3be877f0ec1 0x1a742f9866d0f05 0x1aee3cc86ba9283 0x19324a1c50f0bdd))) (q (q (w 0x1e5a4a2c66f0f2e 0x24c43bc49478f32 0x143c4a184f51293 0x253633487409297) (w 0x25463c0894f89f6 0x19344a3c9470ef1 0x13da4aac94312a7 0xaac15249399272)) (q (w 0x25660d8853a92af 0x249a4adc0230795 0x257e1e5895d8732 0x1e5c4b0c7990eb9) (w 0x258e32685910f2f 0x19ea34ec66d0d39 0x1e84326467b8e66 0x259e34d866b12cb)))) (q (q (q (w 0x25a636087650d31 0xf2a4b5c3190799 0x257c1e6496d8632 0x241c0c4888892bf) (w 0x233c19b88e292df 0xd6427f853892e3 0x25d61be83c492e7 0x16722f4c27b0bd1)) (q (w 0x16324bbc5a10742 0x1172115c22b0a36 0x1cea4bcc35506ba 0x25ee2c5873b92c2) (w 0x193c2ae850f09f2 0x17dc49f858c92fb 0x25fe327855d0a1e 0x166a4c0c27104b9))) (q (q (w 0x14942ce49838ad6 0x261e1f2859a930b 0x140a4aec42912b9 0x19bc3c44989831a) (w 0x26363b286fe9317 0x1b324c7c7330e01 0x262c34946678cce 0x264625d881c8d27)) (q (w 0x42391c7990e45 0x1c8c3c448439086 0x265642c80109327 0x1b9a41cc8390021) (w 0x265e35483090cca 0xf124ccc3e1062d 0x12c44cc499b866e 0x1e763ce864c9333))))) (q (q (q (q (w 0x267625b84b5062d 0x1b024cfc18d0435 0xf7418b49a18cd2 0x206426188ba9347) (w 0x1314260881a934b 0x250409b49a5934a 0xa5433586d09283 0x1dfc38c49a78d36)) (q (w 0x112c4d4c6970e33 0x1c563cc87149357 0x17cc22589ad8ef2 0x26c63338696935f) (w 0x26ce2c8866d0ed1 0x1e7a41ac8350021 0x193436089b58eca 0x1b124dcc20d136f))) (q (q (w 0x1c6437e466d8cda 0x26f60c682a89377 0x1a6a4dfc78d0f15 0x8cc0b349c18cd6) (w 0x240c42c88751387 0x271e4d58138938b 0x1a6c106866b0d85 0x271411b88749393)) (q (w 0x234c4208166938b 0x272e36e83089083 0x2166481885902cd 0x19960a986650d51) (w 0x270a354c5d10c09 0x103422d49c3846e 0x52c0a782a8939b 0x27460e7821a939f)))) (q (q (q (w 0x1be24e9c23b05f9 0x1e6437c49d59316 0x27661f4899c93af 0x1c5c4edc78d0e49) (w 0x277e327882c93bb 0x4da4f0c3370795 0x23044ce49e38d3a 0x246a4f2c3e507d2)) (q (w 0x20624f3c8750476 0x263434c49e98772 0x23524f6c3b913d7 0x20724f7c8d90a4a) (w 0x1c6a4f8c82907ee 0x27ce22584f9129a 0x27a2366c9350d99 0x19ac34c8701027e))) (q (q (w 0x19ae36086c30cd2 0xf2c1e2804b00f1 0x208426188d28d83 0x24d613982a28e03) (w 0x20524f4c9ab027d 0x20424fac85d05e6 0x206a4fbc861098a 0x12fc46749919322)) (q (w 0x88a4c8c9910986 0xfdc47149f9831a 0x18644f849fb9212 0x7cc10d49f18c3e) (w 0x27f61f282350b3e 0x27fe41584bf11d5 0x232a500c50f09f1 0x2372501c82b098a)))))) (q (q (q (q (q (w 0x1642502c82b0986 0x20c40084a078e76 0x273e4e780109063 0x209241ec83d0021) (w 0x282e4148a0989a6 0x283603a81cd043d 0xbcc1068969027d 0x284611a8976941f)) (q (w 0xdec0e385710ab1 0x284e2bb859a8ae3 0x14e20cbc14b032d 0x28562cf859d06be) (w 0x285e13a85b504c1 0x28660c082370441 0x1a6c3d0c7330f41 0x286e4b3813e8d37))) (q (q (w 0x287627484ed0c05 0x287e1ae83610b41 0x160a3b1c6690ec5 0x1d3a510c4eb0742) (w 0x28963bc8a238f32 0x289e2c5893f0bed 0x28a60ad81610595 0xe2a3b7c77f0edd)) (q (w 0xf2c515c3cd0732 0x1d3e4b0874e945b 0x6523ccc7990ed5 0x5d44714195835e) (w 0x1e643ae4a2f90fe 0x262e4c5876a9463 0x151a519c7790bed 0x16023a7c58f0e9e)))) (q (q (q (w 0x26fc3bd4a3589d6 0x17c451cc62b146f 0x28f63c286569477 0x28fe0a980030d3e) (w 0x20aa520c1bd037e 0x1e343b64a438b86 0x16b43cc8778948b 0x2926112859e948f)) (q (w 0x1db63b6878d0e79 0x20b2525c2db0c59 0xd8c2a14a439486 0x196432b8002949b) (w 0x19661aa83428caf 0xf2a527c9bf0ebd 0x170c2d74a518056 0xf3432c83c894a7))) (q (q (w 0x29560f781da8cb3 0x8fc52bc2ed05f9 0x296e0ad815d14b3 0xc5a52ec2b50f99) (w 0x170c3174a5f87c6 0x298e0ba84fa94c3 0x136e0a884e709b5 0xf32334c6690d9d)) (q (w 0x143c2fb4a6586fe 0x1be64b086f894cf 0x17924b0c2b50fb9 0x1d943aa4a698862) (w 0x7c40fa821e8eab 0x29b60d6821e94d7 0x1d42334c6690e81 0xbec2d047518f1a))))) (q (q (q (q (w 0x29c616082fc94df 0x15fa539c3e30795 0x5a42824a758b2e 0x1c363c2870c94ef) (w 0x2332377c7850ddd 0x12bc4cc4a798b86 0x29ee1f284ce9333 0x6e61ad83590371)) (q (w 0x18c21adc64714cd 0x11bc18b4a678aba 0x29f622f845b065a 0x117c22d83570681) (w 0x11cc196845c94ff 0x133c1de845c9503 0x29f418b84290856 0x15742c74a839502))) (q (q (w 0x1cfe3bf873e950b 0x2a1e0cb81af0549 0xc5a544c3370799 0x10bc18b4a8b8962) (w 0x2a3e26984fa951b 0xf2a548c32d0789 0x257422e4a9387c2 0x167c0da853892bb)) (q (w 0x12641c54a958b36 0x11cc18b4499809e 0xce422f4a9788de 0xa5436682069533) (w 0x2a6e1f2859e8d9b 0xaa254ec47b062d 0x1dac2d54a9f8486 0x13da337c4d30cde)))) (q (q (q (w 0xc5a3b5c35b1292 0x9ec2f34aa18856 0x2a2a551c6010c12 0x119c2f94aa5895e) (w 0x13e43348294954f 0x18140db85369553 0x1cec27c4aab8c02 0x151a556c6470b22)) (q (w 0xf844d14aaf8eaa 0x2ac61f283c49347 0xaa2362c9b30d89 0x1f4400849b3950e) (w 0xc51e86dc8fa3 0x28f601786dd8612 0x40406080bd0066 0x5540084a8781fe))) (q (q (w 0x2ace1f4831682ab 0x2ad630084ed1545 0xd0a4cbc99702a5 0x139c26c41b98372) (w 0x2ade1ab833e89b3 0xf1255cc04f0799 0x6dc3024abb86fe 0x18c3d94abd8c02)) (q (w 0x4ea560c85b157f 0x270a561c4c3019e 0x93c1524ac5857a 0x1a524e1c9c3158a) (w 0x251c2f94ac58f1a 0x2b1e2e189478c9a 0x1224564c9db0f35 0xae40804acb8c9a))))))) (q (q (q (q (q (q (w 0xdb436e4acd8062 0x11d422d4acf86ca 0x26c64d8813e95a3 0xe942c04ad38526) (w 0x2b561fb887c8b03 0x150a56bc23f0b39 0x14942d04ad98aba 0x1c96562872495b7)) (q (w 0xfbe1fc83ef0db9 0x2aca54ec4791539 0x42c2464ab387ce 0x160256ec36b158b) (w 0x2b7e2d0859b03ee 0x2b8630d8615082d 0x88a571c33708bd 0x943604a6d94da))) (q (q (w 0x11c1e44ae58796 0x1a6c09e4ae7809e 0x26a409f469b8c9a 0x26ac09d4ae9888e) (w 0x2bae4b3813a9357 0xa92576c1ad032d 0x17450d4aef81ca 0x19343d0871c95e3)) (q (w 0x2bce3cd864c8f43 0x19343c5878d0f35 0xc223cdc62b0f17 0x119c3e946e78dce) (w 0x2bde178885a95eb 0x1d0632689b50e81 0x18024bdc97b09e9 0x1ccc38e49b58b26)))) (q (q (q (w 0x250c49f858a8e3b 0x1b4e36d86d295f3 0x2bee32682930f46 0x162a57ec0d5056a) (w 0xac22d4aff879e 0x9c1e24b0188ae 0xaac2f84b038792 0xce401183cc960b)) (q (w 0x1e7c3264b079532 0x2c0a585c7651613 0x1dfc3934b0d87ca 0x8fc17e477d8efa) (w 0x2c041a08456961f 0x2c4e23084569623 0x2c561e28b030685 0x2aaa58bc2c50c11))) (q (q (w 0x11d42674b1988ea 0x2c7623084ce9637 0xa8c1528029032d 0xbc412c885a963f) (w 0x36c09d4b2193ea 0xe941d084ce9647 0x2c9e4da84ce964b 0x11123cbc7970c99)) (q (w 0x143c27a4b2995ea 0x2cb638c84469657 0x14b428181af0c11 0x1b863708308965f) (w 0x162c598ca4f0c55 0x140c016833e9667 0xcec2854b358a02 0x14044ac850a8677))))) (q (q (q (q (w 0x2cde286858a92b3 0xa9a59cc5250c01 0x6c429b4b3b8586 0x1b963728308967b) (w 0x13d427d81a30a45 0x2cfe23a8b108347 0x21ba395c7330e55 0x20425a0c86b12aa)) (q (w 0x11bc5884b219642 0x21ac595886e9687 0x2bde57b8810968b 0x1bfa5a3c2db05f9) (w 0x2b242454b0b9616 0xc841d94ac98c9a 0x2d2e19b84569693 0x13da5a6c5250b35))) (q (q (w 0x19450d4b4f82d2 0x2d4e032813c96a3 0x117437f83190771 0x286c3cf80c50eca) (w 0x4f237fc0650c9a 0x1ec23cfc06513da 0xb0c30249ed80ca 0x13660a884d896ab)) (q (w 0x64a130c14f04c1 0x13b42f041938296 0x179627685e48bc3 0x13722f3c4ed0bcd) (w 0x53c12f44dd82a2 0x7560a681d484bf 0x76a0ebc14d03ad 0x5340ec41db829a)))) (q (q (q (w 0x6660a5819883b3 0x178a4b9c4e912e5 0x53c12e45e389da 0x17a627685e884bb) (w 0x15fa0eec14d03b9 0x13a429b457f89d6 0x14ee274853a8a6f 0x15ea2c1c4eb0b05)) (q (w 0x13ac2be457b89d6 0x14e627485388afb 0x285a4c0c14f1301 0x52c0ca4a17829e) (w 0x29a62768a68832b 0x250a52ac14d14a9 0x138428f49438ca6 0xdde18083768a3f))) (q (q (w 0xdca1bac30106e9 0x5140e143738602 0x148627085208387 0x92a291c4e10a45) (w 0x51c124424b828e 0x5ee0a1817a8493 0xffa201c3030805 0xc0c20043ff8606)) (q (w 0x7060a281c08803 0x5f20bfc14302fd 0xbfc195417d8286 0xca617f83288657) (w 0x29d226ac14909a9 0x194c1154a7589d6 0x252e329894a8457 0x2c8a4b0c96111b9)))))) (q (q (q (q (q (w 0x3c4e14b2385e2 0x29060a28a409387 0x2b3a569c2f115a5 0xc0c1f74acf8602) (w 0x1e7e262879e87df 0xa330c6610005 0x196c00146638cc6 0x197632e80028cb7)) (q (w 0x82001c65f0005 0x19c4010465f8ce6 0x2a633f80a88043 0x54a338c69f02a5) (w 0x1a8c0a946738d42 0x1a7e35281528cff 0x6aa0a9c6a702a5 0x1ae40f641ab8d5e))) (q (q (w 0x9be365826e83db 0xc22350c6df0611 0x1bdc1cb43098dc6 0x109e3898426872f) (w 0x1952326c7a30c99 0x1e9c32a46a38f4a 0x1a363c6868c8cab 0x197a341c77f0d05)) (q (w 0x1dfc054465f8efe 0x6ae3bf81aa8153 0xe5a33cc7650cf1 0x1ccc34243978eca) (w 0x1a3e399868e8d0b 0x1a1a33ec6db0cf9 0x1b6c34846878db6 0x7b636d81ec8d23)))) (q (q (q (w 0x1cd2137c6db04dd 0x1e1435846a58f0a 0x196e3c3865a8d4f 0x1a82339c7870ce5) (w 0x1ddc39b46a18f0e 0x1ac63bb870e8d5f 0x19fa32ec7770cb9 0x1ddc370467f8eee)) (q (w 0xe3ad80028d73 0xc2234fc75b0d3d 0x1cc437543098eb6 0x1b6e39886f28d97) (w 0x1cba36fc7310e15 0x1cc433046e18e62 0x1b8e39886e48cc3 0x198a35bc6d90d6d))) (q (q (w 0x52c00846638db2 0x5660ac80108297 0x420a8c1510021 0x53c008414d829a) (w 0x55e0ab8010829f 0x4236cc80f0021 0x214400846e5908e 0x1bce42680108dd7)) (q (w 0x4237bc7f30021 0x2124008470b90aa 0x463d780108e1f 0x59a004c00902cd) (w 0x3c0b3400d801a 0x137c18284d4801f 0x135627384dc82cf 0x29d226ec1b112e5))))) (q (q (q (q (w 0x130c59147138742 0x1cc6140800e8e5f 0xf12399c39b099d 0x4d41dd47358632) (w 0x1c644c6848f089a 0x2bcc3ce8b0913b6 0x21841b58b488e6f 0x1d964ed86fa8eb7)) (q (w 0x1d6e1e783e50eb5 0x7dc0ad85390b41 0x1dfe54a8777946a 0x21723c2c29b1301) (w 0x240a747878c32 0x276c579478d801a 0x1e961b58aca8f47 0x265a3d3c3a50b3d))) (q (q (w 0x145c4cb47af869a 0x2cc4d947f38a2a 0x1e5c2c7480f800e 0x2126392813c908f) (w 0x111a426c6610d91 0x2c52428c5f3135a 0x42c397485586f2 0x26b62b98a9492e7)) (q (w 0xeec53ac9eb0279 0x1fd4032810b1597 0x12c1c54b238f62 0x2d5e1e583c51693) (w 0x166c2d081f71469 0x2d6e4c9848c96b3 0x2ce25aec31912b1 0x101c5a54b5f8ba6)))) (q (q (q (w 0x1e5e3cb858a96c3 0x27b61e789ed076d 0x104a5b1c4a715b9 0x2c2c1db4b658166) (w 0x2d9e527862c9617 0x266c4304b698b1e 0x20c25b5c36306d6 0x2db6006800f0012)) (q (w 0x2dbe28681690a11 0x1941ea8a75076d 0x2dc60858ac294eb 0x2b7a5b9c7d30fea) (w 0x119c5964b758a4a 0x15744234b2d8d2e 0x2dde0d682a2908f 0x117a5bcc40f08bd))) (q (q (w 0xa342d74b7b867a 0x262c3154b7d889a 0x170c269855d0b56 0x18419283b896ff) (w 0x2b3e1fe8ace9703 0x2e0e25e848b091a 0xfdc3ad87650911 0xf94430836b097a)) (q (w 0x2e1618c83b28eb7 0x18ac5c3c9bf0e79 0x2e26269855d168a 0x122a5c5c0cd15d5) (w 0x27742234b8d9326 0x119c0678b8f8916 0x27541d94b9187ee 0x27562ae836b0c56)))))))) (q (q (q (q (q (q (q (w 0x2db2428c0d510a1 0x2e4e43482c70592 0x42c56187250915 0x21725cac8110fa6) (w 0x2e664368b978c3a 0x2d744ea4b9b8aba 0x170c434886d09aa 0x2756437887110e6)) (q (w 0x2e225aecb7f1731 0x2dfe435886f0b86 0x218c22b83191732 0x21bc4358b5d07ee) (w 0x1e2438a8b2896bb 0x15744ac862b0632 0x217430e886d09aa 0x21cc2e1886907ee))) (q (q (w 0x2ca6437878710e2 0x27545c4c3d50f61 0x21bc3c389f50c3a 0x2e6e5cd862a93ab) (w 0x2d2c43089d51289 0x1e245ae8b2910c6 0x21cc2e1886f1736 0x275624e878710e2)) (q (w 0x2042594c2b50be1 0x10bc4ea8b5d897e 0x21d425788650856 0x27564348317096a) (w 0x1dbc2ad878f0c55 0x134c3ad85ab152a 0xfdc42e861d10da 0x21c443985c310d2)))) (q (q (q (w 0x14e23adc86b0f0e 0x2a545ac858102b6 0x218c58883e5172e 0x10ac217849d0eb6) (w 0x12d443a84af10ca 0x1d6e4ea8869062e 0x12242d5853f0c55 0x1c8c3cc8b9d937e)) (q (w 0x2e7e2e187790ef6 0x14345cf8af50bdd 0x187443684cb16b2 0x127443183f710ba) (w 0x21cc2e184af10ca 0x12d443a878710e2 0x27564ea8869062e 0x19457ac98d0775))) (q (q (w 0x20445b187b10e52 0x217430e886d06d6 0x2d2c22b88610632 0x10ac217875b13aa) (w 0x21d425788650fea 0x2d744348317096a 0x21a418b84af10ca 0x27561618af68eb7)) (q (w 0xfdc3fa849d172a 0x21c4257886510c6 0x10d43ad86050f0e 0x2e7e4348317085e) (w 0x2e862c586f90765 0x21b42ae836b1712 0x2d2c430885d0c3a 0x1434434886f1556))))) (q (q (q (q (w 0x2e2622b83190c02 0x2e4c17d856f0b3d 0x1cfc4ea879c9747 0x2e5c43684d309ea) (w 0xc645c48b3910d6 0x21d42158b9f08ae 0x21c42578865096a 0x180428686050f0e)) (q (w 0xc5c21784350eb6 0xb64310475b90d2 0x21945ae875a93ab 0x1d6e4348317095e) (w 0x4e25c4c10b1721 0x2e962238b9f9352 0x2e9e22d80c515d5 0xbf25d4c51b132d))) (q (q (w 0x2dcc4084bab8556 0x2ebe062845c975b 0x2cb25d8cb3510d5 0x20441fb8b73019e) (w 0x940a54b2d8fa6 0x214615a885096e7 0x2ece26885c10b55 0x1fd440884a71711)) (q (w 0x42c5d24b898fa6 0x20443d880cf00ca 0x19434d4ba58fea 0x1fd4408810b0d37) (w 0x150c3aa871a976b 0xdac19084d3088a 0x289456c4bb787ee 0x28962e184d31286)))) (q (q (q (w 0x271a5dcc4051621 0x25b24e3c32100ca 0x21aa4b6c44b00ba 0x263c4f64bbb89a6) (w 0x2d744324bbd92ca 0x1f4c2338ba496bb 0x2efe309885c974b 0xfdc5d24bc190ea)) (q (w 0x2e661b58b98974b 0x4e434c898d076a 0x1fd440880650216 0x116c18c80c50f62) (w 0x21845d2886308ae 0x2e243098874876b 0x2dfa596cb2d13ea 0x184c4368875094e))) (q (q (w 0x42c5d389f50c3a 0xc645a587f51022 0x29ec596886308ae 0xed626783cf076a) (w 0xdac5b1876513d9 0x1874309886d10ea 0x204437f89ed93ea 0x133c1e787b10fea)) (q (w 0x1d6c4398b2d10c6 0x1bfe430878710e2 0x170c2538b8d1735 0xcdc5dd8b4496ff) (w 0x1cfc062845d0632 0x21b44fa879d15d6 0x2dfc43a860f0c26 0x21bc3fa88110216)))))) (q (q (q (q (q (w 0x2cb443186ff14f6 0x21c443983b507da 0x21721dac75b0f0e 0x2d1643286ff8c3e) (w 0x159c4cb43b5876a 0x187c43245698ad2 0x218c5968b4496ff 0x21a418b83b508de)) (q (w 0x2d743c3887110e6 0x1c9409c43b58dfe 0x129c5ca4b2d96c6 0x33c50d4b898fea) (w 0x2e961f584ce9737 0x27b63fa89ed1021 0x116a5d3c5251669 0x27b44304bbb87da))) (q (q (w 0xdac5de881093db 0x27b44308b9710da 0x21a418b8479099e 0x2cca4f6c3b50eb6) (w 0x1814253850d0b82 0x2ef616187f50c12 0x184c43688750aba 0xf3c4fa8af70c3a)) (q (w 0x216c0858b8a9787 0x2ef43e987f51022 0x217430e886d0aba 0x11e44378bc3079e) (w 0x133c4f68a7b1782 0x21a418b84790eb6 0x18221dacb45076a 0x1bfc5ae475b8586)))) (q (q (q (w 0x129c24543b5876a 0x2e440749ed8216 0x2d1618c845e901f 0x2db25c5c02708bd) (w 0x15743154b6d90d2 0xc641f68456977b 0x2cc20b4bc18912 0x14025e1c45d08ae)) (q (w 0xd542cd4bc589aa 0x5c3314bc786b2 0x1c441dc83b30076 0x111422580a10806) (w 0x2dee0708b7a8807 0x2ef25e4c6650e99 0x3142234bcb8b86 0x142c1ac8502979b))) (q (q (w 0x2f4619e845c979f 0xc5a5e9c27304bd 0xd844c14bd5866a 0xd845ac498386ba) (w 0x2f66190844497af 0x2f0a5edc61d10d9 0x2f0a5eec30d06aa 0x2d625efc30d0666)) (q (w 0x2eea5f0c30b0a4e 0xfb42d74be3818a 0x1bfc5da886497cb 0x90c5f24bb58f62) (w 0x2f9e12c82a297cb 0xbf25f4c9eb076d 0xb40c94beb8586 0x9825f6c5030a02))))) (q (q (q (q (w 0x2fbe15482a704e2 0xc5a5f8c52f062d 0x14025f9c47708e2 0x3845e84bf58a56) (w 0x14041ab8b3497a3 0x2fe613a85e697ef 0x2ce45fdc4351545 0xe7c4934bfd8a4a)) (q (w 0x14bc5514927885e 0x15b42cd4bff861a 0x300e2f386049803 0x301604a80f1027d) (w 0x301e2ed82bf0c05 0x38a604c6610d59 0xd7c5514c0b8052 0x1a9c0e04c0d861a))) (q (q (w 0x143455146a78ce2 0x1e743b785aa981f 0x37c12b82a89823 0x305628684f89827) (w 0x179a60bc2bf0c09 0x4145754c1984fe 0xc3418883b49837 0xe641cd8b1a983b)) (q (w 0x14dc0ae85e6983f 0xc845e188629843 0xfd45674c238632 0x2f661fb8bd8959f) (w 0x2f62600cab31801 0xf3c2cf47a18f42 0x305e2ea8c16984b 0x4ea597cb2f17d9)))) (q (q (q (w 0xb9417e4c27819a 0x30ae12c8b1e9853 0x38a616c2fb0b45 0xd8c39a4c2f800a) (w 0x30ce1b183c49863 0x1c8c2228c310911 0x6d429b4c358e2a 0x30e62b68316986f)) (q (w 0x2c5261dc3370a01 0x13d261ec3c506ae 0xc644358c3f89a6 0x1812620c3c51336) (w 0x2e4c5b68c438bba 0x256c22e4c45847a 0x1764555495b8672 0x10b418b4c47861a))) (q (q (w 0x14c429281969893 0x113402e896a9897 0x172c12285ac92d7 0xc341968bc2989b) (w 0x314606f8ae2989f 0x1ba2629c3ed08bd 0x5c427b4c558d42 0xa142f841718a2e)) (q (w 0x315e06d813e8a2f 0xf2261ac3f71869 0x940c94c5986c6 0x2a361cd8a8c98b7) (w 0xf125b5c3cf16d5 0x37c22d4c5d86b2 0xe742cd4c5f881e 0x318e22783c498c3))))))) (q (q (q (q (q (q (w 0x297a632c37b0789 0xa6c2df4a5f87be 0xf8c2978b5898cf 0xf8c5484c69862e) (w 0x31ae0d985a09523 0xcdc4cd8b490795 0x31b61968b569693 0x2d623bbc39d0eed)) (q (w 0x1ddc54a4c6198c2 0x31be1b183cc8eef 0x112a550c39b1541 0x254c2fb4c718632) (w 0x31ce363824892a7 0x126a63ac50d16b1 0x13d263bc45f0786 0x10a420b4c79869e))) (q (q (w 0x11740598b4a98f7 0x2bc5714c7d866e 0x183c1c54c7f816e 0x14041b089589903) (w 0x1dce38e87729907 0x64a5fac32f17e9 0xfdc2234c85835a 0x32261fb8444990f)) (q (w 0x115a645c5c31681 0x17c2646c32d081e 0xfdc574477d8efa 0x1e1c4384ae9819e) (w 0x170c1fb8850991f 0x12244ee844c90a3 0x324630c887093bb 0x25641e2837b09a9)))) (q (q (q (w 0x2a546454c938616 0x268c23a833710e6 0x21a45da8861183a 0xcdc6494c8b88c2) (w 0x218460e89a31682 0x2d064398869176a 0x1ddc26a8ae50a15 0x1e6a649c3c506f6)) (q (w 0x2d046498c8b0ab6 0x11cc54b88730b86 0x218460e89a308ea 0x129c2d28869176a) (w 0x11843fa887510ca 0x218c1fb8b949683 0x21942538b41172b 0x21ca5a0c7f510ea))) (q (q (w 0x21b45e58c41181e 0x217439f89bf0c3a 0x129c437879d15e6 0x16943fa887510ca) (w 0x2d0426784b90736 0x21844348c1d1346 0x1d046204c0f976a 0x166c2868b9710da)) (q (w 0x12e41cd8b25181e 0x30744d18b41099e 0x2e545da886110d2 0x21d43fa8865094e) (w 0x1d065df8c8f0dfe 0x2d5a5a0c2430545 0x260e18583571306 0x18125dac63f0c01))))) (q (q (q (q (w 0x1a745d64c0f8bb6 0x11d44318bd90e3e 0x1e1c438886b08c2 0x21bc32788730a4a) (w 0x2c8a5d6c7410ca2 0x311461188111732 0x2184432859f175a 0x14943c3886b0a62)) (q (w 0x1944437864f10e6 0x2cfc5ca4b238e82 0x127418b87f50856 0x2c8c5d684cf164a) (w 0x1494297878710e2 0x21bc430886510d2 0x1d0432788730ca2 0x13545db8bb09647))) (q (q (w 0x3004431887110da 0x2a7423a84790baa 0x1824301846108f6 0x8f411f8b9316da) (w 0x2c8c2cd85a10ab6 0x21bc430886510d2 0x1d0432788730ca2 0x276c5c14b2390ea)) (q (w 0x1e7c34a8325063a 0x1fd4253810b16a6 0xc7641788671022 0x2184432852510d6) (w 0x21a4559841b079e 0x21c43d8864f10e6 0x19444378b230f0e 0x2cba3cfc74110ea)))) (q (q (q (w 0xc742b7886b09aa 0x2e4c1618c450b3a 0x194443786090592 0x193c43984790836) (w 0x1ec43cf88710e82 0x2c8c1e78ab30f0e 0x21a443a865110de 0xc763a0886110ca)) (q (w 0xc723cfc0cd15a5 0x21245b1431d977e 0x2c8e36982949093 0x11d443183f71711) (w 0x193c439878710e2 0x2d3461e4b2f8e82 0x2cbc4324b83874a 0x156457389d4965f))) (q (q (w 0x2c0c1e4893700f2 0x2db4302839b04ea 0x311411e82fb0972 0x4ea4eac59f05f2) (w 0xc6406684f51276 0x21b45ab885b09a6 0x10d43028ba30586 0x21c44ea8b250972)) (q (w 0x14c4435878709b6 0x193c439850d0a4a 0x204408587d314f6 0xf9459787f510ca) (w 0x21d418e865110de 0xbec304485b8e82 0x193c439885b0b42 0x194443783e5165e)))))) (q (q (q (q (q (w 0x2efc3a0831d10ea 0x1d062928500863b 0x2a8a42dc3dd1539 0x1bfc18e49d58c2e) (w 0x1bfe1648608863b 0xbf2597c4b314f5 0x18744fa4b89844a 0x2e5621885e69727)) (q (w 0x179c3014b998c06 0x2da63248b689747 0x17da5d6c2df132d 0x2ec6324851b0572) (w 0xa8a5dfc2dd0c5d 0x2cc0a54bd9859e 0x119c3ea4c238052 0x10a44af4c41911a))) (q (q (w 0x311654c833908ba 0x322e08881130cc1 0x220c007800d1069 0x324e2e185aa991f) (w 0x321601282151909 0x1f52647c009191d 0x165c10f4c95819e 0x325e11a821e8b2f)) (q (w 0x104a64cc0750799 0x66411144138852 0x10bc5454c9b94da 0x88452a82229517) (w 0x32760ed821a94ab 0x2a724f4c0cf13d1 0x140a600c4791802 0x153c2cf4c9f830a)))) (q (q (q (w 0x2d962148b649943 0x323a519c7151465 0x252427c4c8f9106 0x6c40cc49498bee) (w 0x32960c2821a9947 0x329e17282e3191d 0x17403b83b710f5 0xe9454a4ca98c96)) (q (w 0x32b629285089957 0x32be08584bf0279 0x832658c0790791 0x1cfc27b4cb382d2) (w 0x2f5e5eb8776996b 0x2aaa5fdcbfb0c01 0x162a610caa31842 0x1db42d54cb79462))) (q (q (w 0x181e2e086068edb 0x97a65cc66d1965 0x156c2c74cbb84ea 0x115c611845c997b) (w 0x142c30d84d4997f 0xa5433484fa9983 0x56c11a8a148cd3 0x33162cc821e9987)) (q (w 0x163427b81ff0a89 0x191c3b1894d0eaa 0x1b16362820c998f 0x53a664cc7b08b9) (w 0x25741e54ccb8162 0x33362928ca292bb 0xa9a667c3890935 0x52c1114cd1831a))))) (q (q (q (q (w 0x14464d4cd3829a 0x33561e583c9066e 0x140428581b10325 0x2a64214845c99af) (w 0x192c3664cd98672 0x336e19b850a8d9b 0xa9266bc33719ad 0x65c0ae81af04c2)) (q (w 0x5b451f4cdd97de 0x134c2d54cdf82ee 0x338e11687b499c3 0x1632672c32d1841) (w 0x181428685c116ce 0x287447f4b678c12 0x185426d855899cf 0xbfc62a832899d3))) (q (q (w 0x33ae30f87d698ab 0x33b643f861f10ed 0x81a677ca450b5d 0x30ec47842078cda) (w 0x2272678c4e709d2 0x25745714cf38c3e 0x257a4aec3371512 0xf2267ac429089e)) (q (w 0x8f46144cf786fa 0x33ee19b850899f3 0x117267ec1751139 0x181267fc36106b2) (w 0x190c60c4d0185ee 0x33740128bee8c87 0x94013850a9a07 0x142c20784d49a0b)))) (q (q (q (w 0x31b2683c33715c6 0x163a684c30b12f2 0x28dc3164d0b879e 0x343626a850a946f) (w 0xf2a539c33114e5 0xf8e1f18b5906b2 0xe2a687c5250a05 0x1c1c1ed4d118aa6)) (q (w 0x183c26a4d138d42 0x345e197899c9a2b 0x30e268cc6191a19 0x5a454f4c39943e) (w 0x346e1cd838a953f 0x3268ec3590685 0x15743164d1f83f6 0x196c355817e9a43))) (q (q (w 0xd5e1ab834282ff 0x348e0298055147d 0x349608680bd025d 0x166a693c4d30b59) (w 0x142c29b4d298a5e 0x19c03887ac9a57 0x206403187b69a5b 0x27dc18e4d2f9a5a)) (q (w 0x34ce23a89a49a63 0xee269ac0cd1435 0xf542c84d378642 0x26de4db820e9a73) (w 0x34ee17982ef1025 0x26e269ec0711435 0x36c2234d3f82ea 0x2b4e06d8ad29a83))))))))) (q (q (q (q (q (q (q (q (w 0x231c48383210775 0x70433086b49a87 0x3400486ea9a8b 0x8cc00446eb91f6) (w 0x8cc3c64d47846e 0x2441c4d49846e 0x22226a5c89b001a 0x35361e783d50b3e)) (q (w 0x12343b2c765076d 0x52c10d4d4f8c96 0x35460068009029a 0x87c10d804716e5) (w 0x354e178887696e7 0x2bda6aac00f1a95 0x186412f4af79a76 0x354c40a4d5785b2))) (q (q (w 0x35460078d509aa7 0x2084004800d0db1 0x1be637c83b69ab3 0x356e1ea836b150a) (w 0x3566410800f1ab1 0x20a45058a431271 0x20ac324861d0c32 0xdac5ad8a669273)) (q (w 0x17c25adc64b0c92 0x28dc2f84a47948e 0x8d45b94d5d8c92 0x192c3248d5a9abf) (w 0x86c14c82d89ab7 0x15742878d5c9ac3 0x16841d08a349abb 0xb4410d4d638b3a)))) (q (q (q (w 0x359e16e89969acb 0x86a6b4cbcf067d 0x29526b5c1b3035e 0x330a6b6c223038e) (w 0x15bc50a4d6f8aea 0x226c0074d7182c6 0x35d624e84ce9ae7 0x16826bbccff0a71)) (q (w 0x275c1db4d799566 0x1be61b586f89af7 0xeca6bec50f1141 0xdac1db4d7f86d6) (w 0x6cc0d782209b03 0x2bd657a87289b07 0x226c2c18b0551 0x88a6c3c2c70592))) (q (q (w 0x17fc61d4d898316 0x102418b4d8b98fa 0x363e1ce8a969b1b 0x11742148619082d) (w 0x29e44644d9188be 0x36562e189109b27 0x365e3e485c30f89 0x366616c861d03b1)) (q (w 0x119c325864910a1 0x2e3e3258b8e90a3 0x366e43e82ef10c5 0x2e3e25383f7171d) (w 0x367616c80b11aad 0x12326cfc4d31109 0x164257ac64b15ea 0x275c3b383b90696))))) (q (q (q (q (w 0xcc04a86770cf6 0x1d9e1ea864b0c92 0xd961b6836507dd 0x3c171825305b1) (w 0x36861098233046e 0x20d641a82f10db1 0x368e6ac82f1191d 0x1d3a6d2c613111d)) (q (w 0x1d3e324836b07aa 0x369e185830d0971 0x36a644482f1104d 0x129c6d5c61f10fd) (w 0x36be30e88249b5b 0x358a6d8c55d1049 0x38a6d9c21b039e 0x8826dac45b1602))) (q (q (w 0x140a6dbcd05031e 0x36e630e861909aa 0x36be3288a851b5d 0x36ee01180290441) (w 0x36f611c82351ab1 0x180c30283611679 0xc3459e86089b7f 0x37066df85e70862)) (q (w 0x69413583930f5d 0x18b4315858b03d2 0xa8a0f4c6510b1a 0x1240ed47af8422) (w 0x56c6b58dc38442 0x16326e2c1b3035e 0xb9c17e4dc78a1e 0xc345598be09b93)))) (q (q (q (w 0x372e1cc831697c3 0x2c2e25e836b1615 0x37226e6c05d043d 0x2acc2674dcf8592) (w 0x267459386449ba3 0x374e3098814964f 0x93413889d315ed 0x375e1b5881c9bab)) (q (w 0x332a6ecc36b0919 0xa8c153807500ee 0x10b44d14ddb8442 0x1e645be89449bbb) (w 0x2df631587890e2a 0x20946efc61d1029 0x15744bd4de18aba 0x1db63b684f49bc7))) (q (q (w 0x105c5e180070681 0x19442ae87969bcb 0x6dc1b0853a8f2f 0x14b42814de78bfe) (w 0x2cc1528ca29bd3 0xc44cb4deb800e 0xb0c6144ded8066 0xd0c1cd8b569bdf)) (q (w 0xb0c1514df1962a 0x134c4a78b089be7 0x27761fb89dc929f 0x37d645284670fad) (w 0x37de002802d197d 0x28526fcc35f0a75 0x115a6fdc16303f2 0x2e41304dfd8926)))))) (q (q (q (q (q (w 0x14da2dbc2750b6e 0xfaa662c35f198a 0x133c6ffc30d0622 0x2452700cbfb1546) (w 0x9d41514e0386d6 0x16de2db82a49c0b 0x381e1618b5508b6 0x392704c98b0c59)) (q (w 0x38360598e0b8316 0x383e22b83591621 0xbf25c3cb8709ed 0x3542708c23305d6) (w 0x86a709c59f03f2 0x2c41304e158092 0x191270bc2a70546 0x3352389c4cf0e26))) (q (q (w 0x38541104cd580ea 0x8fc11e8d589c2b 0x386e1f28d2e9c33 0x387616482c71ab1) (w 0x358c30184311871 0x3543e64c398c12 0x2f665ec8e169c3f 0x2bdc710cd651aa5)) (q (w 0x1dcc2d84e2397b2 0x8823b9c3f7190e 0xf2a712c1b50362 0xf8a662cd1d198a) (w 0xe2c49543e38616 0x14c46b14e278616 0x38ae17888249c53 0x38b622b83590c11)))) (q (q (q (w 0xaf46a881c51ac1 0x2e0a6b0c2fd0582 0x8f46474b83951a 0x1c443d4e2f847e) (w 0x325664a887c9c63 0x2d92719c4731515 0x10d43214b6588a2 0x160627585808c87)) (q (w 0x2a1259ec4e91679 0x3c3c64a858ca2 0x29863278a608f1b 0x3502533c65114cd) (w 0x12ec6434d418986 0x35be0b18d6e990f 0x352a6c2c0e11b09 0x12f456e4d4b9ae6))) (q (q (w 0x27b625f89ec95bb 0x2d8a5a9c4c516a5 0xd745ee4b63897a 0x2ffe1878bfe97bb) (w 0x315a4c1c35d1305 0x11dc7164c578986 0x2e4625d8b909ae7 0x1e82623c315188d)) (q (w 0x1466a47a1897a 0x35160a28d4499ab 0x35c26dfca1d1b7d 0x56c7144d7182b6) (w 0x255632989549c53 0x2cca563c64f158d 0xc2c42a4b338ca2 0x29d62628a7490ab))))) (q (q (q (q (w 0x2ba2271c4e30ad1 0x50c66f4569897e 0x1fce27087f295d3 0x271a4f4c4c313d1) (w 0x131439b49c78982 0x2d9e3288b668e6f 0x1f603e800500fd 0x1fe073800701d1)) (q (w 0x313a073c4bb1911 0xbc462b40e988ee 0x315e30f8d9088ef 0x27525e5c6531795) (w 0x58c66149d58c22 0x330e1398dd49913 0x27723d2c4bd0f49 0x13045db49dd8976))) (q (q (w 0x33165368cc4976f 0x15fa61ac4bb1869 0x28a4614457f83e6 0x8c5c54cdf83ee) (w 0x36460c58bee9717 0x1c08e4dd59aa6 0x3343eb4e2d800a 0x1b8a71bc8771c6b)) (q (w 0x134c27b4e3987e6 0x38f62af89969c77 0x328a71fca2905f9 0x2db2720c02d09fe) (w 0x167c27481f91aa2 0xba417e4e438b42 0x391e6a88e45857a 0x86c70a81f303b5)))) (q (q (q (w 0x392e15e82fc9c93 0xf12726c54f0435 0x24d41764e4f9a3a 0xaf46a8493585fa) (w 0x2a745aa4e518582 0x39566d38dd09ca7 0xc2c51a4e579576 0x3936726859e9cb3)) (q (w 0x88272dc32109f1 0x397e02e8e5d82d2 0xa92730c557043d 0x39446a882fd04e6) (w 0x29ac5f58a149cc7 0x286410f816303e6 0x2db2732c221031a 0x65a733c2c1057a))) (q (q (w 0x2f64734c261000e 0x13ac2ce4e6b84e6 0xc844864e6d89d2 0x18f42ce4e6f919a) (w 0x13541e0850a9ce3 0x71c0f9825b0b3e 0x39ce0c6821b0552 0xfa473ac34108b9)) (q (w 0x16ec6824e77952e 0x7c44cf8c889cf3 0x60450a499f83f2 0x8c1534e7b831a) (w 0x39fe1f2807a9cfb 0x3a0610d854f1c91 0x36fa72cce590a71 0x389c1a14e83831a))))))) (q (q (q (q (q (q (w 0x3a1e02886589d0b 0x2dca744ce83054d 0x192c4f94e8b809a 0x3a362aa84d493e7) (w 0x14ee2818bcf0a75 0xc842878a330895 0x1eb2519c64b0c92 0x143c4904bcf87aa)) (q (w 0x19244a44e8f921a 0xc442158ba49d23 0x186c40e4ba5861a 0x129c5334e93894e) (w 0x40c04381329d2b 0x25e69180969d2f 0x252355c6ab02f5 0x2f24290406180c2))) (q (q (w 0x3a6e3068e169d33 0x4ca74ec5250c05 0x1d436c4e9f9a46 0x2cc42c64ea180ee) (w 0x294603b8a509d47 0xa92752c24f0545 0x20aa753c60304ea 0x3aa6286850f0c06)) (q (w 0x1334265860f0e25 0x143c48e471385d2 0x3c6694eab9212 0x8cc11b8d47001a) (w 0x3400786e49d5b 0x3abe11b82331a8e 0x24006800f0e15 0xaf41618eb191fe)))) (q (q (q (w 0x142a759c1b30466 0x1d8c65e4d699ad2 0x3ad630a84d8997b 0x236c75bc5c311bd) (w 0x3aee1b585489d73 0x24e42868e7f0b41 0x184c0b4818d1046 0x358410d8025008e)) (q (w 0xbdc16181c51cca 0x8ec73682ab1ca2 0xb341504939902a 0xb8c6a881810436) (w 0x39b449c89d31852 0x274a75ec8150476 0x8ec40a8ebf9aca 0x3b0e30e8d629d83))) (q (q (w 0x35447608ec58362 0x274c6148dc905c6 0x2054760c23b1cda 0x28a4666821a9d8f) (w 0x357c6ab4ccd838a 0x357e0038161038a 0x26d4764c42d08b5 0xf94266833f062e)) (q (w 0x284426a850117c2 0x18640cc859d0b42 0x357c10d8ccd0c26 0x39b40ad81c51452) (w 0xdac5c24a118c3a 0xf94266881908ba 0x18ac2ad859f079e 0x1de43bd89d7137e))))) (q (q (q (q (w 0x214425385f11036 0x187c414881d1486 0x205432586490c32 0x358c286882d1056) (w 0x20943e682ab1026 0x284470e87f10c3a 0x8ec40a8ebd05ee 0x284640a86131d8e)) (q (w 0xeca5c2c0af023d 0x133440c836b1782 0x156c2cf83cf07ca 0x275c39189bf0c56) (w 0x129c2f887790ef6 0x187c414881d1486 0x205432586490c32 0x358c286882d1056))) (q (q (w 0x1fc1558e1d0c26 0x8ec30e88251422 0x2f0640a89390fe2 0x357c6ce80af01c5) (w 0x24e45e08161038a 0x24e640a8a1105ee 0x28461688ec50435 0x24e640a89391d81)) (q (w 0x3a5e0cdbb01c5 0xb9417382e31422 0x3af611d8e6d1ac2 0x394414e81c70435) (w 0xa8a760c23b1cda 0xb6c4e94ec58302 0x3b042b589349d8f 0x167c10d8e49038e)))) (q (q (q (w 0xe7451a49358476 0x224c558854d1d83 0x7e4721832105d2 0x227468e89d313e6) (w 0x5a40c0818d053a 0x16842cf850d126a 0x8ec6dd80c503fa 0x9fc4e94ecb912a)) (q (w 0x399450c8e511a96 0x1334559807b086e 0x8ec73683e50996 0x181413f8e429d9b) (w 0xa742308df513a6 0x3b3449a8ecb0302 0x7f406f8ebd112a 0x2bc005823b1b76))) (q (q (w 0x329a055c0ab0166 0x274c6148dc91422 0x170c51d49358476 0xb1c447888d1b5a) (w 0x18646d1888b0c26 0x24d415581b7199a 0x16842cf850d0ab6 0x24e4178823b0c92)) (q (w 0xdac5f44a119aa6 0x42c4438be98272 0x19410f887f039e 0xf9443d807b0c3e) (w 0x192c3d98a11079e 0x36ec062893905e2 0x2ac6a9800b0476 0x2ac49c82f10fee)))))) (q (q (q (q (q (w 0x38540e288388157 0x39b4728829d0436 0x383a508c23b1b76 0x2acc0728e53085a) (w 0x1d40c683e7099a 0x390c41c821b0b3a 0x39944cf81f103f2 0x7f40b0815b05ca)) (q (w 0x274c11d8dbb1cda 0x18ba666c0ab1422 0x170c25389ed1326 0x101c20288a3112e) (w 0x394c22b88a507da 0xf942668ab30682 0x264e32483e907ce 0x287c51a8ae108ad))) (q (q (w 0x137429c830b061a 0x36b423a8b549b5b 0x3944c985a10b3e 0x9fc0c682db1cda) (w 0x352c17488a70ff2 0x36ec41c8e150302 0x28444e98ccd0476 0x5524c9c9390156)) (q (w 0xb8c6a881811c2a 0x28444e98ccd1326 0x2ac11d8dbb1cda 0x8ec6dd80ab01c6) (w 0x264e11d8e208157 0x6dc508c6131b65 0x56c0c1899313a6 0x21f20c1cd530476)))) (q (q (q (w 0x264e0038c4118ae 0x3336443836b1b55 0x151c654855b1a99 0x1de44eb8a23199a) (w 0x284428689930bee 0x73c01388870f66 0x192410d82210376 0x361c44682ab0156)) (q (w 0x274c11d8e6d1abe 0xbc46a98183194e 0x184c51a49939272 0x39b450a85390616) (w 0x184c6b14a118476 0x73c11d8a111953 0x264c0c78025043e 0x8ec7368d5f1b0e))) (q (q (w 0x354c0c18ca713a6 0x14e24c9c93905e2 0x63c0e78ca914e6 0x21ec03b8221043e) (w 0x274c6af8d871326 0x8ec7368183194e 0x60e6a9893905e2 0x264e11084dd0795)) (q (w 0x111c08283ed0175 0x1de434e87150272 0x310406785f70f06 0x17410b8d0710fa) (w 0x16842868a111326 0x2ac325864907ca 0xaac13c8cc30faa 0x39b400782c7111a))))) (q (q (q (q (w 0x60c0e688350476 0x354c65389d3038a 0x24d24c9c93905e2 0x264c1f285a1036e) (w 0x354c49c82f10476 0x170c3be8b62926b 0x184c30f888f10fe 0x186444582f10c92)) (q (w 0x14944e9888d0556 0x8847128199194e 0x60c6a9823b00f6 0x143449c82f110f6) (w 0x32a449c82f10fee 0x7340e288870476 0x24e417889351aa6 0x355c66182d88efb))) (q (q (w 0x24d66a9800b008e 0x2ac43098cdf1d81 0x167c7208ca30a4a 0x264e11d83e50b42) (w 0xb94508c1b11ac5 0xbc449a8613194e 0x87c10d8d531272 0x264c03d823b0efa)) (q (w 0x8ec3be821b043e 0x354c30e81831aa6 0x7f41718e428307 0x187c5ab477d8476) (w 0x1374728830b0ade 0x1df45f589d30a72 0x60411d8e6d0b3e 0x37bc7314935831a)))) (q (q (q (w 0x3584023807a9327 0x39b42c9877d126a 0x1df60c581810476 0x62c6b080471cfd) (w 0x264c73d877d0b42 0x87c73680ab0302 0x1df611d81830436 0x24d617282e31aa1)) (q (w 0x39b410d81810efa 0xa823bec1830476 0x274c16689350302 0x39b43be81c51ca2) (w 0x1df60c180ab0476 0x2ac11d8e6d1cc5 0x285a4c9c1830302 0x133403d86050016))) (q (q (w 0x267c72182a507ca 0x274c4c981611cca 0x1df4055823b03fa 0x264e0c1818b0302) (w 0x267e1e2849514f5 0x1dfc26e8a1f16ae 0x29ce73683e50b42 0xc846fa80cf13e5)) (q (w 0x35dc44a4ca98fae 0x22742868ca9199b 0xee44dd84489953 0xfb41908df5019e) (w 0x12c73b849b112a 0xf3c03d84cb008e 0x39b43258ca90b42 0x224c02e87d7113a)))))))) (q (q (q (q (q (q (q (w 0xc8466685a08893 0xdac6a78af5079e 0x112444b810b094e 0x5a43fc8a731126) (w 0x227c453805d113a 0x26ee26988a28893 0x32242b785770891 0x39441618e651ade)) (q (w 0x6040c5818d1326 0x2ac49c823b1cda 0x3222224c77d0306 0x39b47288e7303e6) (w 0x1dc41c82a70476 0x8ec70a82210436 0x60c22482a69273 0x39e46ea49938156))) (q (q (w 0xaa450a807b000e 0x264c72882c103e6 0x60c0558e6d1272 0x3854110821b0efa) (w 0x112459d823b0892 0x37ba055c0ab0306 0x10c460c4183847a 0x14c45f5875b0c06)) (q (w 0x9643c6823f1b9e 0x60c1618a1d1986 0x112605589f515ee 0x1df621886190bcd) (w 0xb0c6e4875b0c06 0x2db249ccbeb05c6 0x60c4c9ce1905e6 0xa46258939047e)))) (q (q (q (w 0xb0c22482a50546 0x29ce05589f515ee 0x32a600580af1b31 0x1404666c61d09a9) (w 0x175465480e508a6 0x8fc0cb8a7305c6 0x312c3ad86031272 0x112415282a30052)) (q (w 0x2bdc4fa82c30306 0xbcc36c44498156 0x178660e85e09273 0x17841408c1d0185) (w 0x29ce32485e185e6 0x337e23482b9132d 0x166c28685ef0be2 0x15942b183cf07a6))) (q (q (w 0x263c2a383b70ab6 0x1afc3618751127a 0x290c1b582090d7a 0x1eb4415881d1a5e) (w 0x206441687cd104a 0x203440f88111052 0x1445448a73102e 0x192c32481bb126e)) (q (w 0x32a4072816904c6 0xa40cb89f502c2 0x57457b82a3054a 0x17c40f38cde8d7f) (w 0x1434104862b0bde 0x1404336893d0f12 0x1cb4393872307a2 0x12346a78319068e))))) (q (q (q (q (w 0x290c1b584a715ea 0x20ac40e87f11a5e 0x20b43e688250f5a 0x207c40888291032) (w 0x192c3248817101a 0x13c54485e109aa 0x1afc16c8105008e 0x65c0b482630c92)) (q (w 0x58465480e502ba 0xa94151802913ea 0x24e4418420995ee 0x186430f82088bc3) (w 0x8942248b930c26 0xa8c01485e105fa 0x2bdc15e82a51952 0x27d40b08cc305c6))) (q (q (w 0x8fc53842098156 0x8f411f89928bc3 0x2e4a35fc2090156 0xbcc6ac49398156) (w 0x2ac57b8e671327 0x287c2674a718412 0x15d42bb84b9076a 0x192460e8ab30b3e)) (q (w 0x1afc05582f302c6 0xdac6bd4a7394e2 0x290c2f888190ef2 0x14341e783e51c36) (w 0x18642ce859f1052 0x27d432586490c26 0x20ac41288110556 0x360440c4af5903a)))) (q (q (q (w 0x2d641e783e51c36 0x275c49e85f10a1a 0x290c31587890f1e 0x192c32486191052) (w 0x129c416882b104a 0x156c2ba8577105a 0x1afc4fa87f115ea 0x2ac4088a710556)) (q (w 0x29cc40e84491272 0x30a44c98b6c8893 0x82405589f50892 0x6c471144498d7e) (w 0x37240ad86191ac6 0x24e422482c105fa 0x8240558af713ea 0x2fc13742098d7e))) (q (q (w 0xbcc4354449856e 0xbcc43a46bf9046 0x119c3e64939905a 0x27d430f82089327) (w 0x30ec43540ab8156 0x17c4430850d0a1e 0x1e3c391893d15ba 0x2e4431588630f12)) (q (w 0x21942ae84a70216 0x187430f886d09aa 0x353a104c5a50c92 0x29c61ea836b00ca) (w 0x17cc2f8846b1751 0x8244374a738c92 0x27d440889390156 0x8264fa8c910fea)))))) (q (q (q (q (q (w 0x1f4a57ac49108ad 0x143475142098412 0x21942ae8603094e 0x186430f886d0bce) (w 0x21bc0b087f50c3a 0x8941618649183a 0x6d45f38ba29727 0x2e4c120815d035a)) (q (w 0x2e4e1618649183a 0x2e3e432810b171d 0x180c5d1c1b117b1 0xb0c3248c1d0bce) (w 0xb8c5b6878705c6 0x2e4e5c98beb1bde 0x18b25d4c61913e9 0x19242ae84d3170e))) (q (q (w 0x119c19089f2970f 0x143c5c38bda9987 0x27d40b481890d7e 0x21cc57b893910de) (w 0x141a5edc87105b6 0xee42c583190a1a 0x1e243c889d70ec6 0x129c5c84cdf8c5a)) (q (w 0x2f6c5ec4d078216 0x30a41718b6d1752 0x21cc10482ab05fa 0x27d457b89391726) (w 0x2dac2c74ba98156 0x218c3918763091a 0x18ac5c887890f22 0x21942ae810b094e)))) (q (q (q (w 0x186430f886d10e2 0x192c32487f50c3a 0x2044055886f13ea 0x2dae3e9822510e6) (w 0x54a5edc3d909c5 0x6b45f34d4d85be 0x12045e54c2b9856 0x26fc2a184818b56)) (q (w 0x1d743af8a230f32 0x21942ae84d30b1a 0x192430e861f10da 0x1afc61588710a1e) (w 0xaac5d4822516d6 0x27d45c988730412 0x24e4055886f15ee 0x33c30f8b8e8413))) (q (q (w 0x2d54230847510c6 0x1fd42e085c310e6 0x20441048c910fa6 0x8264fa8af71272) (w 0x23fc47d85c31205 0x26542e186ea8d7f 0x24006800f0e16 0xdc46a2475f8d7e)) (q (w 0x4e424685450196 0x1cf434e872b0ea2 0x1d0e32587450e86 0x15ec5b5c05b03f5) (w 0x54c371838f0af7 0x1d0c27b85130a22 0x1574253890b09a6 0x23ac0b4818d00ba))))) (q (q (q (q (w 0x41410d821f1226 0x95c16c861d0c3e 0x7140ef870b0132 0x202445b88531232) (w 0xb941198d60971f 0x2ea60058b729727 0xc42c681ab0ec1 0x289a0d5c6490462)) (q (w 0x54c371846b07b2 0x173c2e6855d0356 0x3aac3e289110fd6 0x245c45a884f123a) (w 0x1fb20d5c4e50c92 0x170c2e485cb171e 0x15ec1c781ab1486 0x5a40c5818d0c3a))) (q (q (w 0x139415580ab0436 0x1afc5c98ba903be 0x1d7c11982e5038a 0xaf416182c10c32) (w 0x116c75c41ab8412 0x4e42fb80cf08c2 0x1d14498869d0ef2 0x187448a84d309ee)) (q (w 0xa7405b8e8f121a 0x86c4ca8169031a 0xaac325864900ee 0x247c490805d020a) (w 0x1c5b94a278fde 0x246c5138b8f80f6 0x2ea410f81ab105a 0x1d7c11981c51726)))) (q (q (q (w 0xb0c15e80ab0d7e 0x6ae10486190582 0x2e4c5d48b8f043d 0x82411981c502c6) (w 0x15742538a38944f 0x247c40388e90be2 0x245c48e8eab1222 0x129c4004a398c92)) (q (w 0xc647488b8f91c6 0x133c230847d08be 0x30c42464c91893a 0x2f2c48288e51402) (w 0x1de449887230c96 0x2e3a6afc77b137e 0x37c25c7cc910a1e 0x357a648c4cf08b6))) (q (q (w 0x2a3c4874b8f971e 0x2e3c4864a8f920e 0x1de44988a8f1402 0x13ea547c6490be6) (w 0x129c269855d0e86 0x2024485891311d6 0x246445b89210fda 0x117c18c8a8f1056)) (q (w 0x28e4648846108fa 0xf7408f8099016e 0x15ec30f830b0622 0x5a40c6829d0c3a) (w 0x17451380770436 0x2e4c10f81051752 0x77c11982e5038a 0xb0c15580ab02c6))))))) (q (q (q (q (q (q (w 0x1d0e0d582090c32 0xb0c47f8eb31ca1 0x26fc2408ad8944f 0x1de43bd8a230f32) (w 0x23cc28784d30be2 0x23ec48188e111e2 0x3942240c64911ee 0x2ac30e848105f6)) (q (w 0x289c0d586190556 0x5420d5c2090e86 0x139c004800d001e 0x6ae30f81aa8903) (w 0x6ac513c18d0a75 0x120416182090156 0x6ae15e82c10e86 0x52a104c24d0f19))) (q (q (w 0x28e60068743801e 0x179a547c2331851 0x170c48b4b8f885a 0x42c09c4b939236) (w 0x202425388ea9753 0x357e0c089349923 0x299c09886910f29 0xbf26b0c2df00aa)) (q (w 0x38ac4434d7b8422 0x20a4428882a9b5b 0xbc440e87cd105a 0x16b4518858c90a3) (w 0x28c632484d30a1e 0x1fda6d9c1e30d4d 0x207270cc7f105e2 0xb7c70c4e218c3e)))) (q (q (q (w 0x2074178887e9c47 0x129c721c61f1c57 0x3864731cd531ca3 0x399e2e1888c9ccb) (w 0x290c4144e739116 0x39ce3118e7305e2 0x39de164823705f9 0x27c47398c1f1035)) (q (w 0x1234244862b0216 0x1d5c511872b0f12 0x6ec0e685470716 0x386457b864b0c92) (w 0x38ac30c83631cca 0x18746d6855d0c3e 0x1d5e0558da91aa6 0x122408589f11035))) (q (q (w 0x321a73fc64b091a 0x204c414881b01aa 0x33c6434e918f9a 0xbc43ea888b10fa) (w 0x39fc39387191d22 0x354c30f8e2b0c32 0xfd415a8a729d47 0x1f3440988291056)) (q (w 0x42c181814509be 0x1234244854715b2 0x1e3c3918a23127a 0x307c739862b0f12) (w 0xe6c26784611d46 0x192c324838f0732 0x399470c82dd1c46 0x187c715861906c6))))) (q (q (q (q (w 0x354c30e8dad0aba 0x18aa75ec0ab1b52 0x11843c486051ce6 0x2a0c73f8ea30e46) (w 0xbec16c816504ea 0x283402780e31aae 0xe141c580050016 0x38ac2ae87571d7a)) (q (w 0x187430c861f1b5a 0x36a457b864906c6 0x399470c82db0156 0x342c1e443859aa6) (w 0x19245068075044a 0x21ec17888188eaf 0x3106620887c9a17 0x214617888511035))) (q (q (w 0x223443e810b1721 0x214440987d51116 0x354c30f8e2b0c32 0xae402f8a3e9723) (w 0xdc40628a730272 0x12341fa8a7d06d2 0x21ec44683ed07fa 0x1ecc3ea88831116)) (q (w 0x2b7443c88331102 0x192c17889ed0216 0x1e2439187950d3a 0x1574315878f127a) (w 0xda41cb4ebd8c92 0x11a453983d700ae 0x204c41582b50be6 0x203440f87cd0f5a)))) (q (q (q (w 0x2ac6d48649102e 0x22142698b2a872f 0xf741e2899b0632 0x3af4445887b111a) (w 0x2e441cb82f115ba 0x1e3c3918931127a 0x39cc31587890f22 0xb7471186230c92)) (q (w 0x18641c28e651c32 0x36b42ae861f1c56 0x2ac6d48d530c3a 0x2a246828834872f) (w 0x2ac3028b191b16 0x7146d14a7388ea 0x2bc61082d90bba 0x36d422d8b4b1996))) (q (q (w 0x1c8c4f683ed160e 0x29cc2e0862b0f12 0x13541c286230c92 0x2bdc16d8e770aba) (w 0x342c07484751106 0x42c17887b314e2 0x18746d68e2b1c32 0xe5c0558da91cca)) (q (w 0x2c1e6a986190c3e 0x73403a8a891935 0xe1457b8b07000a 0xbc43d98a711a16) (w 0x187c7158e190216 0x39946a9861d1b5a 0x4e2583c0ab1b52 0x1c9c34e871912d6)))))) (q (q (q (q (q (w 0x33c1fb848b0e5a 0x29c46858b0710fa 0x42c3d987d51116 0x2ac6d4864b05e2) (w 0x18641c28e651c32 0x187c715861d1b5a 0x2cdc30047279aa6 0x2df438d85c10ec6)) (q (w 0xc641e784cd089a 0x192c32483cd0792 0x3ec2328a3c92d7 0x368417e82ab150e) (w 0x276c24581050246 0x1c7c38b85c90d0e 0x11345be836906e2 0xb6c325864913ba))) (q (q (w 0x15ea091c09901aa 0x172617d8e1d038a 0x2a3c30285dd1b45 0x13344d183dd0b92) (w 0x3a840918319078a 0x27c406a896b00ea 0xe147328e190c46 0x36b42ae861f1c56)) (q (w 0x39dc0558da90c3a 0x208457b82db072e 0x1f3440f880d102e 0x1c9c41488130f5a) (w 0x2e22091cd530c32 0xf3c1ee8daf0b92 0x1c9c1cb82db0c46 0x18746d6855d0eae)))) (q (q (q (w 0x2bdc0558da9070a 0x10d461045c99aa6 0x17244cd8b1b0e2f 0x170431587910ec6) (w 0xe1473286230c92 0x36a430e8dad0aba 0x3a423a88210156 0xe5c39381231036)) (q (w 0x17266a986190c3e 0x2c6453980751511 0x48c40d80e90b92 0x187c1c280ab15ee) (w 0x354c30e861909aa 0x48e3938821072e 0x115c01280b301c5 0xc6410f821b08ba))) (q (q (w 0xbec70e8ba1038a 0x11d470086050a1a 0x208457b864b0c92 0x354c3d6881907aa) (w 0x38021c2c0ab1b52 0x1ca42308763166e 0x36a43248e7f1d46 0x187c71586190156)) (q (w 0x143459945c99aa6 0x11d41c28e010b82 0x20641ea836b0b92 0x1c9c41087ad0246) (w 0x36b4715855d072e 0x188c30e86190c3e 0x399470c80ab1b52 0xbc43d941239aa6))))) (q (q (q (q (w 0x2ac6d48bcf07aa 0x14dc1af8c5c870b 0x17262668c3c872f 0x1c9e41182f11109) (w 0x222a394c50f0be1 0x36b23abc9ed15aa 0x36a46a9855d0c3a 0xe141db496b8156)) (q (w 0x18746a94a3d8c96 0x134c178888a94e3 0x1b9a539cdad1416 0x79421081c10d6e) (w 0x192c098812f0916 0x22320f2c0410602 0x13dc2878ea905e2 0x129c31587891262))) (q (q (w 0x29cc7158e730bc6 0x1c9c30c861f1b82 0x368c70c815f194a 0x192417b82e505c6) (w 0x2ac6d48d530c46 0x86c0b48a7112d6 0xbc43ab45e395ee 0xc4455184611d22)) (q (w 0xb1c6d181630af6 0x13543118c3b1722 0xbf40d781990c32 0x1e2439187150436) (w 0x187c71584a714ce 0x283410f80770bc6 0x29c46d68d5315ee 0x15ee0558da90246)))) (q (q (q (w 0x32fc1e78c331cfd 0x14346f38e410b16 0x1e4439187630af6 0x19242538a670f12) (w 0x25ac09180ab1b52 0xbf410d8a711b5a 0x28342f1861f1c56 0x15ee70c8d5315ee)) (q (w 0x199461d85130e4d 0xfd46b0887d0dce 0x38ac4f6810b07ee 0x186430f84d51116) (w 0x220441988791aa6 0x299c3c4872305e2 0x2ac6d481231b5a 0x16341a783d70a1a))) (q (w 0x299c3c887630b1e 0x29c46d681230c92 0x8cc6d18263044a 0x15ec70c87b3046e) (w 0x2bdc0558da912d6 0x38646a98e5105e2 0xbc7 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80273610948624),(16,125730867955240634914242567),(48,82209907568657337390530567),(62,13825851535),(63,14362787991),(75,24846642980786600741089406530492738447876611440646),(84,127242468005662085500534803),(85,1974335),(115,12618090910408166268998),(116,9187568539678377894089),(145,100063947251773),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,194621209395299),(184,13208413748962376736809),(189,10846928735012546469894),(190,10847144907794660253702),(191,2068969203979630533421375311396870),(193,1121528810917257389),(201,819750800968704134),(202,1035929631336022183),(203,1035923583082487942),(204,1035927981128999046),(209,7302553858654636807934968194465862),(213,9298001287997039304750),(220,569517102945257209550647640198),(224,1342097980676988938),(225,1342130966025822218),(234,837765199746654346),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(238,1053944579064422538),(242,258933880825669236251485454218540582362764039155851290),(244,34714767393885933500583382057903757640672481845282),(246,130870204740245898366631948),(259,15975159617400802197542),(260,8412557571359201657000),(277,13577348635934796931113),(292,1378131176279400466),(293,1378164161628233746),(302,837769598330101906),(303,1089971177462849682),(304,1089973376486105234),(311,130870499888155476302905364),(388,14794739153262386675778),(398,95663820357678),(404,12027664488512367419398),(405,12027736546106405347334),(413,1040455772629418119),(427,1035947225669755014),(429,113643491664804369251631160),(434,2028466291749516073564784185065478),(441,12175256455500821782538),(442,12175328513094859710474),(443,12175328519691929477130),(450,100060994592831),(459,8855486620551492485288),(474,918844286824349742),(497,9298244509316563935374),(503,2028466291749516060052333485178886),(511,12470404365078758055954),(512,12470512451469814947858),(513,31243321877580584061201579937868077580969868541986),(521,981904030141407378),(531,124523639479311455545344020),(548,1072092648307097530813848461337),(571,1288077325875011598),(576,124806650757288),(588,128656552321179),(618,16242262243),(620,15705358563),(621,16242229475),(622,136355079839911),(625,2535581007851665260734022372622370),(651,930969599633468175430514532391),(655,13282160193960348811304),(656,13282196222757367775272),(657,13282196226605859799080),(667,1080992019110232232),(668,1117020816129196200),(669,9150666051479267508390),(692,284753715345052500267926495246),(696,8670987641972487217325),(701,7637771798416368574527),(702,1135039063399415980),(703,1080994218401956011),(704,1135037413930541228),(705,1135039063399170220),(715,8892398111550401233038),(731,9039854957905986379926),(740,1035947225669820618),(752,132503769112745),(753,7637771795114813284383),(754,1117027414004367540),(755,1135041812513849524),(756,1135043461982617785),(771,1121523865061097589),(801,134706416558269),(806,237503102304318),(810,1819525176280154224),(811,14351864145614343323654),(812,8486466158039661658246),(813,14499438098204019736582),(814,14647012050793696149510),(815,127242025229758921382625287),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,3449143),(820,255045269358192319330250965014),(821,750253926954998812306019893262),(822,3547439),(823,15237533085669964701778),(824,14315123789751604543522),(825,14499591230488700059682),(828,3481873),(829,3514641),(830,3547409),(831,14647165183078376472610),(833,3449113),(834,3514649),(835,3547417),(838,3416349),(839,3514653),(840,3547421),(841,3121439),(845,38689094571372448489619473),(846,3547423),(847,14794739135668052885538),(848,14499591248083033849922),(849,1801510777770672240),(850,3187043),(851,247603725590029681966163705866),(852,1139547611231617208),(853,14462490573459618586630),(855,3252579),(856,3252563),(860,14647165200672710262850),(861,3383599),(863,1135043461781430389),(864,936862535235518598),(866,2596428235151315378489095767769102),(869,3318087),(870,235225534455054903770786086934),(873,3547447),(876,80273610948638),(877,3318091),(878,2028448957264014187361744988487686),(879,3318097),(880,3318109),(881,14942313105852063088706),(882,1035908187906162790),(883,15052993570294320398402),(885,8929034874177625145458),(887,3187019),(889,1080944184179867760),(891,80273610948636),(892,111527354886069713331937294),(895,136904768684201),(896,15369683039),(901,1116972981198831736),(902,3187027),(903,1053922586415644778),(905,9335151494517224775852),(906,3383639),(907,41875732793879927379801613684080050376),(908,3449175),(910,3514711),(913,3383643),(914,2842911),(915,126456051843135),(916,113643749955257346237980728),(917,3514715),(919,1288077325875011610),(920,4949472500775224442290482588057747),(921,118761216123083),(922,114363102478407),(923,2596373760651725951946609912168479),(925,3023207),(927,3449191),(928,1121528813870399686),(929,68915413320611904489603206),(935,2292179712603247737977171568050193),(936,3416427),(938,3481963),(941,136904768684215),(943,76171477310752275358351477),(945,3481969),(946,12802463769505168965646),(947,279798327856941718981478326286),(949,2454451367926602397904283508342822),(950,35063091988392191936053318),(951,3449203),(953,284755831186615783449415794710),(955,5111781311226121239412233716981960),(958,1135041810835923124),(959,5111781311226121239412233716990152),(962,837771247530205330),(963,16308879406),(965,209465555796030),(966,1026919683100868776),(971,37783101309060161110409278),(972,3383667),(973,38690238436163497690366014),(974,230906032537662),(975,28411823044005510452027406),(976,316947410474810426097557692478),(977,190773858123838),(978,38689574245281106435366974),(979,1085489020191482032),(983,6789226075725338370219),(1000,80273610948632),(1017,2454431560583041301546289728946210),(1031,1035943925054292115),(1048,783706608773414958),(1050,819735405792378943),(1052,102264380407942),(1054,927821796849270862),(1056,963869287847886934),(1057,981864992377716826),(1059,316950433158366405036788400176),(1060,20771357884727134605769876034910633998),(1062,11326598117525976858630),(1064,76171477310773168896991287),(1066,8486488679886492393677),(1068,1135006073687965820),(1069,1121521666105155791),(1169,196819561537603),(1170,196819561537571),(1171,125359158403281),(1172,113813010628689),(1173,113813011112078),(1174,1612398074985767010),(1175,91276186993368266130579473),(1176,3383655),(1177,3383583),(1178,8412566580757278351528),(1179,95668988403846),(1180,138550143057983),(1181,2941215),(1182,3449209),(1183,3088753),(1184,21270102391349383588470439963623866382),(1185,13872496542763753201752),(1186,227057741840446),(1187,38690090862203211029659704),(1188,316949223900487379383126261798),(1189,36574286196931022469922886),(1190,3481959),(1191,316947410622438425180156444710),(1192,1697913690944749606),(1193,38690090808160015501213752),(1194,36574286196931022201487422),(1195,100617260548153),(1196,74962256293719262832951494),(1197,972895730972352647),(1198,8523422700980246069390),(1199,8412692695292820635790),(1200,1117010361103884343),(1201,38689795660254835611516976),(1202,235304079048766),(1203,157788509290558),(1204,2482463),(1205,100063947628607),(1206,846813858651195502013163159567),(1207,8855198355534348337206),(1208,8043712770668483002454),(1209,10551947485560401289245),(1210,936862535705477259),(1211,132506722082992),(1212,118211527385238),(1213,316946806196426614562297086022),(1214,309521583996834513706021339174),(1215,309521583996834513706558095408),(1216,837771247731761298),(1217,9335137988668561154249),(1218,1121528814205984944),(1219,132506990739663),(1220,1044962122311065775),(1221,3121523),(1222,3481935),(1223,3514703),(1224,14631485535),(1225,66526426882078),(1226,1134987379708313724),(1227,2028448957264014187371642338213922),(1228,1026942225773895887),(1229,1040449725382910154),(1230,139103523545288),(1231,8892317050607614156998),(1232,3481903),(1233,125358554357967),(1234,14362984543),(1235,10588710352276196474902),(1236,2810143),(1237,232759326963731768409197854742),(1238,626472622171585122908373622984),(1239,2596448045819238029366477877346326),(1240,11474298186299254947854),(1241,8486326530506415587462),(1242,9187577559523492823249),(1243,38689094494803009225408526),(1244,38689094494803559316766734),(1245,1089973371586535523),(1246,1040432131183337622),(1247,3416445),(1248,3514655),(1249,8412539553661888675987),(1250,1135006074023149614),(1251,255042247670909128711262617617),(1252,10588710347877613092878),(1253,14315123807345938333762),(1254,986407080079573139),(1255,824241204979908742),(1256,1058448728581857446),(1257,132503769120943),(1258,9187523509179930837204),(1259,3383631),(1260,1139543212178514129),(1261,3416411),(1262,34760011924705551143452694),(1263,138547123134494),(1264,1040449725382910094),(1265,15975159608053543911438),(1266,1139543211708653646),(1267,1135004421198839854),(1268,26599578080276728162492430),(1269,2744607),(1270,12765709898993713274909),(1271,9187528005075795230806),(1272,102810176348190),(1273,257522661258232982507863982102),(1274,12483674175),(1275,113261375381550),(1276,1040432130981970062),(1277,8929260079443331440723),(1278,1085481321395232934),(1279,136354072559711),(1280,13208413754460270542886),(1281,136353267253343),(1282,136353804124255),(1283,13245338767805148430384),(1284,1053905541636317214),(1285,1089999759597133854),(1287,28411527860064937010446350),(1288,76171219020304247382417575),(1289,1085495067505434797),(1290,74962293209726508034556072),(1291,134702658117778),(1292,100617059377294),(1293,4722789855321559056398),(1294,16711983288),(1295,132505715417264),(1296,1135039063399211180),(1297,3383659),(1298,309521584070648513799190675530),(1299,74962256293718160435437736),(1300,136351858475181),(1301,70730204169238078947442826),(1302,8634058125027579117706),(1303,8486484158686758821927),(1304,20106926480521241346459497879342301232),(1305,2454451367623817491130021256298518),(1306,1135037413930401964),(1307,13909421561056567590972),(1308,8412526040113757872262),(1309,316950433453554850310979813432),(1310,12323244739805837778958),(1311,2028404384168011861222355525255174),(1312,2170465435547780508135207559380998),(1313,1135043453391888414),(1314,3416435),(1315,316949224343263289145656016946),(1316,132506990542897),(1317,14020376746725965987948),(1318,1630414672786972770),(1319,3121521),(1320,936862533691826311),(1321,13651153631026661179442),(1322,8633913992245169733770),(1323,9297996783847455719596),(1324,76171218804135863852040361),(1325,1135039609732268201),(1326,66524279136286),(1327,1085492868750647503),(1328,14020088512500852293692),(1329,13208332681418425950255),(1330,1058466322848465038),(1331,14020088508102268911676),(1332,1117027414004408500),(1333,103915594293390),(1334,96218677321870),(1335,132506722107577),(1336,15772074047),(1337,8929278074050698829887),(1338,34155069322977379661070353),(1339,1044962122311188519),(1340,9298086821201158496334),(1341,132505916866767),(1342,8412683686994054316182),(1343,8486470663288824971398),(1344,118211393167510),(1345,8412683685344585539734),(1346,13577366650333239574576),(1347,3122240455364105195389349438561857214248787978),(1348,1040449725315760270),(1349,1026942225773961416),(1350,1026942225639629000),(1351,102816686661805),(1352,1085485721589465289),(1353,113812943978638),(1354,74962293209726508034818248),(1355,125358889951436),(1356,968389382498336903),(1357,132506990534832),(1358,136904500256972),(1359,100615380688935),(1360,1026942225236975816),(1361,76171514204269013838266580),(1362,125359158419656),(1363,113643749955257344492765209),(1364,257522660594037598166517596182),(1365,75264635363109006095352008),(1366,279805884750263087619675389990),(1367,1914089222441615402),(1368,132505044336838),(1369,132506453704913),(1370,9298280542513307254996),(1371,977398780709625990),(1372,932353984919879819),(1373,1058466322915647686),(1374,136905573990569),(1375,819684822149750799),(1376,819750793317179407),(1377,10551929457416385806361),(1378,104575551798932479471247389),(1379,37783396492988639521259576),(1380,38689094629935189986885658),(1381,232756606401022289577106423822),(1382,84629271881429188815798289),(1383,2332724719933924086383570313297926),(1384,136903627784342),(1385,28412966746644430125785102),(1387,132506990739625),(1388,13356005721448725102666),(1389,1121528813870252208),(1390,104576031414278396255133725),(1391,76171219020335037466517712),(1392,129206845071506),(1393,1040449725517127830),(1394,936862535235518631),(1395,114363102093451),(1396,2089335797133173826439968242941962),(1397,4722789855321559089174),(1398,1035925232752582790),(1399,7896035226496384778374),(1400,5276345317514442694678),(1401,228707009282110),(1402,8154447287659701821638),(1403,12215238719),(1404,2596448045819939095722619451408464),(1405,38689094494807957900247062),(1406,316949223531480426020239458329),(1407,13577744960948678787176),(1408,118761685926023),(1409,114363102478471),(1410,13872784779737511657576),(1412,233105055793214),(1413,38689574240771459292577806),(1414,132505044336775),(1415,132503769120937),(1416,8486475169637500305608),(1417,118211594469465),(1418,8486466158589753508040),(1419,1121523865061089449),(1420,75264635363109006095343816),(1421,136903963369680),(1422,14765654105),(1423,8486331036855090659496),(1424,1094473127419174958),(1425,15975159621799385546774),(1426,15906570445),(1427,626472924513770030604362514620),(1428,113643749955257345633607705),(1429,13208413754460270772294),(1430,20771357884727134605630263346749161486),(1431,1139543211574493391),(1432,13614273655877214765148),(1433,37783212016548400826384464),(1434,8560329705974331457736),(1436,1121530463808970968),(1437,136901479940246),(1438,1080992019110232231),(1439,9187514494833246453960),(1440,101167352037427),(1441,8486470664938361307336),(1442,118211594076231),(1443,12349472829),(1444,70730683825120790760251596),(1445,1040450275608510671),(1446,1121528814205984976),(1447,1612380482799722594),(1448,38689094571372448489586705),(1449,10551893428619366842385),(1450,136905573990583),(1451,8634058125577939419334),(1452,9298244509318241714380),(1453,2535581007247497584407427622076442),(1454,119858445148206),(1455,9187573055923462799573),(1456,8966158070098450620623),(1457,104576695564619044209549341),(1458,119861331779735),(1459,616559428347343398083389521968),(1460,309520072839564486373655674928),(1461,71334150475618693384847498),(1462,810743601982406702),(1463,127006881423399),(1464,86441553801714655652192281),(1465,792729753094414482),(1466,623997044324487282064988283088),(1467,828762948696940713),(1468,1094492920239800467),(1469,1040449725516931207),(1471,102816014876718),(1472,100949106390483070995275783),(1473,41377109994087445669221092327994007752),(1474,119857170538634),(1475,20771540478413699246004402463181340710),(1476,12617973809),(1477,118211594018951),(1478,14056842373115293614106),(1479,1135041812513841332),(1481,9298249016208954138736),(1482,1135041812513890484),(1483,15772008494),(1484,76171514204269013099806900),(1485,38689094607401245508575246),(1486,4650209049288385189583074884517069763633700946),(1487,12654889789973900476430),(1489,73148609120704910645952681),(1490,1080982672120635598),(1491,75264524642109967228846280),(1492,86441664500176453854478350),(1493,12617908281),(1494,170157800514327138535910292746713447022621),(1495,118761685827607),(1496,113643491664796120766554137),(1497,1666466567536140370),(1498,9335174027911947329752),(1499,284758853980834210783664201807),(1500,69521315274641193637101768),(1501,118761685434451),(1502,114852675792886373922201692),(1503,114852675792886372512473117),(1504,819751900949962898),(1505,8929206035155875692742),(1506,1089999768255258822),(1507,132506990485703),(1508,13318999609771288756258),(1509,114852565094406983399596124),(1510,12618253041644019048530),(1511,62127843434526),(1512,1040450275608289415),(1513,1089975025887764626),(1514,8412683688093364576391),(1515,41875712501564385193265023557654118603),(1516,8929075413172348158118),(1517,20771479616320842147974504603294384145),(1518,1089990971021205705),(1519,8929264583050610270409),(1520,9298244509318174769353),(1521,118761684885527),(1522,1666447872617250931),(1523,1094477526137757862),(1524,2170450587824128617940058913292302),(1525,136901815623856),(1526,8560329705972183711912),(1527,8929061901822569136274),(1528,9187564044325960188108),(1529,1121521666105204940),(1530,1121523315976560841),(1531,8560329705974532849870),(1532,1135041812513849523),(1533,76171514204269013838307544),(1534,623997044361412295409798979800),(1535,9298280542513911234761),(1536,9187564045425740382425),(1537,76171514204260216671240372),(1538,389328223416177169592833102629515731017742),(1539,1139547610493149365),(1540,10883876259756947619846),(1541,100066766545042),(1542,76171514204266814009647305),(1543,1139547609419415733),(1544,38689906390261073732845630),(1545,968376736504135827),(1546,1612416766616059942),(1547,1121529912375042229),(1548,1135041812513849533),(1549,5719067175283471933462),(1550,117109666349102),(1551,136903627743435),(1552,5111783787408652626005325860470984),(1553,116009685147786),(1554,132506990280785),(1555,86441664369585258934517785),(1556,102816686669997),(1557,73450729886136926427553966),(1558,1085497268139327673),(1559,100065692762251),(1560,114363101438023),(1562,1022601344229814078840305811543),(1563,1080992019110232241),(1564,5111783787106310499644423416447148),(1565,1044962122311327951),(1566,8486479672687237652682),(1567,13208386729564038815814),(1568,1117010367546597430),(1569,1121515068766748853),(1570,8412683685340961161351),(1571,9335174029561080512725),(1572,1103507267192979656),(1573,9187564044322335940742),(1574,13651153627726985224245),(1575,8929206035155875651785),(1576,8523364151436311453843),(1577,118210788769875),(1578,247614002861602096447494873094),(1579,968382784086392978),(1580,114363101986891),(1581,819750800968704143),(1583,1094493471136735379),(1584,9298244509318241714379),(1585,8006855317922267128010),(1586,1058460275534569670),(1587,73753441132041179422449815),(1588,623997044324487280414646984908),(1589,1085495067505270953),(1590,70730204196260227071967433),(1591,113812742193227),(1592,12618469214426132832278),(1593,1801469541252227090),(1594,9298244509316631068777),(1595,544759813907237043329574289551),(1596,13208332681419164295238),(1597,1089990971155439762),(1598,1040450275608486035),(1599,1040449725315375251),(1600,1139530566184034442),(1601,74962256293719262833090758),(1602,100067437764751),(1603,12618090910408166268950),(1604,9150670557827942441133),(1605,122407096840658888262115334),(1606,8966090515553747280019),(1607,819754099772031030),(1608,1117012562744901725),(1609,13651153631026661310546),(1610,963870379439546391),(1611,1085463729074946190),(1612,932356186829086859),(1613,8486322025257252274310),(1614,70729023428980979902234762),(1615,1044962122311000233),(1616,1085496716772638891),(1617,1049465169229701254),(1618,1040428282691272873),(1619,851283146125410358),(1620,56826413405907541311021203),(1621,614091105752709613889171071176),(1622,1121528813870170278),(1623,10551947471814895312910),(1624,7674777890848391643270),(1625,11142585555746422120462),(1626,1896072624640639014),(1627,13688060625574446301264),(1628,15975632503058324643854),(1629,1103514961828012178),(1630,15680799886141133815856),(1631,972895730300936330),(1632,1089998118115131558),(1633,2454429084703073424759330862997526),(1634,576949579437753854169768378502),(1635,8620303888645783627377463232553007),(1636,73148055835491134084399250),(1637,98416425255046),(1638,16242204859),(1639,579422437386256546727319519370),(1640,1040432681274695830),(1641,788210208669253766),(1642,7933036814229268979851),(1643,69823804979453883109982342),(1644,968391031765778567),(1645,1040455773166624934),(1646,599232499111764944048062873734),(1647,21102950099141106661004828403865681041520475996174),(1648,13651113095330943262802),(1649,102262165086255),(1650,343046002986612181501834276447680315646151),(1651,15369437304),(1652,1062978720112394410),(1653,1794072),(1654,12214550582),(1655,1878064824006098994),(1656,125908511481958),(1657,15436832870),(1658,8412692696942356586638),(1659,936862535705018507),(1660,132503702012077),(1661,1044962121573064870),(1662,1035930172567969831),(1663,128107534688406),(1664,136905573990589),(1665,599232499111764944048062873743),(1666,127008760782983),(1667,309521584070549423607439925273),(1668,8634058129426230091926),(1669,113261912113215),(1670,1089999768187879590),(1671,1121528813870399654),(1672,1022436975872401546),(1673,277328795044833386145847509058),(1674,16980525283),(1675,9335092958170114023623),(1676,1053969319686791334),(1677,1053963823470960778),(1678,1049465171377447046),(1679,4787213223945863495938016134922379),(1680,114852675792886373922201660),(1681,16616688715103144019930474951534026758),(1682,85837127803408787347546131),(1683,13651113095330943262770),(1684,1121528814205796553),(1685,72544146377539579370864806),(1686,5301985295),(1687,13824811023),(1688,113261375111214),(1689,136903761969247),(1690,38689094494807406533615630),(1691,100949106390486919353589774),(1692,111225898279992691517685777),(1693,12214329391),(1694,38689094571372449563402262),(1695,316943783365179566349508534286),(1696,12617969311018801094687),(1697,6774919088359350094984720541106190),(1698,19948973322278186973741062),(1699,1026919682966675591),(1700,8412526043962652614802),(1701,102266662387880),(1702,1000293334364073782189368819741),(1703,227808473242741080245412249614),(1704,8412526042313250930856),(1705,12483739711),(1706,1026922981702860968),(1707,56826413423925238221193362),(1708,98967590600734),(1709,2535581007247460636867287574519822),(1710,2535600817008984079946625629782072),(1711,68915745429567472613580967),(1712,309519165923766769679486631953),(1713,9298244509318241452204),(1714,851283145722814630),(1715,170157800514327138535910292742315400511517),(1716,8523413693231168536710),(1717,101716571013289),(1718,6862977020473640075402),(1719,9335169526511208620205),(1720,9150670557278186635437),(1721,1121514518809747640),(1722,14497218653),(1723,9150634525731381903510),(1724,1085495068847669424),(1725,846777896760860839),(1726,1080966173271335015),(1727,100949253964441708053258310),(1728,100949253964441708053258254),(1729,101716571005070),(1730,968374537145409671),(1731,1121521663957368967),(1732,824254950485901447),(1734,8412683687543608770707),(1735,1067478470576758987),(1736,73146875099735434166681735),(1737,9298248997517256466510),(1738,8929278042715825545322),(1739,1135040155125456912),(1740,56826413405907541311045770),(1741,963870387493060671),(1742,56826413423925238221193367),(1743,8486321992267675230262),(1744,68915671597550781978534031),(1745,819754099772031039),(1746,102816552026166),(1747,138553297944777),(1748,131953610063935),(1749,102816551747638),(1750,128655075131455),(1752,1053911039865626654),(1753,247606445894493750965576155146),(1754,972895731106365586),(1755,1040455770549117063),(1756,127558852501670),(1757,96768768532615),(1758,1085466478122491934),(1759,9187577558973266985127),(1760,5111783787408652626005323712725159),(1761,70729023428980979902275750),(1762,1053944579802652841),(1763,111225898316026438285582384),(1764,139100771778736),(1765,1026937277300433096),(1766,96768768688143),(1767,1139547607473193129),(1768,1085492869287575764),(1769,2072606),(1770,73146875063692892983844927),(1771,981843547941068830),(1772,104576031423286146071388186),(1773,7637780809464317075622),(1774,1103507267193020623),(1775,1925150),(1776,68727060930590),(1777,2596457948433337635110013647847494),(1778,4908912642396202648349303235002568),(1780,1121523315976249510),(1781,70428415445186744212054163),(1782,16617053857904990317674203731435069449),(1783,1121499123834814637),(1784,4746653366473757432139193024839814),(1785,136901480038566),(1786,136351924822103),(1787,118761685573767),(1788,1117024664621293736),(1789,74962293182682366792278184),(1790,995415928669397190),(1791,131955691233486),(1793,9298212923638247186507),(1794,1103483076057931942),(1795,9187451444436852465814),(1796,13688060632172052971580),(1797,7896030718497972740242),(1798,7896156823686122627223),(1799,8597218685024632193230),(1800,139100570378413),(1801,596756015381968140324941717672),(1802,96768768655499),(1803,8929061902373466046630),(1804,12214329372),(1805,132505177284623),(1807,47832447041559),(1808,12550094878),(1810,128104850071694),(1811,8634058125027780444298),(1812,9298280541963685331113),(1813,119858981978175),(1814,12483518599),(1815,1085467577835462710),(1816,7600878243190485016591),(1817,1026942225773961431),(1818,102258272624663),(1819,102266795450391),(1820,1002761658176755697778466242579),(1821,13208386729564038815782),(1822,153825742750172195952898288667683769876514),(1823,1116996073896149165),(1824,128106460790951),(1825,102816551747647),(1826,139100503318704),(1827,76472970630178407433207976),(1828,8744810635517526139046),(1829,103366375415984),(1830,8892389103801457828006),(1831,70428415458710739180142726),(1832,6899902007425272111133),(1833,1121530462936334519),(1834,76171218993305742315520201),(1835,41875570509840065254837174078568734918),(1836,623996741945458426917663637672),(1837,13208337187767973437478),(1838,96768768458791),(1839,96768767614991),(1840,1058457524674879630),(1841,819723857899806749),(1842,100063947497535),(1843,9150404784419448447030),(1844,599232499111751435999570624679),(1845,4908912633630383511871285630451880),(1846,16175112368),(1847,9298194954321929101383),(1848,1139543212446687408),(1850,69521204589668203077222534),(1851,136901815558313),(1852,1094501715057696903),(1853,614091105974070521880817033383),(1854,828762947891355783),(1856,1067455378080784550),(1857,75264635363083714307678375),(1858,4746653365566915461945481910894726),(1859,69521130766643865874161798),(1860,75264635363083714307678358),(1861,792729752087707787),(1862,16242204843),(1863,9298276032309361516649),(1865,1058414638150172701),(1866,114852565058373786857340957),(1867,386607293668238145668766643469147292467217),(1868,2434149150677748454006948261855266),(1869,9334890271995076182182),(1870,1121530463808970936),(1871,25942769225118331704216396750799578304220217090054),(1872,932341339932188702),(1874,828762948898177171),(1875,9187523484988258820246),(1877,9150675058121249792105),(1878,1026919682966675598),(1879,8486529193589360418918),(1880,1116991675178483832),(1881,833266548257185912),(1882,16309338339),(1883,9298122849998177460310),(1884,9298249001915302977622),(1885,13355924648408021327914),(1887,8892172917825204510886),(1889,9298244508215709925548),(1890,828762948696924329),(1891,132503500611645),(1892,1103500670391722134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c1e5802d1069 0x1d5e01683ca8d6f 0x1ade57b8ea10d6d 0x266c2a28a0b0e4d) (w 0x27c41b181e51036 0x34ec325848b091a 0x38ac30c881f1b5a 0x21420f2cd530c3e)) (q (w 0x9d435b860319aa 0x79408282d904a6 0xf5c28686190c3e 0x163c2c683cf069e) (w 0x1a443918a230ec6 0x299c3ca87890f22 0x178c40987ad1cca 0x8dc17c8da31c32))) (q (q (w 0x15ec11282fb0466 0x354c57b86230c92 0x25ac09180ab1b52 0x35122bdca711b5a) (w 0x151c2c7801b03c2 0x288c3b18a3d0766 0x1e44087810d13ae 0x129c5338b5b0f12)) (q (w 0x36a469d864b0c92 0xe144b581230156 0x36b42bd8d0b06d6 0x187c7158e1914e2) (w 0x2fc691410d9aa6 0x43e098812f017a 0xece08b80030d15 0x4322bdc40b1601)))) (q (q (q (w 0x41c33145e3902e 0x11d430446b78212 0xbc443c810c906b 0x32c331410d8bc6) (w 0x2f406081390dce 0x4c4097808300a6 0x299c3ca869d0d22 0x38622f1c3d707b2)) (q (w 0x42c72148519ca2 0x36a43258e650bc6 0x73c6d681230156 0x21e44098af7021a) (w 0x1ecc70c88811066 0x21f22f1cd530faa 0x140468583f7066e 0x38ac442836b13da))) (q (q (w 0x186430f888b14e6 0x151c2c584d10a1a 0x1c8c51187630a8a 0x192453387890f22) (w 0x25ac09180ab1b52 0x4340e78dad0376 0x354c70c881315ee 0x354c70c8e510bc6)) (q (w 0x1f34068810e8bc7 0x207c40688171c32 0x163c1188e6505e2 0x1e543c886910ec6) (w 0x48c0558da90c92 0x299a506c5e312d6 0x48c0558da910a2 0x354c08681cf1b5a))))) (q (q (q (q (w 0x398c0f2485195ee 0xf641eb8d0b1c32 0x1c8c51183cf179e 0x1e543c48a0d0d22) (w 0x48c0558da910a2 0x354c08681cf12d6 0x1eb42f182f115ee 0x282a0f2c5e305e2)) (q (w 0xf3c4cd87270c32 0x9ba393c81b1aa6 0xd4c33886e70846 0x1c9c2c7858b0462) (w 0x1924076813300aa 0x203440b80ab1b52 0x2a12076c691103e 0x3a5c09981030112))) (q (q (w 0x1b9c1ec80908207 0x40c09080c101d6 0xda40398d0b01da 0x196c1d9867506d6) (w 0x35406886630cae 0x48c0558da91a76 0xa3440f880d102e 0xbc43d6809d0512)) (q (w 0x1a44343867d0bc6 0x15143c887630f2a 0x288c2a3803f06c6 0x25ac0dd88510f12) (w 0x354c08681cf1b5a 0x121408a81e515ee 0x34400183b30d16 0x288c2a3803f0f9a)))) (q (q (q (w 0x79404e88510f12 0x73c6d681bb12d6 0x205c57b8d53021a 0x3462f182f1101a) (w 0x19c423a822f16cd 0xab415a82b11056 0x111c543881b0556 0x48c0558da90c96)) (q (w 0x207c406881712d6 0x1eb438e868501a2 0x3a7a075c5e305e2 0x3b615682b101ee) (w 0x19c4691822f03d9 0x224043858e8207 0x1a1432480fb0266 0x8c408140878d1e))) (q (q (w 0x48405f80f5011e 0x121c07580ed010e 0x1a3c33d80d1103e 0x1eb43c887630f2a) (w 0xdac03983690cae 0x299c3c48a230a8e 0x6ec0558da90246 0x4340e78dad12d6)) (q (w 0x196c33a8af71aa6 0xbc469d880d102e 0x14742c640738bc6 0x43c06082310dce) (w 0x19241b48073025e 0x1e443b1868f103e 0x299c3c48a230a8e 0x6ec0558da90246)))))) (q (q (q (q (q (w 0x4340e78dad12d6 0x198c3d68af71aa6 0x178c1788817101a 0xdcc1c28a8480e7) (w 0x4c408780570462 0x198c37a80730766 0x1a3c40f880d102e 0x288c2a387910ec6)) (q (w 0x36a40918a670f12 0x36b44b581bb0156 0x2bdc6a9810d039e 0x1ce2f182f10f5a) (w 0x1a3c0398d251c85 0x4c2039cd530246 0x2a1a075c03f00a6 0xd2c1a98021050e))) (q (q (w 0x2040a9858b0dc6 0x26fc32482310116 0x15c01787910ec6 0xc640b780208117) (w 0x342c37383c50cca 0xf3c5e783d90106 0x30405f808b150a 0x4c40978d6100ae)) (q (w 0x34440f880d102e 0x1e443b189bf0d0a 0x3ac039802f06c6 0x299c3c48a230a8e) (w 0x25ac0dd80ab1b52 0x2bdc08681cf1b5a 0x1eb46a981230d1e 0x1b9a010c5e305e2)))) (q (q (q (w 0x36a41ec872708c6 0x20e40f88170156 0xd4c74c84f10cbd 0x20c2c7858b0102) (w 0x1a2408b836b1a16 0xa1c158867f0cca 0x21c07e82ad056a 0x1924090805500ae)) (q (w 0x20346d680ab1b52 0xd8c34282f1103e 0xbc000868f01d6 0x208c544881a8103) (w 0x14441a5805d0896 0xf642c5809106a6 0xdac1b48d0b0dc6 0x19fc0a98689022e))) (q (q (w 0x192c3248231045e 0x203440b80ab1b52 0xd8c38e867b103e 0x1741e48d0a8107) (w 0x2a1404783cf179e 0x4cc06080bf0106 0x401780210102 0xbc43d680eb00e6)) (q (w 0x1a3c33d80d10bc6 0x15143c887630f1e 0x1e24511854706c6 0x2ac6d4812314ce) (w 0x73c6d6896b0376 0x386457b8d53021a 0x670c8d531ca2 0x43c98e5114cd))))) (q (q (q (q (w 0x48c0558da91c32 0x354c08681cf1b5a 0x178c17887cd15ee 0x865278a848003) (w 0x1d8c542407394ce 0x2f9c01482a48103 0x824152408384b2 0xa8a043c029030e)) (q (w 0x20846ac8209057e 0x246666850a8117 0x1564412836b1c41 0x7dc69783b706c6) (w 0x20543258def03de 0x2f3c41340d18752 0x2bc16c40eb8156 0x32a421980c281db))) (q (q (w 0x20546ac82e30502 0x40e23a80e481eb 0x37bc0f782d9015e 0x205415280f505ca) (w 0x64430181b116aa 0x34207ac0ab1b7e 0x1334360881901d6 0x8942c6875d13ae)) (q (w 0x64407a82091bde 0x20846df84ff0362 0x2ac41388150c92 0x2044301850d16aa) (w 0x3ae309882c81a3 0xac07ac45301c9 0x205430e84d50a16 0x2f9c0da80ab0a6e)))) (q (q (q (w 0xd84153881504ae 0xb0c17e82a30c0a 0x7a2086c81505ca 0x17bc2f885ab083a) (w 0x24f43b7875d0f12 0x143c2a287531446 0x207c40688171416 0x20a4412855d0c92)) (q (w 0x45630c8814821f 0x291a08bc6131485 0x129c3f841218c92 0x209c3bd89bf1796) (w 0x2e9420b41238156 0xa7416c845b016e 0x208c61d853b0532 0x119c286850f1036))) (q (q (w 0x48c2f985f108c2 0x13544168a43103a 0x1874309861f104a 0xaac32486191052) (w 0x20ac05588270f9a 0xaf46ac82e50586 0x1d3c40c4133902a 0x206c3d68337045a)) (q (w 0x208c233850d0a02 0x48c08785f30be2 0x20a440e85c30aba 0x186430f8e8d105a) (w 0xaac40a86490c26 0x20ac05588270f9a 0x72c40888250376 0x35641618133038a))))))) (q (q (q (q (q (q (w 0x43a091c815057a 0x119c643410f9486 0x48e16081228267 0x48c0b7c00101d5) (w 0x5bc40a4123902a 0x7960128e7c82df 0x2e520f4c331078d 0x3941528ea704b2)) (q (w 0x179a0f6c4750c06 0x7b2137c259049a 0x2054091816f1ba6 0x58404382a283db) (w 0x180c2188b9504de 0x205441081ed0106 0x7b66e9816f0246 0xa1e0c880ab1b7d))) (q (q (w 0x35640da8bd905f9 0xa8c1268083021a 0x5bc09185f9050e 0xa9a041c1ed102a) (w 0x20c0b781230206 0x13f46f080d0821b 0x48c6258197104e 0x17e46e9882d02de)) (q (w 0x7b408681b10106 0x2acc2bb859e81a3 0x8246de8a9d08f2 0x205441082a5049a) (w 0x3a0c081816f0246 0x20c08681b101a2 0x5bc09181ed0bf2 0x3465ec8bea8107)))) (q (q (q (w 0x5740d881b517ce 0x5bc3ad8123102a 0x129c598410d8106 0x15740cbc7f10b1a) (w 0x187430f8825103a 0x19240458c29044a 0x374c4168123102a 0x2d542e080ab104e)) (q (w 0x20c0b7875b0a1a 0x27c42d7408b821a 0x11643ae881b0f32 0x13fc2c68243053e) (w 0x370411282d9085a 0x58461482e50bce 0x48c40a86491042 0x170405588271ba6))) (q (q (w 0x5bc3ad850d16aa 0xb620f6c8290106 0x7b46ac820905c6 0x4340b788151042) (w 0xbf41128196821b 0x20742ae810d05a6 0x187430c861f104a 0x20b409188150c92)) (q (w 0x170405588271ba6 0x5bc3ad850d16aa 0x3562041c08b0106 0xb941718dc10312) (w 0x48c40a88210156 0x186416c808b82de 0x95c15182a5015e 0x48c40a8dd30106))))) (q (q (q (q (w 0x2e34530408382de 0xa92086c64b094e 0x65e12b82d9015e 0x28c2086c3f70219) (w 0x143c5c341ed8aba 0x35640c48823050f 0x2ac17282e3104e 0x5a416d816f102a)) (q (w 0x170c14342898b86 0x20b41448828850f 0x186416782a3104a 0x48c40a861d0c26) (w 0xa36041882b02de 0x20ac28780ab104d 0x1d742c643858106 0x13dc17e8931044a))) (q (q (w 0x282c41681690aba 0x187430982a3104a 0xa3430c81230c92 0x28c21d9c81502de) (w 0x2094416855d1712 0x20ac091861d0c26 0xa3430c88290106 0x209c1d98243102a)) (q (w 0x1eb21c2c3850156 0x19cc35543b3845a 0x206c4c98c348847 0xf3c1ea88191876) (w 0x1d8c2c6858f0a1a 0x129c5e587890f22 0xbf411287f10f5a 0x20c41581230c92)))) (q (q (q (w 0x13541c288231052 0x187c40e828d0c32 0x2054309882d0aba 0x2ac413861d104a) (w 0x18644148117102a 0x358a041c8150106 0x37c15241179cb2 0xe160c682a2851b)) (q (w 0x22e40a82e70115 0x18740f7821103b1 0x2054045843385fa 0x22e08a80830246) (w 0x20c09184331029 0x26fc7498a608867 0x206c4c989430ef6 0x209441186d9051a))) (q (q (w 0x35641448189030e 0xb8c3f8882d1486 0x10cc16d81f105ce 0x48c40a808b1056) (w 0x2ac413808302de 0x48c15181151052 0x3bc04b408b82de 0x24f42f785f70b8e)) (q (w 0x16443b487610cfa 0x205416a808a812f 0x1441e4408b8106 0x62410442898092) (w 0x20b2219c2a5054e 0x6246e48823021e 0x6ec0b78123035a 0x22c0e980ab104e)))))) (q (q (q (q (q (w 0x20a42f58083102a 0xb5440a410f822a 0x90417e41d38106 0x74c15182d1021e) (w 0x734055816f0246 0x2054041808b0392 0x2fac0d68240821f 0x48c16a82d10546)) (q (w 0x22c0e481cd0156 0x20ac0b788150106 0x1e2c5304083821e 0x143c27b408b8c9e) (w 0xf942d0410f9416 0x74e11f8a9a8247 0x14c422ccb990eb5 0x121e2e08b54890b))) (q (q (w 0x2dca278c2371949 0xc8440c451d8232 0x100e19084028bc7 0x19d63018b950c11) (w 0x16b233fc2c90a5a 0x263c1dd46859c12 0x12441e2468992ca 0x18643eb468b88ae)) (q (w 0x1f5a355c7eb0d1f 0x1d3e3f387278c3a 0x1f8c006800f0fa1 0x1c3a3c5c7e30012) (w 0x23cc007800d0012 0x3c004814c8f27 0x34004883c90a3 0x21ea41ec8c1001e)))) (q (q (q (w 0x18124b5c8c302ea 0x180a506c6450992 0x283617e8a0d0b2a 0x20e251ec52517d9) (w 0x3c00680090c26 0x2c3c50684ed0bb6 0x352a506c2fd047a 0x291e17482eb05ce)) (q (w 0x1dbc34b4a4f941a 0x180c3208ad694e3 0x19065278a0d0a62 0x238a2e8c5d10c05) (w 0xbbc43b4a0d89a6 0x29ce17b8640949f 0x17ec29785ff164d 0xbec2ce4ad589d2))) (q (q (w 0x29ce3208a7315aa 0x18042ec863f1ba1 0x29cc2758573153a 0x14bc17b8b268c7f) (w 0x15cc54e863f0bf6 0x17ee3208a7309d6 0x226a31fc6131a95 0x385441c46418c26)) (q (w 0x7760ee8b6a94e7 0x2b5606d80cd0fb9 0x21dc554c1751551 0x9ec6a54a4f949e) (w 0x2b5c2ce8645047a 0xaf46a54af78c26 0x940ed821e960f 0x12fc40c4b0f800a))))) (q (q (q (q (w 0x35fc4494b27897a 0x13141dc4b31964e 0x1eec40e88bd00ca 0x309c40c4b319662) (w 0x123c1b587db10f6 0x42c3fc4b37964e 0x225c59b881516b7 0x1c0c37d869d13b6)) (q (w 0xfb4598c89f1662 0xb2c18b8279086e 0x140c28081af0632 0x2c3c0cc4b3789aa) (w 0xa520cac1af032a 0x6be43b88151362 0x1f5c40a80cf1129 0x2d9e56a8c949363))) (q (q (w 0x11741f683191661 0x6bc06289b108b6 0x1f920d7c897164e 0x21dc0ba8b31819a) (w 0x360443d4b6b902a 0x1a644c68cfd110e 0x6bc40a8b6b027e 0x34c470d8897164e)) (q (w 0xaac59b81951c92 0xfa41f283cf09d6 0x6541608b06832b 0xbec2d084cd0156) (w 0x2bdc2ba85730c6a 0x1844309860f0bf6 0xbd473841958c1a 0x460068010835f)))) (q (q (q (w 0x3400780090dc9 0x5944ec42f591e2 0x16742cd823d0c7e 0x6bc0ca863b15ae) (w 0x65473882fc832b 0x18d625f8dd2835f 0x283a375c00f0dd5 0x2054066806302ea)) (q (w 0x27663eb87b5113a 0x6bc112823b10ba 0x225c31a88770c26 0x1354308861317da) (w 0x8ec11f860d0c1e 0x5b45204635835e 0x83410583fd02ee 0x1a6452289a10b62))) (q (q (w 0x98c0318caf0d2a 0x352c40a87f909a6 0x226444887b5113a 0x2c7c121889f1146) (w 0x8f4112860d0c1e 0x6bc11f823b10ba 0x32ba0b6c613032a 0x20543fc80631392)) (q (w 0x5b428181690f6a 0x894306860f09aa 0x184c0d7823b10ba 0x656233856882db) (w 0x225a0d7ce6b163d 0x184430980ab02da 0x81c326416d8c6a 0x22340ba890a840f)))))))) (q (q (q (q (q (q (q (w 0x27262628aca8c6b 0x1bfa565c0db0529 0x1c45074af78a5a 0x2cde39289ec960f) (w 0x18025b5c2f30105 0x347a5bec4ed09d2 0x2412021c0490086 0xee41db832106d6)) (q (w 0x2e1e058845a8093 0x2e2632883d5108d 0x1a025c6c015147d 0x5a429d46819266) (w 0x2e86031813c9723 0xcea619c0631035 0x389429d433b831e 0x2d9c40d4c358a06))) (q (q (w 0x325675c85f098bb 0x151262cc05d18b1 0x1d410f4cd58eaa 0x342e03b8a5499fb) (w 0xf2268fc3811845 0x6146f44d258702 0x35860628a1a9a77 0x36064c281f31ac5)) (q (w 0x362e11c82351081 0x368e4d2837f1321 0x32926d4cd230125 0x2b6a6d6c1851b86) (w 0xb1c3024daf87ca 0x195a6e1c5d51b7b 0x185c4c84de181b2 0x9cc13889d29bcf)))) (q (q (q (w 0x38063928adc9bd3 0x946514e0996a6 0x38764d184ce9c33 0x2642710c52f1af1) (w 0x176c6de4e238c22 0x13ec1a585229b7b 0xe9418b4e2b89ee 0x1632721c59f143e)) (q (w 0x30043044e518aba 0x378606b8de09cb3 0x398e03680690cc1 0x82a217c42f1c85) (w 0x15dc5f84e4392d2 0x332a5f8c59f0b42 0x33441518e151b76 0x9d46e04e65831a))) (q (q (w 0x134c2d84e6b9b7e 0x327670a8c9c9ce3 0x1aa42e88361186d 0x14dc1b08604986f) (w 0x258a739cc070bb6 0x1d3471549638a1e 0x9cc13b82a29cfb 0x3a4601980949cff)) (q (w 0x385a749c04b070d 0x31642a34e978302 0x30e661c859c98b3 0xb0c292823b163d) (w 0x3a7e1fb8a529d33 0x83a426c84d0495 0x244a4b4c13f12d2 0x2222751c321129e))))) (q (q (q (q (w 0x1132754cc8f0a62 0x213275ec2ff0606 0x29b2426c1470146 0xc845314ec180ea) (w 0x7e40fa89849d97 0x3b3e03b82229d9b 0x223a768c10b0f55 0x6000816f05e2)) (q (w 0x5be0c185310411 0x322a769c3f713d9 0x10d41374ed580da 0x3b6632186049daf) (w 0x387a718ce311025 0x4fa70fc43916ce 0x344284edb80e2 0x3b7635b86e690a3))) (q (q (w 0x3b7e007800d023d 0xa8a375c8fb0dd5 0x3a8c4854ee18296 0x42c4734ea3923a) (w 0x38046574ee3900a 0x32e665c82a69dcb 0x32e2773c69d195d 0x32e650d864d018a)) (q (w 0x17ba774c1891c2d 0x1822775c4e509c2 0x36c43f4eed8a4a 0x44436e4eef919e) (w 0x3bce0c48be69de3 0x2c7a77ac9c1195d 0x1c08f4ef78412 0x3c0084ef9800a)))) (q (q (q (w 0x176430240118012 0x3bf60d88e169df7 0x1812770c14f1dc1 0x5a46b44eff84de) (w 0x3c0e0ba88229e03 0x2b3e2468acf0915 0x231a72dc1751cb5 0x1bda782c8c50aba)) (q (w 0x1bde0068009001e 0x34004800f0de5 0x23d445989969e0f 0x7e46b149979096) (w 0x17543014f098b3a 0x3c360fc859c9e17 0x3c3e0898371091d 0x232a788c1ef10a1))) (q (q (w 0x5d471d4ea39d46 0x3b9e773872c9e27 0x245448785fb1225 0xdac0858a749e2b) (w 0x228439488a494eb 0xecc4134f17913a 0x1a74106813d0767 0x32bc44b4f198cda)) (q (w 0x3c767738b629e37 0x3c7e0ae81610481 0x2282790ca851059 0x8b43db4ce399c6) (w 0x3c6c3fc47b7918e 0x3c8e38684009e37 0xbf2792c0670f71 0x18c50d4f27847a)))))) (q (q (q (q (q (w 0x244214f298f72 0x1fb2795c00f001a 0x23dc7834f2d819e 0x146c0a1817e9e0f) (w 0x5fe1168591041a 0x3012795c8e11e55 0x303a602c69d0cfa 0x1ef40084f2f857e)) (q (w 0x3cc603187b48023 0x3cce0678063027d 0x4f456180630f51 0x1ee45d0881a9e6b) (w 0x6d45f384589743 0x2f9e160815d035a 0x202c4668071195d 0x237c5b8880a9e6f))) (q (q (w 0x19c3dd4f398fde 0x3c144664f3b917a 0x3cfe56386ea9e7b 0xeda7a0ce7f1c2d) (w 0x3cee24688bd1e76 0x237c46e8eb90c5d 0x4f43928dd89e87 0x3d1e673878c9e8b)) (q (w 0x1e7450d871912d9 0x3d2619089e892db 0x29fa7a5c43108b5 0x3d36153845f005a) (w 0x3c3611e8f0d05f9 0x3d3e14e84550a15 0x4fa7a8cce30419 0xe742cf4f539e62)))) (q (q (q (w 0x11727aacb491336 0x16e44ac4f579906 0xcdc6788d091eb3 0x342630a84ef15c6) (w 0x3d6e06f80e102a1 0x3cfe42c8f3f1d61 0x11624b3c9671ea5 0x26e27aec2c31d4e)) (q (w 0x2b1c48b49b9844a 0x2b1c4664f5f9236 0x33c47ab4f619192 0x347c4cd4f57866e) (w 0x25646fc8b4b17be 0xcdc6788c3b1906 0x3d5a5efc53b09de 0x1d5c66e4c8389de))) (q (q (w 0x33723abcbef1a06 0x11744078bef005a 0x3ba27abc45b1a3f 0xc646294ee982ba) (w 0x28740c18ef69ec7 0x3d844654ef78586 0x3d7e7af89189ec3 0x14dc18683611805)) (q (w 0xb0c58f824d08b2 0x1d7c4aa88f09807 0x9347838eb10412 0x3d9e0c48bd89ecb) (w 0xb0411f82fd02ba 0xb040ae84849ed3 0x3dae16782fc890b 0xcdc5a5842d1785))))) (q (q (q (q (w 0x3dbe19b845c9edb 0x3c9a7b8c61d1225 0x244d94f2785d6 0x243a14f738f1a) (w 0x14344a94743801a 0x2c7c0d682fc9eeb 0xcdc4af4f778546 0x29a476485e49ef3)) (q (w 0x3b262948d628bcb 0x336a7bdc15b047e 0x121477b4f7d95ca 0xac2298ab69eff) (w 0x3e062da8602956f 0x321a7c1c1f70481 0x42c44b4f858e3a 0x3e2609e8f878ff2))) (q (q (w 0x2faa7c5c5250eb5 0x385a7c6cf1f04fe 0x385a7c7ca1d1b82 0x371a734cb1f1cd2) (w 0x1f243e087c30aba 0x243c5c98d269f23 0x15746ca4f93922e 0x24142e18d209b2b)) (q (w 0x3e56483890d1212 0x140a7cbc0631971 0x1bda7ccc189036a 0x8fc6a546f78ffe) (w 0x29660ad8a589f37 0x3b827cec3831dc1 0x3e343014f9f8702 0x16f41544fa188b2)))) (q (q (q (w 0x2c865b58b208b7b 0x275270fc2831c3d 0xc3c5f049d596fa 0x3abe4788eae97c3) (w 0x35fa69bc4c11a6d 0x12fc7874d7f897a 0x3a9e15f8ea69e1f 0x309a654c0b11951)) (q (w 0x57433f4c2785e2 0x2c1e2628b068cff 0x371a74cc5311d31 0x13a40b74dc78ca6) (w 0x12162fd848482df 0x303250ace6d1429 0x2dac0d54c0d861e 0x37560038dd48357))) (q (q (w 0x1a9a5d2c4291749 0x5146d946a7828a 0x2b4e2618ad29b67 0x34fa710c30d1c41) (w 0x5843894d3f85de 0x2aa61778aa88e27 0x2fc2024c4bb0091 0x131469e4bf182c6)) (q (w 0x116616184589a7b 0x1a226e0ca1d1b81 0x28747354689897a 0x1a6e262869a9cd7) (w 0x3c6261cce6d1871 0xbc45654f1996d6 0x376625e8dd89597 0x37aa1aec35d1819))))))) (q (q (q (q (q (q (w 0x37544fa4c0d8172 0x12ee25d87729bab 0x10ba3b9c651108d 0xbcc69e442f9cda) (w 0x12f625e8ace908f 0x25a201c4c10805 0x3e4c48340978ca6 0x6c406844c19232)) (q (w 0x3e84601815d17ce 0x23645c98aa681a3 0x3322567c7e91232 0x21425f3cb8b004e) (w 0x15d42cf4cc983e6 0xba478f8e4a9a7b 0x5741608efc9bd7 0x184c0b68efd9aee))) (q (q (w 0x173415c8bda9f27 0x17dc2c685910b9e 0x29145ce4bdb8bde 0x398c09f4b9d93b6) (w 0xa9412480c50d92 0x16b41fd824304ca 0x193434e82831822 0xfee155879d0ede)) (q (w 0x1fba124c2dd0491 0x365c2e180631736 0x209a7d1cb6b1486 0x2dac3f487c31e66) (w 0x12ac2548bac9e67 0x15745e582b70c5a 0x20943e6882d0fe2 0x2e6a5d6c80d102e)))) (q (q (q (w 0x1eac3e58b9b80c6 0x2f2c094862c9f4b 0x2e6c3f341298aba 0x187c4764fa78f82) (w 0x3e9c09488a71f53 0x2eb479a8fa50216 0x17bc0d48f330a32 0x1a747758fa3128e)) (q (w 0x251432687790f12 0x2e6c3f24bad96d6 0x186c44b4fab8f7e 0x42c7d7c61d1f5b) (w 0x1a746ef8f351f4a 0x2eb65d68b6b0c9a 0x20a43e28b9b0fd5 0x2eb65b58bad1f63))) (q (q (w 0xadc15c8d23011d 0x19dc07780cb018e 0x8b44a28f29158e 0x236c3dc88d900c6) (w 0x234445587fd1036 0x2eb43ee88df107e 0x2e6c46e4bad96d6 0x2e6e41587c70fda)) (q (w 0x2eb65d68fb396d6 0x3ed63ef861f1be9 0x18c326869d195e 0x119c3e587cd0f52) (w 0x3b745d04fb796d6 0x301434e80cb07ae 0x18c116864d1e52 0x1ee446c846908d6))))) (q (q (q (q (w 0x234445587fd1036 0x2eb47db87dd107e 0x20525d6cb6b1f66 0x208c5058c1113e2) (w 0x34c5204edd96d6 0x112c11282070192 0x3c340b483191ac6 0x209476e85030a02)) (q (w 0x3bac3ce871909aa 0x17bc0d4850d0556 0xadc40b89450ef2 0x1f346ef8b6b128e) (w 0xc0c0a383fa8193 0x1e743b78c110b5a 0x89409a820c81a7 0x5a418c8d630896))) (q (q (w 0x3eac28185011e1a 0x268426a8fa709a6 0x3cd43ce87191612 0x34c7d7864d0d3a) (w 0x3e9479a810b0556 0x251c2f7850d0192 0x19347d187790d3a 0x3ec45d68b6b128a)) (q (w 0x27b47da40c996d6 0x286c4b2843f0e56 0x1fbc23387a900c6 0x32423387cb0f9a) (w 0x42451f40c996d6 0x348c0478ba1044e 0x31c077867b1382 0x259415b82b90196)))) (q (q (q (w 0x20fc5b58ac71436 0x1ee403188ab11a2 0x9247a140d39036 0x1b241ff84ab0b5e) (w 0x1adc33087110dce 0x11ac5d08caf0212 0x27043c4876f08d2 0x1e7406980cb018e)) (q (w 0x18c50d8965128a 0x1ff440d88db0f72 0x20fc46888ab1d72 0xa0c06487dd11be) (w 0x3265b58b9b16d6 0x1ed2069c5e31045 0x270409f80630c32 0x18644d840ef92ca))) (q (q (w 0x3be08a8b6b01de 0x9266e980c98192 0x259a064c6130191 0x2dac06483fb9362) (w 0x2dac1fd40c98492 0x151410184f68493 0x3dfc068420389a6 0x34606482c303fa)) (q (w 0x3441fdc2491029 0x209c2868e5081a3 0xb0c0fe8fa10766 0x11845e6443f905a) (w 0x60c7c5843313e2 0xb0c50e8825087e 0x259438e8b090ec6 0x1eea21fcb6b0c3a)))))) (q (q (q (q (q (w 0x394411685e38c3e 0x7f47d08f330a1a 0x25b419f467b8586 0x118426680c50052) (w 0x3e2c21987410a06 0x19ec5f081830a4a 0x3e9c79a810b1f52 0x1d8c4e0843f1f4a)) (q (w 0x187426a8b0912ca 0x2dac06482c3143a 0x233a064c3fb01a2 0x225465780d18c3e) (w 0x1ee403189651382 0x2dac06487fd1036 0xfee6008f8a8193 0x374c12486130191))) (q (q (w 0x2512064c0ef0192 0x1d744988a230406 0x235a077c55d1b8e 0x845e542038c3a) (w 0x9266fa88948043 0x371a21fc4a70115 0x129c3fc467b8ec6 0x12c24d46c9912e)) (q (w 0x254c5638e8e8e23 0x20b479c88ec8e83 0x25b60318cae907f 0x20b43e488ed1016) (w 0x25b44034a3f96d6 0x2dac41487c511d2 0x1e2c23388409737 0xb8c7584ba19e7e)))) (q (q (q (w 0x2e847584bad85ca 0x11625d0c2ab057a 0x238a5e6c15d036a 0x377e2258c870642) (w 0x1422728c55d1b8d 0x119c4a9850d18e2 0x34da638c79d0e32 0x3af44554edd87aa)) (q (w 0x235c23387e69d7b 0xac283886a9dd7 0x95c12180e51462 0x170c2ae82a3054e) (w 0xc7442e887310da 0x6b40da887110de 0x5741128237138a 0x1a12283c4d50582))) (q (q (w 0x157426981691682 0x21ac342c2870b86 0xc74439886d10ea 0x3924e2c87110de) (w 0xb34058821903ca 0x27140c082a3054e 0xb6c0ad815d05da 0xb04064850705fa)) (q (w 0x32428382fd1ece 0x250a283c2c102ba 0x250a49fcdc7127e 0x42c5cf4a37946e) (w 0x436085810c9683 0x141c0648237172d 0x1fd40868864972f 0x2742086c87110ea))))) (q (q (q (q (w 0x186c08649d18302 0xc7443988631022 0x57406482ed13a2 0xbf416d850702b6) (w 0x53a086c2c1172e 0x382c152450784ae 0x1ebe3d781970546 0x23ec47b81ed11e1)) (q (w 0x90c10486bf1206 0x15742e1893e83db 0x2e7e7b287ae972f 0x7b610481ed11e5) (w 0x19ea705c61f1149 0x250c17e8781044a 0x170c0d5855d08ce 0x21d4431886b0fa6))) (q (q (w 0x21bc18e887310da 0xc6394f2990e2 0x8940f687ae8007 0x3ca40d582fd151e) (w 0x39444784c738192 0x20fc12182090982 0x3bac30f82250f5e 0x1d7411982fb173e)) (q (w 0x27045798a45128a 0x1d04755483f92ca 0x119c3f2474192a6 0x170c3f74b9f91aa) (w 0x3ae423387eb1dd7 0x1d045cf850f0be2 0xbf41558acf959e 0x31cc4a28779107e)))) (q (q (q (w 0x20fe0648f29021a 0xbf454782090f5d 0x7146e647af91fe 0xbec0d58ba11436) (w 0x1fb441580cf0f5e 0x324794883f11ba 0x119c5cb47af821a 0x229c45188a1113a)) (q (w 0x20fe44f87d7112a 0xc643b18aff0789 0x26bc44983630f02 0x143c5198a251286) (w 0x26c46fa855d0b86 0x229c45188a1113a 0x2b3a4d7c89f112a 0xaac4d789450ef2))) (q (q (w 0x229441f822505fa 0x321c7d647af8f5e 0x170c4a187790e2a 0x228444e89b108ce) (w 0x1f5c44a88a71146 0x1ebc41fc61d114a 0x1fd46838b7e8f5f 0x2174408887110ea)) (q (w 0x289c43187d310e6 0x2c407249af89aa 0xbec66882a303ca 0x289c2aa89f90436) (w 0x26bc30e885d031a 0x1ebe08680c90f5e 0x26be0c68e7f17b1 0x1e3c49e894305e9))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c2ae84670c5a 0x21043af88591e0e 0xb6c17182e50f26 0x37d42e18a369467) (w 0x228c450889d0aba 0x28cc44f8895114e 0x2eb44524a3385b6 0x11ac2714a339466)) (q (w 0x20fe41f8a32946f 0x217417182e516d9 0xbe441f8e651467 0x32408687af05ee) (w 0x2434737894e821b 0x3a8c46e47af922a 0x2b3e0c08bd8907f 0x168208bc1171429))) (q (q (w 0xe2c1f28ab109ba 0x15dc16c804700f6 0x39ec0c582990c3e 0x71410d821f0c3a) (w 0x17844e98e4b1aa2 0x1dda57fc23b1cda 0x6e403d8ab107ca 0x14cc16682a11b76)) (q (w 0x28646b1821b1c2a 0x24d44d789d10302 0x39b457f82f705ca 0x135468241b98476) (w 0x7cc0e3807b1912 0x86c1108e1513fa 0x2ac424a8dd08a67 0x1dfc26e830d143e)))) (q (q (q (w 0x274673683e50b42 0x24225b6cf750b41 0x213c45a88db0806 0x2b1c7b08719131a) (w 0x2acc20d879d1612 0x100e7368b6d079e 0x1ebe48f87af11bd 0x1ebc41f82490805)) (q (w 0x15bc310847f13a2 0x5a473d818d0aee 0x392c1558d510a66 0x8ec73685e113a6) (w 0x324055831d0372 0x34742d04403821a 0x79403d8ab107ca 0x86c1108e150aa2))) (q (q (w 0xc3450f8e548a67 0x168426e85391576 0x27a22a8ce6d07ca 0x1fbc4668e6f00ca) (w 0x1ebe46f882d0f92 0x87c03d800b15dd 0x14cc0c585510a9e 0x7e417681171bd2)) (q (w 0xbdc4d78a5b142a 0xc7411d81b90806 0x436064810d0156 0x372a0dcc7411ebd) (w 0x389c32c83cb0bae 0x224c18c84d90b7e 0x185c30a800b0166 0x62c0728cc313e6))))) (q (q (q (q (w 0xa8c1528169042a 0x26c46fa82510a1e 0x22846a5889d0fae 0x17ba201c89b112a) (w 0x17043bc8d7d0492 0x2cc26c85bf128a 0xa940c580e50c2a 0x100c6a582510546)) (q (w 0x8dc17d88a5113a 0x43430c885d0466 0x16ec15144038192 0x8dc2018a27031a) (w 0x43430c885d05f6 0x2342c544038192 0x227c080897f0aba 0x1e0430a86870ec6))) (q (q (w 0x37d428785f70f06 0x22743eb89b10f6a 0x229444a88a71142 0x186417e82ab0a67) (w 0x2ea22a8c10d0806 0x185c535889700ba 0x173437345d79266 0x162c4a183d907ae)) (q (w 0x19942eb875d0ef2 0x20dc448889903be 0x143c30a889f0aba 0xa9470685be8baf) (w 0xbb413f82511cfe 0x1ed415b82b90bae 0x1fe404189b10a66 0x228444e87d70492)))) (q (q (q (w 0x185426c88a5114e 0x434064861910ba 0x1b8a15bc55105ee 0x21409f453387b2) (w 0x26c440a879717b6 0x1d743eb889f0f6a 0x25944e089450ef2 0x1cfc28789251246)) (q (w 0x229c45282490f3a 0x185415b889d1142 0x2e32042c10d0c32 0x2a9c225811304da) (w 0x4e407f81011762 0x1a74343893d0e32 0x15742a287590ea6 0x1f5c124889f112e))) (q (q (w 0x228444c8891106e 0x20c4528895114e 0x20ac63887cc84db 0x2641368a1b1036) (w 0xaa40628dbb01ca 0x77c51384d10b76 0x6ec0ed82ab0582 0x86c70a805d1cca)) (q (w 0x2140c686170442 0x186442e86150806 0x2282042c10d0192 0x37ec08b426d8c32) (w 0xade11d89d314b6 0xfb444a89b1088d 0x1c644a385c10b7e 0x2ac45282490f3a)))))) (q (q (q (q (q (w 0x2854724829909b2 0x8ec15b82ab0582 0x15460d88c9c8807 0x21722ebcd63022e) (w 0x185406486190806 0xaa2201c10d010a 0x6341108dbb1cf2 0x27f403d47418476)) (q (w 0x385411081db0e82 0x217411d818d0436 0x185406484030c32 0x2172042c10d010a) (w 0x43630a8619056e 0x100e65c80630f81 0x2dac3e38f971055 0x209c7cb87c28ea7))) (q (q (w 0x3e5c411475996d6 0x209241fcb6b0f7e 0x3e5c414882d01de 0x1d6441f850f1f22) (w 0x2dac4a2875d0ea6 0x1d4e5a782a281df 0x1d663ae82431262 0x134c2ae858d1462)) (q (w 0x21c4436850f0b86 0xc74439887510d6 0x89417d80ef10de 0x365c69087c090d7) (w 0xa92491c22d0f92 0x1f0c12180631ac2 0x3bc1d989230982 0x2bcc52289450f12)))) (q (q (q (w 0x8b43e3492396d6 0xbf416d89231232 0x4a409e40ef81de 0x1efc400882300c6) (w 0x3aac28785ed120a 0x16346ca85f08bdb 0x1e243bc875d0bda 0x17b64b289c1128a)) (q (w 0x248e27b801f18a9 0x164469c83d71656 0x1f24269846b08d2 0x245448687ef1d1e) (w 0x1d742f6891f1202 0x11a63ce873f128a 0x18c6088be31435 0x241c41387c309a6))) (q (q (w 0x17b648b8b93121e 0x8b43df8d970e51 0x1de423085ed08d2 0x10e40d589450372) (w 0x1bd41b944698556 0xf5c0df81770d6e 0x83409e8caf15b2 0x26844e087730416)) (q (w 0x8b45c480630ea2 0x1f1c5798b0912ca 0x134c40481ab1056 0x248448c890b1226) (w 0x11a448e8853116e 0x11a6435808501de 0x6ac2f6cb471389 0x11a64358469063a))))) (q (q (q (q (w 0x2542f880f90bdd 0x1da43b0867d127a 0x19435bc3d51a72 0x186430e84688deb) (w 0x24960328d5a88d3 0x8233dc67b0f21 0x24244b88801094e 0x28024bec31912fa)) (q (w 0x25f4482850f140e 0xf241e683cf0632 0x1f1403288c892fb 0x24c409c84f709a6) (w 0x371c3b4875d0d3a 0x249447149af8a1e 0x15744d788c30f7e 0x170c28786f4935f))) (q (q (w 0x24143f388c50f82 0x1bd64be89af1222 0x34e42c889291199 0x134c27b89310eba) (w 0x24544868e8f0f92 0xa37ac6f5123e 0x4e426080a700be 0x1cf434e8a45173a)) (q (w 0x22cc42589170e8a 0x2cb2494c90f1236 0xc641e688c700ca 0x98c253892909f6) (w 0x1f0c78388e709a6 0x2e4c4878907100a 0x13c37a89171236 0xb64082811f006a)))) (q (q (q (w 0x3140b482150422 0x7b4152828d0546 0x89404184390506 0x2a1439d84fa83db) (w 0xf241e683cf0632 0x1bd449288ca8deb 0x85410882d9009e 0xa34151870b02d2)) (q (w 0x23ac26982091b0a 0x246448589130f8e 0x7b448e88ff1242 0x89411b82f90c3e) (w 0x11a45478083010a 0xa1c478800c83db 0x6043c986eb1dc2 0x361414682a302d2))) (q (q (w 0x348a143c2db059e 0x4e40498b81020e 0x171c34e867d13ae 0x164435b87690eba) (w 0x2fa237ac06507aa 0x2b3c42c473b8216 0x2b3c7834287850e 0x2b3c5d64287850e)) (q (w 0xbf41718287124b 0x11a4547808503da 0xa1e30f8bc283db 0x3c1a0f6c1ab03d9) (w 0x89475787931ca2 0x43c4114929846e 0x306c16c410f904e 0x5a4108810f05c6))))))) (q (q (q (q (q (q (w 0x93415282a3018a 0x1cfc4a2875d1252 0x34824beca8f0f3a 0x6043c98f070ebe) (w 0xbf416d82e317b2 0x2a3c4a2878912fa 0x734578821892fb 0x352406280e1029e)) (q (w 0xa8c1538257049a 0x20b426984f702d2 0x246c48a890d1d1e 0x1e7439f891f1206) (w 0xb640628c1a935f 0x8dc1048bad054a 0xb8c49249c591fe 0x15140dd89c505fa))) (q (q (w 0x244c41584d30aba 0x25f448e89191216 0x11a40428a8f135e 0x24960f68af30ea2) (w 0xbd2494c2331251 0x3c1c3af85f10a1e 0xb6405b8b728ebf 0x86c14e829908b6)) (q (w 0x11843ae80851252 0x1d7c0e282e50372 0x249415582bd0582 0x11a40f689450ef2) (w 0x25f618c8bae9253 0x17426984f5027e 0x24544868e8f105a 0x8cc10f891f1236)))) (q (q (q (w 0x11843af81c51252 0x1a7423480850372 0x1cfc4a287790c9a 0xaf415581ed0f3a) (w 0x19720dcc9250582 0x4f409f809d0196 0x1040e0805d0d66 0x71456c8545043e)) (q (w 0x3ac4269855d03be 0x1fb44898eb31056 0x22dc49089191216 0xb040dc891d10a6) (w 0x1a743a88925057a 0x7f40f6864d15e6 0x6e630e861908d2 0x39a2077c0ef0bd9))) (q (q (w 0x3ba0f6ce17035a 0x8dc6a540ef90d6 0x1d646e344698466 0x134c287855d1462) (w 0x228444f889d0b86 0x227a2f6c8a71146 0x1d7444e8dc70aba 0x171462a465d928a)) (q (w 0x13dc2af83d90032 0x164450d85ad1656 0x1f242698dc71a72 0x24544868e8f105a) (w 0x31432e891f1202 0x1cfc4a2875d0872 0x2bcc52284c10f3a 0x3c141e78d248abf))))) (q (q (q (q (w 0x143c6e38d390b22 0x25143ae889d1f22 0x24347478e3a8eb3 0x1d643afc91f122a) (w 0x62c10a814f0c42 0x13042af8bef02d2 0x8940428243049e 0x1cfc5798a4508d2)) (q (w 0xca22afc1b90f3a 0x19743af47598dda 0x157c15181691142 0x17b43ce873f01de) (w 0x6e445281b9044a 0x227c342889c81df 0x13e22afc8a31142 0x5a414f80b9168a))) (q (q (w 0x17b61398e1704c2 0xeb41a385cd18a9 0x299c3cb862d0726 0x137c44f801b0aba) (w 0x43c27b84f91436 0xa9415180c502d2 0x1e2421c850f0bda 0x157c3ce873f128a)) (q (w 0x1e247ca88a105b6 0x229416d855f128a 0x2140dc82fd114e 0x170c45140ef81de) (w 0x143c2f888a7021f 0x25143bc889d1142 0x3bc15581b913ea 0x67402086a6875b)))) (q (q (q (w 0x13dc2a185451b8e 0x99c4988a230ec6 0x3c5c09087790f02 0x15742698d5d03be) (w 0x22746a585c30a1e 0x228c4508899113e 0x43c2f84121914e 0x143c45389450ef2)) (q (w 0xb041d681fd0242 0x3bc15581b9057a 0x22940dc889d1142 0x385466540ef8372) (w 0x60415182a701c2 0x48639d8896821f 0x1d4449861707aa 0x3140708ccb00ba))) (q (q (w 0x67615182a70432 0xeb631886170d91 0x225c36483631589 0xf544498617078a) (w 0x13e42c58319079e 0x1e4439189310ec6 0x6740b483ad0f12 0x7c43fc80830f6a)) (q (w 0xbf416d810f1a96 0x157428780ef08d2 0x6e44fa88a7113e 0x31bc449410f810a) (w 0x1b240858b63091a 0x13e418c88970ff2 0x371c3ae87231262 0x15742878225042a)))))) (q (q (q (q (q (w 0x1c8c4f6419d82d2 0xeb42df878907da 0xbf416d827f0ff2 0xa8c44b8083033a) (w 0x136408782510c2e 0x229c44f855d01de 0xeb2087c1b913ea 0x371c11282fd05b6)) (q (w 0x1d74453889f0aba 0x6e408789450f12 0x22840dc889d01de 0x319c22d410f8372) (w 0x185c44b89ed07da 0x1c8c49e85f10b82 0x371c230875d0ec2 0x157428782ab12fe))) (q (q (w 0x1734254862a833b 0xf5e1eb853288d3 0x225c08583690919 0x18a423586170dce) (w 0x1c8c49e85f10bee 0xf5c2c5875d0ec2 0x157416e81530cca 0x8c441b88911132)) (q (w 0x11a41d68815033a 0x143c15587b50ff2 0x352c0ef87d70aba 0x136404282c1057a) (w 0x3be0dc810f01de 0x1ed411883d702a5 0x162c2f885cd0b9e 0x1e3c3b1893d0b1a)))) (q (q (q (w 0x352c0ef80ef0f22 0x6e444c8891106e 0x43c16082bd0556 0x6e444f855d0a1e) (w 0x6e444e81b9114e 0x20aa077c1b91142 0x3bc452410f80c6 0x338c7cb40ef8372)) (q (w 0x1ed440a885d13ea 0x33a410983c8833b 0x256c06f8f9c875b 0xeb41bd8a971506) (w 0x164469c83cf1126 0x28da1d6c2251136 0x3c5c4a183f50572 0x1d84391893d13da))) (q (q (w 0x22442ad83ad0eba 0x227428785c3106e 0xeb630d88971142 0x98c1d6867b0c55) (w 0x89411982371a96 0xeb62e1889d1142 0x4bc78b80f71285 0x1e543c78691127a)) (q (w 0xeb417e82db14c2 0x186c44b86c90216 0x1f5c40a87b5033a 0x170c3fc80ef010a) (w 0x6e444e88a11146 0x7b678f81ec81ef 0x2c7c0ae815b05d9 0x7b60f682fd0bda))))) (q (q (q (q (w 0x229c077861501ed 0x3d8c4f640f78372 0x5a414e889709f2 0x27d40e3821b0c36) (w 0x1de43918931128a 0x170c2878f17102a 0x228c44e87f91a96 0xaf415580ef010a)) (q (w 0x3dc17d81b90582 0x6e445381b91142 0x3a5a077c0ef0c2a 0x6e445240f782ba) (w 0x6c45ef40ef81de 0x6e661d8cdb1906 0xecc3d68b891031 0x34bc50d83ad904a))) (q (q (w 0x11ae1168cb888d3 0x5a416789b905f9 0x11a406282a5054e 0x13540dc8b6b1a5e) (w 0x14ce04280ef0c3a 0x12a425582df1acd 0x15743b3802116d2 0x337a010c3d50b86)) (q (w 0x8411282fd05b6 0x170c2ae819b0312 0x146c010455f87aa 0x28cc17e82250d6e) (w 0x20443d880650abe 0x217c43085c30fa6 0x1fd44388867105e 0x6e4299886d063a)))) (q (q (q (w 0x214077861d09aa 0x34b423587c88043 0x233443a882d16d6 0x187426a81b90042) (w 0x1eaa010c08501de 0x1f143e08d970252 0x8b45c8820c8253 0x1e241d6813d0252)) (q (w 0x19344a2866d0d3a 0x6e45b58d2f09aa 0xc72235c2c109aa 0x4240bf41ab8356) (w 0x19b43ae80c70196 0x251450d869b07aa 0x34b441687c90c9a 0x22e440588cd0fde))) (q (q (w 0x840d58b6b08d6 0x13540dc84ef0506 0x8604280ef0c3a 0x2d4c0bfc61f1dc5) (w 0x209c3e1864d0d3a 0x84463886f16d6 0x3bc30e84d50372 0x3e647324021810a)) (q (w 0x13540108a270582 0x674010c0ef0c3a 0x25407887e6833b 0x228c1ea8b89158e) (w 0x4f467188930252 0xeb434e867d0f12 0x11a4697864d128a 0x3c626a81b9114e)))))))) (q (q (q (q (q (q (w 0xf1402183a300b5 0x152c24081fb1512 0x33c40dc85550aa6 0x3012021c4ef066e) (w 0x20543da8ce307aa 0x2e6c44987d7158e 0x229c697864d0d3a 0xbdc078861b0086)) (q (w 0xaf416089f505f6 0x21442e819d0556 0x3ba2021c02101de 0x29c409c40f18582) (w 0x225c2e1810b0b5a 0x20c45388a30ff2 0x4a450d88148253 0x334415180c50486))) (q (q (w 0x27e410d805d05f6 0x134426a85550c36 0x3c4021818d144e 0x8445080ef0042) (w 0xf847ac8b4a8043 0x342407086c1099a 0x185c277833719e2 0x10c5c488928087)) (q (w 0x27d444f8ce30f6a 0x8430c861510ba 0x1864450808501de 0x8430c88a70042) (w 0x16ec11b853a8087 0x4a60c682a31cca 0x38542dd8f5b0551 0x4a416082fb144e)))) (q (q (q (w 0x2140108043031a 0x10fc40e402181de 0x10e41688290fe2 0x1fe444f81211125) (w 0xb0411b8e648243 0xbec70a8f5a833b 0x4a62dd81290552 0x24c093812500e5)) (q (w 0x1da434e867d16a6 0x1f1c11683d5150a 0x20244158b6b1a5e 0x135448981b91196) (w 0x229443989190c3a 0x8404280ef1242 0x1cc30c88a480e7 0x187445240738042))) (q (q (w 0x6740c6853b09aa 0x4a407780730042 0x1cc0c6819d0a76 0x2842010c08501de) (w 0x33e458f82a3047e 0x46c02140738c3a 0x72457482d904ce 0xc6436c894f006a)) (q (w 0x116c22b8b0101be 0x251c6ac846103be 0xaac15e82c105ee 0x90c05383ed00e6) (w 0x290c50585ad0b56 0x209440f8829102e 0xc745798a451046 0x8404280ab0c3a))))) (q (q (q (q (w 0xa945f28f4c80e7 0x29146978a1b018a 0x2e8c2d040ef95e6 0x4960ae823f0bc2) (w 0x8941048f970f79 0xf940928117163e 0x33e430e80ab063a 0x170c07741278042)) (q (w 0x4a62e7844881df 0x32c09482291481 0x1fac40389110f8a 0x83c07788b511f2) (w 0xa9c16d824302d2 0x31404e82fd054a 0x32e450d813d044a 0x25944e081271a5e))) (q (q (w 0x187418e864d0cda 0x1cc01080850156 0x15dc6368538813b 0x2a6c2d081170c3e) (w 0x37dc154412787ca 0xfb42d782431366 0x170c563846108b6 0x4a430f8b9a8253)) (q (w 0x49c6978a1b018a 0x27415582c105f6 0x29144b289c100e6 0x2ac30e831d15e6) (w 0x28fa039c021010a 0x25944e080730c3e 0x1ce01080ab063a 0x16b450584d30805)))) (q (q (q (w 0x228c5798a450b86 0x9cc17e8225107e 0x296c58f8e690486 0x168204ec0ab10ba) (w 0x3d5a093c13f1c36 0x143440a8127018a 0x170c56385f108c2 0x25944e089450ef2)) (q (w 0xaac17d88a310ba 0x27645380ab013a 0x39a41f2824f0ead 0x2e6c52d8b1f01de) (w 0x25944e08f53018a 0x27430d881510ba 0x35c46a540ef8156 0x3bc15e82c105f6))) (q (q (w 0x1cc0428021013a 0x23aa039c073114e 0x43c4e08caf1c16 0x2ac41587c712ca) (w 0x1cc43980211012 0x386c4f08d2e80e7 0x894659409d80ba 0x82416d8e4b0546)) (q (w 0x3be41080431ab2 0x3141128e6d0865 0x33e40778a1b1972 0x22f2077c64d0cda) (w 0x1e6c087c7fb094e 0xc641e7855b0772 0x30ec28085a10b3a 0xaac17d85f10a1a)))))) (q (q (w 0x2e6c51f85c301de 0x25943bc89c1131e 0xcdc55840ef928a 0x274077412786c6) (w 0x187426a861f1ed2 0x21401080730156 0x3be01080ab063a 0xbb422f84ff1e19)) (w 0xbf42d7827307da 0xa9415382250486 0x3145798a451972 0x1299436)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16912924735),(1,163424407602926079720237907974),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,98967590600720),(16,9298276037810879201374),(33,623994927855243746987712413726),(36,827014676888993628745944915982),(48,82209907568657337390530567),(57,623996742129907825764700520542),(62,13825851535),(63,14362787991),(64,15680295474736128458800),(65,516126),(66,9298276023517228040286),(67,68915671629080378624761991),(69,37783396492988639789695036),(72,1089998116705755302),(75,49782288485328854167423481603393675422240897410922861989472641030),(78,1085494518218088463),(84,127242468005662085500534803),(85,1974335),(100,963870934161932335),(104,117660294266966),(105,1035941169831927838),(115,12618090910408166268998),(116,9187568539678377894089),(117,12550373406),(118,6936818042713054306451),(119,5111781311526618488674087643062366),(120,1089998115900416169),(122,977390530680995974),(123,8929061902373466005673),(129,1121515614361501830),(134,76171477315289413982814254),(135,981897976853798990),(138,1990686),(139,623996742093032377854448730280),(144,4746623651378161627334682788151310),(145,132506722099376),(146,8929309613547178090665),(147,1085494518219399243),(148,1544935863905676976272506661078980109969879973129242271758),(153,103367622207080622914215958),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,194621209395299),(182,16980517096),(183,9187564044323208487091),(184,13208413748962376736809),(189,10846928735012546469894),(190,10847144907794660253702),(191,1080966722422562843),(193,1121528810917257389),(201,819750800968704134),(202,299616249482075215784021532686),(203,6936818046012461760659),(204,1035927981128999046),(209,7302553858654636807934968194465862),(215,599232499222458924788975255720),(220,74962330121229603585056975),(224,1342097980676988938),(225,1342130966025822218),(233,132506990534825),(234,837765199746654346),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(238,4787228084062333391904306187575434),(242,101167351849095),(244,7674777890850203615367),(246,3992176435376853068622050905747029985835417703),(257,117660294398038),(259,38689094494803559316799526),(260,8412557571359201657000),(277,13577348635934796931113),(292,136353804664921),(293,1378164161628233746),(302,837769598330101906),(303,1089971177462849682),(304,1089973376486105234),(310,16309420144),(311,9298262511619103187123),(323,8929197027406663696571),(324,114363102224523),(326,968375087236792467),(347,623996742093032377855119917231),(378,1035926881885814886),(388,14794739153262386675778),(398,95663820357678),(404,12027664488512367419398),(405,12027736546106405347334),(413,1040455772629491847),(427,1035947225669755014),(429,113643491664804369251631160),(430,1135044011537080521),(434,2028466291749516073564784185065478),(441,12175256455500821782538),(442,12175328513094859710474),(443,12175328519691929477130),(450,1040432681274720431),(459,8855486620551492485288),(473,131944684052510),(474,918844286824349742),(491,122407908650548009959440401),(497,9298244509316563935374),(503,2028466291749516060052333485178886),(509,75264524660127665414242487),(511,12470404365078758055954),(512,12470512451469814947858),(521,981904030141407378),(529,2028374673607142817089751238328326),(531,124523639479311455545344020),(535,1085489020795486384),(537,69823878640316744065187990),(556,9298280542513306984628),(571,1288077325875011598),(576,124806650757288),(578,1121529364296949929),(579,136903694671989),(588,128656552321179),(605,34760233285634986286137366),(606,57491443542417847953778846112267059206),(608,7505115550093248009750285254524978),(618,16242262243),(620,15705358563),(621,16242229475),(622,136355079839911),(625,2535581007851665260734022372622370),(632,127005338452137),(643,842273747645841542),(651,930969599633468175430514532391),(654,8080516174183870578843),(655,13282160193960348811304),(656,13282196222757367775272),(657,13282196226605859799080),(667,1080992019110232232),(668,1117020816129196200),(669,9150666051479267508390),(680,70730757467960454830981289),(692,284753715345052500267926495246),(696,8670987641972487217325),(701,1094495120471548039),(702,1135039063399415980),(703,1080994218401956011),(704,1135037413930541228),(705,1135039063399170220),(715,8892398111550401233038),(731,9039854957905986379926),(734,1094490720210043030),(740,1035947225669820618),(744,1139547611231748280),(747,5111781311226121239389141825085612),(752,132503769112745),(753,12550094864),(754,9150688575523980214422),(755,1135041812513849524),(756,1135043461982617785),(765,16980582641),(771,1121523865061097589),(794,9150620988537844391975),(799,139100301918376),(800,2072805),(801,134706416558269),(806,237503102304318),(810,1819525176280154224),(811,14351864145614343323654),(812,8486466158039661658246),(813,14499438098204019736582),(815,127242025229758921382625287),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,3449143),(820,255045269358192319330250965014),(821,750253926954998812306019893262),(822,3547439),(823,15237533085669964701778),(824,14315123789751604543522),(825,14499591230488700059682),(826,9298280542513306992820),(828,3481873),(831,1135044011537260713),(832,2351385),(833,3449113),(835,3547417),(836,38688983890914605919617038),(837,66801232180508277658476742),(838,3416349),(839,1990680),(841,3121439),(845,4722722301327148531729),(846,3547423),(847,14794739135668052885538),(848,14499591248083033849922),(849,1801510777770672240),(850,3187043),(852,1139547611231617208),(853,933912),(855,3252579),(856,3252563),(860,14647165200672710262850),(861,3383599),(863,1135043461781430389),(864,936862535235518598),(866,2596428235151315378489095767769102),(868,119859250700381),(869,3318087),(870,235225534455054903770786086934),(873,3547447),(876,80273610948638),(877,3318091),(878,2028448957264014187361744988487686),(879,3318097),(880,3318109),(881,14942313105852063088706),(882,1035908187906162790),(883,15052993570294320398402),(885,1089970077414260850),(887,3187019),(889,1080944184179867760),(890,431408928962895565569113830254446192842687477940678325821680270884881),(891,98967590600732),(892,111527354886069713331937294),(895,136904768684201),(896,15369683039),(901,1116972981198831736),(902,3187027),(903,1053922586415644778),(904,8117553796209653702795),(905,1139544860170559665),(906,3383639),(907,41875732793879927379801613684080050376),(908,3449175),(910,3514711),(913,3383643),(914,2842911),(915,1925144),(916,113643749955257346237980728),(917,3514715),(919,1288077325875011610),(920,4949472500775224442290482588057747),(921,118761216123083),(922,114363102478407),(923,2596373760651725951946609912168479),(925,2170450587824128617940059114618894),(927,3449191),(928,8966203114338913738887),(929,1026919682631073959),(935,868376),(936,3416427),(937,108205650081585031575036002),(938,3481963),(939,4908912639373555927299068930474130),(940,15052930516600733884422),(941,136904768684215),(945,3481969),(946,12802463769505168965646),(949,2454451367926602397904283508342822),(950,35063091988392191936053318),(951,3449203),(953,37783101309054662612598832),(955,5111781311226121239412233716981960),(958,1135041810835923124),(959,5111781311226121239412233716990152),(962,837771247530205330),(963,16308879406),(965,98967590600728),(966,1026919683100868776),(969,1053941280395296874),(971,37783101309060161110409278),(972,3383667),(973,38690238436163497690366014),(974,230906032537662),(975,28411823044005510452027406),(976,316947410474810426097557692478),(977,190773858123838),(978,38689574245281106435366974),(979,1085489020191482032),(983,76170813101879122677399614),(987,1080977165501472815),(1000,80273610948632),(1017,2454431560583041301546289728946210),(1031,1035943925054292115),(1048,783706608773414958),(1050,136904768676024),(1052,102264380407942),(1054,927840490828922958),(1056,963869287847886934),(1057,981864992377716826),(1059,576504186167091222),(1060,20771357884727134605769876034910633998),(1062,34456821063449881121734662),(1064,1026919682631098536),(1066,8486488679886492393677),(1068,1135006073687965820),(1069,1121521666105155791),(1169,487301631484064890391735115939970007236679),(1171,125359158403281),(1173,113813011112078),(1174,1612398074985767010),(1175,91276186993368266130579473),(1176,3383655),(1177,3383583),(1178,8412566580757278351528),(1179,95668988403846),(1180,138550143057983),(1181,2941215),(1182,3449209),(1183,36574286196933771584536624),(1184,21270102391349383588470439963623866382),(1185,13872496542763753201752),(1186,227057741840446),(1187,38690090862203211029659704),(1188,316949223900487379383126261798),(1189,36574286196931022469922886),(1190,3481959),(1191,316947410622438425180156444710),(1192,1697913690944749606),(1193,38690090808160015501213752),(1194,36574286196931022201487422),(1195,100617260548153),(1196,74962256293719262832951494),(1197,972895730972352647),(1198,8523422700980246069390),(1199,8412692695292820635790),(1200,1117010361103884343),(1201,316949224232528776009104212016),(1202,235304079048766),(1203,56219773401935579256709142),(1204,232751467470038633439092195342),(1205,8486430115490425069607),(1206,86441553689116418630721553),(1207,8855198355534348337206),(1208,8043712770668483002454),(1209,10551947485560401289245),(1210,936862535705477259),(1211,132506722082992),(1212,118211527385238),(1213,316946806196426614562297086022),(1214,118761684787223),(1216,837771247731761298),(1217,9335137988668561154249),(1218,1121528814205984944),(1219,132506990739663),(1220,1044962122311065775),(1221,3121523),(1222,3481935),(1223,3514703),(1224,14631485535),(1225,66526426882078),(1226,1134987379708313724),(1227,594245071879327059109264850984),(1228,1026942225773895887),(1229,1040449725382910154),(1230,139103523545288),(1231,8892317050607614156998),(1232,3481903),(1233,125358554357967),(1234,14362984543),(1235,10588710352276196474902),(1236,2810143),(1237,232759326963731768409197854742),(1238,626472622171585122908373622984),(1240,14362820631),(1241,8486326530506415587462),(1242,9187577559523492823249),(1243,38689094494803009225408526),(1245,1089973371586535523),(1246,1040432131183337622),(1247,3416445),(1248,3514655),(1249,8412539553661888675987),(1251,255042247670909128711262617617),(1252,23879015370797896071069710),(1253,14315123807345938333762),(1254,986407080079573139),(1255,824241204979908742),(1256,41875712501564385193224485663180980391),(1257,132503769120943),(1258,1121523865262686420),(1259,3383631),(1260,8486339995117822541871),(1261,3416411),(1262,34760011924705551143452694),(1263,138547123134494),(1265,15975159608053543911438),(1266,1139543211708653646),(1267,1135004421198839854),(1268,26599578080276728162492430),(1269,2744607),(1270,12765709898993713274909),(1271,9187528005075795230806),(1272,102810176348190),(1274,12483674175),(1275,113261375381550),(1276,1040432130981970062),(1277,8929260079443331440723),(1278,1085481321395232934),(1279,136354072559711),(1280,13208413754460270542886),(1281,136353267253343),(1282,136353804124255),(1284,1053905541636317214),(1285,1089999759597133854),(1286,8486484121854260568154),(1287,28411527860064937010446350),(1288,76171219020304247382417575),(1289,1085495067505434797),(1290,9150670557827942449320),(1291,134702658117778),(1292,100617059377294),(1293,4722789855321559056398),(1294,16711983288),(1295,132505715417264),(1296,1135039063399211180),(1297,3383659),(1298,309521584070648513799190675530),(1299,74962256293718160435437736),(1300,136351858475181),(1301,70730204169238078947442826),(1302,8634058125027579117706),(1303,8486484158686758821927),(1305,103915527143470),(1306,1135037413930401964),(1308,8412526040113757872262),(1309,316950433453554850310979813432),(1310,75264524642109965081100456),(1311,1288168046523809839),(1312,2170465435547780508135207559380998),(1313,1135043453391888414),(1314,3416435),(1315,16980091048),(1316,132506990542897),(1317,14020376746725965987948),(1318,1630414672786972770),(1319,460568704576340604469794693142),(1320,936862533691826311),(1321,13651153631026661179442),(1322,8633913992245169733770),(1323,9297996783847455719596),(1324,9298244482926741192873),(1325,1135039609732268201),(1326,66524279136286),(1327,1085492868750647503),(1329,13208332681418425950255),(1330,1058466322848465038),(1331,14020088508102268911676),(1332,1117027414004408500),(1333,103915594293390),(1334,96218677321870),(1335,132506722107577),(1337,6862981525172779106438),(1338,279806791001833873330267201553),(1339,1044962122311188519),(1340,9298086821201158496334),(1341,132505916866767),(1342,8412683686994054316182),(1343,8486470663288824971398),(1344,118211393167510),(1345,8412683685344585539734),(1346,13577366650333239574576),(1347,3122240455364105195389349438561857214248787978),(1348,1040449725315760270),(1349,1026942225773961416),(1350,1026942225639629000),(1351,102816686661805),(1352,1085485721589465289),(1353,113812943978638),(1354,74962293209726508034818248),(1355,125358889951436),(1356,968389382498336903),(1357,132506990534832),(1358,136904500256972),(1359,100615380688935),(1360,1026942225236975816),(1361,76171514204269013838266580),(1362,125359158419656),(1364,31435871654542306642878486),(1365,75264635363109006095352008),(1366,279805884750263087619675389990),(1367,1914089222441615402),(1368,132505044336838),(1369,132506453704913),(1370,9298280542513307254996),(1371,119310837670039),(1372,932353984919879819),(1374,136905573990569),(1375,819684822149750799),(1376,819750793317179407),(1377,10551929457416385806361),(1379,37783396492988639521259576),(1380,38689094629935189986885658),(1381,11437373169657520111647),(1382,84629271881429188815798289),(1384,136903627784342),(1385,3209985700644520189966),(1386,117651435413527),(1387,132506990739625),(1388,13356005721448725102666),(1389,1121528813870252208),(1390,104576031414278396255133725),(1391,76171219020335037466517712),(1392,129206845071506),(1393,1040449725517127830),(1394,936862535235518631),(1395,114363102093451),(1396,2089335797133173826439968242941962),(1397,4722789855321559089174),(1398,1035925232752582790),(1399,7896035226496384778374),(1401,228707009282110),(1402,8154447287659701821638),(1403,136904701575337),(1404,2596448045819939095722619451408464),(1405,38689094494807957900247062),(1406,316949223531480426020239458329),(1407,9150670531436777758895),(1408,118761685926023),(1409,114363102478471),(1410,13872784779737511657576),(1411,2914801762269296582678),(1412,233105055793214),(1413,38689574240771459292577806),(1414,132505044336775),(1415,70729023428980979902242951),(1416,8486475169637500305608),(1417,118211594469465),(1418,8486466158589753508040),(1419,1121523865061089449),(1420,75264635363109006095343816),(1421,136903963369680),(1422,14765654105),(1423,8486331036855090659496),(1424,133602676686911),(1425,15975159621799385546774),(1426,15906570445),(1427,13825204315),(1428,113643749955257345633607705),(1429,13208413754460270772294),(1431,1139543211574493391),(1432,1035883993079472151),(1433,37783212016548400826384464),(1434,8560329705974331457736),(1435,10588994098295986184221),(1436,1121530463808970968),(1437,136901479940246),(1438,1080992019110232231),(1439,9187514494833246453960),(1440,103668857429684919594041358),(1441,8486470664938361307336),(1444,70730683825120790760251596),(1445,1040450275608510671),(1446,1121528814205984976),(1448,38689094571372448489586705),(1449,10551893428619366842385),(1450,136905573990583),(1451,8634058125577939419334),(1452,9298244509318241714380),(1453,102260688543771),(1454,119858445148206),(1455,9187573055923462799573),(1456,8966158070098450620623),(1457,104576695564619044209549341),(1458,119861331779735),(1459,117659958239255),(1461,516143),(1463,127006881423399),(1464,86441553801714655652192281),(1465,792729753094414482),(1466,623997044324487282064988283088),(1467,828762948696940713),(1468,1094492920239800467),(1469,1040449725516931207),(1470,16711983320),(1473,41377109994087445669221092327994007752),(1474,119857170538634),(1475,972895731106341011),(1476,309519165923775795572653817873),(1477,118211594018951),(1479,1135041812513841332),(1481,9298249016208954138736),(1482,1135041812513890484),(1484,76171514204269013099806900),(1486,69288605738238080202272175032671887442),(1487,1035945570160394329),(1489,73148609120704910645952681),(1490,131955691249870),(1491,75264524642109967228846280),(1493,12617908281),(1494,1116996623987441784),(1497,1666466567536140370),(1498,9335174027911947329752),(1499,284758853980834210783664201807),(1500,69521315274641193637101768),(1501,118761685434451),(1502,114852675792886373922201692),(1503,114852675792886372512473117),(1504,819751900949962898),(1505,8929206035155875692742),(1506,1089999768255258822),(1507,132506990485703),(1508,13318999609771288756258),(1509,114852565094406983399596124),(1510,9298280542510018601129),(1511,62127843434526),(1512,1040450275608289415),(1513,1089975025887764626),(1514,8412683688093364576391),(1515,41875712501564385193265023557654118603),(1516,8929075413172348158118),(1518,1089990971021205705),(1520,1135039612953878729),(1523,73148055835457595490033799),(1525,136901815623856),(1526,8560329705972183711912),(1527,8929061901822569136274),(1528,9187564032779745624237),(1529,1121521666105204940),(1530,1121523315976560841),(1531,8560329705974532849870),(1532,1135041812513849523),(1533,76171514204269013838307544),(1534,623997044361412295409798979800),(1535,9298280542513911234761),(1536,9187564045425740382425),(1537,5111783787408652625982783657197736),(1539,1139547610493149365),(1540,10883876259756947619846),(1541,100066766545042),(1542,8597218682273772396691),(1543,1139547609419415733),(1544,38689906390261073732845630),(1545,968376736504135827),(1546,1612416766616059942),(1547,1121529912375042229),(1548,1135041812513849533),(1550,117109666349102),(1551,136903627743435),(1552,5111783787408652626005325860470984),(1553,116009685147786),(1554,132506990280785),(1555,10551960978765486702617),(1556,102816686669997),(1557,73450729886136926427553966),(1558,1085497268139327673),(1559,100065692762251),(1560,114363101438023),(1561,963817602411536399),(1562,74962256293718159898493070),(1563,76473745663680668939780273),(1564,76171514199765411257778348),(1565,1044962122311327951),(1566,8486479672687237652682),(1567,13208386729564038815814),(1568,1117010367546597430),(1569,1121515068766748853),(1570,8412683685340961161351),(1571,9335174029561080512725),(1572,1103507267192979656),(1573,9187564044322335940742),(1574,13651153627726985224245),(1575,8929206035155875651785),(1576,8523364151436311453843),(1577,118210788769875),(1578,247614002861602096447494873094),(1579,968382784086392978),(1580,109415461452963107158966287),(1581,819750800968704143),(1582,117659958689815),(1583,1094493471136735379),(1584,9298244509318241714379),(1585,8006855317922267128010),(1586,1058460275534569670),(1588,623997044324487280414646984908),(1589,1085495067505270953),(1594,9298244509316631068777),(1595,544759813907237043329574289551),(1596,13208332681419164295238),(1597,1089990971155439762),(1598,1040450275608486035),(1599,1040449725315375251),(1600,1139530566184034442),(1602,100067437764751),(1603,12618090910408166268950),(1604,9150670557827942441133),(1605,122407096840658888262115334),(1606,8966090515553747280019),(1607,819754099772031030),(1608,1117012562744901725),(1609,13651153631026661310546),(1610,7626810005900735780738608136896568),(1611,1085463729074946190),(1612,932356186829086859),(1613,8486322025257252274310),(1614,8633913992795529773222),(1615,1044962122311000233),(1616,1085496716772638891),(1617,1049465169229701254),(1618,1040428282691272873),(1619,851283146125410358),(1620,6936818040514165268627),(1621,614091105752709613889171071176),(1622,1121528813870170278),(1623,10551947471814895312910),(1624,7674777890848391643270),(1626,1896072624640639014),(1627,13688060625574446301264),(1629,1103514961828012178),(1630,15680799886141133815856),(1631,972895730300936330),(1632,1089998118115131558),(1634,576949579437753854169768378502),(1635,8620303888645783627377463232553007),(1636,1067478468093370536),(1637,98416425255046),(1638,16242204859),(1639,579422437386256546727319519370),(1640,1040432681274695830),(1641,788210208669253766),(1642,1914089222441812010),(1643,69823804979453883109982342),(1644,968391031765778567),(1645,1040455773166624934),(1646,599232499111764944048062873734),(1648,13651113095330943262802),(1649,131953877983279),(1650,343046002986612181501834276447680315646151),(1651,15369437304),(1652,1062978720112394410),(1653,1794072),(1654,12214550582),(1655,1878064824006098994),(1656,125908511481958),(1657,15436832870),(1658,8412692696942356586638),(1659,936862535705018507),(1660,132503702012077),(1661,1044962121573064870),(1662,932341891634380939),(1663,128107534688406),(1664,136905573990589),(1665,599232499111764944048062873743),(1666,127008760782983),(1669,70729798237268071574225031),(1670,1089999768187879590),(1671,1121528813870399654),(1672,1022436975872401546),(1673,277328795044833386145847509058),(1674,16980525283),(1675,9335092958170114023623),(1676,1053969319686791334),(1677,1053963823470960778),(1678,1049465171377447046),(1679,4908912641791702827025147188592790),(1680,114852675792886373922201660),(1681,16616688715103144019930474951534026758),(1683,13651113095330943262770),(1684,1121528814205796553),(1685,72544146377539579370864806),(1686,5301985295),(1687,13824811023),(1688,113261375111214),(1689,136903761969247),(1690,38689094494807406533615630),(1691,12322888959833724805134),(1692,111225898279992691517685777),(1693,1121523315976298665),(1694,1139543210835968173),(1695,38689426680315922522431502),(1696,12617969311018801094687),(1697,6774919088359350094984720541106190),(1698,19948973322278186973741062),(1699,1026919682966675591),(1700,8412526043962652614802),(1701,102266662387880),(1702,1000293334364073782189368819741),(1703,227808473242741080245412249614),(1704,8412526042313250930856),(1705,12483739711),(1706,1026922981702860968),(1707,56826413423925238221193362),(1708,98967590600734),(1709,2535581007247460636867287574519822),(1711,68915745429567472613580967),(1713,9298244509318241452204),(1714,851283145722814630),(1716,8523413693231168536710),(1717,101716571013289),(1718,6862977020473640075402),(1719,9335169526511208620205),(1720,9150670557278186635437),(1721,1121514518809747640),(1722,14497218653),(1723,9150634525731381903510),(1724,1085495068847669424),(1725,846777896760860839),(1727,12322906976431257542726),(1728,623997044324487282614945054891),(1729,101716571005070),(1731,1121521663957368967),(1732,824254950485901447),(1733,8892294512816187367510),(1734,8412683687543608770707),(1735,1067478470576758987),(1736,73146875099735434166681735),(1737,9298248997517256466510),(1739,1135040155125456912),(1740,56826413405907541311045770),(1741,963870387493060671),(1742,56826413423925238221193367),(1743,8486321992267675230262),(1744,68915671597550781978534031),(1745,129206979223647),(1746,102816552026166),(1747,138553297944777),(1748,24846642980786600741089406530492738447876611489798),(1749,102816551747638),(1750,70730683680984159992774825),(1751,1121528813870244016),(1752,1053911039865626654),(1753,30225396227355194209665034),(1754,972895731106365586),(1755,1040455770549117063),(1756,127558852501670),(1757,96768768532615),(1758,139104932790453),(1759,9187577558973266985127),(1760,623997044361407791257462669479),(1761,136905506881717),(1762,1053944579802652841),(1764,139100771778736),(1767,1139547607473193129),(1768,1085492869287575764),(1769,2072606),(1770,1089973374472478783),(1771,981843547941068830),(1772,12765628834750780792858),(1773,7637780809464317075622),(1774,1103507267193020623),(1775,6937153602757642903437406078885910),(1776,117570471175457090184601610),(1777,2596457948433337635110013647847494),(1778,4908912642396202648349303235002568),(1779,16309207135),(1780,132503299317935),(1781,1139542659402473646),(1782,16617053857904990317674203731435069449),(1783,1121499123834814637),(1784,4746653366473757432139193024839814),(1785,136901480038566),(1786,136351924822103),(1788,1117024664621293736),(1790,995415928669397190),(1791,131955691233486),(1792,86744375574962615928217629),(1793,9298212923638247186507),(1794,1103483076057931942),(1795,9187451444436852465814),(1796,2170445636063934506369618433753105),(1797,16644792440),(1799,8597218685024632193230),(1800,139100570378413),(1801,596756015381968140324941717672),(1802,96768768655499),(1803,8929061902373466046630),(1804,1049465169229701263),(1805,132505177284623),(1806,1026941675816779983),(1807,5838921751),(1808,1121528813668868272),(1809,16980295775),(1810,128104850071694),(1811,8634058125027780444298),(1812,9298280541963685331113),(1813,891425031574052344718489354278),(1814,12483518599),(1815,1085467577835462710),(1816,927841582420713487),(1817,1026942225773961431),(1818,102258272624663),(1819,102266795450391),(1820,1002761658176755697778466242579),(1821,13208386729564038815782),(1822,153825742750172195952898288667683769876514),(1823,1116996073896149165),(1824,128106460790951),(1825,10588710347877613125646),(1826,139100503318704),(1827,76472970630178407433207976),(1828,8744810635517526139046),(1829,103366375415984),(1830,8892389103801457828006),(1831,70428415458710739180142726),(1832,111225787635561995961163824),(1833,1121530462936334519),(1835,41875570509840065254837174078568734918),(1836,9187564045425740382392),(1837,108202698242195238399959087),(1838,96768768458791),(1839,96768767614991),(1840,1058457524674879630),(1841,122406174417886809864421391),(1842,1040432681274704047),(1843,9150404784419448447030),(1844,599232499111769452597506064552),(1845,623997044361407791257462661287),(1846,16175112368),(1847,9298194954321929101383),(1848,13651108587333000773682),(1849,626472924366146514227314466984),(1850,69521204589668203077222534),(1851,136901815558313),(1854,1010267275345448851108805279782),(1856,1067455378080784550),(1857,75264635363083714307678375),(1858,4746653365566915461945481910894726),(1859,69521130766643865874161798),(1860,75264635363083714307678358),(1861,792729752087707787),(1862,16242204843),(1863,9298276032309361516649),(1864,82209907541635740163252238),(1865,981897982156300431),(1866,114852565058373786857340957),(1868,9187564044322940010673),(1869,9334890271995076182182),(1870,1121530463808970936),(1871,111830250545370408986271794),(1872,932341339932188702),(1874,828762948898177171),(1875,1121523862846480534),(1876,75264229273503114548084790),(1877,9150675058121249792105),(1878,1026919682966675598),(1880,1116991675178483832),(1882,16309338339),(1883,9298122849998177460310),(1884,9298249001915302977622),(1885,13355924648408021327914),(1886,1540348726613663766),(1887,8892172917825204510886),(1888,932341341543014539),(1889,9298244508215709925548),(1890,828762948696924329),(1891,132503500611645),(1892,76171219020334484220641449),(1893,108202661326189092844003375),(1894,1121528813870096557),(1895,932341341542989959),(1896,50029859659792),(1897,104576695600647841765384221),(1898,1002758937318736161087940681743),(1899,9298262516566905512115),(1900,9187568541327712297144),(1901,86441664446150301964296214),(1902,100949475365900790123339790),(1903,8412697181297912905883),(1904,828762946549137542),(1905,1080983764852793371),(1906,264946977058585755172072562702),(1907,12802450248807460610062),(1909,1134973634403524632),(1910,1121528813870317752),(1911,8043744286519219970071),(1912,136128068440738034159215693611858126782470),(1913,8966158054153451397289),(1914,15827716276895827075086),(1915,75264524637584925044097192),(1916,14631002247),(1917,1139547609419653304),(1918,614091408094853985887965339798),(1919,623997043402050974995499638963),(1920,8523413693231168274471),(1921,1035858154019414046),(1922,8855491110951476633678),(1923,1080962878159519856),(1924,9298244509318241558704),(1925,1121529913448792245),(1926,132506721910957),(1927,12765628834200420605963),(1928,1026919682966642856),(1929,108203104088588605979025455),(1930,1053910490579599466),(1932,130875074833803194793148430),(1933,10552519497139372679182),(1934,309517351944682999927846182926),(1935,131953543487662),(1936,111230473072524620821037086),(1937,14352080346988189212690),(1938,963817604559265807),(1939,139104395657389),(1941,981883686357368922),(1942,1116958684124274711),(1943,1139547609419407541),(1944,102257735753743),(1947,708177872398490293634374950943),(1949,57495885682309351437549468006115303450),(1950,9298240005716868702286),(1952,8929075414271926919334),(1954,2170450588126765901230380582912014),(1955,6789212565475876470904),(1956,255042247670909145754028417038),(1957,1103500120501665942),(1959,69823804979456082334638231),(1960,91282754655763501980893198),(1961,86445058714613858932350998),(1962,596757829619378413292138127536),(1965,1022435325195247754),(1966,9298280542513306984598),(1972,1090003616478453929),(1973,102816686694576),(1974,74055635715979087561023695),(1975,1040450275608486038),(1976,136351992184938),(1977,569521333595312034896233693334),(1979,8486349051803691532462),(1980,69823878775441777262977166),(1981,1135039612953878697),(1982,69823804979454434543714478),(1984,1121529913448792243),(1985,1080994214576505000),(1986,15827824379233628250134),(1987,119859249930267),(1988,86446239720583335254417422),(1989,1121528813870317751),(1990,9187582062569740214446),(1991,5111783787408652625982233968566452),(1993,626472622208528151751675011222),(1997,1085469776858718380),(1999,66196326490279354777616518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c0cec4051af1 0x17c473684610a1a 0x4a415582fb128e 0x170c40a8a1b018a) (w 0x2ac4a28779013a 0x4a645386211146 0x4a430d8f891029 0x27405589651382)) (q (w 0xcdc1f28f7c8253 0x1cc09480848357 0x3be077885d0042 0x2d8c24681271195) (w 0x42c657869513b6 0x187c48988eb1922 0x27445288090c3a 0x248443980ab1056))) (q (q (w 0x84039808501de 0x12c45f0831680e7 0x2962077c61b095e 0x1ed2094c15d0582) (w 0x72644b87f912da 0x8405589651382 0x186442e8617102a 0x49c449407380e6)) (q (w 0x1a544ed8b63091a 0x1fe444f81c90216 0x49e45388970d92 0xbdc49a82cf1d89) (w 0x1cc11d8e6d15fe 0x67453f42298042 0x62c14e89d11dfa 0x175c15b8e490aee)))) (q (q (q (w 0x4a450a8e6d0c42 0x10c415419d8476 0xa9416d80c51436 0x37a415e8e4b00ba) (w 0x35c42a78d51043e 0x2854055819d0c36 0x1cc11d8e6d0252 0x10e11480850042)) (q (w 0x16fa0cec2c101ed 0x25e418b84071e96 0xa7414c8d770b42 0xb0464485771c92) (w 0x186408684d90bae 0x7f404280430c2a 0x84039823b1cda 0x336c682807a8087))) (q (q (w 0x103c628410d9d1a 0x4343a0814d00f6 0x63410d82211c2a 0x84039823b0086) (w 0x10e3098021810a 0x1844039c1c91029 0x844fa89651382 0x2c7a042c04310ba)) (q (w 0x25343a9410d96ee 0x4cc25d871b0486 0x228c2698611112e 0x726450850f113e) (w 0x13dc05f80150845 0x2b3407f81010896 0x77c34387151262 0x17dc6aa87830ef2))))) (q (q (q (q (w 0x72415582bd0582 0x1f5c4d882490f6a 0x227c269850f0ff2 0x228444c8837113a) (w 0x229444d88951146 0x7f402180210506 0x2d040994015810a 0x8430780148267)) (q (w 0x13ea00ac0210c1a 0xfb418c85b1153e 0x1e320e4c45b08ba 0xd460442299c22) (w 0x3fc41c817b017a 0x31407080df159a 0x2cac27b81c9003e 0x1de434389310f32))) (q (q (w 0x143c14185f70f06 0x268a0bdc8371122 0x267426787130bbe 0x32c04b41c9989e) (w 0x224c1ea86f5018e 0x391411286110392 0xaac15c8e111a96 0x143c0ce81fd02f6)) (q (w 0x20dc44888991136 0x183c44f88a309a6 0xbac2bc8644812f 0x3b82063cd4b14d2) (w 0x38406f845312ea 0x273c10a8cf682f7 0x5ec6ea82a71386 0x19437c8d388573)))) (q (q (q (w 0x5a465a43a387aa 0x5ec15c82a70f3a 0x184444b83a31126 0x31c15e8e45044a) (w 0x25c26684c9152e 0x20543fc87b509a6 0x226c451889f0fae 0x143c010860f033a)) (q (w 0x10c0428015113a 0x31e0b48a54812f 0x183402180971149 0xa7453940978042) (w 0x25ea0bdc0e101be 0x117432283190ab6 0x3844119817b0bca 0x134c0ce8d4b05d6))) (q (q (w 0x5ee307889f1146 0xf3c0bd81c91c89 0x1844627899d099e 0x39140bd41c99136) (w 0xe8c6a78225093a 0x184444b810b06d6 0x1943fc860f113e 0x72444983d5102a)) (q (w 0x21400a809708c2 0x5ee02187b50042 0xae653a8611112d 0x1ed40e4889302f6) (w 0x118444f88150ff2 0x21400a860f012e 0x229428780430042 0x843068043113a)))))) (q (q (q (q (q (w 0x205200ac0431142 0x3247c980c512ce 0x8430680ab10ba 0x354204bc043002a) (w 0x39b4722860d033a 0x5404b823b1ade 0x224a00ac0210086 0x20543fc87b50572)) (q (w 0x13540dc88a1113e 0x27d401080150c1e 0x1834021885d0192 0x67451340438042) (w 0x10c306861309aa 0x10e01080150c1e 0x34f401383c100f5 0x35442858e150442))) (q (q (w 0x21411d818d1c8a 0x5b47b484d509d2 0x5430780430c1a 0x95c14640158042) (w 0x10e0e288508043 0x399412b824d1a91 0xa32042c18d0546 0x37c4e6409784b6)) (q (w 0xf240fb8a208193 0xe0c03a821f19d2 0x2e45f7417b83a2 0x184c450419d8552) (w 0xae619088c88393 0x105c18684291ce9 0xeb6309891e8747 0x39c2201c61311bd)))) (q (q (q (w 0xae4484442387ee 0x337215ccc870896 0xe8c53f443f8016 0xf242cb85588747) (w 0x7460e8838300ea 0x2a52224c9ad062d 0xf141858313073a 0xf7c224446996ae)) (q (w 0x9cc322446b8622 0x86a28dc26104ea 0x2272299c2390302 0x297c1e2454b89a6) (w 0x13c02386588abf 0x20946ec88188af3 0x16ee2698eba8b2f 0x29522e6c60f1225))) (q (q (w 0x187c30d8bef0046 0x173e00380050c2e 0x173a2f2c47517a1 0x130c44a45cf8316) (w 0x18a630f85ed902a 0x235a318c02d1459 0x2a7232cc8250986 0x1844610465d86f2)) (q (w 0xcd418b84b11ba2 0x15ec22e8b7d080a 0x38423a85e508b6 0x15ee4c883358c52) (w 0x2c9c40e84c51179 0x11d422e83390bcb 0xcd619a857b01c2 0x10ee21d84410ed9))))) (q (q (q (q (w 0xf1a220c55d127d 0x1e022bdc3791a06 0x250c269855d198e 0x23dc48186bf0a1e) (w 0x23fc47888f311f6 0x11843238a97076a 0x19ec1ee857a8cf7 0x2a0430b8335000e)) (q (w 0x18a4070833908ba 0x15ec0c58d0a8af7 0x1314460457b800a 0x10145ea467b9042) (w 0x19f654b8b0108ba 0x1a1641184c51185 0x364c46687b70881 0x205426288c5118e))) (q (q (w 0x347c580444188c2 0xcd450180e10882 0x15ec6c889f70d0a 0x18a407080070c22) (w 0x290c69344418c2e 0x231a2bdc829104a 0x10a343c827098a 0x10e11082230366)) (q (w 0x2c32220c61f0881 0x18a40708a99092e 0x1f3426287da8d23 0x15ec26288928d4f) (w 0x83412186bd148a 0x192c17d8d2f054a 0x61c6bb8977044a 0x1a140038bef02d2)))) (q (q (q (w 0x19f419a86170c22 0x27dc314867b01c2 0x173c30f84410d22 0xcf42058d0c830f) (w 0x18a40c3819116f6 0xcd64c881878c36 0x208a205c4bf112d 0x2a62220c8e3097e)) (q (w 0x15ee19a80e10b7a 0x16f647684bf1059 0x2a642bd802519e9 0xcd4070833908ba) (w 0x33640038a99082e 0xcd407081870bca 0x208425f88e0866b 0x61e0c383350af7))) (q (q (w 0x233219ac00717cd 0x210a2e7c82d098a 0x209a33ec6d9097e 0xf12348c8e7097e) (w 0x11bc22986b79346 0x1b6602583ca8d7b 0x1f32205c40b1029 0x1ada37ac7df097e)) (q (w 0x115436c840708aa 0x102a35bc4071346 0x1c4e30b86f98c32 0x17a238ac99d099d) (w 0x25c2df847508de 0x25e12d840f18be 0x208c4148a25104d 0x23542618822881f))))))) (q (q (q (q (q (q (w 0x236426188268bd3 0x1de4221866e8e83 0x290c21d89431296 0x130c28788291416) (w 0x29f221dc659140a 0x2c4a221ca811b1a 0x33842f7831907da 0x24c43cc893d1656)) (q (w 0x134c32387890f1e 0x12fc47444c38a1e 0x1a442208a25081e 0x239425f8824881f) (w 0x19be25f87ba8cb3 0x23fc3a9c4c31795 0x23ec47989030d7e 0x1d9e478875f91ee))) (q (q (w 0x1afc47f84c30c55 0x240c2ae88fb0c8e 0x1e4626288c88987 0x1fd641284c51189) (w 0x33823c8c7911051 0x2ee4610481187da 0x1d4e2e18752902f 0x191c315898b19c1)) (q (w 0x17c415581ec9043 0x1e3c0f6c931127a 0x1c4c323862b0f12 0x11cc627482f8a1e) (w 0x20464088456907f 0x210e47484bf1051 0x219e62389a30e29 0x17a43a0843b1129)))) (q (q (q (w 0x184430d861f0e26 0xd6c05a89568877 0x24c40238779139e 0xc642278b2b0936) (w 0xde41e486bd078a 0x240c48f8a9709a6 0x184430d8187122a 0x5a44a445e988c2)) (q (w 0x2d415282a90556 0x113c24d8047139e 0xf2435e83c50632 0x61c3238a9706f2) (w 0x30c44a5474188c2 0x1afc2698a2510d7 0x1d04439c8fb11e6 0x1184308861b0bd2))) (q (q (w 0x157457c45e98a1e 0x191c47989030d7e 0xf3c4d186bf8a1e 0x1184308861b0bd2) (w 0x17a630f88a508de 0x2a2c481887311fd 0x184430d85e9098e 0x17ca2f4c47308c2)) (q (w 0xaa4155816912a2 0x11c4e780b5054a 0x1af418c844f18ee 0x2a5c1bc83c9078a) (w 0x268c23081870c8e 0x2e4c48b84d31516 0x17a447b8919121e 0x11cc23786110c36))))) (q (q (q (q (w 0x17a621d871319e6 0x8943a0c21f1839 0x1d7409b859100c6 0x2cac3a289310d3a) (w 0x20b448f87c909a6 0x21ce287864b0c8e 0x21cc2ae89bb12f5 0x1d02439c50f0c8e)) (q (w 0x1d063238225045a 0x88c09b80631839 0x2ab43b481690d3a 0x20943e087410b22) (w 0x192c323850f10e6 0x2284308861b0c3e 0x126c082811d009a 0x31418c83bd0782))) (q (q (w 0x1c4c202845b08ae 0xf3c21d80c90c3e 0x226c4d185e9099e 0x32630f85e9099e) (w 0x115c196875f062d 0x127425884af0926 0x229208ec6110c36 0x187c389811d0192)) (q (w 0x326679843b0bd2 0x252c51283af1125 0x4762e184d308c2 0x1d7418c87991021) (w 0x133c1e7858b12f6 0x1d4c2ae849d023a 0x280c28784d30b86 0x1a1c3fa87910b9e)))) (q (q (q (w 0x191c21d80c90d0a 0x184430d861f0e26 0x17741618f8e8193 0x2df41f089a31632) (w 0x1c4c31484751636 0x47606486110c3e 0x268c54e8e4f1545 0x2df467241378e02)) (q (w 0x125409b847508ae 0x47425884af0926 0x3243088713030e 0x4de3088816823b) (w 0x133c1d7c4931c1d 0x4dc186835d1546 0x4744d2867b1a66 0x32638986110192))) (q (q (w 0xa940b482ab0ed5 0x2d9420b80b9033a 0x47623784610a1e 0x25d422f80df0cf9) (w 0x4de2f28991030e 0xbe410f807316b9 0xf0c2a486450376 0x17943258363073a)) (q (w 0x1e407b82288877 0x3de15289cf049e 0xf2407b8075087d 0x1de41ad82ab0876) (w 0x1cf4498869d0ea2 0x252c59585c10e8a 0x268c09b831908a6 0x15ec2f28187152e)))))) (q (q (q (q (q (w 0x134c08e846f08c2 0x184c421860f0cb2 0x196207bc9910882 0xfb42278ce118ca) (w 0x3a08ec5e51322 0x61c03c85710582 0x9c45f783c90016 0xa9c154861d06f6)) (q (w 0x280426981690cb2 0x4dc18c84531296 0x1de44988799023a 0x3dc2de85c30bde) (w 0x11842378a971346 0x17944c884db0c8e 0x110428788430af6 0x476064840a81ef))) (q (q (w 0x184c20541378c26 0x39a449e8b048453 0x162c0b0815b0ec2 0x24dc674855b0b06) (w 0x18841c1817b079a 0x110428781870c8e 0x3dc26783dd079e 0x16f42e185e50d22)) (q (w 0x1c4c0648843026e 0x157465b8ce086b7 0x115466e443b8c8e 0x196430e817b06b6) (w 0xfb4204867d0876 0xf3c220850f1322 0x1a4407b84cf1346 0x170c2bd81870bca)))) (q (q (q (w 0x32442181370b7a 0x19bc1d9435b8e26 0x1d8221dc691045a 0x10ec2c8875d03da) (w 0x191c310817b16ba 0x133c1e784410a1e 0x4dc2de85c30bca 0x61c06f867d1086)) (q (w 0x1a4407b835b08b6 0x7b606489910e26 0x187432c84d31bc5 0xd6c22b831903da) (w 0x133c1e781370b7a 0x210c4c8864701ee 0x1104348850f0e26 0x85c67440f78192))) (q (q (w 0x37c4078b25033a 0x10ac57083c9062e 0x20ba09bc61d1542 0xe0c0bd8ce90ab6) (w 0x116c06f867d0512 0x187426485c3026e 0x16f424e87530cb2 0x20fc0c380f7133a)) (q (w 0x1794348857b1086 0x1c4c06489910882 0x7b634e8072833b 0x2d7421d85910ed2) (w 0x116c06f867d02f6 0x6741e789a30856 0x1d4c32c861d0992 0x3dc24e899d0b7a))))) (q (q (q (q (w 0x110432586470a1e 0x20fc421857b0d22 0x32438989910bca 0x32f467440f7830e) (w 0x25ec2868458833b 0x187432c84d30aba 0x115c1e78319023a 0x10d421685dd1636)) (q (w 0x2c6443385bd1842 0x20fc07b89ff08ea 0x1794348857b1086 0x191c06489910882) (w 0xd741f540c98e26 0x17246d18bd681ef 0xf9442a8701153a 0x2d6468e899f1322))) (q (q (w 0x264442a861b0c22 0x47606483e5030e 0xd6e23784730891 0xfae3bb84e918c1) (w 0xc5c548832d15e9 0x2d64274877e887f 0xf9423a835a8893 0x115c35b867c8b07)) (q (w 0x2a041968c4f01be 0x3241f285830e2a 0x17260c3857b023a 0xcb454a83a50891) (w 0x8542eb45e988d2 0x273c05a89b30552 0x113c2bb8c77008e 0x2ac41e486bd152a)))) (q (q (q (w 0x11241f583130962 0xf940c3847508e6 0x186c30f811d0192 0x13a418b42a98c22) (w 0x12bc24a8b591522 0x18441548a7b0962 0x47406483e50c36 0x9440948f728553)) (q (w 0xb0409244498c32 0x11243108209024b 0x25c09244499366 0x1d411d867d022e) (w 0x13642bb85c90892 0xe7435e83c90ada 0x11d41f28473152a 0xaa42bd80c9152e))) (q (q (w 0x394a04bc11d030e 0x15ec53d84b9086a 0x37cc0b78a16824b 0x16d45fc444996aa) (w 0x2c942cf8b551d32 0x17a456f81250622 0x17242bd811d07ca 0x32404b8a7b0552)) (q (w 0x18ac0f68794824b 0x10d472989ff0b86 0x2d742ad856d0972 0xa241c181d10ab2) (w 0x4dc22d80df0cfa 0x187426d883f1086 0x29ec24e81250c2a 0x15ec2e485bd012e)))))))) (q (q (q (q (q (q (q (w 0x192c323811d0552 0x25e06483e5030e 0x2252064c6131129 0x13ac2cd411d8c3a) (w 0x131440a412589d2 0x187c04b81379126 0x126a04bc0970bca 0x26420e8c38115ce)) (q (w 0x10540e841ed8c52 0x13544c480790016 0x32fc0a88cda8553 0x2de220ac33718fa) (w 0x172626a81511eb6 0x256466d818d0355 0x11cc54b8c650b92 0xf2c025841508ea))) (q (q (w 0x61c678899b066e 0x6ae0f6809709de 0x179409bc61f026d 0x17220d5c1ab0b93) (w 0x268a2ebc1ab07ca 0x6e423a8b4b080a 0x175c0d5861b09aa 0x172404b84ef19e2)) (q (w 0x6e47a786048cdf 0x2dbc2c846b79696 0x1dc43368763041a 0x25c32586470eea) (w 0x27fa35ec1ab079e 0x1af42d585c31ca6 0x326402e8b5d0876 0x134426a85531512)))) (q (q (q (w 0x105422e83ed0d6e 0x16f454b8b4b1eda 0xcdc33786911086 0x175c277818719e2) (w 0x6ac2e483dd012e 0x10145a5418783da 0x6ac1ee89a3152e 0x172404b84ef19e2)) (q (w 0x3db468a86b683db 0xcdc0f68a9708ba 0x175c04b84ef19e2 0x61c0d585c907ba) (w 0x2d820c3c1871c46 0x13bc67889a3152e 0x6ac2e483dd012e 0x25e0c38de7030e))) (q (q (w 0x25c40984c510f5 0x2c0578cce830f 0x7b62868a768357 0x13160c382b50d4d) (w 0x1e22e4c379152d 0x1f9a15bc2ab056e 0x3344a045d7819a 0x22943eb82b70b86)) (q (w 0x191c43b88a3102a 0x187c30880970c96 0x229c082805d0c36 0x187c30881d10936) (w 0x113c09b83c9161a 0x4942e4899b078a 0x74623a8461026e 0x1e0c02e810513c5))))) (q (q (q (q (w 0x3342fb83c90936 0x222c48e85c9056a 0x23ec3f588291d56 0x25c3258647122e) (w 0xade23a8461026e 0x170c1e283191295 0x229445085c909a6 0x187c44d889d113e)) (q (w 0x4dc0dc82b708c2 0x74423a861b09aa 0x74630f8611114e 0x4dc0e8849718c5) (w 0x23fa0e8c61f0bda 0x268c47888f70d7e 0x135423a846f0372 0x17b41f283cf08c2))) (q (q (w 0x187c308813703a2 0x2bc6da41d18c36 0x115c1de849b056f 0x133c04b840508b6) (w 0x268a227c1d1026e 0x133c30f844f1136 0x126a09bc13703a2 0x4dc2f641d1815e)) (q (w 0x32142cf41378c3e 0x336c7bc8b49073a 0x12fc43f444f9336 0x36ca24bc0971026) (w 0x150c02084e102ea 0x91427a84fb0c5a 0xc642ad81710a8a 0x11a454a84d31a4e)))) (q (q (q (w 0x1e644df844f0882 0x1de43bd89311446 0x11cc37a82b50be6 0x191c53d846108de) (w 0x15ec2f28991012e 0x210c4ff85c3092e 0x10626a81370cb2 0x170c2f2886b081d)) (q (w 0x210c22084d30d22 0x264402081b9163a 0x4dc32c89ff0bca 0x145c693404189aa) (w 0x24c43cc893d09ee 0x134c2c5875d0ec2 0x6e42ae84410a1e 0x1041e783e50d22))) (q (q (w 0x2644323865909aa 0x27fc2e184970bca 0x2a5a020c1371086 0x15b454b440f86f6) (w 0x11cc207899b152a 0x256c20a444f94f6 0x12fe4cd8383081e 0x153c49f82250435)) (q (w 0x5a402c83a70ab6 0x24c41e283191402 0x1d42b889430ef2 0x28040ba8b5d0792) (w 0x1de418c8931152e 0x11842078943078a 0x179424b857b1322 0x12fc22084db099e)))))) (q (q (q (q (q (w 0x17944c8844f0d22 0x210c4ff85c30af6 0x103e09b85bd0082 0x12fe2bd8a971321) (w 0x25c28bc02301c5 0x179419b845d18fa 0x143459445719322 0x191c65f85090dea)) (q (w 0x26442f28337092e 0x15c454445c9897e 0x1e643bc85c90706 0x2d2c26883ed0b56) (w 0x27fc42189910372 0x15c609b84bf0bca 0x172624b82b50de9 0x115c14a83c11cb9))) (q (q (w 0x192c2218409018a 0x3362221c9a307ba 0x268c221814d1b76 0x5ee1f28ce902f6) (w 0x2d740bd83bf1cc1 0x16442ad82250876 0x1e0436987630b16 0x191c2e485f10f06)) (q (w 0x12fc24b857b1322 0xf742b884410a1e 0x16f42e18041079e 0xf9434889ff1086) (w 0x10609b85e5081e 0x31f466d8c0b08b9 0x11d42f28097066e 0x10c5ae417b9322)))) (q (q (q (w 0x125c2bd816902ea 0x103e3258668877f 0xaac20783bf0c41 0xf044bd850d0c12) (w 0x29f422b80c50632 0x2aac269842d0bba 0x13542ae817b0882 0x125c42186470cb2)) (q (w 0xf741e7835d0b7a 0x264423a89a30d22 0x2a221dfc5e50af6 0x117407180230aa6) (w 0x25c19b8c7d02f6 0x5ee2f2899108ea 0x2d740ba843b1559 0x179428683971c4a))) (q (q (w 0x103e2208691092e 0x1b3436781bb0339 0x191c0ba843b052a 0x110434884970c96) (w 0x71c6c18850833b 0xaac0ce8b5d1936 0x15ec04b840f0c12 0xf041de899108ea)) (q (w 0x115c58080c50632 0x2aac21685dd14fa 0xf744d183bf02f6 0x2c6c1ae8a7b079e) (w 0x17944c8804108ea 0x4dc11481370af6 0x317209bc6170083 0x1be4020417b9c3e))))) (q (q (q (q (w 0xdf420a4041826e 0x105209bc99b1692 0x6764ad899b0706 0x14ac2ae88210d09) (w 0x182434383ed0b82 0x280c5ff8d730c0a 0x1e44020849d098a 0x17c2114c2ab0b9e)) (q (w 0x1b4c49e829503da 0x2f2c06287950f1e 0x2f84199868708ba 0x10424e864b0c8e) (w 0x173c2e187f5030e 0x12cc7078b58830f 0x104258867b152e 0x1de463a85f083db))) (q (q (w 0x7b41f68ce10f32 0x127432387530d0e 0x12cc2e785c30962 0x61c3fa86850082) (w 0x2a5c25783170966 0x61e02084b10cf6 0x280c551852b075d 0x8a426a8791030e)) (q (w 0x2a5c25783170fea 0x10425984b10cf6 0x49471941878c36 0x12c4092843f03db) (w 0x130c4784229895e 0x145c1e3433391e6 0x2a0422b840d0922 0xc5a1bec317065a)))) (q (q (q (w 0xebe23a847311fe 0x6e44cd837f09a9 0x12743b38a96877b 0x11d402084b10966) (w 0x11d40f683bd0c36 0x1a2a0f6c041030e 0x2df419943bd866e 0xef430d837d11ee)) (q (w 0x12cc24e80970452 0x61c0f684af0962 0x37f20c3c6170082 0x12c418b8355098e) (w 0x61c33d8041095e 0x186c261879283db 0x58c47b8b7d19e2 0x12744cc816502be))) (q (q (w 0x7b41f284c70966 0x18a430b81870082 0x7b624883c6830f 0x17a44cd839b1691) (w 0x17944c8804107ca 0x1102114c1870af6 0x8a434881b90ea6 0x27fc24e865909aa)) (q (w 0x20fc4ce85bd1086 0x1042bd89910bca 0x18742054229830e 0x61c37c8229030e) (w 0x84c076867c8453 0x102c1068b5d00ea 0x291422d8d27050a 0xfb402e82250cda))))))) (q (q (q (q (q (q (w 0xf242cf87450e7a 0xe9413a84f50eda 0xc5c2f383190736 0x170432184351786) (w 0x125c32582ab0c0a 0x210c26985e512b6 0x8a423a8bfb0a1a 0x61c2bd899d1322)) (q (w 0x292410640ed8082 0xf2418b805d074a 0x31422d8aa10856 0x1d1433686d3052a) (w 0x104325817509ee 0x11d424b857b0bca 0xcce0c389910452 0x27f42c0823b0b3d))) (q (q (w 0x17942bd8041133a 0x3b41998b5d030e 0x1964220884309a6 0x26745fd8ca30a1a) (w 0x256c09b80410af6 0x26442f2822908ea 0x2aaa076c097030e 0x267407683338e2e)) (q (w 0x256c09b80410af6 0x26442f2822908ea 0x3b60c386f9030e 0x18742ac828903a9) (w 0xc5c0b0839b074a 0x156209bc4350bce 0xe6c1d283c9126e 0x31418c8aa883ab)))) (q (q (q (w 0xc5c215845b08ae 0x4dc30282ab03aa 0x11044ad849716ba 0x1794076819d09b6) (w 0x8a423a8bfb0a1a 0x61c2bd899d1322 0x8ec72641d58082 0x25c5fd8ca303aa)) (q (w 0x6742bd8041133a 0x11d42f280ed12b6 0x18540c389910452 0x185461041d581da) (w 0x6740ea8aab086a 0x1794020899d01da 0x61c4c884750af6 0x256c07140ed8452))) (q (q (w 0x3b46278c8d1502 0x8a423a85e5012e 0x2aaa04bc1871322 0x3b621584351696) (w 0x25c1f283e11346 0x17942bd822908ea 0x10602081871322 0x229a04bc4670fb5)) (q (w 0x55429d41878c32 0x11846ba41558296 0x40405f8dec833b 0x306468041d581fe) (w 0xdf62928bf68453 0x140c1d2c1ad1c51 0x2cfa1deca3d0a4a 0xefe23a8b5f080e))))) (q (q (q (q (w 0xf7621584350b7d 0x3b623a8b7d01d9 0xf32203c1cd1935 0x187c44f440b8716) (w 0x10ee30f889a881f 0x115a21fc61f114d 0x187c450444186aa 0x125e02089448887)) (q (w 0x12c6329864f1235 0x1e8a25fce490b3d 0x1fe44508b630ca2 0x225c449889f114e) (w 0x130e0208d53102a 0x1316013802308b9 0x1cb434e8c270fad 0x154e1f68db4898f))) (q (q (w 0x1fe45b1810b098d 0x225c449889f114e 0x1854306881510ee 0x2d52263c0410c32) (w 0x4945ba8b110b66 0x15c626586150c1a 0x15ee32786511231 0x522dec041002a)) (q (w 0x183445388a50c9e 0x15c62b880410c32 0x194431584870b79 0x1e242b888a10aba) (w 0x229c3fc8add0e46 0x205444b8893113e 0x186430a849d098e 0x36d2243c60d1b4e)))) (q (q (q (w 0x1943e444c78016 0x11d40938a948ae3 0x2b7c217859506c2 0x34c4020889b124e) (w 0x183421780ab0476 0x205430a889b124e 0x130a093c619090e 0x49c45384750b7a)) (q (w 0x186430a860d090e 0x1040ba89b6824f 0x130e1cf87a6890f 0x1e121cfc39f1955) (w 0x36c441345c98162 0x179606687f68b9f 0x2b62258c4b11241 0x13a45f645e986d6))) (q (q (w 0x4ea273c4e702be 0x243a2f6c041134e 0x1f2a2f9c9130ca6 0x42c70445e58bca) (w 0x20b47008f368bef 0x18a6466880b122a 0x27b2321c42b1685 0x15ec25846479dce)) (q (w 0x15ee65785e48963 0x1fe440a8b3700e5 0x3bda325c897114e 0x206232cc75b0a62) (w 0x2092334c7fb13da 0x19a41b5880313da 0x2122337c0410912 0x10448788271dc6)))))) (q (q (q (q (q (w 0x231c328862a8cf7 0x19433d467d9e0a 0x1a1e03884868d0b 0x1a2e3df81750f65) (w 0x3b22348cb871b69 0x1047a246a782b6 0x21ec69a87da8d6f 0x142a35ec0411032)) (q (w 0x209a19ec33d031e 0x1afe41688250bd2 0x22220a6c1cd0299 0x209a366c90702ea) (w 0x1a1e48388890d0e 0x1e72367c0650f69 0x269c76d46f58082 0x24140ba85d70082))) (q (q (w 0x10456445d7904a 0x1c066eb88248df3 0x12220d9c1b3186d 0x1c4e020836b0eca) (w 0x379238acb650549 0x1c5e0938b110c86 0x4fa09dc0410275 0x104222413f8082)) (q (w 0x4f6020813c888b 0x50209cc0410271 0x10424641418082 0x122e020848a891b) (w 0x112a244c0410911 0x104226444b8082 0x111e0208446889b 0xeda247c041091d)))) (q (q (q (w 0x1041dc43b78082 0xeee02083ba8773 0x286a335c0410cd5 0x104507473d8082) (w 0x1d160208ac68e83 0x2bf23a9c04115f5 0x1044a3475f8082 0x1936020864c8ec3)) (q (w 0x25923b1c04115e5 0x10458447658082 0x1dae0208aea8ecf 0x350a18ec0410639) (w 0x1043cb47718082 0x1dde020894e8eeb 0x25523bfc0411821 0x10461347818082))) (q (q (w 0x1e46020879a8f0b 0x22a3cbc04113b1 0x1045c4408b8082 0x1dce02087728f37) (w 0x34fa103c041040d 0x1045a8479d8082 0x1e9e0208f188f47 0x3cea3cfc0410f3d)) (q (w 0x10409047f58082 0x1cee020873a8243 0x377a407c04112d1 0x1047a948118082) (w 0x20860208952902f 0x2e72417c0411d79 0x10400a48438082 0xae602082b8802b))))) (q (q (q (q (w 0x258a099c0410265 0x1044d548498082 0x1060208eda90cf 0x1d92435c0231b11) (w 0x42c2f648739dea 0x23c60ba874090eb 0x2dc41b187250919 0x42c32488db162a)) (q (w 0x1cb434e813a9223 0x307c541848d018a 0xc72396c64906c6 0x5d4375892593fa) (w 0x394c302888b058e 0x5a42988317086a 0x32bc34b873f09f2 0x143432483c900ba))) (q (q (w 0x1cb41e2831917f6 0x201c08587eb1222 0x127455288e91052 0x26745fe890907ca) (w 0x1124445492991f6 0x21c403c81750016 0x5a449484c30476 0x32bc34b873f09f2)) (q (w 0xf141e4831900ba 0x42c488895b0e5a 0x242428687eb1052 0xf943248bfd17f6) (w 0x2a944748807093a 0x2a72224c8fb133a 0x23ec22484751706 0x27a4414444987ca)))) (q (q (q (w 0xf141e4831900ba 0x1cb61f28649073a 0x20a440384a71221 0x215447485fb123e) (w 0x236c3f5872d169a 0x23ec53d8a9d08c2 0x11261f284491636 0x29ea396c6131145)) (q (w 0x34a42978bff176a 0x11261f2844908f6 0x215632480cf10cd 0x168426a82fb1cb1) (w 0xc6448485250a02 0x23ec32489e9138e 0x112446487c500ca 0x21c641487eb019e))) (q (q (w 0xc844848bfd099d 0x1422488c46111f6 0x5a42928bff067e 0xbc0d1865f1212) (w 0x2d8c1b281670026 0x213c47c85eb0b0a 0x10e44648065123e 0x1c64067844d0e7e)) (q (w 0x213e30f88e886cb 0x272c3a486a506ca 0xeec1dc83d10d42 0x118423284631222) (w 0x1f1403288b511f2 0x20a43f584491192 0x42c42743658e5a 0x2634451836510e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a5434b869913b6 0x1fac32480cf027e 0x112446487c500ca 0x2a9438b43659052) (w 0x2c6c5ff8bfd0d4b 0xd9447d88db08ea 0xd9640384490e5a 0x310a37fc5310dfd)) (q (w 0xb94451484f858e 0x11e437f884f0dd6 0x21c647d83651566 0x2cfc22e84091781) (w 0xc840ba88db063a 0x222c23c88c91212 0x5a418c8cad0632 0x199c4c682950772))) (q (q (w 0x33409f86970d32 0x2fac155888b1052 0x213c375823d05fa 0x1fac1f486490dfe) (w 0xf3c47d8ab308f2 0xd9443884491192 0xd94032882886cb 0xd9622488c90f8a)) (q (w 0x14c41648b990dfd 0x204a224c5fb02ba 0x19720bdcb6702f6 0x11d41f28c3d024a) (w 0x1f162758c2c8dd7 0x9cc7a382e504b9 0x7e42cf425d85fa 0x21c611e8beb099a)))) (q (q (q (w 0x16fa45ac2511e8d 0x21c445a87158e2a 0x17ac16186030a62 0x192c3c348f98c2e) (w 0x185430b8649097e 0xbe439848fb8c32 0x2acc29888fb047a 0x2b450e8603181a)) (q (w 0x185426c85bf0826 0x2b623a860d0c2e 0x17fc209c4cd14dd 0x452056c0ad0e63) (w 0x274a08ac619102e 0x205e11d8de91c26 0x1c7c34e8115063a 0x14c4266817b088e))) (q (q (w 0x2b43988a1d0c06 0x11d42308649112a 0x185426c88f90c32 0x9540fc82ec815b) (w 0x186412e82fd0b3e 0x9563cb8876822b 0x205c3c38115044a 0x28743018531099a)) (q (w 0x2b41f685bf0e62 0x18342f584d911f2 0x3a72056c6190c2a 0x2b605685250826) (w 0x2a7208acf9b1ac5 0x186408a8ab31426 0x1754276860d0c2a 0x2fc2056c0ad0bf2))))) (q (q (q (q (w 0x2df45594115847a 0x2b605684cf015a 0x9760568479099d 0x205444986cf0241) (w 0x5ec30a86170c32 0xc3453d83bf16aa 0x11e42e9825d079e 0xc72056c365015a)) (q (w 0x17470d81690442 0x26344a68d3709f2 0x48619083cf0c92 0x37c458a80051a35) (w 0x14bc30a8ade84bb 0x104e4d4844c877f 0x22ec43d8ad31031 0x208c569888489db))) (q (q (w 0x2c8c38f473191aa 0x34c409844d02ea 0xefa3c3c6491046 0x2df4056860d07d2) (w 0xc8452743bf86ca 0xc7469784ed0e62 0x2c0cc807b043a 0x9741218981000e)) (q (w 0xf7444a817b0556 0x7e425c8beb05fa 0x8f42cf84c31992 0x136430c864902c2) (w 0x185456f850d16ea 0x18142ea8d4a843b 0x8742c0859f05f6 0x2b430686ff16fa)))) (q (q (q (w 0xd9430c8615077e 0x347708ab31b6a 0x1bfc5be8009001e 0x18142d985d31b86) (w 0x130c25c425d86ca 0x174c12e823d09db 0xd94056860d0c0a 0x136434885be84bb)) (q (w 0x12e45ba85d30856 0x1bfc5be84cb043a 0x9741618615077e 0xd94306823d0986) (w 0xbec261421d815a 0x12043c683dd062e 0x1bfc5be825d043a 0xd940568dc3077e))) (q (q (w 0xefc5be80ad154a 0x227c77287f8843b 0x87212ec8971126 0x6ba056c0ad0992) (w 0x26341db41af9dee 0x4fc407869912d6 0x16a4765421d8c92 0x1d0440c4365889a)) (q (w 0x2a9426743bf92d6 0x206c06983648973 0x1c6439f813f052e 0x1c0c37e869d0da6) (w 0xd960ba8649076e 0x484190871b0899 0x16a601281988243 0x956112861f04a9)))))) (q (q (q (q (q (w 0x4fc4098a0b1d95 0x1c0c37e869d0e7e 0x5ec449889d1a6e 0x34bc5dc8649112a) (w 0x374453d84cf079e 0x204a2d9c5a5154a 0x253409f85bf9cb6 0x112c38f871b0d3a)) (q (w 0x224c44e86490642 0x35e42868d2f02f6 0x11e423a86eb112a 0x95471085b308c2) (w 0x13542fd861f077a 0x10ec05685a50c36 0x1f5a12ac649063a 0x192444a88151e92))) (q (q (w 0xdf4697889d1126 0x186c26a861f08c2 0x192418e80ad0b4a 0x2c7c13a8e6886fb) (w 0x16ce1618f8b16aa 0x3bc0c882a90791 0x1bac32e85250a06 0x11e423a837d07ca)) (q (w 0x187c2fd82550b66 0x169430d84d50892 0x29ea077c43b015a 0x38846d786eb154a) (w 0x1ec023871084ab 0x385c535842d0316 0xaa61618beb16aa 0x38541bec07b0441)))) (q (q (q (w 0x48444e465d8332 0x10140bd88951126 0xfb421686010a1a 0x1471683890936) (w 0x213c6a882a90cba 0x2a946e884cf0622 0x1694224861b0c3e 0x8ec12a8e21015a)) (q (w 0x742090c43b01de 0x28d4072839d181a 0x1324139859f054a 0x35446b18b0f099a) (w 0xb0c5f588711e82 0x17ec224861b0c3e 0x12fa0e8c4750476 0x452154c23b099a))) (q (q (w 0xaa40cc8b0f1566 0x187c090847903a2 0x2b42d284490c36 0x456077823b0876) (w 0x101422d81ab1b69 0x2cd45528d79153a 0x1494281818d12ee 0x8ec7108255022a)) (q (w 0x186c26a843b01de 0x2cd2077c0ad0b4a 0x13540c7807b098e 0x10b42b7821b043e) (w 0x213c59c8d511992 0x16841d08d79153a 0x149433f89851b5e 0x4567368e210bf6))))) (q (q (q (q (w 0x4862fd81c50c41 0x361c0d5c93513a5 0x9410f8121161e 0x38a408a8e6d0332) (w 0xb1c0d541d18bf6 0x86c0908d5103b6 0x17ec71481d11c2a 0x133430241219cda)) (q (w 0x274c176827f1942 0x3bc09081cf0bf6 0x35420e8c0ad0b4a 0x662154c2c9058e) (w 0x86c10f80250892 0x45473682a903a2 0x87a0e8c0ad0b4a 0x16741c4c21b1c32))) (q (q (w 0x4840e8856f038e 0x3bc05685a5022a 0x20641b28812822b 0xedc44941c79046) (w 0x71c09f8699131a 0x34bc07183a302f6 0xe1c30e80050016 0xf3c1f283e706c6)) (q (w 0x15bc2cf898519d2 0xc7407780ad0b4a 0x355a0e3c649022a 0x7ec02d800b008a) (w 0xf9c310816105ca 0x71c07785fb0b3e 0x2332022c0ad0b4a 0x276c3fa83b7021e)))) (q (q (q (w 0x16e34c898d0d2a 0x233445e83f70cd1 0x12446b410f9176 0x34dc467404986d6) (w 0x16c087804911c6 0x1a5434c89db131a 0x206c4f8878680b7 0x1f7c3cf887e83a3)) (q (w 0xb641db80490486 0x276c4c68105021e 0x4fc34a869900b6 0x10b459f817b03a2) (w 0x386c31089b51546 0xf3c1f28593099a 0x17ec05685a50c92 0x396c43f404981de))) (q (q (w 0x235a02dc8e3119e 0x19bc1fb87fd16c6 0x35d40e8c6490c52 0x206c2df882283f7) (w 0x1cfc087805b03f6 0x7ee34a869713b6 0x206c40e83f70f0d 0x19240bd81fb027e)) (q (w 0x2c6c3218bc283f7 0x16941a08d2f03f6 0xd0c263838a83f7 0x36721b2c3cb0792) (w 0x37c453e8079008e 0x31a4310842b06ca 0x2b42d281fb14f6 0x192418e80ef0bf6))))))) (q (q (q (q (q (q (w 0x3be46ab862083f7 0x14342ff81fb000e 0xbf415580490b42 0x28f4022857703f2) (w 0x5840ad81c709aa 0x3bc2fd80ad0b4a 0x45418e8e6d1c42 0x3b6426740458c92)) (q (w 0xfdc209813e8093 0x356441e88410642 0x33e40bd82f51e56 0x169422486491dee) (w 0x19241fb864a838f 0x71c44a88970bf6 0x2bba0e3c1fd1a5e 0x79403d800b04c2))) (q (q (w 0x274c547811514d6 0x71c18e823b1aa2 0x11240778a1d0c92 0x15b431041c78b4a) (w 0x11e426683170b3e 0x388408a827f16aa 0x17ec50e823b13a6 0x29ec0e342f581de)) (q (w 0x181417a85e7086a 0x2b42d28f8b0b66 0xd962fd81290586 0xd9450e8c010c41) (w 0x169407785fb0586 0x4ea1b2c525015a 0x2ecc280438796b6 0x113423083191672)))) (q (q (q (w 0x1a5c5228719190e 0xd940bd83870d2a 0x205421c86490a4a 0x20021b2c0ad07ee) (w 0x43c737832113da 0x1222263c3f70872 0x29ec558849d06c6 0x11342308319098e)) (q (w 0x1a5c4ed8719190e 0xfdc1b283870d2a 0x3bc40a85fb0c92 0x3bc44b4365815a) (w 0x16fc4d883648b7f 0x16fe44a83658872 0x16de16185b716a9 0x1c5c55089d31961))) (q (q (w 0x374411480070016 0x149421684171566 0x2ffc5be86090c0a 0x3742114c4750bf6) (w 0xee44b544ed89da 0x19244d0898d041e 0x454325831c8bff 0x16dc11482fb0c53)) (q (w 0x16fc23a845b07da 0x169407785fb0c92 0x166431445b7815a 0x10b458d8b550c02) (w 0x2cc20c84170856 0x17ec32483ed16ca 0x16dc05685a501de 0xbec2aa80448833))))) (q (q (q (q (w 0x182413d84d50902 0x14947c58b39147a 0x115c2248bff0682 0x2b42d285fb1602) (w 0x22522dfc365112a 0x7f42df862988ea 0xbd40e345bf86ca 0x16945f58f41031a)) (q (w 0x8ec08a82c3015a 0xbd423a845685eb 0x2fac7a0818d0682 0x39b471081150586) (w 0x16fc18e823b1b76 0x16dc05685a50c92 0x10d45aa42f58832 0x49411d811509da))) (q (q (w 0x3bc2fd8a7b07ca 0xbec65080448683 0x4dc4278605001e 0xf2460f838b062e) (w 0x16cc071800b00f2 0x16dc58084490682 0x136c0778da70832 0xf940928a7b17fa)) (q (w 0x2b42d285fb05ea 0xd943148365112a 0x5d408a831c826f 0x8a415582fb052a) (w 0x2ffc32488e3167e 0x11d42fd80ad0b4a 0x1f7c40e887f019a 0x4841de42f581de)))) (q (q (q (w 0x182430e82fb09aa 0x48623a85fb0a4a 0x19436889c1027d 0x48432488bd05ea) (w 0x1eec05685a5026e 0x1f7c40e887f019a 0x24ec27c42f581de 0x5d418c850d027e)) (q (w 0xc743608bfb00c6 0xf944ad834114f6 0x21fc06688e305ea 0x19243ef87bb103a) (w 0x48423a8b7d0bf6 0x3bc05685a5026e 0x116c6548db485eb 0x11d41148cf90092))) (q (q (w 0x130c66481fa8093 0xb1c17d82f71536 0x2fec28680490556 0x256c1a08a7b0c3a) (w 0x2ffc5be844907ca 0x4dc09084750bf6 0x12607780ad0b4a 0x1c4a0fdc0e30745)) (q (w 0x20b440c8825094e 0x175c44343418fe2 0x203c10e896b06d6 0x1a642bd421d8c92) (w 0x31422e83190bfe 0x1140dd8341043a 0xc7469781fb1b0e 0xf3c20481150c3a)))))) (q (q (q (q (q (w 0x2c6c6e882ab05f6 0x2cfc38b83ed0452 0x192409082f50092 0x2ffc5be813701de) (w 0x11d42fd80ad0b4a 0x196474c81aa8093 0xb0c7c5875b02de 0x11d42248b7d0092)) (q (w 0x12609b80ad0b4a 0x3c17189d31951 0xa946f9808701ca 0x60c2428a1d0412) (w 0x74402d41218586 0x1a5434b89db0e7e 0x1db202dc649027e 0x27c441180d31416))) (q (q (w 0x127402dc05b1036 0xc742d2838d074e 0xefc30e85c10c92 0x164324831d1a5e) (w 0x16642ca83170796 0x181442783430a1a 0x3bc2fd8bff0c12 0x894024812102f6)) (q (w 0x1694224800f05fa 0x287409b8cf9015a 0xe320b7c00b00f2 0x16541e583a70c3a) (w 0x1ff425381d08357 0x276c38c8811119e 0x192409f86950d2e 0x208c5db882483a3)))) (q (q (q (w 0x156c0e8881b103a 0x74669783bf0f5e 0x6ac60083cb0b36 0x13342648a9d06ae) (w 0x3bc2fd816f08c2 0xc74024812102f6 0x169417e82250c92 0x33e402c8a1d015a)) (q (w 0x1660058079026e 0x28f43048c0109a9 0x48402c816f8a4a 0x169422481370092) (w 0x5ba02cca1d015a 0x1b040e8416f943a 0x192418e817b0b36 0xd5c23080ad1802))) (q (q (w 0x1b040e341ab943a 0x30c0d585f90502 0x17ec23c84cd06ae 0x16417e822501de) (w 0x124090844902de 0x16605685a5026e 0x1874697805b077d 0x169426786c1093a)) (q (w 0x16642e08649063a 0x182430283430a1a 0x17ec0b7805917fe 0x124090817b01de) (w 0x89405685a50892 0x366202cc13705fa 0x3bc02c80051df2 0x12ea02cc13719f2))))) (q (q (q (q (w 0x169440e88231416 0x21f447888d480b7 0x321c51740c39036 0x4fc3a086970e32) (w 0x30e32480c300b6 0x18c4338ed10f75 0x1ee202dc64900b6 0xc6402d416f9866)) (q (w 0x1740b78d2f0796 0x1184266861d0186 0x3d1c13a8e9d0c0a 0xbf411280590486) (w 0x4840bd80ef0bd6 0x33e4324831d0092 0x2b42d28449026e 0x25cc1fb8b3680b3))) (q (q (w 0x21646ac86f700b7 0xb8c65388411e56 0x3bc2fd844900b2 0x2b42d280490242) (w 0x238a02cc13719f2 0x26342ff8d37098e 0x1a5434c896b13b6 0x30e324813f101e)) (q (w 0x34c0ba866b041d 0x192406188131046 0x2df426687c48187 0x87440d40d389d2) (w 0x30940bd80c3119e 0x72c4c28a9b1a5e 0x2b40dd88511992 0x3b7c16c40c38556)))) (q (q (q (w 0x34c06180450f1a 0xb2416382fb05ee 0x17ec324831d00b2 0x4dc024812101de) (w 0x452022c0ad0b4a 0x12409080450476 0x11605685a5026e 0x126783865110b1)) (q (w 0x24d202cc2c9058e 0x191a061c2fd143a 0x201441388d907ee 0x34e324865111ce) (w 0x30c077c67f1b81 0x86c02c82fd05c6 0x223a061c613008a 0x23b4405882d10ea))) (q (q (w 0x30a4155861f01a6 0x1740b486130186 0x114324821f0436 0x16c46c40c382f6) (w 0x239c40288271112 0xb4417e405b8ca2 0x30c0e2861300b2 0x19441d640c3808a)) (q (w 0x30e02280c3122e 0x239a08ac065027d 0x209c3e188c70d0a 0x5be3248651100a) (w 0x2652061c6190185 0x3400786130ca2 0x8dc1198d471e0e 0x133c42789a28357)))))))) (q (q (q (q (q (w 0x122c643849d08c2 0x1a5c46689db0e32 0x2b0c1fb8a750d2a 0x20b446f88ed122a) (w 0x279c40587ef0f92 0xbec50e8649123e 0x194402d8916838f 0x23b408581c680b7)) (q (w 0x187402d880b105a 0x5ec0fe86130c3e 0xbec50e81ab0c32 0x4fa02dc0450186) (w 0x8c19a40c380c6 0x71e0b487408357 0x36e20e5c97d0771 0x746292861d074a))) (q (q (w 0x8941168e650639 0x876062811483f7 0x8a615f8e050c09 0x5a434e821d054d) (w 0x1c469c86c50ed2 0xa06127828c843b 0x1824302852f1891 0xcd603883b885eb)) (q (w 0xa9422d8275171d 0xd964f583b88683 0x18c1c6ce43027d 0x1400580e48747) (w 0x107c05286dc874b 0xe9e2068ae2814b 0x7de5a681f715b5 0x1d8a1d6c75b0029)))) (q (q (q (w 0x2c74543bf937e 0x1a5c3338aca881b 0x2dac116892e8833 0x12ee4f58edc8893) (w 0x392261c075029d 0x85c51644c790d6 0x62c12b814a89b7 0x142a2bdc2a7054a)) (q (w 0xfdc37c459b831a 0x50620981408b67 0x123a209c4d31225 0x253461f45b78e4a) (w 0xc6402e89e88b7f 0xc722ebcab10792 0xd9408a45ff841a 0x76a1b2c64900ca))) (q (q (w 0x3a1a314c2890c26 0x75c0ed800500ea 0x191e68b8b568c87 0xc72325c3e50249) (w 0x1ccc1c546598436 0x42c2db89728cbb 0x19a63958dd88b6f 0xd92335c60f1a19)) (q (w 0x3794208466f819e 0xedc4f58b528d0b 0x1b7631d859e8d23 0x1fe237fc3210cdd) (w 0xf3c1db47118c26 0x1a6424e898d099e 0x1c4e1b5813d0d6e 0x4f238bc6131125))))) (q (q (q (q (w 0x1e7443b471b80c6 0xfdc2454731913a 0x228c4ee88968e67 0x1db61c388968ed3) (w 0x312c01680050815 0x2cd41aa85008817 0x1e1e32888cc86ab 0x11323cbc47b0a6d)) (q (w 0xefc31647af8e3a 0x1f1606d876a877f 0x3bc23faccef0ec5 0x128c24f848f1e1e) (w 0x1e94191831b13b6 0x205e1b587370ec6 0x28640c08e1500f5 0x139426f877e90cf))) (q (q (w 0x5140a4854889bf 0x137c17f881689cb 0x1d4427283f70e6e 0x1e1226fc36b0ec6) (w 0x26343b344e58216 0x1e1655787668e6f 0x205e44a86510805 0x2102438c2c71e15)) (q (w 0xbf243ac2e305ca 0x1d543b348f9858e 0x157432883be91f7 0x87c2d4821a877f) (w 0x24264a687668b53 0x1dda05cc0b904bd 0x139406849118632 0x27043ee881b0ffa)))) (q (q (w 0x1f7644a887d0eca 0x205c3ee82f11035 0x4f440d47dd90fa 0xf042824817820a) (w 0x14a40c282210b42 0x35e2282c8411b16 0x149e4ce84b50a4e 0x2b6c0e283c1043d)) (q (w 0x14942808d8b0a0a 0x2fdc163850591ba 0x237429286031672 0x2ffc2828ba69253) (w 0x141646e85fd04f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16912924735),(1,163424407602926079720237907974),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,98967590600720),(10,16644497536),(16,968376736571383955),(32,10551893428620440625174),(33,68915671633582329186009230),(34,16712081537),(36,9298239976027773534337),(44,9298280541410641150081),(45,9187442421844166434945),(48,82209907568657337390530567),(57,1288149352678146095),(62,13825851535),(63,14362787991),(64,15680295474736128458800),(65,516126),(66,8523422685585540047023),(67,68915671629080378624761991),(69,4612231017210392854588),(72,1089998116705755302),(75,927808049665204302),(78,1085494518218088463),(82,16617236416925606785221221818539524102),(84,127242468005662085500534803),(85,1974335),(86,136905371951218),(92,1089987120515678387),(97,10551816859179364302865),(99,8633913992243559088167),(100,16980295766),(104,117660294266966),(105,72543592921135134993702926),(115,12618090910408166268998),(116,9187568539678377894089),(117,12550373406),(118,75264487703579776154984648),(119,623997044361407765968426705063),(120,1089998115900416169),(122,977390530680995974),(123,76171514204273410609627340),(129,1121515614361501830),(134,8486331036855090684078),(135,104581381537580953562406990),(138,10551893428619366809617),(139,623996742093032377854448730280),(142,15772336214),(144,9187568552322694340791),(145,132506722099376),(146,16175112400),(147,1094496220117393614),(148,1135039609732260009),(153,2454456315757160028090016435716110),(155,136905372418177),(156,1288046537603203086),(157,1288063580369010710),(158,1288063580369010702),(159,1288063580368977934),(160,215426352397781678270938529806),(165,91819019944070),(166,842269349062525062),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,74962256293718157952106630),(171,95117554827398),(172,99515601338502),(179,194621209395299),(182,16980517096),(183,8855491117553982382205),(184,13208413748962376736809),(189,14362787863),(190,10847144907794660253702),(191,1080966722422562843),(193,1121528810917257389),(195,16913424508),(201,819750800968704134),(202,299616249482075215784021532686),(203,6936818046012461760659),(204,1035927981128999046),(206,13959405657),(209,7302553858654636807934968194465862),(213,1089990971020664967),(215,5050919227134547044952727841259688),(217,76473745663680668939722921),(220,74962330121229603585056975),(224,1342097980676988938),(225,1342130966025822218),(227,6161428719241707831310),(228,16980508784),(229,100953275899579284265820174),(232,9298280541963484094633),(233,132506990534825),(234,25577393810344079191474197003519500690074068238353),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(238,4787228084062333391904306187575434),(242,101167351849095),(244,7674777890850203615367),(246,66801232157986431163744398),(251,1121528813870252205),(253,69822255308784818331197457),(257,117660294398038),(259,4722645732437975711782),(260,8412557571359201657000),(270,2051917666227343558336117479131311293713342481),(276,1121515066753458342),(277,13577348635934796931113),(292,136353804664921),(293,1378164161628233746),(298,9187564041576577097904),(302,579421832443623244423533682702),(303,1089971177462849682),(304,1089973376486105234),(310,16309420144),(311,9298262511619103187123),(320,968375087236817043),(323,8929197027406663696571),(324,114363102224523),(326,968375087236792467),(340,9187505471139035340972),(347,7969961829223346954391),(348,846824135369716858559388114966),(378,75264524628593670587252920),(388,14794739153262386675778),(398,11677450286),(404,12027664488512367419398),(405,12027736546106405347334),(409,5111783787408652626005326196048072),(410,12322785372643577421855),(413,1040455772629491847),(414,1040455773166362759),(416,623995835435480081990893887638),(426,8560329705974331482318),(427,1035947225669755014),(429,626472622171585122908977684688),(430,1135044011537080521),(434,38990809517446439962329105),(441,12175256455500821782538),(442,12175328513094859710474),(443,12175328519691929477130),(446,7600851288121161105542),(450,1040432681274720431),(451,10552375329724494503958),(452,8597218666330316988586),(454,18740121303150102636052494),(459,8855486620551492485288),(463,74962293182703810289180872),(465,18740121303150102636052497),(466,14362534027),(467,8523382168583599734931),(470,127557845835904),(471,977399330868134008),(473,131944684052510),(474,918844286824349742),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(478,623997044324487282064853745838),(479,4612208498113751007292),(491,122407908650548009959440401),(494,1094498969097773234),(497,9298244509316563935374),(501,623996742093032377856596467912),(503,2028466291749516060052333485178886),(509,75264524660127665414242487),(511,12470404365078758055954),(512,12470512451469814947858),(513,117660294545494),(515,69520134529876093897367686),(517,41377110008946352954966460263096967310),(518,96768768565387),(519,15705268330),(521,9150638968851158327395),(522,8523368657784717525126),(524,10588822942266880737311),(529,111829881547431942942285874),(531,124523639479311455545344020),(535,1085489020795486384),(537,69823878640316744065187990),(541,1876187),(543,16913227900),(544,972895731106586825),(545,16107921520),(546,1540279456911474758),(547,1540279456911474710),(548,11142342353119804121105),(549,1540279456911376406),(550,1540278906820018198),(551,614091105937177054076980560079),(556,9298280542513306984628),(564,614091105900292572028834799814),(565,626472622171585122908306514120),(571,1288077325875011598),(576,124806650757288),(578,1121529364296949929),(579,38689426536200734379425806),(580,1558296054712647754),(581,1558296054712647706),(582,1558296054712582170),(583,1558295504352788506),(587,27717009470),(588,128656552321179),(600,138555110064257),(604,1026941126060933320),(605,86744596985428897320542222),(606,57491443542417847953778846112267059206),(607,72846414644858892733243558),(608,7505115550093248009750285254524978),(609,7637758287066120183942),(610,118761685377159),(611,7896030718498174066834),(618,16242262243),(620,15705358563),(621,579421832480570821403529765002),(622,136355079839911),(623,2596457949037800486361735711146015),(625,2535581007851665260734022372622370),(626,10551947467966604615705),(627,127008962429102),(630,76171218993305742315520176),(632,127005338452137),(642,2810227411948476540732490172083963489984381014),(643,842273747645841542),(651,100065692762255),(653,76473487377727441545355410),(654,8080516174183870578843),(655,13282160193960348811304),(656,13282196222757367775272),(657,13282196226605859799080),(659,9335137995816125046960),(665,1085468127255675049),(667,1080992019110232232),(668,1117020816129196200),(669,9150666051479267508390),(677,1035930176594993251),(680,70730757467960454830981289),(681,972895729227022419),(687,8892357580805170086086),(692,284753715345052500267926495246),(696,1134975281120141327),(700,8486466158036507517062),(701,6899911046515867697290),(702,1135039063399415980),(703,1080994218401956011),(704,1135037413930541228),(705,76473450457222096489210063),(715,104580717400684026562592794),(717,1040455772025577647),(724,8486322025807343861928),(729,38689869393186286123597850),(731,27506272499037494252396573),(733,109412029908202684592807978),(734,136355549470845),(735,15680250435441118732358),(740,102266997989527),(742,139104864895082),(743,1080992561818869790),(744,1139547611231748280),(747,4888575760105759336393084170919961),(752,132503769112745),(753,12550094864),(754,100057638731799),(755,1135041812513849524),(756,109412398870107956041179215),(758,18740416487081879984619542),(761,1117024664687747178),(763,264946977058585755172072562705),(765,16980582641),(767,11142617080943813640206),(771,1121523865061097589),(788,9335106457972940046507),(792,70730204160208885702017159),(794,9150620988537844391975),(799,139100301918376),(800,2072805),(801,70730646913613845308473515),(803,5132029055486136968685132136964300),(805,16175112399),(806,28992077886),(810,1819525176280154224),(811,14351864145614343323654),(812,792727004046147630),(813,14499438098204019736582),(814,8634058129976053031050),(815,127242025229758921382625287),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,3449143),(820,15827788350986566361114),(821,1139543762135466150),(822,3547439),(823,319414827224039603757601988625),(824,14315123789751604543522),(825,14499591230488700059682),(826,9298280542513306992820),(828,3481873),(829,39881586497174370870762715994839556110),(830,940906974040069923420387377230),(831,1135044011537260713),(832,2351385),(833,3449113),(834,599232500292505204447992463560),(835,4868347812305319840068884136058922),(836,38688983890914605919617038),(837,1035927973007777808),(838,3416349),(839,1990680),(840,198094285300995596040146133006),(841,3121439),(845,4722722301327148531729),(846,3547423),(847,14794739135668052885538),(848,14499591248083033849922),(849,1801510777770672240),(850,69521647338553068435914952),(851,9298244509318174343337),(852,1139547611231617208),(853,933912),(855,3252579),(856,3252563),(859,264946977058585755172072538126),(860,14647165200672710262850),(861,3383599),(862,7600878283874495873038),(863,896344759624742092240539213854),(864,936862535235518598),(866,2596428235151315378489095767769102),(868,119859250700381),(869,3318087),(870,8855473083357954695207),(871,102259883237391),(873,3547447),(876,936862535571259531),(877,3318091),(878,1139543211708645552),(879,3318097),(880,3318109),(881,14942313105852063088706),(882,1035908187906162790),(883,15052993570294320398402),(885,9187564042676088807631),(887,3187019),(889,1080944184179867760),(890,28186771518),(891,98967590600732),(892,4722780864068645797914),(895,319419663185576987853664231441),(896,1053962164874338334),(901,1116972981198831736),(902,3187027),(903,1053922586415644778),(904,2072604),(905,534822439094622209959486767118),(906,604188189753717388217981264050),(907,16980230222),(908,3449175),(909,10551816859179364335633),(910,3514711),(913,3383643),(914,2842911),(915,1925144),(916,113643749955257346237980728),(917,3514715),(918,16980525170),(919,1288077325875011610),(920,69520097636362101646024718),(921,12765664863547799822362),(922,114363102478407),(923,22482518078),(925,264946674421302464850604245006),(926,576494839244439566),(927,3449191),(928,1771099121151404851214),(929,1026919682631073959),(930,4612231017210124419128),(935,868376),(936,3416427),(937,4722645736836559159318),(938,3481963),(939,4908912639373555927299068930474130),(940,15052930516600733884422),(941,136904768684215),(943,38690090731581227435180057),(944,4722911482202137542712),(945,27918336062),(946,28723642430),(947,28455206974),(948,599228872333896224760591335446),(949,576494839244472342),(950,10552519497139372679190),(951,3449203),(952,827016490278240978391219650574),(953,4612194984014522073136),(954,4612194984016132833342),(955,38689869460746876463071270),(958,1135041810835923124),(959,4722888963654916128830),(960,4464634545523806371902),(962,4722852930458239877162),(963,1135020364452995150),(965,98967590600728),(966,1026919683100868776),(968,4722929496601989447742),(969,1053941280395296874),(971,9187559540726467076264),(972,3383667),(973,37783101309046415067316241),(974,4722830383871055749134),(975,2066283061724846432270),(976,316947410474810426097557692478),(977,4722722301327148498961),(978,38689574245281106435366974),(979,15975961257584114221070),(983,1932092074401251350),(987,1080977165501472815),(994,4722758330125778149402),(1000,80273610948632),(1006,117659958911062),(1017,2454431560583041301546289728946210),(1018,4722888963653842223154),(1031,18740084387141758056841230),(1032,846820508149126327687409426454),(1035,10552501465700043833358),(1040,4722911475605067776056),(1047,188030850195478),(1048,783706608773414958),(1050,136904768676024),(1052,102264380407942),(1054,927840490828922958),(1055,1089990971021189321),(1056,963869287847886934),(1057,8458081755156015649691427482067026),(1059,576504186167091222),(1060,38690090848697359413002288),(1062,34456821063449881121734662),(1063,136903694917813),(1064,1026919682631098536),(1066,38991104701380416334151705),(1068,1135006073687965820),(1069,1121521666105155791),(1075,7600882813868912746630),(1077,824254950485975175),(1080,136905507012789),(1081,4722776344522677002254),(1082,963874236656844886),(1114,73449032767664997121982584),(1144,31131869213123432016953358),(1148,136901815607472),(1149,24361566270),(1156,24093130814),(1160,60148782410283459019259942),(1169,487301631484064890391735115939970007236679),(1170,8892262983769765953582),(1171,125359158403281),(1172,4949504700213748111674918587793494),(1173,113813011112078),(1174,1612398074985767010),(1176,3383655),(1177,3383583),(1178,8412566580757278351528),(1180,138550143057983),(1182,3449209),(1190,3481959),(1196,74962256293719262832951494),(1197,972895730972352647),(1198,8523422700980246069390),(1199,8412692695292820635790),(1200,1117010361103884343),(1205,8486430115490425069607),(1207,8855198355534348337206),(1208,8043712770668483002454),(1217,9335137988668561154249),(1218,1121528814205984944),(1219,132506990739663),(1222,3481935),(1223,3514703),(1225,66526426882078),(1226,1134987379708313724),(1227,594245071879327059109264850984),(1229,1040449725382910154),(1230,139103523545288),(1232,3481903),(1233,125358554357967),(1235,10588710352276196474902),(1240,14362820631),(1246,1040432131183337622),(1247,3416445),(1248,3514655),(1252,23879015370797896071069710),(1253,14315123807345938333762),(1257,132503769120943),(1258,1121523865262686420),(1259,3383631),(1261,3416411),(1263,138547123134494),(1266,1139543211708653646),(1268,26599578080276728162492430),(1270,12765709898993713274909),(1271,9187528005075795230806),(1272,102810176348190),(1274,12483674175),(1276,1040432130981970062),(1277,8929260079443331440723),(1278,1085481321395232934),(1284,1053905541636317214),(1286,8486484121854260568154),(1288,76171219020304247382417575),(1290,9150670557827942449320),(1291,134702658117778),(1292,100617059377294),(1294,16711983288),(1295,132505715417264),(1300,136351858475181),(1301,70730204169238078947442826),(1302,8634058125027579117706),(1303,8486484158686758821927),(1305,103915527143470),(1306,1135037413930401964),(1308,8412526040113757872262),(1309,316950433453554850310979813432),(1310,75264524642109965081100456),(1311,1288168046523809839),(1312,2170465435547780508135207559380998),(1313,1135043453391888414),(1314,3416435),(1315,16980091048),(1317,14020376746725965987948),(1318,1630414672786972770),(1320,936862533691826311),(1321,13651153631026661179442),(1322,8633913992245169733770),(1323,9297996783847455719596),(1325,1135039609732268201),(1326,66524279136286),(1327,1085492868750647503),(1329,13208332681418425950255),(1330,1058466322848465038),(1331,14020088508102268911676),(1332,1117027414004408500),(1333,103915594293390),(1334,96218677321870),(1338,279806791001833873330267201553),(1340,9298086821201158496334),(1341,132505916866767),(1346,13577366650333239574576),(1347,3122240455364105195389349438561857214248787978),(1348,1040449725315760270),(1350,1026942225639629000),(1351,102816686661805),(1352,1085485721589465289),(1353,113812943978638),(1354,74962293209726508034818248),(1355,125358889951436),(1357,132506990534832),(1358,136904500256972),(1360,1026942225236975816),(1362,125359158419656),(1364,31435871654542306642878486),(1368,132505044336838),(1369,132506453704913),(1370,9298280542513307254996),(1371,119310837670039),(1372,932353984919879819),(1374,136905573990569),(1375,819684822149750799),(1376,819750793317179407),(1381,11437373169657520111647),(1384,136903627784342),(1386,117651435413527),(1387,132506990739625),(1388,13356005721448725102666),(1389,1121528813870252208),(1390,104576031414278396255133725),(1393,1040449725517127830),(1394,936862535235518631),(1396,2089335797133173826439968242941962),(1398,1035925232752582790),(1403,136904701575337),(1409,114363102478471),(1411,2914801762269296582678),(1413,38689574240771459292577806),(1415,70729023428980979902242951),(1416,8486475169637500305608),(1418,8486466158589753508040),(1419,1121523865061089449),(1420,75264635363109006095343816),(1421,136903963369680),(1422,14765654105),(1423,8486331036855090659496),(1424,133602676686911),(1426,15906570445),(1429,13208413754460270772294),(1431,1139543211574493391),(1432,1035883993079472151),(1433,37783212016548400826384464),(1435,10588994098295986184221),(1436,1121530463808970968),(1437,136901479940246),(1438,1080992019110232231),(1439,9187514494833246453960),(1445,1040450275608510671),(1446,1121528814205984976),(1449,10551893428619366842385),(1450,136905573990583),(1451,8634058125577939419334),(1452,9298244509318241714380),(1453,102260688543771),(1457,104576695564619044209549341),(1459,117659958239255),(1461,516143),(1465,792729753094414482),(1470,16711983320),(1474,119857170538634),(1477,118211594018951),(1479,1135041812513841332),(1482,1135041812513890484),(1487,1035945570160394329),(1489,73148609120704910645952681),(1490,131955691249870),(1491,75264524642109967228846280),(1493,12617908281),(1494,1116996623987441784),(1501,118761685434451),(1502,114852675792886373922201692),(1503,114852675792886372512473117),(1505,8929206035155875692742),(1506,1089999768255258822),(1507,132506990485703),(1508,13318999609771288756258),(1509,114852565094406983399596124),(1510,9298280542510018601129),(1511,62127843434526),(1513,1089975025887764626),(1516,8929075413172348158118),(1518,1089990971021205705),(1520,1135039612953878729),(1525,136901815623856),(1526,8560329705972183711912),(1529,1121521666105204940),(1530,1121523315976560841),(1531,8560329705974532849870),(1533,76171514204269013838307544),(1535,9298280542513911234761),(1537,5111783787408652625982783657197736),(1539,1139547610493149365),(1543,1139547609419415733),(1545,968376736504135827),(1546,1612416766616059942),(1547,1121529912375042229),(1550,117109666349102),(1551,136903627743435),(1552,5111783787408652626005325860470984),(1553,116009685147786),(1556,102816686669997),(1557,73450729886136926427553966),(1559,100065692762251),(1562,74962256293718159898493070),(1563,76473745663680668939780273),(1564,76171514199765411257778348),(1565,1044962122311327951),(1568,1117010367546597430),(1570,8412683685340961161351),(1573,9187564044322335940742),(1574,13651153627726985224245),(1577,118210788769875),(1578,247614002861602096447494873094),(1579,968382784086392978),(1580,109415461452963107158966287),(1581,819750800968704143),(1584,9298244509318241714379),(1589,1085495067505270953),(1596,13208332681419164295238),(1597,1089990971155439762),(1599,1040449725315375251),(1600,1139530566184034442),(1602,100067437764751),(1603,12618090910408166268950),(1605,122407096840658888262115334),(1606,8966090515553747280019),(1607,819754099772031030),(1608,1117012562744901725),(1609,13651153631026661310546),(1610,7626810005900735780738608136896568),(1611,1085463729074946190),(1612,932356186829086859),(1613,8486322025257252274310),(1614,8633913992795529773222),(1615,1044962122311000233),(1616,1085496716772638891),(1617,1049465169229701254),(1618,1040428282691272873),(1620,6936818040514165268627),(1623,10551947471814895312910),(1629,1103514961828012178),(1631,972895730300936330),(1632,1089998118115131558),(1634,576949579437753854169768378502),(1637,98416425255046),(1638,16242204859),(1640,1040432681274695830),(1641,788210208669253766),(1642,1914089222441812010),(1643,69823804979453883109982342),(1645,1040455773166624934),(1649,131953877983279),(1651,15369437304),(1653,1794072),(1654,12214550582),(1656,125908511481958),(1658,8412692696942356586638),(1659,936862535705018507),(1660,132503702012077),(1661,1044962121573064870),(1662,932341891634380939),(1663,128107534688406),(1666,127008760782983),(1670,1089999768187879590),(1671,1121528813870399654),(1672,1022436975872401546),(1673,277328795044833386145847509058),(1676,1053969319686791334),(1680,114852675792886373922201660),(1681,16616688715103144019930474951534026758),(1683,13651113095330943262770),(1685,72544146377539579370864806),(1686,5301985295),(1687,13824811023),(1691,12322888959833724805134),(1692,111225898279992691517685777),(1693,1121523315976298665),(1694,1139543210835968173),(1696,12617969311018801094687),(1698,19948973322278186973741062),(1700,8412526043962652614802),(1701,102266662387880),(1702,1000293334364073782189368819741),(1704,8412526042313250930856),(1705,12483739711),(1707,56826413423925238221193362),(1708,98967590600734),(1709,2535581007247460636867287574519822),(1711,68915745429567472613580967),(1713,9298244509318241452204),(1714,851283145722814630),(1716,8523413693231168536710),(1717,101716571013289),(1718,6862977020473640075402),(1719,9335169526511208620205),(1721,1121514518809747640),(1725,846777896760860839),(1727,12322906976431257542726),(1728,623997044324487282614945054891),(1735,1067478470576758987),(1737,9298248997517256466510),(1739,1135040155125456912),(1741,963870387493060671),(1742,56826413423925238221193367),(1743,8486321992267675230262),(1744,68915671597550781978534031),(1746,102816552026166),(1747,138553297944777),(1748,24846642980786600741089406530492738447876611489798),(1749,102816551747638),(1750,70730683680984159992774825),(1751,1121528813870244016),(1754,972895731106365586),(1755,1040455770549117063),(1756,127558852501670),(1758,139104932790453),(1759,9187577558973266985127),(1760,623997044361407791257462669479),(1761,136905506881717),(1762,1053944579802652841),(1764,139100771778736),(1767,1139547607473193129),(1768,1085492869287575764),(1769,2072606),(1772,12765628834750780792858),(1773,7637780809464317075622),(1774,1103507267193020623),(1776,117570471175457090184601610),(1780,132503299317935),(1781,1139542659402473646),(1783,1121499123834814637),(1785,136901480038566),(1786,136351924822103),(1788,1117024664621293736),(1791,131955691233486),(1793,9298212923638247186507),(1795,9187451444436852465814),(1797,16644792440),(1799,8597218685024632193230),(1800,139100570378413),(1802,96768768655499),(1803,8929061902373466046630),(1805,132505177284623),(1806,1026941675816779983),(1808,1121528813668868272),(1810,128104850071694),(1811,8634058125027780444298),(1812,9298280541963685331113),(1813,891425031574052344718489354278),(1815,1085467577835462710),(1816,927841582420713487),(1818,102258272624663),(1819,102266795450391),(1820,1002761658176755697778466242579),(1821,13208386729564038815782),(1822,153825742750172195952898288667683769876514),(1823,1116996073896149165),(1824,128106460790951),(1826,139100503318704),(1827,76472970630178407433207976),(1828,8744810635517526139046),(1829,103366375415984),(1832,111225787635561995961163824),(1833,1121530462936334519),(1835,41875570509840065254837174078568734918),(1839,96768767614991),(1841,122406174417886809864421391),(1842,1040432681274704047),(1843,9150404784419448447030),(1844,599232499111769452597506064552),(1845,623997044361407791257462661287),(1846,16175112368),(1849,626472924366146514227314466984),(1851,136901815558313),(1854,1010267275345448851108805279782),(1856,1067455378080784550),(1857,75264635363083714307678375),(1858,4746653365566915461945481910894726),(1860,75264635363083714307678358),(1862,16242204843),(1863,9298276032309361516649),(1864,82209907541635740163252238),(1865,981897982156300431),(1866,114852565058373786857340957),(1868,9187564044322940010673),(1869,9334890271995076182182),(1870,1121530463808970936),(1871,111830250545370408986271794),(1872,932341339932188702),(1874,828762948898177171),(1875,1121523862846480534),(1876,75264229273503114548084790),(1878,1026919682966675598),(1880,1116991675178483832),(1882,16309338339),(1883,9298122849998177460310),(1884,9298249001915302977622),(1885,13355924648408021327914),(1887,8892172917825204510886),(1888,932341341543014539),(1889,9298244508215709925548),(1891,132503500611645),(1894,1121528813870096557),(1895,932341341542989959),(1897,104576695600647841765384221),(1898,1002758937318736161087940681743),(1899,9298262516566905512115),(1902,100949475365900790123339790),(1905,1080983764852793371),(1909,1134973634403524632),(1910,1121528813870317752),(1911,8043744286519219970071),(1913,8966158054153451397289),(1915,75264524637584925044097192),(1917,1139547609419653304),(1919,623997043402050974995499638963),(1920,8523413693231168274471),(1921,1035858154019414046),(1923,1080962878159519856),(1924,9298244509318241558704),(1926,132506721910957),(1928,1026919682966642856),(1929,108203104088588605979025455),(1930,1053910490579599466),(1933,10552519497139372679182),(1934,309517351944682999927846182926),(1935,131953543487662),(1936,111230473072524620821037086),(1937,14352080346988189212690),(1938,963817604559265807),(1939,139104395657389),(1941,981883686357368922),(1942,1116958684124274711),(1943,1139547609419407541),(1944,102257735753743),(1950,9298240005716868702286),(1952,8929075414271926919334),(1955,6789212565475876470904),(1960,91282754655763501980893198),(1962,596757829619378413292138127536),(1966,9298280542513306984598),(1973,102816686694576),(1974,74055635715979087561023695),(1975,1040450275608486038),(1976,136351992184938),(1979,8486349051803691532462),(1980,69823878775441777262977166),(1981,1135039612953878697),(1984,1121529913448792243),(1985,1080994214576505000),(1986,15827824379233628250134),(1987,119859249930267),(1989,1121528813870317751),(1990,9187582062569740214446),(1991,5111783787408652625982233968566452),(1999,66196326490279354777616518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e46308c850791 0x2e54218816114be 0x24a42828eed17ee 0x140c06488d3112a) (w 0x1f7446c88dd0a4a 0x2362282c8950c3a 0xb622fec7dd0476 0x1741488243102e)) (q (w 0x2ac10d8169043e 0x17c43c1869d0da6 0x21f443a89d30556 0x236444a88df0c9e) (w 0xf041aa47838fba 0x1e0c28685a10a02 0x1f7446c821f194a 0xd563ee88d90476))) (q (q (w 0x17c43bc80ab092d 0x193c16889d30556 0x7142fe8d630a1a 0x141475c811d06aa) (w 0x237c3ee88d9112a 0x359417e43558192 0x45c6b181b70362 0x8ec2f581cf038a)) (q (w 0xe240ad8ec28a0b 0x14142fec23b0b52 0x3243ee88d9112a 0x21d417e450586aa) (w 0x73c0e28e290552 0x23742fe823b11a6 0x1f7446c88950a0a 0x225466683550192)))) (q (q (q (w 0x141608e84d486ab 0x3bb22fec2b50ec1 0x80a3b0ce9d172a 0xedc30f88cf06d6) (w 0x1d944c787b900ce 0x366c44a88bb079e 0x23641f2835510c6 0x3c9410547838fba)) (q (w 0x325446e4817844a 0xbf415582c711a7 0x292a43ac84110ea 0x6dc46e82fd1d72) (w 0x237c28688750a62 0x34243ac55b0b2a 0x91c46e8a5307fa 0x5cc46a8a41147a))) (q (q (w 0x98c106879d02d6 0x205c3dc884100ce 0x2254112823d047e 0x236443e88ab11a2) (w 0x19b428288db0fba 0x366c37a876f0c9a 0x234a068c35510c6 0xdac2a184d313de)) (q (w 0x30a4155861f119e 0x167c286855b10ea 0x236446f80d10b42 0x235c3c188db0fba) (w 0x1d5424b87890ef2 0x22ec6cd811d0ece 0x2254309889506aa 0x2c546428db881a3))))) (q (q (q (q (w 0x2d64630830b0792 0x23642d080d1112a 0x32429e87830fba 0x17c2064c8950406) (w 0x237424b877912c2 0x21f444a86131d72 0x237428683551b36 0x1f7446c80c90a4a)) (q (w 0x235c4848f1281a3 0x34446a861d11b6 0x21f444a80c90a1a 0x3261aa88631b36) (w 0x346327804511b9 0x236444a80c90806 0x32644a86190fba 0x20aa08ec36b0f09))) (q (q (w 0xdac247420393be 0x2074412882907ee 0x2f1c4ce43559032 0x1e0e4d087668a0b) (w 0x1a421b9c39106e5 0x1a0407f469180ca 0x1004050809b0276 0x10062e187908137)) (q (w 0x119c2598ee310a9 0x2282340c9190962 0x1a043ad878580b6 0x1fa41ac832d11b2) (w 0x1e12340c4c90632 0x10d42588b5501da 0xe6c3408317133a 0x3b641388f70992)))) (q (q (q (w 0x209c1cdc17f1141 0x7260e484b08d03 0x1a0442a88d908ea 0xc6407684cf08c2) (w 0x21bc46383c90796 0x1f0c3f4806300ca 0x3b602e83cf104e 0x12cc4738ee30919)) (q (w 0x107c0964785893a 0xd1c37187dd8182 0x33c22389e9071e 0x133c46c8461153a) (w 0x188c3c286551636 0xf3c47b88f51166 0x14c0e485eb0fd2 0x1a544ed868d0f86))) (q (q (w 0x42409e86970e32 0x209c0768649100a 0xc40d2808e902f 0xb7c060899703aa) (w 0x22cc098812d05ba 0xbf2047c8f51096 0x110c47341319e3e 0x2102431c48d1083)) (q (w 0x209c0848863094e 0x205c48d4841900a 0x4f434a89db1082 0x209c07686490212) (w 0xd1c4f44817900a 0x2a742674841869a 0x21d61e788f7071e 0x3f422380890fb9)))))) (q (q (q (q (q (w 0x21d437180c108c6 0x2c6c46c80cf1082 0x22cc48d86550f0a 0x20143e183cf11ea) (w 0x1a340e485eb0fd2 0x1c64341869513b6 0x3b4324813d0d2e 0x33c07e4785904e)) (q (w 0x2c6c26788d908c2 0x33c23180fc90eb 0x2014254886290fb 0x192409e869513b6) (w 0x241a455c82701da 0x2f42958663064a 0xaac55280fd0c12 0x23c54388e70112))) (q (q (w 0x117424e80c5091a 0x23642368b1b08ea 0x1f0c1e788f71096 0x205c2f587e9100a) (w 0x1a0c34a89db0d1a 0x4f434c86790d2e 0xc6418487210dce 0x1a8438383db1392)) (q (w 0x22cc0e487851156 0x3b4413864911ea 0x14ac55288748dcf 0xaac4f6860911ce) (w 0x3f407d8461087a 0x4aa07dc0cf11ee 0x3ec044812d0c4a 0xc8c3b88657017a)))) (q (q (q (w 0xf6c1d489c90dce 0x22cc35089cb0e0e 0x1f0c1e788f51096 0x1a3440b87e9100a) (w 0x1a5c341869513b6 0x192409e8699131a 0x1e14455882701da 0x123447340fb8392)) (q (w 0x236458d849d154a 0xf3c47b83451082 0x10f609e869513b6 0x10f407d839310c5) (w 0x192409e869513b6 0x7243f4882701da 0xbc060887c81f7 0x1c1438486570d72))) (q (q (w 0xb7416f86708727 0x209c1cd80fa85bb 0xb7e067814081f7 0x2b74311860f1e29) (w 0x127440288e71b4e 0xddc26989168737 0x13d41cd847f0c2e 0x14d41cb88c70756)) (q (w 0xe441b185eb0a1a 0x18dc6d3439b920e 0x10f618689d50c02 0x3ec21e852b0735) (w 0x1a5c39f869513b6 0x3b43248681027a 0x11ec1e784cf104e 0x12e40b7439b8392))))) (q (q (q (q (w 0x1ce40d181670a7a 0x1a8437186a30e92 0x215423084630612 0x209c47b88f51166) (w 0x2c6c23a86a4887b 0x169421e88d908f7 0x10f648385eb11ee 0xddc3a484d30345)) (q (w 0x50423183f70d42 0x11ec46c80cf10aa 0xf4c1d5843d122e 0x23dc47a88b30752) (w 0x17ac3f487c3079e 0x1cfc07d83910392 0x1924340813d0d2e 0x241c1cd882701da))) (q (q (w 0x19541fc89ec86ef 0x21041ed86df0726 0x22407e43938c92 0x10f606087dd083a) (w 0x2f43198f2305b9 0x2a1c07e853f033e 0xd341a884f909ea 0x31421e8d13069e)) (q (w 0x169422b845b0632 0x122c48d833307da 0x2c6424e899d0b82 0xe4c46c8b1b08ea) (w 0x241c1bb837306ea 0x23dc47a884b1166 0x1fa440287c3079e 0x3ec1c881c90bd6)))) (q (q (q (w 0x1a544df89db0d1a 0x4f434b873f0d06 0x209c07686490d02 0x266c46c43518736) (w 0xf3c1e98841118e 0x266c1c988d886eb 0x212c45988c706e6 0x20143e183cf11ea)) (q (w 0xd8c0e485eb0fd2 0x1a544ed80fb0722 0x1a0409e86970d06 0xd4441380ed0c92) (w 0x245c26b8f0086e7 0x19ec009802f0cbe 0x212c23f83ef07ee 0x33c1d4880511ea))) (q (q (w 0x239a009c82711b2 0xc2435180130972 0x21540a0846108c6 0x23d445988d9019e) (w 0x192409e869711ee 0x2fc4cb4013904e 0x2a1c07e8055033e 0xc24390846d011e)) (q (w 0xfd4065802f0cbe 0x246c2458917097a 0x2a944ce88e7024e 0x4c21c8b1b093a) (w 0xdd41b983a90756 0x212c459839b06a2 0x1f0c1e788f711ea 0x7242f587e9100a))))))) (q (q (q (q (q (q (w 0x1a3407d839106c6 0x1a5c341869513b6 0x1a0409e86990cf2 0x4e41380ed0c92) (w 0x228430e861f02dd 0x1f0c1ba83db0752 0x3ec1c883630fd2 0x1c1441380ed0c92)) (q (w 0x17ac36d86550dde 0x187c6d3408f8392 0x228446c8b1b08f6 0x12a4096808910fa) (w 0xea41e986b90182 0xf3c47b88f51166 0x1a0c34a868d100a 0x3b4324813d0d2e))) (q (q (w 0x67c16e40898c46 0x122c29f809b0c66 0x17042d288e702ce 0x2c6424e8333154a) (w 0x13d446c8b1b08ea 0xd341a3884109f2 0xf6c1a28307069e 0x188c04789070112)) (q (w 0x1abc35886550e0a 0x212c37886db0dde 0x1f0c1e788f711ea 0x7242f587e9100a) (w 0x26fc4ed80fb0722 0x4f434b873f0d2a 0x209c07686490d02 0x239c1b8890e8113)))) (q (q (q (w 0x26741998aa50c2a 0x4b40608d13068a 0x22cc58d8475093a 0x7243f488f711ea) (w 0x4f434a868d0722 0x209c07686490d02 0x4c3e1880500a6 0x23e07d83cf0112)) (q (w 0x344c3ee8463088d 0x23c46c80cf1082 0xe443f488f51166 0x1c6434a868d01f6) (w 0x1924340813d0d2e 0x4c029882701da 0x23e3e188050112 0xdbc473861b121d))) (q (q (w 0x3ec047809b86da 0xb7a047c0890026 0x1f741e288d90632 0x26c4638d131336) (w 0x4c029808f06ea 0x4f434a868d0112 0x3ec1b183910d02 0x209c3e188050fd2)) (q (w 0x23d4459864901da 0x2eec2454013879e 0x226269877e80a7 0x82478382770549) (w 0x23e172818111ee 0x71416c8299151d 0xaf4152409b811e 0x23dc04d82091e0e))))) (q (q (q (q (w 0x314c46c409b8302 0x1ddc2d986f90632 0x30616184b0817f 0x239c48784a7017d) (w 0x65c08c861d0182 0x41448d890702d2 0x63448b809b100a 0x184c04781c50c32)) (q (w 0x714119821e811f 0x26c04786f3008e 0x30405f408f8316 0x245c30e82a5121e) (w 0x46c4738619094e 0x2fe082891b120e 0x3c1c05f82bd0af5 0x5a447b808f0412))) (q (q (w 0x20143098181031a 0x35ec0cb408f8136 0x2fe16185bc8137 0x2fc00a8e6b0549) (w 0x246c04786490c32 0x3c1a047c18d0c26 0x9dc10d8d6b03ea 0x30630984b0817f)) (q (w 0x23c59d80cb802a 0xaf41608f06811f 0xb640238b8481db 0x23dc30f8043017e) (w 0x584047829b053a 0x239a021c0ed038a 0x9fc78340bf89be 0xa8c0c08e830136)))) (q (q (q (w 0x2a3c0478ccb0de6 0x86204dc0430196 0x8246a48e77059a 0xa401182a3049a) (w 0x23dc547809b000e 0x26e0658043011e 0x2c47b8d490435 0xa8c126809b039a)) (q (w 0xc6464c40ed8086 0x1cfc5b184fb118e 0x3ee34a869713b6 0x326449584531841) (w 0x4e403288c70af2 0x239c3e184d301f6 0x8544878105009e 0xb6448b861f100a))) (q (q (w 0x17742ea8e4b0c3a 0x3a0c48d8f0705c6 0x6044838613151e 0x3b40b4829f031a) (w 0x26c00281cd104e 0x23c06280430196 0x36fc2de404391ee 0x129c401408f857a)) (q (w 0x23ec2a4409b922a 0x112c777881c81db 0x1e0c10640fb81ce 0xbf2096c16901fb) (w 0x15d450a41678596 0x2cdc272416f82b6 0x86611c8ca483eb 0x247211cc6111901)))))) (q (q (q (q (q (w 0x19443278917015a 0xb3617880828533 0x10ba16ec0630e81 0x6d47b542df924e) (w 0x392183c75b0536 0x184c5c78c031696 0x1e345478cf900fa 0x95c12c8b55060e)) (q (w 0xa6c50e8023049a 0x114c6868c0280fb 0x33e407286130c3a 0x95c12c878d151e) (w 0x2874011829f049a 0x3daa03ec07d0536 0x1f414d8613179a 0xd8477f407d84b2))) (q (q (w 0x96433a8537061a 0x8d43c64307849a 0xc2612685330436 0x239a1a2c4851ded) (w 0x173c599434d8cf6 0x209c41687f1094e 0xa6c7b5434f903a 0x2f34048830686a3)) (q (w 0x96409083510c26 0x141c01580e1053e 0x173c2c640918536 0xe2a090c827105a) (w 0xc221a8c4b3096e 0x349c4724309839a 0x1d841a2436d91d2 0xc2412c824d0c26)))) (q (q (q (w 0xa7c048829b143a 0xd1608186048613 0xdb21b8c4cd0795 0x105a1b6c5af07ee) (w 0x3dc58d4373885a 0xc4476b830901ca 0x14081860504de 0xa6c12c82570122)) (q (w 0xdcc30240f78c26 0x11e477d426f98f6 0x2a241c184d486eb 0x6d418380e519b6) (w 0x96433a82cf05fa 0x1f407b8309000a 0x93414d829f0122 0x19d203ec61304ae))) (q (q (w 0x39aa048c2c50a62 0xb1404882a70866 0x1f412682590f1a 0x3de062873c8123) (w 0x4fa12cc0cf11bd 0x6cc70b429b819e 0x34bc3a041b3835a 0x209c038834c86ef)) (q (w 0xd36463891b100a 0x3a72162c2c51de5 0x305a1c1c2bf0baa 0xafc12885d50e2a) (w 0xe462fc87148717 0x35a40028d051ad9 0x3542254393831a 0x295401488388737))))) (q (q (q (q (w 0x364a1bfc37f0702 0x33da1d5c6190c26 0x21a460e83b51346 0xf6e3098876876b) (w 0xfd41b4851118a9 0x13dc27d801b07ee 0x24c409c848b091a 0x1e543c4869d0e46)) (q (w 0x134c3fd84a70cfa 0x170446488bd020a 0x231430c861f05b2 0x20f430e82e3011e) (w 0x6340c08a8f1186 0x22fc43088c7119a 0x184c0b480ab05e6 0x3d41b8408f8106))) (q (q (w 0x30840748cc481eb 0x63410a80f5075a 0x17741b4c0150052 0xbf400a8f1f1d06) (w 0x59417186190c3e 0x184c14e80ab0c92 0x20c402383b487df 0x11646e0852b031a)) (q (w 0xfbc3098619002a 0x2ac1798649015e 0xa7c14e808f0106 0x28ca047c0c50052) (w 0x11646e081b1031a 0x186416c82e3002a 0xbcc3248613011e 0xa7414f80830156)))) (q (q (q (w 0x9021dac2d1011f 0xbf40d6821103de 0x2ac14e808f076a 0x19246f98014811f) (w 0x192403e8014853b 0xed4047829c876b 0x40c42d8a50811f 0x376c0588d490452)) (q (w 0x27d4449889b053a 0x192400a82c3011e 0x226c1bf8368853b 0x8442ee85d50bb6) (w 0x3a0c13f8beb042a 0x192400a80ab0586 0xd5c1d6437f93ea 0xf2c1bf80df198a))) (q (q (w 0x8440c680290792 0x3a0c13f8beb042a 0x192400a80ab0586 0x226c2ee89a313ea) (w 0x192400a82c31d06 0x4e21bfc0ab13ea 0x1574085862b0d26 0x17444f88970d92)) (q (w 0x1fe453586150c2e 0x384417e88a71f1e 0x17041bf8d4b0466 0xa740c681811d06) (w 0x228406280150586 0x23c4fa88930156 0x2047c0830c92 0x23c09cc8770c26)))))))) (q (q (q (q (q (q (q (w 0x4e2047c08305e2 0x370214ec08305e2 0x334415382a504ea 0x186400a82c31d12) (w 0x604104437f8c26 0x82615382a5151e 0xa7404780ab06fd 0x192400a437f8c92)) (q (w 0x13fc22c43b5853a 0x56c3098ae51806 0xfbc309809087df 0x2c841268c1d1346) (w 0xed416182a7054a 0xbcc1bf886110d2 0x20c14e808f0156 0x38447c7437f8c92))) (q (q (w 0x9d40c085b51a96 0x3a2466882a7054a 0xdfc4fa80150586 0x1924055808f053a) (w 0x38442da8e6a811f 0x33440c082751e8e 0x17ac15382a51d12 0x32721bfc0150586)) (q (w 0x20921dacd510302 0x1cf43c4882d1a42 0x3a0c2e0826d092e 0x7c4535821b00ba) (w 0x185c26c838b076a 0x31450e86150c1a 0xb0c17e82db1cca 0x9fc7c7426d802a)))) (q (q (q (w 0x9b47a08e830c72 0x541618e6505fa 0xeb41ab895e84db 0x541618a1d198a) (w 0xda47cf839686af 0xd5c14680f5075a 0x84410a8f8f0bba 0xa414f818d1d06)) (q (w 0x8dc00a82c3143a 0xdc401580f4851b 0x3d401184c281eb 0x37cc70b80b10452) (w 0xa3600a82c3051a 0x142c66d802b01c9 0x8a460383610a6e 0xb0c6f98e170162))) (q (q (w 0xd5e30784d5002a 0x3a0c10a85db1d59 0xb0c50e828d06ae 0x3ab2146c237002a) (w 0x37cc74182150baa 0x8dc119828d116a 0x23c1bf889304da 0x541618a1d0bd6)) (q (w 0xf341cc83ca842b 0x2054798874084db 0xa3618e8169018a 0xa321abc4ff06e1) (w 0x2d2a146c31d19c6 0xd141d2899b1bba 0x1e4005804b0206 0xda601482c3143a))))) (q (q (q (q (w 0x11e40f2802b12bd 0x287450b8b55068a 0x37cc058802b8586 0x52146c28d002a) (w 0x381a015c0b10056 0xb721b8c01508ea 0xb763da88151362 0x1f2c3fe80630535)) (q (w 0xb7214dc7f10f56 0x5a418e82dd99c6 0xdc400a82c3054e 0xddc40c428d851a) (w 0x854146889286ef 0x18e46df4215811e 0x6b40c482fd051b 0xdde3db837686ff))) (q (q (w 0x57474d82c106fd 0x6b452b437f8582 0xe2e160815b02ba 0xbb45f581b51f01) (w 0x37cc0ae8e1702b6 0xdfe160837f0716 0x22921c5c787118d 0xdfc1ccc8a10ca6)) (q (w 0xe6410a437f842a 0x336c10984c6874b 0xd84752853701ea 0x39146078e891d06) (w 0xb0c6f585db180e 0x3d6307860d09aa 0x191454689270789 0x176470e43ad8bf2)))) (q (q (q (w 0xeb45aa83c58c6e 0x37ac70b8a1d09fe 0x183426a8bf50586 0x30ec16e43ad8c1e) (w 0xbac5f58f83075a 0x13540b481911472 0x183c3068e171cd2 0xb0c6f5831d143a)) (q (w 0xe941bf808f1126 0x2adc26a8d2a875b 0x3a24741860d06c2 0x20f42ed8c07181e) (w 0x385a217c2c31c22 0x1834161818d01ea 0x2451c8e1681eb 0x183407a8e730867))) (q (q (w 0xeb43078e11085e 0xe941618a1d06fe 0x37cc1b08b3c81eb 0xdfe1288dc310e2) (w 0x228432880f5114d 0x4de09b80f5842a 0x856453864f1149 0x3ac41d2c64f10b1)) (q (w 0x4de09b8214875b 0xb0c6f9802b054d 0x1d5a015c137002a 0x9d47538e9d0b32) (w 0xb0c14f824f04a2 0x39422986c0826f 0xf242a68c60849f 0x2d34081800b00f2)))))) (q (q (q (q (q (w 0x3e2c74e85dd14be 0xa940868e990052 0x4de1618a1d026e 0x9cc13f8e9d163d) (w 0x4de161813717d6 0x2c7c0148ecd1471 0xf7c205429f854a 0x167c0f286150c2e)) (q (w 0x3b340fc8c4b035e 0x2fac14f8f471e1a 0x6be1618a1d0bd6 0x28740d7823d0e85) (w 0x5209bc1370586 0xac09b81af842a 0xa6448f402b81ea 0xa664d8813e826f))) (q (q (w 0xae07a81290055 0x5b214fcd0500f1 0x102e2f0815d1746 0x1b0211cc2390791) (w 0xa7c29c43c38786 0x8e41e18ab106b2 0x15d42b98009001a 0x13542fd81230b3e)) (q (w 0xaf41f281250c1a 0x93a004c2fb0582 0x11f4152828101c2 0x19142188a6904ea) (w 0x183417c816d0b2a 0x18f42cf42398bf6 0x267453d823905fa 0x183c00483e5024a)))) (q (q (q (w 0x93e30889828473 0x1f7c40e84670bad 0xa7e1f288eb119e 0x205444a82490ad1) (w 0x12c14f88a30fae 0x1da444a429f80ba 0xa7c1e483631362 0xf9407282a1029e)) (q (w 0x2c03c8e26829f 0xcb42d08aed029e 0xc641ac832f0662 0x29ec597849d16ae) (w 0x2411c830b049e 0x18342fd860f07ca 0x2607a808f0056 0x54015c64f1195))) (q (q (w 0x260048892829f 0x11a424a8a1f14f5 0x6342b78ab10a72 0x48c4fe859f09ba) (w 0xb046a882c307ca 0x8e611d8e6d057a 0xed2127ce111c8d 0x39b40ae81290ad6)) (q (w 0xd6472b41298476 0x394c29c830d143e 0x167c0918e6d0ada 0xe44310429f87ca) (w 0x136408b825516aa 0x35446f4827f053e 0x167c0fc8129049e 0x274c73283e50246))))) (q (q (q (q (w 0x8ec73688930472 0x184c004c0f50012 0x30ac5e6830681eb 0x4a61618beb1eee) (w 0xb6427f8ab90295 0x7bc22c8369032e 0xa940c8824102c2 0x2f3409482c30546)) (q (w 0x35cc61041ef97d6 0x65c081826f01ca 0x176c2ee82110c3e 0x28e41718e4b06fe) (w 0x604741818b031a 0x2a3c104807d0546 0x32c0c5c2c3143a 0x32c00441978012))) (q (q (w 0xb8c077800e8197 0xa407281ef05ca 0xb0c50e82a3054a 0x9643f740ef8c26) (w 0x1f02069c0d30e82 0x18c3e187c90eea 0x17041a780d303df 0xf3c266822516aa)) (q (w 0xfbc5f5850d02d2 0xb3c0488f5d054e 0xc74077807d049a 0x187430f82c3143a) (w 0x2f62069c613026e 0x2d2c7c68129167a 0x3a4137860916aa 0xe2c069802108ea)))) (q (q (q (w 0x184c1618197011e 0x34e00480cb0c3e 0xa8c077c4ff1679 0xd0422b8d7300fa) (w 0x11d4137860916aa 0x187c30982c30042 0x1fa406788d88043 0x8940f786c50e82)) (q (w 0x28e41e78c29069e 0x14340d88191099e 0x11646e08b95086a 0xc742e08f8d0bce) (w 0x6460b482c3143a 0x20643ed80cf1175 0x13fc2668ae506ee 0x6446df8b550c06))) (q (q (w 0xb0c047831d02d2 0x65c30e861f0c26 0x24065802101a6 0x37cc03e82a68043) (w 0x84069c2c300fb 0x2430c80090196 0x32e30c80088043 0x43465481031f15)) (q (w 0x28e41718e4b13a6 0x21c15280cb090a 0x17ec06981830122 0x8400482c3143a) (w 0xb8c1d28bac8197 0x1d0404e80e48323 0x5a404380c51952 0x89415182a51eee))))))) (q (q (q (q (q (q (w 0xeb417e8165049a 0x541018cf90322 0x8fc5088bd8810f 0x1874043815d0bc2) (w 0x32c047831d0c26 0x276010800919f2 0x37240c882d10a65 0x33e404e823b13a6)) (q (w 0x32c00a80210012 0x53c30988cc813b 0x32c01080090472 0x237c0318194832f) (w 0x24843e487ef11da 0xfdc0858140832b 0x202447580cf00c6 0x193c06887c70fda))) (q (q (w 0xd6429c8f55032a 0x15bc30f8b570632 0xf940918a9b0aee 0xaf41d6820305f6) (w 0x2332068c0150582 0x3d409b80d1029e 0x23c04e8197063a 0x32c00a80210012)) (q (w 0x2092004c0090c32 0x274a010c8271e42 0x11bc1d7409d8556 0x3461878e208197) (w 0x742020c2f30081 0x39b416f40f58c26 0x53e17381908283 0x2fea0c8c1251529)))) (q (q (q (w 0x356c047419596fa 0x746179880e832f 0x17b20f7c3e5089d 0xc2c1cf420985e2) (w 0x93617983a28473 0x1ca127c2f30719 0x33c099407396d6 0x95632988488267)) (q (w 0x3ea052c3030149 0x2df461040fb8872 0x9be5be833284b3 0x12c214fc08f0d79) (w 0xbbc243405980b2 0x8e618982388543 0x39ca160c64f0801 0x2dac14d42bf857e))) (q (q (w 0xb3e11b88668537 0x30e216fcb6b0d0d 0x193c21f42f18a4a 0x1f0a179c0151c16) (w 0xbca183c7c70ca6 0x374c10142f38c22 0xed2197c015061f 0xcc611d8d6f1c8a)) (q (w 0x20244758b631225 0x61c09b43339242 0x32442fb89128683 0x248440487c711d6) (w 0x202c09988de869f 0x23b2099c9210fde 0x1b8a1b4c8eb0c9e 0xc721bbc4a50942))))) (q (q (q (q (w 0x24347bd8085010e 0x2a1c32b82ab064a 0x38406f8995006a 0xfb41fe845f018a) (w 0xf4c18c848f1396 0x128423089db0d06 0x1a5c34889c9094a 0xdac35b87130d2a)) (q (w 0x1f2448a810b195e 0x240448187ef1016 0xd3c32788b910ae 0xcbc00481af0c3a) (w 0x541b484b10c92 0x193c0c3408785e6 0x21c09b8615069e 0x54324832f0012))) (q (q (w 0x193c3e3408785e6 0x276c76940df8f92 0x32bc30a8695026e 0x193c40488dd069e) (w 0x21c17983690c92 0x2400a80df00ca 0x4cc1a040e1865e 0x37c032808701c2)) (q (w 0xbcc004801506d2 0x18343964087865e 0x21a099c08701c3 0x3140e341878c1e) (w 0x71e324825c835f 0x19141b085df08f9 0x71e0e3849d099e 0x6be15281af0545)))) (q (q (q (w 0x132425a85051785 0x71c14081af0a36 0xcbc17980090752 0x184c0c381330b4a) (w 0x894324831d09d2 0x5b417e85950b32 0x16947938433010e 0x5b427486130266)) (q (w 0x21a0d7c5e1010e 0x4fa0e3c2bd0c7e 0x35a422d869d018a 0xc6421683b90e06) (w 0x19241d4850b1566 0x9242fa425d879e 0x115c14c8697127a 0x2c12e837309ba))) (q (q (w 0x19140ee85c1000a 0x34f426684cb07ce 0xbec0e3857502de 0xbcc00481af0556) (w 0x61c26a8649065e 0x143430981330b4a 0x1784043816d09d2 0xe4c0d5807a835f)) (q (w 0x6340e38e150442 0x6bc11d833113a6 0xbcc00483a90bc2 0x4cc2d2818709aa) (w 0x21c0b684e90c26 0x2f642058742830f 0x61c17482eb05ee 0x1694043816d09d2)))))) (q (q (q (q (q (w 0x4ce32981c90266 0x246453a860f0be5 0x192404387c70012 0x4cc475832f1012) (w 0x8b43a0418785e6 0xdda0d7c0c5063a 0xdac35b869107a6 0x161432a85cd0216)) (q (w 0x20243e388eb030e 0x192409988b711fa 0x188c19782f30012 0x5ba099c015010e) (w 0x39146a88221031a 0x54183823b1432 0x1c403287b10f7a 0xcbc043813300ba))) (q (q (w 0x1946ac40158012 0xf5437f40878022 0x243f7882d0f92 0x184c73441338ca2) (w 0xbac70882fd186e 0xb0c0b0815b0266 0x385a0b7c4ef002a 0x440da81b11b9e)) (q (w 0x118479786090d52 0xf545e787a913d2 0x5432482c30012 0x1e2c37f8010830f) (w 0x5400482bf1ab2 0xb0c0d9401189de 0x112a0d9c15d002a 0x385c06286a908c2)))) (q (q (q (w 0x71e00a82c3054e 0x13e418e85890419 0x5740e381690302 0x1c6439f86130022) (w 0x34dc38186fd0cda 0x241908649030e 0x4ce0b781330023 0x1b8c15d846301fd)) (q (w 0x19cc0a980bd0daa 0x15602a80571a46 0x216433f82c5114d 0x24c018805504c6) (w 0x19e4191831b012a 0x1a5c34c866f0d06 0x33c09f83d503f6 0x24343f7882d0f92))) (q (q (w 0xa0c45c88571202 0x5416185eb0012 0xc609986510c92 0x5402ac2c31d35) (w 0x6060c0831c82df 0x19240b48743041a 0x184c34c89a11d36 0xb0c2f58ce7027e)) (q (w 0x3c20c3c649002a 0x208c078c52d0ba2 0x5416186131ab2 0x5416180f0838f) (w 0x5bc116818081e3 0x1efc3f280cf030e 0x71c309864901e2 0x3d1c3a182a282df))))) (q (q (q (q (w 0x5416185eb19ce 0x19aa0b7c16f030f 0x3a0c1c28ab704a2 0x303c15f8deb1d12) (w 0xea40b7815d0bb6 0x5be00a82c30012 0xc20d9c0f10365 0xb72018c13302de)) (q (w 0x18343098e1702d2 0x10e43248e11063a 0x54161803102c2 0x2140b485fe8063) (w 0x1a644d088a700fa 0x1f2406781fb027e 0xc448687ef105a 0xb0c2f58ce70266))) (q (q (w 0xc63288649002a 0x11d40c581af08b9 0xb0c03e81690c92 0xd640774085802a) (w 0x3bc04280ea81df 0x194420184750c12 0x21600a82c300fa 0x194404286130f91)) (q (w 0x3bc3088bc2810b 0x182479786a91c2e 0x54161837508ea 0xc4042889501d7) (w 0x54722805481df 0x21407788a680ab 0xc72018c0310ca2 0xb0c0048e111a5a)))) (q (q (q (w 0x34bc0c040ef802a 0x6cc00483a900aa 0x6062b8882c8267 0x22d455b8e8d0a15) (w 0x3a0c1c28cd113f2 0xc742ed8c0f057e 0xea40998d2f010e 0x5416185eb0012)) (q (w 0x604077813380ba 0x3be32886490012 0xc407786130301 0x2c5a018c0090ca2) (w 0x34dc0d888d908ea 0x22840bf813c81df 0x209c00487c300ca 0x3c1c077896e82ff))) (q (q (w 0x8946f78beb05c6 0x10c0b4831d041a 0xb0c004828300fa 0x26344508649002a) (w 0x1940bf86991342 0x2400988270f86 0x2012018c0310c92 0x37aa021c80b0ca2)) (q (w 0x5416185db1d06 0x4423a87fc81df 0x6240d88801162e 0x1eac0328015030e) (w 0x202c07787f10012 0x3aa008c6510062 0x2c1c06787fd010a 0x384417e831d044a))))))))) (q (q (q (q (q (q (q (q (w 0x202c032801105d6 0x243e587f10f56 0xc432480150586 0xc4402865102d2) (w 0xb0c0b08e9a8023 0x3432042c01501a6 0x303c15f8251156e 0x37cc00483a902ba)) (q (w 0x3be00a82c3054e 0xd943fe832102dd 0x4cc1ea87f101d6 0x2404288050f56) (w 0x31406980310c92 0x541618011054e 0x2faa008c0310086 0xdfc0ad81b505da))) (q (q (w 0x37fc1af82590a6e 0xb0c30480090752 0x3dc1b84031802a 0x383c2498da681a7) (w 0x34a075cb1b08f6 0x12ec08a40d38022 0x19406989b1112a 0x243da889d102a)) (q (w 0x8c45df84e281a7 0x133c69c858b093a 0x182401885c10a1a 0x1184232841d16aa) (w 0x1c643ae844d0896 0x1bec37e89d7137e 0xb0c06783211dba 0x1f5c3fc88a70022)))) (q (q (q (w 0x22744488837002a 0x243da806507aa 0x3aa067c0d30106 0x225423a86090062) (w 0xb0c2f58ce7019e 0x228400483a9002a 0x33e07b8cd08063 0x185434c8081113d)) (q (w 0x3e3423a84590532 0x87428686030eb6 0x229c1ea801110ba 0x5416188a103f6) (w 0x2440a80650062 0xb0c40a8065019e 0x240188011002a 0x142c2aa8a548103))) (q (q (w 0x2adc00281e510d6 0x352450b8229068a 0xe146688e650162 0x241d489f5031a) (w 0x5416185eb19ce 0x2c404087b48163 0x20630e80318062 0x243e08f1d0bc5)) (q (w 0x2dac69780810f92 0xea43d587ad0f62 0xc403e818d0012 0x1df2067c0150586) (w 0x634301875b1f1a 0x34e00a82c300fa 0x27043ae8d3902fd 0x4410686c30d76))))) (q (q (q (q (w 0x34c28680cf02d2 0x1f40c6831d1a5e 0xea400a82c30062 0xb8c0c340d38012) (w 0x3ae00a8def17d6 0x19430f819710c9 0x20c49c886f10da 0x3ac11280d316d6)) (q (w 0x6240c680cf0102 0xb0c018807d0012 0x62c0944081802a 0x33e0408031002a) (w 0x33c17186191b81 0xb0c018807d0102 0xa3402a4031802a 0xc41618beb1b92))) (q (q (w 0x38447344055802a 0x30dc0d982bf030e 0x15430980150586 0x184c01840558062) (w 0x2c469780fc8103 0x89402a80110752 0x5a4004808110ba 0x4404282408023)) (q (w 0x4601880810366 0x6340c3860f01dd 0x2040d980111c22 0x15401880150586) (w 0xbac07881868023 0x445f58e451b92 0x54161803100aa 0x8ec6af89d28023)))) (q (q (q (w 0x1f400885eb19ce 0xbc2018c0150586 0x2adc5e240559d9a 0x43474c8f8b0706) (w 0xb0c00483a9054a 0x8f411f8187002a 0x174c5aa407d8022 0x7e42cf84cd1566)) (q (w 0x339c6f48261030e 0x8ec01889d30bd6 0xc600a82c30022 0x11ec59f83e705e9) (w 0xc4152810301ca 0x3994167807b0016 0x241d4823b01a2 0x79400885eb19ce))) (q (q (w 0x1f2018c0150586 0x339c0868e9907f6 0x8ec00a82c30bd6 0x211c40a407d8022) (w 0x11400480c50612 0x2ac11d831d002a 0xa9a03ec07d0022 0xc74697807d025a)) (q (w 0x241d482250476 0x2ac00a80450586 0xc464b407d8022 0x1f45f581f10022) (w 0xa6440a4081802a 0x34bc05587651382 0xbb4040831d0752 0x2ac02285fb0012)))))) (q (q (q (q (q (w 0x1f45f582730022 0x60c0484085802a 0x17ec16185eb19ce 0x214048c0150022) (w 0xea42d1852f08f6 0xb0c00485eb19ce 0x9cc04882ed03f2 0x4403e8beb0bf6)) (q (w 0x285c5aa4009802a 0x39a412d8009099a 0xbb404082c314b6 0x2fac2fd82730122) (w 0x3b34008807d002a 0x17ec139809105da 0x5403e8beb0022 0x1d6c26685a08013))) (q (q (w 0x21600a807d0022 0x13340058ca103b5 0x9fc10f8b55068a 0x312c07581870062) (w 0x2fac00880850a62 0xa94151802900fa 0xc600a82c30012 0xc40ad8081163d)) (q (w 0x1f45f5800900aa 0x5416180110bf6 0x29141b689fa8013 0x2414e40118fea) (w 0x122c392813c802b 0x1f7c066887e8063 0x64c0d686a680ab 0x327c0da8ca480fb)))) (q (q (q (w 0x21615a88ea8103 0x1ea048c0cd03a1 0x23b2055c0070016 0x2400040b19c06) (w 0x33e0048d528003 0xa22068c26b1a99 0x11cc26740d387ca 0x155c11140e58322)) (q (w 0x1984037813e81d7 0x3be08481071bc2 0xcb452f86d91521 0x3de37584b881e3) (w 0x2a844d1899b0821 0x28ea07ecaa50856 0x16842cf850d0ab6 0xd7c2cc85368207))) (q (q (w 0x1ecc53a8886821b 0x36d2094c8890fee 0x9c19f80ab06e6 0x244a013c50b0446) (w 0x144442988b71c7a 0x163c270850f0a26 0x184c44f412d8b22 0x5be30988968267)) (q (w 0x26720bfc36b076d 0x19439d41819136 0x61e3aa85428307 0x62665784770fed) (w 0x10a0c5c9931055 0x12c20a418d808a 0x12e4ad899b0796 0x1fda0c9c92309e9))))) (q (q (q (q (w 0x6b615a81978012 0x13ea05dc07f0175 0x49a0bcc32702f2 0x6b43e541278c2e) (w 0x6a40cf84f6835b 0x26141d08ada833f 0x6ce2a5889e835f 0x32820dacd9f110d)) (q (w 0x1d3429141c78426 0x70e35a81c28393 0x24b20eec0090fa9 0x3a7c3e441e58a1a) (w 0x1d8a0fdc7bb0f8e 0x108c41240118022 0x209a10ec823103a 0x3332114c7c300c6))) (q (q (w 0x1c7422342318c32 0x1403a8406847b 0x1066f080408483 0x926682818f1869) (w 0x94628181b70a75 0x4540b48cfb0ff5 0x1fc43d580cd052a 0x193436987651382)) (q (w 0x17c428687291002 0x170c32984970ef2 0x1d143e584670ffa 0x65e0cb8809035a) (w 0x6b64168775104d 0x96e3a184811a1d 0x335c62d80291889 0x9b418b425d99b6)))) (q (q (q (w 0x9ce06687ec84c3 0xa062988c6b0c11 0x982146c4411621 0x2130c33719e2) (w 0xbe449a42998c46 0x1860178060853b 0x27c44148a431085 0xa8e30c8623104a)) (q (w 0xa9666d833709b5 0x5260a281490a89 0x3fe0ea842101fd 0x228c3098299123d) (w 0xa9e0db816c83ab 0x1d9c39e875518b1 0x1dac050848e8577 0x4463b2872b0222))) (q (q (w 0x1faa15ec2111ac5 0x222c414880709ca 0x270430f88e90012 0x75430981370eca) (w 0x75615a8294826f 0x154215fc4670735 0x14451642c382b6 0x14946c04051879a)) (q (w 0x88472083ca858b 0x140216ec5a1059f 0xbc656d85250782 0x3a4a09bc1371145) (w 0xf9c1f285590c36 0xbce2ce859f09fa 0x1fb43078eeb0f01 0xbd430a813685eb))))))) (q (q (q (q (q (q (w 0x11841bd899b0fca 0x23c23a87e3152e 0x1cd459542f58fb6 0x23c3298767129a) (w 0x11bc3f187db1346 0x1fca183c4750fda 0x18b42a2826b03c6 0x1de43c487550bde)) (q (w 0x1dfc24b8767083e 0x170c32787450582 0x11ac0c887ef0ab6 0xe3c3f187d90f9e) (w 0x78e3f284d30fda 0x4b411281ff0cb1 0x6ec0f38169068e 0x3b427b8b2b0a86))) (q (q (w 0x1d744a687550326 0x1d9c2e385c506c6 0x143c3c08307092e 0x134c0f187e90ca6) (w 0x1f843f2868f026e 0x1fb423984610872 0x23c54b838f08ea 0x11bc3f187db1346)) (q (w 0x24642412d8fce 0x13540dc8cdb1eaa 0xde47bc84750b4a 0x11bc4d1812d1336) (w 0x1aac3f18a970fb6 0x78e30687ee825b 0x1fa20f7c23903dd 0xdec4cd81ef05ea)))) (q (q (q (w 0x11d43ed89a3025a 0x4b623787e3152e 0x1f5c30982990fdd 0x1ea403287cc83df) (w 0x143428083190d12 0xdac24b87790bde 0x1fbc3ef85c30c9e 0x184c30f813709aa)) (q (w 0x11d43f684610c32 0x7bc09687270fce 0x9ae30b81368473 0xefa11cc2390fad) (w 0xf543d442f58b86 0x1c9c09687e70eea 0x1f9423a87ed0a1e 0x7bc3f481e30472))) (q (q (w 0x170c30987ee83c7 0x1fa423081ef0f02 0x78c09b84750fda 0x78e3eb82390fca) (w 0x2acc23a823906b5 0xc1e3f1846f03c6 0x156c269836b030d 0x64409b87df0ece)) (q (w 0x1f9430c861f03de 0x1fb43f7864f0fce 0x2acc11c812d08e6 0x1f5c3f1846f03c6) (w 0x4b623a83070e4e 0x170c0c3c619026d 0x10433841e38fda 0xa8411381bf0f9a))))) (q (q (q (q (w 0x1f643e780670f3a 0x1ea400487d50fc2 0x2a4424a8da68083 0x29ec1f285810322) (w 0x4b43e980410fb6 0x193c166864d0d3a 0xacc3f287e70fde 0x243ea87ed055e)) (q (w 0x4f2020c2ab19f2 0x19c40a9829f01de 0x15943e6805d03a6 0x18b43e58e250ab6) (w 0xb6c1718d511e12 0x33e402089d30476 0x1f3c15582b3055e 0x78c3f187e10fb2))) (q (q (w 0x125c3c4864d0d3a 0x193c00487d5059a 0x1063f687e70fde 0x8ec7848e3f1ac5) (w 0x244409b40ef8012 0xa54062861908ba 0x143407787d302ea 0x1b4c3bc80410be2)) (q (w 0x1f54166864d092e 0x1fb4327812d0012 0x1fbc0f187e50fce 0x3c43e840418c3a) (w 0x89409140f1991a 0x10602087d68323 0x1d3a0e9c4a70f95 0x1f7c14c81d30f4a)))) (q (q (q (w 0xa34022840507da 0x4b43f18b1b1ba2 0x74e3ed80410fde 0x74c352812717fd) (w 0x49e020812d0fc6 0x1f8c18680f117fd 0x1f4c3ce81dc81e3 0x1e20e9c05d00ea)) (q (w 0x8941e481d30476 0x1e618b84ed183e 0x3c407b80450fca 0x49c1f2812d12b6) (w 0xf720e9c0410fc6 0x18642e441dd9d6a 0x10d4568860503ba 0x49c53d81d30856))) (q (q (w 0x24920e9c041025a 0x1f540cc878b1552 0xc641558009109e 0x2b4422b8605018a) (w 0x256c3f2842b086a 0xa0453d83a9011e 0x143403c812d07ca 0x3c407b81d3032a)) (q (w 0x29ec1f2895b008a 0x1f8c3f28041024e 0xcdc0254041825a 0x18743f3404b87ca) (w 0x42c03287d70e26 0x10402587db0f9a 0x1fbc14c87a9025a 0x1cdc6bf40418f96)))))) (q (q (q (q (q (w 0x10467587de8097 0x10430987d68083 0x1e607e8b4a8083 0xb02078c4d30bd1) (w 0x187c09b87df094e 0x18743f3855d0c32 0x1043f481ef0f96 0x3de3f686130fde)) (q (w 0x9bc34d80790fb5 0x1f8c3ef8da70216 0x194407b81ef025a 0x1f2c02087e90fde) (w 0x1e630987cd0f52 0x45426281e90fb5 0x31405980e30922 0x2a941ac8cff08ae))) (q (q (w 0x654326869d00f2 0x7bc07b80090fc6 0x184c3f78651025a 0x1ea426580410fd2) (w 0x45203cc6190f9a 0x1e2a07ec0650396 0xc7416485a9038a 0x89411686091876)) (q (w 0x13543ba87730a1a 0x268c30e884f0fce 0x1a744c780fd0fb6 0x243f1864d0eca) (w 0x1fa43f7865103de 0xf3c07b86130082 0x1e43e687a9099e 0x1f5c03cc619025a)))) (q (q (q (w 0x1ecc032887a81ef 0x49e259864681fb 0xfdc3ef846711d5 0x1cf2096c44b089a) (w 0x69410641999e62 0x1a5c333816b1596 0x244a0d2c6991342 0x184c48a864f008a)) (q (w 0x24520e5c90f113e 0x72e0e586510266 0xeb20e9c3f70191 0x109a0eec16502be) (w 0xcc4cb84a907e6 0x18404a8a4101e6 0x22cc47a81bd0cee 0xac466406180ce))) (q (q (w 0x1f2432887c28057 0x91c1228a4081e7 0xa54149816b02e6 0x194444441e38c92) (w 0x18820f4c009111e 0xadc6ce41ef8b4a 0x129c0fa805307da 0x1fa430f88e71dc6)) (q (w 0xb1c0984053904e 0x7d60f181868263 0x192409f86970cce 0x112c030832a844f) (w 0x5d401980f900ae 0x1d0404a809302e6 0x54c11285c10d96 0xaac15682fd0c0a))))) (q (q (q (q (w 0x14c06481a5044e 0x24cc4ed87190cf2 0x4fc34a86970d32 0x4c4138229019a) (w 0x194447a88b30fd2 0x6f40a280090c92 0x14e0dd81fd0262 0xfcc09780570959)) (q (w 0x2a4170812b07f2 0x1b8436b80bd020e 0xa140a9869f1482 0x6f40a28227055a) (w 0x1a340b9816b0d2e 0x1924066813f0d2a 0x154c054406180c6 0x290404c80bd020e))) (q (q (w 0x5ac06682ad050a 0x18406481f502e6 0x4fc3a086970cce 0x1fbc11680cd00c6) (w 0x240445c891b105a 0x7a4004864900a6 0x1944480405381e6 0xcc71c409391ea)) (q (w 0xab404a81531482 0x6f40a287e90026 0x194403087ee812b 0x1d041c78173012a) (w 0xbf46738225153a 0x20bc22382270556 0x1a640d287190cf2 0x1924031813f0d2e)))) (q (q (q (w 0x118404981e90bd6 0x18600484750192 0x3e64168651104d 0x14c23a817b00c1) (w 0x14e07c80f30012 0x1860bd80cd00f1 0x185c31984a711cd 0x3c4c27b81370a82)) (q (w 0x2432886cd120e 0x243411688f08263 0x170409881a59236 0x18243028af70a1a) (w 0x6340f481cb08ea 0x1a5c39f8695137e 0x3e40318649027e 0x18c0d2413181e6))) (q (q (w 0x38ac2698186834b 0xa5415686650e9a 0x19443f486cd120e 0x6f40a28af7034a) (w 0x199c0cd80930bd6 0x192409f86970e7e 0x3e403080f300c6 0xb8c172804903d2)) (q (w 0x184c0e5818d00a6 0xfc44cb42278012 0x29c520824b063e 0x5140de869f0d8e) (w 0x5cc0ff80948473 0x3fc1568239052e 0x6f40a286490fd2 0x14b40b48db8812b)))))))) (q (q (q (q (w 0x194411681a50e82 0x112c6a0838f012a 0x20bc1138461153a 0x1c6433c81310192) (w 0x1a5c34c86830cce 0x57c0cd8061027e 0xb9417b82e30092 0x3e4031805305b6)) (q (w 0x7a40c680f30126 0x72c00486490c26 0x3a4437140538182 0x4bc02b841f07ae) (w 0x41c05482e10256 0x1a7c52086d7017a 0x5143cf82ad02a6 0x5ac34b8651037a))) (q (q (w 0x1a54346874102e6 0x33409f86990cf2 0x38202bc0630c92 0x15c142809383c6) (w 0x4fc3a086970cce 0x205445380cd00c6 0x1f5c3fc87b519c6 0x226444888a10ca2)) (q (w 0x24324805310ee 0x199c04940538396 0x18c15a813f0d2e 0x1f5c3da88a5042a) (w 0x192444c8891008a 0x72a02bc0530396 0x1a5c333805703ea 0x24e3248063027e)))) (q (q (q (w 0x38aa04ac61900ad 0x2431a890b09a6 0xff430f83688183 0x290405e81070152) (w 0x8943a08173050a 0x3047bd814f05fa 0x16144048095026e 0x18c09f86970e7e)) (q (w 0xaac67c82b50c92 0x19943a6805300ae 0xac40e581bd055a 0x15c30981450126) (w 0x22e2049c053008a 0x22dc32780958c26 0x2402054c053008a 0x23f205ec64f0c26))) (q (q (w 0x14c04980bd008a 0x14a049c0570152 0x193c3f640a9808a 0x2a430980bd8fde) (w 0x37a049c0570126 0x15c0498613008a 0x193c6d2405780a6 0x21dc0048045111a)) (q (w 0x18402b40938012 0x1f5c00480530126 0x14c0498057019a 0x14c022830e80af) (w 0x5380ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2064447),(1,163424407602926079720237907974),(4,183),(6,1026919682631073931),(7,1026919682631073939),(8,40213893525859268897552254628077748274),(9,131950053294161),(10,63),(16,111230473644551592485453854),(19,2732170718537223545937775866277027373062111398),(21,1135043459364692046),(24,27808651527887142542065678),(32,16174997528),(33,138554572283932),(34,16712081537),(36,9298239976027773534337),(37,38689574240771459292643390),(40,8634058125027579355278),(41,128651517878315),(42,981884780364947479),(44,1135039059909247105),(45,9187442421844166434945),(48,842273189567651863),(57,157244794028079),(60,14429937688),(62,623994626214580098034163835014),(63,14362787991),(64,1040455770481967273),(65,516126),(66,9150566894760553275417),(67,810742502201614351),(68,38689906390266022139150398),(69,4612231017210392854588),(71,639039),(72,16624464202816157001129998),(74,12550373443),(75,927808049665204302),(77,1135035756072116315),(78,132503769047097),(82,2028471242300489109506482273075206),(85,13825630351),(86,136905371951218),(88,9298212975317508284491),(92,1089987120515678387),(93,64685279801646617910739091),(94,138555109154840),(95,326707296303444012920361277736956966977567),(97,10551816859179364302865),(99,8633913992243559088167),(100,14362787926),(101,119311441690744),(103,1523775),(104,1000293334364073784938147889181),(105,132505044082827),(111,138555109154832),(112,2072690),(114,74962293209726507498004688),(115,12618090910408166268998),(116,9187568539678377894089),(117,1058457524607697038),(118,4722848421910810181674),(119,9298276038364058419375),(120,896306371617738378730550288463),(121,138554572283920),(122,1121528813870080169),(123,1761304),(124,138554572283934),(125,103371201177185291808202822),(126,927841582420582415),(129,4888575750733854282908680588066872),(134,1049465171041722536),(135,104581381537580953562406990),(136,4722776351121827160083),(138,10551893428619366809617),(139,623996742093032377854448730280),(142,38689611206323248063561770),(144,911200040096166672032875282462),(145,132506722099376),(146,16175112400),(147,626468390562272579184525697228),(148,594281947732454701589537931295),(150,103372308143959300899389462),(153,16980459626),(155,1982578),(156,12214329398),(157,1288063580369010710),(158,1288063580369010702),(159,1288063580368977934),(160,132505983983792),(164,199018853261347),(165,91819019944070),(166,842269349062525062),(167,9150436343705391923329),(168,124804368777350),(169,14905419600110310195234),(170,74962256293718157952106630),(171,95117554827398),(172,99515601338502),(179,9150431837357522419880),(182,16980517096),(183,16980328538),(184,13208413748962376736809),(188,13208332681419566800903),(189,14362787863),(190,10847144907794660253702),(191,12322906976431257542670),(192,139103053611194),(193,264946674421302464850604245009),(195,1532018),(196,86444911127164215275806734),(197,136345415245854),(198,138555176263708),(200,132506722099249),(201,59485062437019639940397353020015870024),(202,9298280542513307295960),(203,9150148073742861320220),(204,6862765290260271456278),(206,13959405657),(207,1612345298024603689),(209,7302553858654636807934968194465862),(213,1089990971020664967),(214,76171181554819358693769246),(215,1121528813870227632),(217,1053968769125081187),(218,8634112154473641828406),(220,74962330121229603585056975),(224,1342097980676988938),(225,1819512526527094794),(227,8892389103801390686351),(228,15053083657681976754216),(232,1734183115005848895502),(233,963870383533678675),(234,93696215411453014768295958),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(238,1135043460908548225),(242,1612416773058781282),(244,138554572283958),(246,66801232157986431163744398),(247,1135035763589070963),(251,1121528813870252205),(253,916151800548384033569820262416),(257,138555109154846),(259,4722645732437975711782),(260,2066283055127776673814),(266,138555109621889),(268,1085494515534741673),(270,916146359718112981084990226462),(276,131948911910927),(277,13577348635934796931113),(280,1859771),(286,1932092624492707862),(288,8486434621845811880075),(292,9150666051479267565703),(294,1771099123350428106769),(295,1771099123350428106766),(296,9150666051479267647654),(298,4464621029225822404656),(300,623997044361407791259610415304),(301,75264524642111064458494120),(302,571997215260460429914624344232),(303,1089971177462849682),(304,69823399137573463825432678),(309,1794162),(310,113813212414094),(313,1116958681976791063),(323,8929197027406663696571),(324,114363102224523),(326,8486475169637500330190),(332,1024063),(333,157244524453916),(334,1026924631440089256),(336,4722830383870988599310),(337,69291039897282905879930517908848566302),(338,4746655843864993281921077015306378),(339,139104395665577),(340,9187505471139035340972),(348,846824135369716858559388114966),(349,4219253743425422801922139166597142),(350,623994626214584597785366323367),(351,12618117929805699014681),(352,4612231017211466842174),(353,8634125667475641458857),(354,76171514199766513923522731),(358,516151),(359,70427603770432002836521102),(366,72845455409661261185933454),(367,594280738806801738289658585130),(376,75264524642109966758838415),(377,596758434229920698548530503823),(378,37783396492999086156791868),(398,11677450286),(404,12027664488512367419398),(405,12027736546106405347334),(409,856730678662757894595763888159),(410,12322785372643577421855),(413,1040455772629491847),(414,1040455773166362759),(422,623994323983066660771692265519),(424,1139539363417907338),(426,856727655831627959765636988954),(427,8597223189173478154382),(430,1135044011537080521),(434,38990809517446439962329105),(436,1135043460169998426),(446,7600851288121161105542),(451,10552375329724494503958),(452,8597218666330316988586),(453,1135039061318180942),(459,8855486620551492485288),(460,136355549495425),(467,8523382168583599734931),(469,927844335696650318),(470,9298276004824792498305),(473,131944684052510),(475,1504246261309063182),(477,1504245711217672206),(478,623997044324487282064853745838),(479,4612208498113751007292),(482,9335174032309725364431),(493,16980033590),(497,9298244509316563935374),(501,623996742093032377856596467912),(511,12470404365078758055954),(518,96768768565387),(519,15705268330),(521,9150638968851158327395),(524,10588822942266880737311),(541,1876187),(545,16107921520),(546,1540279456911474758),(547,1540279456911474710),(548,11142342353119804121105),(571,1288077325875011598),(573,75264118800223499019993288),(580,1558296054712647754),(583,1558295504352788506),(587,27717009470),(588,128656552321179),(600,138555110064257),(607,72846414644858892733243558),(608,7505115550093248009750285254524978),(618,16242262243),(623,2596457949037800486361735711146015),(626,10551947467966604615705),(627,127008962429102),(632,127005338452137),(651,100065692762255),(654,8080516174183870578843),(655,13282160193960348811304),(656,13282196222757367775272),(657,13282196226605859799080),(659,9335137995816125046960),(667,1080992019110232232),(668,1117020816129196200),(669,9150666051479267508390),(687,8892357580805170086086),(692,284753715345052500267926495246),(702,1135039063399415980),(703,1080994218401956011),(704,1135037413930541228),(705,76473450457222096489210063),(715,104580717400684026562592794),(717,1040455772025577647),(724,8486322025807343861928),(729,38689869393186286123597850),(731,27506272499037494252396573),(733,109412029908202684592807978),(735,15680250435441118732358),(743,1080992561818869790),(754,100057638731799),(765,16980582641),(766,38690090862199910749888537),(771,1121523865061097589),(788,9335106457972940046507),(792,70730204160208885702017159),(799,139100301918376),(800,2072805),(801,70730646913613845308473515),(805,16175112399),(806,28992077886),(811,14351864145614343323654),(813,14499438098204019736582),(814,8634058129976053031050),(816,14942159955973048975366),(817,15089733908562725388294),(819,3449143),(820,15827788350986566361114),(822,3547439),(824,14315123789751604543522),(828,3481873),(831,1135044011537260713),(833,3449113),(834,599232500292505204447992463560),(837,1035927973007777808),(846,3547423),(860,14647165200672710262850),(863,896344759624742092240539213854),(864,936862535235518598),(869,3318087),(870,8855473083357954695207),(871,102259883237391),(873,3547447),(878,1139543211708645552),(881,14942313105852063088706),(882,1035908187906162790),(889,1080944184179867760),(890,28186771518),(891,98967590600732),(896,1053962164874338334),(901,1116972981198831736),(902,3187027),(903,1053922586415644778),(904,2072604),(905,534822439094622209959486767118),(907,16980230222),(908,3449175),(909,10551816859179364335633),(910,3514711),(917,3514715),(919,1288077325875011610),(920,69520097636362101646024718),(921,12765664863547799822362),(926,576494839244439566),(927,3449191),(929,1026919682631073959),(930,4612231017210124419128),(936,3416427),(937,4722645736836559159318),(938,3481963),(940,15052930516600733884422),(943,38690090731581227435180057),(945,27918336062),(946,28723642430),(947,28455206974),(949,576494839244472342),(950,10552519497139372679190),(951,3449203),(953,4612194984014522073136),(954,4612194984016132833342),(955,38689869460746876463071270),(959,4722888963654916128830),(968,4722929496601989447742),(969,1053941280395296874),(971,9187559540726467076264),(972,3383667),(973,37783101309046415067316241),(974,4722830383871055749134),(975,2066283061724846432270),(976,316947410474810426097557692478),(977,4722722301327148498961),(978,38689574245281106435366974),(979,15975961257584114221070),(983,1932092074401251350),(994,4722758330125778149402),(1018,4722888963653842223154),(1032,846820508149126327687409426454),(1040,4722911475605067776056),(1050,136904768676024),(1055,1089990971021189321),(1062,34456821063449881121734662),(1063,136903694917813),(1064,1026919682631098536),(1068,1135006073687965820),(1080,136905507012789),(1081,4722776344522677002254),(1148,136901815607472),(1160,60148782410283459019259942),(1171,125359158403281),(1173,113813011112078),(1178,8412566580757278351528),(1182,3449209),(1190,3481959),(1196,74962256293719262832951494),(1198,8523422700980246069390),(1199,8412692695292820635790),(1205,8486430115490425069607),(1208,8043712770668483002454),(1219,132506990739663),(1222,3481935),(1226,1134987379708313724),(1229,1040449725382910154),(1230,139103523545288),(1232,3481903),(1233,125358554357967),(1235,10588710352276196474902),(1246,1040432131183337622),(1247,3416445),(1248,3514655),(1253,14315123807345938333762),(1257,132503769120943),(1261,3416411),(1266,1139543211708653646),(1268,26599578080276728162492430),(1284,1053905541636317214),(1286,8486484121854260568154),(1290,9150670557827942449320),(1295,132505715417264),(1300,136351858475181),(1301,70730204169238078947442826),(1302,8634058125027579117706),(1303,8486484158686758821927),(1306,1135037413930401964),(1310,75264524642109965081100456),(1311,1288168046523809839),(1312,2170465435547780508135207559380998),(1313,1135043453391888414),(1315,16980091048),(1318,1630414672786972770),(1322,8633913992245169733770),(1326,66524279136286),(1327,1085492868750647503),(1329,13208332681418425950255),(1330,1058466322848465038),(1331,14020088508102268911676),(1333,103915594293390),(1334,96218677321870),(1338,279806791001833873330267201553),(1340,9298086821201158496334),(1341,132505916866767),(1346,13577366650333239574576),(1348,1040449725315760270),(1351,102816686661805),(1353,113812943978638),(1355,125358889951436),(1357,132506990534832),(1360,1026942225236975816),(1362,125359158419656),(1369,132506453704913),(1370,9298280542513307254996),(1374,136905573990569),(1375,819684822149750799),(1376,819750793317179407),(1381,11437373169657520111647),(1384,136903627784342),(1386,117651435413527),(1387,132506990739625),(1388,13356005721448725102666),(1389,1121528813870252208),(1393,1040449725517127830),(1396,2089335797133173826439968242941962),(1409,114363102478471),(1413,38689574240771459292577806),(1415,70729023428980979902242951),(1416,8486475169637500305608),(1420,75264635363109006095343816),(1421,136903963369680),(1422,14765654105),(1426,15906570445),(1432,1035883993079472151),(1436,1121530463808970968),(1445,1040450275608510671),(1449,10551893428619366842385),(1451,8634058125577939419334),(1453,102260688543771),(1457,104576695564619044209549341),(1459,117659958239255),(1465,792729753094414482),(1470,16711983320),(1474,119857170538634),(1477,118211594018951),(1479,1135041812513841332),(1487,1035945570160394329),(1490,131955691249870),(1491,75264524642109967228846280),(1493,12617908281),(1494,1116996623987441784),(1502,114852675792886373922201692),(1505,8929206035155875692742),(1507,132506990485703),(1508,13318999609771288756258),(1509,114852565094406983399596124),(1511,62127843434526),(1513,1089975025887764626),(1518,1089990971021205705),(1520,1135039612953878729),(1526,8560329705972183711912),(1529,1121521666105204940),(1530,1121523315976560841),(1545,968376736504135827),(1546,1612416766616059942),(1553,116009685147786),(1559,100065692762251),(1562,74962256293718159898493070),(1565,1044962122311327951),(1568,1117010367546597430),(1574,13651153627726985224245),(1579,968382784086392978),(1584,9298244509318241714379),(1596,13208332681419164295238),(1597,1089990971155439762),(1599,1040449725315375251),(1603,12618090910408166268950),(1605,122407096840658888262115334),(1607,819754099772031030),(1609,13651153631026661310546),(1611,1085463729074946190),(1612,932356186829086859),(1613,8486322025257252274310),(1617,1049465169229701254),(1618,1040428282691272873),(1623,10551947471814895312910),(1629,1103514961828012178),(1631,972895730300936330),(1632,1089998118115131558),(1641,788210208669253766),(1642,1914089222441812010),(1643,69823804979453883109982342),(1645,1040455773166624934),(1649,131953877983279),(1654,12214550582),(1658,8412692696942356586638),(1660,132503702012077),(1662,932341891634380939),(1666,127008760782983),(1671,1121528813870399654),(1672,1022436975872401546),(1676,1053969319686791334),(1683,13651113095330943262770),(1686,5301985295),(1687,13824811023),(1692,111225898279992691517685777),(1693,1121523315976298665),(1698,19948973322278186973741062),(1701,102266662387880),(1704,8412526042313250930856),(1707,56826413423925238221193362),(1708,98967590600734),(1713,9298244509318241452204),(1716,8523413693231168536710),(1721,1121514518809747640),(1735,1067478470576758987),(1739,1135040155125456912),(1742,56826413423925238221193367),(1744,68915671597550781978534031),(1747,138553297944777),(1748,24846642980786600741089406530492738447876611489798),(1749,102816551747638),(1750,70730683680984159992774825),(1751,1121528813870244016),(1754,972895731106365586),(1755,1040455770549117063),(1758,139104932790453),(1761,136905506881717),(1762,1053944579802652841),(1769,2072606),(1772,12765628834750780792858),(1776,117570471175457090184601610),(1780,132503299317935),(1786,136351924822103),(1788,1117024664621293736),(1802,96768768655499),(1805,132505177284623),(1806,1026941675816779983),(1811,8634058125027780444298),(1812,9298280541963685331113),(1813,891425031574052344718489354278),(1815,1085467577835462710),(1816,927841582420713487),(1818,102258272624663),(1819,102266795450391),(1821,13208386729564038815782),(1824,128106460790951),(1828,8744810635517526139046),(1832,111225787635561995961163824),(1839,96768767614991),(1841,122406174417886809864421391),(1843,9150404784419448447030),(1845,623997044361407791257462661287),(1851,136901815558313),(1854,1010267275345448851108805279782),(1856,1067455378080784550),(1858,4746653365566915461945481910894726),(1863,9298276032309361516649),(1866,114852565058373786857340957),(1872,932341339932188702),(1876,75264229273503114548084790),(1880,1116991675178483832),(1883,9298122849998177460310),(1885,13355924648408021327914),(1887,8892172917825204510886),(1888,932341341543014539),(1891,132503500611645),(1894,1121528813870096557),(1895,932341341542989959),(1897,104576695600647841765384221),(1898,1002758937318736161087940681743),(1902,100949475365900790123339790),(1905,1080983764852793371),(1911,8043744286519219970071),(1921,1035858154019414046),(1923,1080962878159519856),(1928,1026919682966642856),(1929,108203104088588605979025455),(1933,10552519497139372679182),(1934,309517351944682999927846182926),(1935,131953543487662),(1941,981883686357368922),(1942,1116958684124274711),(1950,9298240005716868702286),(1960,91282754655763501980893198),(1974,74055635715979087561023695),(1975,1040450275608486038),(1976,136351992184938),(1981,1135039612953878697),(1986,15827824379233628250134),(1987,119859249930267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e25b85730c89 0x24e447864f1119 0x80c06f824d019a 0x2a60048045017a) (w 0x241a060c0cd01ed 0x24a07fc90d0ca2 0x18c04840938012 0x24c06f820302ea)) (q (w 0x14c048c045017a 0x2434327890a820f 0xb940a78f7b0257 0x2272098c045025f) (w 0x2b42d284d5077a 0x7f408381310012 0x2b60838131042a 0x3dec02280910255))) (q (q (w 0xcd4015410780a6 0x40412e8319011a 0x1354230847d0a16 0xc4410a8619164a) (w 0x7740fe8009146a 0x14c0e881690256 0x1a644c686970d06 0x18c04980cd027e)) (q (w 0x852046c6490406 0xf3c1b283191a32 0x23454d859f0056 0x3345f081d102d2) (w 0x24c101812b00c6 0xaac51480df0122 0xbf402280bd0152 0x41c05680530012)))) (q (q (q (w 0x24671a8814811b 0xf22056c649052a 0x894054410787ca 0x244a046c053011a) (w 0x2f1a054c9150c9e 0x26742598b570c76 0x25aa095c08d096e 0x93c0e882250a4e)) (q (w 0x21ec6978819019a 0x14c09587db0012 0x2794092808d13ca 0x13a40b64125811a) (w 0x4c60b6808c8257 0x13520a7c7170119 0x9743608b8b0b72 0x11bc277852904c2))) (q (q (w 0x4ac0048583066e 0x4ae53d836107ca 0x4b438f869d00e5 0x18345ab81370632) (w 0xc4404685fb0c22 0x324309817b08fa 0xf9453d83610256 0x240928131029e)) (q (w 0x49604685fb03fa 0x59a095c60d0119 0x15a406441318012 0x225c3eb8815152e) (w 0x34bc23080090c92 0x5b431d8593099e 0x4941d486130c22 0x15cc275812b026e))))) (q (q (q (q (w 0x2704039412b811a 0x19c10580738d86 0x18442cf87b5044a 0x49402986490c26) (w 0x4c2033c12b011a 0x19140b685df0b32 0xfa42fd81811566 0x184c09580670c82)) (q (w 0x19e0468a47011a 0x19247c38713113d 0x4ac78188128257 0x34b4039820f145e) (w 0x18f42cf8529099a 0x14c004864902da 0xb9c033823f024a 0x1ce0468611011a))) (q (q (w 0x23411f82a705f9 0xf6a033c07300ce 0x24443b40738012 0x1944450408d8012) (w 0x19444874091914e 0x1840484125922a 0x7a4029800903a2 0x239a095c06701f2)) (q (w 0x18c07c414f8ca2 0x234126417381e6 0x14c3da881519c6 0x606309808d80ce) (w 0xe620d2c00910ed 0x74c01841cb8c26 0x246c771825d094e 0x135433f834d11ce)))) (q (q (q (w 0x186430f822d026e 0x139c0468061049a 0x5cc095817501fe 0x1924079804301f2) (w 0x12c402981fd0012 0xc6033818103d2 0x5940af81630091 0x14e0a788ec8087)) (q (w 0xc2009c3d50025 0x187404840618c1e 0x19e022803100c2 0x4b2046c27105f9) (w 0xb8c10a40ff8e32 0x53e17182fc8257 0x19c018861d0429 0x193c47e403180c2))) (q (q (w 0x58c0ee40619202 0x4c43078dc480cf 0x1924018831d05fa 0x33402041738c26) (w 0x3e1c43b820915aa 0x5ec7c240418012 0x2b454b86d10192 0x11840208813103a)) (q (w 0x15c0b68593099e 0x392409b81690732 0x1844322860f0c1a 0x184c0b9816504f6) (w 0xc7417e82ab0012 0x1b72020c6490062 0x184c1cc80410996 0x10411d81ca8083)))))) (q (q (q (q (q (w 0x1063248031063a 0x32202bc0c115a9 0x2b62308475190e 0x1c640568dbd0c7d) (w 0x24085813b0d2e 0x183409b82331cee 0xc418e804100ae 0x5b603987110c92)) (q (w 0x132c0938351072d 0xf143228601096e 0x29d44498e491c2a 0x190445087b5015a) (w 0x5a438c889f0ff2 0x15c1c382090d2e 0x4dc15585fb1cee 0xbf4306861316b6))) (q (q (w 0xc740b680410012 0x5bc03986490062 0x1063078dd30c22 0x36a2039c3f70b6d) (w 0x13dc0bc85890b0e 0x5b60328edc824f 0x86c7608b0f0295 0x1924018831d0c86)) (q (w 0x183c02082e705d6 0xa5c122812682df 0x17409b816909a6 0x29b4306821b0132) (w 0x5b4449864302de 0x1fe4307889f113a 0x66c44888371132 0x205402b87b51142)))) (q (q (q (w 0x1924018831d046e 0x17ec17482eb1a96 0x104173800910ee 0x1a5c39f86670872) (w 0x49e34c898d0cf2 0x352c11b860f1b59 0x10417382e905d6 0x5b63248031063a)) (q (w 0x224c02e864314d9 0x10e4093811508ee 0x15c3da816d0c1e 0x1924018831d102a) (w 0x21dc17482eb1a96 0x49e02082e70012 0x32423a86391579 0xbac6a58009024e))) (q (q (w 0x49e02082e705d2 0x5a402b89a7027d 0x224c724881500ca 0x1f5c091859d056a) (w 0xe6445282c30f6a 0x21dc6a58237024e 0xbac17482e70c1e 0xc418e80090082)) (q (w 0x49e10a80418c92 0xc74258861d01dd 0x10409386490062 0x6dc0d88ebe82db) (w 0x12c411d812702da 0x1924018831d0082 0xac1f282dc824f 0x8ec004805d00ca))))) (q (q (q (q (w 0xc418e80410962 0x363c4cd40658c92 0x1b2c19589e90192 0xbc277817d0d5a) (w 0x40429c81a10066 0x19c0048461143e 0xf9434180bd024e 0x8ec0158a9b0246)) (q (w 0xa54018831d0962 0x19409f86970cce 0x104049805701be 0x71c2c0402f8c92) (w 0x5a410d802f099e 0x4fc34b8667052a 0x24c02b80df00ca 0x241f282cf1536))) (q (q (w 0xc74258823b0246 0x10401586490062 0xad40a788a4805f 0x2f40b0802f0556) (w 0xc74258823b0126 0xbe02086490062 0xce1d681f90261 0x8ec0158a9b005e)) (q (w 0x1924018831d0962 0xca015c041024e 0xc7402084b10476 0xbe09386490062) (w 0x3a02019c0410255 0x274c155829502d2 0x1a5c333802f0066 0x15c06f8065027e)))) (q (q (q (w 0x104258823b0126 0x4063248031063a 0x2a42a284d11a09 0x1ec08081cf022e) (w 0x86c1108e150376 0x274c155829502d2 0x156c01781610066 0xc418e84b10476)) (q (w 0x199c34a8751024e 0x37c032813f0d2e 0x1924020809300ae 0x272a017c02b0752) (w 0x101432b80c90636 0xda40a38247003e 0xd9c3cf8295086e 0x9ec13c817f06de))) (q (q (w 0x274c05481370556 0x24d40e786191aa2 0x2f40308009038a 0x133409386970cce) (w 0x1a644c683b70996 0x2acc20d8065027e 0xf3c1b282ff00ce 0x12c411d802f0b3e)) (q (w 0x37c3248031063a 0xac020809300ae 0x27200fc041042a 0xbcc10a8295025e) (w 0x7c10d821f02d2 0x199c0178a1509de 0x37c032813f0d2e 0x12c411d809300ae))))))) (q (q (q (q (q (q (w 0x1924018831d0082 0x7e0208203024e 0xc7411d801301e5 0x4e02086490062) (w 0x7c022804101f1 0xbe022801e8057 0xc7400482c90b51 0xce00f86490062)) (q (w 0x56c176883500b5 0x16a40128ca302ba 0xcc17e821b043e 0x1924018831d0012) (w 0x242019c041003e 0xa5415582fd053a 0x17409f86970cce 0x329410d821f02d2))) (q (q (w 0xc418e80570066 0x10c0f4802b0c92 0x242015c041005e 0x182423a803380b6) (w 0x8cc02c801f0012 0xc74015802f0082 0xc72030c6490062 0x11d432480310066)) (q (w 0x104017801f0012 0x19630c80908067 0x213c048828700b5 0x18472080331b86) (w 0x10411980490012 0xc740158237005e 0x19e00f86490062 0x13542958f6d004d)))) (q (q (q (w 0x187430286090c3e 0x164004805b08ea 0xac01780410466 0x7c3248031063a) (w 0x104017809100ce 0x9e020802f00ca 0x7c43887971b85 0xbc02082330092)) (q (w 0xc418e802b046e 0x2f0a024c0270c92 0x16c58d8d730926 0x16400f80090122) (w 0xcc02480410466 0x14dc1ac830d021a 0xc418e802b046e 0x18401780270c92))) (q (q (w 0x1040a78090804f 0xac16882ec8057 0x9c0f8805905f2 0x4c0c1402b8082) (w 0x2f0c29b83370716 0x182430f80531b4e 0x2402d80f3109e 0x370c04881cf024a)) (q (w 0x15c73b82fd1e22 0xac0f4818d01f2 0x9c00f80410086 0x4e3248031063a) (w 0xf3c02981830715 0x4c267861f1346 0x2440e78125109e 0x63473b82fd1e22))))) (q (q (q (q (w 0x10c07c805701e6 0xc7400f802b004e 0x1040f486490062 0x1640e280908027) (w 0x1924018831d0026 0x7c02280270082 0x13c64c40138066 0x7e63f83370e16)) (q (w 0x304c11181cd0e15 0xc643bb8f70804f 0xae00980b708be 0x187464c89111225) (w 0x5a4015870b009e 0x23c30c8137004e 0x4c00f890b0752 0x326c5168e270686))) (q (q (w 0x1d944e0813d00ba 0xea404781050c3a 0x464057800b000e 0x2e00984ef1056) (w 0x26f446e87c51119 0x20ac005890b18fe 0x23c08280af016a 0x3b3a005c0130752)) (q (w 0x193200fc0770c62 0x32bc40440278026 0x187c47587651382 0x23c536805d1056) (w 0x2eb4015c0130752 0x94c5478eb0805f 0x2c015802f05b2 0x95c12982ca805f)))) (q (q (q (w 0xc45d682d88063 0x2e005802b005e 0x246200fc01f0e15 0xf2c1f2836315b2) (w 0x1d9c18c87551932 0x23c48584d30eee 0xbe00980750752 0x14041e585991bf1)) (q (w 0x1dcc1f289188063 0x8941d4808f079e 0x244c005801f19fa 0x187c30989210c3a) (w 0x11140ce84888067 0xd8c3b2871d0e56 0x23741fb80330792 0xbc0188319066e))) (q (q (w 0x1d467e822302d2 0x4dc48984d5003e 0x186430e892111d6 0xac00586130c3e) (w 0x2e00983a9011e 0x4c4898b0b11d5 0x1e94313877e803f 0xa643b387550a86)) (q (w 0x12a015c01306d6 0x1acc19286b918f2 0xdac07681c11a8a 0xbe00986f50e7e) (w 0x7c24e83cf01c9 0xbc01e80391bb2 0xff41fb83f511ba 0x156c2b185650056)))))) (q (q (q (q (q (w 0x1d5407885431232 0x1d943b380ed0e56 0x2484475829906d6 0x244c309861f09a6) (w 0x242c30c81370c3a 0x232c0fe88fd116e 0x2232018c0130016 0x222019c009059a)) (q (w 0x166c3d2890b084a 0x186409b84d507ea 0x195c4e58057111a 0x2d4c18c801d0226) (w 0xf444c689c10776 0x1d943d1811107a6 0x23f445b801f0ece 0x244c475836b10a6))) (q (q (w 0x20ac019805d0026 0x1f1c30f861d1196 0x304c139888c803f 0x85c4158f2d11ba) (w 0x1d403b870b0016 0x1cf4415401f803e 0x174019801f0026 0xce14c88a6803f)) (q (w 0x246a020c0130ec9 0x4413890f017e 0x170c3bf40438026 0x1e42022c01307ee) (w 0x12600984a30ace 0x97a027c5a509a9 0x169420b40538b4a 0x16e00985ee80b3)))) (q (q (q (w 0x1042030c0130be1 0x4c31540658b4a 0x226009858c80cf 0x18ba048c0130c59) (w 0x4c2c840938026 0x2d6009873c8153 0x1d4a05ec5a51569 0x4c3af40bf8026)) (q (w 0x3ce2d28bc281bf 0x1bd207cc013092d 0x4c3b141018026 0x4660098766821b) (w 0xd72092c0130ed5 0x16945ee41278b4a 0x4be00987a08257 0x962074c5a501d1))) (q (q (w 0x16940ca41318b4a 0x53e0098b0a826f 0x1dfa0aec0130eed 0x4c69c416d8026) (w 0x5ce2d28d9682df 0x39aa0bcc5a50cfd 0x4c103417d8b4a 0x606009879c82ff)) (q (w 0x13020c1c5a50371 0x4c410418d8b4a 0x66e2d2883e832b 0x6aa0cec5a50571) (w 0x4c15041a18b4a 0x6de2d28bd28357 0x16ca0dcc01305bd 0x4c39841c18026))))) (q (q (q (q (w 0x72e2d28684838f 0x2e3a0e8c5a51975 0x4c26f41d38b4a 0x78e009887283bb) (w 0x472076c01301d9 0x16941aa411d8026 0x486009812083d3 0x1fd20f8c5a518f5)) (q (w 0x4c08141f58026 0x7e60098bbc8207 0x42101c0130bf9 0xa8a008c5a50026) (w 0x169405c42078026 0x82600982ba8173 0x12a088c0130221 0x1694660404b8026))) (q (q (w 0x4e0098198842b 0x245202ccba500b1 0x3e43c441998532 0x129c3348040844f) (w 0x134c66a42398532 0x230c462823f8232 0x28342a2424b811e 0x93608c8755023a)) (q (w 0x2c92127c6130001 0x54126425788c2 0x9660dd855b049b 0x4643aa81b30a89) (w 0x156c12c861f019e 0x153c125854f0376 0x2c4212cc55b0376 0x118410141cb8396)))) (q (q (q (w 0x6642e18079099e 0x244a03cc613122a 0x24443807908f6 0xc2c12c858109d6) (w 0x7cc3098a350742 0x95c097425f8a9e 0x664472825f11ae 0x7cc309861f146a)) (q (w 0x24142ad81bb0496 0x96444f854f04b2 0x153c099412f8a9e 0x244c03c8d688267) (w 0x13c44383bd00fa 0x15f40e683a10012 0x4cc0f78581146a 0x153c09781f3000a))) (q (q (w 0x16546db837c80f3 0x184c2be804f0a06 0x1e40f981d903b6 0x182099c54f025e) (w 0x19c3c7893d013a 0x244c28685c30136 0x4cc10882c51ac6 0x184c168857d122a)) (q (w 0x239403c81db03b2 0x153c09781f30ab6 0x26e1558ec680f3 0x1e62a7840f00f1) (w 0x27668782110589 0x242099c2bd0a05 0x24f43c480610136 0x229408080f90b86)))))))) (q (q (q (q (q (q (q (w 0x4cc28688a7019e 0x13c2ad857d013a 0x153c0f981d7025e 0x21dc166811c8137) (w 0x6ec2ad8893112e 0x2404d861100f2 0x224c08e88968137 0x232c199882a819f)) (q (w 0xaac2678461032a 0x93c020872b05fa 0x1f4281850d0b2a 0x14097804f077a) (w 0x16040e682d10c3e 0x184c2be8a350742 0x240f9854f0136 0xeac2e180b080fb))) (q (q (w 0x26e30f861300c2 0x26c465811d11d5 0x46449e87550a8e 0x156c17e82ab0202) (w 0x27430f80790376 0x76409985950a1a 0x184c2be812f009e 0x153c03e81db05a2)) (q (w 0x76c309800103e6 0x60f9854f00fa 0x6ec2ad80cf113d 0x153c070826b0066) (w 0x462000c001030e 0x23c47289710b7e 0x208a019c3190752 0x200a03cc801195e)))) (q (q (q (w 0x13d42698a0903c6 0x46434e894d00f2 0xc641d4808f004e 0xd0c21c803300ba) (w 0x358c286830b1606 0x61c0ec83c90426 0xf7c14481db0c3e 0x13ac188839d0abe)) (q (w 0x153c00081f3146a 0x3144de81888067 0x1e6657813f0ffa 0x19a03ecb1d01cd) (w 0x1ff446f8eb7094e 0x1a5c4df871900fa 0x16a033c0790d2a 0x129c103877b163a))) (q (q (w 0x20b452187f11036 0x3bba033c18700ce 0x1a5a03cc0c5137a 0x207403c813f01fe) (w 0x27400f806712e2 0x143401984ef054a 0x61c16a8d63009e 0xc6402e82130c3e)) (q (w 0x157c1e481db03b2 0xc441ef839d0512 0x156c2758581146a 0xea404781f30a9e) (w 0x57444e40338002 0x34c0ed4067913e 0x7cc2a780330c26 0xe8431440338002))))) (q (q (q (q (w 0x4019857f0afa 0x38ea000c54f03e6 0x3c4c43b40338a1e 0x1cfc03cc89f113a) (w 0x12a437180d080fb 0x7e417a85190956 0x33e46b1409b8352 0x221c04d88890476)) (q (w 0x223c43c88331102 0x16c30e850d0556 0x1d1407c87790f12 0x1184309888f1cce) (w 0x11d444681390fee 0x2b040f18daa8137 0x26c09c87f71026 0x321c676409b90ee))) (q (q (w 0x4e423080410e3a 0x26c0bd809b0192 0x33e09581ca8137 0x462068c0630301) (w 0x2b2c40a40d3929a 0x56c0e285a881c3 0x196214806481cf 0x1cca07fc7af0081)) (q (w 0x8ec56d412f894e 0x4e61138a668267 0x8fa0adc2cd1105 0x32c05e41898aba) (w 0x13a418a831311fe 0x32e30e889a817b 0x3420ccc6411205 0x129c3ff40d1845a)))) (q (q (q (w 0x72e004815b0582 0x2f45be817b0159 0x226c0c381cb11fe 0x240ad81010e32) (w 0x157421d88e10c46 0x23ca056c64b11ee 0x2b60cc80ad0196 0x5946ac80570169)) (q (w 0x56c441816302be 0x59404340bd8012 0x2b4460816302be 0x7b42674087817a) (w 0x209406187c0815b 0x30e004807e817b 0x21c20289a30159 0x32e32e83c6815b))) (q (q (w 0x56e1d982551055 0x145c0568a2b0195 0x115422880090166 0x2407140ad8186) (w 0xf32011c0b30046 0x344466d40cb81d6 0x22840ad882281d7 0x3ac58c861d0026)) (q (w 0xf9421680cb063a 0x9b41e783e11346 0x8c53283cb079a 0xea40478c23015a) (w 0x21c0618455018a 0x8e0598009185e 0x2b636681ff0891 0x2562059c0871345)))))) (q (q (q (q (q (w 0x21c55940c3810e 0x3ae043895e8197 0x3a0adc0871631 0x21c006400f810e) (w 0x57e0438bf2801b 0x25720b1c087124d 0x21c67a4165810e 0x72e0438a5e8333)) (q (w 0x36820ebc0871541 0x21c49a41d9810e 0x7b6043885083b7 0xaa20f7c0871549) (w 0x21c23d41f3810e 0x7fe043874283f3 0x96a103c08704b9 0x21c70e4227810e))) (q (q (w 0x21e043829c845b 0x208a0eac0d503a9 0xc64279850d0a12 0x75415f819502d2) (w 0x9c36987cd056a 0x62c04180410e3a 0x324a041c5eb1036 0x61c0c5c303060a)) (q (w 0xbbc080876f1122 0x18428680ee832b 0x76c4e987790556 0x62c42f87990476) (w 0x22e47bd81950b86 0x14f42f581870c26 0x36bc02588a881df 0x4cc11d8299079e)))) (q (q (q (w 0x13c30f8a3d115a 0x3dec14182ff030e 0x22dc2fd88b90a7a 0x8c7b7404b81de) (w 0x12c44840239696 0x3be0af80228097 0x22c4099c61d1121 0x34c27d404b8096)) (q (w 0x397c1dd40d382ea 0x46439f898d09f6 0xc1418082ff0202 0x8ec02588af059a) (w 0x13d428689868317 0x156c17f81010e7e 0x23c08c87550a86 0x22bc09988b1060a))) (q (q (w 0x62c45483010096 0x217c17780d2811f 0xbfc02588af011e 0x2b6404a404b860a) (w 0x8a047c1190eaa 0x23c458409588ea 0x22cc18283010c3a 0x12e44882cd0096)) (q (w 0x23e01181631335 0xcdc011846f01d5 0x12c004887881a7 0x1ac089813c8097) (w 0x3ae15a882a80d7 0x44e06480c502c9 0x12c09f8ed50275 0x13d41a4805a8267))))) (q (q (q (q (w 0x54020405b8a2a 0x9e00a80268083 0x2fa07cc01501f1 0x134c48740bf802a) (w 0x209c77181248277 0x209c02b80150886 0x58c004888882c7 0x49600a812482c7)) (q (w 0x54106418b80ae 0x82e00a820a832b 0x4fa106c015041d 0x5409e413f802a) (w 0x83e00a8294827b 0xa5a127c0150521 0x5405a4255802a 0x95e0258a40816b))) (q (q (w 0x37a12cc0150e89 0x5408040df802a 0x43600a810c8203 0x198208cc0150231) (w 0x12c331425b8096 0x97e02589ca84bb 0x196a137c04b0cad 0x5418e42738096)) (q (w 0xa0e0258c8a8503 0x2ba2142c04b1a89 0x540a742878096 0xa2600a8774829f) (w 0x5b20aec01502b9 0x54045416d802a 0xa4600a879a8117 0x398a149c0150ee5)))) (q (q (q (w 0x12c6f042958096 0x5fe00a817e852f 0x1db214cc04b1099 0x540e0429d802a) (w 0x45600a81148383 0xb0214fc0151ea1 0x540ee42a1802a 0x78e00a81e283bb)) (q (w 0x3b2151c015077d 0x5408e40ed802a 0xa9600a8f1c823b 0x4a20fac01503e9) (w 0x541014129802a 0xa9e00a8f1a8407 0x1c6a154c015195d 0x5400842ad802a))) (q (q (w 0x6b600a81ac8023 0xa0cbc015032d 0x5410440038096 0x44600a81108413) (w 0x122009c0150025 0x540174049802a 0x54022402f8096 0x12e00a82f4808b)) (q (w 0x3fa0c4c0150311 0x5409c40ff802a 0x8fe00a823e8273 0x2f2033c01500cd) (w 0x540ea40bd802a 0x1ae00a806a83ab 0x38ba00ac0150265 0x240bd41338012))))))) (q (q (q (q (q (q (w 0x8c0f88ae2856f 0xae61f680fe83e3 0xa4a15dc381020d 0x17414f4293879e) (w 0x140268c9a853f 0x2403a83811512 0x2cc202849a809b 0x1d41e4892b03de)) (q (w 0x82026c04d0702 0x5ec07c81250eba 0x184420682250476 0xf3c00481050c36) (w 0x1341c080750792 0x126c0bd82b88043 0x326418c892b03de 0x32403a83810042))) (q (q (w 0x3fa010c009009a 0x3241e6831902f6 0x12bc24d83ed080a 0xf22026c3810012) (w 0x1361c0804d0166 0x1a2a03ec07d0201 0x2b614f83b3015a 0x72c2d0850d00f9)) (q (w 0x19b40e38225015a 0x187c0278cd7004e 0x2400284050c36 0x13402e80210502) (w 0x4fc40a400584d6 0x2b40a0845b018a 0x270433681c7044a 0x126c0478041004e)))) (q (q (q (w 0x241c080050c3e 0x13402e80210502 0x270423b8876800b 0x187c02e8041102a) (w 0x13400480050192 0x13606d80b4800b 0x1f600280470575 0x21da047c0db10ed)) (q (w 0x2b600480050236 0x974288875902b9 0x227441b807902ea 0x35c06687e71142) (w 0x4f400b808f015a 0x40409289c10e7e 0xd41d4826b0082 0x1f40108281020a))) (q (q (w 0x24002811b0c36 0x5e002811b102a 0x2052010c24704a9 0x49201ac0050236) (w 0x41443b807981b6 0x2a2406480350236 0x140238381002e 0x79c14240058012)) (q (w 0x5e1b58ebb0a86 0xd671d894d0231 0x2fc02085a70479 0x11e15a80d50406) (w 0x19c203ec71d0081 0x57c59c408f84de 0x129c0cb40ad835e 0x54a06ac5eb0116))))) (q (q (q (q (w 0x1704048411b852a 0x71e13986e88283 0x65e40581971009 0x1b4c02e80c704a9) (w 0x87a063c027016a 0x7be11d809d05e2 0x8f600c801b02b9 0xfe01e803f01d9)) (q (w 0xa02139c0db04a9 0x714140429f846a 0x9261248280838b 0xa0215ac3b115b1) (w 0x4543da42b9992e 0x39e11a80e68577 0x20b441283f70055 0xae40d8a09103a))) (q (q (w 0x77644381dd10fd 0x8d643f8ed30fed 0x50e0a281430419 0xa0215ec41908ed) (w 0x52c66d421f843e 0xafe14b86708297 0x92a160c0d9027d 0x88c140424d849a)) (q (w 0xb0e0e583ca8447 0xf941f183eb020d 0x1be03782c0858b 0x116a160c0010b3d) (w 0x6bc056815f03a6 0x6be02b829c815b 0x6ba15dc0570575 0x4920d7c0411382)))) (q (q (q (w 0x225406d82cb9f0e 0x224c36780b4859b 0x24167c87700ae 0x1044e082a685bf) (w 0x36c44a816500ba 0x52a170c2df018a 0x9410a414b82a2 0xb8400283a70296)) (q (w 0x36c44a833702ca 0xb2c012c2df018a 0x2d402e80d28297 0x7543eb416585be) (w 0x186c52a8169114a 0x40405a866700ba 0x59416f8895000a 0x4a0a5c0250296))) (q (q (w 0x52e0a58281004a 0x13bc011847104c1 0x2241ec852082cb 0x1d34338822f150a) (w 0xac402f825d04de 0x1ed445380e10aba 0x228444c889f0fae 0x51c122824702d2)) (q (w 0x18440638a5503de 0x17ac27780130502 0x40433380f90eba 0x59444a8037000a) (w 0x49430d804f17ea 0x9405a805d035e 0x2443b82df0296 0xa62070c26b004b)))))) (q (q (q (q (q (w 0x80c0ea82690032 0xdc3eb8df501be 0x40405a81250cce 0x9444a80db114a) (w 0x1741534019834a 0x6402089c101a6 0x69200cc2df01c2 0x2d2012c0e1059a)) (q (w 0x3bc136805d1c6a 0x6401281a5066e 0x5ec09f401985be 0xde04b88ca804b) (w 0xca204bc0091c6d 0x36c06c80d7038e 0x78412d81c281a7 0x4d40d58181007a))) (q (q (w 0xa7206fc0d701b2 0x1044e080970c36 0x3864e98280812f 0x54c1e685611499) (w 0x6cc033819f0632 0x1ed402f825b0532 0x29540b4820f04ca 0x2d4051810900ba)) (q (w 0x1402b80c7024a 0x40439f80270da6 0x20dc44c810d0ea2 0x2443b8019113a) (w 0x224a002c097113e 0x22843fc80050576 0x2402089c110ee 0x2471b8012800b)))) (q (q (q (w 0x1600280138502 0x48c16e82170711 0x64004823b097e 0x1400983e5012e) (w 0x21dc0d78009059e 0x20aa002c8150012 0x29e469340138106 0x11a00cc8c31196)) (q (w 0x2f3c0d6404788ce 0x20ac41288190a1e 0x55202fc8271046 0x73c140406782a2) (w 0x1de03b82808107 0xa0204bc18f0501 0x88414040c78436 0x48e11d82808213))) (q (q (w 0xa020a5c1cd0501 0x85c1404151846e 0x1d603a828082ab 0xa020b2c2130501) (w 0x8441404185830a 0x6961198280831f 0x2fb20d6ca6b0501 0x326c14041af83fa)) (q (w 0x70e66982808367 0xa020e3c1fd19ad 0x76414041cd96e6 0x75673b8280839f) (w 0xa020ecca8f0501 0x76c14041e19d42 0x7be28e828083b7 0xa02108cde90501))))) (q (q (q (q (w 0x7f478f42139d9e 0x85e0fe83bc842b 0xa0210dcd3b0501 0xe241404221867a) (w 0x7ce0f98280845f 0xa02119c5a90501 0x20414042198432 0x7f60fe82068103)) (q (w 0xa02043c0870501 0x90414042079b6e 0xc60188280846f 0xa0200fc01f0501) (w 0x534140400b8016 0x8ee61a8280829b 0xa02120c33b0501 0x27414040e781ce))) (q (q (w 0x9862788280813b 0x181a134c4a70271 0xfb427c81f50a1a 0x31422e845b0632) (w 0x1cfc01386d304aa 0x10b4098426b8202 0x241a098cad102b6 0x9b4077413b8276)) (q (w 0x2f2429140ef866e 0xc6460a8c608503 0x72e0e582c30792 0x30a14cce851459) (w 0x31841e440c39526 0x22f401b819c853b 0x209408a87c0806f 0x20441908b9e833b)))) (q (q (q (w 0x1201bc037025a 0x187400242a78c26 0xaee30f80048563 0x12161c1891059) (w 0xb8c002425384a6 0x20e04180048597 0x12166c2d30009 0xb6400242cf85ae)) (q (w 0x61e0c3800485a7 0x12168c2d10009 0x52c00241c5838a 0xb5e17280048297) (w 0x1216ac2d50009 0x367400242d998ae 0xb7e6ab800485bb 0x120e7c1cf0009))) (q (q (w 0x76c00241d983b2 0x8c6118800483b7 0x120f7c1ef0009 0x3d400242e199f2) (w 0x21e043800481eb 0x1211bc2370009 0x7c00240318062 0x2e0058004803f)) (q (w 0x120a6c14d0009 0x6d42d8400581ce 0x27e06b809f0142 0x6d44478e670b55) (w 0x39e209890a8143 0xb8e4428189111d 0x241c47385bb118d 0x34c3a381a285cb))))))))) (q (q (q (q (q (q (q (q (w 0x44400b40d3852e 0x44679e824a802f 0x68e002822f1ac5 0x38a40f981db01c1) (w 0x134c00b41db8246 0x1d5448689150162 0x9c34e806b0232 0xa740f283ca802f)) (q (w 0x214107406b89a6 0x152042c05709ca 0x1044e0813f03c6 0x208c161882480ab) (w 0x8b40eb83c88163 0x2ce20481990166 0x238c476818911c9 0x15c04d845a8333))) (q (q (w 0x17409280b3018a 0x66c0cb81e30216 0x17423b80a08167 0x2704064829907ee) (w 0x66e080876f0082 0x6ec0b180b30331 0x58c05881990336 0xa9c0a581bb029a)) (q (w 0x4b2059c2bb0562 0x223a096c0c902f6 0xce4096419b846a 0x2cc03b80510632) (w 0xaec15880410e3a 0xb140b282c08167 0xa9c15880b307ca 0x5c07887be8167)))) (q (q (q (w 0x15c037819d022a 0x4643aa80411382 0x45c0d88108802f 0x664473406f9ac6) (w 0x6dc046805281e3 0x67400b82e4811b 0x1044e0812900ae 0x3c408881190eaa)) (q (w 0x5e158805f0376 0x270409f80550bc9 0x16ec40e40558082 0x45641188251032) (w 0x1bc08bc05d00a9 0x1d5400b81150246 0x71415380b30232 0x5e15d82b10376))) (q (q (w 0x15441180331049 0x2534063816902c6 0x1be0d9805d0232 0x1c3c3798e511329) (w 0x1bc11281cf0dca 0xa9c07c875d0366 0x18c4109406f846e 0x8dc03780770167)) (q (w 0x1de08b81b280df 0xb64064817b006d 0x1c1118029005a 0x1740d08024800f) (w 0x1bc02f8077000e 0x270400b8031054e 0xaec15880410e3a 0xa9c09181a2800f))))) (q (q (q (q (w 0xac400b8007004b 0x20742e7811c800f 0x5e412882d1032 0x11dc777810b0fed) (w 0x270406480b5027a 0x2d8c43d40298082 0x21fc44387f7111e 0x1e0038186805b)) (q (w 0xc644382e31111 0x62c01bc0b1104d 0xb3c003406f8062 0x2c60c487be80ef) (w 0x12c44441178f82 0x4764468887111e 0x2ce11b80b30365 0x16c022849f0325))) (q (q (w 0x28242878bcb0092 0x20b45218827103a 0x4f440f8823104a 0x1e244e0894d054e) (w 0x3e402081190ef2 0x2cc02e800b0752 0x1c08282b1004a 0xb2022c2bb00ee)) (q (w 0x1c08280778316 0x11415880410e56 0xa9c02f82a70576 0x3f202fc0450562) (w 0x414092813d00ae 0x4a602089c101fb 0xac07283cf029d 0x79c0178039054e)))) (q (q (q (w 0xe541fa83fd0ab6 0x28242478543093a 0x207438081150b2e 0x207c41188251032) (w 0x1cac3aa805f0252 0x11415880410232 0x61c00381050576 0x20040c48802800f)) (q (w 0x494771810b1016 0x3c401b803100ae 0x6ec0e282a703b6 0xb6c0ea402b800e) (w 0x73c25382330272 0x78441688270fe2 0x17402a8825103a 0xbe01282a70166))) (q (q (w 0xbe417d817d05a5 0x15402e821f0446 0x282435f4045854e 0x1564118819103a) (w 0x4643aa802f008a 0xaec01582a7004a 0x960c380070562 0x71415381db00dd)) (q (w 0x41400381bb0106 0x17ec0ed402b804a 0x322002c005005f 0x207441687f1025e) (w 0x17405b813d15a2 0x8dc059811f170a 0x1cac4e082a7020a 0x9401582b10082)))))) (q (q (q (q (q (w 0x1da015c2bb000e 0xac02a80410e56 0x41415381190eaa 0x1401282bb0562) (w 0x160c380070562 0x11d407480c50261 0x56a003c029016a 0x4ac14680cf085a)) (q (w 0xd64079402588ea 0x7e458d830d026e 0x1ee2012c475004a 0x24002402b83f6) (w 0x14418c812c800b 0xbf2022c04f0306 0x1140aa816504a2 0x2094025882c808b))) (q (q (w 0x42402e801f0052 0xb2c0f6818502a2 0x11415381c505b6 0x13c0c180410e3a) (w 0x58c00282bb0562 0x2eac107401f830e 0x17411d8169031e 0x15c01386d3016a)) (q (w 0xb4415d8017005a 0x104395804f0376 0x1415382b1003e 0xb5c0ff401f830e) (w 0x20429d802d8596 0x1400f82d30462 0x4b2022c2d5003f 0x1d4061831900fa)))) (q (q (q (w 0x60c12482bb00ce 0x14600282b1009e 0x94c0078a2903b1 0x14130805100ab) (w 0x3aa028c01f008a 0x36d404d824f010a 0x954447405f81ee 0xadc021819d0522)) (q (w 0x17c064810f0056 0x2341128059032e 0x10439589c10486 0x4043b780270da6) (w 0x7c15d805100aa 0xac4027853b02d2 0x11400282a704c2 0x454d401f830e))) (q (q (w 0x111c1078c408087 0x104013871d0da6 0x32fc1f682b70192 0x32c26584cd086e) (w 0x2ac084816909fe 0x167c103814d0086 0xaac13d82790002 0x7b40438d6305fa)) (q (w 0x141538f7b0246 0x13c0a581c5003e 0x77443d40018106 0x42c11c4043911e) (w 0x223c43d887f0fee 0xb4a022c813110e 0x1400f8219010e 0x8440b340518002))))) (q (q (q (q (w 0x7c10c8123010e 0x61c0288001000a 0x20b425381c08003 0x276c097401f903a) (w 0x156167800080a3 0x21fc2ae84a70541 0x1e44448887111e 0x3241538197003e)) (q (w 0x414002800b0306 0xac402780550002 0x3f400040598576 0x17e02c80411382) (w 0x206441682390fe1 0xa9c02f8825103a 0x41415882bb00b2 0x1ec0e140598002))) (q (q (w 0x19e09181ee80bf 0x223c43f80510fed 0x14609e82bd0d2a 0x1fc425383e50205) (w 0x14440e882d1486 0x32416680e10556 0x7340b4805d18fe 0x1408280c7043e)) (q (w 0x16400582a700ce 0x164091800100aa 0x87c05581cc8017 0x48c00580550002) (w 0x6004818700b2 0x23e2005c0650175 0x13c10d81ed05a2 0x40e280050106)))) (q (q (q (w 0xf3c32e83c880a3 0x1d7407d80a908c2 0x58c02080f90e3a 0x1434112814b0576) (w 0x63c28583190a06 0x3bc0648083009e 0x1402881650002 0x1eac27287ba80ab)) (q (w 0x22479e816f01ee 0x5c02289c10eba 0x58c112804101f2 0x143402a8d690576) (w 0xa9c028818f0a06 0x14041804f0376 0x239c2ae808880a3 0x3fc1fb88e511da))) (q (q (w 0x5c3ae804301b6 0x894286831901f2 0x140c28582bb0192 0x25c1208221040e) (w 0x13c0dd8005054e 0x7c2028c0510106 0x1d40ab405581c6 0x9a437b4059835a)) (q (w 0x3c1c3c988591e56 0xa9c16f82db00b2 0x14411880810562 0x181202cc0050576) (w 0xb4c0e8860306ae 0x1d411182cb058e 0x14000805902b2 0x254000405980a2))))))) (q (q (q (q (q (q (w 0x2fc4094067800a 0x764155817b0052 0x17401682d30486 0x19c0d280c7043e) (w 0xac40278081001e 0x16415d8051000a 0x1814033800a805b 0xb4c13e827704fe)) (q (w 0x402c802d04a6 0x10a005c2bb00a2 0x3402f402d84e6 0xb5c007400d85ae) (w 0x140278081001a 0xb7405c8ad0801b 0x144000800d05a6 0xb4a006c2b10016))) (q (q (w 0x346b481ff05ae 0xac402780810016 0xa12007c051000a 0x37400b81e9007a) (w 0x14c12a802d0132 0x7fc0ef800f0486 0x1b4c0648d6902d2 0x104013800d0e56)) (q (w 0xac40278081008a 0xaec0288005054e 0x5ec12a400d8016 0x181423a8d6902d2) (w 0xb4c121827504e2 0x11401386d30596 0x341588231054e 0x1400082bb0016)))) (q (q (q (w 0x31fc02a400b80a2 0x3e397819a801b 0x1cac007801f0fe1 0x3406480411382) (w 0x41400282a70576 0x129c2cb400d8016 0x3e416881d0fe2 0x32408280c10249)) (q (w 0x2704395800f0e5e 0xac408280450082 0xa9c005800d0576 0x88c1188d048017) (w 0x14028800b012e 0x2bc0e6400b830e 0xbc45d380ad05ba 0x3b3414f82b9024e))) (q (q (w 0x27407a822703ee 0xac41538187009e 0x5840174005800a 0x400582b1000a) (w 0x42c09240018012 0xaec0788057032e 0x6ec1588031006e 0xaec1264005854e)) (q (w 0x6ac482890d0aba 0x2e08881b900e2 0x2f411480630161 0xaec02b8007147e) (w 0x27040dd80370062 0x45a003c0010082 0x12006c22900c6 0x2c15882a7000e))))) (q (q (q (q (w 0xa9c1588031006e 0x2392002c0010376 0x1f1a003c04b01aa 0x2e415890b01a2) (w 0x243448a8e8f1e25 0x223a003c007001f 0x1c005400f801e 0x8a415488e6800f)) (q (w 0x4740cb8007104e 0x253402089c105b6 0x2c73340078232 0x80c07b400b8b86) (w 0x39c064845b08c2 0x2c2d68011036a 0x90c05c818d001e 0xaec00382d305ba))) (q (q (w 0x4644a68005054e 0x415881010ede 0x954102800c800f 0x32410e82350052) (w 0x3a5437b400b82f6 0x363c988591e56 0x74c55e847500c9 0xa8c2e0815a8023)) (q (w 0x1fc05e802501d2 0x5e02089c1018a 0x238c43f80d10f75 0x2f409c84a7103a) (w 0x5c568817b0536 0x3e43c4800d0022 0x270451f82d705b6 0xaa4402400d8082)))) (q (q (q (w 0x34413822911ce 0x2a006c0411382 0x1dbc333872b15a2 0x1044e08a3f0202) (w 0xb4c16e82430172 0x1c15882bb001a 0x160008005054e 0x1e05a80df0279)) (q (w 0x1a005cb310169 0x268402089c10286 0xabc12740078232 0x13840a9400d848a) (w 0x134c789825b02e2 0x27c06c81bf037a 0x2d40a181ab000e 0x1dbc08c894d1342))) (q (q (w 0x4043338175001a 0x7ac41d811a8023 0x5c412b823f02fe 0x6445f84d3048e) (w 0x1b403882c5118a 0x2534006801100ba 0x4043b786670232 0x39f200bc00102ea)) (q (w 0x3640d381bf04ba 0x2d40c081ab013e 0x5d427b81010ede 0x1f1a00cc119129a) (w 0x39c489801900c6 0x42c2801710a6 0x1c3414183fe802f 0xd4c28f87470e96)))))) (q (q (q (q (q (w 0x96403081f5083a 0x1de40b5828b051e 0x7e06c85c301f2 0x95c15981a700c1) (w 0x7c0068195041a 0x11dc09e809f01b2 0x1de402089c1016a 0x199c08c89a101f2)) (q (w 0x23bc42281010ede 0x1efa00fc5c3120a 0x243400f802580c6 0x161400080171216) (w 0x159401d808e802f 0x6ac11f80ed047a 0x6040c88818803f 0x7c12b801b064a))) (q (q (w 0x16b4006850d048e 0x5d4789817114c6 0x20ac412882d1412 0x203440f88231486) (w 0x199c08c894d002e 0x3600081010ede 0x22c04883950149 0xe053800304ce)) (q (w 0xc0bb801d02b9 0x270405a813d007e 0x1dbc2d687890082 0x4644a6805b0202) (w 0x38c2001c0f90ef2 0x221c001805d058a 0x223c0da888d1cce 0x220444288130142)))) (q (q (q (w 0x4043b7800d1066 0xa9c00280010562 0x3240af826a802f 0x93c12a82ab01b6) (w 0x4080866702ea 0xca40d48aca8037 0x298c27b8e2b0696 0x134c00c402982ea)) (q (w 0x4644d08143000e 0xa426987c0800f 0x9743a586ed0033 0x6c0a38247052a) (w 0x17ac2c281cb0622 0x4043338119129a 0x1c4036805d02ea 0x6e000806300d2))) (q (q (w 0x67c00fc257003d 0x83c12a80a304ca 0x5741a580d3024a 0x22fc41d84d31e26) (w 0x1a400d88c5119a 0x5d4003806d00e2 0x4644a685eb0b0a 0x1e00081010cce)) (q (w 0x400380250016 0x69c0de8280800f 0x1aa005c1810356 0x408c894d1c36) (w 0x34bc02e8823104a 0xd2c626800b0037 0x20b45048f1314c6 0x203440f8823104a))))) (q (q (q (q (w 0x4044a6876f000e 0x161400082b10232 0x1400b85eb054e 0x156c16d8140800f) (w 0xb2456b82fd0c16 0x120c67640298266 0x16b40b682670126 0x22040ef82870b96)) (q (w 0x4043b780f90f12 0x323c7548028805b 0x722014c88f0b0a 0x741a581a704ba) (w 0xbe0ae8035032a 0xfc017802d0051 0x161405a813d013e 0x26c44788330bd6))) (q (q (w 0x3e43c480411382 0x4043b781191342 0x2afc44381b5110a 0x5c00388130562) (w 0x160028001054e 0x952003c1890f81 0x6ec169824300ae 0x253400780d1000e)) (q (w 0xb2c08086670232 0x7a003c175054e 0x440b8824700da 0x246c09d890f031a) (w 0x1c42588f51232 0x1dbc08c894d04c6 0x1efa003c2a70202 0x241c08c89a10892)))) (q (q (q (w 0xa5c00a88e2801f 0x6fc0a986710576 0x1574115800f037a 0x241c482890d1216) (w 0x98c003884511de 0x3e43ae80411382 0x85447c4007854e 0x1e1658007001f)) (q (w 0xcc41582cb001d 0x208c413882502ea 0x1e08c894d000e 0x9c42d686051ccd) (w 0x6ec169824304ea 0xb2c153888f0062 0x6d404d81010ede 0x1400082b1000e))) (q (q (w 0x3e0ba817e800f 0x4608c89a10415 0x23e200ac0d70041 0x5ac15f40178596) (w 0x65405a81bd037e 0x9408c89a10022 0x23bc42282630002 0x5e1128016803f)) (q (w 0x1c002800d003e 0xa9c15889051046 0x1bb43a68018803f 0x1b4038806304ba) (w 0x17ac0ba8585002a 0x60400d8039028a 0x199c08c894d001e 0x34000801f0202)))))))) (q (q (q (q (q (w 0x3400b80070562 0xa9c1588007000a 0x6f404f8286800f 0x440ca80b5037e) (w 0x4043b781191342 0x3e55f8812801b 0x22340508e670005 0x223c007800d002e)) (q (w 0x20cc080876f04c6 0x6d440988851102 0xac400382a7110e 0x62a001c0050002) (w 0x95a002c003020a 0x170c0b885ad048e 0x1dbc62681ab0016 0x5d40ae834b0202))) (q (q (w 0x1e08c894d1e26 0x358c10782ab05c1 0x6040038225003a 0x5d40ae81010cce) (w 0x4644a68f130a1a 0x9b424c400b8b0a 0x2034005805d079a 0xc644168a09103e)) (q (w 0x2e0ba882502ba 0x9c00181050f4d 0x4002882302ea 0x80414983c6801b) (w 0x2b641b1800d00ba 0xc0058827006e 0x20b450481190eaa 0xac4412815d0632)))) (q (q (q (w 0x4002882302ea 0x161469680068017 0x574192881f101a 0x32003c00102ea) (w 0x20640038827056a 0x282408c87550016 0xac4412815d105a 0x4002882302ea)) (q (w 0xab43d94005854e 0x9c34e80051026 0xe0008003020a 0x44a002c0ef0305) (w 0x9c34e81250e5e 0x1468281c6800f 0x13406440058002 0x3602387cc8017))) (q (q (w 0x270423b80f70191 0x34bc05a80cd0082 0xecc148400f8002 0x209400088270f5a) (w 0x2064153882d0562 0x29740304011801e 0x20ac7bd81af0a1a 0xc00882171486)) (q (w 0x407c8779009e 0x3e00782a70562 0x32423b80630f91 0x2704158804f000a) (w 0x2a008c0010082 0x2e158804f000a 0x2241e782010411 0x3e43ae855d0512))))) (q (q (q (q (w 0x6bc2868229002b 0x127c12f401782f2 0x2f2c28c804904de 0x1f1c0b987bb048e) (w 0x13840a482bb0056 0x1b403480150aba 0x4043b780f90f12 0x1f0400b810d0ea2)) (q (w 0x174003813500c6 0x2c158804f000a 0xc153800f0022 0x400582290002) (w 0x7f2002c003001e 0x1e66d8c3b0362 0x1eac1b180730f75 0x13402e8063020e))) (q (q (w 0x13c00380c90576 0x3c00080050562 0x3441540058006 0x14341d981208017) (w 0x4c0278179035e 0xc007804f000e 0x1415880f90eba 0x2a006c001054e)) (q (w 0x1c40d800d042e 0x3c00282b1009e 0x1615380030002 0xaec43f82a50fed) (w 0xac4443887b111e 0x1440980011c62 0x2d9c05a4007854e 0x8c4098001157e)))) (q (w 0x1404d8003000e 0x1870012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  intro h29 h55 h59 h61 h76 h80 h95 h96 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3955 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1132,Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z356,Z4042,Z356,Z356⟩,Z1337,Z2281,Z3432⟩,⟨⟨(R Z590 u16 16),Z4151,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3686⟩,⟨Z948,Z1893,Z2804,Z3862⟩⟩,⟨⟨⟨Z113,(R Z3974 u79 79),Z113,Z113⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2126 34),(R u125 Z3175 125)⟩,⟨⟨(R u1 Z421 1),(R Z4061 u29 29),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1388 u95 95),Z2336,Z3489⟩,⟨⟨Z676,Z4167,Z676,Z676⟩,Z1763,Z2671,Z3729⟩,⟨(R u18 Z973 18),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3996,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1231 u72 72),Z2175,Z3221⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,(R u96 Z1425 96),(R u63 Z2399 63),Z3540⟩,⟨Z750,(R Z1795 u97 97),Z2707,Z3789⟩,⟨(R Z1044 u29 29),Z1991,Z2965,(R Z3913 u72 72)⟩⟩,⟨⟨⟨Z307,Z4022,Z307,Z307⟩,Z1286,Z2223,Z3325⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,(R (R Z1522 u29 29) u32 32),(R u34 (R u18 Z2557 18) 34),Z3635⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2757,Z3828⟩,⟨(R u18 Z1077 18),(R u112 Z2042 112),Z3012,(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1152 u55 55),Z2094,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z366,Z4046,Z366,Z366⟩,Z1347,(R Z2297 u61 61),Z3445⟩,⟨⟨Z620,Z4155,Z620,Z620⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3691⟩,⟨Z952,(R Z1901 u97 97),Z2877,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,(R u98 Z2145 98),Z3196⟩,⟨⟨Z429,Z4079,Z429,Z429⟩,(R (R Z1393 u95 95) u123 123),Z2348,Z3496⟩,⟨Z681,Z1768,Z2680,Z3738⟩,⟨(R u18 Z985 18),Z1958,Z2932,(R (R Z3895 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1256 u29 29),(R Z2194 u59 59),(R u63 Z3236 63)⟩,⟨⟨Z516,Z4111,Z516,Z516⟩,(R u96 Z1438 96),(R u112 (R u80 Z2474 80) 112),Z3560⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3794⟩,⟨Z1057,(R (R Z2008 u111 111) u119 119),Z2971,(R Z3917 u72 72)⟩⟩,⟨⟨⟨Z314,Z4027,Z314,Z314⟩,(R u18 Z1297 18),Z2239,Z3335⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4130,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u96 Z1539 96),(R u98 (R u82 Z2583 82) 98),Z3644⟩,⟨Z917,Z1860,Z2768,Z3832⟩,⟨(R u18 Z1087 18),(R u112 Z2054 112),Z3017,(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3963 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1156,(R Z2111 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R Z375 u16 16),(R Z4051 u29 29),(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1363 u59 59),Z2307,Z3458⟩,⟨⟨Z631,Z4159,Z631,Z631⟩,(R u98 Z1739 98),Z2653,Z3706⟩,⟨Z963,(R u34 Z1906 34),(R Z2884 u55 55),Z3877⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,Z1201,(R u98 Z2157 98),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1402,(R u112 Z2357 112),Z3517⟩,⟨(R Z695 u16 16),Z1779,Z2691,Z3756⟩,⟨(R u82 Z1000 82),Z1971,(R (R Z2938 u59 59) u61 61),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,Z2200,(R u63 Z3266 63)⟩,⟨⟨Z520,Z4116,Z520,Z520⟩,(R u125 Z1482 125),Z2488,Z3578⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),Z2736,Z3803⟩,⟨Z1065,Z2015,Z2992,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z320,Z4031,Z320,Z320⟩,(R u82 Z1316 82),Z2252,Z3342⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,(R u63 Z1572 63),Z2597,Z3665⟩,⟨Z926,Z1872,Z2789,Z3839⟩,⟨(R u82 Z1107 82),Z2067,(R Z3093 u59 59),(R (R Z3940 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3969 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),(R Z2116 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z406,(R Z4057 u29 29),Z406,Z406⟩,Z1369,(R u125 Z2322 125),Z3464⟩,⟨⟨Z663,Z4163,Z663,Z663⟩,Z1746,Z2664,Z3719⟩,⟨Z967,(R u98 Z1932 98),Z2904,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3986 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,Z2170,(R u125 Z3210 125)⟩,⟨⟨(R u65 Z452 65),Z4101,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1414,(R Z2380 u78 78),Z3534⟩,⟨(R Z746 u16 16),Z1790,Z2697,Z3773⟩,⟨Z1021,(R Z1983 u55 55),(R u125 Z2955 125),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4016,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1274,(R Z2218 u111 111),Z3318⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R Z1494 u95 95),(R Z2537 u97 97),Z3613⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R Z2749 u119 119),Z3809⟩,⟨Z1072,Z2030,Z3003,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),Z4036,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R u82 Z1328 82),(R u112 Z2261 112),Z3395⟩,⟨⟨Z585,Z4147,Z585,Z585⟩,(R u96 (R u80 Z1646 80) 96),(R (R Z2619 u55 55) u59 59),Z3680⟩,⟨Z937,Z1880,Z2799,Z3858⟩,⟨(R u82 Z1120 82),Z2077,Z3111,(R (R Z3945 u29 29) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3956 u78 78),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1140,Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z357,Z4043,Z357,Z357⟩,Z1341,Z2283,Z3434⟩,⟨⟨(R Z591 u16 16),Z4152,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3688⟩,⟨Z949,Z1894,Z2805,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3975 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3177⟩,⟨⟨(R u1 Z423 1),(R Z4062 u29 29),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3491⟩,⟨Z677,Z1764,Z2673,Z3733⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),(R Z2911 u128 128),Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1235,Z2181,Z3222⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4108,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R u96 Z1427 96),(R u63 Z2401 63),Z3542⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3791⟩,⟨(R Z1048 u29 29),Z1997,Z2966,(R Z3914 u72 72)⟩⟩,⟨⟨⟨Z308,Z4023,Z308,Z308⟩,Z1288,Z2227,Z3327⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4127,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u96 Z1527 96),(R u34 (R u18 Z2560 18) 34),Z3637⟩,⟨(R u82 Z912 82),Z1852,Z2761,Z3829⟩,⟨(R u18 Z1081 18),Z2043,Z3013,(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3960 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1153 u55 55),Z2102,(R Z3123 u128 128)⟩,⟨⟨Z369,Z4047,Z369,Z369⟩,Z1349,(R Z2299 u61 61),Z3446⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3694⟩,⟨Z960,(R Z1903 u97 97),(R Z2880 u55 55),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3979 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1189,(R u98 Z2148 98),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z434 65),Z4081,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1394,Z2349,Z3500⟩,⟨(R Z692 u16 16),Z1769,Z2681,Z3739⟩,⟨Z995,Z1959,(R (R Z2933 u59 59) u61 61),(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4009,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1260 u29 29),(R Z2195 u59 59),(R u63 Z3246 63)⟩,⟨⟨Z517,Z4112,Z517,Z517⟩,(R Z1444 u76 76),(R u112 (R u80 Z2476 80) 112),Z3570⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R u125 Z2731 125),Z3799⟩,⟨Z1058,(R (R Z2009 u111 111) u119 119),Z2972,(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨Z315,Z4028,Z315,Z315⟩,(R u18 Z1299 18),Z2243,Z3337⟩,⟨⟨Z567,Z4131,Z567,Z567⟩,(R u96 Z1541 96),(R u98 (R u82 Z2586 82) 98),Z3649⟩,⟨Z922,Z1866,Z2781,Z3833⟩,⟨(R u18 Z1089 18),(R Z2060 u72 72),Z3071,(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3964 u79 79),Z88,Z88⟩,Z1158,(R Z2112 u97 97),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R Z377 u16 16),(R Z4053 u29 29),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1364 u59 59),(R u125 Z2308 125),Z3460⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,(R u98 Z1740 98),Z2654,Z3707⟩,⟨Z964,(R u34 Z1916 34),Z2897,Z3878⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u96 Z1210 96),(R u98 Z2158 98),(R Z3202 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1403,(R u112 Z2358 112),Z3521⟩,⟨(R Z697 u16 16),Z1780,Z2692,Z3763⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),(R u125 Z2944 125),(R Z3901 u72 72)⟩⟩,⟨⟨⟨Z249,Z4013,Z249,Z249⟩,Z1267,Z2205,(R u63 Z3269 63)⟩,⟨⟨Z521,Z4117,Z521,Z521⟩,(R u125 Z1483 125),Z2499,Z3579⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R u125 Z2743 125),Z3805⟩,⟨Z1069,Z2018,Z2994,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z326,Z4032,Z326,Z326⟩,(R u82 Z1319 82),(R u112 Z2254 112),Z3343⟩,⟨⟨Z579,Z4144,Z579,Z579⟩,(R u63 Z1573 63),Z2604,Z3668⟩,⟨Z934,Z1874,Z2793,Z3840⟩,⟨(R u82 Z1109 82),Z2068,(R Z3094 u59 59),(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3970 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),Z2117,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z415 1),(R Z4058 u29 29),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1370,(R Z2324 u111 111),Z3465⟩,⟨⟨Z664,Z4164,Z664,Z664⟩,Z1751,Z2665,Z3721⟩,⟨Z970,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3993,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1217 96),Z2171,(R u125 Z3211 125)⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,(R Z1416 u32 32),(R u63 Z2394 63),Z3536⟩,⟨(R Z747 u16 16),Z1791,Z2699,Z3784⟩,⟨Z1023,(R Z1984 u55 55),(R u125 Z2956 125),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4017,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1277,(R (R Z2219 u111 111) u123 123),Z3319⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,Z1500,(R Z2538 u97 97),Z3620⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2753,Z3823⟩,⟨Z1074,(R Z2032 u48 48),Z3004,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),Z4038,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R u82 Z1329 82),(R u112 Z2266 112),Z3397⟩,⟨⟨(R Z586 u16 16),Z4148,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u96 (R u80 Z1649 80) 96),(R (R Z2620 u55 55) u59 59),Z3682⟩,⟨Z938,Z1881,Z2800,Z3859⟩,⟨Z1126,Z2080,Z3112,(R Z3949 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3957 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z363,Z4044,Z363,Z363⟩,Z1343,Z2285,Z3437⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z3689⟩,⟨Z950,(R Z1899 u97 97),Z2859,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u34 Z2134 34),Z3193⟩,⟨⟨(R u1 Z424 1),(R Z4063 u29 29),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1390 u95 95) u123 123),Z2338,Z3493⟩,⟨Z679,Z1765,Z2678,Z3735⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2912,Z3890⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1239,(R Z2191 u59 59),(R Z3229 u128 128)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,Z1429,(R u63 Z2402 63),Z3543⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R (R Z2722 u55 55) u61 61),Z3792⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z2968,(R Z3915 u72 72)⟩⟩,⟨⟨⟨Z309,Z4024,Z309,Z309⟩,(R u18 Z1290 18),Z2232,Z3328⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4128,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u96 Z1528 96),(R u34 (R u18 Z2561 18) 34),Z3639⟩,⟨(R u82 Z914 82),Z1854,Z2762,Z3830⟩,⟨(R u18 Z1082 18),(R u112 Z2045 112),Z3015,(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3961 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1154 u55 55),Z2103,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z372,Z4048,Z372,Z372⟩,Z1353,(R Z2300 u61 61),Z3452⟩,⟨⟨Z625,Z4157,Z625,Z625⟩,(R u98 Z1736 98),Z2647,Z3697⟩,⟨Z961,(R Z1904 u97 97),(R Z2881 u55 55),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u98 Z2151 98),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1397,(R Z2350 u48 48),Z3505⟩,⟨(R Z693 u16 16),Z1777,Z2682,Z3741⟩,⟨(R u82 Z997 82),Z1965,(R (R Z2934 u59 59) u61 61),(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4010,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,(R Z2196 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z518,Z4113,Z518,Z518⟩,Z1478,(R u112 (R u80 Z2479 80) 112),Z3575⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R u125 Z2734 125),Z3800⟩,⟨Z1063,(R (R Z2010 u111 111) u119 119),Z2977,(R (R Z3919 u76 76) u79 79)⟩⟩,⟨⟨⟨Z317,Z4029,Z317,Z317⟩,(R u18 Z1308 18),(R Z2244 u48 48),Z3339⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,(R Z1551 u78 78),(R u98 (R u82 Z2587 82) 98),Z3651⟩,⟨Z924,Z1867,Z2782,Z3835⟩,⟨Z1100,Z2064,Z3085,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z3965 u29 29) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1161,(R Z2114 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R Z378 u16 16),(R Z4054 u29 29),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1366 u59 59),(R u125 Z2310 125),Z3462⟩,⟨⟨(R Z639 u29 29),Z4161,(R Z639 u29 29),(R Z639 u29 29)⟩,(R u98 Z1742 98),Z2655,Z3716⟩,⟨Z965,(R u34 Z1922 34),Z2898,Z3879⟩⟩,⟨⟨⟨Z194,Z3984,Z194,Z194⟩,Z1212,(R u98 Z2160 98),(R u125 Z3208 125)⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,(R u112 Z2367 112),Z3524⟩,⟨Z735,Z1781,Z2693,Z3765⟩,⟨(R u82 Z1009 82),Z1980,(R u125 Z2945 125),(R (R Z3902 u29 29) u72 72)⟩⟩,⟨⟨⟨Z261,Z4014,Z261,Z261⟩,Z1271,Z2211,(R (R Z3290 u32 32) u48 48)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R u125 Z1491 125),Z2513,Z3582⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R u125 Z2744 125),Z3806⟩,⟨Z1070,Z2021,Z2995,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z342,Z4033,Z342,Z342⟩,(R u82 Z1323 82),(R u112 Z2255 112),Z3384⟩,⟨⟨Z580,Z4145,Z580,Z580⟩,(R u96 Z1643 96),(R (R Z2615 u55 55) u59 59),Z3670⟩,⟨Z935,Z1875,Z2794,Z3841⟩,⟨(R u82 Z1113 82),Z2070,(R Z3095 u59 59),(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3971 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1178 u119 119),(R u34 Z2119 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u1 Z417 1),(R Z4059 u29 29),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,Z2329,Z3467⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z4165,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,Z1752,Z2666,Z3722⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3994,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1223 96),Z2172,(R u125 Z3212 125)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R u96 Z1421 96),(R u63 Z2396 63),Z3538⟩,⟨(R Z748 u16 16),Z1792,Z2700,Z3786⟩,⟨Z1027,Z1985,(R u125 Z2957 125),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z300,(R Z4018 u29 29),Z300,Z300⟩,Z1282,(R (R Z2221 u111 111) u123 123),Z3321⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,Z1519,(R Z2539 u97 97),Z3632⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2755,Z3826⟩,⟨Z1075,(R u112 Z2039 112),Z3007,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u79 79),Z4039,(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,(R u82 Z1331 82),(R Z2273 u76 76),Z3399⟩,⟨⟨(R Z587 u16 16),Z4149,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2624,Z3683⟩,⟨Z940,Z1882,Z2801,Z3860⟩,⟨Z1129,Z2083,Z3113,(R Z3950 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1151 u55 55),Z2093,(R Z3121 u123 123)⟩,⟨⟨Z365,Z4045,Z365,Z365⟩,Z1346,Z2294,Z3439⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R u34 Z1720 34),(R Z2644 u123 123),Z3690⟩,⟨Z951,(R Z1900 u97 97),Z2876,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3977 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1185,Z2140,Z3194⟩,⟨⟨(R u1 Z426 1),(R Z4064 u29 29),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3495⟩,⟨Z680,Z1766,Z2679,Z3737⟩,⟨(R u18 Z983 18),Z1955,Z2922,Z3891⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,(R Z2193 u59 59),(R u63 Z3235 63)⟩,⟨⟨Z513,Z4110,Z513,Z513⟩,(R u96 Z1433 96),(R u112 Z2472 112),Z3559⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3793⟩,⟨Z1053,(R Z2006 u111 111),Z2969,(R Z3916 u72 72)⟩⟩,⟨⟨⟨Z310,Z4026,Z310,Z310⟩,(R u18 Z1293 18),Z2233,Z3333⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4129,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u96 Z1530 96),(R u98 (R u82 Z2577 82) 98),Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,Z2767,Z3831⟩,⟨(R u18 Z1083 18),(R u112 Z2051 112),Z3016,(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3962 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1155 u55 55),Z2106,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R Z374 u16 16),Z4049,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1355,(R Z2302 u61 61),Z3456⟩,⟨⟨Z627,Z4158,Z627,Z627⟩,(R u98 Z1737 98),Z2652,Z3701⟩,⟨Z962,Z1905,(R Z2883 u55 55),Z3876⟩⟩,⟨⟨⟨Z146,Z3981,Z146,Z146⟩,Z1198,(R u98 Z2154 98),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1398,(R u112 Z2356 112),Z3510⟩,⟨(R Z694 u16 16),Z1778,Z2690,Z3747⟩,⟨(R u82 Z998 82),Z1969,(R (R Z2935 u59 59) u61 61),(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4011,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1264,Z2198,(R u63 Z3265 63)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R u125 Z1480 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3577⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R u125 Z2735 125),Z3801⟩,⟨Z1064,Z2011,Z2978,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z318,Z4030,Z318,Z318⟩,Z1311,(R u112 Z2250 112),Z3341⟩,⟨⟨Z573,Z4141,Z573,Z573⟩,(R u63 Z1571 63),Z2594,Z3661⟩,⟨Z925,Z1868,Z2783,Z3837⟩,⟨(R u82 Z1103 82),Z2065,(R Z3092 u59 59),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3967 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,(R Z2115 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z379 u16 16),(R Z4055 u29 29),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1367 u59 59),(R u125 Z2319 125),Z3463⟩,⟨⟨(R Z644 u29 29),Z4162,(R Z644 u29 29),(R Z644 u29 29)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,Z3718⟩,⟨Z966,Z1929,Z2901,Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3985 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1213 96),Z2166,(R u125 Z3209 125)⟩,⟨⟨(R u65 Z450 65),Z4099,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1410,(R u112 Z2369 112),Z3525⟩,⟨(R Z745 u16 16),Z1789,Z2696,Z3769⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),Z2948,(R Z3906 u72 72)⟩⟩,⟨⟨⟨Z262,Z4015,Z262,Z262⟩,Z1273,(R (R Z2217 u111 111) u123 123),Z3317⟩,⟨⟨Z524,Z4119,Z524,Z524⟩,(R u125 Z1493 125),Z2525,Z3602⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R u125 Z2746 125),Z3808⟩,⟨Z1071,Z2027,Z3001,(R (R Z3924 u29 29) u76 76)⟩⟩,⟨⟨⟨Z345,(R Z4034 u29 29),Z345,Z345⟩,(R u82 Z1325 82),Z2257,Z3392⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,(R u96 (R u80 Z1644 80) 96),(R (R Z2616 u55 55) u59 59),Z3675⟩,⟨Z936,Z1877,Z2795,Z3854⟩,⟨(R u82 Z1115 82),Z2076,(R Z3096 u59 59),(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3973 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z420 1),(R Z4060 u29 29),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1381,Z2335,Z3488⟩,⟨⟨(R (R Z666 u78 78) u79 79),Z4166,(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,Z1755,Z2670,Z3724⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3995,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1226 96),Z2174,Z3220⟩,⟨⟨Z471,Z4106,Z471,Z471⟩,Z1424,(R u63 Z2398 63),Z3539⟩,⟨(R Z749 u16 16),(R Z1794 u97 97),Z2706,Z3787⟩,⟨Z1039,Z1988,(R Z2962 u123 123),(R Z3912 u72 72)⟩⟩,⟨⟨⟨Z305,Z4020,Z305,Z305⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3323⟩,⟨⟨Z554,Z4123,Z554,Z554⟩,Z1520,(R u34 (R u18 Z2551 18) 34),Z3633⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2756,Z3827⟩,⟨Z1076,Z2040,Z3010,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u79 79),Z4040,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,(R u82 Z1332 82),Z2276,Z3405⟩,⟨⟨(R Z588 u16 16),Z4150,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u34 (R u1 Z1663 1) 34),Z2630,Z3684⟩,⟨Z941,Z1892,Z2802,Z3861⟩,⟨Z1130,Z2086,Z3117,(R Z3954 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
