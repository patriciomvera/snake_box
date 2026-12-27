import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13825064995) (lf 155659) (lf 155659)) (lf 4094042157) (lf 132505178595473) (lf 136905641320629)) (node (node (lf 114908697059465) (lf 14362124374) (lf 114908697059465) (lf 114908697059465)) (lf 3825639445) (lf 66526963769417) (lf 3424537)) (node (lf 17044376608787) (lf 3959775259) (lf 1153045214162190496) (lf 3539279)) (node (lf 811043) (lf 5973286921) (lf 129757540335786) (lf 100065222246416))) (node (node (node (lf 1188989886728962057) (lf 126455514972206) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 11142049619144025096206) (lf 63227757748243) (lf 141303956185273)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 136904298930377) (lf 3326245)) (node (lf 990895282853224596) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3473761)) (node (lf 56628540153895) (lf 1679563) (lf 1958119) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 12214829110) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 14832804051) (lf 8389500989)) (node (node (lf 47832446984211) (lf 16644014200) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 68725987057741) (lf 3326259)) (node (lf 2214846493) (lf 696397) (lf 62129454243881) (lf 3228009)) (node (lf 3288670247) (lf 15906611405) (lf 141303419314353) (lf 100066027552796))) (node (node (node (lf 113810124972175) (lf 1876035) (lf 113810124972175) (lf 113810124972175)) (lf 32439284441139) (lf 118211661586583) (lf 3285391)) (node (lf 84626873552489231146975240) (lf 101717107875993) (lf 1585320401323098192) (lf 3547567)) (node (lf 88521357631633) (lf 127008023060679) (lf 136904835670185) (lf 3424633)) (node (lf 15637881001) (lf 62127843434573) (lf 134706483585203) (lf 102265185058846)))) (node (node (node (node (lf 1237129) (lf 16107044899) (lf 1237129) (lf 1237129)) (lf 11879686315) (lf 132506252353737) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 133055269191766) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852171285) (lf 123709622509781) (lf 3391773)) (node (lf 32437673615371) (lf 12617998506) (lf 16309346531) (lf 3342675)) (node (lf 827437) (lf 15638012103) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 11677958190) (lf 92919001391241) (lf 92919001391241)) (lf 1360112928808026126) (lf 16309199059) (lf 1153058410180968632)) (node (node (lf 10182981059645553156114) (lf 16644874360) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501730326) (lf 9150593986187843240136) (lf 3162411)) (node (lf 1288047087694594070) (lf 103915929829532) (lf 1612345848116068390) (lf 3162467)) (node (lf 100617059377319) (lf 6241755211) (lf 16040911023) (lf 117657945423896))) (node (node (node (lf 25840603766799) (lf 123157785346106) (lf 25840603766799) (lf 25840603766799)) (lf 3288670225) (lf 16443449557) (lf 68726792364093)) (node (lf 118208171548823) (lf 3825655833) (lf 15101305045) (lf 3473719)) (node (lf 53328528793625) (lf 1876169) (lf 66528037642281) (lf 3309933)) (node (lf 3825606697) (lf 44535523106831) (lf 8892402629997261095088) (lf 117658213859356))) (node (node (node (lf 13892968591) (lf 16643981379) (lf 13892968591) (lf 13892968591)) (lf 102816619602099) (lf 118211594469526) (lf 3449251)) (node (lf 101715094462613) (lf 136901614182553) (lf 123709890961617) (lf 3260741)) (node (lf 123705863954577) (lf 14430101703) (lf 9150666052578913616040) (lf 3539321)) (node (lf 25841543503883) (lf 62127843434513) (lf 134156727763122) (lf 123155906297886)))) (node (node (node (node (lf 1368207) (lf 100067235512366) (lf 1368207) (lf 1368207)) (lf 12685025453) (lf 8855446076609906966728) (lf 1693419988130267192)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 136904298930391) (lf 3473695)) (node (lf 51129237069837) (lf 4094124077) (lf 893029) (lf 3490135)) (node (lf 1876137) (lf 15638143177) (lf 16175177901) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 1071953480082866342) (lf 5973385299) (lf 1024115)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 14765670602) (lf 3359023)) (node (lf 87971601760398) (lf 175925887434784) (lf 127008828350631) (lf 3342691)) (node (lf 127005875314855) (lf 7315529805) (lf 1657386792527921232) (lf 126454038577176))) (node (node (node (lf 43432789794827) (lf 131953878499386) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 1761367) (lf 17249018097)) (node (lf 12282224791) (lf 3825639449) (lf 14832738461) (lf 3277117)) (node (lf 53328528777241) (lf 1630279) (lf 136905372803303) (lf 3457393)) (node (lf 7046897705) (lf 1504245711217672206) (lf 1990771) (lf 126454307012636))) (node (node (node (lf 44532435656719) (lf 13825253454) (lf 44532435656719) (lf 44532435656719)) (lf 102266796671155) (lf 48934106603545) (lf 3211529)) (node (lf 119309428072601) (lf 1116994424628641944) (lf 123709890896033) (lf 3162443)) (node (lf 123705863905425) (lf 1646665) (lf 15906463915) (lf 3342715)) (node (lf 12550774955) (lf 123709085573325) (lf 68727597867123) (lf 131951999451166)))) (node (node (node (node (lf 1630375) (lf 117659421818926) (lf 1630375) (lf 1630375)) (lf 15906218125) (lf 8855446076609772716176) (lf 141303956283609)) (node (node (lf 5570207763) (lf 15033401440) (lf 5570207763) (lf 5570207763)) (lf 16443187381) (lf 136903762043033) (lf 3195173)) (node (lf 121506572181645) (lf 8389107765) (lf 1941733) (lf 3318163)) (node (lf 125356406571176) (lf 1663051) (lf 1974511) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 6241853525) (lf 8389566573)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 1720522) (lf 3522863)) (node (lf 10671538318) (lf 581699) (lf 1071983720075411622) (lf 3506535)) (node (lf 15503581351) (lf 15906480331) (lf 141303419347177) (lf 10201563160))) (node (node (node (lf 10671497359) (lf 13825065027) (lf 10671497359) (lf 10671497359)) (lf 132503030833297) (lf 1540279456911474710) (lf 3162371)) (node (lf 963870386419859607) (lf 8120639513) (lf 1843297) (lf 3440961)) (node (lf 2214797329) (lf 12027736550504451858498) (lf 136904835915945) (lf 3178869)) (node (lf 15637749927) (lf 1071971074416623758) (lf 7718199347) (lf 10469998620))) (node (node (node (lf 82209907429036952849072136) (lf 133054732320846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825639475) (lf 66526426882121) (lf 3457297)) (node (lf 7969822190145161576596) (lf 4094124075) (lf 1153045214430691536) (lf 3359055)) (node (lf 1008894837687255184) (lf 4899528713) (lf 15235375275) (lf 83572547584016)) (node (lf 3288703019) (lf 132505178595529) (lf 68727597867061) (lf 11677319203))))) (node (node (node (node (node (lf 548875) (lf 14362001443) (lf 548875) (lf 548875)) (lf 4094009357) (lf 132506252353741) (lf 134706483601589)) (node (node (lf 114908697043081) (lf 15369683030) (lf 114908697043081) (lf 114908697043081)) (lf 7852204085) (lf 53332287234073) (lf 3522841)) (node (lf 17044376608779) (lf 103916399648939) (lf 1859683) (lf 3162451)) (node (lf 368681) (lf 7047028745) (lf 130857051963562) (lf 102264245534736))) (node (node (node (lf 10268844169) (lf 131953073193006) (lf 10268844169) (lf 10268844169)) (lf 1360113478899417126) (lf 12470512450370236071954) (lf 141303956054201)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 123709622395033) (lf 3162407)) (node (lf 990895282853224588) (lf 103916399665309) (lf 57731273252903) (lf 3490145)) (node (lf 56628540203047) (lf 1695947) (lf 1958095) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 7583703087) (lf 16443416787) (lf 8389369917)) (node (lf 47832447049751) (lf 31339772813337) (lf 53332555702301) (lf 3424565)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 66527500755017) (lf 3309929)) (node (lf 3825541159) (lf 14832738445) (lf 132506789224625) (lf 102265050841116))) (node (node (node (lf 113811198713999) (lf 15435874371) (lf 113811198713999) (lf 113811198713999)) (lf 30240126951443) (lf 118761685926086) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 1585320401323098144) (lf 3178821)) (node (lf 123705863954589) (lf 14430052551) (lf 9150666052579048063144) (lf 3449251)) (node (lf 15637749897) (lf 53331750412361) (lf 133605898215603) (lf 10603749406)))) (node (node (node (node (lf 1368201) (lf 16241279011) (lf 1368201) (lf 1368201)) (lf 12684992683) (lf 123709085524113) (lf 66528306077785)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568025198314593337364) (lf 136903762043093) (lf 3522845)) (node (lf 10404224881745549475850) (lf 12550815914) (lf 133056343867619) (lf 3359063)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 13429734148748914294828) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510351) (lf 16309215443) (lf 1153058410180837560)) (node (node (lf 99516339658901) (lf 1015909) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3244331)) (node (lf 1288047087694594062) (lf 4094107697) (lf 1612345298024710182) (lf 3228003)) (node (lf 11745435815) (lf 7315497035) (lf 16040714415) (lf 123155503644696))) (node (node (node (lf 43432789811215) (lf 12483076154) (lf 43432789811215) (lf 43432789811215)) (lf 7583703081) (lf 16443482325) (lf 14020088509751603462204)) (node (lf 12282175639) (lf 8120639543) (lf 15101305037) (lf 3506487)) (node (lf 2214846481) (lf 1745101) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 3288670217) (lf 1504246261309063238) (lf 9445818464107209818288) (lf 123155772080156))) (node (node (node (lf 113811198828687) (lf 1015875) (lf 113811198828687) (lf 113811198828687)) (lf 133602945179827) (lf 1777753) (lf 3482023)) (node (lf 119309428007063) (lf 833265998702641304) (lf 141302345474265) (lf 3293509)) (node (lf 88521223381137) (lf 15503843527) (lf 16040960203) (lf 3162491)) (node (lf 10994520700901422022666) (lf 62128917192781) (lf 1099011914909499570) (lf 10604027934)))) (node (node (node (node (lf 1630351) (lf 102266258800686) (lf 1630351) (lf 1630351)) (lf 15906250925) (lf 8265082710607389065360) (lf 1693419988130136120)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 16443154611) (lf 123709622509721) (lf 3490079)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 958565) (lf 3539287)) (node (lf 1482925) (lf 14564270217) (lf 15906480301) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 1071953480082866318) (lf 6241820755) (lf 1024059)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 1802450) (lf 3440943)) (node (lf 10738720918) (lf 175925887369248) (lf 1071984270166999238) (lf 3359079)) (node (lf 15503532199) (lf 7315628109) (lf 1657386792527921200) (lf 131951596797976))) (node (node (node (lf 43433863536651) (lf 133053390143546) (lf 43433863536651) (lf 43433863536651)) (lf 97318524493969) (lf 48934106587159) (lf 17249018081)) (node (lf 14429708439) (lf 8120639541) (lf 123709890928797) (lf 3350935)) (node (lf 2214830097) (lf 47834058006599) (lf 132506789404873) (lf 3482023)) (node (lf 7046766601) (lf 1071971074416656582) (lf 7852679251) (lf 131951865233436))) (node (node (node (lf 44533509529617) (lf 15369617486) (lf 44533509529617) (lf 44533509529617)) (lf 133053122248883) (lf 53332287348809) (lf 3293449)) (node (lf 119309428007049) (lf 1116994424494424216) (lf 141302345474209) (lf 3244363)) (node (lf 725166411895472272) (lf 5436416071) (lf 16040878283) (lf 3391869)) (node (lf 12550791339) (lf 132505178595533) (lf 66528306159701) (lf 133051511095326)))) (node (node (node (node (lf 891803995751956616) (lf 123156980039726) (lf 891803995751956616) (lf 891803995751956616)) (lf 8707709976289488486540) (lf 1728595) (lf 141303956283577)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 136904298930389) (lf 3227941)) (node (lf 121508719730837) (lf 4094009373) (lf 2007269) (lf 3375457)) (node (lf 1368103) (lf 1486229663507824650) (lf 16175194343) (lf 86871619387416))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (lf 3288719405) (lf 7852499029) (lf 8389566557)) (node (node (lf 47832447000599) (lf 16107143280) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 1810525) (lf 3162419)) (node (lf 1318945) (lf 614467) (lf 1908841) (lf 3539303)) (node (lf 15503646887) (lf 14832771277) (lf 132507057856689) (lf 86871887822876))) (node (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 1540279456911376406) (lf 3187075)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 53332555800657) (lf 3473729)) (node (lf 6509830169) (lf 118211393167559) (lf 136905372803273) (lf 3342709)) (node (lf 12416589993) (lf 1071970524325265550) (lf 63228563054643) (lf 10603487262))) (node (node (node (lf 79724190736521) (lf 136353267253326) (lf 79724190736521) (lf 79724190736521)) (lf 4094074931) (lf 66526426882073) (lf 3490065)) (node (lf 7969822186296669536392) (lf 4094124059) (lf 1013430876934635680) (lf 3440975)) (node (lf 319523) (lf 5973352521) (lf 130857723248842) (lf 85771570872336)) (node (lf 4094009387) (lf 114912858284177) (lf 66528305913909) (lf 12214255651))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1876003) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 7315365933) (lf 123709085556881) (lf 1103514964915290292)) (node (node (lf 114910844559501) (lf 126458199326806) (lf 114910844559501) (lf 114910844559501)) (lf 4094074901) (lf 66526963769369) (lf 3244315)) (node (lf 32437673631771) (lf 103366643826858) (lf 13060754226330580041762) (lf 3277139)) (node (lf 434217) (lf 14027399367) (lf 1941613) (lf 9664225296))) (node (node (node (lf 13490069641) (lf 133052584837166) (lf 13490069641) (lf 13490069641)) (lf 1360113478899417102) (lf 14430150867) (lf 136904835801273)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 1396146674501828646) (lf 136904298930329) (lf 3227943)) (node (lf 1302559) (lf 103916399599773) (lf 1612345848116297798) (lf 3514795)) (node (lf 10846928735012546469922) (lf 1679437) (lf 1958063) (lf 10201096216))) (node (node (node (lf 112161730035853) (lf 113262180548666) (lf 112161730035853) (lf 112161730035853)) (lf 62125695688721) (lf 14295916693) (lf 68727329366077)) (node (lf 10671562903) (lf 66524279136309) (lf 68725987057693) (lf 3359031)) (node (lf 18144022437905) (lf 1679561) (lf 66527500754985) (lf 3342697)) (node (lf 2751782921) (lf 15906480269) (lf 9445818464107210014928) (lf 10469531676))) (node (node (node (lf 11745353871) (lf 16107044931) (lf 11745353871) (lf 11745353871)) (lf 63225610018867) (lf 118761685926038) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 1585320401323032608) (lf 3195205)) (node (lf 88521357598865) (lf 15503794375) (lf 8855486620552901755048) (lf 3473785)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 134156727894226) (lf 113260301500446)))) (node (node (node (node (lf 1630345) (lf 16643981347) (lf 1630345) (lf 1630345)) (lf 11611234445) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 7674638256168252850316) (lf 14362312790) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 119311441764505) (lf 3359007)) (node (lf 1286173) (lf 1548349) (lf 827491) (lf 3424599)) (node (lf 1417385) (lf 14564335817) (lf 13429788191944442740780) (lf 15369109520))) (node (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 97318524477583) (lf 133055269994707) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 1876092) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957927) (lf 9150562459341049888920) (lf 3309867)) (node (lf 1288047087694561294) (lf 3825606689) (lf 128108608643271) (lf 3260771)) (node (lf 127005338443943) (lf 5167996941) (lf 1974385) (lf 10201374744))) (node (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 7583703057) (lf 14832803989) (lf 2105583)) (node (lf 14429659287) (lf 66524279136297) (lf 15101304989) (lf 3522871)) (node (lf 6509830175) (lf 1876173) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 7046832169) (lf 1504246261309063182) (lf 9445818464106941382832) (lf 10469810204))) (node (node (node (lf 927837191354318991) (lf 117661569302606) (lf 927837191354318991) (lf 927837191354318991)) (lf 133603213615283) (lf 53332287348821) (lf 3514795)) (node (lf 119307280490633) (lf 1116994424628740264) (lf 123709890961569) (lf 3342661)) (node (lf 123705863938201) (lf 15503909063) (lf 15906660555) (lf 3187075)) (node (lf 102816082665643) (lf 62128917192777) (lf 133605831098546) (lf 15369224222)))) (node (node (node (node (lf 1368215) (lf 11677491246) (lf 1368215) (lf 1368215)) (lf 12684992653) (lf 8855446076609906966672) (lf 1693419987324829752)) (node (node (lf 1812111379) (lf 133055940280416) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 136903762043081) (lf 3522847)) (node (lf 85837127663781805736280076) (lf 8389107771) (lf 1876195) (lf 3293529)) (node (lf 1876141) (lf 15638012041) (lf 132507057627309) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 12214640694) (lf 5033287691) (lf 5033287691)) (lf 1071953480082833550) (lf 7852433491) (lf 942139)) (node (node (lf 30238247673875) (lf 15436054630) (lf 30238247673875) (lf 30238247673875)) (lf 101167352135846) (lf 1802442) (lf 3457327)) (node (lf 10738720910) (lf 175925618933792) (lf 1071984270166999206) (lf 3424615)) (node (lf 12282355879) (lf 14027432139) (lf 1657386792527724592) (lf 133051108442136))) (node (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 48934106488855) (lf 17248952545)) (node (lf 118209782210711) (lf 3825541145) (lf 123709890863261) (lf 3375425)) (node (lf 53328528777233) (lf 56630687948871) (lf 132506789404841) (lf 3506545)) (node (lf 11879653543) (lf 936862535504150670) (lf 7852679219) (lf 133051376877596))) (node (node (node (lf 82208726765350394861289480) (lf 126457662455886) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 133053390684339) (lf 66526963769431) (lf 3326217)) (node (lf 6789122479188201341064) (lf 1531963) (lf 141302345441489) (lf 3293515)) (node (lf 1008894837821505688) (lf 5973286983) (lf 16040878251) (lf 3416479)) (node (lf 102266259734699) (lf 114912858316945) (lf 66528306159669) (lf 136350046027806)))) (node (node (node (node (lf 1122313) (lf 11677769774) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 63227757764691) (lf 136905641238713)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 123709622493337) (lf 3260709)) (node (lf 846764701413179532) (lf 8389107757) (lf 1892455) (lf 3408225)) (node (lf 30239724216359) (lf 13893214411) (lf 16175194319) (lf 10200834072))) (node (node (node (lf 15944059559947) (lf 133053121708086) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688749) (lf 7852433429) (lf 8389566525)) (node (node (lf 30238650327059) (lf 136355683172466) (lf 30238650327059) (lf 30238650327059)) (lf 100617260679318) (lf 68725987057749) (lf 3277107)) (node (lf 18144022470681) (lf 680003) (lf 66528037642343) (lf 3178857)) (node (lf 1035927981531660455) (lf 15906513101) (lf 141303419347153) (lf 10469269532))) (node (node (node (lf 13892722831) (lf 15033172035) (lf 13892722831) (lf 13892722831)) (lf 1080961228892078224) (lf 1540278906820018198) (lf 3195139)) (node (lf 48930482233367) (lf 101717107974297) (lf 53332555800609) (lf 3506497)) (node (lf 6509830161) (lf 127007486189767) (lf 136905372803241) (lf 3252619)) (node (lf 11879653513) (lf 1712209) (lf 134706483716307) (lf 95668115193886))) (node (node (node (lf 114908697059469) (lf 13825441870) (lf 114908697059469) (lf 114908697059469)) (lf 7852171315) (lf 66526963769429) (lf 3522833)) (node (lf 7969822190145161576584) (lf 3959840811) (lf 1153045214430691488) (lf 3457359)) (node (lf 352291) (lf 7047094345) (lf 130857723248810) (lf 86871082516496)) (node (lf 3020251149) (lf 132506252353743) (lf 112434676543674628493180980) (lf 12482723875))))) (node (node (node (node (node (lf 1171593) (lf 15435874339) (lf 1171593) (lf 1171593)) (lf 7315234829) (lf 132505178579089) (lf 1117027413064843444)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852236853) (lf 103972048137830297449857048) (lf 3326235)) (node (lf 32437673615379) (lf 12617998514) (lf 13060808269526108487714) (lf 3293523)) (node (lf 434221) (lf 14564270279) (lf 68727060930637) (lf 113259361976336))) (node (node (node (lf 13490135177) (lf 136351119769646) (lf 13490135177) (lf 13490135177)) (lf 1360113478899384334) (lf 133605092925651) (lf 1153058410180968664)) (node (node (lf 46732801187861) (lf 16643981413) (lf 46732801187861) (lf 46732801187861)) (lf 1396146674501828630) (lf 136903761928345) (lf 3309863)) (node (lf 17044242358287) (lf 103916332548268) (lf 1612345848116297766) (lf 3539297)) (node (lf 10847144912192706764834) (lf 5436448843) (lf 16040911055) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 117660227125306) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 14832836821) (lf 68727329235005)) (node (lf 100615985504407) (lf 3825655849) (lf 12839492372788570325020) (lf 3424567)) (node (lf 2214846489) (lf 1745097) (lf 66528037642313) (lf 3244397)) (node (lf 7046766631) (lf 1695823) (lf 9445818464107210014896) (lf 113260167282716))) (node (node (node (lf 13892837519) (lf 16241279043) (lf 13892837519) (lf 13892837519)) (lf 92487031319405306755432466) (lf 118761685827734) (lf 3350935)) (node (lf 84122774184073) (lf 136901614280857) (lf 1585320401054597152) (lf 3227973)) (node (lf 123705863954585) (lf 127008023109831) (lf 9150634525732254580904) (lf 3506553)) (node (lf 1400875) (lf 53331750412305) (lf 134156727894194) (lf 117658348077086)))) (node (node (node (node (lf 1237135) (lf 1015843) (lf 1237135) (lf 1237135)) (lf 15906218155) (lf 132506252353681) (lf 1693419988130267224)) (node (node (lf 7674638256168252850312) (lf 15369764960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 123709622509769) (lf 3440927)) (node (lf 33537051025429) (lf 4094124085) (lf 860261) (lf 3473751)) (node (lf 1482921) (lf 15638077641) (lf 16175177933) (lf 126453501706256))) (node (node (node (lf 1812045835) (lf 113261912113206) (lf 1812045835) (lf 1812045835)) (lf 792729753094504590) (lf 1744981) (lf 1153058409375531192)) (node (node (lf 116560313417877) (lf 131956831289446) (lf 116560313417877) (lf 116560313417877)) (lf 101717107957911) (lf 14832787659) (lf 3326251)) (node (lf 1288046537603203086) (lf 175925887434800) (lf 128108608643239) (lf 3309923)) (node (lf 12282306727) (lf 6241787981) (lf 62129722695761) (lf 15369175064))) (node (node (node (lf 25840603750411) (lf 126456320278586) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 9003002018649834406036) (lf 2097390)) (node (lf 118209782161559) (lf 66524279136281) (lf 14832803997) (lf 3211577)) (node (lf 2214830105) (lf 125358554317000) (lf 108807751488355205353373736) (lf 3441009)) (node (lf 3825541129) (lf 1504246261309030414) (lf 9445818463007429755056) (lf 15369207836))) (node (node (node (lf 1187857) (lf 123159127523406) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 66526426882133) (lf 3547567)) (node (lf 119309428007061) (lf 1116994424628740248) (lf 141302345474257) (lf 3211591)) (node (lf 123705863938193) (lf 1035945575865450695) (lf 15906660523) (lf 3219847)) (node (lf 11745468587) (lf 62128917192721) (lf 2007157) (lf 126454441230366)))) (node (node (node (node (lf 1630359) (lf 113261375242286) (lf 1630359) (lf 1630359)) (lf 15906349229) (lf 8855446076609906933904) (lf 141303956283625)) (node (node (lf 3422724115) (lf 136354475212896) (lf 3422724115) (lf 3422724115)) (lf 12416622741) (lf 119311441666201) (lf 3178789)) (node (lf 121506840682645) (lf 4094074909) (lf 1908965) (lf 3244381)) (node (lf 1876149) (lf 8560262142083443769480) (lf 1080994217999302828) (lf 9664692240))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 1071952929991475342) (lf 5704933397) (lf 207816020082746)) (node (node (lf 30238650343447) (lf 133057014022256) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135830) (lf 14765670602) (lf 3506479)) (node (lf 87971601760398) (lf 1441184869865881632) (lf 1071984270166769830) (lf 3457383)) (node (lf 127005875364007) (lf 14832738507) (lf 1657386792259289136) (lf 136349643374616))) (node (node (node (lf 9961448981879765196810) (lf 12483264570) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 132503030849681) (lf 1540279456911474758) (lf 141303889133792)) (node (lf 14429905047) (lf 8120639529) (lf 1008927826794610844) (lf 3408193)) (node (lf 6509830173) (lf 12027664488512367419458) (lf 136904835915977) (lf 3539313)) (node (lf 12416524455) (lf 1071971074416656526) (lf 64329148424243) (lf 136349911810076))) (node (node (node (lf 82209907429036952849072140) (lf 131955220676686) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1482805) (lf 53332287348761) (lf 3293455)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 141302345375905) (lf 3342667)) (node (lf 1008894837821505680) (lf 7047028807) (lf 16040681643) (lf 3383707)) (node (lf 1417261) (lf 123709085573321) (lf 68727597867093) (lf 10604216350)))) (node (node (node (node (lf 1188989886728896521) (lf 15369355310) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 26941189316623) (lf 47834460741651) (lf 141303956185305)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 136903762026649) (lf 3309861)) (node (lf 990879889489035404) (lf 8389107741) (lf 57731273482311) (lf 3440993)) (node (lf 56628003282983) (lf 13893214411) (lf 16175194287) (lf 95667712540696))) (node (node (node (lf 42333143965709) (lf 136351656640566) (lf 42333143965709) (lf 42333143965709)) (lf 3288719401) (lf 14564368595) (lf 8389501021)) (node (node (lf 47830836371475) (lf 16241361010) (lf 47830836371475) (lf 47830836371475)) (lf 1515577) (lf 53332555767837) (lf 3309875)) (node (lf 18144022470673) (lf 811075) (lf 62129454243913) (lf 3211625)) (node (lf 1384489) (lf 14027432077) (lf 141303419347121) (lf 95667980976156))) (node (node (node (lf 96217938927759) (lf 827459) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 119311441748119) (lf 3227907)) (node (lf 48929945346057) (lf 136901614297269) (lf 53332287299617) (lf 3522881)) (node (lf 88521357631641) (lf 13893181639) (lf 132506789159081) (lf 3375481)) (node (lf 15637815465) (lf 53331750412365) (lf 134706483716275) (lf 100066161770526))) (node (node (node (lf 97316511015049) (lf 123159664394326) (lf 97316511015049) (lf 97316511015049)) (lf 4094107701) (lf 53332287332377) (lf 3178773)) (node (lf 7969822190145161560200) (lf 3959840795) (lf 1153045214430625952) (lf 3490127)) (node (lf 417827) (lf 7047159881) (lf 130857723052202) (lf 95667175669776)) (node (lf 7315234859) (lf 123709085573265) (lf 136905641320661) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1632461c42b08c5 0x231e1d888c58a22 0x232612682430efd 0x1492465c3e50795) (w 0x149a466c339067e 0xd3a467c17b0302 0xe141eb48d1871a 0x235632688d387b6)) (q (w 0x16da46bc24d0f29 0x12411248d99192 0x23763bb873291b7 0x1ddc34648df8daa) (w 0x4a4470c6d50d1b 0x23963b186b291c7 0x14f444b48e78e6a 0x12143d848e99122))) (q (q (w 0x1b52476c53d11d7 0x12143d948ef8eee 0x1b7a478c8b91126 0x23ce19a86df8cde) (w 0x23d639a87630d1d 0x23ae45988eb1121 0x1a4c19a866d0db9 0x23e63b1876091ef)) (q (w 0xcd430888fb8db2 0x1d843b1874e91fb 0x2406284853291ff 0x1ac2481c497069d) (w 0x1a343af49058eee 0x24263b1871e920f 0x2436273890b8ec2 0x534273490f8c26)))) (q (q (q (w 0x244e29e860e9223 0x4b448ac68d0e35 0x24663bb875e922f 0x1d8633487610c25) (w 0x1d7a48dc7770e35 0x1c6434f491d91ba 0x247e1a1818b0dd6 0x248630988fb0669)) (q (w 0x1ac2491c66b0e6d 0x246436246b191de 0x24661d184b091df 0x12c2492c1d90ad1) (w 0x3c1ec49278856 0xed61da88d09253 0x1ddc3a6492b87b2 0xfd41fd834e925b))) (q (q (w 0x1a563378694925f 0x1a6c498c75d0e8d 0x1b9a499c18b0b1a 0x16361a1858d1262) (w 0x8da33dc7250cf5 0x68c111493183e6 0x24de13782b6926b 0xcd249cc9050e99)) (q (w 0x1d4c348493b8486 0xc4c3e9493d8d6a 0x1f740f987e0927f 0x250e06684669283) (w 0xad2495c92b07b5 0x19340d8853703c2 0x251e29e88d8928b 0x25260a6814b0f15))))) (q (q (q (q (w 0xcd4273860d0b6d 0x252e36a871b0e9a 0x253632681b90a6d 0x253e32683ff07b1) (w 0x1aea4a8c169026d 0x35409c46bb8eda 0x255616582a492a7 0x119a4abc2990c0d)) (q (w 0x1cca4acc385071a 0x16ca399c5b1125a 0x24f409548ff91fe 0x2576186830692b7) (w 0x257e0a480b70259 0x1f1a4b0c28d04e1 0x10fc1da49638746 0x12cc27e84ff12cb))) (q (q (w 0x6dc29a4967896a 0xccc470812c92d3 0x25b6251850092d7 0x20c24b7c3fd0a01) (w 0x25c609980c70192 0x1b744b9c7250e45 0x1bf24bbc4e512eb 0x102428049798ea6)) (q (w 0x25f639286fe92f7 0x19a4363497f8d6e 0x260e48a84e49303 0x26163b987750dad) (w 0xd3a4c3c9770665 0xd9c1e9498987ee 0x262626589889317 0x1ad2246c48d1205)))) (q (q (q (w 0x1b6c11386b58cd6 0x26361f8834e9207 0xaa24c7c7770d89 0x23ec309499191de) (w 0x26564c786d49327 0x19b436549978552 0x266e34982a91333 0x1a3c4cec7630e19)) (q (w 0x1c2a4d0c45b133f 0x26963af89a38eee 0x1d5a4d3c9810d1d 0x1c4a4d4c5b70cde) (w 0x19bc35c49ab8cde 0x1bea4d6c2270cdf 0xf3c22d89af933a 0x20c4165888a9363))) (q (q (w 0x26d60db82bc9367 0x20cc4188475107d 0x26e64d1871a936f 0x1a4a3b9c7750ee5) (w 0xb2c44b46938cda 0x1dbc34c49bb9066 0x1392367c18b0d9e 0x1af2336c66d0e46)) (q (w 0x198634e82670cc2 0xd0a4dec8830331 0x22b40cc49bf8dc6 0x62c33386a09383) (w 0x1a8628d85e68ccf 0x241438d49c38a2a 0xcca4e3c227138b 0x7cc11849c992ea)))))) (q (q (q (q (q (w 0x27360f9857e9397 0xcca4e7c5090af9 0x1ddc37c49d19206 0xf3c4eac71b13a7) (w 0x22d42a888ba93af 0x276e4bc869093b3 0x26ae36689ab08b5 0x1b1a4eec9230e1d)) (q (w 0x46c05746c791ca 0x4b2226c29b089a 0x1d8c37d48e59342 0x1f9c4d887e493bf) (w 0x27860db82369363 0x18cc3f9826f0fc1 0x1f624f1c7f70c62 0x1f424f2c3150626))) (q (q (w 0x20a24f3c84f0626 0x14a24f4c7bf063e 0x23dc09649eb8a7a 0x116c1e7886c93db) (w 0x19a4335870d0dfa 0x26c4096868f0d22 0xb6e36782da8cd3 0x1792148c291015d)) (q (w 0x4b2367c5150a36 0x17224d8c227127a 0x159a4f7c3f30b2a 0x27c62e585c7071e) (w 0x27ce28b851b0c51 0x27d61c683910b99 0x16dc4fbc66b0ea1 0x206423a882693f3)))) (q (q (q (w 0x27f62a9839693f7 0x27fe10582170afd 0x10661a3834b0831 0xbba500c36b07b1) (w 0xcd2177c2f1031e 0x106c25c42f18482 0x4ca502c3991407 0x64c1764a0782be)) (q (w 0x75c0de4a09831a 0x282e212834e837b 0xf6a506c25f0609 0xa541834a0f86d2) (w 0x1b1c1144a11851a 0x28563b686589427 0x285e0c580050d2e 0x184a50cc53b0c21))) (q (q (w 0x17c43fa4a1b890a 0x1ac41994a1d8fee 0x19640024a1f844a 0x5c1ec46598cb6) (w 0xaa447786148cb7 0x288622084d691df 0x1eda511c30d0661 0x2042512c2c90596)) (q (w 0xfe41a74a278596 0x28ae16786129453 0x14aa50dc2cf1435 0x14542854a2d8346) (w 0x28be03381368a17 0xf6a518c66b0d91 0x26544aa4a338746 0x14f430a4a35866a))))) (q (q (q (q (w 0x24b649686f8946f 0x19ac36d4a398b6e 0x1d4619a866b8ea2 0xa9a51dc0470449) (w 0x28fe1988a3d932a 0x290610582110465 0x1cda521c1d50465 0x10a425847379462)) (q (w 0x24e649c82249463 0x1c0a522c1a30549 0x1db437847038eda 0x262626489888de3) (w 0x1852523c3fd09f1 0x13c425a4a498a76 0x208c12087909497 0x293e10e8243149b))) (q (q (w 0x4e2526c8c91499 0x294e0338a51802a 0x1cd252ac42b0971 0xd9c1ed4a578ec6) (w 0x169c4c54a598b4e 0x296e265834e9317 0x11a24c8c9910c21 0x297e00a8a5d8032)) (q (w 0xf5a530c447069d 0xf4a531c06b0b56 0x64c12e4a6586b6 0x25964b2846694cf) (w 0x1226244848f069d 0xd3a534c36908d1 0x16842854a6b8942 0xa643024a6d8b02)))) (q (q (q (w 0x296a537c6270c5e 0x97c1854a718992 0x14a439b82a894e7 0xafc29d862e8e6f) (w 0x18ac0f0856494eb 0xfdc4c64a778c4e 0x24e649c85b487ef 0xa9a35cc9a90d71)) (q (w 0x2854371498d9302 0x181a4d4c343000a 0x10241a74a15853a 0x189c28d8a6e94f3) (w 0xd3a53ec64d14f7 0x140c2f34a7f871e 0x2a0e13782bc9503 0x12b428083bb09f9))) (q (q (w 0x18a2256c3450696 0x9bc1854a858a76 0x13fc1c684fc950f 0x2044164879e9513) (w 0x2a360d187b09517 0xd3a547c1690269 0x138a016c191005a 0xfbc2734a919392)) (q (w 0x2a5639287549527 0x250a54bc42b08c9 0x112c2f24943891a 0x2a6e2148a998966) (w 0x168c54ec3a307a5 0x2a8626684b2953f 0x18aa551c47709c5 0xcd2552c62703c2))))))) (q (q (q (q (q (q (w 0x209c51382a7132a 0x1243c04aa79022 0x1986330818a9553 0x22a555c27d0baa) (w 0x273a556c3bb0786 0x267c22c49cf8b42 0x81c48f4aaf8252 0x12e41db84b2840f)) (q (w 0x2ace05c81289563 0x142a55ac26f0bd9 0xe1429b45318a62 0x14242f24ab7871e) (w 0xa9c4d3812c9573 0x2af618f83309577 0x13824c9c9930661 0x15442e64abf93aa))) (q (q (w 0x116c4dc84e69583 0x128c24e834e9587 0x8e429d85cc958b 0x2b1e16c83350c2a) (w 0x29e2535c49b14d5 0x245427344038806 0x4a2564c12b14f3 0x243430a4acb820a)) (q (w 0x11a2486c53d090a 0x290c11b4acd86ce 0xcd2567c5ab1487 0x59409b4ad19192) (w 0x2a5654a872295a7 0x16c256ac26f0bcd 0x209256bc53f07da 0xf2a56cc6310856)))) (q (q (q (w 0x2b762738adb93aa 0xa9c4ccc9990e21 0x2b864d382a695bf 0x1c36386890909c5) (w 0x242622c899f0259 0x16c2571ca790251 0x26840944ae587ca 0x2b9e2aa85349343)) (q (w 0x20a2574c3e309cd 0xf9c3bf4aeb8c66 0x2bbe0a187be95db 0xaea578c1490f3d) (w 0xd0a579c1af05c2 0x2bbc27146ed8dda 0x2b9a577c4bb099e 0x2bd60cc85970366))) (q (q (w 0x291a57bc5030b05 0x246c3624a478caa 0x1cce39985248d8b 0x246e05d815b1585) (w 0x2af2388c7250e21 0x2bee3938af98dbe 0x57c2718a270f7e 0x4d257ec1330276)) (q (w 0x1b843664aff8276 0x118c00b84648d9b 0xf5c00983d29603 0xda400783da9607) (w 0x246c3cf4b0594d2 0x2c2657d84e2960f 0x2a6a585c0c30fb9 0x1382586c4b90ada))))) (q (q (q (q (w 0x2bf2587c5b1152a 0x5c09c4afd818a 0x1c6c57784b29623 0x30c22d870b0eee) (w 0x544386845a8e17 0x2bf43df879f0176 0x1f7425984bb099e 0x1f720a8c8110e16)) (q (w 0x4aa385c77f00c2 0xf942da470d922a 0x2bbe0a684e2922b 0xad4589c015056d) (w 0xf041dc84b6962b 0x2c3640f8b0d069e 0x12d258bc0c30251 0x10a41a783c10772))) (q (q (w 0x2c0a586c81f161a 0x5c43cf4b198b46 0x1ca43b686e29637 0x10a41a746e38686) (w 0x2c7e29e8524963b 0xaea590c3990795 0x267422c4b2383b6 0x6c429a4b258e3e)) (q (w 0x180413585e6964f 0x1b9e37383429653 0x2cae29980190a69 0x14e2596c36b0a71) (w 0x189a492c533124a 0x1f72597c5510ca2 0xe642bf4af195e2 0x207c558834e9663)))) (q (q (q (w 0x2cd61cf8b029667 0x2cde1a785a307ee 0x2ce61d084cb0961 0x17a259dc1d90ac9) (w 0x149259ec60104d6 0x26e42704b3f8a06 0x1bac1a14b4188b6 0x2d0e16c879e8dd7)) (q (w 0x17942f682930c0d 0xb640a78330968b 0x2d26485860e968f 0x149429581c70a9d) (w 0x5340ae870a838f 0x2d2e4ea84e48e17 0x1a440954b4d879a 0xf3c5a7c6fd0ea6))) (q (q (w 0x275c2734b518096 0x1ddc37c88ca93af 0x2d5624f862a96a7 0x15cc53b84470961) (w 0x2c025abc64d0b32 0x127c5834b598916 0x4ec2724b0788d6 0x1f7425981330976)) (q (w 0xafc15380b10186 0x9bc4088b070c5a 0x1494319853b1026 0x1c9438d86c90e72) (w 0x1bf437f87770ea6 0xd541f288cb0df2 0x12e41cc83a3102e 0x20a412f85e50a06)))))) (q (q (q (q (q (w 0x2d6440c85ff0bd2 0x194c328881b1046 0x208440f8b570c9e 0x1be659985ff0bca) (w 0xa9a37ecabf1195 0x168c2bd46ff8186 0x113e056844e8eef 0x208a55fc19b0569)) (q (w 0xcc2583c821163e 0x12ca5abc61511f6 0xe8c25c4b598992 0x5425aec81716b7) (w 0xd54319881304de 0x206c4fd882916ba 0x209c59985e916b2 0x54640c88210df2))) (q (q (w 0x2ccc0a8844b0965 0x232c4ef873482a3 0x12ca37cc823160e 0x54439acb01088e) (w 0x132448c41519666 0xd541f286fc93bf 0xe641d184bb102e 0x244a37ec4b90966)) (q (w 0x1c8c39287670c72 0x232a391cb0f09c2 0xe841a7472586aa 0x15ec40f8a991667) (w 0x2c340a885090b42 0x2a66328864e82a3 0x12d25acc5510b89 0x12c0954b5d8996)))) (q (q (q (w 0x2d861a883ce96bf 0x18125b1c2c90669 0x146c4ab46058a36 0x181e28d860692af) (w 0x15922b1c5170ac5 0x145c2b445658a2e 0x165e28c85968ad3 0x28522b3c5170acd)) (q (w 0x143c2a54a158896 0x17f628985fc8a97 0xe6a1acc33906b1 0x5f40f5439b8676) (w 0x1536287854c83d7 0x99a2a7c50f0a9d 0x5ec0d2426782fe 0x162e288858a834b))) (q (q (w 0x69a211c33d0845 0xce41ab41a782f6 0x14160c0850486af 0x27ba283c1810a0d) (w 0x32c57949ef8b3a 0x144e2898aaa95e7 0x1248dc4771235 0x199400246638cc6)) (q (w 0x197632e80048ccb 0x62a002c65f0009 0x1a640c5465f8d2e 0x1a6634d818a8d2f) (w 0x62a34dc69d0315 0x1b0c145418b8d3e 0x1a7637283428517 0x18da1a1c6e90685))))) (q (q (q (q (w 0x1dac31b469f8ee2 0x1a263ba86888c6f 0xa2a340c7630d01 0x1d4c33c428b8ec6) (w 0x19f6370867c8cf3 0x1a2a341c6e10d05 0x1db4394468b8dc2 0x1a8e3b686a28d87)) (q (w 0x18da354c76d0d51 0x1dbc32e46378eda 0x1a5e3b786968cbb 0x1caa34ec76f0d39) (w 0x1d7435246e18eba 0x1b963ae87408d4b 0x1a62002c75d0009 0x1d7437346998eba))) (q (q (w 0x1ba63a5872c8dcf 0xd0a34dc74b0d35 0x1c6433943438e96 0x19de38c86768ce7) (w 0x1c1a37ac7190de9 0x1c6438a47078e32 0x198e38c86628e2b 0x19d2375c7190dd5)) (q (w 0x1b4c34346758da6 0x1abe36986ae8d0f 0x1992360c6d30d81 0xcfc28246658da6) (w 0x141e19f85068a0b 0x141a282c50d0a09 0x146c50a45078a1a 0x144e0bf85128da7)))) (q (q (q (w 0x149238cc51915e9 0x207c58e472993ba 0x11bc375472b82a2 0x1cbc283472d88f2) (w 0x1d2e1d08b5c8e83 0xe842bd47538e56 0x1d8e0dd82708ebb 0x54440f83a11639)) (q (w 0x1db6284857b0ed7 0xcc23b7c2af12c1 0xb6419a47718626 0x150c2a2891e8eeb) (w 0x2856105832893bb 0x16d2555c6df0665 0x1afa57ac3330cd6 0x269422c4b1d8cc6))) (q (q (w 0x26bc1e84b658c26 0x2d9e058804708b6 0x2da62f384430bd9 0x193a5b5cb4f07a1) (w 0x23242da4b6d8b36 0x4b405f866496df 0x2dce18e866696e3 0x2dd646489e90665)) (q (w 0x1cc25bbc5ff165d 0x5bc27f4b798cca 0x2df626a840516f7 0x18525bfc5ef15a9) (w 0x2e0e19a8b8191f6 0xfa45a7cb4f0799 0x97c5404b858096 0x2e1e1b684689503)))))))) (q (q (q (q (q (q (q (w 0xf2a5bbc49b16ed 0x2ec5b24b8986a2 0x2e2e2c2857a96cb 0x165a5c6cb8908c5) (w 0x2e462c18b8f841e 0x2c42334b938af6 0x26164c2864a972b 0x16c25cbc0bb08b1)) (q (w 0xb3c5b24b998b0a 0x2e6e375874296cb 0x11ec05c81451211 0x162c3758748828b) (w 0x1a5c39f854a8b17 0x2e761d184b48e93 0x20a25cfc059026d 0x2e8e4128ba18c62))) (q (q (w 0x17543084ba58ea6 0x2e9e4c088f9054e 0x247a5d4c0b1026d 0x193a48fc5890b0e) (w 0xe6425a4bab8b46 0x106c1cc84b0975b 0x2ec61d18b92975f 0x16da5d9c5511655)) (q (w 0x1e7a5dac3350cd6 0x4ec0b688c90eea 0x2ede4e983ca8eeb 0x11a23bac16f0ee9) (w 0x207c0cc4bb98026 0x2ef60e8854a9777 0x1c025dfc0c908c9 0xcc25e0c3310dbe)))) (q (q (q (w 0x154c2994bc382b6 0x2f1628483610b36 0x1cba5e3c0c908cd 0x16844804bc98e0e) (w 0x2f2e2848b449203 0x16845e6c5090af5 0x185414185fc979f 0xea41e542838c1e)) (q (w 0x69429543af875e 0xf2c01a866497a3 0x27c2114bd3879e 0x1c225eac45708b6) (w 0x116c04f842317a6 0x154c4804bd788ae 0xdc41a14bd9961a 0x2f5420d870502a2))) (q (q (w 0x209440a881d08ae 0x2f761b2890097b7 0x2ef63078bbd0c25 0x131e3738717098d) (w 0xe6a38bc58f0eb9 0x1d761e783cb006a 0x2bc606980cd15e1 0x12ca5c3c0d7170d)) (q (w 0x199c3a24bdf8856 0x2f642a9876c97c3 0xd94586476d9202 0x2f962578be3979a) (w 0xcc45f3c97509c5 0x2f2c1a3815097d3 0xe442314beb903e 0x2fb60a883611202))))) (q (q (q (q (w 0x1bda5f7c02903c9 0x2fc63ae8bd397a6 0x11c5f9c3990799 0x1f745fac139096a) (w 0x12ca5fbc0b10186 0x2fdc22c8bf98836 0x2fde38d89d31346 0x1caa5f1c5a117c5)) (q (w 0x1db45f183a106ca 0x18f4198476d8b42 0x83c1a2859697c7 0x14245e68583161a) (w 0x26943074bfb8b42 0x1384061863b08b2 0x204409c8bf70fba 0x14ec0dd8011002a))) (q (q (w 0x1cac1b289010a72 0x2fac20d8bfb0742 0x27ec40c88271052 0x208c1f285a10a12) (w 0x14e23b6cba30eda 0x16843274bf786ca 0x2ffe0dd8bf697fb 0xd9429c801114a1)) (q (w 0x14241d0872b1803 0x2f645fd4c038b42 0x2fac2578be5179a 0x1db65d1876d0b42) (w 0xc1a5ecc0c3147d 0x2c942714be58bc2 0x2fae2cc864e964b 0x9bc2f486d3060d)))) (q (q (q (w 0x1b4e41486331026 0x2d9e09a8b670265 0x4ec0b08aed15b9 0x1c7c5774aed96ce) (w 0x1f74061845b133a 0x1b4c408835515da 0x27ec3b688210976 0x135c25c83991032)) (q (w 0x2e8c0a88345068e 0x181a576c4d90966 0x15e42f38aef853a 0x9bc25a83070616) (w 0x301631d84e296cf 0xcbc09d8239011d 0x289c309863d0662 0x268c3af87130dbe))) (q (q (w 0xf741f3877f004a 0xf441e5872b008e 0x12d45b383990742 0x25e45d18429104e) (w 0x20a431988130e1e 0xd54576841b08ae 0x27ec40c876d1042 0x1f740688132980f)) (q (w 0x1e7a604c13b029a 0x5340ad87dd15fa 0x12ec27188291812 0x115c603899d0e3e) (w 0x20841aa8aed0836 0x27ec40c88270eda 0x27ee1b684668edb 0xc24576c28f04e5)))))) (q (q (q (q (q (w 0xd8c2334afd8616 0x30265ef8ba2980f 0x260c0944c0b8eda 0x8e45398aa6981b) (w 0xe440588af10b92 0xd8c2318469071a 0x2d1452a85790ada 0x1b4c0a88599068e)) (q (w 0x2432539c42b103e 0x125c578879f059e 0x1be41a8846308d2 0x2d142818a550732) (w 0x5445f683471042 0x209c40f86d31022 0x29cc41183e50856 0x302c57588131746))) (q (q (w 0xe8425a46d38eda 0x195420184fe8df3 0x29ce1aa84568edb 0x2d1a553c41b08ad) (w 0x2dd2575c7bf13d2 0x2bc63bf87bf02a6 0x2c6e5788aeb1635 0x251c5a3c9011041)) (q (w 0xf74205838f070a 0x7c42cb4b758ea6 0x1dd63ba8b1a97db 0x206c58dc65517d5) (w 0x12bc5e54c0b8da6 0x2baa607c81f17f6 0x18543cf87690dbe 0x251a608c46b0946)))) (q (q (q (w 0xf742058af10cd6 0x128c5a18c109827 0x208429e8c130a02 0x209c54484cd181e) (w 0x2d0e4118753068e 0x30461c8838f09f5 0x1d7c25989a3154d 0x128c3cf82d90c2a)) (q (w 0x274c5904aa788d6 0xf745ba874d096a 0xd5429e8aa709f6 0x209c6088bdd1042) (w 0x302c41187531032 0x206c4148631104a 0x11341834b218da6 0xafc51380ff04de))) (q (q (w 0x1f7402c808e889b 0x2af419781410472 0x2bc43cf802b089a 0x13ac3a9882915d6) (w 0x13344f487bf09de 0x160c5f6857a889b 0x140c5a284af15d7 0x113436a88dd160e)) (q (w 0x2c84607882106aa 0x209c40f8b430c9a 0xd1431988131032 0x18c44128753068e) (w 0x208c369881b1052 0xe4427c4b219816 0x1d4c4138bdd16ea 0xf7420589469687))))) (q (q (q (q (w 0xd5429e8aa709f2 0x1d4c40c8b431042 0x1b6c4fb8631104a 0x302c4118b210eea) (w 0x20a4369881b104e 0x300c58582a8928f 0x66c5b38811144e 0x209c5fd850917ee)) (q (w 0x16c2513c64d068e 0x1cb4553c3e10b0e 0x2d14397841b08ae 0x14f458385030a0e) (w 0x251c513882106aa 0x206440a881d103e 0x1d4c1a386331026 0x263c4148631104a))) (q (q (w 0x27dc36a88dd1346 0x208c59087750db6 0x209c369881b1816 0x2f6c2fb8912928f) (w 0x141c3978aa70e5a 0x20841aa853d160e 0x23e44fb8947181e 0x1b6436d89a311ba)) (q (w 0x205440e87750daa 0x1d4c1a38819104e 0x206c4148631104a 0x2c8460588230da6) (w 0x25ea513cc09128f 0x2b64231497b8caa 0x2b663a9848f070a 0x1cec40986df0899)))) (q (q (q (w 0xd842818b070c66 0x10ac4618b4506a2 0xd1c4148827103e 0x1d4c247897b1046) (w 0x1d4c2478ad90a02 0x206c4a38ba3144e 0x2c1a513c8290da6 0x118c281835106c2)) (q (w 0x209c40f842b168a 0x1dd436a88dd068e 0x123c5138c0b1046 0x251c4138ba30ea6) (w 0x2dba1b0c6d31036 0x9bc15a46d393ee 0x1344267834e8eeb 0x160c1e08b8e928f))) (q (q (w 0x34c4fd4a278af6 0x2c2e37889be95b3 0x2d0e1d48b218eba 0xf94392847306aa) (w 0x2e6c2a64b678872 0x4cc007813496df 0xaec146827496eb 0x3440dd8b8f857a)) (q (w 0x300e3288b6c97db 0x4e4233804716c1 0x108405f845c9813 0x303e2ad834e9817) (w 0x304624a848b069d 0x1382609c0d713f5 0xd3a60ac4bd08da 0x2faa60bc4a7093e))))))) (q (q (q (q (q (q (w 0x112c5374c198ca2 0x15443288b2f1837 0x111c1dd88d0983b 0xd1c2ad8a6e91a3) (w 0x12bc5c64c1f8ca2 0x76c5dd4b8d8732 0x308e18a83309843 0x16d41bf81cd16dd)) (q (w 0xc541994b6f8b62 0x156c2d88822984b 0x199437b4c278a76 0x30ae02589ec9853) (w 0x30b6174802901f9 0x18125d2c3471749 0x2042617c565031e 0xb8c174879f0176))) (q (q (w 0x274c3a688d89863 0x30ce1ee85cc91b3 0x30d628485a11655 0x10ac0a8838908c5) (w 0x155c3b58bfa986f 0x30e64ba84e68ed7 0xc1a61dc3bb069d 0x12540a84c3d84de)) (q (w 0x30fe5d183610856 0x1bd441183e50eb9 0x141c2bd872f0b32 0x25e449185250a06) (w 0x20841aa84570e1e 0x106c1d283a1179e 0x17440a88b0d0e56 0x206c29d83910deb)))) (q (q (q (w 0x30fc40c8ba308d6 0x310e23586fc9883 0x18fc3ae8ad71615 0x1c942708c150752) (w 0x26744bc89f70e3e 0x310c20d84570e1e 0x206c40a881d07ca 0x30d4410835508d6)) (q (w 0x30fc40c8ba31882 0x180413685e89617 0x310625d8bac987f 0xd845858c191045) (w 0x310e60a8bd69617 0x2eea585cb0b1051 0xd545a34c4585ce 0x11cc3734b4786a2))) (q (q (w 0x2d1c3ae8bdb0de6 0x311e2e88815103a 0x2d1c62384db17b5 0x107c5e94c478ba2) (w 0x268c5ed875d08ae 0x2c3c38d858713a6 0xf943fc881509c2 0x5740a6805697a7)) (q (w 0x25cc39784e50cee 0x2a9c39987550a0e 0xf3c01a8b210b0e 0xf9440a881d0e4a) (w 0xd545e9846d08e6 0x19de371850680af 0x295c3a68525154e 0x11b402b86fb13a6))))) (q (q (q (q (w 0x20841aa8bd308e6 0x205440e85ad0ed6 0x206429d88290ba2 0x31143154057986e) (w 0x15fc2ee879f03e2 0x2c3438b83a108ee 0x166439586f502a2 0x14ec328855d0ab6)) (q (w 0x310a0a8cc371032 0x274c4d1897316ce 0xd542d8874d0eaa 0xf9402b88210c7e) (w 0x20640a888230ed6 0x205440e853b186e 0x18cc40985d10ff2 0x10ac58040579052))) (q (q (w 0x107c614839a82a3 0x2f5c22b80350682 0x274c4d188cb079e 0x1b8e1f284e10e36) (w 0x2eec0f889ff0611 0x18b432682e705d2 0x10404346f58c4e 0x27a4015816b0ed7)) (q (w 0x8e417488c91776 0x12e42ee8a2693ff 0x18bc32684b5161b 0x17bc300864b13fe) (w 0x27dc3b985b50dea 0x16b441487210e3a 0x53409a87dc93ff 0x27fc2724b678276)))) (q (q (q (w 0xe942c38b670e56 0xf3c5908399008e 0x11cc1f2881d1196 0x1b8c23b879f08da) (w 0x20543fc85d1168e 0x18cc40981511032 0x2c2c40d80571052 0x1f724ffc3611746)) (q (w 0x139409d814d16ea 0xf944ff89790e42 0x7c459849ff9036 0x274c5dd83cb0b22) (w 0x13845a0871b1862 0x16446104b318b32 0x2f4e2cc85c50b9a 0x171c2ef82110609))) (q (q (w 0x2eec2c881f10afa 0x2cc423b879f05d2 0x18bc3008bd307ba 0x208c32885990c4e) (w 0x54440c8b4713fe 0x15c41486331026 0xd845d1881b1616 0x2b5c5fd882093ff)) (q (w 0x27dc4658b210732 0x16b440a881d12f2 0x1dd44084b3187ca 0x66c33382bf0582) (w 0x150429582470662 0x16c42da8b6f0a0e 0x1bac52b874d0e5e 0x137437d89d30dda)))))) (q (q (q (q (q (w 0x1c3c5ed8c4708e6 0x20741f28b310db6 0x174430487f9102a 0x18fc32186331026) (w 0x20645a384c1097a 0x20a44ff84bb17be 0xd8440d8b0b00ae 0x2eb41e54b319746)) (q (w 0x2dbe5ed870f12f2 0x2c82610c6df0661 0x2dbc23984dd1782 0x180415f8bd307ba) (w 0x208c32886270c5e 0x2f7c40c8b471662 0x12ec32184bd0982 0x2074414805713fe))) (q (q (w 0xd845d185d1102a 0x2eea02bcb0b1036 0x16042f381f1051a 0xf2c29283990a06) (w 0x2e6226ec9d311ba 0x1b5436d84dd13ee 0x194c31582bf157a 0x15c5d187530942)) (q (w 0x160226ec13b06c2 0xf2c29283990a06 0x2c524ffc9d311ba 0x5c45454b0b84de) (w 0x20a436a8af1157a 0x2bc2598c7bf0276 0x309c04587570dbe 0x16141098219008e)))) (q (q (q (w 0x2cc44e989ff079e 0x18745dd81f11616 0x14ec41484dd0c02 0xd542808561072a) (w 0x155c4108c371032 0x194c27c84cd0f7e 0x2e8c3a984a1071e 0x26a226ec05706c2)) (q (w 0x116c018810108e2 0x1a344d18ab3025a 0x2c2c545461d8172 0x187436a8abd057e) (w 0x5a40b887dd0f3e 0x13741f083e90efe 0x4ec26683550f7e 0x30dc28084f91032))) (q (q (w 0xe3c41086331026 0x1fe440a881d0aae 0x1d4c25083710ca6 0x20a41b080571746) (w 0x274c5c68a5489bb 0x140409d8abd0daa 0x230c26683850f7e 0x1d4c250865317be)) (q (w 0x98c14549a9857e 0x1a640d28665014e 0x141c292852b0a82 0x1bcc37b86e10d4a) (w 0x161c2c4875d1642 0x1b5c36c87730c96 0x13343df89e9157a 0x207428084f90276))))) (q (q (q (q (w 0xdc42e887f9102a 0x208415f86270bde 0xf3c01a88dd17fa 0x20645a389d30796) (w 0x1d4c250862f1352 0x20a41b080570ca6 0x4d201acba309ba 0x1dfc02587dd1496)) (q (w 0xe6402380350816 0x2d1c4e983cb079e 0x128431789a91032 0xd8402b86530ea6) (w 0xd65d184dd1052 0x4ec2668abd0f7d 0xafc329850109f2 0x69609d8ad0814f))) (q (q (w 0x102c57884cd09fa 0xafc01a86d5014e 0x1d4c25084dd0c5e 0x20a41b08ba30ca6) (w 0x4045bc403580ae 0x4b409485070062 0x11941a880b10a4a 0x29e2e8842b1186)) (q (w 0x29c40c8b470c39 0x23743b9864b0b5e 0x2af436a86d70d1a 0x1efc3ee879f13d2) (w 0x4ec266816902e2 0xfa428084f90efe 0x208401a83dd07c2 0x18bc2f782bf17fa)))) (q (q (q (w 0x205440e84dd0c4e 0x12841b886530ff2 0xd8402b8ba30ea6 0x18045e940359052) (w 0x100c2ad86270c5e 0x207c01a8823014f 0x1d4c2508ba50ca6 0xd61b080571746)) (q (w 0x13e427e840b0349 0x102c36986da834b 0x29a0d2c4f9034a 0x12845d28653103e) (w 0x18fc0d240a78ea6 0x18bc15f83dd1052 0x29c41184f9071e 0x1d4c25080350976))) (q (q (w 0xd845d180570ca6 0x15e361865e806b 0x58409a40a78a0e 0x98e51384b4834b) (w 0x12d2145c43f1231 0x280c22b4361873a 0x7d21cec3d306a2 0x24a423344dd841e)) (q (w 0x11dc5cb45af86d2 0x4ac0818b708c3b 0x1b4e1d182628d4b 0x16d2370c70b16cd) (w 0x251c25a470b952a 0xa2e223828a9253 0x4b24d4c35d07a5 0x242c27149e98162))))))))) (q (q (q (q (q (q (q (q (w 0x175e2eb82a69217 0x2b424ffc0c30259 0x1bf42ee862d057e 0x2344395838f07f6) (w 0x2e741ce8a270776 0x168c411881b103e 0x205c1d18bfb1042 0x295440c86e1006a)) (q (w 0x1c6c36f89a30746 0xd440b881b0e4e 0x1b84271439d9746 0x206c01a8817073a) (w 0x10ac2f2439d904e 0x292e1db8a608dfb 0x205c545c3a317f5 0x2d6a568cba3006a))) (q (q (w 0xd440b8af18856 0xd445ed4b319746 0x2c3c1ee83eb07a6 0x23e448986390bee) (w 0x14f438d871f1346 0x1dfa489c3a30b46 0xf741f783d700ba 0x168c1d1891309c2)) (q (w 0x208c2e88035102e 0x2b4459888191042 0xe745d1881b1052 0x20861728b0a873b) (w 0x1bac16082c70315 0x19042c485870662 0xc345f284b89227 0x2b4641485ef0c96)))) (q (q (q (w 0x16c4587c3dd1605 0x244c56886f50a76 0x1e7c37088211022 0x2064239846d08ee) (w 0x204c2d18af10746 0x1b7c4fb87730c66 0x207439387210e3a 0xd440b87f9102a)) (q (w 0x20a4413846b1046 0x1b8640d8ba3073a 0x206237ac5ff0bc9 0x2e8c01a881715e2) (w 0x1e7e1af83d88e3b 0x1fe62d1805d07f6 0x1fe41eb83f50e55 0x1fe61d185a300ba))) (q (q (w 0x1dfc1f7815d09c9 0x2e8c37088230ff2 0x1b8601a88171036 0xe7437084750e39) (w 0xfcc514439d9036 0x1c761fc8a648dc3 0x17923bfc39f1631 0x28432c47f98852)) (q (w 0x23cc393481d8cbe 0x244e0ed85cc9043 0x28a61a2834b0951 0x1caa532c3a31631) (w 0xd440b8a6507e6 0xd454e88168e57 0x205c1fc859d06be 0xe745d1872b006a))))) (q (q (q (q (w 0x1cae2158468873b 0x139a54eca9509cd 0x2e7440b4ad188ea 0xe761ce84bb006a) (w 0x2bc629983911249 0x16da58ccb4909cd 0x12345e34b31952a 0x2d261ae850a968f)) (q (w 0x11341a888df160d 0x2ec427983d30a06 0x2a2c4098b9d0746 0x194c41188270c66) (w 0x1d4c1a2864f0caa 0x2e941fb8ba1104a 0x207c01a8817073a 0x2d74535439d9052))) (q (q (w 0x10ac1ad8462889b 0x205c2d1839c86b7 0xf042e24035806a 0x18a42248604873b) (w 0xfbc3858a9288c7 0xe440ef85688e17 0x17e42fb891e9027 0x208e0698138903f)) (q (w 0x119a413c4c51081 0x1aa40f5482986d2 0x8d44084a8b8cbe 0x12e2583c2390486) (w 0x209c3e04b5d8732 0x209e1f3878102c2 0x20aa5b3c6311081 0x1e025b7c30d0612)))) (q (q (q (w 0x20842734b7182c2 0x2de602c81349043 0x5740a687810fbe 0x30945b74b8d8276) (w 0x79c1124b6f8666 0x2e662498466972f 0x2fd418f8aab0e01 0x4ec0b184f30f82)) (q (w 0x20ec52783e90266 0x1e0440886551082 0x19bc5cb8b6e9557 0x12ec25a4b6f8dbe) (w 0x2e8e62084e49743 0x2dbc3808727079a 0x210441981330276 0x2aac41983e70482))) (q (q (w 0x16441788110f02 0x11c007806700ca 0x2c262628b089557 0x2dbe18f84c51521) (w 0x20fa5d2c13b0265 0x2af43288bbb85b2 0x1c9c12186df1076 0xc7c26284e31522)) (q (w 0x5940b087a10f82 0x2f4e0f9830a978f 0x24aa5edc3d9105d 0x29a41b48467087e) (w 0x20fc2428bc697cb 0x204441d86511082 0x2aac3268235160e 0x8e40b287a10276)))))) (q (q (q (q (q (w 0x151c2a4891e960f 0x1c2c32088408a8f 0x1c9c36f824d0666 0x11dc09a813b1526) (w 0x34c41880c50f42 0x108a385caab0272 0x17c4054867f0e06 0x184c14484370132)) (q (w 0x268c47c80e308b2 0x1c9c38d871f0d06 0x2f6a054c47709ce 0xb6405483dd07ce) (w 0x20ec3288841107e 0x1bc0bc810d0e16 0x4d409d80b10c9a 0x1e840698831002e))) (q (q (w 0x13645558139018a 0xc7c16c83368153 0x1c9c420883f0dbe 0x209c41d84e30ca2) (w 0xf741ec882f07ca 0x11dc00b813b0c9a 0x20c458380c50f42 0x1f0409c801501a6)) (q (w 0x4d4054878102c2 0xc7c19942899556 0x1f0400a8b07086f 0x1b7c054878102c2) (w 0x11dc14484e70e4e 0x4d409d80c50f42 0x2aac09c80d31062 0x17e42a340a99082)))) (q (q (q (w 0x184c30a85b50bee 0x1b6436d88f913ee 0x934417833707d2 0x1f0418f847b05b2) (w 0x20fc41d878107b2 0x5a427b81631082 0x2a441986530caa 0x31400b88310f42)) (q (w 0x20d43fd882d01a6 0x4d409d81390c9a 0x12ec25940a99556 0xcde1d183d68513) (w 0x2fa227bc6331055 0x8922a3c48505b2 0x424332467f8d62 0xc64198470b820e))) (q (q (w 0x8fc32f482785a6 0x134c1a74aab8476 0x2f1e27c8b0789aa 0x2f6e11d823f0315) (w 0x2fd6184828f0615 0x2fee224843f0bc9 0x2b0a612c05b0469 0x7cc1844c27824e)) (q (w 0x30c628585829853 0x244261bc50917f5 0x6411b4c439372 0x296e2238a5a988b) (w 0x23925acc65116b1 0x58c09a48e58172 0x312646f8526988f 0x6624eac9d50799))))) (q (q (q (q (w 0xffc27f4c4b906e 0x90c29e8b82989b 0x185448e85289707 0x1c8e29e8722923b) (w 0x2e465e685091721 0x30dc5958391069d 0x179a5e6c5090b42 0x8c261bc26d0c02)) (q (w 0xeac2d84c4f835a 0x1ce44be83e10796 0x2252628c8dd0e9a 0x18cc318884904de) (w 0x26ec24c87aa98a7 0x1741ec4c558592 0x306c3134c5786d2 0x29bc6178a769837))) (q (q (w 0x30be1fc83d294df 0x23ba62cc01508cd 0x14cc29c853b0336 0x63412889f098b7) (w 0x1ae635c822693e3 0xcd262ec28f0651 0x110461d4997932e 0x9c261dc4b9096a)) (q (w 0x317e2f685e50526 0x17b24b2c96507b1 0xa4c2f64c618856 0x285a631c42b0bca) (w 0x9c42f64c6583f6 0xaea631c42b18c6 0xc1c4234c67836e 0x265a634c30d062a)))) (q (q (q (w 0x34c09b49978592 0xc4c0a9833298d7 0x315662a883298db 0xda4534843f08cd) (w 0x224c200878a98df 0x2802638c2430482 0x13742bd4a018b4e 0xe4429b44dd8b06)) (q (w 0xf5c1c28c3a98e7 0xe8c2c14c7587b6 0x15fc2de864e98ef 0x31e6354865e8b7b) (w 0x2d8a63dc243132d 0x25945664b638486 0x88a4b2c36714b2 0xe242334a598d62))) (q (q (w 0x263c1524acd8722 0x15943164c7d8daa 0x12d41e0858098ff 0x85c2cb4c818742) (w 0x4400985389907 0x321e1218a1e990b 0x119a644c30d143d 0xf7403c4c8b88d6)) (q (w 0x323e00b8538991b 0x12e421684410969 0x324e06881389923 0xaea51dc1e71475) (w 0x68c4484c9581a2 0x32660338a00992f 0x167464dc55b0b89 0x15ae2b5864e993b))))))) (q (q (q (q (q (q (w 0xee62be83b90b05 0x327e42886331175 0x2d42650c63310f9 0x18cc3cb4b5187d2) (w 0x13402a877c9947 0x1f940248786994b 0x2ab425a4ca7994a 0x32a60238ca7155b)) (q (w 0x22643e5831f190d 0x32ae1aa83ce990f 0x1c9c33782430449 0x24409d8c8709c6) (w 0x12ec26584d10786 0x77c654846b096a 0xe441a7856503c6 0x1e1a656c51717f6))) (q (q (w 0x32be2db83ef07ca 0x124406c836f0035 0xfa42db4cb1894a 0x32c4437878b1967) (w 0x894482874d195e 0x14ec656806d1192 0x77c01a8ca91676 0xe441a7856503c6)) (q (w 0x221a036c51717f6 0xaac0618cad94aa 0x68c11486b31302 0x1b441d87f1115e) (w 0x179c12f80351952 0x78c28b8bfb069e 0x1b61c8856503be 0x295c29483551959)))) (q (q (q (w 0x11c5564ca98d66 0x32a41118229149a 0x21dc41d88af0346 0x12d426584aa955b) (w 0xe441a780d3018a 0x13446434ca98a2e 0x1d3465784b50996 0x2ab44648225120a)) (q (w 0x78c28b834f0a76 0x11c1c8856503be 0x4cc09d813900b2 0x1b401a8bfb1952) (w 0x7cc1d0864f0b46 0x145c5fd834f03ce 0xe442b2818f04e2 0x325c419406d8bce))) (q (q (w 0x27564ea84e6955b 0x32041a74c8787ca 0x325e28b8bfb0722 0x90c654c0c312d5) (w 0x22643e5887f063e 0x32b644987e91066 0x1162658c35511c9 0x2d8c3d44cb58186)) (q (w 0x90c0d18996996f 0x1b60368c969973 0xd5405d89ab0555 0x21cc3d788830346) (w 0x29aa4d5c837113a 0x1d4c4d58c978e96 0x2eac252864f0b4a 0x179c235825f0942))))) (q (q (q (q (w 0x160265dc5e50856 0xba40cc859303e2 0xd141a683a10956 0x12ec3714cbd851a) (w 0x168c43984b506aa 0x218440285190af6 0x30c0a68668900b 0x1fb41aa83e500aa)) (q (w 0x4cc43985a5006a 0x223c40283a30c9e 0x20dc450889d1106 0x12ac1a780f101d6) (w 0x19a64b08cbd08d6 0xa9c194804d16e1 0x4d4175818d006a 0x11c00d80b101b2))) (q (q (w 0x1c3c366897907a2 0x11ac1aa84570e26 0x4d43f340d9857e 0x139c02380550276) (w 0x1b2c4bc8973079a 0x68c1f282a50d92 0x20c440c888710fe 0x36615f846b01b2)) (q (w 0x201605d8adf0c39 0x221444888390f62 0xa944cc861c90c3 0x20bc43687a70346) (w 0x218406c886f102e 0x16942bb81bd0612 0x97c1cc83a30c9e 0xa344b082bf0836)))) (q (q (q (w 0x21bc40287a681b3 0x2016417886d1756 0x2c8240bca450069 0xf943718c150982) (w 0x20d441d88331082 0x1c6c40b87fb105a 0x1c3c4d186cd12f2 0x11ac1aa84570e26)) (q (w 0x25cc5d084e08dc7 0x21fc40b83e50d96 0x20143718831110e 0x2bac2d285a310c2) (w 0xe1c253839301b2 0x32ec65e866906e2 0x106c12f85d10856 0x258415f8bfb08d6))) (q (q (w 0x179c2f2806d0c52 0x1f9408287c680db 0x18cc44c40d9908a 0x138a402c8490dc7) (w 0xe8461d4861898a 0xe34334841113e6 0xed61da84b48823 0x129427487531356)) (q (w 0x97c2e8842b0822 0x2fec23585e70bca 0x193c2d28bab071a 0x27b2036cbfd00da) (w 0x30640364411816e 0x16642c8857c80db 0x4ec048894889d3 0x1d4e0618aba8cd3)))))) (q (q (q (q (q (w 0x19a63348a4d13d9 0x7c42c1856b0af9 0x18ac146819912c2 0x1b43138517154a) (w 0x854184456b8bce 0xf9446c49ab83e2 0x1fbc3f287e90e4a 0x329c33487e70fe2)) (q (w 0x19a6058800f0116 0x1fbc3f28bc10e49 0x20ba46cc7e70fe2 0x2916380872517b2) (w 0x21d256fc3e50799 0x1c0456f886d148a 0xd541e84a459842 0x221c5b8c877115e))) (q (q (w 0x23646108701148a 0x3dc023813b195a 0x1d5a334c6690036 0x32bc43e87c715f2) (w 0x23665b888c915be 0x23644438adf10d9 0x2f041e848d99782 0x2244437887f06aa)) (q (w 0x11c02c813b11b2 0x19a4062801b01ee 0xc9410880350522 0xc2427c82eb061a) (w 0xafc12f8399095e 0xa340cc81f10a76 0x6f60de89610a2e 0x6f42c082170611)))) (q (q (q (w 0xe541c786fd1356 0x168453b83470712 0x13a42b585a50b46 0xa3428b819903e2) (w 0x18ac552862712c2 0x1b62f385e500da 0xee42be8c830611 0x15ae036864d037b)) (q (w 0x6622c0c6630d59 0x21340cc4669914a 0x314032813691b3 0x29160f683089357) (w 0x662552c7ed0332 0x2da44ab4af98fda 0x167c11849578bce 0x2efc078813696e3))) (q (q (w 0x242e485861281e3 0x2efe185820b060d 0x75c14682ad05d9 0x2f6628485389783) (w 0xc12610c5090a69 0x75c1184c83852a 0x5945cf4cad83b6 0x32ee0f78236995f)) (q (w 0xc224f8c59f13e1 0x14da65ec1ed1482 0xa346414cbf8b42 0xf9c1f788769907) (w 0x330e0b381369983 0x1e62078c0c701e1 0x1732662c7d7090a 0x19409c4cc78806))))) (q (q (q (q (w 0xf42665c0d31993 0x4c09c4ccd93a6 0xd544174ccf81a6 0x334e1aa883899a3) (w 0x21c04783bf0089 0x33560eb8234877f 0x2d02498c5a51261 0x6ac6124b4188ee)) (q (w 0x335e0f68af9184b 0x335e66b805b0465 0x94c0d5805b045d 0x336e63e832e99b3) (w 0x3376202840b069d 0x337e00780150469 0x1f82670c20f15f1 0x2a92671c63303e2))) (q (q (w 0x2a9610b818d0326 0x18a431583911675 0xd1c59d862e99cb 0x112667286050892) (w 0x105a1c0c3810041 0x139220ac415068a 0x1fb4538441787ca 0x33a629e85b299cf)) (q (w 0x26bc1e54ceb8486 0x2da41a74ced88ae 0x1fcc3f0871704da 0x1fdc3f686310c66) (w 0x33c620184f899df 0xd3a679c66f0e25 0x8e44794cf5881a 0x7841c8856891e7)))) (q (q (q (w 0x18cc3f046258c4a 0xe441c3890099ef 0x33ee2ac853499f3 0x1fb41d08a9b069d) (w 0x89a67ec3650a12 0x180c38c4cff92fe 0x1c661a584290bca 0x1bcc23784790dcd)) (q (w 0x274c4d1875d08ae 0x1df41f485b10e9a 0x2d140ef841b0116 0xf141de87f10ad2) (w 0x1c641a783a50e2e 0x2cac29d8c85001a 0x1fac3f187ed0fce 0x1fd41b587e506a2))) (q (q (w 0x160c5e7820f0b0a 0x295428485a119fa 0x18cc3fb43bd99fa 0x11ec5b245b18fc2) (w 0xef61b283bc8e33 0xee45e7855919c1 0xd941a78b331656 0x17fc28485a10fda)) (q (w 0x33da599c3bd0c02 0xaea5b2c509186e 0x179c1388bfd0c42 0x2f3e2d085091656) (w 0x2f3c13781f10ad5 0x15642a88b6515f2 0x179c00c80171656 0x14242d087f71666)))))))) (q (q (q (q (q (q (q (w 0x19440de43bd877a 0x2cce0dc81f48ad7 0x9b45994b65986e 0x2aac1114b338bce) (w 0xa9404e82670d76 0x1da433786cd0552 0x1fac3ed82cb0c22 0x17443ee81f505ea)) (q (w 0x79c0cd89010a76 0x1f7c3fa85ef04ee 0xa4c14c8015056e 0x14e40c98b651666) (w 0x1aee28485a1077a 0x1aec10e86331281 0x338c57c46bb8fee 0x168429c81d90d76))) (q (q (w 0x1aee1de89010a12 0x1fda3b1c7630a71 0x2a9413846bb8d76 0x1d8a4a0c193036e) (w 0x1d8e2d08509077a 0x7ac16282cd18f1 0x88c11382a50066 0x16cc3ab866f0d9a)) (q (w 0x3214045877d048a 0x1d8c17a826f0fbe 0x179c12f89410fba 0xd1c1c783950c0e) (w 0x1fac3ed87f50ad2 0x14e40ec819b0a76 0x1fc42c283bd1202 0x86410981f70326)))) (q (q (q (w 0x1aec2be83b90b2e 0x1fe2162c5a10a12 0x24042ab834f0bfe 0x168435d83b9077a) (w 0xb1616287ed0a12 0x154c2748cef15f1 0x240429c81d9058a 0x168428486bb077a)) (q (w 0xffc03183d6858b 0x215423d87a2859b 0x20fc23d87a0877b 0x11d423d87aa8d77) (w 0x1edc23b88968ec7 0x12143d447638ec6 0x1f763b1888b10fe 0x1fe63d3847710d9))) (q (q (w 0x25063da84771129 0x25ea552c5a50c9d 0x1fca599c345158a 0x76411a4b65858a) (w 0x16a432741d983be 0x138431f85b4979f 0x33864e9871b0e9a 0x1bda671c63f09c1)) (q (w 0xec1cd81eb0d5e 0x1c9c33782250c66 0x16d42c3858919c6 0x1abc0c481ea99c7) (w 0xe6c37986f70dce 0x3054270803b0982 0x19bc4b982250c66 0xd4c67187570eaa))))) (q (q (q (q (w 0x33841e683cf0676 0x5743f4418987ca 0x20ba373c9490efa 0x259a3aac83b07ca) (w 0x2ac07f4949899a 0x305602a882e92cf 0x261a670c3e509cd 0x259a189c31302ae)) (q (w 0x296a4c3cc1705ce 0x145c59d4ce3891e 0x1c5e2cc87169677 0x2d624e6c5a51399) (w 0x7141c04b598b36 0xb362d582cc838b 0x313a1c0c3f91939 0x3146574c4f8b52))) (q (q (w 0x307e1a48c1e993b 0x33c25a2c6cf1689 0x27cc6724caf8caa 0x2dbe0ab8b6e99cb) (w 0x261a663c655198d 0x144448f4987832e 0x1b4e2d186d2923f 0x16f240fc511103d)) (q (w 0x143c4ee45bd8b32 0x1c762ce871c93bb 0x2ec21c0c6510701 0x169c4b24bb18b46) (w 0x2e462d08b9092cb 0x151a4f8c19513e1 0x1341e7454782b6 0x1f62677c35507ce)))) (q (q (q (w 0x179a0a1c8990286 0x2ee2303cb690c0e 0x16a44f04b69801e 0x33c612b8cc693c3) (w 0x31d2166c3a30599 0xf9c3cb4c758746 0xf9c3e34cf790fa 0xd542944cfd8ef6)) (q (w 0x145c28c85c69a03 0x21f41aa88b48b8f 0x14d45fb85689a07 0x22d429e88c09a0b) (w 0x342606381329a0f 0x1532685c1f50af9 0x6d464a4be197c2 0x1e2c1f4886e9a1b))) (q (q (w 0x344602f89509a1f 0xee62be83b90b2d 0x2232689c8a90331 0x2dc268ac8890be2) (w 0xf140224d1783de 0x34661378956878b 0x1222573c59b15cd 0x14540cc4d1b89aa)) (q (w 0x347e13481989a3b 0x21e2221c4430c09 0x1b42690c79307d2 0x1aec418469b8d36) (w 0x1b462258a6e8d77 0x1992537c53d0c21 0x452691c1030202 0x117201ec039007a)))))) (q (q (q (q (q (w 0x34961aa81158e22 0xc2c18483251a3d 0x34a602d82369a4f 0xc12536ca6d0afd) (w 0x5c15d4d2b84de 0x6bc68f82b69a5b 0xe1c5304d2f802a 0x32ca530c46508d2)) (q (w 0xd5422e4d318a76 0x4400782ba9a67 0x9bc13486049a6b 0xee4109857c8c0b) (w 0x34e60db82b49a6f 0x347a69dc41b0511 0x34f615b82bb0362 0x1f9269fc53d0a4d))) (q (q (w 0xd545eb4d4186aa 0x350e3188b6497af 0xb3c23d80bb11dd 0x320c6568d1c91df) (w 0xb7c1718d1c9a8b 0x78400b8d3c9a8f 0x35260d885350a72 0xcba6a5c31f13a1)) (q (w 0x21cc0cc4d4d9206 0x21d40d1882e9a9f 0x354e47382269aa3 0x153a473c8e70a4d) (w 0x166c5954b9b9736 0x355e02688789aab 0x356606180b70f51 0x211a39bc1a30e6d)))) (q (q (q (w 0x356e3d187e10172 0x35643d080b91061 0x357644781989ab3 0x26c26afc89d0331) (w 0x25fc1e64d618346 0x68c459497f844a 0x166c29a4d63907e 0x2ac453084b29acb)) (q (w 0xe444614d678856 0xe344614d698712 0x292c0a84d6b870a 0x10ac2598a551ad2) (w 0x105c02a89169adb 0x35c612083329adf 0xd546b9c05507a1 0x35de06182a89aeb))) (q (q (w 0x35725ffc64d17fd 0x8cc11b8cbd03aa 0xc2c184828f0c9a 0x26ec0d18cda9af3) (w 0x31241974d7b9066 0x68c52c832e9893 0x17bc5404d7d8486 0x295c30889550a4e)) (q (w 0x2552540c8f91302 0x1d446594d7f84be 0x346430d8ad48ea3 0x90c0a389ec9a33) (w 0x23926c0c6511126 0xd546c087dd028e 0x28cc40d886f00aa 0x21fc3f487ab1262))))) (q (q (q (q (w 0x32c0078015002e 0x193405880d701a2 0x18c444a8b0b057e 0x360637188491132) (w 0x3572695c1f11a55 0xaf40d78a11177e 0x22546298b0b1b02 0x1b8c42488990c62)) (q (w 0x206c1868d7c98a7 0xc2c5e9830703ce 0x1b8c42486511126 0x35f615f8c531066) (w 0x1e2c120804d1a99 0x1724370840d10de 0x76c0f08441128e 0x12d425c81a30cae))) (q (q (w 0x206c1868d5d0652 0xc1c50885790ade 0x1934447830b17a6 0x314c5df82bf1066) (w 0x22544ab86e31092 0xca66be88990c62 0x2efe02a8c7510dd 0x11c3c58c9d0fd2)) (q (w 0x1ad411182290482 0x206c0d182a50d92 0x193444781e703e6 0x314c41986e31092) (w 0x35f6194825f057e 0xe8c02e8c7107ad 0x31c6120878b0c9a 0x35d4295839915ed)))) (q (q (q (w 0x1fa4638886f06aa 0x1b2464e89791246 0x68c12082a50f16 0x32b4186881b1af6) (w 0xbbc1768d7d0612 0xafc62988330c9a 0x2124194826d04be 0x226431888950dc6)) (q (w 0x3cc1a8801a95ef 0x140c177852b019a 0x1d7c30985ef0bca 0x68c364898f1246) (w 0x11ac498881b102e 0x10ac0a88b6914be 0x212444b8af710fe 0x226431888950dc6))) (q (q (w 0x97c15f8c531066 0x79c11140f38652 0x1b2418686b50612 0x68c12182a519b6) (w 0x3514108823085df 0xc240de8011102f 0xbbc40d81f31af2 0x97c07986511126)) (q (w 0x212432682bf0652 0x3ce62988330dc6 0x1fa437382391951 0x16c032830d0462) (w 0x35e418480470022 0x297c49842ef8c9a 0x21fc194c42b16d2 0x1722177c1f305de))))))) (q (q (q (q (q (q (w 0x51c4f6856d0472 0x1fa45a2865700aa 0x111c608886f0f56 0x2c406680d311a2) (w 0x35b42598ab10746 0x54462a8a551ace 0x206c326888f0856 0xaa257bc83305de)) (q (w 0x1b3411389ff065a 0x35d4380866f0d2a 0x32a60d180c300aa 0x1944388876308b5) (w 0x31ec15488930d96 0x2c406287ab0592 0x1c0412089ac8ec7 0x11c02c83d10f16))) (q (q (w 0x2dd409d87630272 0x21bc1aa8ca90fd2 0x68c25c83990746 0x21fc41982ef1036) (w 0x18c444a8c5315ee 0x26b637188491132 0x2efa63dc2430665 0x2efe326888f008e)) (q (w 0x31c44ce8d3310dd 0x68c09689b10d1e 0x2efc06189ad0836 0xbbc40d8af710fe) (w 0x18c444a8c531066 0x32a644c86e31092 0x35dc4378d250d95 0x106c0d1832d18e2)))) (q (q (q (w 0x30c177881b135a 0x314c57b887f1066 0x212444c8631112a 0x28ca196cca90dc6) (w 0xd5407e886f001e 0x116422e846b06a2 0xcb411386b3133a 0x51c37387ab0046)) (q (w 0x30c5df8ca90276 0x68c079864d0fd2 0x2bdc43f89ad0836 0x225441982ef1036) (w 0x212444c8c530c62 0x11c6a540f38dc6 0x3140af81390f96 0x265a196cb750276))) (q (q (w 0x4ec19687ab0176 0x1d8c09c432d96ea 0x1e2c437805906aa 0x4ec196824118e2) (w 0x2bdc43f80f316ea 0x2124177881b0346 0x226431888950dc6 0x1722079cc531066)) (q (w 0x51c19842ef8802 0x16fc69b432d8592 0xaea2dfc64d0afa 0x15443746e39a5e) (w 0x26b602a89b08ec7 0x2bde44c86311129 0x27b25dfc6351129 0x1d6a629c2410092))))) (q (q (q (q (w 0x145c313475b8d82 0x51c3f74c718a36 0x9bc2f44ca98f62 0xb2451e8b629a4b) (w 0x25b60b3896c947b 0x8d219bc5a3066d 0x33ac4434d4b8356 0x1243f34d798caa)) (q (w 0x35f64ab8b149af7 0x9bc6c0c633108d 0x140c3268b8a9b07 0x186c58a4b8b8732) (w 0x22342818d830bce 0x2c560f385828c37 0x360e1cc85030c9a 0xf94436877f1761))) (q (q (w 0x24143a685b507ba 0x186c41881a30446 0x21fc2818b8b1b06 0x194444382430ca6) (w 0x21b459a8bb08c37 0x360e44383dd07ca 0x15ec6c2c3a310d9 0x16d428f85851196)) (q (w 0x25f43a68d830b6e 0x90c11186b7120a 0x194c328887f110e 0x20c40d185030c9a) (w 0x1da436689549b0f 0x181c3088d8984be 0x1cc433382770bf2 0x362e28185d10a0e)))) (q (q (q (w 0x362c6c6c6311111 0x223444588031102 0xc644c288269b17 0x18c428387310cce) (w 0xf745a583ca930b 0x2e2c17785c910da 0x1f9c0a689850b0a 0x1934401888116ea)) (q (w 0x2d2e446865510fe 0x26fc36186310a0d 0x363e23e85430982 0x1b5443683dd176d) (w 0x2e2c55e82ef0b92 0x5ac4c287c90b0a 0x1f746c78b4b0276 0x200c440885b0c16))) (q (q (w 0x195443f864d1116 0xbbe28f853b111a 0x17e43038d890c25 0x141c398866704ee) (w 0x362c17786311112 0x220441889b30346 0x223444585031006 0x147e1378d7c85df)) (q (w 0x18c43198889108e 0x1e24177860b911a 0x140c11f823b0482 0x17e405342ef8472) (w 0x30a442340a78be2 0x22344c2c30d062a 0x8c400882329697 0x211c5dbc1f31717)))))) (q (q (q (q (w 0x35f6446864d0c66 0x8e41778d899032 0x12f437542ef910e 0x363e16c8bc29b17) (w 0x35f42df81f31b01 0xaa22dfc88d0a06 0x1b54133898f013a 0x31a26bec32f19b6)) (q (w 0x18443b486cd1afe 0x1cc43608d7d0c7a 0x18cc30585071062 0x67c2a282d70c62) (w 0x22344458503030a 0x6162df881905de 0x35f412f82770c0d 0xc645b94cdb99b6))) (q (q (w 0x68c3608cdb16e7 0x141c41889b30e62 0x18c4319860b1112 0x223428188031102) (w 0x6142df881905de 0xdec2c38676830b 0x16dc2d985f10bee 0x1b6c47c89f70c22)) (q (w 0xcba177c32f0db2 0x4d22fbc61511f6 0x1f9c3c4867780be 0x23ee09d814d02ba) (w 0x26cc177c2ef0bed 0x140c440885b0c16 0x61429e888d1116 0x23fc30845f79116)))) (q (q (q (w 0x35fe31e864111ff 0x222c0c2853d111a 0x182c4d945f78bee 0x36222fbc5030bee) (w 0x17dc305c2390486 0x7cc0de4185830a 0x2b5468a45f78c9a 0x2dd43f34d918bde)) (q (w 0x365609d814d1b27 0x18cc4464d97866a 0x366e01981ea9b33 0x148411385890446) (w 0x1abc6c185b70b6a 0x36342e885070e62 0x366442385f71032 0x1b5436d890513ee))) (q (q (w 0x194c43f85030c9a 0x6143288887111a 0x36766c6888c8a43 0x79c33381f70771) (w 0x20c46c382c1058e 0x186c28387311616 0x200c4408d9d0ba2 0x20646cb82bf0c9a)) (q (w 0x14846cc88470bee 0x614328865310fe 0x17dc6c045218a06 0x148412188190c37) (w 0x22342818651110e 0x185830a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(22,954875282531164297),(26,1425454),(30,703177750375228977241928114187),(43,13097638680886774136866),(54,9445854496203233575094),(83,309521584144376938896866738210),(84,141299459285046),(108,7600896314770914394139),(120,64987511270063823201181838),(121,141302277398624),(138,1932092074401251350),(161,1008892086759727135),(162,36573216146123571549315086),(168,16309223639),(194,1157542758891413590),(196,2535581004225035443403865492676622),(197,14905419600110310195234),(210,87421711687822),(211,1324114369164148775),(222,1080994767620759722),(226,1188999232510689289),(227,7302553858654636807934968194465862),(236,1071984816164249742),(245,1342104577746755594),(259,18112759891526742782501742838389424141),(305,131957369094346),(307,11289920815357093109778),(321,931043344219167655751412547668),(324,1720413),(325,14564368591),(328,116560246309013),(354,133606166216734),(358,123708951093393),(365,2434136757675242939008448914014232),(375,20771641885507237005843912812961136688),(376,1441182670238515217),(393,3579082725449796026397),(404,133605092712623),(406,1441184869798633497),(411,13960339598),(417,14794739153262386675778),(427,1468220762757857351),(428,1468229559387750471),(429,1094493471136932041),(432,14765646029),(448,1121528814205788361),(461,181424519471114),(462,77380144857964064680837325),(471,1504253408134668358),(474,1026941675883888849),(476,1080994767620636842),(478,9150422813659485626426),(479,53199082463666751791022216),(482,130303671894157),(507,1026944424327389391),(513,1085492869623087313),(520,16926990832643292876972046),(522,1080987069898670224),(523,12987016787981905813536),(524,1080987070167130256),(529,1522279351851835410),(539,1441220603456782365),(545,134706416476340),(548,5192913425823259307701112717869223),(550,1121521666642092234),(551,73752592536779443454320793),(561,77380440023883642274513076),(580,1026944424662982860),(582,1026940026482163865),(598,77380403053824404779958424),(611,307039356319737415769300418588),(622,1071980969685631150),(628,132506319167658),(635,102266796220470),(642,23757373539),(643,23757471843),(645,16242229475),(649,4316799350066922192914),(655,1117026313418793143),(664,133056142303399),(675,544988887400284185),(677,13282160193960348811304),(678,13282196222757367775272),(679,13282196226605859799080),(689,1117024664621465768),(690,1080992019110232232),(691,1117020816129196200),(692,1117024664621220008),(693,9482747981050976624810),(704,1346612574749343754),(709,277331515718236839119298248748),(710,307042076661085965716877230124),(715,131957301805228),(727,1071975473000087759),(728,12483543070),(734,132505178554538),(735,1157542763723251798),(739,1153054011731779760),(747,93696068076206599713513494),(763,1157557060797685935),(766,13724936101522781667380),(770,1103498469489172659),(771,1117026313418735794),(773,1157542759562395697),(781,77682339365326480334626902),(782,12618009843415447429145),(786,131957033476281),(795,213863334035514),(812,1751936541212688394),(813,1071971074416238734),(814,1769950939722170378),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,1823994135250616330),(818,1842008533760098314),(819,15089887040847405711394),(820,1089970077414260850),(821,3023169),(822,1932097572630560800),(823,3547439),(825,3318025),(826,3350793),(827,96218006151313),(828,3481873),(829,3514641),(830,3547409),(831,1445681871819456526),(832,3449113),(833,3547417),(835,3350811),(836,3416349),(837,3547421),(838,3383583),(841,3514655),(842,3547423),(843,14499591230488700059682),(844,14647165183078376472610),(845,11695686131284848214050),(846,14499591248083033849922),(847,224308694499386),(848,133606032556210),(849,3186983),(850,8296213655892576140887563882962958),(852,3186987),(855,3350827),(856,2629935),(858,3481903),(860,34155991687194967395319822),(861,9150548930945954291766),(864,3350835),(865,3187043),(866,2892087),(867,2548015),(870,3547447),(871,16309330130),(872,42540346791772385316253517214220222664),(873,16107978959),(879,3547457),(880,1085492868750647503),(881,8412557571909225906326),(882,3252585),(883,123155906691105),(884,3285347),(885,14942313105852063088706),(886,15052993570294320398402),(888,3187019),(890,1121529913046376658),(892,1802445),(894,134156727894231),(895,11437373169657520209951),(897,3187027),(899,3318099),(901,15089733922307694649371),(902,1589788262728417294),(904,3514711),(906,3318105),(907,16175087821),(908,4464634531228745654297),(910,1085485721589465289),(913,309521583996816496009782427728),(914,100949475365906288218857546),(916,1544791853705740358),(917,133605092802710),(918,122408203798455938494070850),(921,34156139369264188121284678),(922,14430150866),(923,31435871654542306642878486),(928,27112915043),(932,2271889873848535090615370251567138),(933,1843405),(936,34155991682695765881520145),(937,26296202859679909463449614),(938,8855364996965891448886),(941,3055923),(942,12323911273100780077126),(944,1896081971361808440),(945,8265069139324829949967),(949,53199119357155448965939336),(950,8892357587952868163744),(951,102266997989527),(952,1441184320109936669),(953,3416445),(954,1094477526137757862),(955,129757540376778),(959,13960339661),(975,1071971074416648334),(1006,1117015867252736089),(1020,7896134288640320413774),(1026,15033909344),(1033,1117024664621359281),(1035,589328072213815675766747512998),(1038,2028404384168270133657085577224202),(1039,2535600817311215543840439949131810),(1040,3579064711051085217824),(1041,14429708430),(1043,1441220608355901472),(1044,118761685901462),(1072,12987070831177165439005),(1121,133605160050886),(1122,1639378441399271468),(1123,1639378441399312428),(1124,95667176218673),(1125,12322934001327489499206),(1126,196819561537603),(1127,196819561537571),(1128,125359158403281),(1129,1071970524325290126),(1130,1157538917245329550),(1131,1116971880479072305),(1132,837768498281513018),(1133,11142049619144025038865),(1134,3383655),(1135,2941249),(1136,2629919),(1137,1445673074652561430),(1138,26599578080260235488075790),(1139,1364647868610920486),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,69518842983037269615321177),(1143,4464580488031405129753),(1144,9150666047626010296409),(1145,238056146141216),(1146,2941215),(1147,157783677075488),(1148,3449209),(1149,963866534034980897),(1150,4464634540572849602592),(1151,36574286196933771651383344),(1152,133606233923782),(1153,1445681871819423758),(1154,3383599),(1155,3088671),(1156,26599578134303431016497166),(1157,36574286124867380446691360),(1158,299615645461932312132019552281),(1159,36574286124865180886564896),(1160,1585320401054597151),(1161,77380144857964063808233641),(1162,13577312604388260962352),(1163,1589788262728384526),(1164,14765670607),(1165,3579060207452397428761),(1166,36573843430029008950460454),(1167,2535581007851665260734022372622370),(1168,4464634531776756580384),(1169,3481959),(1170,614090803816416130059610947782),(1171,133605428486346),(1172,125357883195549),(1173,71939498959765728715653262),(1174,3023183),(1175,1026937277300465809),(1176,102816082608270),(1177,307042076661049923723839471650),(1178,11142297321521979711530),(1179,1094477526137757846),(1180,34156139261147557071765518),(1181,1441214006924009504),(1182,2482463),(1183,1080949679992578107),(1184,8929233021562488823895),(1185,1026938926232289433),(1186,9482666894264565645481),(1187,125359158263965),(1188,1153046864033218717),(1189,124523824041332732282142752),(1190,1157552663086809263),(1191,9482639877615610110094),(1192,1013397337400287374),(1193,118209782210702),(1194,1396182408629731366),(1195,1117026313418776754),(1196,118211527385238),(1197,1364608281359892494),(1198,12550815805),(1199,10551974489564368805902),(1200,102266998014131),(1201,111610899841052),(1202,8523422700980246069390),(1203,65288783476248604570755208),(1204,8781695141208057634991),(1205,2213825479221526577166),(1206,9445746390018148262041),(1207,9445818456959042052256),(1208,720663361822048310),(1209,3514721),(1210,2892097),(1211,1445708812874547232),(1212,3481935),(1213,1085491219751575712),(1214,3514703),(1215,24181431311148993462222862),(1216,3449143),(1217,1292586425543950368),(1218,963866535914029117),(1219,75263159357832243644145800),(1220,1026944424931369167),(1221,1040449725382910154),(1222,1896046233139953686),(1223,3383607),(1224,36574286156372784414244886),(1225,4464634531777025081376),(1226,2629943),(1227,2029358041783033077782),(1228,2810167),(1229,1292563883072208918),(1230,3449175),(1231,2810143),(1232,26599578080260235488083990),(1233,3383639),(1234,3088727),(1235,2547999),(1236,8781690624962771632329),(1237,96218006151321),(1238,23878056036510077672480790),(1239,2810191),(1240,14508844000472858901004302),(1241,1117010367546572857),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,1117015865104793657),(1246,963869287847886934),(1247,14315123807345938333762),(1248,98967590600828),(1249,16309330098),(1250,2892079),(1251,1589797059895279630),(1252,194067829227552),(1253,1071959527463968934),(1254,129755929600175),(1255,133606502359210),(1256,2213825487468333629454),(1257,3383631),(1258,29319698112943136232964110),(1259,29319698112943135964528654),(1260,1121524408642306150),(1261,2744607),(1262,2454431560583041301546289728946210),(1263,123709354033359),(1264,1040432130981970062),(1265,100617327722526),(1266,10469482555),(1267,1035930179346415677),(1268,1288112508703596558),(1269,13208413754460270542886),(1270,2066251526631850164238),(1271,8892375592454766067885),(1272,77380403125894095123636397),(1273,140754200338616),(1274,9445818464105934692528),(1275,3481969),(1276,1914091971019407408),(1277,127008090284182),(1278,72846304000435343800713352),(1279,10551929453568162258958),(1280,127007553347726),(1281,1654867),(1282,680011),(1283,87421711753366),(1284,136351858475181),(1285,1026938926702100680),(1286,103366643761203),(1287,1071974922707353742),(1288,12550873269),(1289,1400645325454360590),(1290,103915929821340),(1291,247607957051759260403119570954),(1292,1693481561117065272),(1293,13872496542762679066649),(1294,1116979576859156510),(1295,2213825487468602064910),(1296,1008927826727501980),(1297,175934544478240),(1298,136349642858551),(1299,1080994767621038282),(1300,1117015867454570701),(1301,13872496542762075086873),(1302,13208332681418425950255),(1303,113810192195734),(1304,133605428469962),(1305,130855776862350),(1306,36572072326404258522251296),(1307,13872496541113814548536),(1308,1508768004556062768),(1309,1360181105307025455),(1310,34154183771167204275593238),(1311,2213861520664204410902),(1312,1071960626908471438),(1313,1071952929991499918),(1314,103366643802285),(1315,1085491220020134095),(1316,1693481561116835896),(1317,1026942225639629000),(1318,131953073455153),(1319,131951059410991),(1320,11208482958),(1321,13892903071),(1322,16309215434),(1323,3449191),(1324,1445681871819456550),(1325,1026944424931434696),(1326,118211594215574),(1327,14430126247),(1328,8412710711340798935190),(1329,936862535503962271),(1330,1704143),(1331,1080963428250878096),(1332,118211594543254),(1333,1121521666642092236),(1334,133056746307754),(1335,13872496542763753201720),(1336,125359426871496),(1337,12618036865563303231567),(1338,1153058408300879929),(1339,633900564749477809754446954696),(1340,1292586425275514912),(1341,9445854495102983667924),(1342,9187568551224390910164),(1343,1049464071731683532),(1344,1042418959786412277014991396902),(1345,1094477526070509718),(1346,1153058410180575337),(1347,133603213631658),(1348,1153045214430568608),(1349,247605539200120032794440384522),(1350,8486186851289478258712),(1351,123705729622158),(1352,3579082729847909646368),(1353,12987016787981636993041),(1354,3023201),(1355,133605160050838),(1356,16712081646),(1357,16309305557),(1358,1661881594719895584),(1359,13960339654),(1360,15101214877),(1361,12986944727638752886809),(1362,2097327),(1363,13577366650333038239821),(1364,6715263390866586460175),(1365,14315123789751940145186),(1366,8486511180284925698087),(1367,26599578134303431016529942),(1368,1720525),(1369,10551929440923711389721),(1370,1094498968359362743),(1371,1071983718934585510),(1372,134156727935186),(1373,16926990841650492131688462),(1374,1441220603993653277),(1375,101167352135719),(1376,77380440019383342121746608),(1377,29319698144468883111936022),(1378,1026944424662892697),(1379,62480206806862361237348071444314325017),(1380,29319698112917294823981070),(1381,10551803340134145040406),(1382,128107534688406),(1383,932341341543014542),(1384,12987052816778589241376),(1385,716156463458951310),(1386,1099011914909311159),(1387,13577312604388663763017),(1388,127008090284191),(1389,1589814654229102662),(1390,29319698112943136233275424),(1391,12322934001327489499150),(1392,1292563883072307222),(1393,29319698112917294823981078),(1394,13577312604388730871887),(1395,1085494518957285542),(1396,12986944725439193096224),(1397,8855509136350404755643),(1398,133053592027315),(1399,136355885252797),(1400,614090803816416130059611087046),(1401,12282306713),(1402,4169450593402606714912),(1403,16242180192),(1404,810742502202261534),(1405,1589839391696879645),(1406,133053457809578),(1407,10671472673),(1408,14497276114),(1409,130855844045002),(1410,1071974922908721354),(1411,1026944424931295389),(1412,4612122915973512822813),(1413,133603213639863),(1414,9039999102784500375754),(1415,130855776895057),(1416,13355966606),(1417,101167352135847),(1418,130857051963435),(1419,10551929453568162258970),(1420,36574286156395326617550880),(1421,1974497),(1422,1382641371768307722),(1423,13208413754460270772294),(1424,6774572421017909044438524787998786),(1425,824256049930616982),(1426,29319845722928921511723030),(1427,8781695141208057634985),(1428,1121529913046130869),(1429,130857454854370),(1430,1071983720075485350),(1431,1121530463808970968),(1432,1589832797848731696),(1433,8892357587951592669337),(1434,130855844045005),(1435,1026944424327373000),(1436,15101214925),(1437,1080992019110232231),(1438,1121529911972389045),(1439,1612413468148555846),(1440,29319845718421472788291606),(1441,55497297295262840561903855236347904066),(1442,1117026313418997970),(1443,8412683683694915084441),(1444,1089995918286594247),(1445,117659488927805),(1446,29319845686895725909377038),(1447,24181431311140196295327758),(1448,34155069304946488477171729),(1449,15237519564973598654534),(1450,9445854496201219965081),(1451,4464580488581496635424),(1452,1121528814205984976),(1453,1720527),(1454,1720395),(1455,10551893412126692425745),(1456,1504311682318065678),(1457,11806425144171730042905),(1458,127004197142558),(1459,12214755382),(1460,14430126223),(1461,23879015370781403396653070),(1462,17181843687),(1463,563003285641232413),(1464,1085464278964977830),(1465,15089999657227509891106),(1466,1310879),(1467,9187573055923462873301),(1468,10738720913),(1469,9445746396615687774353),(1470,1153045213423575185),(1471,1094498966815826037),(1472,1445722007819452472),(1473,36574175471422334782791712),(1474,34155069322960886986653713),(1475,127008023134391),(1476,1504311682318065738),(1477,130853696299178),(1478,100062068129825),(1479,1089973376687325334),(1480,1094506666350182602),(1481,1080994767620899018),(1482,118761685827607),(1483,1360181098931675150),(1484,1013428126947156118),(1485,2434166482744992868098160277864488),(1486,1802447),(1487,87971601760401),(1488,1654877),(1489,1585320400517685280),(1490,10671538209),(1491,127243907144476693860114454),(1492,87971601694743),(1493,2097359),(1494,1802315),(1495,14764630091),(1496,131956563632332),(1497,1121528814340202722),(1498,4169432579003828797472),(1499,130854434504879),(1500,118211594076303),(1501,1116992766971658265),(1502,931039717331005828323848421448),(1503,133055940132923),(1504,136351858450599),(1505,1441205211099496473),(1506,1094507216106086601),(1507,77379665184062556111175837),(1508,2908499),(1509,9150679562278284198098),(1510,1094501718346637516),(1511,17181761711),(1512,886453927976544622506295017512),(1513,12550815919),(1514,103375628089503363965288518),(1515,465561775529117575319551556915063255744546),(1516,1094505566838505638),(1517,14905419600110645796898),(1518,133606233923785),(1519,16309256407),(1520,2434149150677748454006948261855266),(1521,1441220608087490592),(1522,8781677118012179792014),(1523,1445708812874612768),(1524,3579082729847909711904),(1525,2097393),(1526,1089998115900416159),(1527,70124486732194071539032209),(1528,826968127673954191921234853906),(1529,1504313881341321230),(1530,12550840490),(1531,1071983720075436198),(1532,1802323),(1533,133605831155925),(1534,2097383),(1535,1157552112995475639),(1536,1071983720075436191),(1537,16712081639),(1538,12987070842172886155296),(1539,118761685852310),(1540,100953275899622719740313679),(1541,12618090908207934595091),(1542,29319845686869884500394006),(1543,9187564044325960188108),(1544,1121521666105204940),(1545,127008090284215),(1546,7600878243190485016591),(1547,1121521666105114777),(1548,2040049),(1549,77380440023883643013013720),(1550,75264561580636860640370904),(1551,1121529364297220297),(1552,1094505566905884838),(1553,1441220604195176480),(1554,1071953480082858129),(1555,1967611635298214628990811881299983),(1556,12617998511),(1557,23878351188915558050611217),(1558,75263602025646816876478609),(1559,8892402614052329169094),(1560,1090001967144059050),(1561,9445818464106941120593),(1562,16309354727),(1563,1121529913046163637),(1564,1445708812606111776),(1565,125358352974024),(1566,133603280773303),(1567,1121529911972421813),(1568,761931),(1569,1544788004408262687),(1570,1071966124466585742),(1571,123705729720462),(1572,31435871780645295299624998),(1573,819754099772031030),(1574,9445746396615620690065),(1575,1040428282691272873),(1576,13245271208861257801798),(1577,2066247023032222793745),(1578,8265118744350733107257),(1579,1071974922774503569),(1580,118761685827751),(1581,4827785482278861670450123736801302),(1582,103915862720668),(1583,1094498968359354550),(1584,133605831139506),(1585,1094498968694898870),(1586,2028404386888390116774549011972106),(1587,1040432681274695830),(1588,963868185181470781),(1589,118208238706830),(1590,1441184319573041169),(1591,118211795869846),(1592,140754200338648),(1593,8781690629910171271334),(1594,130857186222222),(1595,130857052004522),(1596,11031603344631304355874),(1597,1441214007192444960),(1598,1445686270402904102),(1599,616567892894588971334980010152),(1600,15168282794),(1601,102816753819818),(1602,130857387704463),(1603,34155733468823776722681870),(1604,6973085458485666381838),(1605,118210788769881),(1606,82214666689007969913389064),(1607,1071983720075149463),(1608,16242098378),(1609,12282224782),(1610,101167352037535),(1611,136904500322521),(1612,127007553347743),(1613,77380440019383342457290953),(1614,10671562897),(1615,16107651184),(1616,13825065019),(1617,9664159760),(1618,711647911263723535),(1619,927828394320977935),(1620,1035914785915191329),(1621,12322888959833724805134),(1622,1071958427885191337),(1623,8892357587952868196564),(1624,255042247670909129261354000398),(1625,13577312602188029493265),(1626,12617969311018801094687),(1627,792346308282311911044574208032),(1628,34155954681116278529400854),(1629,1071952930192801934),(1630,1071959527396843662),(1631,127558852591782),(1632,1080977166776803345),(1633,1013397337601654926),(1634,9150287705671201398812),(1635,72846562326920966499369136),(1636,11745353878),(1637,14429839519),(1638,1860030081779941390),(1639,14430036127),(1640,7600878270131204579382),(1641,8486321976872633163830),(1642,8781483441785578791054),(1643,589315982623528591053628252190),(1644,96218677321873),(1645,416546828108283128712943171964134477922342),(1646,1026944424327389329),(1647,130853696299159),(1648,12987016787981637378080),(1649,1026944424931434711),(1650,77380440032895240448180391),(1651,1013431425616298014),(1652,13577348635934797389872),(1653,13577348635934797389871),(1654,26599578134329822517215302),(1655,100949106403997718168330257),(1656,596759038582136557562831954065),(1657,2810159),(1658,8892357580805304320145),(1659,927820696397815889),(1660,133606166700233),(1661,9187550532427431878822),(1662,7600761199081552486428),(1663,1508732266602610702),(1664,13208337187767973437478),(1665,1035941172315086919),(1666,74962256325246109491724454),(1667,1117019159747502185),(1668,100616052662425),(1669,8781713152855103619244),(1670,101167352111263),(1671,8265069165717538734161),(1672,1013406134097330321),(1673,1116991675178483832),(1674,1089988765688963158),(1675,1085464278965002406),(1676,9482720952853525373111),(1677,8412728729038313152669),(1678,124806650757288),(1679,8412557571359201657000),(1680,8929151952371149840465),(1681,15089733908563597959195),(1682,1099011913835569335),(1683,8412557571358597644445),(1684,1071952929991475345),(1685,1094478076094898349),(1686,109413756493990),(1687,8412557571909225906343),(1688,13577853039091116277777),(1689,12618036865013211848726),(1690,12349530255),(1691,1080994767620677802),(1692,1040432681274720431),(1693,761939),(1694,69823878640316744065187990),(1695,13208413754460270772262),(1696,7600770183740147687454),(1697,127004197232670),(1698,71939461931154746920763562),(1699,1121521114201645228),(1700,589329282578656969630783209641),(1701,1071953480082858126),(1702,2213861516815712436238),(1703,927840490828922958),(1704,8486430115490425069607),(1705,1616818657659502606),(1706,132506722296034),(1707,8929151935873978343439),(1708,963870386016215063),(1709,7896044219949998620695),(1710,1008905284121591904),(1711,1035926881885814886),(1712,255032272593907155633241767950),(1713,9150620988537844391975),(1714,1085495069049110694),(1715,133605965357206),(1716,133606300901577),(1717,133605092892873),(1718,133606301008087),(1719,279803768724178316658479456278),(1720,1441184869261770769),(1721,12322780866295170981919),(1722,100949106358957323512569887),(1723,11437373169657520111647),(1724,7464563103333980506255260841066543),(1725,7895918079570966880271),(1726,6206699607182395585194343014989862),(1727,37783396483986936012668976),(1728,117660227444822),(1729,72544330844988006269108305),(1730,117661367976014),(1732,1157542763790254126),(1733,1002769214442806694868157005890),(1734,133055269281878),(1735,1441218407722090521),(1736,68312204856963839812345942),(1737,117658482294814),(1738,117654254436385),(1739,11806880030826456088624),(1740,14362001467),(1741,1342104577746755599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f626084bd0dd9 0x14ec6a489b30c21 0x88c0cd85351a0a 0x220c2be81e703e2) (w 0x61444285030c9a 0x241432a86531116 0x148636c88f90daa 0x14d418e853b05dd)) (q (w 0xa940ce819b014e 0x179c41889b304be 0x216c2f78d151b22 0x221432688031102) (w 0x2064329888b030a 0x221c2818d810bee 0x6448042ef8caa 0x222429d85351a2b))) (q (q (w 0x14842c286310b66 0x1b6c4c789f705de 0x614442864d0daa 0x140c6c085f71032) (w 0x34f2290c655110e 0x1ea433381f70196 0xb5c4d982d905a6 0x200c4418881057e)) (q (w 0x6142828731110a 0x89a6a4c6531116 0x18426c3c2231b36 0x1acc47c898105de) (w 0x1524682819b1b0e 0xc6418e8667037e 0x20642908d49065e 0x22046c082f50bee)))) (q (q (q (w 0x2214281864d1006 0x61428287310d5e 0x194c4458655110e 0x14862408ae885df) (w 0x2caa2a4c4c11b15 0x35262d98ae98a76 0x26f26c5c64d0c72 0x361c0f8819b19f6)) (q (w 0x19342c285890afa 0x1cc435788850a06 0x221c17a81850a0a 0xfb42a44cfb8ca2) (w 0x362c67d864b0b6a 0x216c3288c37110e 0x1cbc44285031102 0x1b5448281850a0a))) (q (q (w 0x1b6c4fb86d70ee6 0xfb631888891032 0x35f41a7819b17ed 0x179441889b30852) (w 0x220c2f785f91b22 0x61444285030c9a 0x33ee445888905ea 0x336c240819d0a95)) (q (w 0x20c44d986130c22 0x16b438b8cfb0a3e 0x22241f6888b0cae 0x140c2df88190c62) (w 0x1b0c39e87310d82 0xbbc43f81850a0a 0x1b6447c8d8105ea 0x67461e883087db))))) (q (q (q (q (w 0x199c3188d871112 0x261418c831d1032 0x1b5448283ed061a 0x1cc435788031102) (w 0x360417a81850a0a 0x6ec06582ba87db 0xb5441887a90b7f 0xc6418e8667058e)) (q (w 0x22046cb82bf0666 0x21fc1f68d951006 0x1414398888505de 0x90c40c42ef830a) (w 0x152a1f6c8870bee 0xb4c4c986110902 0x8fc11d8aab014e 0x1cf440188811b12))) (q (q (w 0x8e40c285050d86 0x222c2d686d911f2 0x195443f8d951832 0x211c28182ef07da) (w 0x2aac40c40a78c66 0x22040538b4b0632 0x61428286c31006 0x6dc4d940a785de)) (q (w 0x7cc5a58b710662 0x36544138aab1032 0x195460c887f1116 0x29c319884707da) (w 0x221428188031102 0x8e40c285050d86 0x25c43f340a785de 0xbbe0dc8b2c830b)))) (q (q (q (w 0x22320c2c1850f51 0x56c0c240a7814e 0x34120c2c13b029a 0x186a1f6c53503b2) (w 0x762240c88d0b5a 0x6dc29c8d050026 0xcda0ecc64d12d2 0xfbc436878900c6)) (q (w 0x2c2a282c3dd07ca 0x211c31888891a32 0x19342b545f78c66 0x15ec20b8d848ad7) (w 0x186e32685850c7e 0x186c4b4cd830b69 0x1b6c36e89f712e6 0x16b43268d950666))) (q (q (w 0x1934595461b90fe 0x186e329861a92e3 0x26f4442855912e1 0x22241118c370346) (w 0x15ac31881e703e2 0x15ae4188819120a 0x15ac3a6864112d1 0x194c43f85ad0c9a)) (q (w 0x15ae30d8315108e 0x18542db837b103d 0x22144b8853b0c22 0x79c11181a3033a) (w 0x200c42d85850afa 0x23e441888190c9a 0xdee36d89f70db2 0x16cc442853b12e1)))))) (q (q (q (q (q (w 0x1b6c4fb837b1af2 0x25c4442437b9032 0x35fc30dc53b0a7a 0xdee482837b065e) (w 0x191630886450b65 0x1d343af832f0c36 0x26cc32b837b0daa 0x16b42fb856b1116)) (q (w 0x2f4a1bdc88d0902 0x211c318888904de 0x120640c888d1b32 0x13922b5c4bb1739) (w 0x1b6c4fb85b50c7e 0xc222fbc6dd12e6 0x186e2fb8333061a 0x7cc43f88fb0a0a))) (q (q (w 0x184431c85b28a0b 0x1b6436d88f913ee 0x221429e8d7f065e 0x26cc31888890a12) (w 0x211c28286531116 0x12041bd888d1b32 0x17419b44819032 0xf941f7886d0f12)) (q (w 0x6142fb850587ba 0x184415f8774830b 0x35e429386390336 0x21fc329888b0a7a) (w 0x1b6c47c89f7030a 0x211c15080a70db2 0x222428488850c66 0xafc58541858c62)))) (q (q (q (w 0x9bc6348185065e 0x18c43198889108e 0x186a0c2c88d11ba 0x21b443f83e51b2a) (w 0x11c4458a330ca6 0x89c29e835103ce 0x68c293852b0446 0x22244238509110a)) (q (w 0x61441886310c66 0xdec053864d111a 0x61624088dd120a 0x12f443683750eb9) (w 0x139c27284c10ad6 0xdd637b888110b6 0x1206137895d0665 0x19341eb8a3b0afd))) (q (q (w 0x1d7602e8a008c37 0x22341bd85091b19 0x16d432484e491f7 0x21fc6ca83330a0a) (w 0x12044d945058ca6 0x2c2c4d94481866a 0x1904197895d857e 0x1414445853d0b66)) (q (w 0x211c47d88850a16 0x1b541bd888d1b32 0x182c0c2874d0e36 0xdee6c0888c830b) (w 0x2222282c3b30b19 0xe6456f458d8c6a 0xe8c2de8b028c17 0x9b45e945bd8c9a))))) (q (q (q (q (w 0x2e2c12a8251137a 0x7cc0c288870c9a 0x363447dcd99108e 0xf7430d4969911a) (w 0x16f41d184e50ade 0x25cc36a89050ad6 0x365432884810dba 0x614443865510fe)) (q (w 0x1f9c64988308c37 0x88c02380550346 0xdd24b8c1e7044a 0x27401983c90cca) (w 0xaa411182270a56 0x20c44d981a312aa 0x2234053880310b6 0x25a440c86511116))) (q (q (w 0x221c32a887f1b2a 0x25c454380a7830a 0x23744b9861b10da 0x1b74482898f13a6) (w 0x211c6ca84810daa 0x194428488851b32 0x614443865510fe 0x16f21bac9691032)) (q (w 0x29c111886d03ce 0x25a440c88850346 0x274c4c789051062 0x1b744b986d511ba) (w 0x211c28f89b31b2e 0x21fc32883751b32 0x29e0c288870caa 0x28021e4c64d1659)))) (q (q (q (w 0xf240cd8221008e 0x16e46aa422183ce 0x13941ee82210afa 0x25a440c864d0ad6) (w 0x25cc36a89051b2a 0x147c4d98d970dba 0x19441ba8d99108e 0x614443865510fe)) (q (w 0x2c4429c4221814e 0x11c02a819b0fce 0x19340f382250446 0x16e468a8d648793) (w 0x88443683c90afa 0x365c36a8905014e 0x3664423851f1366 0x21fc328864d06ea))) (q (q (w 0x20640c288870caa 0x29e4468d8d12d2 0x193469a81b50469 0x10041d18b028443) (w 0x9043c483758c9a 0x221c05388fb1032 0x17e432543c9830a 0x11f4376858b0cce)) (q (w 0x1dcc27284e307be 0x1b744b985210dae 0x9c5c483968903 0x1f7426d853b081a) (w 0xe641d0834f08d6 0x12d421489930c22 0x12f433384b305a6 0x148424084bb0c76))))))) (q (q (q (q (q (q (w 0x1b744e988f912e6 0x1e2444186d50db2 0x8ec1e4886d0482 0x29c47d8819047e) (w 0x21fc328888b1b2a 0x216c44088030caa 0xf260c28887111a 0x19441e4895d0661)) (q (w 0x195443f837b1b2a 0x2b9a1e4c185110e 0x66c0d188850a12 0x11f44ee854a8903) (w 0x138c290861107be 0x263c4b9875f09ca 0x21b424089550d96 0x20c40f889bd06ea))) (q (q (w 0x97c137826d0612 0x1d1431e864318d2 0x90411f87890cce 0x220442d8b4b1032) (w 0x3654328888b1006 0xc3432a887f06f6 0x29c195831d0632 0x614443888d0792)) (q (w 0x1962053c88d1b1a 0x154431441858212 0x163c1cf857e86eb 0x163c1d0857e8793) (w 0x136e1ff85008903 0x33722c5c4290965 0x16e628084fd09a6 0x1f242decb7d158a)))) (q (q (q (w 0x52c0a0887f0f12 0x29c441813b029a 0x298a30dc1470f52 0x93465948fb87ba) (w 0x25a65bb840292bb 0xd824b8c3f11669 0x66c4aa43618996 0x280666e8500930b)) (q (w 0x286251dc3f11589 0xbfc0944a198bde 0xbdc4c64a638d1a 0xa9a4c6c1290d1e) (w 0x127466e4ae794c6 0x193a588c4fd09fe 0xf944864b2b8b3e 0x2cb61ee8b58921b))) (q (q (w 0x149c29583770a9d 0x27d41e0834e966b 0x41c0c249f58b96 0x2d2e05e8658830b) (w 0x140259ac5071669 0x13541fb8b8994d6 0x13545354c6989a6 0x198a649c4ff0a02)) (q (w 0x103c5bd4cdb809e 0x34566ac87e699f7 0x8924fac44713e9 0x84c2bf4d79927a) (w 0x16546074d7d8412 0x33d22cac5cb0b9a 0x16562ca8c0f880e 0x26f267ac26b056d))))) (q (q (q (q (w 0x319a6bfc25b04b2 0xa4c2244d8199be 0x8e4619429399ca 0x2c9e0f08b268893) (w 0x193a619c19b0a51 0x129c3174ce5814e 0x2dea6c1c2e50aae 0x29ac27e4b7b899a)) (q (w 0x2c460b88b109b0b 0x3626120804d0449 0x1f026c5c2cb0661 0x2c741334d8d8596) (w 0x364631d8992963b 0x1d7c19886470c25 0x365e1868c289b2b 0x191c2714d998662))) (q (q (w 0x1b543af86130662 0x366e365898f12e6 0x21ea4d3c9a71aed 0x138c272847507ce) (w 0xc1c50a830a9b3b 0x14342810a942b 0x1f526cfc0a10d0b 0x368e1378da18c62)) (q (w 0x24f6096893d0451 0x22f2692c41b1a49 0x23840954da58c62 0x42c34387089b4f) (w 0x1172085c0a30846 0xd2343c339067a 0x8d401a4da983e6 0x11c0cd821f1b57)))) (q (q (q (w 0x28458e421f8472 0x24c401a4b1d82fe 0xb1c12483349b5b 0x30c5708b168493) (w 0x367e0188d9e95c3 0x25aa190c69b0641 0x164c2bf469b8092 0x36c61608bda9b5f)) (q (w 0x28b26d9c31f0f8d 0x1443424db586aa 0xc2462e830a9b6f 0x14e43e84db983e6) (w 0x34a60f98d289b77 0xd4c23983e31585 0x36f601b822886a7 0x36be1d081f11b5d))) (q (q (w 0x138a34dc2410d35 0x11d43ca4dbf88ea 0x2b426cecd9d09c6 0x2b4267ec7d719fa) (w 0x33f426288c119ee 0x154441d4cfd9b3a 0xf943c84d9d9072 0xf3a660ccc10f0e)) (q (w 0x156429b445588aa 0x1b1636282a68ab3 0x1fda6e0c21718b9 0x112c3024dc38c62) (w 0x36966d288c09b8b 0x18a422383910955 0xb243bc4dc78c56 0x96c2e64dc98f02)))))) (q (q (q (q (q (w 0x3736200855d1b97 0x7b46e7c24f0465 0x374e021834e9ba3 0x1f7a6eac0bb1479) (w 0x2eec3d04c15982a 0x2ec3cd4bbb944a 0x13a26ebc4511ab2 0x18c43dc4dd983e2)) (q (w 0x377631887b49bb7 0x2e46efc0550259 0x37766ee87b89bc3 0x378e12981a90469) (w 0x16ca6f2c6311381 0x6cc5fb4de78cd6 0x96412d81988367 0x37ae36788a49bd3))) (q (q (w 0x37b6120804d143d 0x37be3ca82cb0f01 0x105a48ac2431229 0x105a54ac915152a) (w 0x22ea598c3e51662 0x24ea6f8c7d3063e 0x1bb26f9c41712ea 0x25526fac4c3097e)) (q (w 0x22626fbc2290d8e 0x354c2944df98c62 0x68c67f8caa9aa7 0x11d41658be899ff) (w 0x144e052851297d3 0x160601b858103d5 0x23026fdc0551941 0xafc15d4dfd8c66)))) (q (q (q (w 0x89c19a819b1bff 0x380e2a8862e9c03 0x197a702c46d09c5 0x35da0e7c659039e) (w 0xafc4f64e07932a 0xfd402180889c13 0x381c19a43f5982e 0x190c6c84e0b829a)) (q (w 0xcc449d8df09b23 0x383e01b86849c1b 0x1e5a708c631116d 0x13144bb4e138482) (w 0x385e26287d49c2b 0x47a70ccca11089 0x2b408f4e1b8086 0x2ac07a4e1d899e))) (q (q (w 0x388631987829c3f 0x214a651cca30f05 0x27a47004e238c62 0x27a636f866f0d2a) (w 0xcc2712c36d197d 0x2ac07c4db19b62 0x284e50982aa9c4f 0x1040f885910435)) (q (w 0x38a6302862a8437 0x38ae0ab815d0ef5 0x38b617386010c55 0x38be4e989a317ad) (w 0x3402718c63b0c25 0x11d430a4d018346 0x1b0c5554e338596 0x2c260ab8b089c6b))))) (q (q (q (q (w 0x105a71bc8d1023d 0xc8c4de497592ea 0x36366c687d69c73 0x38ee41782cb10f5) (w 0x38f662582cb1a25 0x37ca71fc0ad01fd 0xba457c4e41857e 0x4543654e4385ce)) (q (w 0x12de20d84b6822b 0x2152722c2090331 0x391e427885114de 0x1fda724c01501ed) (w 0x1543f041438286 0x18cc4e04e4b908a 0x18cc45f4e4d91b2 0x388c42b4e4f8c6a))) (q (q (w 0x161449c4e239c9e 0x56c3d9493983ce 0x5340ad879a9ca3 0x395645081989ca7) (w 0x22ba72bc3e514f1 0x121443d4e5986aa 0x121442a4e5b8f4e 0x397e3c681989cbb)) (q (w 0x2302730ca490a65 0x1e8a731c7b9090a 0x11dc4464e5d9cba 0xf944784e658f72) (w 0x136427184e51cb6 0x399e0078a8291e3 0xaea658c0551961 0x15406c4a5d94ba)))) (q (q (q (w 0x2d1206cc12d0252 0x15740f24bfb97f6 0x21e41f387929cd3 0x39b66fe88549cd7) (w 0x321a708ce111175 0x18c443e4c8780aa 0x482738c8791cdf 0x145c2994e73861a)) (q (w 0x39de1b384669ceb 0x39e60d881df0a69 0x6624adc95b0449 0x18c44464e7b8f9e) (w 0xdc04d86849cfb 0x1dec1f787d29cff 0x1e8c23b88469d03 0x3a160dd8c949d07))) (q (q (w 0x359a5cfc0d1173d 0x21ea367c42b0d9e 0x1e4a743c795009a 0x8641e24d579aae) (w 0xf1628b8d6c8433 0x25ba1bac65106e9 0xa846eb496f8caa 0xf262d183c89adb)) (q (w 0x35126e6c59d1b99 0x16a46c04d458b4a 0x86e12c821a9b03 0x14125f0c50f17c1) (w 0x194c64945058a22 0x16f60b585bc9927 0x314a34dc14b0d35 0x6542ca4c538296)))))))) (q (q (q (q (q (q (q (w 0xa4e4f982928b2b 0x3732519c5a31465 0xd245994dcd8ca2 0x34a62d28d289667) (w 0x31a210dc3250435 0x171c4fa4c698ca6 0x165612c85948b8f 0xe5a107c20f0331)) (q (w 0x35043f749f586a2 0x213c1aa88449a83 0x3a264bc8caa9baf 0x3a2e3fb813d0fb1) (w 0x1db209ec13d1595 0x32aa3b6c4fd093a 0x1a1c42d4acb87d2 0x3a3610b83b88d0f))) (q (q (w 0x3a3e3ca8e871595 0x3a460db85a91a09 0x211e42384751091 0x2232749c5a50af9) (w 0x22ea74ac89908ea 0x18c44604e978c62 0x3a6e1a88b949d33 0xf5a74eccc50f95)) (q (w 0x8ae2d2857f0456 0x10ac59c84891601 0x344c23a8d5c8aff 0x378c46c4d5d937a) (w 0x3a7e31a884e91b3 0x21425dfcbbf1091 0x11d44494ea18c6a 0x2152751c8b9110e)))) (q (q (q (w 0x3a9e45e8ea58c6a 0x3a9c23a858d108d 0xf94561458d977e 0x3aa642388549d4f) (w 0x32aa755c1ed0331 0xb645c14ead87ca 0x3ac612182229d5f 0x3222759c15b0f45)) (q (w 0xc2c1838c8983ce 0x296652c83329d6b 0x12d420d84bb1649 0x2a742db4b258972) (w 0xe8c2d184dc953b 0x3ae62d583da9d6f 0x1eea75dc6351089 0x1f9275ec157029a))) (q (q (w 0x5343f74ebf829a 0x3b0e0af8d089d83 0x8c2762c4751111 0x6a62cf82550352) (w 0xe5a4f8c59113e1 0xf4a016c55f005a 0x18cc6eb455f8dc2 0x23cc3934dd79a06)) (q (w 0x106c25d84b091e7 0x16c46fd8e4a9d8f 0x5740ad87789bf7 0xace14a82b29d93) (w 0x3aaa765c1470f4d 0x3aae11a823703b6 0x164e0f8859314d9 0x63415c8d3d04e9))))) (q (q (q (q (w 0x145c2b48625031e 0x1d7c322832e84eb 0x1cec46e86df0e9a 0x24ec12189028573) (w 0x240e73a8af08c4b 0x3452578c24d1769 0x168c2d74d159ada 0x1b463688a768b5f)) (q (w 0x1dea69ec1530ef1 0x1e626b6c14f02b2 0x3145174d3d9a7a 0x1dc636f8770945f) (w 0x65c0c882eb13e5 0x1e044ae883a9ceb 0x59c27e4ecd905e 0x3b4612687829d9f))) (q (q (w 0x3b4e28a85190af5 0x3dc07e8297015d 0x34f66b68d3c9dab 0x35b6009800f08cd) (w 0x3b5e0a581410ef5 0x30aa76cc04b0f2d 0x1e0c12680b70592 0x4ec0b6816f0f46)) (q (w 0x3afe75f886e9857 0x3b4276dc1470f31 0x2dc4714ed182c2 0x1804597432d865a) (w 0x1eac0ac878a9dbb 0x31c453b4ec99d92 0x52405b8d6e94ef 0x3b6e0a08eda9dbf)))) (q (q (q (w 0x33c2770c53d12b9 0x5c42804cf18b3e 0x52c3c34ee38816 0xd8c4a14ee58fca) (w 0x1f2c0a087e89dcf 0x95c11a4ebd9d7a 0x3bae4cd81289dd3 0x3bb63f283e50fe1)) (q (w 0xcba603c0d7180d 0x25844b34eef8486 0x2eec19a427184e2 0x39461f28e509de3) (w 0x3b6c3cd814f0f75 0x36ce6d9887c9db7 0x20ea779c1410fb1 0x1e0277ac7b30592))) (q (q (w 0x27ea77bc78f0346 0xdb44a64ef9819a 0x16a40d68558929b 0x56c5f38b628ab3) (w 0x21bc43b882f0f4e 0x3bee05b8dde97cf 0x273277ec973082d 0x1fba77fc3c1076e)) (q (w 0xb2c5404f018296 0x3c0e65382249503 0x20ea473c50311cd 0x105a782c8af0346) (w 0x266c6ef49c5938a 0x102c0b485009337 0x1d4612687509e0f 0x3c26025824d13d9)))))) (q (q (q (q (q (w 0x3c2e3dd81530ef9 0x1fd2064c0c915a5 0x1f7a569c897029a 0x3c2a786c833029a) (w 0x3c11b4f0b9dae 0x76c3344f0f8562 0x3c4e11980349e23 0x34566ac8d150fbd)) (q (w 0x34b2394c72908ad 0x1544724d2d8032 0x16446be85ca9e2b 0x3c660b487969e2f) (w 0x26b278dc99f08b9 0x35844424f1d8346 0x1e226b0c7e71062 0x12c0964d7b9af6))) (q (q (w 0x380e3288e029e3f 0xf3a790c6951e3d 0xa642214e9b9d36 0x1bb2597cb2f1c06) (w 0xbaa701c47f0906 0x360401a4f238532 0x4146d38c6c9e4b 0x171e2e3850098db)) (q (w 0x1d3427283b30b69 0x20a2793c3eb0e36 0x1541e74f2981ae 0x3cb61f780789e57) (w 0x4aa797c9db15bd 0x8247884f31820a 0x35e66bc812c8413 0x73a72bce571bbd)))) (q (q (q (w 0x4ac04d802f0406 0x124096807700f2 0x70c632402f84fe 0x89c112809b006e) (w 0x1a54337812d0256 0x166c56041cf84fe 0xdc33242038ca2 0x377c09582250136)) (q (w 0x2b0602a868d120a 0x6c42aa82e117dd 0x2d64109820297df 0x84e61c82f08407) (w 0x2f825acc1610265 0x192445f4be183a2 0xcd40e783328c93 0x25409441cf8dbe))) (q (q (w 0x380204ac0b301c6 0x1fca632c6df0cde 0x2225d2c14d174a 0x39e07380ad181e) (w 0x1fcc3da80c51749 0x1f525d2c14d02b6 0x3140994e01899a 0x3802799c13b1e23)) (q (w 0x225479987f30282 0x1d2c5624e01974a 0x380409d84fb1e67 0x3cd65d28895114a) (w 0x20941858055172d 0x75c498890515da 0x19a419386d505c2 0x3fc15f8295065e))))) (q (q (q (q (w 0xc3410a807d0106 0x1f540568121023e 0x21e478887f30282 0x3cd427a8cdd07fe) (w 0x22947008b110276 0x242193cba5112a 0x10c576c11f01da 0x3cd627d8ac5172f)) (q (w 0xa54334807d19a9 0x484041804101fe 0x13d466e80ad023e 0x1fcc0a087d51e6a) (w 0x8e412180350cee 0x193432a88b7064e 0x225409d88a51622 0x2dd2193ce01174a))) (q (q (w 0x52c3f98cd58276 0x311a193c3270f26 0x1e4c0a387f300b2 0x1ed40a787d502b2) (w 0xc9e5d28895064e 0x290e2d281f31485 0xf325d2c3e51871 0xf944eb4c39975a)) (q (w 0x17f43ad826693af 0x1d6e18f8c7a8bfb 0x26fa700c4af144d 0x121427146378c6e) (w 0xe341c38a9e9e6b 0x236e12288da9e6f 0xcd419881c116e5 0x3ce60da82ba8383)))) (q (q (q (w 0x349279dc92d0799 0xb7415b4d258bde 0x3cfe0828ae09e7b 0xd3a679ccf308b9) (w 0xe061c086e10efe 0x3e2370c18f04b9 0x4cc68a40f982ee 0x5a466e84fe9e83)) (q (w 0x3d160a38de09e87 0x3f2790cf210e01 0xba401481e5002a 0x265a7a3c55d04b6) (w 0xcb27a4c0b7028e 0x90c5da432d828e 0x3d3612188769e97 0x11622b1c1df0ac5))) (q (q (w 0x373a7a7c47b0172 0x51c5594dcf83de 0x3d4e02a812e9ea3 0xc6c0e1803f1265) (w 0x89c03b85b504fe 0x1d343ad893b0666 0x274c36f866f0cfa 0x4aa01fc1530e02)) (q (w 0x364a7aac7e71af6 0x26f230dc13b0c36 0x135470d4d939422 0x2ccc583876c89ab) (w 0x3d5e26684fc9c37 0x242788c15f1e21 0x4aa7acc8871afe 0xc9471c48f791ee))))))) (q (q (q (q (q (q (w 0x220c05385bc9c73 0x38de03e8e369eb7 0x374a7aec00f01ed 0x3d7e0488dd3872e) (w 0x377c09580bd1c1d 0x252c48282250d1a 0xf7460788870486 0x76c0f0888b1ebe)) (q (w 0x206443680fd05d2 0x16c02e800f0026 0x216c4018f5d015a 0xbd4418861b1106) (w 0x3d6c43f816b021a 0x11c3f3837b0052 0x10ec56086ec9297 0x26cc19a86130daa))) (q (q (w 0x35fc5cb8c171116 0xf941ef84bb110e 0x139c27183dd07c6 0x22040e787270ed2) (w 0x186c441885b1006 0x63c7ad887f02d6 0x16642e64b9788d6 0x3d405684a89c1f)) (q (w 0x383a254c1e10722 0x12a40f280ef1c6e 0x39a2254c02902d6 0x90c44384a905d2) (w 0x20644368b970472 0x16c02e800f0022 0x29c0148f5b1106 0x101c04844a9808e)))) (q (q (q (w 0x12a44a544078086 0x18ec44644a98fce 0xcd436c88f90c26 0x10c60b888b1366) (w 0x139c27183dd0112 0x21fc0b5861b1106 0x8e425480291eb6 0x26cc1fa886c9297)) (q (w 0x1b7c0e7893b00aa 0x200c440894b0e4e 0x5ac30d888310b6 0x8e425487e70052) (w 0x26ca1fac2531032 0x186c053893b0c5e 0xf746e980889297 0x252c36e897309ce))) (q (q (w 0x3fc07e80ad002e 0x76c0ef881907ea 0x5ac30d888304a6 0x12a40148f5b10fe) (w 0xafc29d894a87eb 0x186c121893b0b6e 0x6c07481e4972f 0xd3c1c783850356)) (q (w 0x175458e4dd3815a 0x243c1538031050e 0xcc44458ae3025a 0x3dc15f82e90162) (w 0x2e5c01a8dd301fe 0x20c430d888310b6 0x1b3434a86df05ea 0x244439089f70e4e))))) (q (q (q (q (w 0xcc2571c37b07ba 0xd3c4d980ad1ce6 0x2b8c468838d182e 0x10c48887270dbe) (w 0xfd4047808707ba 0x21fc0b5861b1106 0x12a43f380291eb6 0x4844d98a22871b)) (q (w 0x186c44188d1182e 0xd42cf8eaa87eb 0x3dc0eb80b11bbe 0x1b7c34a83f501fe) (w 0x2444056886d0e4e 0x23c1ee8c0f0802 0xe344438d7f080e 0x21fc0b5861b1106))) (q (q (w 0xdec014818f1eb6 0x20721c6c4a90fce 0x4b4153803104f6 0x303439386950d9a) (w 0x80409084bb09ca 0xfd619a8331061a 0x4b40948d9f054d 0xfd436a868d131e)) (q (w 0x76c058808f07ba 0x220407f80f7057e 0x20c430d885b1006 0x21fc0b5810d05ea) (w 0xdec01481bf1eb6 0xe3423584a90fce 0xd3c1c2801a87eb 0x76c0eb80870086)))) (q (q (q (w 0x2b4014816b01d2 0x7940218a7e8037 0x1a346ef481d810e 0x24bc4a5886d0daa) (w 0x207412981df1032 0x6c07e80b1002a 0x186c4418c0f110e 0x12a43f3802902d6)) (q (w 0xfd4056838d08d6 0xd3c00b83968037 0x76c0ef804301fa 0x2b400d808f0112) (w 0x12a41c6846b07ea 0x3c44014816b1106 0x6c71c8c288037 0x390407e402986f6))) (q (q (w 0x24bc468888710da 0x23cc047438d981e 0x12ec23588d109c6 0x4740208d9287eb) (w 0xdec00d8e3902d6 0x259c4d983f48953 0x1044de89870952 0x220c090811d0786)) (q (w 0x6c71c887f0c36 0x8c0b58f5b06f6 0x221c6b7886c8953 0x22407384bb125e) (w 0x2ac4de80410246 0x220c05884a9015a 0x32743f3887f0c36 0x20641bd801b1c72)))))) (q (q (q (q (q (w 0x8c0b58f5b0052 0x22425d838c81cf 0x2ac4de80410246 0x5ac30d8883015a) (w 0x3dc15f83f4871b 0x39c1c6812101ea 0x21fc30d88830046 0x20641bd801b1c72)) (q (w 0xa60b58f5b0052 0x18f419040e7801e 0xcc430a8201039a 0x1c7c36f88f9066a) (w 0x222c271890b0e4e 0x9dc4c3846b057e 0x1ec4de80f701ea 0x47425d83c30082))) (q (q (w 0x186c40188810242 0x21fc0b5810d05ea 0xdec00d8e391eb6 0x3d62073c0e70052) (w 0x221a07ac3dd07ca 0x8e41218091181e 0x3d42728727039e 0x16c02e881910da)) (q (w 0x216c40188810046 0x12ec023861b1106 0x2ac4de80410246 0x1f9c01480e7015a) (w 0x21fc00d8e39193a 0x6e1bd816b1eb6 0x1a3436a8db112d5 0x3c8c3174029825a)))) (q (q (q (w 0x29c5fe40ab8c4e 0x24ec02a867e81cf 0x2d8429b40f58486 0x313c11b81df008e) (w 0x30a2090c1ad0b52 0x90c7a44123842e 0x85e0588138835b 0x11c30d87a9132e)) (q (w 0x59409a438d8486 0xe3406281388787 0x11c40c88310346 0xa940c38266871b) (w 0x1b54482898f1b0e 0xd5a0c3c2431276 0x30c21abc52b15ae 0x61c2d183a30ba2))) (q (q (w 0x2f466d86ad0d7e 0x263c11182a903ce 0x200c49d86d5120a 0x68c28e861b10b6) (w 0xfd6121805510da 0x23744fb850706ad 0x296436a86db03fe 0x62c377831b18f6)) (q (w 0x15466d865d0e5e 0x22321abc243009e 0x4a434686d50eb6 0x39f41ab8101017a) (w 0x1f241fa82c70582 0x22040d687a90036 0xbd430d885b1006 0x1f9c6bd88310346))))) (q (q (q (q (w 0x2f61bd8819071a 0x1ea21abc0a71755 0x4d40588167132e 0x61a1c6c61b0272) (w 0x61e33186ad0d7e 0x90c023838d1af5 0x1ea40588996871b 0x186c0b483c3026e)) (q (w 0x222c4d98b828787 0x5c4280846b094a 0x6b443687a907fe 0xe341e187e700aa) (w 0x11c05e887f0486 0x20c40d180a70c36 0x40c5a540bd9032 0x200c3f38d610256))) (q (q (w 0x3274418861b10b6 0x6c3e4831b0cbe 0xb0435b87a90d26 0x89c4e882c9058e) (w 0x200c44082430c4a 0x20c40d1851d0c36 0x8200dc0bd1032 0x3cb435c81d30706)) (q (w 0x89c35b867b07de 0xb04312438d848a 0x2744124831b0316 0x1b5430d88031102) (w 0x198c1228227120a 0x26c42d88030206 0x89c35b86931eaa 0x91405e8d610346)))) (q (q (q (w 0x147440c801b0f12 0x9263f388310c36 0xfbc43f816d1925 0x27444d9802f07ba) (w 0x345412487c90c4a 0x200c44087e71ac2 0x1474441861b10b6 0x89c35b86930cf6)) (q (w 0x68c00d8789048a 0xbe05e88191062 0x186c65b81670265 0x1bb2124c0b11032) (w 0x37c21c838d0cea 0x2a4c35c84e50706 0x21fc1f78f271e5a 0x186c42d88810492))) (q (q (w 0x1b5435b89730cf6 0x1e241228227120a 0x81a124c8190346 0x1dc0e983830872) (w 0x2a4c35c85b509ca 0x19ec1f78f271e5a 0x24143a686b712e6 0x18ba0e9c245044e)) (q (w 0x14ec29e888b192e 0x68c44180a70d72 0x68c0e9887f048a 0x2204401885b0c36) (w 0xfa41ab886c83a7 0xaa4155827903a6 0x1acc4c0802f0492 0x6c3c48245044e))))))))) (q (q (q (q (q (q (q (q (w 0x206441881a3017a 0xbe07388848037 0xfbc272401b8036 0x39e2518ee2817b) (w 0x206441881a3005d 0xcc04e8186805f 0x189411182a50552 0x18c4482898f005e)) (q (w 0x2234121893b0daa 0x200c40c801b057e 0xbd4418861b10b6 0x29c552401b86f6) (w 0x25cc05e401b8036 0x61e0e68748805f 0x386a0e9c25f1309 0x14ec47e420782da))) (q (q (w 0x9262e585c50472 0x37d218dc9471739 0x1ba435e43578cea 0x149c04e82670a0e) (w 0xe360d182a50552 0x6c443859919c9 0xf0e61480348037 0xfd619283230331)) (q (w 0x1bb2254ca7109f9 0x20e22e2c46d08e6 0x2b1a33fc83f146e 0x139a35ec6d50ebe) (w 0x18d441546e988ee 0x1e260328c6a8e93 0x2fc23b8c7710e4d 0x38bc22b8341083e)))) (q (q (q (w 0x139c38d89d31346 0xa1450b434186aa 0x25407181cb0402 0x29c20e5c0e5066a) (w 0xe1c52542018812 0x29f2142c3d707b2 0x224a1eccacd1ace 0x84472a441f829a)) (q (w 0xc2414a8231195a 0x16940f98f39036a 0x72e0e583309007 0x3c3a40cc8e30661) (w 0x7cc401830b0b4a 0x118e231862e9007 0x2c0a40ec2cb10a9 0x20c61d183ff0c9a))) (q (q (w 0x136c58880e714b5 0x220626684b490ff 0x1f5a418c83110fd 0xc9c4ff487f8282) (w 0x108a441c83d0fe6 0x238e22d845d0862 0x24521c0c58f0701 0xbec50f466b8cd6)) (q (w 0x369c19948f392b6 0x23cc17c830111fb 0x1445a5494b80aa 0x2616121894a92cf) (w 0x3b7a4c3cf3b0b69 0x19ac63d49b38976 0x285e11b80348cd7 0x2a22511caa50069))))) (q (q (q (q (w 0x168c4694a3782da 0xd147734a5b8746 0x29fe0f3897e94fb 0x105c544c1cf0e4d) (w 0x1042549c0550486 0x11ec75744118592 0x73c3808c38958f 0x228c433880b00aa)) (q (w 0xb2c51a4ad7864e 0x2b8e1218eb4946b 0x139c1bc83570389 0x89c1e7807909ca) (w 0x24144e9867912e6 0xf9c36a86db0dba 0x17542ec8718838b 0x2d8c3588eb086af))) (q (q (w 0x176629e873686f3 0x3d437b803b0735 0xf865608d7307c2 0x3caa38cc2c90551) (w 0xcd436a89d307c2 0x9a415b43e18486 0x90c6d54b6185ba 0x3c6c4ff4b978472)) (q (w 0x16642e54bf18186 0x12d451084b89863 0x90404887969443 0x32ac43e4c6b8472) (w 0xd1c1c88e28996f 0x9a413784630aca 0x336e12881988acb 0x339613481a916e2)))) (q (q (q (w 0x3c526b0ca4f1e05 0x1fa26bdc3550292 0x35fe72987ab028e 0x22343dc8d031e29) (w 0xf1c44c87f71cca 0x367e6e28dc69b27 0x110c216843f0c55 0x9bc13484438966)) (q (w 0xabc06580d71b3e 0x11dc72b8e709b3f 0x278c7088a331bba 0x367c32880a71ca6) (w 0xabc69a80b104de 0x34400b80d70196 0x367c1378af69b3f 0xabc69a82b11b5a))) (q (q (w 0x2bde33285c48563 0x2c1c5be816f1b09 0x1d2c1584b7d8ca6 0x158436884429b0b) (w 0x35c5fe84630aca 0x3614535826f04d2 0xabc158865313e6 0x9a6158865317d6)) (q (w 0x1f443c7831f0d35 0x37c419942af916a 0x1f1c3ad887c8563 0x22ea231c8770887) (w 0x276c6b945658486 0x1543f749db9bbe 0x330468788929b0b 0x367e10883089983)))))) (q (q (q (q (q (w 0x3cf26d3c1f31d25 0x3cc43fb4db184d6 0x22d26e2c8570fb2 0x374e4278dc78c66) (w 0x28063298c711401 0x25a60ca89690405 0x2f826f8c3e9079d 0x28440cc437d86fa)) (q (w 0x12943174e0f83ae 0x116a708c2e50ca6 0x38a623b8e1b8176 0xfdc2d1879f166d) (w 0x9a613482ba8f3f 0x2cde3e383251a55 0xafc16e8b091a3a 0x21f428f8af31616))) (q (q (w 0x2c6c437886d08ea 0x38be5f5865110f6 0x2c454385791649 0x38de0ad81af1506) (w 0x147c71b8a1105e5 0x11d471787a71616 0x21ec58d886f10da 0x297a717cbeb0ca2)) (q (w 0x9bc06b82bd0856 0x12ec5ef4a5f9c5e 0x38de07988909c5f 0x28ca6b8c6df1ae1) (w 0x5c5414e39801e 0x445194e558032 0x39a471c8a829cd3 0x297e52f8e399caa)))) (q (q (q (w 0x21ea733c0111ccd 0x25141718875158e 0x30f4508820b1a9e 0x51c4988035150e) (w 0x3443d3886d0fca 0x9bc54180cb01ae 0x21dc7338b0b1caa 0x2b544738eb0928b)) (q (w 0xa66641829903ce 0x346418685031891 0x14f414c8d4f1a56 0x90c43a82bf10f6) (w 0x1fe45848b368533 0x21bc6a78c5910fa 0x194c16f862305ca 0x2c2c15f8e550532))) (q (q (w 0xd40d7819b10ee 0x38e44a281bb036a 0x3b2c3f2429994be 0x383c68e86a091cf) (w 0x75c1378a870416 0x9bc15e82b7052a 0xc9450a46a1987a 0x1a824a2c26f0326)) (q (w 0x34947a74ac781a2 0x1b5423d89a31326 0xb8c0a3832f10f6 0x1f943d3886d0486) (w 0x168c15f88771a9e 0xa542d28b0b006a 0x2b1c58580cb01ae 0x193c52f830d128a))))) (q (q (q (q (w 0xa5661e86a10532 0x24ea14cc05515c5 0x1540e7494598fa 0x9a613482b494bf) (w 0x301a563c0670271 0x9a259bc34f1822 0xd2624c1af05c6 0x16742af4c59836a)) (q (w 0x31f636a83308abf 0x1a12107c519041d 0xc408787fd1086 0x4b404a80e305f6) (w 0x1b7c34a86830662 0x51c55784590e26 0x1684610410f8172 0x30862ce8c2e955f))) (q (q (w 0x2fba617c6511935 0x1664240425b84b6 0x13560b784d48903 0x3c5a2cac6510b29) (w 0x19541034bef8b32 0x20c60b88830840f 0x369a208c1470821 0x31c460d41238246)) (q (w 0x36609280d89837 0x61a636c14118d9 0xd1c01641878a1e 0x326e0b58f46805b) (w 0x702368cc710da1 0x53454941c182f6 0xf6624a83d89527 0x4da0e2c04d0389)))) (q (q (q (w 0x1841ea8169002e 0x1694119406187fe 0xd2453e413783e6 0xf560a58f088467) (w 0x9d2016c40d0059 0x5540e242758722 0x12412088fc82ab 0x23f624c8150838b)) (q (w 0x144e22c85130c25 0x352a53ec3991195 0x3322692c5ab00d2 0x25c2fe4cc9818a) (w 0x38c153827d087a 0x11ec05d82cf1456 0x1d7c38986cd0d06 0x11d448540979346))) (q (q (w 0x43e23d810e81c7 0x1f7a13ecf2f0259 0x8ec0c3443d8596 0x34ca695c2d30bfb) (w 0xc458e4d338186 0x27fc58b86ff062e 0x1b7c34a86cd0662 0x352e10f8d76862f)) (q (w 0x315a6a7c17701f9 0xb3c4854e39925e 0x1fbc6a089ea9cd3 0x39c63f387f50fe2) (w 0x1e42739ced90fed 0xd544ed4e93809a 0x23746eb85249d6b 0x3b6623b8adc9d97))))))) (q (q (q (q (q (q (w 0x1fd2759ceb31091 0x224276fc7e91e6a 0xb6442a4ec19d82 0x374401a4ee38f46) (w 0x2c8e0ea8b229dcf 0x329c01a81ed046d 0x1547734f03808e 0x1fc2773c0471e06)) (q (w 0x10f43fa441f883e 0x207640e882a887b 0x3c0e41d82cb1171 0x3c263f78a6f0fe9) (w 0x343e1e68adf1a1d 0x2bd436e863f005d 0x1fa2017c24d0666 0x396c75747638ec6))) (q (q (w 0x21d443b87a710f6 0x1fc402a88769cb7 0x3c56167890c9e1f 0x27943e1831f10ad) (w 0x336e12a8cda93cb 0x28c278bc161173d 0x2a7c1d183f71312 0x15ec10785829463)) (q (w 0x45608a82aa841f 0x1fba72cce5910ed 0x2d0278dc8390186 0x6ac01a4b418176) (w 0x13de27b88408357 0x3932791c04d1445 0x19442ca840d1b96 0x16562cc855b068e)))) (q (q (q (w 0x2344223839d09ad 0x1ca21ceca71128e 0xd2223cdd31bae 0x394427047298b4a) (w 0x2ec3d84dcb89c6 0x394653984591072 0x1e2a796c42b14c1 0x3cbe71587cb02a6)) (q (w 0x3d02700ce010bc9 0x3452798c0b101fa 0x139407d8cc102c2 0xadc798813b022e) (w 0x106c2f1845d0162 0x18cc74141178976 0x138c660816b0f72 0xdec09d84e51546))) (q (q (w 0x1ee431987a29e63 0x3cee0ad8aa29e6b 0x9c679d82711e69 0x3cd279ec0cb01f9) (w 0x3cc41388f3d1e76 0x1c6c38881170bd2 0x140c2928ecb0e72 0x194c07984d71c02)) (q (w 0x306425d862b0c9a 0xe4429d8347068a 0x2a7c6eb8dd3072a 0x35a41bd8389071e) (w 0x20ba079c5571c46 0x32541cc883b1196 0x106c0cd85b10972 0x116c22b85290172))))) (q (q (q (q (w 0x274c4d188dd1c52 0x12ec23b8f3b0e36 0x375c6e9853b1832 0xdec1c4838f153e) (w 0x3cd471185571ad2 0x117420d8c5e822f 0x314459f42719c46 0x16c2138c6eb04e2)) (q (w 0x238c78380a3162e 0x26fc1f487030f06 0x314434a897d1642 0x141c292873b0e72) (w 0x214442282710e5e 0xdc471185d11096 0x16c2315c45d09ee 0x2c8409e83e91e32))) (q (q (w 0x1ce4628869512fa 0x1cbc28385250e76 0x22ec43e87d904e2 0x11c431586331156) (w 0x388c2e8868708b6 0x13dc05d813b06e2 0x12bc2f6413d86f6 0x16941538a2704be)) (q (w 0x1cc433380350586 0x143428381a10346 0x233c29285290a06 0x1c4c38786cd1246) (w 0x174427b80bb027a 0x13341bd8c191c46 0x16c40cd8c94827b 0x1a5449180d90a52)))) (q (q (q (w 0x374c29d87130e1e 0xe241c78a9f1bae 0xd42ab8d6906f6 0xb0e7118617154a) (w 0x7c34082d101c1 0x5cc06c806f0d1e 0x238c04c8c950b62 0x1cc433386730e0e)) (q (w 0x141c0cd819f0e5e 0x233c29285290a1a 0x3cd41b88e230ba2 0x328a04cc45d0276) (w 0x293c070c2b11966 0x118c06c85b102d2 0x237436f86950e9a 0x14ec16180990e76))) (q (q (w 0xe2454f8dd71ba6 0x7dc2ab8d6906f6 0x4ec2b086011c9a 0xd41c783910a02) (w 0x2667118617154a 0x1b7c3a680e108c5 0x66c294873b11ba 0x16c40b48a4f0576)) (q (w 0xd404c80b10172 0x140409d813d154a 0x3cd408b8805099a 0x374c1c8853b1832) (w 0xe241c78a9f1bae 0x185c2ab8d6906f6 0x3cc3008e4d03ee 0x1e0a04cc5611c46)))))) (q (q (q (q (q (w 0x35840958df10602 0x1a544be84630562 0x1cec39c86df0cde 0x36665385b1149e) (w 0x117422d8431090d 0x1c5407d80b10586 0x1494283872f015e 0x39c0b3813b01b2)) (q (w 0x182426c84cd0a02 0xdc41a38c190ba2 0x374c1ca83910a76 0xe241c78a9f1bae) (w 0x18042ab8d6906f6 0x2a9401a809901b6 0x36671180f30c2e 0x1b9c5278a8909c9))) (q (q (w 0x5ac79e40e19982 0x233c292850d01c2 0x32ac75f40e1919a 0x2c4096845b09be) (w 0x1c444b98f3101fa 0x1cec39c869512fa 0xdec2d88dfb01c2 0x36426b8ec3100a)) (q (w 0x306425d8aa5006a 0xe4429d8347068a 0x2a7c6eb8dd3072a 0x35a41bd8389071e) (w 0x3cc30b8e230aae 0x280c22e40d98132 0x57c06280fc81c3 0xd1c1a2896d09ae)))) (q (q (q (w 0x9e44258660822f 0x11740be83010146 0x1c44114812f0556 0x72433786950d9a) (w 0x14a46a9873b0e72 0x30c0d18dfb0e6e 0x31441a140a38b62 0x18cc45588bb10fa)) (q (w 0x1c1438486c104ce 0xaac13c80a511c6 0x10c439d86cd1aee 0x1ce4388845d08b6) (w 0x98415340a58186 0x21f4138818b0582 0x10c427b86331176 0x2012097c45d08b6))) (q (q (w 0x2c843c183e501ce 0x21444228aa712ba 0x10c41b8812f10ae 0x212a097c45d08b6) (w 0x4ba09ec8ab0c66 0x1d34366897d0342 0x3b2c39d8739014a 0x9c439785070a4a)) (q (w 0x203c45d887d014b 0xdc409e8e230ba2 0x117422d84311ba6 0x4be27b80c31bae) (w 0x1ff442880a51089 0x116c218812f0c66 0x388c2e8845d0d0e 0x375c6e98371027a))))) (q (q (q (q (w 0x2961bd84f70186 0x140c10784af18bd 0x29438789230a4a 0x16c405180350b4a) (w 0x26406c84f7022e 0x180430b8e4d03ee 0x2a7c1bd8dd701e6 0xe542b08d691ba6)) (q (w 0xe442ab838f0712 0x306471185d10a76 0x14242928dd28133 0x56c79a40a38a06) (w 0xdec24a88c2814b 0x388c1a889011bae 0x53478885b081b3 0x1c6c27280a501e7))) (q (q (w 0x22ec1f283cf13a6 0x3cc7594117900a 0xf3c4e9871b09ca 0x45c319885107ca) (w 0x4d42d840f3900a 0x16d208bc13b029a 0x14ac10f83330c82 0x232c1cc8a270a06)) (q (w 0x1b7c4e988dd13ee 0x105c393871b0e42 0x215c42883e5022e 0x2c32097c0470976) (w 0x1c6c4e988cb0732 0x18cc45d8117082e 0x83e02384bb025e 0x3cc1078bdd1ba5)))) (q (q (q (w 0x1934329880509ae 0x12ec711862f0c5a 0x3641a383451832 0x327a107ce190132) (w 0xdec5a0821f87ca 0x128424a8f35100a 0x306425d820f094e 0x83e70c809901b2)) (q (w 0x4e41cc804707a1 0x2e420d85b10972 0x268c22d84570162 0x3cd41bd871b13a6) (w 0x11ac25384951b96 0x177c55f852a84c3 0x232c1cc8a270a06 0x139438d89d311ba))) (q (q (w 0x18cc45d83e5022e 0x306425d8e23025e 0x14245ff4117808e 0x193407981171ba6) (w 0x135c130862f0c5a 0x306425d8e23100a 0x26406c8347068a 0x3ce10784f71c32)) (q (w 0x45e53586530c5d 0x2ec431685dd16b5 0x26408b80f31e6e 0x306471183450692) (w 0x14544a38a208133 0x3ce2d183a3144e 0x306407983bb0efd 0x159418940f38132)))))))) (q (q (q (q (q (q (q (w 0x1964140865e825f 0x4a402881130126 0x4f42d88dc5020a 0x18cc3ec880f10d6) (w 0xb2468684f68127 0x24c089cc9d1e6a 0x1b7c34a868b0662 0x92c12387270f2e)) (q (w 0xc4c01a8417049a 0x1f64097815713ca 0x12ec31988ad128e 0x306464f83e50132) (w 0x24e0798e19100a 0xbc01a81130f05 0x44e42b8c9f0eb6 0x4be2c4823d0b69))) (q (q (w 0x1b7c3e183e50225 0x2af464f84170e4e 0x1c9c36f87c310ae 0x44e4f28c9f082e) (w 0x83e08181010cc5 0x83c60689670255 0x83e160818b0cbe 0x1ff409e8a931445)) (q (w 0x16c470c88051086 0x83c11084f6847b 0x8e41258247006a 0x27941998a930662) (w 0x1a5408985b1047a 0x4f420b87270dbe 0x38644028c9f07ca 0x55c3e188430ffa)))) (q (q (q (w 0x24c42689470f86 0x306425d880501e6 0xf7453240938132 0x25cc20b84e510fa) (w 0x55c4f283310dba 0x1f6460c8c9f0976 0x24c15f8805128e 0x3ce31988ad14e2)) (q (w 0x1daa089c0e9140d 0xc341088d4d008e 0x90c0d18113023a 0xac0208677006a) (w 0x16c43cb89c109ee 0x57417482e505ce 0x327c09d80a5029a 0x16c208ec805057e))) (q (q (w 0x83e023805f0256 0x13dc05982e51e69 0x30340288b4b0cc6 0x6942d840518256) (w 0x197c3cb820f00a2 0xc44126824b0316 0xcd401a82fb061e 0x21ac09e8df30662)) (q (w 0xf9415f8633101e 0x105c39386950dbe 0x20143198c9f023a 0x374c2ab8bdc80a3) (w 0x12ec71184d700a2 0x2641a383451832 0x2ff2028ce1901e6 0x62e02880b38ca6))))) (q (q (q (q (w 0xd479183e919fd 0x3c1c55287971192 0x4fc5008796834b 0x16c479f813f8276) (w 0x327c530837b034a 0xd1c1a288ad1832 0x194c70c8099057e 0x13343ec80f30942)) (q (w 0x62c6e9863300a2 0x15cc32741a5895e 0x388c0d2876f0bda 0x14407986530132) (w 0x298c63e41a5895e 0x39c79a420f85ee 0x2e141078797016e 0x194c1a38633027e))) (q (q (w 0x37b2107c2ff0942 0x2a943cb803502a6 0xbdc10785b11e0e 0x327c1cc81a505fa) (w 0x386404c82bf1832 0x1f6407984a10ca6 0x6963198051099a 0xfa467f8a5506f5)) (q (w 0x1e5c01a82451e46 0x327c7118f07154a 0x194c70c86331832 0x374c07980510942) (w 0xdea0d2c1a50316 0x83e1a88dd71186 0x39c79a89e50659 0x41409f8b510f2e)))) (q (q (q (w 0x306464f81a50b62 0x1f643298e19068e 0x62c1078633099a 0x388c07980510942) (w 0x1e5c7918df0827f 0x16c436a8f0713a6 0xd40a789851c1a 0x13dc1728aa51e6a)) (q (w 0x1f640c5820f027e 0x14426686530942 0x306464f8e231c32 0x3cc04c82bf0c66) (w 0x4fe3298baa80a3 0xfac57b418b80a2 0x139427181070212 0x1b7434689730256))) (q (q (w 0x18c3cb41a58daa 0x24ec19a8035049a 0x203c435813d034a 0xdec02382bf0c66) (w 0x69403385b0834b 0x62c40284d7023a 0x234c5c8835b1ba6 0x1441d185a31e6e)) (q (w 0x3cc1a283470132 0x327c25d8e230c66 0x125410740519832 0x274c65583cf06f6) (w 0x38641f284170e36 0x327c711804700ce 0x3b4409a40f38a3a 0x105c39386df066a)))))) (q (q (q (q (q (w 0x47452d8844823b 0x3641cc8b52823b 0x105c2ab8b910e36 0x19c0798e191ba6) (w 0x388c2688947023a 0x213460c8c9f0976 0x24c15f880500a2 0x386457d841681e7)) (q (w 0x327c033811d90ae 0xf7457d84e48317 0x14442b84bb066e 0x47404982bf100a) (w 0x12ec07987c30316 0x20140288c19193e 0x3da079c093057e 0x1e0c0158113018a))) (q (q (w 0x251c052815d094e 0x3cc09d81570f86 0x24c4028051109a 0x356c48b8aa281e7) (w 0x2d7413e411386f6 0x388c215835b1c32 0x10ac53080b1092a 0x327c25d8e230226)) (q (w 0x3cc2d8814d1832 0x21344a384d1100a 0x542089cf3500a2 0x21344a38e23092a) (w 0xc40e5411d80a2 0x1b7c34a86831566 0x356c7418aa30e4e 0x3cd4089811d06f6)))) (q (q (q (w 0xafc42187fd027a 0x3cc40285b1029a 0x44e02884bb0126 0xc6412580a10cc1) (w 0x1b341988335054e 0xf7419b40a18dbe 0x62e20b84e5108a 0x1c9c34a80a10251)) (q (w 0x4741bd80c30316 0x4f471185d1008e 0x53415f88570ffa 0x327c07988050b62) (w 0x13dc02884bb1832 0xba472681f705ca 0x286049811305ce 0x4b41bd80b11e59))) (q (q (w 0x18c3c1411d93fe 0x2f40c58035108a 0x1b5438d893b082e 0x13dc050811d0d1a) (w 0x388c268811305ca 0x213460c8c9f0976 0x3cc2d8814d057e 0x18e02888050126)) (q (w 0x215c050c6d51579 0x3cc2d8814d057e 0x18c3e188050126 0xe8452a411380a2) (w 0x6964ff811d06f6 0x359c27b82e51ab5 0x4b405881a5041f 0x16c40a6884d1c46))))) (q (q (q (q (w 0x144402809301e6 0x62a089c1130d1a 0x1f0c089804715f6 0x3cc2d8814d00c6) (w 0x12ec4028093057e 0x14442b8c19193e 0x296c6fd8a2280c7 0x83a049c653008e)) (q (w 0x388c096811d0162 0x132c04c80930b62 0x144031884d14e2 0x32cc29d80d88127) (w 0x282079ce191be2 0x1f0c42b80930d1a 0x29c404c82bf099a 0x24e028884d00c6))) (q (q (w 0xe3c06c803f1be1 0x194c3fe813d0a02 0xfa401a82450f86 0x27dc07940a19c32) (w 0x4f455e803f0db6 0x9143e188570ffa 0x38641f48aa5006a 0x3c8c3298f070f06)) (q (w 0x3c1c3c18bab1c32 0x133460c8c9f0126 0xafc2658a6b0ca6 0x21340318a710132) (w 0x54c3c1409380a2 0x1f0c049813b1402 0x133426584c914d6 0x146028884d00c6)))) (q (q (q (w 0x156c2ca86010c4d 0x65472640639c46 0x33da049c1970322 0x2a1422340999c42) (w 0xe8402884b481e7 0x12aa089c093182e 0x3cdc145834f12e2 0x2ca4036411d8b46)) (q (w 0x36d4511406d8c02 0x1c3c6a3892309ee 0x374c29d8a730c52 0x1b42818509088e) (w 0x12ac3298b390836 0x180423583450696 0x11440c9811d1c32 0x62e71180930226))) (q (q (w 0x7c0e386750e89 0x139c072835307ce 0x18a415f80a519c2 0x28c295853b0342) (w 0x268c34189230e36 0x2ec71487130e1e 0x3cd4235813d0c12 0x375c6e98e190c02)) (q (w 0x44c228811d179a 0x24c0c58a6b100a 0x7e711806d0a06 0x2cf46a3841b01e5) (w 0x1b4281801f09ee 0x62c5e6860108d6 0x388c0898193023a 0x13da00fc4510126))))))) (q (w 0x2b0c05880bb19ea 0x188c64f80a507ca 0x375c402801f0ca2 0x38640c58bcd14d6) (w 0x11ac0498e23023a 0x7e22881131e6a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652362),(13,14362787926),(15,1121515616710598743),(20,67128042176668045927097068318628167694),(22,72845750544066088493457553),(23,37783101264010968415076369),(26,1425454),(30,703177750375228977241928114187),(31,55663714483390752961172293204201054222),(40,16711917754),(43,13097638680886774136866),(48,1013423729169129617),(49,77380440019371245480394897),(73,1876154),(74,708186330525489717430808944659),(75,6957173539756478022558477596229657),(76,7600896307070373601296),(80,22747128358835208077455458616312491926199134724110),(82,102264782725153),(83,17248731222),(84,141299459285046),(85,77380439978838847558844568),(89,16711999713),(94,12987016787981905428497),(100,968361341327909006),(108,9187523497084094726215),(112,1540342129074159638),(113,36574286124867380379582496),(115,1153045213155106961),(120,64987511270063823201181838),(122,34155069241904340769439775),(124,4543794596931363035288839541391504),(133,34457485285851971472023562),(135,56219515116004345651650585),(137,136903761805465),(138,26297162157928486757777430),(139,9187523509180333392056),(142,1026940026415079576),(144,100953829121806994521063503),(145,124257364730029),(151,13577366650331427364909),(155,102816149790862),(158,1523813),(159,16711950543),(161,1008893188419584033),(162,36573216146123571549315086),(168,16309223639),(170,53337301812014360908795231627752177681),(194,14351864159359312584731),(195,277330306866150144393750085666),(196,2535581004225035443403865492676622),(211,1324114369164148775),(212,1085468127255675049),(213,11342766126),(214,4169211884478937686041),(217,1071983720075436201),(222,1080994767620759722),(224,123624471534807939987857440),(226,2213820975621899239441),(229,29233222134314316329596796922178171858345584148490),(231,8782530966338077492384473463119886),(233,1396214301983711287),(236,77682634576291403742503087),(245,1342104577746755594),(256,1085492869623161041),(257,1121528813870252205),(259,1085492869622636697),(260,8929057396574412693618),(265,29319698112930490037305361),(267,10671472663),(268,15906078861),(269,1085470326144606353),(271,1080966171660525647),(277,8707800065326412341423),(281,14430052505),(292,5192893617573557248911475242106912),(301,8892371075658583056529),(305,131957369094346),(307,11289920815357093109778),(308,1121499123901980838),(314,5030636817228774789258891844960406),(318,279803768244540444497489870862),(321,931043344219167655751412547668),(322,71939498977782876071387278),(324,1720413),(325,14564368591),(328,116560246309013),(329,633900564675690833456655655079),(330,133603213631566),(332,56523849616824346274431007),(343,69518990660566599514447894),(344,11806997156854105505824),(345,6973693518111768363158),(348,108505704541429080116363312),(354,133606166216734),(358,123708951093393),(365,2434136757675242939008448914014232),(375,1071983720075485359),(376,1441182670238515217),(395,71946777681974904163101240706308759581),(397,125358218739869),(400,2515266397298923014271456770277404),(403,16241279009),(404,133605092712623),(411,13960339598),(416,18943588268311194510422012578941386784),(425,3579060206902842753046),(427,4464630027627306311705),(428,1468229559387750471),(432,15101190349),(442,1121530463808970936),(444,34154183757653657017122841),(445,14362820694),(446,297137347494756763937762803746),(448,9187564041576107335885),(454,59489240640633882158943991383558881327),(461,181424519471114),(462,633898146676441621714582577352),(471,1504253408134668358),(474,1026941675883888849),(476,1080994767620636842),(478,9150422813659485626426),(479,53199082463666751791022216),(481,12617998382),(482,16309362903),(484,132505044361386),(490,4169319975817327067153),(492,75264450841616826060316822),(496,2292107900897482913690633613082655),(502,614090803816416128956676489358),(506,1026924631440031901),(507,1026944424327389391),(513,1085492869623087313),(515,72845344589573134576918664),(520,247724369865023502),(522,1080987069898670224),(523,12987016787981905813536),(524,1080987070167130256),(527,1080987066475348001),(529,1522279351851835410),(539,1441220603456782365),(542,1116992773749678110),(545,96721666330352371823403040),(547,569514684613642303519270297682),(548,9445818464106940342321),(550,1121521666642092234),(551,73752592536779443454320793),(554,100948589850123809736286222),(576,16174915754),(580,1026944424662982860),(582,1026940026482163865),(596,9445759910163886178464),(598,77380403053824404779958424),(603,14765604947),(606,123315045737123898500644930),(611,307039356319737415769300418588),(618,1013422626637512849),(621,9445746394416597434513),(622,1071980969685631150),(628,132506319167658),(635,12483739702),(642,37480722217142522764345388),(643,23757471843),(645,16242229475),(649,511841506800300719987525046715560516452374),(655,1117026313418793143),(656,12987052816778052313120),(664,133056142303399),(675,544988887400284185),(676,122408351372412926619615298),(677,13282160193960348811304),(678,13282196222757367775272),(679,13282196226605859799080),(684,1121523314097250473),(687,8892357580805170086086),(689,1117024664621465777),(690,131949717233711),(691,1117020816129196200),(692,1117024664621220008),(693,1695837),(703,133605965439191),(704,19949416044135957076860946),(709,16309256405),(710,9150675054829426393177),(713,1089983823323029677),(714,9187564026730955309201),(715,131957301805228),(727,118761685909711),(728,12483543070),(732,77379665184062552889598097),(734,9445759910159926370449),(735,127005942538393),(738,123314123386405015691821122),(739,633898146676410092668027535520),(747,93696068076206599713513494),(748,299615645461810701747874029590),(763,97020909219052508233990176),(766,277330306866150144393750110242),(770,1103498469489172659),(771,1117026313418735794),(773,12323339334091253866510),(781,14362001441),(782,12618009843415447429145),(786,4169216388078565064718),(795,307043587818360484003345612858),(802,7627097172625338603273428251639856),(804,1089933789302071357),(812,1751936541212688394),(813,1071971074416238734),(814,1769950939722170378),(815,14315123789751604543522),(817,1823994135250616330),(818,1842008533760098314),(819,15089887040847405711394),(820,1089970077414260850),(821,34156139337725794039750688),(822,1932097572630560800),(823,3547439),(828,3481873),(829,3514641),(830,3547409),(831,931005871429744064899861381174),(832,3449113),(833,3547417),(834,19949415999091713996111882),(835,188030850195478),(836,3416349),(838,3383583),(841,3514655),(842,3547423),(843,14499591230488700059682),(844,14647165183078376472610),(845,270241818246037521),(846,14499591248083033849922),(847,224308694499386),(848,133603213631638),(849,3186983),(850,8296213655892576140887563882962958),(852,3186987),(855,3350827),(856,2629935),(858,3481903),(860,34155991687194967395319822),(861,9150548930945954291766),(862,8356986654851164548142758256443417),(865,3187043),(866,1589801458478759958),(867,2548015),(870,3547447),(871,16309215382),(872,633900564675690833459138986184),(873,16107978959),(879,3547457),(880,1080963428250910864),(881,8412557571909225906326),(882,3252585),(883,123155906691105),(884,12986944724889504055321),(885,14942313105852063088706),(886,15052993570294320398402),(888,3187019),(890,1121529913046376658),(892,1802445),(894,134156727894231),(895,11437373169657520209951),(897,3187027),(901,15089733922307694649371),(902,1589788262728417294),(904,3514711),(907,16175087821),(908,1396146123604959254),(910,1085485721589465289),(913,309521583996816496009782427728),(914,100949475365906288218857546),(916,1957934),(917,133605092802710),(918,122408203798455938494070850),(921,34156139369264188121284678),(922,14430150866),(923,31435871654542306642878486),(928,27112915043),(932,102266796138550),(933,1843405),(936,4169432578454072852497),(937,26296202859679909463449614),(938,8855364996965891448886),(941,11806479219253095694365),(942,127007553347729),(944,1896081971361808440),(945,8265069173412978876431),(950,77380144812924220048933017),(952,1589803107813163037),(953,3416445),(954,1094477526137757862),(955,129757540376778),(964,118209245347999),(975,1026944424327372942),(1006,1117015867252736089),(1020,7896134288640320413774),(1025,1080966727188471920),(1026,15033909344),(1033,1117024664621359281),(1035,589328072213815675766747512998),(1036,2213861508018545573910),(1038,1116994974383554617),(1039,2535600817311215543840439949131810),(1040,3579064711051085217824),(1041,14429708430),(1043,1441220608355901472),(1044,118761685901462),(1048,1026944423991386257),(1059,8265105217604838694970),(1072,12987070831177165439005),(1087,1116978477548183583),(1088,15101149341),(1089,86447125146319662665621518),(1121,133605160050886),(1122,1639378441399271468),(1123,1639378441399312428),(1124,95667176218673),(1125,12322934001327489499206),(1128,125359158403281),(1130,1157538917245329550),(1131,1116971880479072305),(1132,4827674054678709585822030983446586),(1133,11142342353119804121105),(1134,3383655),(1135,2941249),(1136,2629919),(1137,103375628089502813068115986),(1138,26599578080260235488075790),(1139,927828394858102817),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,69518842983037269615321177),(1143,4464580488031405129753),(1144,871584749913088801011032358944),(1145,17833426938439130822205454),(1146,2941215),(1147,2066251526631850197006),(1148,3449209),(1149,932356185285451857),(1150,136905506873497),(1151,36574286196933771651383344),(1152,133606233923782),(1153,74962256325246109492125894),(1154,3383599),(1155,3088671),(1156,26599578134303431016497166),(1157,36574286124867380446691360),(1158,299615645461932311582263738393),(1159,36574286124865180886564896),(1160,1585320401054597151),(1161,77380144857964063808233641),(1162,13577312604388260962351),(1164,14765670607),(1165,3579060207452397428761),(1166,36573843430029008950460454),(1167,2535581007851665260734022372622370),(1168,4464634531776756580384),(1169,3481959),(1170,614090803816416130059610947782),(1171,133605428486346),(1172,125357883195549),(1173,71939498959765728715653262),(1174,3023183),(1175,1026937277300465809),(1176,102816082608270),(1177,307042076661049923723839471650),(1178,11142297321521979711530),(1179,1094477526137757846),(1180,71635164107590728847581198),(1181,1441214006924009504),(1182,14206428078128464511811598),(1183,1080949679992578107),(1184,8929233021562488823895),(1185,1026938926232289433),(1186,34154220687175000105730080),(1187,125359158263965),(1188,1153046864033218717),(1189,2914851302415557459999),(1190,1157552663086948527),(1191,9482639877615610110094),(1192,1013397337400287374),(1193,118209782210702),(1194,1396182408629731366),(1195,1117026313418776754),(1196,118211527385238),(1197,14508844018487257410519054),(1198,1657386792259280913),(1199,10551974489564368805902),(1200,102266998014131),(1201,111610899841052),(1202,8523422700980246069390),(1204,9187573055923462873261),(1205,2213825479221526577166),(1207,1085491219751624864),(1208,130856984895693),(1209,3514721),(1210,11843318655411913613344),(1211,1445708812874547232),(1212,3481935),(1213,1085491219751575712),(1214,3514703),(1215,24181431311148993462222862),(1216,3449143),(1217,1292586425543950368),(1218,4169319977467668332575),(1219,34156139261164601313984526),(1220,1026944424931369167),(1221,1040449725382910154),(1222,151046518514938761147261861910),(1223,3383607),(1224,36574286156372784414244886),(1225,4464634531777025081376),(1226,2629943),(1227,2029358041783033077782),(1228,2810167),(1229,195611453197918226425913270294),(1230,3449175),(1231,2810143),(1232,26599578080260235488083990),(1233,3383639),(1234,3088727),(1235,10588822942266880737311),(1236,8781690624962771632329),(1237,96218006151321),(1238,23878056036510077672480790),(1239,2810191),(1240,14508844000472858901004302),(1241,547203653097566359689537773593),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,1117015865104793657),(1246,963869287847886934),(1247,14315123807345938333762),(1248,98967590600828),(1249,16309330098),(1250,11179235868758369755168),(1251,1589797059895279630),(1252,194067829227552),(1253,1071959527463968934),(1254,129755929600175),(1255,133606502359210),(1256,2213825487468333629454),(1257,3383631),(1258,29319698112943136232964110),(1259,34155733468823776454246414),(1260,1121524408642306150),(1261,23879015370789649801011222),(1262,2454431560583041301546289728946210),(1263,123709354033359),(1264,1040432130981970062),(1265,100617327722526),(1266,12483526717),(1267,1035930179346415677),(1268,130872971697813208642609166),(1269,13208413754460270542886),(1270,2066251526631850164238),(1271,8892375592454766067885),(1272,9445849990953465929901),(1273,140754200338616),(1274,8560262142083443261511),(1275,3481969),(1276,1914091971019407408),(1277,127008090284182),(1278,72846304000435343800713352),(1279,10551929453568162258958),(1282,680011),(1283,87421711753366),(1284,136351858475181),(1285,1026938926702100680),(1286,103366643761203),(1287,1071974922707353742),(1288,12550873269),(1289,16624574905800796888285198),(1290,102816418250908),(1291,1071950180943773742),(1292,1693488165703065656),(1293,13872496542762679066649),(1294,1116979576859156510),(1295,2213825487468602064910),(1296,123158994174108),(1297,2097198),(1298,136349642858551),(1299,1080994767621038282),(1300,1117015867454570701),(1301,13872496542762075086873),(1302,13208332681418425950255),(1303,113810192195737),(1304,1094500068877787334),(1305,13893157006),(1306,4464359791308229099552),(1307,9445746396615218012313),(1308,1508768004556062768),(1309,8412728726838752960665),(1310,34154183771167204275593238),(1311,2213861520664204410902),(1312,1071960626908471438),(1313,102816082632846),(1314,103366643802285),(1315,1085491220020134095),(1316,1693481561116835896),(1317,1026942225639629000),(1318,131953073455153),(1319,131951059410991),(1320,11208482958),(1321,13892903071),(1322,16309215434),(1323,3449191),(1324,2213825487468602114080),(1325,13893181582),(1326,968389380955103382),(1327,8782530970267750493429418411950111),(1328,8412710711340798935190),(1330,1704143),(1331,1080963428250878096),(1332,118211594543254),(1333,1121521666642092236),(1334,133056746307754),(1335,13872496542763753201720),(1336,125359426871496),(1337,12618036865563303231567),(1338,1153058408300879929),(1339,77380440032895240448442568),(1340,1292586425275514912),(1341,9445854495102983667924),(1342,12323339334091253866566),(1343,51684530623402246461054990),(1344,127248408177052279909048358),(1345,1094477526070509718),(1347,133603213631658),(1349,247605539200120032794440384522),(1350,8486186851289478258712),(1351,123705729622158),(1352,3579082729847909646368),(1353,2292159902540341516345996864667679),(1354,34156139337732942140399648),(1355,133605160050838),(1356,16712081646),(1357,16309305557),(1358,34155991763778153507848224),(1359,13960339654),(1360,15101214877),(1361,12986944727638752886809),(1362,2097327),(1363,13577366650333038239821),(1364,6715263390866586460175),(1365,14315123789751940145186),(1366,8486511180284925698087),(1367,133606233923750),(1368,1720525),(1370,1094498968359362743),(1371,1071983718934585510),(1372,134156727935186),(1373,16926990841650492131688462),(1374,1441220603993653277),(1376,8377647825138995449960361045000223),(1377,29319698144468883111936022),(1378,1026944424662892697),(1379,13892837526),(1380,29319698112917294823981070),(1381,100949475365900790123339790),(1382,128107534688406),(1383,932341341543014542),(1384,12987052816778589241376),(1385,1117015863494377505),(1386,1099011914909311159),(1387,599229474140420837865683279903),(1388,127008090284191),(1389,1589814654229102662),(1390,29319698112943136233275424),(1391,12322934001327489499150),(1392,26296202859679909463449626),(1393,6899883986426605600782),(1394,13577312604388730871887),(1395,1022632166377712273343293677590),(1396,130857387704425),(1397,8855509136350404755643),(1398,4462667441651053942844626660630668),(1399,136355885252797),(1400,4169432579003828666385),(1401,12282306713),(1402,4169450593402606714912),(1404,810742502202261534),(1406,133053457809578),(1407,10671472673),(1408,14497276114),(1409,130855844045002),(1410,1071974922908721354),(1411,1026944424931295389),(1412,563003285641297949),(1413,133603213639863),(1415,130855776895057),(1416,9445759910164154228881),(1417,101167352135847),(1418,130857051963435),(1419,10551929453568162258970),(1420,36574286156395326617550880),(1421,1974497),(1422,34456821090472030252523530),(1423,13208413754460270772294),(1424,6774572421017909044438524787998786),(1425,100617193595030),(1426,7452921503326864146454),(1427,8781690634856899731625),(1429,17181843631),(1430,1121528814205984849),(1431,9187568552323835429075),(1432,34155991763780352463994912),(1433,1085491218744606873),(1434,7302553929377092452842147573727270),(1435,9187505487634125914295),(1436,15101214925),(1437,1080992019110232231),(1441,55497297295262840561903855236347904066),(1442,1117026313418997970),(1443,8412683683694915084441),(1444,1089995918286594247),(1446,29319845686895725909377038),(1447,24181431311140196295327758),(1450,9445854496201219965081),(1451,4464580488581496635424),(1452,87421711728785),(1453,1720527),(1454,1720395),(1455,10551893412126692425745),(1456,842273747780182166),(1457,11806425144171730042905),(1458,127004197142558),(1459,12214755382),(1460,14430126223),(1461,23879015370781403396653070),(1462,17181843687),(1463,563003285641232413),(1464,1085464278964977830),(1465,15089999657227509891106),(1466,1310879),(1467,9187573055923462873301),(1468,10738720913),(1469,1153045213624901777),(1470,9187505493130878361745),(1471,1094498966815826037),(1472,1445722007819452472),(1473,36574175471422334782791712),(1475,127008023134391),(1476,77380439960829398596812960),(1477,130853696299178),(1478,100062068129825),(1479,1089973376687325334),(1480,1094506666350182602),(1481,1080994767620899018),(1482,118761685827607),(1483,1071947980309667889),(1484,1013428126947156118),(1485,2434166482744992868098160277864488),(1486,1802447),(1487,100616052662417),(1488,1654877),(1489,1585320400517685280),(1490,11843318655411645177888),(1491,127243907144476693860114454),(1492,87971601694743),(1493,2097359),(1494,1802315),(1495,14764630091),(1496,131956563632332),(1497,1121528814340202722),(1498,4169432579003828797472),(1499,130854434504879),(1500,118211594076303),(1501,136351656902713),(1502,931039717331005828323848421448),(1503,133055940870240),(1504,136351858450599),(1505,1441205211099496473),(1506,1094507216106086601),(1507,77379665184062556111175837),(1508,2908499),(1509,9150679562278284198098),(1510,1094501718346637516),(1511,17181761711),(1512,886453927976544622506295017512),(1513,12550815919),(1514,103375628089503363965288518),(1515,465561775529117575319551556915063255744546),(1516,1094505566838505638),(1517,14905419600110645796898),(1519,16309256407),(1520,297137347494716231541116469282),(1521,1441220608087490592),(1522,8781677118012179792014),(1523,4868332964280395761704454691864623),(1524,36573585126071830688751648),(1525,2097393),(1526,1089998115900416159),(1527,1153054009718292653),(1528,26297162157928485549760526),(1529,1504313881341321230),(1530,12550840490),(1531,1071983720075436198),(1532,1802323),(1533,1117026313419038930),(1534,2097383),(1535,1157552112995475639),(1536,1071983720075436191),(1537,16712081639),(1538,12987070842172886155296),(1539,118761685852343),(1540,100953275899622719740313679),(1541,12618090908207934595091),(1543,1085492868750647441),(1544,1121521666105204940),(1545,127008090284215),(1546,7600878300365559554063),(1547,1121521666105114777),(1548,2040049),(1549,9445854495102983708888),(1550,75264561580636860640370904),(1551,1121529364297220297),(1552,1085481323207401670),(1553,1441220604195176480),(1554,1071953480082858129),(1555,1967611635298214628990811881299983),(1556,12617998511),(1557,4564002723181297032928555589623839),(1558,75263602025646816876478609),(1559,9187564047075276095689),(1560,1153054011597390000),(1561,1612380482799722566),(1562,16309354727),(1563,1121529913046163637),(1564,1504323227190157326),(1565,125358352974024),(1566,133603280773303),(1567,1121529911972421813),(1568,761931),(1569,1544788004408262687),(1570,1071966124466585742),(1571,123705729720462),(1572,136901748514985),(1573,819754099772031030),(1574,9445746396615620690065),(1575,1040428282691272873),(1577,252227419736555537),(1578,8265118744350733107257),(1579,1071974922774503569),(1580,12282290222),(1581,4827785482278861670450123736801302),(1582,103915862720668),(1584,133605831139506),(1585,1094498968694898870),(1586,130872972157180921396854798),(1587,1040432681274695830),(1588,75264044999739703767072925),(1589,62870046208643027085697071),(1590,2176931990524217401358),(1591,118211795869846),(1592,140754200338648),(1593,8781690629910171271334),(1594,130857186222222),(1595,130857052004522),(1596,11031603344631304355874),(1597,1441214007192444960),(1599,616567892894588971334980010152),(1600,15168282794),(1601,102816753819818),(1602,130857387704463),(1603,279803768576604378913216659487),(1604,6973639401789924311054),(1605,118210788769881),(1606,82214666689007969913389064),(1607,1071983720075149463),(1608,16242098378),(1609,9187505493131415257245),(1611,136904500322521),(1612,127007553347743),(1613,75264524574524632911257745),(1614,10671562897),(1615,16107651184),(1616,13825065019),(1617,12483428368),(1618,711647911263723535),(1619,927828394320977935),(1620,1035914785915191329),(1621,12322888959833724805134),(1622,1071958427885191337),(1623,8892357587952868196564),(1624,255042247670909137507758366745),(1625,13577312602188029493265),(1626,12617969311018801094687),(1627,100952906554882888905129998),(1628,34155954681116278529400854),(1629,1071952930192801934),(1630,1071959527396843662),(1631,127558852591782),(1632,1080987069696835665),(1633,1013397337601654926),(1634,9150287705671201398812),(1635,72846562326920966499369136),(1636,11745353881),(1637,14429839519),(1638,1860030081779941390),(1639,14430036127),(1640,7600878270131204579382),(1641,8486321976872633163830),(1642,1302561),(1643,589315982623528591053628252190),(1644,96218677321873),(1645,1085492866602901679),(1646,1026944424327389329),(1647,130853696299159),(1648,12987016787981637378080),(1649,1026944424931434711),(1650,596756014607177867081553363110),(1651,1013431425616298014),(1652,13577348635934797389872),(1653,13577348635934797389871),(1654,26599578134329822517215302),(1655,100949106403997718168330257),(1656,72846340947976033335107729),(1657,1364638521352568854),(1659,927820696397815889),(1660,133606166700233),(1661,9445818456959310078097),(1662,871584748658485019619367772192),(1663,255041945181199821217651351566),(1664,108202698242195238399959087),(1665,1035941172315086919),(1666,74962256325246109491724454),(1667,1117019159747502185),(1668,100616052662425),(1669,8781713152855103619244),(1670,101167352111263),(1671,827011653689239581708784320526),(1672,1013406134097330321),(1673,1116991675178483832),(1674,963870386419859479),(1675,1085464278965002406),(1676,9482720952853525373111),(1677,8412728729038313152669),(1678,124806650757288),(1679,8412557571359201657000),(1680,8929151952371149840465),(1681,15089733908563597959195),(1682,113811266068649),(1683,8412557571358597644445),(1684,102816082608273),(1685,2454448892348718271444759934787618),(1686,13356171447),(1687,8412557571909225906343),(1688,13577853039091116277777),(1689,103366957998188231465033759),(1690,12349530255),(1691,1080994767620677802),(1692,1040432681274720431),(1693,761939),(1694,85772108693537),(1695,13208413754460270772262),(1696,8486430102296889712670),(1697,127004197232670),(1698,8375664084311025746090),(1700,111229957095180736140247088),(1701,767594758653188541517805117455),(1703,4543794596931363035288839541358728),(1704,8486430115490425069607),(1705,31435871654537908059422734),(1706,132506722296034),(1707,8929151952371149299727),(1708,963870386016215063),(1709,7896044219949998620695),(1710,74961665921321318558793817),(1711,1035926881885814886),(1713,9150620988537844391975),(1714,1085495069049110694),(1715,133605965357206),(1717,133605092892873),(1718,14497276047),(1719,279803768724178316658479456278),(1720,1950091627154636817),(1721,12322780866295170981919),(1722,100949106358957323512569887),(1723,11437373169657520111647),(1724,14508844018487257410486286),(1725,255044967790932804961032200217),(1726,130855441146029),(1727,123155906756641),(1728,1040432681274704047),(1729,9445854489053589069977),(1730,8486213898727913283599),(1731,91284893901607603404111910),(1732,1360130521329647633),(1733,1441218405239021600),(1734,1116992773615460380),(1735,1441218407722090521),(1736,4612231005115496464416),(1737,4665508870660845252996294051749920),(1738,1020159311048953521966351319072),(1739,12550791229),(1740,1441254696840265760),(1741,93998594706044732853125152),(1742,9187527987483609186358),(1743,102816216883370),(1744,133051376967708),(1745,6899906540715941797916),(1746,16644980856),(1747,129757540212911),(1748,12550758446),(1749,1071953479478657070),(1750,102815478431790),(1751,130855642554541),(1752,1094475326912929942),(1753,113260167282749),(1754,108202661326189092844003375),(1755,1602473784304346536324238242103311),(1756,102816082657436),(1757,71939425087195748766629916),(1758,11142045110595588571147),(1759,12987052816778924843040),(1760,130304812933276),(1761,10604142622),(1763,15435874363),(1764,819738704729284624),(1766,1121528812259319953),(1767,1071952930192629902),(1768,8781492448434943303822),(1769,15436562534),(1770,34155364385307570097881113),(1771,1035941176475836487),(1772,132506319282349),(1773,10201489432),(1774,16241590296),(1775,10551893420373096783894),(1776,86441406191725022686732313),(1777,8781474434036165386382),(1778,98967590600819),(1779,1445717610041507888),(1780,1085492866602901649),(1781,15369650290),(1782,2914855805465093472273),(1783,1116992772810154000),(1784,12322933991431280402446),(1785,34155733486838174024327200),(1786,123314123386407213708361757),(1787,36572035410396463296200718),(1788,15033327712),(1789,927843788423290895),(1790,16643981371),(1791,100616455241785),(1793,123314123386405014953541657),(1794,12986944727638753320992),(1795,11843201539279130247199),(1796,6825511497648914481166),(1797,29319661111355401872654367),(1798,11806997156850347401248),(1799,1026923531794219175),(1800,1121523865665069209),(1801,79173159100463),(1802,11843372698606636367901),(1803,8928926761944420720733),(1804,13825949774),(1805,12617969311017995788313),(1806,959354692097482892),(1807,55617266144289887205113992),(1809,1982650),(1810,127558852731046),(1811,65288783476248604570755222),(1813,85771571437601),(1814,9445854495651665453209),(1815,16309215325),(1816,13872514559909699452984),(1817,13872496536165609562167),(1818,13097638680887109738530),(1819,141302681043040),(1820,8781677118012515803281),(1821,1117005969499996217),(1822,9150404814659709632569),(1823,65289853400915678606860424),(1824,55916988558237004380626976),(1825,9187311809207024689182),(1826,1026919682966642856),(1827,931005871798895159290219675704),(1828,7969745628951496261768),(1829,7600896314764337471503),(1830,102266662387880),(1831,1982523),(1832,846820506821127387566534443087),(1833,86871619936289),(1834,133604018970807),(1835,279803768576604364068803043350),(1836,8855473096552094556231),(1837,5030631862445306618670890688569376),(1838,9150422813660022513722),(1839,810742502202146832),(1840,931002849152286721589407055928),(1841,1116976278793887833),(1842,963853891463290969),(1843,133603213631631),(1844,299616551934913580619228512281),(1845,8929151952371149709393),(1846,16644522104),(1847,13825368142),(1848,7261716728910819203424703360581662),(1849,711647914283884559),(1850,1153058409173926040),(1851,1040450275608486038),(1852,8781690634856765464745),(1853,810742502202245148),(1854,14362239062),(1855,19949416039627409244512279),(1856,8855139796093801996316),(1858,127005942538399),(1859,9150512881256066572303),(1860,15680196381248863199246),(1861,711654511353274393),(1862,8855509142399194996906),(1863,55500299371676765250809424672625123375),(1864,74962256293718160435437736),(1865,8855085735304879267855),(1866,1008923972597653593),(1867,16107069552),(1868,16643981427),(1869,100953275899579284265820174),(1870,9150593952648576835612),(1871,126456320385126),(1872,131953878524016),(1873,9150666047630171045977),(1874,136351925076083),(1875,279803768576640410460558196758),(1876,9150593984536695742522),(1877,589328374371474593181169139854),(1878,100949475365906288218857486),(1879,36574175471422334178689049),(1880,1360149213027319846),(1882,255041945144283810672975011862),(1883,124258706997422),(1884,932356186829086862),(1885,113262180851790),(1886,123155906789409),(1887,1008919576832491553),(1888,1035951070201561121),(1889,100615985537177),(1890,8929187968523784953945),(1891,13556752467),(1892,123155504037921),(1894,111230030769542853118722102),(1895,9445746396616224661657),(1897,15973785802),(1898,65289816399338940839149704),(1899,85771570913311),(1900,240186664709775268365698596889),(1901,86871888822305),(1902,9187573055923462799541),(1903,871584749322576784880501506073),(1904,13577348635934461648913),(1905,1116994972370288697),(1906,927828394321231905),(1907,4827723573488948525690526531575823),(1908,8892402596457726746766),(1909,16926990787607296603275286),(1910,8855364983771751915550),(1911,1441214007192518703),(1912,11807033199947459985440),(1913,85770228736031),(1914,1080963976328511545),(1915,8486322008206566809616),(1916,127008090284185),(1917,86441110935733452277014553),(1918,15827815375333176762400),(1919,121509793718447),(1920,1035914782559182865),(1921,1117024661197946937),(1922,8855473083357954695207),(1923,9445746394416194773137),(1924,931005871429635980159749652510),(1925,86871888756769),(1926,1008906382692761633),(1927,8855364983772758269967),(1928,10671595673),(1929,1071953479747092526),(1930,299615645461932311582196629529),(1931,100615985537169),(1933,8486322015906839584791),(1934,255039526407083772286255489046),(1935,10551893412126692392977),(1936,12359674331350228451345),(1937,140742790094863),(1938,1040432681274703918),(1939,15200626076826045120544),(1940,118761685901495),(1941,12322785372643577421855),(1943,123155772473377),(1945,125359426838681),(1946,12483493912),(1947,14564319433),(1948,101167352111254),(1953,77379665184064755402530961),(1954,10551929466763308425241),(1956,247724370334834713),(1957,4169432579003828789280),(1958,1080977165501472815),(1960,1288077324264357913),(1961,10551893420373029634070),(1963,1153045214161797277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b63928baf14e5 0x268c0368c351ba5 0x3864670871b13a6 0x187c23580511c46) (w 0x20140528651193e 0x12aa051c1130ca6 0x194c0518f370516 0x31ea051c4510226)) (q (w 0x24c64b40e593ca 0x3cc2c584aa81e7 0x388c028811308a2 0x166410f8adc81e7) (w 0x28c235864f014a 0x36425088051c32 0x44c228811d0722 0x12c41cc80f30126))) (q (q (w 0x165404c418b80a2 0x25e46768725193e 0x2eb470c8a730e1e 0x29cc387897919de) (w 0x7c235818b0836 0x36425088051c32 0x44c228811d0722 0x33e46e980510126)) (q (w 0x2a9200fce2301e6 0x7e00f80350146 0xdec49383a11821 0x24c0288e23003e) (w 0x3cd40528ed8803f 0x201417283e50133 0x19443298961193e 0x2f7c1bd86270c5a)))) (q (q (q (w 0xe647118051003e 0x2012051c3a31c32 0x19443298c9f1196 0x2961d18e190732) (w 0x328c4028063043d 0xf441ee8f2309f2 0xe6400f80510796 0x262031c3a31c32)) (q (w 0x20141d18e190732 0x375c2ab80d88133 0x388c0288bdf06f6 0x20141f2809881b3) (w 0x2663288653193e 0x3232079c0510965 0xd45278ca3008e 0x3c1c09c84f9195e))) (q (q (w 0x37c2d88805154a 0x2c405c80dd08ee 0x19f44ce845d08ae 0xdec03187010df6) (w 0x106c028801f17be 0x3cc214834f01b2 0xe8c04983a11c46 0x2f7c1bd8f350132)) (q (w 0xd3c06c8e1900a2 0xe8471180f30852 0xe5a04cc3a30126 0x328c46480131a62) (w 0x327409c8cc9082a 0x9e0138c9f1c32 0x1784294853b0145 0xaec15b8dd30336))))) (q (q (q (q (w 0x30c27b82e50b7e 0x117405880270b62 0x274c4ce8a570e9a 0x194432980a50df6) (w 0x14400f8bdf06f6 0x10a41a780d90836 0x24c1d08e2301e6 0x30ca013c0990746)) (q (w 0x18bc15d8dd30a76 0x7e00f82e51b06 0x153c0d18243044d 0x1cf40298227039a) (w 0x141c39786c30cc6 0x34040d18181067e 0xd45fe8dd31b6a 0x7c27b80c1154a))) (q (q (w 0x267452b845d0162 0x18c38086fb0cde 0xdc406c8099004e 0x3cc20d8429069e) (w 0xdec04985d10c12 0xe84711805117be 0x14425a83a31c32 0x9e31987d8803f)) (q (w 0xcec59040518f86 0x22ba031c3cb0752 0x3c6a04cc87719fe 0x116422b8cb519a2) (w 0x21ea051c4571a82 0x16d41f2887519d2 0x33844dc8a72814b 0x139c1f184bc81b3)))) (q (q (q (w 0x2b0436a40df89c6 0xb643fa40f38666 0x5441bd41138f36 0x2be208ec46b08ea) (w 0x335a0c5c24f04a6 0x2df20c5c18b0b4a 0x2f4a0d2cc930816 0x62e614818b051e)) (q (w 0x71e0738a7109fd 0x30720e6cce71621 0x83e2a8859b073a 0x32aa10fc4a509b5) (w 0x193a110c53d1472 0x5043e7423d8ca6 0x30c39b42478fda 0x33fc3c3424b86aa))) (q (q (w 0x33fa130c7810f1e 0x2b2a138c04d048a 0x20e441d8781009a 0x14ec00e89f48503) (w 0x25e44ae80791be2 0x9341f489f70cf2 0x3f414b80f6803b 0xb0e23d8cb0852f)) (q (w 0x1e02187c47b0d79 0x5043e943118296 0x50421e43138fe2 0x90c2da432d9b1a) (w 0x1fd423d879a8687 0xd6e17285be8693 0x1e621c4c5f70669 0x174460f439185b2)))))) (q (q (q (q (q (w 0x15243218028873b 0xfae2d18c748753 0x1da1c0c34b0701 0x19ec4b980bd0222) (w 0x2c9c682411187de 0x1e640ab87aa882b 0x12c74486908863 0xd3a231cf1f07ce)) (q (w 0x2f62145c28b1e6e 0x10ac5b444718b42 0x4b422984e2890f 0x1c044e986950e36) (w 0x12cc1cc84bb07a2 0x29c2229c41b0972 0x194410744a781ce 0x1ec4253878e841f))) (q (q (w 0x194c44e814f02a6 0x1bcc372854c8957 0x27dc01e839b0b6e 0xf340ce85870d12) (w 0x2bd436b86db007e 0xc7c3ad804d13a2 0x22d443a83710f1e 0x13244c48a7119ba)) (q (w 0x227444d83dd0956 0x90c25d8839100e 0x3c1c3c7403d8c12 0x136e02a804d0fde) (w 0x221405883d90c9d 0x1ec43f78f451bbe 0x743c7817102d2 0x1d6c36a86db0d1a)))) (q (q (q (w 0x1f4445a85010276 0x194c44e8a6b09b6 0x284302830a87b3 0x1e3c31381e70c66) (w 0xf466e838f143e 0x90c1ec84f10956 0x22d418f84c9043a 0x21d426d84cd0fa2)) (q (w 0x29c42658a6b027e 0x30ba01ec653113a 0x1dcc32585990b0a 0xafc2f783310dae) (w 0x156c09d862f0c4e 0xf4457820112f6 0x22d43e88a6b063e 0x227426684cb14e2))) (q (q (w 0x160a01ec6530976 0x1fc2050c57b1272 0x1f7a09fc7910296 0x1e3410343118622) (w 0xf660a3814b0ef2 0x4c2255c0231c91 0x137e02c84db818a 0x1e4c286c049039d)) (q (w 0x1432294c8670fe6 0xe8c648450d8482 0x22d418f87d08a9b 0xf1c14a854c8a9f) (w 0x154631082688a9b 0x22422b0c47508ad 0x15ce44288b315a2 0xaec15e81e11a3d))))) (q (q (q (q (w 0x51c3fa45878a2e 0xfbc01745898f6e 0x16562a6801e805f 0x28ca2eec00f0cb5) (w 0x177e2ca83691a6a 0x3ca42ef86231755 0xb7470f45958b2a 0x212c42181ce8bbf)) (q (w 0x2a4411282fb02fa 0x1c9c34a812b0cde 0xbe40e245e189c6 0x181647985f78602) (w 0x36fc42a88f30fe9 0x188611286b712e6 0x1e5442a85f70fe9 0x178417c87e08bef))) (q (q (w 0x18842fb84751522 0x1e2c30288488bc3 0x121c5f245f78fd2 0xfe47698c3a8c0b) (w 0x16741fcc3a31606 0x188e1218a9c8c43 0xb6423d8b811275 0x195c1fb8a9e8c4f)) (q (w 0x35c1b48c6f1756 0x18122a6c5950a9a 0x2e842f0460581ae 0xd4518814b0bee) (w 0x4c6518a4d0b62 0x11c02e806700d2 0x193a2f0c3a31c46 0xdec2f0879f0cae)))) (q (q (q (w 0x16542d18e230c0a 0x2eaa2f0c6210a9a 0x178421489df0cae 0x18842ca854d1c46) (w 0x15341d18ed28a9b 0x168c63b454d8b46 0x173c32685c88bc3 0x17de1dd83c10b9f)) (q (w 0x6d40f6825116e1 0x102c2028a0a8c0b 0x124c06784651e16 0x10161238edb1d7a) (w 0x10141238a7109f5 0x3af409d8edb0926 0x18841c58ed48c43 0x124c27d84650882))) (q (q (w 0x4ec20280cf1732 0xcb21c5cedb1d7a 0x3af432982bf1616 0x101607384a8865b) (w 0xc344f28a450069 0x1f62254c3311c1a 0x1441348b131b46 0x18a631987c28c43)) (q (w 0x3682315cbd30069 0x1f1a325c7d90856 0xf741f28e8118ae 0x19345cb465b8fa6) (w 0x63c14f8c7e8cc3 0x3682339c445015e 0x1f1a33ac1b908e2 0xf741f28e810eba))))))) (q (q (q (q (q (q (w 0x258c1ed46778fa6 0x193433ec05d0cf7 0x4423846898f8e 0x3e2216c42d1466) (w 0x10642228c990bba 0xe241648799085a 0x1a24797877b049a 0x1f043ec864d0f8e)) (q (w 0x19dc3e9864b0c42 0x3e632886530f96 0xd432186411529 0x3cbc3bd802f0cea) (w 0xea220cc7d30f96 0x1540618d6f06a6 0xb243cc8c9d0f76 0x1f143de87cd0712))) (q (q (w 0x1f043ec86530f96 0x19443e982430c42 0x56c64e84308753 0x19d401a442d9d7a) (w 0x3e420c842d0752 0x194432987cb0cee 0x3e632587c90fb2 0x1c6c1e58b4309c9)) (q (w 0x117438789a312f2 0x1eec239846d0186 0x1f342168c9d01b2 0x246c3cc841b0f8a) (w 0x19443e983e506aa 0x194c3e586210f82 0xf0a20cc64b0f92 0xbc1388431861a)))) (q (q (q (w 0xf9420c8f2f0ef6 0x1f043ec86530f96 0x1f2431080270f86 0x106632887d30c96) (w 0x3c03380071a9d 0xe2416487991466 0x3cbc3bd8e81049a 0x1f043ec86530f96)) (q (w 0x1f1c32887d30c42 0x19f407c87d10832 0x3e43e884190f8e 0x258c1eb40f98c9a) (w 0xf741f287c70833 0x1f4c32987cb0c9a 0xd7c33945dd8ca2 0x1e643e380fb06d6))) (q (q (w 0xd42ee891b0752 0x194c3e5842d1a52 0x188401387c30f82 0x5c1a8864b0f92) (w 0x3e40098019001a 0xa6c183435f8ca2 0x3ec22280af0522 0xd7c740891b0f32)) (q (w 0x3e41a88017001a 0x1f0432987cb0ca2 0x1f2401387c30c42 0x10b479740f98c96) (w 0xf7453287c68537 0x268c38d84e719c2 0x19443e9835108ae 0x106c32987cb0536))))) (q (q (q (q (w 0x192c07c846b0f92 0x1f1c02e892a86bf 0x19343e783e51d02 0x19443e986530f96) (w 0x11c0c487c68753 0x4e4563824d006a 0x2c464e877b1992 0x32d422c87990f76)) (q (w 0x139c38d89a30c3a 0x11ac21f835f0752 0x106c32587c901f2 0x1f043ec86510fa6) (w 0x194c3e5829b0c42 0x1f1c03387ba81f3 0x1f243e88cab13fe 0x11c0088b690a6e))) (q (q (w 0x66c33041898c9a 0xb2405d83350552 0x127c24587990f92 0x18843e086510fa6) (w 0xd7e32987cb0536 0x1b401a8eff09ad 0x28f401a406d9b6a 0x126419480b10f32)) (q (w 0x1f44036801b08d2 0x17a455c850304be 0x1f1c31887d50bca 0x23740c4835f1256) (w 0x1a5436689d31346 0x139c393871b0dbe 0x1f3c235861f0c32 0x1f6432887d30c9a)))) (q (q (q (w 0x188401387c30f82 0x3e432987cb0536 0x1f2c5ae872480db 0x62632887d30ca6) (w 0x1f4448086171571 0x1f6431887d50312 0x2cc431f87328313 0x2cec3e8866106aa)) (q (w 0x18b455c85030a76 0xa6c1a385ff0dea 0x18c43ea86530f96 0x2c043e486510fa6) (w 0x1392194c7d901f2 0xd7e4e9871b0512 0x194c3e5829b0312 0x3e40368b010f92))) (q (q (w 0x194c1af87ca8313 0x62433d87c686bf 0x3f43cc41898c9a 0x1eec0bb8a4d0822) (w 0x11c033805d00d2 0x1f520bbc007001e 0x1f443188c850a12 0x11c0bb87c71956)) (q (w 0x2c043e4835f0312 0x1f64328864d00da 0x1f2c14d86210f82 0x3682036c0f90ca6) (w 0x3ec19480af187e 0x1e64006801701f2 0x6433083890592 0x1f4c14d806d0026)))))) (q (q (q (q (q (w 0x1f2c01387c30ca2 0x18843e087d90ca6 0x18c455787d4804f 0x187c1c3849906de) (w 0xb243cc83c7004e 0x4c00c86610712 0x19443e9829b00da 0x1f043ec86530f96)) (q (w 0x2d6c3e340278c42 0x1062013c0f9004e 0xf9474087c700ba 0x1f2c326802707ba) (w 0x9e32887d30ca6 0x1b611c82431e25 0x105c27288fb0f8d 0x1f2c25486dd12e6))) (q (q (w 0xafc32887d30ca6 0x1946e840f9804e 0x194c32680f91e5e 0x75c0328eaa81f3) (w 0x9c32687cf1cf6 0x9c07c8a1102ef 0x9c0f98c8281f3 0x1f1c1ea877a8313)) (q (w 0x2dc0ed8d25184a 0x1f4c32687c105d6 0x1e6401382bf0ca2 0x1f1c4ba84a885d7) (w 0x1f2c17185951cf6 0xafc32887d30ca6 0x2c3c3e34329804e 0x1b744b9841709ca)))) (q (q (q (w 0xbac1748e7b0952 0x1f4c3e5864d0652 0x62401382bf0ca2 0x3e43dd86531d7a) (w 0x1f1c587838881f3 0x1f2c326829b1be6 0x9c15f87d90ca6 0x1f4c07c80350486)) (q (w 0x3e65d080510ca2 0x1f2a0c4c3e512c5 0xbae32982e98536 0x19340bb80651979) (w 0xe220bbc0271422 0x5dc01a82430312 0x19443e986530f96 0x3e401382bf0fb2))) (q (q (w 0x3b9c56f417785d6 0x165436a87c713a6 0xb8c1568e7b0952 0x1f4c32987cb0c9a) (w 0x3e41cc82bf0ca2 0x9c1758a11142a 0x139207cc1770f76 0x29c139865b1c5e)) (q (w 0x1b744c789730dfe 0x1f2c328864d0daa 0x285412f82bf0ca6 0x1eec01382eb1422) (w 0x3e607c87c102ee 0x3e470684310661 0x9c15f865105d6 0x1934036402780a2))))) (q (q (q (q (w 0x3e60c78a6680db 0x9c2d684d90cad 0x33e0678c6682ef 0x29a0c4c59114d9) (w 0xc244f2418f88ca 0x2c0405342e3861a 0xd440238bf085d7 0x8d42e08d648653)) (q (w 0xd7e32681b9190a 0xdbe09d81331d79 0x25541b981c10979 0xc1c20d825f08ae) (w 0x1f643e287cd0512 0x9c3eb87cb08ea 0xc3436f86cd1346 0x264c48787690ebe))) (q (q (w 0x1f046c680e30c26 0x1f2c23a829b0a3e 0x18a401387d70caa 0xd446dd41c18fb2) (w 0x115c719819b0a46 0x263c4d188f912aa 0x11d432686d50db2 0x9c3eb86550f96)) (q (w 0x148c1bb818686e7 0x23e44aa84571c66 0x1c6c38f86cd1346 0xc7432384e30e4e) (w 0x36341b98331066a 0x106c028851f0f82 0x17e42f385e504be 0x1ef423a81c10bde)))) (q (q (q (w 0x1f642d680270fae 0x70632a87cb0536 0x9c2158bfb1601 0x16da0e0c1c1014e) (w 0x1d343198ceb118e 0x1d1c283852711ba 0x7dc32f86990d86 0x9ac01a8e7b0486)) (q (w 0xadc0cd81b50a7a 0x2bcc15d87c30fa2 0x363458585bf0196 0xafc1c882d305ae) (w 0x9c3eb87bd0f9a 0xdce0e087d30ba2 0x1f5c29e811d0c29 0x23e40e087d3004e))) (q (q (w 0x1f2c14d83310db2 0x3d2c01a439186e6 0x14d40ec86770a76 0x1f4c013864d0376) (w 0xe421d4c7cb0536 0xea43e88a6f16fe 0x7043e980270fae 0xa6c19886d911f2)) (q (w 0x29a1c8c3730f96 0x29bc71985ef0dfa 0x7043e987d70a7a 0xa6c19886d911f2) (w 0xe443e083730f96 0x3be40534391804e 0x139c2358e9d08ea 0x25cc1c887d10cee)))))))) (q (q (q (q (q (q (q (w 0x1f2c14d83310dba 0xdcc0e080270fae 0xdb400a85388723 0x5464743a993f6) (w 0x207c2d944198c9a 0x198429d81bf0c22 0x1f143de85351a0a 0x32143e980270fae)) (q (w 0x27dc36c88f90c9a 0x35dc3e041bf8db6 0x1eec0df819b0376 0x11ec23c87991986) (w 0x1f5c23583a90f92 0x32143ec81c1004e 0x1b544c784190c9a 0x193400c8e60837f))) (q (q (w 0x14d21d4c0270fae 0x23e40df83a91492 0x9c3eb864d0db2 0x90c0dc87be837f) (w 0x32140df832f0cc2 0xdcc0e087d30c9a 0x8341df43918722 0x934036877b010e)) (q (w 0xcc4197813b0472 0x14428f87c080db 0x2c03686d91502 0x14f41b9819b0022) (w 0xe443e881c10fa6 0x272a043c0270fae 0x33a43df820d8472 0x17e431c87c1071a)))) (q (q (q (w 0x18cc0288a6f0a3e 0x263c46e88f913ee 0x193436a86d90db6 0x1f4c29e87d90ba2) (w 0xe3601387d70382 0x90c3bd805b0f7d 0xe341978661049a 0x1f4c1c887d1010e)) (q (w 0xfb2043c3730382 0x27921b9cc850372 0x33a21c6c0871b2e 0x68c540874f0c82) (w 0x1f644f2851f0f82 0xe3401a8243010e 0x1f5c0e087d30a7a 0x105415d4087804e))) (q (q (w 0x78468243918376 0x2f044ab43a98a6a 0xa7c2f343ed8752 0x1e6407d80af0522) (w 0x27ec29d87c911de 0x24944818533068e 0x1f3c0cd800b0032 0xe441f687c10fae)) (q (w 0x70404387d10832 0x1dea057c64d004e 0x24ec4ae813b077e 0x1da43b286df13ee) (w 0x3f409d893a81f7 0x11ec3e58799037e 0x3ec30a8e3308d6 0x6340ef87c70f92))))) (q (q (q (q (w 0x341b5836d0a76 0x2bc29c85351a0a 0xe443e08d8d07da 0x21c3e88c850832) (w 0x1f5c326838d006a 0x21e0e087d3004e 0x2be1ca81e30ad1 0x3ee00680090e55)) (q (w 0x8d44a781dd04b9 0xd543df87c71976 0xae42938b1f0346 0x1c3e08d8d0cc2) (w 0x14dc3e8853d0fb2 0x1934006800b015e 0x9c3eb86550fa6 0x7065418050837f))) (q (q (w 0x1f240438503037e 0x6fe004800b01f6 0x9c15f82bb1b19 0x2c00481c083bb) (w 0x78e49880508383 0x25cc3af8e311b7d 0x1f1c6da873911ba 0x1f040f187bf1466)) (q (w 0x11d4003800d0382 0x1f6401387d70f92 0x6fc3e581dd0536 0x24043850301f6) (w 0x14243e840078016 0x27fa003c087000e 0x1a5436683351a96 0x1222006c64d0dbe)))) (q (q (q (w 0x29c21588c31672 0xd4451887c706aa 0x21c28487d10f9e 0x1efc12182b881f7) (w 0x14f4733805b1b1a 0x1f4428180fb163e 0x1f2c02887d70a12 0x6fe013808702ee)) (q (w 0x1f5c537863d00d9 0x2c2c6c6406d804e 0x6fc3bd41c1857e 0x70415c806d049a) (w 0x1cec46e86df0ebe 0x1f4429e80fb163e 0x5dc3e580510a12 0x21c28180270fae))) (q (q (w 0x142003c7d9000e 0x35ec3df406d8d42 0xa5428489310fa2 0x1e6474e87bb00a2) (w 0x3c06580d10f92 0x9c03680d7002a 0x1f4c32a87cb010e 0x19541b7406d800e)) (q (w 0x264a07dc0070fa6 0x1f2c3eb890b0c86 0x1b46c687d90caa 0x17bc00387d3004e) (w 0x11d417541778bd2 0x1f2c3eb817708d6 0x1c3e980270caa 0x6fe3898cb482ef)))))) (q (q (q (q (q (w 0x1f5c23a842b014d 0x1f4c01386550f96 0x25cc60241c1800e 0xc3419889930dba) (w 0x19543e587d7060e 0x9c0368d8d0fb2 0x70402880070fa6 0x5de07d817701f6)) (q (w 0x63e2358475031d 0x70639386df17c5 0xa220eec4e31216 0x77404381770bc6) (w 0x3ec0bb85e3031e 0x19543e580870fae 0x9c0368d8d0fb2 0x366a043c0070fa6))) (q (q (w 0x1f5c12f82a70536 0x1f043ec86550f96 0x1f4c013806d1b1a 0x3ee04380b1000e) (w 0x1c4c4d186df1b29 0xc3418389e482ef 0x11643e441e381f6 0x2c43ec81770856)) (q (w 0x17bc2f4841b010e 0x36343eb81e31326 0x138c07d802700da 0x78c19886dd12e6) (w 0x1b46c686550f96 0x1b600387d3004e 0x1c3e9865505d1 0x331406680a681f7)))) (q (q (q (w 0x21c07d806d08ea 0x1c3e986550f96 0x1f62003c0270fae 0x1c3ea80278c62) (w 0x1b65d2893a800f 0x15f2043c35d14e1 0x48c1dc40fb9d1a 0x13fc51d84fc8247)) (q (w 0x172c11581f483c7 0xf241cf858f17de 0x18ba115c3f30b3a 0xa26328855d1226) (w 0x32ca14dc1671a11 0x23bc44b429f925a 0x2caa174c8330f56 0x169409142eb8caa))) (q (q (w 0x11d4430412383e6 0x256c08886b686df 0x446024824511b6 0x2f612289c70179) (w 0xe365998a710ed9 0x22fa1c8cb9d10f1 0x18f445f43959b22 0xe544858547077f)) (q (w 0x1ed40ad82d9090a 0xfb6333869e872b 0x21e454a8641040a 0xb54168883d0a9a) (w 0x105649d8b6318f6 0x1c9c36f8c19116e 0x2094451880b09c6 0x10b600f82f502b6))))) (q (q (q (q (w 0x2094451880b0829 0x306445b441582b6 0xbd436f84150863 0x16bc43c4415803e) (w 0xf7460c88b7082e 0x222420a872709ca 0x1364216846b1282 0xe5445e87b502b6)) (q (w 0x10b632188be882b 0x19ac31f81ff07d9 0x9a40cd842d14b2 0x202c15f82d505a2) (w 0x7c17a815b1146 0x153443c88250486 0x90c1c488be85ab 0x56c16a83e5104a))) (q (q (w 0xb56218854d10f2 0xe541f6cc191179 0x11fc2418636885b 0x245467083890766) (w 0x56c451886707ca 0x25cc1c888250486 0x2d8c36d86dd13ee 0x20f4164842d116e)) (q (w 0x12ec00f82f505aa 0x20941ca88bd082a 0x84a16ac7b502b6 0x84e0ad82d9090a) (w 0xb5444a86551755 0xb242a6883c8713 0x89402383ea8723 0xd0c2c28a6d03ce)))) (q (q (q (w 0x1b6c48289f70746 0x22dc1c882f10daa 0x209412088a50712 0xe263da879302b2) (w 0x1bdc3578e4f03d5 0xec1d681fd0736 0x19e411283cd00ee 0x1b5436d890513a6)) (q (w 0x1de412824105e2 0x1ae429d874b022d 0x2fac13488b70336 0x194c41288a5003e) (w 0xb2416c883d117a 0x21e46ab8077057e 0x90416a88950712 0x1ed43c98159104a))) (q (q (w 0x34845f588b680ef 0xb6445e865300ee 0xe4416a88950f6a 0x21c5ce41178f6a) (w 0x11c11381a31162 0x153419b8a9f107a 0x90416a8895114a 0x1b54482807707ba)) (q (w 0x1ed40ac811705e2 0x22da043c793104a 0x1dc0438d211636 0x193a03bc2d5112a) (w 0x2c6c44a40878caa 0x171c27f411785aa 0x2e543a584888713 0x377c1f0888906a2))))))) (q (q (q (q (q (q (w 0x2294433880b1e8a 0x22dc49d86d50d1a 0x22541938825022e 0x2de21c8c7b505aa) (w 0xe443f9839582d2 0xe4616a889500ee 0x18402384110fe5 0x15341d18337107a)) (q (w 0x90c1c8887907fe 0x22544128117116e 0x45e03b87b505aa 0x22dc02a829315c5) (w 0x2ff460c887904d2 0xc9c412854d003e 0xb5444a8653057e 0xb2441e82d9117a))) (q (q (w 0x2e7a1c8c7b5022e 0xe443f983ad82d2 0x1dc08b82c9107a 0x1de3da82d5112a) (w 0x19542078171038d 0x90c12088b70f26 0x45e03b8825114a 0x10241e683991875)) (q (w 0x291c27c887907ba 0x143438080491e66 0x219c45181670fe6 0xe340b887931016) (w 0x20941938077114a 0x7f4010807485ab 0x1aac33881eb0306 0x19e4010c0050cba)))) (q (q (q (w 0x71436d809b0206 0xc7c199896b143e 0xb545388371117e 0x1e4c024824118da) (w 0x59c0b887d50fe6 0x219c405838d040e 0x1dc06d8825114a 0x40c0104075864e)) (q (w 0x236c4b581c50136 0x2dd2010c2430092 0xb563f981fd82ce 0x1b6c48286790042) (w 0x1e4c3ad831f0daa 0x13341b880e70faa 0x2294433880b14e2 0x22dc193807701b6))) (q (q (w 0x393c45f882500ea 0x841c1807881cf 0x1b5436d89050cf2 0x1d5c3ad831f0b6e) (w 0x1fcc29487d50092 0x1e4c0b3816d07ba 0x39c58884fd09f2 0x219c40588bf1c9e)) (q (w 0x3ccc19380db1146 0x22dc12188a500ee 0x160203ac82500ea 0x25ac0e28a1f0136) (w 0x12409783430c82 0x1e45ce8d2080f3 0x202c3c985290eae 0xc9c41288a310ce))))) (q (q (q (q (w 0x195445b8e4f117e 0x1e60928075022e 0xeac32080f30dd9 0xf341a185b706ee) (w 0x297c38087571e56 0x337443c842f00aa 0x5c427d83dd07fe 0x228c433880b00f2)) (q (w 0x1dc7998327104a 0x195445b88bf114a 0x1dc16a8075022e 0x21e46ab801c80f3) (w 0x3ccc5bc8a2f0f26 0x29c427984ef00ee 0x1f543ad86db114a 0x209445f8079099a))) (q (q (w 0xc9c03a8655116e 0x202c010879281cf 0x393c03b80db10ce 0xc7c4528a7106e2) (w 0x1b6c33c86d5120a 0x1e426687d50eb6 0x195445b8825117e 0x39c3f9832700ea)) (q (w 0xa4405880f68043 0x2ec2079c2991bbe 0x3cc43c8a9f1692 0x39c3f980210056) (w 0x1f543ad86d50d1a 0x29c426484cd0996 0x22dc03c84ef09e6 0x1d432a88bf1c46)))) (q (q (q (w 0x209445283271e66 0x12ec56b402180ee 0x219c40583e51526 0x90c01088951146) (w 0x1b7c3ad4075904a 0xf742728727117e 0x841938895104a 0x21e45ce8a650976)) (q (w 0x2d24575407580ea 0xc6c1a283fb153e 0x388c45285a30746 0x12ec5d68ade80f3) (w 0x15452f8a930e02 0x1d43ea807910f2 0x225445188671016 0x90c2d68021064e))) (q (q (w 0x46407f4075904a 0x39e0b58aec80f3 0x4c020802d0cd1 0x101c0478091069e) (w 0xb60b588a50046 0xb2079c56b1b7d 0x123407e82970412 0x12d4648844102d6)) (q (w 0x8445284b91442 0x16642c180770046 0x1d445b850b0e2e 0x1dc4528942805b) (w 0xd8c5058b00822f 0x1dc452848d022e 0x35d44d78a72822f 0x1541aa847508a6)))))) (q (q (q (q (q (w 0x4bc08b8888825f 0xc9c44a802d0732 0x209453288790042 0x22dc28587171162) (w 0x11d422d402d80ea 0x334444411786aa 0x377c347899d022e 0x1dc458802d0162)) (q (w 0x21e40108327112a 0x1842016c82514ca 0xefc13d823b030e 0xb2c55d8331066a) (w 0x147402a80751016 0x1b5434788f9005a 0x377c346871b0a42 0x299443c8895104a))) (q (q (w 0x20f2097c021064e 0x1dc058812f0196 0x14bc6ff8abc8413 0x86c6ec85cf0faa) (w 0x2d84334859104b2 0x1b5412d88bf1c46 0x377c097868d107a 0x22dc03b8327104a)) (q (w 0xb4532887900ea 0x250c762412f8412 0x14b415d82bf1612 0x173c3ea852f0902) (w 0x96410d8dd903e2 0x388c5b086690b22 0x2254452825b117e 0x77213dc0770042)))) (q (q (q (w 0x27ea0eec2cb1b22 0x225445f81dd08d6 0x30c4448021064e 0x22dc104827b107a) (w 0xb6016812f00ea 0x1c6c4e98bf31921 0x1094444847509ce 0xf740108327112a)) (q (w 0x21e402a88a5181e 0x1d445b802d0802 0x12ec5a6412f904a 0x77625c84b30732) (w 0x100443c8055025e 0x2254412802d07ba 0x1d445b8021064e 0xb603a88b707da))) (q (q (w 0x25ac0e28e7f143d 0x1c9c27284c50c86 0x1d602482410a1a 0x219c40582f5117e) (w 0xc9c44a88251146 0xf7401687930042 0x393c03a412f9c46 0xb43c9880b117e)) (q (w 0x20940108895064e 0x39aa104c8671146 0x2254104827b94ca 0xb6097802d0042) (w 0xb43f98c9d00ed 0xc7c78887d4825f 0x82601687f300ee 0xb43f98f1100ed))))) (q (q (q (q (w 0x1c9c6b88792805b 0x1f5426284e5025e 0xc9c44a8825005a 0x82445f83dd0042) (w 0x9ec2724077917e 0x90419986dd12e6 0xc9c412812f0f26 0x1f54262820900ee)) (q (w 0x22fc0108895005a 0xdfc3068b9a8043 0x19242da402d83a2 0xec449940778e9a) (w 0x7462cf8ee8825f 0x24c2104c257116d 0x8413dc015001e 0xb5616782a88523))) (q (q (w 0xa441a1ce4f10a5 0xe0e11c833286ef 0xada1c8c47b1c35 0x1dc27243ab85ca) (w 0x1de36a871b0666 0x8412782530cd1 0x36646118852849f 0x94e16583270042)) (q (w 0x388a139c54d04e5 0xece01085a5176e 0x8473583e50411 0x18fc3364209878e) (w 0xccc57a88bf0dba 0xc9c0108257116e 0xefe18683b30472 0x27321f0c2110dc1)))) (q (q (q (w 0x1dc2c289d30c16 0x19a4521804715ea 0xc9c01085ad07c2 0xefc108830d0472) (w 0x139203bc3b30412 0x25cc19188bf1c2e 0xe0c12a86dd0cd2 0x841048077116e)) (q (w 0xecc108830d064e 0x2f4c147827280ef 0x1de010807710f2 0xe8c1b4806907b5) (w 0x1dc61442098b4a 0x308203bce230042 0x33c3da425586ba 0x8416582d9107a))) (q (q (w 0x19545e740cf857e 0x1dc44a82738042 0x7cc5fa824e851f 0x48412e424f8042) (w 0x1b544e9824f1a42 0x30a418682110666 0xc9c010887903e6 0xa3c1a188b70472)) (q (w 0x124440985368243 0xd9c4b28e77045a 0x22941a182910242 0x842d48077112a) (w 0x8c2090c28f1112 0x119c09181f30a62 0x842d483771c46 0x8b614781211112))))))))) (q (q (q (q (q (q (q (q (w 0x185429d894d179d 0x1f5455e86d911f2 0x11ac45f83270042 0x8b424888bd019e) (w 0x33e4448077112a 0x7cc6148c4f07e9 0x33c45281210042 0x19444140cf9c46)) (q (w 0x8b65e780208243 0x48601080470241 0x9746bb8d110fe5 0x24c45218a410336) (w 0x1a344c78121026e 0x22f412982cb0daa 0x225441e822d0ca6 0xa4406785a900ee))) (q (q (w 0x33e7118021117e 0x33c0db881718cd 0x48c0f982910b52 0x388c61480211c46) (w 0x1dc44a82730042 0x4860918e22819f 0x82116c6531711 0x21c067850b0242)) (q (w 0x842d28077112a 0x1de14f8df08043 0x34e46c0826b19b5 0x1ebc2bf8ddc819f) (w 0x93e32a8bfc8243 0x2c02129c59f0069 0x17a2139ccaf084e 0x4e2147c44b0882)))) (q (q (q (w 0x319438042919ada 0x3540998c090276 0x12c74d8f1e853f 0x142438b8bcc8647) (w 0xd0e2388020864f 0x394a1b3cadb09c1 0x821bbc7ab19aa 0x12c417438398c2)) (q (w 0x12c43d43b38f02 0x1c041e743bf8f2a 0x224c138886e879f 0x206c44888330f16) (w 0x14f417443e19982 0x225c55688911126 0x1ecc05d883a85d3 0xd541f38ac287db))) (q (q (w 0x35dc0e4822687eb 0x1ad43478981033a 0x13404c41c98d22 0x2661e3883b0f22) (w 0x101e68a80b70241 0xf5e2ce83fd07ad 0x33ca204c5ed0041 0x176c20444158836)) (q (w 0x21da204c41b0a06 0x12c56540998132 0x9c61f48270884f 0x2902216c069159d) (w 0x2fd41848d1300d2 0x22e2216c42d0b56 0x8bc5b8805b11ae 0x4409b44318472))))) (q (q (q (q (w 0x114e6b3888a826f 0x11c007896b0186 0x22a409b822f0862 0xc241868a87107e) (w 0x27fc0588452826f 0x336434683bf025a 0x8441998d130daa 0x10b445481370472)) (q (w 0xc2441f87f5061a 0x344a09bca8717ea 0x52c192879519b2 0xc245fa813710fe) (w 0x2eec51f41378fea 0x19409c8cc90162 0x4dc0328aff107e 0xc2c184825f061a))) (q (q (w 0x4de0f98da5150e 0x8be32984a50809 0x80e1018edd0331 0x3c2c76d8247045d) (w 0x3fa117c13b1d7a 0x786057856903c2 0x3c2c76d84051d79 0x71a1dfc13b048e)) (q (w 0x3c2c123813b19ba 0x3b6c75e83bf093a 0x71c0a08006838f 0x3c2431c8cea877f) (w 0x1b6436d88f913ee 0xcb401a8243065e 0xb143f785b10316 0x8bc3fa87f11e16)))) (q (q (q (w 0x1c1df87f7063e 0x2ccc0e6418b838e 0x4ec1c641c78caa 0x62c32a8edb048e) (w 0x52c3c7418b9d7a 0x91e05c83d4839b 0xb163be81470ef1 0xb140ac814b0f35)) (q (w 0x5fc0bd8a12858b 0xe4331417f82fa 0x214458f884e865b 0x2f2c3018ab8877f) (w 0x10b61288d16880b 0x82218ce9310ed 0x10ac0104453939e 0x9ae13580208857))) (q (q (w 0x82136c26d0041 0x180c01044718c02 0x12a62f380208917 0x8225ec5eb0041) (w 0x178c01044cb8a12 0x10a6214802089af 0x82137c26f0041 0x295401045098bfe)) (q (w 0x142e2e8850a8a3f 0x82291c5d114f5 0x2a6c0104529956a 0x14c65a280208a5b) (w 0x82299ca830041 0x2ddc01045699796 0x15f65e280208ad7 0x30722c0c9010041)))))) (q (q (q (q (q (w 0x230c01045838ba2 0x16be2e88bec8b2b 0x822dfcb0b0041 0x17445c745c798c6) (w 0x17765c880208bb7 0x306a2f1cc370041 0x2f3401045e58ba2 0x17a64ab80208bcf)) (q (w 0x822f5c6070041 0x54401045ed986a 0x17fe37e802082a3 0x82300cad50041) (w 0x24dc01046038eea 0xf161e280208c0f 0x82305cd6b0041 0x3464010460d9ace))) (q (q (w 0x18662e88a6c8c2f 0x82149c5d10525 0x1744711461f9572 0x15fe2bf80208c43) (w 0x2efa314c6cf0041 0x174413a462d8ba2 0x16362e8858c84eb 0x822c9c5d10b25)) (q (w 0x249c010458b8b16 0x191e61e80208c6f 0x1b42324ca810041 0x1744597464b8ba2) (w 0x197654380208cb7 0x82334caaf0041 0x25a40104295852a 0x19c635080208cdb)))) (q (q (q (w 0x82339c5d115f9 0x399c010467591fa 0x19e64e180208cef 0x324233dce550041) (w 0x2f7c010467d8ba2 0x47608e80208d13 0x82107c5d1041d 0x17440c4468b952e)) (q (w 0x121e24380208313 0x82067c0cf0041 0xa3c010427384e6 0xc9e1938020851f) (w 0x82101c2030041 0x36c401045d19c5a 0x62e0c580208d3f 0x2c42010c4050041))) (q (q (w 0x7fc49a4405894e 0x1a867318898894f 0xdf62da837d0b65 0x25222dac3e515b9) (w 0x147c4db46ab82c6 0x21042ee88390e46 0x12ec26c83dd1076 0xcb21ddc83f0776)) (q (w 0x377c1e68bdb0136 0x1a544e9882714be 0x1394393871b0dbe 0xf7441687fb106a) (w 0x154420883f0976 0xf74272870d0fbe 0x5343ef80550976 0x1d43c0432d8fbe))))) (q (q (q (q (w 0xe8c1dd8401029a 0x2104318832d105e 0x1fec41a84f705ea 0xcb63ef83dd105a) (w 0x133c41d875b0f81 0x1e0436f892f0802 0x3c3427280750e4e 0xcb400f82f51082)) (q (w 0x1fec41a89891066 0x1f7c1ee8837105a 0x11040ee43bb8976 0x1d441d8781181e) (w 0x1fec41a8f0d1526 0x12ec3ef83dd105a 0xeec60a882f106e 0xcb400f82f509b2))) (q (q (w 0xfc56540759082 0x182c2c0801b1072 0x1f043c08631048a 0xe3c1c2883b1082) (w 0x29c410084cd0816 0x20bc60a80751066 0x20dc3fd88350776 0x11dc53c403f87ba)) (q (w 0x51c3ef40759bc2 0x53c20287a08403 0x1e040a087df0152 0x1f040ab883302a6) (w 0x1e427d4153906e 0x136c7864079958a 0x224021807902af 0x1e60a9813b106e)))) (q (q (q (w 0x16f466e84f51c7d 0x91409a8f0c848b 0x54c09d883700f2 0x3c32122c00f00f3) (w 0x91407e88371e66 0x1e609d807900b2 0x3c32122c0eb16b1 0x3bc0a9824509aa)) (q (w 0x2d6478640ef80f2 0x54c41b80ef158a 0x137a075c07901d6 0x337427d40ef8276) (w 0x4660568119048b 0x3374196c4cd09f5 0xeee09d883702a6 0x204441c8c150441))) (q (q (w 0x337c33085370036 0x20bc00b8015019a 0xf7403e808507fe 0xd1c26981e109f6) (w 0x20ec08c80f70776 0x694103864d107e 0x20dc0778f0d0b7a 0x1f607581530276)) (q (w 0x54c09d84d3023d 0x3160628f0c810b 0x1e4074807d010a 0x22466e80c4810b) (w 0x4ec41b8085001e 0x4c4786408580fa 0x1f441b808919ba 0x4ec04280f7015a))))))) (q (q (q (q (q (q (w 0x242044c15301d6 0x69466e82ed03b6 0x20dc04480591e1a 0x2b414b807d00f2) (w 0x3ac09d808501ee 0x164786407982a6 0x2c1c07384fa80fb 0x20403f807b00fa)) (q (w 0xac0a9813b106e 0x3b4122407b80f2 0x1f60158b07015a 0x10c0418ac509f5) (w 0x47c03fc02b160e 0x4ec41b8b0700fa 0x1e603c802b02a6 0x1e403d813b02ad))) (q (q (w 0x13fc24e83b480f3 0x57405488331d9e 0x1e0409d88370622 0x1334419407b80f2) (w 0x1e43c0815302ba 0x46407b407980f6 0x802021c043158a 0x1e603c87a10152)) (q (w 0x252203dcb8d1065 0x54c09d807d906e 0x72a03cc07b00f2 0x142c575407b9776) (w 0x2062f2839d0aae 0x12ca041c16f0b71 0x20c66e843f11a2 0x133427f4083906e)))) (q (q (q (w 0x2e72041c16f0106 0x13343444085899a 0x2fe40a2408996ce 0x20fc3d080890036) (w 0x20dc35587df099a 0x1f7a044c0830f02 0x20dc044804b0d56 0x21441780830f02)) (q (w 0x20dc05486aa8113 0x1f7c1d98c38818b 0x25f4266882f018a 0x1a344e9832281cf) (w 0x3454704837481d3 0x80c62584a508e2 0x100c663823903aa 0x166c2b5866d0a6e))) (q (q (w 0xd441aa88391b3a 0x16b43ef8079106e 0x133413940eb8036 0x156c05540ed8922) (w 0x81c3298bc70512 0x1f40b680888157 0xf441cc88808113 0x345478f869112f2)) (q (w 0x20bc1d980ed01d6 0x3143ef8079106e 0x1f40b680830f02 0x29aa075cb670112) (w 0xff42ce80ab0702 0x2ae41b808901d6 0x10ac1e68d151e41 0x3ae25a84b30732))))) (q (q (q (q (w 0x1d3419a8a751d99 0x22424880e90daa 0x93406287df00f2 0x20ec042882f07d2) (w 0x22604187810156 0xecc5b3807901d5 0x21441783e90fbe 0x20c3c080ab1076)) (q (w 0x3a603e816d018a 0x2c1c27684f10039 0x345478f80e90d22 0x21441783b30112) (w 0x1f40b680ab1076 0x1e441b80830f02 0xcca00ec0c50fbe 0xe6436e89870c82))) (q (q (w 0x1bc03c84b501ce 0xfa43ef804b078e 0x20ec42080c5049a 0x12e266801d0caa) (w 0x20ba03ec4cb0245 0x12e266804b173a 0x2eec72889a50cfd 0x13ec23584a30bce)) (q (w 0x20bc00d8cdd069e 0xe8c20d842b0852 0x133425a84b30742 0x20ec025878102de) (w 0x2d9c00e86550ca6 0x90467f401d906e 0x167c0f68b8a8097 0x96402080908107)))) (q (q (q (w 0x2161c38c728083 0x22663d82431bcd 0x20dc3448a4b0a3d 0x179c39188388123) (w 0x20cc1f284bb1082 0xd14235882f19c6 0x125441f88370d12 0x193a048c83b0122)) (q (w 0xc403d40ab8152 0x2c43d08129025a 0xedc3068c11091a 0x1b7c41687fb106a) (w 0x138c39386830d2a 0x1e441b8ce31066 0x1f7c34484bb08d6 0x147c04885990156))) (q (q (w 0x2344243828480f7 0x168c03d8689106e 0x10ac5ad407b80f6 0x1ee03d81508123) (w 0x2ef2055c43314e5 0x1fe443740c58e86 0x3a61e6886e81cf 0xd2075c5a905dd)) (q (w 0x18f45f440ed9996 0x173c2078e5e81df 0x6440cb82390482 0x228428c8517032a) (w 0x7fc0f541198486 0x38f432989f2823f 0x6540c88197057e 0x39d42528c708263)))))) (q (q (q (q (q (w 0xae468041458ca6 0x21cc2f68d5f0a7a 0x46458d88a11762 0x5146d388a9006a) (w 0x18044de88370262 0x27046f280930bfe 0x145c1a6851b0a2a 0x6540cb81910a32)) (q (w 0x45410b87ec8233 0x68c1aa804700aa 0xf946af824319fe 0x97c20d8837006a) (w 0x369c43985ed137a 0x17fc33c8deb0c02 0x14546f280931762 0x146428b834d0a36))) (q (q (w 0x223c0ca81970322 0x1dda098c8a10232 0x51628c85150746 0x54e28a85171aa9) (w 0x6540c881971bc9 0x25544cc845682af 0x68c1aa88a91aba 0x26f401a88731832)) (q (w 0x20dc2ff8da7028a 0x97c20d80930c02 0x357c0ab86791bd6 0x146c28a813102a6) (w 0x6540cb81910a32 0x2c468840938232 0x4c60b78f568233 0x23020a2c9a50c29)))) (q (q (q (w 0x5c51941539d2a 0x310c22c4157801e 0x65604983ea8323 0xd44230845d0035) (w 0x54a0cbc41b0162 0x75630886150be2 0x7b60498c111601 0x1232100c093069d)) (q (w 0x24c1fb42038126 0x9160498942842f 0x282a126c0930911 0x24c49542738126) (w 0xa260498a6a850b 0x15a2176c0931589 0x24c0cc42ef8126 0xc4604985828333))) (q (q (w 0x251a191c0931821 0x24c60b434d8126 0xdd6049844c869f 0x30ea1c3c093168d) (w 0x24c2f343b38126 0xede0498cdc876b 0x331a1ddc0931311 0x24c69343eb8126)) (q (w 0xff60498d2e87ef 0x1b8a200c09314c1 0x24c63444038126 0x11060498c92887f) (w 0x15fa226c0930b79 0x24c49444618126 0x1226049855e88e3 0x33c2246c0931bd1))))) (q (q (q (q (w 0x24c538449d8126 0x136e0498d1a89ab 0x303a276c093160d 0x24c7a144f18126) (w 0x81e04982068a2b 0x391218dc0930635 0x24c71c45178126 0x146e0498ce48a33)) (q (w 0x25222afc0931c1d 0x24c65745698126 0x15fe0498b368ad7 0x336a0d2c0930349) (w 0x24c1c045838126 0x83e049820e8703 0x20c22cfc0931e65 0x24c0f145b98126))) (q (q (w 0xe36049838c83c7 0x1012145c0930515 0x24c0e344058126 0x8b6049822c838f) (w 0x33a010c0930041 0x24c19340cf8126 0x1fe049807e864f 0x1aaa021c0930085)) (q (w 0x24c67145bd8126 0xb5605d82d48127 0x9a22eecb730661 0x64e0c982df07fa) (w 0xb7e42d80c30d0d 0x210a2f2c1571ced 0x18cc43545e78c66 0x80422586888be3)))) (q (q (q (w 0x132c2be87170bfe 0x15f6318886a8897 0x17bc33481d30951 0x1d7c71986130a76) (w 0x115c38989a30d9a 0x21a442e82cb08ea 0xce45b68c190caa 0x112c42d84cb067a)) (q (w 0x11ac0a841d38afa 0x12341f387848bff 0x21645fa85cf06ce 0x182c29885790ada) (w 0x133c1e2851f16b6 0xce425984bb069a 0x1f142f3842b0676 0x19442ff886b1612))) (q (q (w 0x20521b3c65510ba 0x68c421832f041a 0x14ac319863d0336 0x1d7c309833f0672) (w 0x1c3c4d186df1246 0x216c23a84570e26 0x21ac165863106ce 0x194432a886910ba)) (q (w 0x218c19e83390c9a 0x74e2cc864f03a6 0x2fc4106c0470329 0x210a1b3c33d0672) (w 0x11c498848d8be2 0x248c1e8852b0336 0xcec19c870f12f2 0x7c43444cf867e)))))))) (q (q (q (q (q (q (w 0x17c60ca88588bcf 0x3240b28ba90d0d 0xcfc19c8a2c8193 0x182e50689548bff) (w 0x5343c281a510b9 0x4ec3f1822f0296 0x217446585f0845f 0x25f41138047047a)) (q (w 0x17fc39d87390cde 0x205419d83390346 0x4e22f8c1d310ca 0x132c3278c850832) (w 0x25fa2f8c5f110c6 0x79c42c805507ca 0x219419d81bd032a 0x2194121823d10ba))) (q (q (w 0x1f8c64284cb03a6 0x17c42be88150996 0x219440a82430afa 0x7ec545460d83a6) (w 0xcd419982c1058e 0x1b7c3378935045e 0x183443185ff0e76 0xc3ff885f0be2)) (q (w 0x74c432824305ea 0x182a2f8c57d102a 0x3bbc49a830d03ce 0x1cec36f866f0d9a) (w 0xcfc19c81a3163e 0xb2c0e988650486 0x14ec14388fe8c1b 0x66c0ce86690cbe)))) (q (q (q (w 0x74c43287ff10be 0x1b244fb8d488cc3 0x74c43282430c16 0x218c22985850996) (w 0x1aa433088150c1a 0x7ec22981eb0b0a 0x90c17a800303ce 0x218c16581d310ca)) (q (w 0xe18688150c1a 0x12a42f78ae90c21 0x23e426582a504be 0x1914435460b9302) (w 0x182c0cd86690a76 0x1acc48288f90e9a 0x1e92322c1d310ca 0x97c07e82a701ba))) (q (q (w 0x11ac30f84a9032e 0x267430886150bde 0x132c15088f91302 0x23c3c240dd8276) (w 0x1d3c2db83dd00e2 0x14ec05781df01ba 0xd0c3348d050752 0x88c112819b008e)) (q (w 0x219412180030c8a 0x218c26582cb03a6 0x4ec40a88690c1a 0x14ec05780dc8007) (w 0x66c1a186690752 0xc19786d90c16 0xb2c0e988650486 0x21a430688630996))))) (q (q (q (q (w 0x18e44354003902a 0x74c43286110b66 0x23e44fb8ae910d2 0xc19a86d90db6) (w 0xb2c30688630996 0x219412185f110d2 0xe2be881503a6 0x1e943e2814f16c5)) (q (w 0x21743c280c9188e 0x232c023804d0fc6 0x25f438882271ae6 0x1cec39c86df0cde) (w 0x218c42c81a30bfe 0xcec19c85a10b46 0x74c43288150486 0x1582001c48d0006))) (q (q (w 0xa057c33d0672 0x1ac0ca40c98412 0x8bc1b340dd8006 0x248c58f88690fc6) (w 0x3743f182df0e1e 0xcfc19c80c910b6 0x3260e9886510c6 0xb7c34381190fc5)) (q (w 0x62c6cc40dd8006 0x1cec2158aa10dbe 0x8f443482cb163e 0x219419f83390b4a) (w 0x218c0018ccb03a6 0x46428581228233 0x366208cc00303a6 0x11c117827d0546)))) (q (q (q (w 0x1b7c3f180031262 0x219419d88cb0e02 0x21a40cd833903a6 0x1bec52b8b1f0a56) (w 0x332c08c885d1196 0xc19f833b0672 0x21640e9886510c6 0x1e1208cc48d0192)) (q (w 0xf2c42e83e901ba 0xce44be87111196 0x21640e988650676 0x1f8a06ec1190192) (w 0x1bec4ce82df00ca 0xcec498804707a2 0x123406488590006 0x1ce4295819b0232))) (q (q (w 0x218c19c833f01ba 0x74c03e848c8193 0xe064857d0006 0x326265807d0b8d) (w 0x20b426585290919 0xe8426e40dd8006 0xd0c5fb867b0402 0x20b426585a10376)) (q (w 0x37606e84290006 0x2f3c11e84cb03b1 0x20b406e82eb0b52 0x7cc32e40dd8006) (w 0x20b443586331086 0xeb43f141198006 0x21641f48d730f0a 0x25f43a6854d0b6e)))))) (q (q (w 0x2c7c29e873911ba 0x218c19f833b0672 0x2054001882d0486 0x64c2de8a14832f) (w 0x21641378d730fc6 0x1ce44be854d003e 0x194c40a833b0672 0x37408c819710d2)) (w 0xe9c003105a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548919),(2,1787965338231652362),(3,17248256028),(6,130875701991581452469534751),(13,14362787926),(14,123707273224246),(15,2039994),(16,1117019715275235442),(19,10469924892),(20,67128042176668045927097068318628167694),(22,277330306792439746886575341625),(23,4612194978515621511185),(26,1425454),(30,9187514500331541938223),(31,8154402232967904018479),(32,72845455256526777952116872),(33,557121380504172481232485064840),(37,255041945181199821217583996942),(40,12483526684),(43,13097638680886774136866),(48,1013423729169129617),(49,826974172819597133426425659462),(54,34155733468823775514845216),(58,240186664709775253519741476889),(59,34155991682703462462791694),(60,12214255649),(61,118209714733110),(62,1080990916712718450),(63,68007981018575742002372745),(64,42540346774434877020144393139101589619),(65,1085470326346080429),(66,1071983719471456422),(67,16175186145),(68,4169450606596746240032),(72,14430101618),(73,123709890961623),(74,708186330525489717430808944659),(75,6957173539756478022558477596229657),(76,39881505337842623694847602782835703855),(80,589327770461642793920592470030),(81,846820507706706249576388157522),(82,911198830801286066893874798640),(83,17248731222),(84,141299459285046),(85,103366958025213128301256783),(87,1540297599524462659),(89,16711999713),(94,279803768724034196522601160718),(98,1000369195234265582234898202696),(100,8855477605104222593138),(103,8892371076209278574706),(108,279805582297415733729571758112),(110,127008693436483),(111,8276094665860160089353458796740640),(112,1540342129074159638),(113,36574286124867380379582496),(114,11806753962474294599712),(115,8265105228602035347534),(116,100953571006960863132860430),(117,127008761307311),(118,14429708334),(119,309521584144363424252579733536),(120,64987511270063823201181838),(121,12987440139541353783328),(122,34155069241904340769439775),(124,131953543487632),(125,1080994767620776106),(133,34457485285851971472023562),(135,56219515116004345651650585),(136,279803767063804708592002768913),(137,1116979579207491614),(138,26297162157928486757777430),(139,103367622153040725921095702),(140,11744985155),(142,837736058795597913),(143,1342132616232787978),(144,123709487775768),(145,131956563468463),(151,307042076661072441721976324130),(152,1153045214161772689),(155,136351992635512),(158,1523813),(159,1080950781652107297),(161,1008893188419584033),(162,1544801199621603384),(168,14497276018),(169,1117015867252506713),(170,53337301812014360908795231627752177681),(171,1695895),(187,103670001262959567227519008),(191,247723820377620494),(194,14351864159359312584731),(195,277330306866150144393750085666),(196,1085478572481921139),(197,86871888511009),(199,9482572292279950385241),(200,29319698144469983294644246),(201,136901748514997),(202,1695886),(203,8486515679488184819779),(204,12081004712),(210,1121520013012082833),(211,1324114369164148775),(212,1085468127255675049),(213,11342766126),(214,4169211884478937686041),(217,1071983720075436201),(222,1080994767620759722),(223,15938383244286520385567),(224,1589839395790716960),(226,2213820975621899239441),(227,72846082387277389140992030),(228,86743637538542289527496718),(229,29233222134314316329596796922178171858345584148490),(230,1035907085977788447),(231,8782530966338077492384473463119886),(232,1085463728604979342),(233,1616915968935469123),(234,931005871208527255603281461304),(236,77682634576291403742503087),(238,7748069404107633590286),(240,614090803631881119930512515220),(241,9445746396615620690073),(245,1342104577746755594),(246,136903627784396),(254,15100797081),(256,14228750536),(257,119311441690777),(259,132506251927705),(262,1695759),(263,9187564043225978699891),(265,4464548958985185861649),(267,123709286916303),(268,15906078861),(269,1085470326144606353),(271,77380439947308700888408209),(272,299615645461887276137289482254),(277,1153054009651208378),(278,1121520016233693344),(279,136899801407521),(281,14430052505),(286,16712057057),(290,118211191816345),(291,34155364493397258615857169),(292,5192893617573557248911475242106912),(293,257522661221303457866307723295),(294,123709622509772),(295,16175128801),(297,16175194158),(298,1085494517682487497),(301,8892371075658583056529),(304,38219483505848382429570116017480400910),(305,131957369094346),(307,11289920815357093109778),(308,1121499123901980838),(309,100617462112370),(310,102816485367922),(311,102816619585650),(312,34155954825249060334985233),(313,118211661627592),(314,5030631863352923613366808732680307),(317,12550791319),(320,6774919088358464795380521730752559),(321,931043344219167655751412547668),(322,8781627576767011668110),(324,136904298930380),(325,14564319436),(327,121510330515570),(328,118761685508246),(329,633900564601858795876440662131),(330,102816619053134),(331,7969808679346279465096),(332,56523849616824346274431007),(333,123707340349593),(335,4381532843919876197406941401964558),(343,69518990660566599514447894),(344,11806997156854105505824),(345,6973693518111768363158),(348,108505704541429080116363312),(353,299612622557006382263531986969),(354,86871620321313),(358,123708951093393),(362,11437526309087280939033),(365,2434136757675242939008448914014232),(369,11409784893),(372,5030631862445970836595770831593519),(373,16175079599),(374,123709622419609),(375,1117019715409690738),(376,1441182670238515217),(391,8356986654851164548142758189334553),(392,9187564043225978830963),(393,1080950782457413665),(395,71946777681974904163101240706308759581),(397,13893173405),(400,2515266397298923014271456770277404),(401,136903762043084),(403,132506655072370),(404,60149335686491133622616095),(406,1013428677374115997),(411,13960339598),(416,18943588268311194510422012578941386784),(417,127006881923186),(420,9150296712869919252510),(422,14832697501),(423,136903761952921),(425,3579060206902842753046),(427,4464630027627306311705),(428,1468229559387750471),(429,136904701304985),(431,1157557610889363631),(432,15101190349),(439,106390084357094681826557981),(441,9150666055327894225071),(442,136904298930378),(443,123155503128600),(444,34154183757653657017122841),(445,14362820694),(446,61146921975065661993044060364001869858),(448,136905372590285),(449,124259243802738),(451,968386083359547545),(452,77380144857960215517462688),(453,968374535803076641),(454,1153054010858799257),(456,12618117929805699014681),(458,15100797073),(461,181424519471114),(462,1121528812863561843),(468,74962256325246109491863718),(469,1121496924475826326),(470,123707340349585),(471,1504253408134668358),(473,14027407560),(474,127008157302898),(475,123709286916241),(476,1080994767620636842),(477,123709890896079),(478,9150422813659485626426),(479,886437612163849164542370693178),(481,12617998382),(482,15638126706),(484,132505044361386),(487,1945599024791339022),(490,4169319975817327067153),(491,1085491219147604110),(492,8892344039765488967711),(496,4868347825001918953402195382108247),(501,8892402627797768110256),(502,8855256894083166822423),(506,255044967790932804960025493521),(507,842273747042107549),(508,16175186127),(510,842274297670369447),(512,995413729243398294),(513,842274297670369430),(514,140752589103249),(515,68008792679818029053501463),(516,97863179329587),(520,247724369865023502),(522,1364706691409035286),(523,12987016787981905813536),(524,141302748168343),(527,1080987066475348001),(529,1522279351851835410),(531,100949475365900790123454481),(532,14295916658),(533,14430134386),(534,132502896615590),(536,8855364976076176875535),(539,1441220603456782365),(542,1116992773749678110),(543,9187491980133442781341),(544,1121520016233332893),(545,96721666330352371823403040),(547,569514684613642303519270297682),(548,9445818464106940342321),(549,132506655055986),(550,1153045210202316945),(551,73752592536779443454320793),(553,129757875617906),(554,100948589850123809736286222),(560,15101255794),(561,255044967754003262176997064721),(568,13557629085),(576,16174915754),(579,14429577330),(580,1085484072322023622),(581,134704470073458),(590,8892375602350840471697),(595,91277921235013572783104045),(596,134155586650226),(597,7969745628951496261777),(598,77380403053824404779958424),(603,14765604947),(606,1099002567986659442),(611,307039356319737415769300418588),(613,15504007282),(615,1544830886368370755),(618,15101305032),(619,124808731189362),(621,1013431426757615773),(622,1071980969685631150),(623,87971601784977),(628,132506319167658),(630,123709890822301),(632,132505379938449),(635,12483739702),(642,37480722217142522764345388),(643,23757471843),(644,136905641074802),(645,15436898419),(646,1072086299601811589398001868817),(649,511841506800300719987525046715560516452374),(650,9445746396615956226193),(651,98967926169768),(652,1071974923042939025),(653,72844680538322124993282214),(655,14430060658),(656,12987052816778052313120),(657,9445854489604351754355),(662,15168348274),(664,1117016966630621298),(665,842273746773524594),(675,544988887400284185),(676,122408351372412926619615298),(677,13282160193960348811304),(678,1695927),(679,126454307012669),(680,9482747978299580276902),(684,1121523314097250473),(687,102816753746087),(689,1117024664621465777),(690,131949717233711),(691,1117020816129196200),(692,140752589160605),(693,1085491220020134100),(697,871584749544235018415329902624),(702,942147),(703,1121514518943989943),(704,127558852591730),(705,132503232192687),(707,8597025012095827361942),(708,1116979579208007713),(709,14765695090),(710,9150593984536695955545),(713,923348986836131955),(714,118761685827698),(715,131957301805228),(719,15101272217),(727,1040433780786192499),(728,12483543070),(730,34155733468823776722993184),(732,123708950913169),(734,140752589152413),(735,102816686727282),(738,123314123386405015691821122),(739,1017931725769457778),(743,1085497268139327664),(744,9445854480805909438578),(747,93696068076206599713513494),(748,299615645461810701747874029590),(749,837770147146154099),(750,1012731670813146644380595273760),(751,55315034689386229911437448),(752,15168299178),(753,1121520564580032626),(754,127008090284239),(755,12483231811),(756,1117016964818419826),(757,1117016964482875506),(758,15571148914),(763,1085495068377850032),(766,277330306866150144393750110242),(768,1099002566443196530),(769,842274297670320242),(770,1085470326815842477),(771,842274297670189170),(779,9482644370219249098866),(780,129755929460851),(781,14362001441),(782,12618009843415447429145),(784,1523827),(785,34155991763778153507840032),(786,4169216388078565064718),(787,36574175475925384050245657),(788,14429634674),(789,12550815790),(790,123157785501792),(795,120960709116018),(803,103366643867762),(804,127243907139973097386860582),(805,633900564601858816219889074291),(812,1751936541212688394),(813,9187564043225643245683),(814,102816619511922),(815,14315123789751604543522),(817,1823994135250616330),(818,1842008533760098314),(819,15089887040847405711394),(820,127558852329586),(821,34156139337725794039750688),(823,3547439),(824,102816619348082),(825,102816552403059),(826,136903627317362),(827,102816619290738),(830,14362951795),(832,3449113),(833,3547417),(834,19949415999091713996111882),(835,188030850195478),(836,14765711474),(837,118761685434482),(838,3383583),(841,3514655),(842,3547423),(843,14499591230488700059682),(844,14647165183078376472610),(845,270241818246037521),(846,14499591248083033849922),(847,824258247879999602),(848,1117015863091757145),(849,3186983),(850,8296213655892576140887563882962958),(855,3350827),(856,2629935),(858,3481903),(861,9150548930945954291766),(866,1589801458478759958),(867,2548015),(870,3547447),(873,16107978959),(879,3547457),(883,123155906691105),(884,12986944724889504055321),(885,14942313105852063088706),(886,15052993570294320398402),(888,3187019),(892,1802445),(897,3187027),(901,15089733922307694649371),(904,3514711),(907,16175087821),(908,1396146123604959254),(910,1085485721589465289),(916,1957934),(918,122408203798455938494070850),(922,14430150866),(923,31435871654542306642878486),(928,27112915043),(932,102266796138550),(933,1843405),(936,4169432578454072852497),(937,26296202859679909463449614),(938,8855364996965891448886),(941,11806479219253095694365),(944,1896081971361808440),(945,8265069173412978876431),(952,1589803107813163037),(964,118209245347999),(1006,1117015867252736089),(1025,1080966727188471920),(1026,15033909344),(1036,2213861508018545573910),(1038,1116994974383554617),(1040,3579064711051085217824),(1041,14429708430),(1043,1441220608355901472),(1044,118761685901462),(1059,8265105217604838694970),(1122,1639378441399271468),(1125,12322934001327489499206),(1130,1157538917245329550),(1132,4827674054678709585822030983446586),(1134,3383655),(1135,2941249),(1136,2629919),(1137,103375628089502813068115986),(1138,26599578080260235488075790),(1139,927828394858102817),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,69518842983037269615321177),(1144,871584749913088801011032358944),(1146,2941215),(1147,2066251526631850197006),(1148,3449209),(1154,3383599),(1155,3088671),(1156,26599578134303431016497166),(1157,36574286124867380446691360),(1158,299615645461932311582263738393),(1160,1585320401054597151),(1164,14765670607),(1166,36573843430029008950460454),(1167,2535581007851665260734022372622370),(1168,4464634531776756580384),(1169,3481959),(1176,102816082608270),(1178,11142297321521979711530),(1181,1441214006924009504),(1182,14206428078128464511811598),(1183,1080949679992578107),(1186,34154220687175000105730080),(1189,2914851302415557459999),(1192,1013397337400287374),(1193,118209782210702),(1194,1396182408629731366),(1196,118211527385238),(1197,14508844018487257410519054),(1198,1657386792259280913),(1199,10551974489564368805902),(1205,2213825479221526577166),(1207,1085491219751624864),(1208,130856984895693),(1209,3514721),(1211,1445708812874547232),(1212,3481935),(1214,3514703),(1216,3449143),(1217,1292586425543950368),(1218,4169319977467668332575),(1221,1040449725382910154),(1222,151046518514938761147261861910),(1223,3383607),(1224,36574286156372784414244886),(1225,4464634531777025081376),(1226,2629943),(1227,2029358041783033077782),(1228,2810167),(1229,195611453197918226425913270294),(1230,3449175),(1231,2810143),(1232,26599578080260235488083990),(1233,3383639),(1235,10588822942266880737311),(1236,8781690624962771632329),(1237,96218006151321),(1238,23878056036510077672480790),(1240,14508844000472858901004302),(1241,547203653097566359689537773593),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,1117015865104793657),(1247,14315123807345938333762),(1248,98967590600828),(1250,11179235868758369755168),(1252,194067829227552),(1256,2213825487468333629454),(1257,3383631),(1258,29319698112943136232964110),(1259,34155733468823776454246414),(1260,1121524408642306150),(1261,23879015370789649801011222),(1262,2454431560583041301546289728946210),(1263,123709354033359),(1264,1040432130981970062),(1265,100617327722526),(1266,12483526717),(1267,1035930179346415677),(1268,130872971697813208642609166),(1269,13208413754460270542886),(1270,2066251526631850164238),(1271,8892375592454766067885),(1272,9445849990953465929901),(1275,3481969),(1276,1914091971019407408),(1277,127008090284182),(1278,72846304000435343800713352),(1279,10551929453568162258958),(1282,680011),(1283,87421711753366),(1284,136351858475181),(1287,1071974922707353742),(1288,12550873269),(1290,102816418250908),(1291,1071950180943773742),(1292,1693488165703065656),(1293,13872496542762679066649),(1294,1116979576859156510),(1295,2213825487468602064910),(1296,123158994174108),(1297,2097198),(1298,136349642858551),(1299,1080994767621038282),(1300,1117015867454570701),(1301,13872496542762075086873),(1302,13208332681418425950255),(1306,4464359791308229099552),(1307,9445746396615218012313),(1310,34154183771167204275593238),(1311,2213861520664204410902),(1313,102816082632846),(1315,1085491220020134095),(1319,131951059410991),(1320,11208482958),(1321,13892903071),(1323,3449191),(1324,2213825487468602114080),(1325,13893181582),(1326,968389380955103382),(1327,8782530970267750493429418411950111),(1330,1704143),(1332,118211594543254),(1337,12618036865563303231567),(1339,77380440032895240448442568),(1342,12323339334091253866566),(1343,51684530623402246461054990),(1350,8486186851289478258712),(1351,123705729622158),(1352,3579082729847909646368),(1353,2292159902540341516345996864667679),(1354,34156139337732942140399648),(1356,16712081646),(1359,13960339654),(1360,15101214877),(1361,12986944727638752886809),(1362,2097327),(1363,13577366650333038239821),(1364,6715263390866586460175),(1365,14315123789751940145186),(1366,8486511180284925698087),(1368,1720525),(1371,1071983718934585510),(1373,16926990841650492131688462),(1374,1441220603993653277),(1377,29319698144468883111936022),(1379,13892837526),(1380,29319698112917294823981070),(1382,128107534688406),(1384,12987052816778589241376),(1385,1117015863494377505),(1388,127008090284191),(1390,29319698112943136233275424),(1391,12322934001327489499150),(1392,26296202859679909463449626),(1393,6899883986426605600782),(1394,13577312604388730871887),(1395,1022632166377712273343293677590),(1399,136355885252797),(1400,4169432579003828666385),(1401,12282306713),(1404,810742502202261534),(1408,14497276114),(1409,130855844045002),(1410,1071974922908721354),(1412,563003285641297949),(1415,130855776895057),(1418,130857051963435),(1419,10551929453568162258970),(1420,36574286156395326617550880),(1421,1974497),(1422,34456821090472030252523530),(1423,13208413754460270772294),(1424,6774572421017909044438524787998786),(1425,100617193595030),(1426,7452921503326864146454),(1429,17181843631),(1430,1121528814205984849),(1434,7302553929377092452842147573727270),(1447,24181431311140196295327758),(1450,9445854496201219965081),(1451,4464580488581496635424),(1452,87421711728785),(1453,1720527),(1455,10551893412126692425745),(1456,842273747780182166),(1457,11806425144171730042905),(1458,127004197142558),(1459,12214755382),(1461,23879015370781403396653070),(1463,563003285641232413),(1464,1085464278964977830),(1465,15089999657227509891106),(1466,1310879),(1469,1153045213624901777),(1473,36574175471422334782791712),(1475,127008023134391),(1481,1080994767620899018),(1486,1802447),(1487,100616052662417),(1489,1585320400517685280),(1491,127243907144476693860114454),(1493,2097359),(1497,1121528814340202722),(1498,4169432579003828797472),(1500,118211594076303),(1501,136351656902713),(1502,931039717331005828323848421448),(1505,1441205211099496473),(1508,2908499),(1512,886453927976544622506295017512),(1513,12550815919),(1514,103375628089503363965288518),(1515,465561775529117575319551556915063255744546),(1517,14905419600110645796898),(1520,297137347494716231541116469282),(1523,4868332964280395761704454691864623),(1524,36573585126071830688751648),(1525,2097393),(1530,12550840490),(1531,1071983720075436198),(1534,2097383),(1535,1157552112995475639),(1536,1071983720075436191),(1537,16712081639),(1539,118761685852343),(1541,12618090908207934595091),(1545,127008090284215),(1546,7600878300365559554063),(1548,2040049),(1555,1967611635298214628990811881299983),(1556,12617998511),(1557,4564002723181297032928555589623839),(1558,75263602025646816876478609),(1560,1153054011597390000),(1568,761931),(1570,1071966124466585742),(1572,136901748514985),(1574,9445746396615620690065),(1577,252227419736555537),(1578,8265118744350733107257),(1580,12282290222),(1581,4827785482278861670450123736801302),(1582,103915862720668),(1586,130872972157180921396854798),(1589,62870046208643027085697071),(1596,11031603344631304355874),(1597,1441214007192444960),(1600,15168282794),(1602,130857387704463),(1603,279803768576604378913216659487),(1604,6973639401789924311054),(1605,118210788769881),(1613,75264524574524632911257745),(1614,10671562897),(1615,16107651184),(1616,13825065019),(1617,12483428368),(1618,711647911263723535),(1619,927828394320977935),(1620,1035914785915191329),(1621,12322888959833724805134),(1622,1071958427885191337),(1627,100952906554882888905129998),(1628,34155954681116278529400854),(1629,1071952930192801934),(1630,1071959527396843662),(1631,127558852591782),(1632,1080987069696835665),(1636,11745353881),(1638,1860030081779941390),(1639,14430036127),(1641,8486321976872633163830),(1642,1302561),(1648,12987016787981637378080),(1652,13577348635934797389872),(1653,13577348635934797389871),(1654,26599578134329822517215302),(1659,927820696397815889),(1661,9445818456959310078097),(1662,871584748658485019619367772192),(1663,255041945181199821217651351566),(1664,108202698242195238399959087),(1665,1035941172315086919),(1666,74962256325246109491724454),(1667,1117019159747502185),(1668,100616052662425),(1669,8781713152855103619244),(1670,101167352111263),(1671,827011653689239581708784320526),(1674,963870386419859479),(1678,124806650757288),(1681,15089733908563597959195),(1684,102816082608273),(1685,2454448892348718271444759934787618),(1686,13356171447),(1689,103366957998188231465033759),(1690,12349530255),(1691,1080994767620677802),(1692,1040432681274720431),(1693,761939),(1694,85772108693537),(1695,13208413754460270772262),(1696,8486430102296889712670),(1697,127004197232670),(1698,8375664084311025746090),(1704,8486430115490425069607),(1705,31435871654537908059422734),(1706,132506722296034),(1708,963870386016215063),(1709,7896044219949998620695),(1713,9150620988537844391975),(1718,14497276047),(1721,12322780866295170981919),(1722,100949106358957323512569887),(1723,11437373169657520111647),(1724,14508844018487257410486286),(1725,255044967790932804961032200217),(1726,130855441146029),(1727,123155906756641),(1730,8486213898727913283599),(1731,91284893901607603404111910),(1732,1360130521329647633),(1733,1441218405239021600),(1735,1441218407722090521),(1736,4612231005115496464416),(1737,4665508870660845252996294051749920),(1743,102816216883370),(1748,12550758446),(1749,1071953479478657070),(1750,102815478431790),(1751,130855642554541),(1753,113260167282749),(1754,108202661326189092844003375),(1755,1602473784304346536324238242103311),(1756,102816082657436),(1758,11142045110595588571147),(1759,12987052816778924843040),(1760,130304812933276),(1761,10604142622),(1763,15435874363),(1764,819738704729284624),(1766,1121528812259319953),(1767,1071952930192629902),(1769,15436562534),(1770,34155364385307570097881113),(1771,1035941176475836487),(1772,132506319282349),(1773,10201489432),(1775,10551893420373096783894),(1777,8781474434036165386382),(1782,2914855805465093472273),(1783,1116992772810154000),(1784,12322933991431280402446),(1786,123314123386407213708361757),(1787,36572035410396463296200718),(1788,15033327712),(1789,927843788423290895),(1790,16643981371),(1791,100616455241785),(1793,123314123386405014953541657),(1794,12986944727638753320992),(1795,11843201539279130247199),(1797,29319661111355401872654367),(1798,11806997156850347401248),(1800,1121523865665069209),(1801,79173159100463),(1802,11843372698606636367901),(1804,13825949774),(1806,959354692097482892),(1810,127558852731046),(1811,65288783476248604570755222),(1813,85771571437601),(1817,13872496536165609562167),(1818,13097638680887109738530),(1819,141302681043040),(1821,1117005969499996217),(1824,55916988558237004380626976),(1825,9187311809207024689182),(1827,931005871798895159290219675704),(1829,7600896314764337471503),(1830,102266662387880),(1832,846820506821127387566534443087),(1835,279803768576604364068803043350),(1836,8855473096552094556231),(1837,5030631862445306618670890688569376),(1838,9150422813660022513722),(1842,963853891463290969),(1844,299616551934913580619228512281),(1846,16644522104),(1847,13825368142),(1848,7261716728910819203424703360581662),(1849,711647914283884559),(1852,8781690634856765464745),(1854,14362239062),(1858,127005942538399),(1859,9150512881256066572303),(1861,711654511353274393),(1863,55500299371676765250809424672625123375),(1864,74962256293718160435437736),(1866,1008923972597653593),(1867,16107069552),(1868,16643981427),(1871,126456320385126),(1872,131953878524016),(1873,9150666047630171045977),(1874,136351925076083),(1875,279803768576640410460558196758),(1876,9150593984536695742522),(1878,100949475365906288218857486),(1879,36574175471422334178689049),(1880,1360149213027319846),(1882,255041945144283810672975011862),(1883,124258706997422),(1884,932356186829086862),(1885,113262180851790),(1886,123155906789409),(1887,1008919576832491553),(1888,1035951070201561121),(1889,100615985537177),(1891,13556752467),(1892,123155504037921),(1899,85771570913311),(1901,86871888822305),(1903,871584749322576784880501506073),(1904,13577348635934461648913),(1905,1116994972370288697),(1906,927828394321231905),(1909,16926990787607296603275286),(1910,8855364983771751915550),(1911,1441214007192518703),(1912,11807033199947459985440),(1913,85770228736031),(1914,1080963976328511545),(1915,8486322008206566809616),(1917,86441110935733452277014553),(1918,15827815375333176762400),(1920,1035914782559182865),(1921,1117024661197946937),(1922,8855473083357954695207),(1923,9445746394416194773137),(1925,86871888756769),(1927,8855364983772758269967),(1928,10671595673),(1930,299615645461932311582196629529),(1931,100615985537169),(1933,8486322015906839584791),(1934,255039526407083772286255489046),(1935,10551893412126692392977),(1936,12359674331350228451345),(1938,1040432681274703918),(1939,15200626076826045120544),(1943,123155772473377),(1946,12483493912),(1948,101167352111254),(1956,247724370334834713),(1958,1080977165501472815),(1960,1288077324264357913),(1961,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec00f82bf0c05 0x77e001882d0db6 0xfa40238a8f0f09 0x77c4bc83cb07a2) (w 0xce42de87c5029e 0x21a432988150676 0x82606e8119032e 0x8bc6b9897903bd)) (q (w 0x2eac42c82090fc6 0x14ac0cd86530676 0x149429d8e110f4a 0x218c19c881503a6) (w 0x4640cb8869067e 0x376001882d01ba 0x37606e8b1b10c9 0x1e9443480b10755))) (q (q (w 0x267423b84750d0e 0x232c1f286fb19da 0x20b419e833b0672 0x9bc14a885b0006) (w 0x37442e8003105a 0x33b423a85e68233 0xcf419d833907ca 0x65c2a68858832f)) (q (w 0x2174001882d0232 0x466432885b01ba 0x11ac3d2815b0b69 0xcec19c81510cea) (w 0x219408c80dd10ba 0x2c7c5c38862832f 0x1bec52b819710d2 0xcfc19d83391196)))) (q (q (q (w 0x37442e8003105a 0x65e08c842b10ca 0x65c42c80910231 0x65e06a86288233) (w 0x20b40e9c0d70c51 0xdbc3e241df8006 0x1e9464e8a071c56 0x19c442183151b1e)) (q (w 0x268c36f871b01a2 0x21a443580af0e26 0x20b406e885d1832 0x4640ef885b0006) (w 0x2bc4dc8dbe8413 0x8be60c81188447 0x88c23a817710d5 0x299442c4177815e))) (q (q (w 0xafc0678863099e 0xf740a6811902ee 0x2bc4d1871b1222 0x1f8c0ef885b08ea) (w 0x20b406e885d0412 0x2e7442c40038006 0x25e400188151ae6 0x88c05784bb0e1e)) (q (w 0x77c42d833b0672 0x217410487e3029a 0x8bc434400381ba 0x11c09a40038006) (w 0xe2be8002815f 0x2c62067c4d5148d 0xf9429e80d90ba6 0x12ac00b8cbe81b3))))) (q (q (q (q (w 0x111403f804303c2 0x13ec1db840b1c3a 0x194c3cb87b90b3e 0x2a8426685690caa) (w 0x101476d40438c62 0x49402180071dae 0x51c0a0814b0276 0x63400c8d048087)) (q (w 0x1fe26585a10b2e 0x66206ec4f10b95 0x3d4443641199892 0x200c42841778f4e) (w 0x786159830483bf 0x185430985f5030d 0x9146d784028413 0x21043dc80d71a5a))) (q (q (w 0x88e15f82cb05b2 0x5413985530a6d 0x8be580836d13f6 0x9f6318874b0d41) (w 0x1bbc4bc83591641 0x11fc4af869d0d22 0x8f444c83e50906 0x11441d2827d13b2)) (q (w 0x21f42d0851d1156 0x18c43fb846b0bca 0x3a2a13ec0031bb6 0x1a3c096813b065a) (w 0x3a6435082cf174e 0x9f41008557156e 0xd46ed853b00aa 0x2c413d80cd0a6e)))) (q (q (q (w 0x109400a87f71082 0xdb456c8c1313f6 0x21f42d086211602 0x9ee318846b0bca) (w 0x22643fb89b31bb5 0x1d2c06980cd096a 0x18c421282010742 0x1fdc0d68dda84fb)) (q (w 0x18c442080d3019a 0xd40d182a39d2e 0x22d4310850b0246 0xace318884104f6) (w 0xa4216fc46b08c9 0x2714114429188d6 0x79c44c84bb0286 0x32043a584b508e2))) (q (q (w 0x119c1b182010742 0x11ac14887f700aa 0x68c16f84251d2e 0x18842858123006a) (w 0x18c4420827b116a 0x50c414887c8287 0x50e318846b0566 0xd8c100842508c9)) (q (w 0x9ec28587171916 0x7cc339429188d6 0x51c164899a8567 0x6546ed87f710fa) (w 0x2c400780cd01a6 0xacc01a81a30522 0x18c442088b50c42 0x1a820a1c27b0286)))))) (q (q (q (q (q (w 0x164c0cc811905c2 0x80450883a10e96 0x2c0423384251a5a 0x188431880d7180e) (w 0x199a0a1c46b0286 0x7c41fe427b847e 0x30641118e988523 0xb8c4e885650b32)) (q (w 0x35c15d82910336 0x88e3108631057e 0x88c0d7c1af07ed 0xafc06b82bb0522) (w 0xe8410042238c42 0x6ec042842508e2 0x2162d08c13170e 0x274c26383df0799))) (q (q (w 0x264c2a386d50be6 0x15c4184830d0662 0x3a5c44c8b230b9e 0x2e0c2478ddb05e6) (w 0x301c1198959159a 0x15fc1008e9906e2 0x21f445583990742 0x21445a80d7021a)) (q (w 0x18c40a182230a9a 0x21600186211422 0xc8474c82871215 0x8ec2bf8331047e) (w 0x138c39386df18ca 0x12ec26884cd1132 0x434455880f0c6a 0x18c40a1822301ae)))) (q (q (q (w 0xa440d742b3884a 0x109439a41af8576 0x12e415984b485bf 0x35c0d782df010a) (w 0x370430c40858c42 0x28820d7c6210612 0x2c8c74b85f71636 0x7c40cc80f50b0e)) (q (w 0x285415681af03ce 0x153443e86211422 0x6ba156c4b50c62 0xab415b82bb0522) (w 0x256420941af8c42 0x2c8c2e482df09e2 0x28442af81990b0e 0x3d474b84031636))) (q (q (w 0x79c0f885710aee 0x35c0d783a10c42 0x21f402a8223010a 0x287a156c6310a9a) (w 0x5d40f5839318d6 0x914356824d04e6 0xf74331846708d2 0xf3404d810306a2)) (q (w 0x274c0958ddf1ae6 0x7dc10a86d50d1a 0xc241718c5d0662 0xe641d082ad0616) (w 0x203c31a80d7035e 0x1f6411181250c42 0x153443e8055010a 0x13ea081c0030c62))))) (q (q (q (q (w 0x13342128175876e 0x1e5c44c84931542 0x51c0a5814d0f72 0x494081813b0716) (w 0xfa414f41038c62 0x3a5c2b2824d0f2e 0x21f458d874b02d2 0x11c06a81330a9a)) (q (w 0x18c408187f712a6 0xbc406d8154835f 0x22ac3cb81790482 0x1f6409d854d10fa) (w 0x6bc02c80031132 0x11c09d8223010a 0x1fdc06a89530266 0x972042c6310206))) (q (q (w 0x146c1188cad0422 0x35c0da8d291e72 0x16940f98bd31852 0x2163108085006a) (w 0x214081c6730c41 0x534021889882ab 0x23e451540438c62 0x9ca0bcc68f0baa)) (q (w 0x84a0d7cb010466 0x226474c879719ee 0x13ac6ed832300b2 0xe1c2338139158e) (w 0x12d466780d30c9e 0x188431881f3006a 0x1754362421382aa 0x2dc0a4890b09c6)))) (q (q (q (w 0x5e455d4215859e 0xf6c43e80551df6 0x9342668d6d1d16 0x50c16782151132) (w 0x12d425d81f3006a 0x8cc6ed80b706c6 0x188425c84250402 0x1fdc042884102aa)) (q (w 0x22620bcc6310426 0x194c5f38e971526 0x2046b6839d11aa 0x8cc0bc8e99092a) (w 0x12d421284bb0402 0x50c455880f0972 0x18840f98035010a 0x18c410987f702aa))) (q (q (w 0xa8c23340818006 0x2c04212820106c6 0x18840f98035010a 0x4cc3fb417982aa) (w 0x12e409d814908be 0x80c44c8ddb1e2a 0x166474b8179049a 0x22d40d185a310fa)) (q (w 0x7cc01a80810b42 0x214420862102aa 0xa8c56641798c62 0x2c0421282010a46) (w 0x68c0bc8e990646 0x19342cc85a1116a 0xd404288410102 0x554310863103e6))))))) (q (q (q (q (q (q (w 0x5e62d18a0e8103 0x142c325864d0af5 0x210474b827d13f6 0xd140f98035010a) (w 0x2c046b6817910fa 0xf040aa86210c62 0x142a0bcc081096a 0x2c040bc87170cb6)) (q (w 0xa1443e41798102 0x25cc1128ce1008e 0x2d8c36a86dd120a 0x15d41b6856502b6) (w 0x21442081430a16 0x18840f9803503ce 0x18c41ba88990696 0x3a5c0bc84991bb6))) (q (q (w 0x84e0aa80811832 0xde210aca270df1 0x168445a81a302b6 0x306474b8213042a) (w 0xdd424c88991bb6 0x79c042884102f2 0x188431881f3006a 0x1fda0bcc08102aa)) (q (w 0x17546fb41118222 0x226409d80471216 0x1d2c09981390976 0x79c0a184b501a6) (w 0x55431081f3006a 0x21442082cb0102 0x84e0bc8e990c62 0x37dc35985d50ec1)))) (q (q (q (w 0x1fda10ac2cb0452 0x50c10a80550426 0xd40f380851082 0x3a64310815503e6) (w 0x1fda109c63102f2 0x85602380551046 0x34c111c0590271 0x362c6fa83208467)) (q (w 0x1fdc02184e30a42 0x199c32a88990466 0x347427882771862 0x90411d85550f2e) (w 0x85411282390aca 0x1d9c36f866f12e6 0x14ec2b786150ed2 0x16841b685370a72))) (q (q (w 0x66c0ce81a3116a 0x22ac40786350426 0xd40f881e70286 0xd2c0aa862103e6) (w 0x21442082cb0102 0xc0bc8e990c62 0x3a5c08888988087 0x19c3cb86e70fb2)) (q (w 0x146418d848907e2 0x168c1b48a6507b6 0xd141a5804310fa 0xd40f386310102) (w 0x10e310815503e6 0x1ee445a8203045d 0x1a541148efb0346 0x20643e80550cde))))) (q (q (q (q (w 0x66c0d185391169 0x2dc12287b88223 0xf441a88111127a 0x321c74b80810e02) (w 0x79c04288410286 0x15dc2bc83a10732 0x5540f9803500aa 0x10c1d1887d0c42)) (q (w 0x6ba040c14d0c62 0xd440884179849a 0x101c0a3893d13b6 0x20444c81791bb6) (w 0xe640f380851082 0x4942bb85790742 0x5540f9803500aa 0x10c1d1887d0c42))) (q (q (w 0x16467b40818c62 0x21f41cc814313aa 0x4ec09c80430746 0x18c404087f70266) (w 0x22641268d6c80b3 0x1fdc1d0813900b2 0x11c31880430102 0x1fdc06980438272)) (q (w 0x354202cc6310102 0x2fd40cc40819b0a 0x16940f98a43197a 0x4461398400810b) (w 0x4ec0a38b750fed 0x5560ac82f08287 0x132c3348a190951 0xa9c154825f0336)))) (q (q (q (w 0x11a20acc98111f2 0x19620bcc36d0856 0x27520cec00300a6 0x64c08c41af8732) (w 0x27fc02380848233 0x84e74b81d28327 0x5e400a836d0685 0x61e143818682f3)) (q (w 0x26d401a42158476 0x9160a687f0845f 0x9360ca8329153d 0x552139c4a309d9) (w 0x68c16a41558592 0x362c47089fe84ef 0x78e13981e284fb 0x140427e84d3042d))) (q (q (w 0x1cb20f1c16d03c6 0xc00242738006 0xa160018662800b 0x1baa14fc0030cc9) (w 0xc4df42a38006 0xace00186ec855b 0x247a167c0030cb1 0xc38542e38006)) (q (w 0xc5600189dc85e7 0x1522190c0031a45 0xc5eb43238006 0x61600181848653) (w 0x1a12197c0030a09 0xc58e43398006 0xcf600186a48677 0x73a19fc0031b6d)))))) (q (q (q (q (q (w 0xc70141cf8006 0x72e00181ca8697 0x17121acc0031525 0xc1a043638006) (w 0xc5e00183168683 0x37a1b3c00314bd 0xc01640df8006 0xe001850c805b)) (q (w 0x72c4af80310251 0x1c9c36f86950d06 0x20ec3d984e3144a 0x35c06684bb03da) (w 0x18a42598ab10162 0x11ac2158809113e 0x7b6449814d02a2 0x121c0f688230fe1))) (q (q (w 0x12cc049815083db 0x373a0f6c42b03da 0x19541c643698b4a 0xb6287802c86db) (w 0x1d21b7c125080d 0xf1c68740758292 0xdd623b8d7a8293 0xe221b9c5a906e5)) (q (w 0xf6478543798caa 0x159c4f743878dce 0x1fdc3ad87ba8713 0x27fc1ee89828717) (w 0x5343fb424d849a 0x52c3cb438d9132 0xedc1968ef28727 0x2b401180f6873b)))) (q (q (q (w 0xbb43fb813b1de6 0x1fda1d5c7f70726 0x1fdc09d839d0726 0x1ee21c9c3ab05da) (w 0xe4e3fb8393028e 0xe221cec04d13a9 0x7d4328818d1afa 0xfcc1e4898b0456)) (q (w 0x7d61cf83450b46 0x19c406b80cb1b25 0x215c14a81250a3a 0x132c45a422b89b2) (w 0x8ae42b86170456 0x66c49e81e70cb9 0x8ac30386030162 0x8ae42b829500aa))) (q (q (w 0x226432a8ae31175 0xa5402a826f0456 0x82c323422b90ae 0x16fc16e82e11382) (w 0x82e0a387b90cba 0x21f414c8beb1175 0x215c137822b0a9a 0x8ae42b826f0c56)) (q (w 0xb763fb80d10ce1 0x8ae17a88570456 0x82e115820b05b9 0x8ae4468e6507e9) (w 0xb7644687b90176 0x54a025c04d0095 0x274c38d84e7003e 0x332401a42e189b2))))) (q (q (q (q (w 0x22341f382dd0096 0x1fdc06184628097 0x54a025c88d0096 0x244409185a51532) (w 0xc38d850b006a 0x1c044e982e10ce2 0x39cc2318cab0162 0x136440788ab0fee)) (q (w 0x223428e83e700de 0x34d216ec04b1082 0x1ee40a9813905ca 0x274c38d86e909ce) (w 0x4e2170c4d9111a 0xf9c1708cab008e 0xb740258841111a 0xb82172c0b105c3))) (q (q (w 0xb74172822b018e 0x184a025c04b1082 0x1be2115c2cb0bae 0x1a3438d84e30976) (w 0xc8419f42dd829a 0xb740968129030a 0x5341a982b3055a 0x12941a78899074a)) (q (w 0x1074235880f1156 0x21431042dd8842 0xb860238055006a 0x1c6c6708c031175) (w 0x4b4472868d1a06 0x51c43e846b05c2 0x22643a5828885cb 0x2422172c7b905ca)))) (q (q (q (w 0xb7444c814d05c2 0x11ac43e82e5094a 0x33dc0ae882085bb 0x59c1b6406f80de) (w 0xb9602d81d085c3 0x1e0c0ef8d5b07a9 0x91c3dc41df908a 0x18cc43e87971176)) (q (w 0x77e15f837b03be 0x375c70c8ccd0da9 0x8e46be83350732 0x91e2d281ef0462) (w 0x66457981df13c5 0xafc1bd81b5048e 0x34dc26b84b283bf 0x13340cc81ef0462))) (q (q (w 0x77c1628f0b15e6 0xbac69a82bd04d6 0x6d42d284870686 0x16c0078013008e) (w 0x6d42ed806900ca 0x7840cc41df801e 0x6d430281a90a36 0x32b46cf81988353)) (q (w 0x16c00781a901f2 0x6d40ef81f30462 0x66207ccd350b4a 0x6a611a82bb03b6) (w 0x32ec0d4828d0579 0x169407c82bb036a 0x24c431041a9836a 0x109a0efc1b501f2)))))))) (q (q (q (q (q (q (q (w 0x278c6e98ca31e42 0x378c1628e19193e 0x6d465d81990bd6 0x786175823d06f6) (w 0x78413585e90569 0x13520f0c23d036a 0x12d427784eb072e 0x8dc49881e10af2)) (q (w 0x193c06580090162 0x8d4175856301ae 0xd0c2d2823d01f2 0x6a406881b5002e) (w 0x1eca004c54d03be 0x5340a38893089a 0x5e3f88313027e 0x25cc22c8d3b09c5))) (q (q (w 0x3e636a86dd1346 0x77209fc65509fd 0x39641c841a987ca 0x39a43d141df8f66) (w 0x3c920f0c8551cba 0x8020f7c23917b6 0x1b1c15441f38b1e 0x91e02c8460847b)) (q (w 0xa3609d80d30265 0x35fa15ac0590c51 0x1a2426d834d092e 0x164146818b02a2) (w 0x8dc0ed8516851b 0x3bcc3fb41db846a 0x8de12b8034846b 0xe6a12bc0d316b1)))) (q (q (q (w 0xd2002c0050de6 0x156401a431384a2 0xaac12f8408867f 0xd21a2c1a31b6a) (w 0x4dc01a43899bbe 0xdce1b98034826f 0x36442a3863d01c5 0x21401a439785b2)) (q (w 0xe7e0ac871e810b 0x1c9c38d86cd15cd 0x64e0c98388874b 0x26044ce822b08b1) (w 0x1f401a422b91f2 0x2f5438182ac80fb 0xb9e1738e268713 0x20a0c8c4b70321))) (q (q (w 0x5ec114408384a2 0x1c7c6df417d82fa 0xeae06184f684a3 0xf0620b8dbf10f5) (w 0x1cc21e4c9a713fd 0x2a921e5c507053e 0xdea1afc4cb06be 0xf6605880c30c52)) (q (w 0x2a921f4c5530b01 0x13920ecc4cb03b2 0x37a1f8c3df0982 0xb44333834b8696) (w 0xc8c06242d187e2 0x1da42908dbf0c76 0x69c6de40c58e4e 0x2fc35182cf07e7))))) (q (q (q (q (w 0x377c095823f1556 0x19bc34a8367104e 0xd472580c50dbe 0x147409282a106be) (w 0x16b442a87fd1096 0x56412840c590ae 0x20ac40e83ab1b22 0xdec7548857018a)) (q (w 0x212442a86210896 0xe643808ade818b 0x392c12180a1039e 0xf943fe884b024a) (w 0xf641cf8ad08143 0x324415881d06f6 0xf94050803503b2 0x215442480c510a2))) (q (q (w 0x28631084cb0b42 0xa8c5de843b1b7d 0xf8c1ef88f90e36 0x4ac564868f0d1a) (w 0x2aac34b873f030a 0x147415f82d303de 0x8ec11f847500aa 0x23e42a58282818b)) (q (w 0x80436c85fb06e2 0x264c39e87590cbe 0xbec0c2852d0662 0x18cc40784cb0a3a) (w 0x18540c383308193 0xf8c47c86d50c26 0x4ac564868f0d1a 0x8fc11d80c50192)))) (q (q (q (w 0x4f4319894b101e 0xd7c01a805508ea 0x16b4050851d1bfa 0x112c1bd84cb0e2e) (w 0xbec58b40c58c42 0x56436c868f1b16 0x37f427b80c98596 0x112c1bd80c50756)) (q (w 0x327a062c0a10c42 0x18840ec8035130a 0x33820c2c0c50142 0x13dc64f82cb074a) (w 0xdec1d58dfd08ea 0x132c06281850b8e 0x28640280a10c42 0x3862062c35f0069))) (q (q (w 0x30c11540a18142 0x132c0758eb6830b 0x2742050c0a10c42 0x27941f5819b0472) (w 0x1324266855317ee 0x14b42b540eb89aa 0x132c2d0805501d6 0xc9c17580351c32)) (q (w 0xbba075c0a10c42 0x16842648a27095e 0x63468541878996 0x6ec1a18d0500fe) (w 0x132c2d084dd0742 0x1884075807f83b2 0x766265852c81d7 0x362c0f7c1590db1)))))) (q (q (q (q (q (w 0x3423581be8457 0x27946158b7b09f6 0xf543c183b70456 0x2154428882b103a) (w 0xb2c11541bf908a 0x8ae6fe89e509ee 0x37f411580c90039 0xbbc20d8187037e)) (q (w 0xdec1d581d9049e 0x188407584cb0b8e 0x95406740c98142 0x13541dd89a8819f) (w 0x168406483a3173a 0xfec1e940a18142 0xd944fe40c986ba 0x61e0a6880481d7))) (q (q (w 0x1c20241bf8142 0x4fa115cf0b1db6 0x4ec0928387081e 0x2840a58ca2827f) (w 0x13ec3a583b484a3 0x4ec0ec8251076e 0x5040df822b099a 0x28631081250142)) (q (w 0x6fe42a8dbf1091 0x8ae6df83c11171 0x946287851115c9 0x1484159847d01bd) (w 0x16a401a40df87e2 0x15412181ce8507 0x78c62682c4859f 0x12c3cb41e38276)))) (q (q (q (w 0xc9e32a8cfa85df 0x33a42db8205025d 0x14f416982d70656 0x1ecc3d6879d0f62) (w 0x309c4eb412f85b2 0x2702102c47507ca 0xafc29d819b03ca 0x149429580410bbe)) (q (w 0x2374065816b0662 0x1c6c11c87b90dbe 0x151c20680250e4e 0x12ec1a68dbf1522) (w 0x248c6ba8bd0804b 0x111c387854512f2 0x12d420d839914e6 0x1a9c28380250966))) (q (q (w 0xa146eb8ca30e62 0x4741bd804b05e6 0xbec083810903a6 0x1f6440788b50542) (w 0x962a68e19020a 0xc9c01a8ded0f2d 0x9444c84cd05d6 0x41446087d91c32)) (q (w 0x962a6830105f6 0xd455280090cad 0x22ec70c8041930a 0x1884050854d004a) (w 0xf6451f402590ae 0x9446084f70596 0x188442b82ff05f6 0x4161f78af0804b))))) (q (q (q (q (w 0x41e79c81b503b5 0x6d4083826b0579 0x4264c68818820f 0x4746df8ec714e5) (w 0x252c2028e12823b 0xbac18780350f72 0xe6408e88990caa 0xd546558b6b07ba)) (q (w 0x25e438d81d306f6 0x1a3c348868d133a 0x386445a88570256 0x7420b5c5990a9a) (w 0x39cc6fd8035036a 0x3864092816b008e 0x10445d416b8a9a 0x215c4608e1902d6))) (q (q (w 0x9431080a10a9a 0x105c25d86888083 0x138c3b8805082d7 0xe8431b84bb09a2) (w 0x11ac24982031132 0x2dc1bd87b90d16 0xb2c08480b10186 0x10442b88c11082)) (q (w 0xd2012c621004a 0x11c083404180b6 0x25e46ba83d1006a 0x45c592870f0732) (w 0x2bcc2168e4c80b7 0x42606581b50d3e 0x1c6c1e883990239 0x1a44346899d12f2)))) (q (q (q (w 0x2f6c19941b58d1e 0x6fc29086430646 0x212c36a871b104e 0x6fe40288550ffa) (w 0x268c1e88a0514e5 0x42401a81bf13a6 0x1664065805b024e 0x8141cb88511e6a)) (q (w 0x213c42a88051d52 0x74c1bd8dd7108a 0x9cc3a0405b8a9a 0x27dc22d83bf154e) (w 0x1a3c348899d14ae 0x426427853d1096 0x1a3c1cc899d01c1 0x2401a8ddf1d6a))) (q (q (w 0xdec6eb8845109e 0x12070c54d03a6 0x32ac1e883a70072 0x101432a8850800b) (w 0xc1b38ca30486 0x2401a80050e02 0x38404d81271ab6 0x74c1bd8dd700b6)) (q (w 0x213c3fe884b024a 0x74a01cc54d108a 0x6d4095405b8c42 0xd42d2810681c3) (w 0x2c407080471bf6 0x4944028ea91342 0x375c422884f10aa 0x238a070c54d06f6))))))) (q (q (q (q (q (q (w 0x1bc4381839b0002 0x2dac65583a7055a 0x1a444bc868f133a 0x42464f40018252) (w 0x46fd803505d6 0x4a44d0847908de 0x2114427884b024a 0x1e0a000c54d1bae)) (q (w 0x81c0b889e5038a 0x1904675410986da 0xd40848c9f18f6 0x1a344fb86d50012) (w 0x2362084c84f0d22 0xd42d2869f06d2 0x2d7c0238dfb1946 0x2c46ad81090256))) (q (q (w 0x16c1bd80e10002 0x21542a688450072 0x49431080250142 0x151a000c0250c66) (w 0x33479a81e10c7a 0x12ec41588551092 0xefc24e87828073 0x1a3446e80351e3e)) (q (w 0x362c1a886d513b6 0x133404989e50b2a 0x24442282df0072 0x1a2428180b10732) (w 0x171c31483c50a3e 0x215431080250142 0x242a01cc0011056 0x3aa402dcd9101de)))) (q (q (q (w 0x2461bd88551092 0x117451b800d0e25 0x43c1008dd71e6a 0x12d420d84290746) (w 0x1d2c06184cd0966 0x238c19087088127 0x11c38981951bae 0x1f0c13e8101062e)) (q (w 0x30c048809313ca 0x1884012803906f6 0x20ac05088550ffa 0xef2049c001103a) (w 0x26742898e47040e 0xc7431e81a111f2 0x2064775868f13ca 0x2440618b1715c2))) (q (q (w 0x2074049803906f6 0x9442a884f1056 0x9431980a10002 0x4942dc83868003) (w 0xe60c38000804b 0xd2048c59f0659 0xafc0ed801d0496 0x3fc24580cb001e)) (q (w 0x2b422784ab01ee 0x24427a83b70852 0x19340118e6d0a7a 0x3cd464f8e19089a) (w 0xa3430d813b1946 0x18840c584cd027e 0x51c09280391ba6 0x24605080010296))))) (q (q (q (q (w 0x24479a85b91945 0x40a3814b0072 0x389201cc01f0003 0x194459540918376) (w 0x2b62848b548127 0x3361d184751649 0x2462070ca290769 0xe04107828b0cb6)) (q (w 0x802077c3a304aa 0x3de26581d90e2e 0x4062d58c451d71 0xf2a084c0c30199) (w 0x12ec126410f8302 0x156c0f941258836 0xaa413c833a824f 0xc601881a30556))) (q (q (w 0x4b209fc50b1d6d 0x1a5436681290062 0x60602e81948253 0x105c1aa825100c5) (w 0x18e239846d07ca 0x61e13b89990721 0x68630e8e510f4d 0x6d613b853d0f65)) (q (w 0xd2034c0690069 0x19401a41b98372 0x6fe118803480cb 0xd20dbc1b70069) (w 0x1ac01a405f80be 0x78610e84dc80d7 0xd20f2c9ab0069 0x343401a41f396e2)))) (q (q (q (w 0x83e4f08034840b 0xd2118cd450069 0x3a4401a424d859a 0x95610e8eb684a3) (w 0xd2139c9f10069 0x146c01a42799a72 0xb7e2c18034859b 0xd20e8c1d10069)) (q (w 0x36e401a41238246 0xbce10e83e085d7 0x7d2041c0830069 0x76c01a41f5843a) (w 0xb96172803483b7 0xd2004c0090069 0x87409f42fb8f12 0x24e0498034827f))) (q (q (w 0xd2083c1070069 0xa3430d40358202 0x1cc03882268203 0x1ce2ad820080e3) (w 0x138408080ab0651 0x274c4d1897319c2 0x14f430a875f0ece 0x600085b08157)) (q (w 0x207449d86490db1 0x68c42a853d0542 0x56c0f28376843b 0xbf44a242ff8276) (w 0x90c0d1821d126a 0x87649d86d5120a 0x22bc0da899903bd 0x3bbc17b8954836b)))))) (q (q (q (q (q (w 0xd5436f86cd108a 0x68c719891d0ed2 0x77e23a82cb0a7a 0xc061a880b108d1) (w 0x374a187c6571445 0xc3c09f8c9f043a 0x5940f2413f8596 0x24340828f351946)) (q (w 0x38646e9821d0a7a 0xb2c3108805193e 0x328a082c001027e 0x414402815d0302) (w 0x374c0ef82fe827f 0x40409f8805193e 0x4167368001020a 0x16a09fc06b0329))) (q (q (w 0x18da0efc01b108e 0x34c0fa871d0222 0xbc465141118746 0x3cc39381810dbe) (w 0x188409f81110036 0xb2c08280010542 0xb2c15081de81e7 0xaa41808a2c8223)) (q (w 0x77e0d1898f11ba 0x209c06f831d04f5 0x1b5438d8d8b066a 0x10ac28180ed03be) (w 0x1ff442b81110b8e 0x188416580010542 0x374c0798e19027a 0x8e40378ca281db)))) (q (q (q (w 0x2ee400c8dab05ca 0x10ac3278469031e 0x172200cc62101a6 0x22c29d81610432) (w 0x66c005891d011e 0xf7411b805f03a2 0x12c68183411946 0x166400c801b02a6)) (q (w 0x203c6e98e190c42 0x95c651400b8c66 0x1b546c582f113ca 0x171c215850303be) (w 0x6631082cb0542 0x10ec037c9a30711 0x362c5f489930daa 0x2bc6fb408b8596))) (q (q (w 0x279417b82f902c2 0x328c1ef83e30116 0x54c0258d030682 0x2c0d180190036) (w 0x374c0768633101e 0x3cc310813d1c32 0xb2c08280010542 0x2f24211400b900a)) (q (w 0x184c28380c1086a 0x1d7c6da845b08ae 0x1b2c4c789230e22 0x137c65140198d92) (w 0x40ae815b06ee 0x39b4402800b0276 0x12e0b381e48017 0x22e1c8847b0289))))) (q (q (q (q (w 0x21143c1853d0ea1 0x34fa047c84f10a2 0xcc04e8851021e 0x28d411382a905fa) (w 0x263c48281a3126a 0xb2c19a86d511ba 0x328c1ee8af08067 0x1ae035824d066e)) (q (w 0x1a22045c3550115 0x6c17d864f09e6 0x3cd40358e190116 0xa8464f804b0a7a) (w 0x21c39482cb0c42 0x90c019404b8e52 0x6a019c621193e 0x1b544c782d508c2))) (q (q (w 0x16f479a89e51b16 0x68c019865505c2 0xa843108dd30096 0x3862019c0010016) (w 0x14f479a813f0116 0x374c64f81e50596 0x401981010276 0x8dc02f808c8097)) (q (w 0x16f469e8045081e 0xa3409d82e1095a 0x2c025865504e6 0x16da022c0330002) (w 0x2374337874d00e2 0x1842938ca30e76 0x90c12a83a30a06 0x2c402389508097)))) (q (q (q (w 0x9c42ec8d531946 0x14f40258e191bae 0x327c0d182cb0486 0x404000800b1ba6) (w 0x1e3a022c0450066 0x8e41208379081e 0x3cd40a780508097 0x11432a82e10b7a)) (q (w 0x39b400580010066 0xb9c6168af88017 0x1160b781a48067 0x4ec329843f03c5) (w 0x12d4023812480bf 0x1861d1819516b6 0xa2411683bb09f9 0x18ba035c65312e2))) (q (q (w 0xd3c32880ad00e6 0xb6236802c80e3 0x10a424f828f089d 0x49c2e640738a12) (w 0x2a045c4f101ba 0xe8c33e400b803e 0xe8c14580ce811b 0x3141b940ad8e96)) (q (w 0x154c6aa40af8996 0x2fda062c4cb01ee 0xe84642820114a2 0x168405781d903c2) (w 0x2c26580a116ca 0x75c0cc400b8c42 0x28607e82971412 0x12c2005c01f0015))))))))) (q (q (q (q (q (q (q (q (w 0xdf2057c65b0622 0x6943cb40cf8b0a 0x4ec3fb82350296 0x103c11b837881bb) (w 0x81c78540ed84a6 0x3de0548a2281e7 0x13da07ec00b0e91 0x4462a681058016)) (q (w 0x16c2092c0c718c9 0x31941e740398072 0x4fe0888eba824f 0x3a942c680d91d3d) (w 0x16bc02c813f06f6 0x36600f80fd0072 0x327449f8d8f0f65 0x36475040fd9e2e))) (q (q (w 0x2c07b40d98c5a 0x76a09fc03901ef 0x81415e826b0e52 0xe462c80d100ca) (w 0x1ea09fc0d9027e 0x1b472d41458016 0x3c423582bf0297 0x10ac345848714ba)) (q (w 0xe406c814501aa 0x35600f8111027e 0x14f464e8cc10c45 0x21ec72d887508ea) (w 0x213c29e862281e3 0x3a1a0a7c855108e 0x57623a87dd193a 0xd04311853d1019)))) (q (q (q (w 0x3441aa812702ba 0x4ba0aec3e50486 0x31ec4f38a070c66 0x1c8403686df13ee) (w 0x22cc2b984750e4e 0x3c41f2814f02ba 0x44409f80d901a2 0xe408280d506f6)) (q (w 0x65c0a240d5803e 0x195c5fe40f18072 0x35600f80d5025f 0x41e0688065020d) (w 0x3f4527843118c9 0x34408888510dbe 0xab207ec00b1076 0x27c21983d1033a))) (q (q (w 0x8ac22b8399075e 0x3a8c72c811d022e 0x1c9c290821306f6 0x22bc07e87010e26) (w 0x21dc44f88090072 0x4fc06c800b1076 0x4bc06a88b90222 0x1e0a04fc805003e)) (q (w 0x2154422884f1dc2 0x2407b40d58222 0x2dd2004c09f0072 0x13409240d982c6) (w 0x23c3c187571dc6 0x214442a884501aa 0x293c08280390222 0x444650408f8012))))) (q (q (q (q (w 0x41401c83ad011e 0x25743cb40d5813e 0x274c4fb8e8f0a7a 0x39408886d50db6) (w 0x3546e380090c66 0x364230837b011e 0xe40828621075a 0x23c31988bb013e)) (q (w 0x41401c809f075a 0x414310807f003e 0x135427e4009803e 0x145203fc1691e0e) (w 0x1fc24d84a109aa 0x4ec5cf407f8ca6 0x2c00480790002 0x3cbc7618ec8811f))) (q (q (w 0x23c005800900f2 0x36469e409f8002 0x414d809e81ab 0x354004800b00f2) (w 0x24000808f013e 0x194c4494001803e 0x71a004c017048a 0xfc41a5400b82e2)) (q (w 0x9041f38126802f 0x3c5c177408f809a 0x201479a8dd3072e 0xdec0888e191cda) (w 0x3b0c31081970fba 0x3c204fc039020a 0x150c03740d58c42 0x2d5c36a84c3097e)))) (q (q (q (w 0x3cd416c8d8f0a8e 0x41c0478ca3193a 0x374c23a859901a2 0x4f47368051100a) (w 0xdec4f28e191bae 0x1884082800101aa 0x2c6c04f81110072 0x2ffc10040518002)) (q (w 0x193c26587170a5a 0x14408280010b36 0x335401c40018c42 0x22d2000c01f0002) (w 0xbd4000401f85de 0x428581228073 0xe8c034803480a3 0x1e1a01ac0011b52))) (q (q (w 0xf0c020830d005e 0x21bc43e8001010a 0x38da017c03510ee 0x10426b8cc103ba) (w 0xd4042862b008e 0x288c091802f0002 0x212017c00100a2 0x401786e70082)) (q (w 0xd61368000805f 0x2028c1f10001 0xc1400040699b52 0x23e184800080df) (w 0x204fc3070001 0xe40f540d58616 0x39601c826681b3 0x2078c26f0001)))))) (q (q (q (q (q (w 0xc9400040f78606 0x416299800081fb 0x2083c5bf0001 0x178c0004111837a) (w 0x4966d68000823b 0x2093ca110001 0x180c000413d8c02 0x51601c8d86827f)) (q (w 0x20a7c6170001 0xe419c415d8462 0x59e01c833a82c7 0x2085c0390215) (w 0x197400041698436 0x63e1e1800082e3 0x20cbc62b0001 0xe4289419d8c8e))) (q (q (w 0x71e14a8000837b 0x20e8c2690001 0x19c400041d7859a 0x7866ec800083b3) (w 0x20f1cb610001 0xe404b41e595c6 0x7ae14c8000812f 0x20f8c6770001)) (q (w 0xbac00041238246 0x8162a8800083eb 0x209bc1370001 0xe408f421397ea) (w 0x20e0418000823f 0x203ec07d0001 0xa4400041198232 0x21604280008433)))) (q (q (q (w 0x2105c20b0001 0xe401840018326 0xe601c81288063 0x3bb421e84750155) (w 0x1f6c3f287ef0fea 0x34cc43d40ab8fe2 0x26dc23a87f51166 0x40a094c01b0146)) (q (w 0x6ac0f9419380d2 0x35401a82df0332 0x1a401780830326 0x226400f887c806b) (w 0x75a041c631003f 0xbc034819718b2 0x18c670402f806a 0x18e0328084806b))) (q (q (w 0x25c1c8402f805e 0x25e264858a80cb 0x7d409184d71541 0x440df821105be) (w 0x2140cb818f0426 0x216017872900d2 0x743e084371081 0x3dc57784a88247)) (q (w 0x65e29e82b881ef 0x288c0c7865501f5 0x1a4394802f0a16 0x55c1c9402f810a) (w 0x3b407982c4810b 0x124434540ed8276 0x29da079c0b11a2a 0xa4c0e8418f8a12))))) (q (q (q (q (w 0xbc0c9807c8357 0x64e703833080fb 0x7ca0e8c2cb0791 0x1a410982df0372) (w 0x1fda03ec02f00fa 0x3b437341f39a86 0xea473c8f2481db 0x7d60db828304a2)) (q (w 0x23c108815d1a69 0x4940348283037e 0xbc03e81b703ea 0x49c0f881da824b) (w 0x49e0db813f0506 0x17042e185bb0491 0x5744f68535143a 0x9e407680b1057e))) (q (q (w 0x8e411b8313045e 0x6fc0eb8047026e 0x6dc1418069041e 0x49c017807d024a) (w 0x23a03ec02f00fa 0x4c19f825d0422 0x6e450b81bf0082 0xbc03e80690506)) (q (w 0x1b542db82b0805f 0x106348868d13ee 0x18c03e8093005d 0x21f4165824a805f) (w 0x21043fb88b51a0e 0x3a6473e86311d2e 0x24d4040406380b2 0x1a61218eb1044a)))) (q (q (q (w 0x2d3a031c6d300c5 0x18a03ec03b006e 0x20601780638a16 0x24e0ff8c79023d) (w 0x22d443e80c31e39 0x1b4c42085650fee 0x142c02c8e7d0c62 0x3741c640ed805e)) (q (w 0x204076863101bb 0x21f46e687968103 0x178465b40ed9382 0x24f434881e712f2) (w 0x49606181a313fe 0x16473e81d11d31 0x1540ca887c824f 0xbc0938137808e))) (q (q (w 0x11244d841278c62 0x270406181250aba 0x78431880591cfa 0x194401781a30b32) (w 0x15402480ec824b 0xbc0d18127024a 0x22d428581e10c62 0x18c45b387f70c62)) (q (w 0x81c6ed40498102 0x18c40a1838d046a 0x126040804901db 0xbc49e81e70425) (w 0x4dc02c8e7d0186 0x22d40d18631005e 0x1fdc01780490c62 0x12631888410c62))))))) (q (q (q (q (q (q (w 0x374031408181da 0xbc04080490c62 0x18e1a2845c8093 0x25f44b9874d0069) (w 0x184423c85fc806b 0x175413288b90c26 0x30c3a989ed1276 0x1a3436a868f11f2)) (q (w 0x1a8c0d340dd93fe 0x70c16981fb0cbe 0x26b44f6896b1af2 0x69c0c180d8824b) (w 0xdc14286a70d5a 0x90c07a862511ee 0x23141d8807c806f 0x1a641be87470126))) (q (q (w 0x31ec11282c103f6 0x22ac43e85651276 0x3a5c4fb86b50daa 0x1a4434681c90c62) (w 0x1f606189ff02fe 0x182403e80590035 0x37203ec02f0a3a 0x3a64407888d0596)) (q (w 0xbc03e863100b2 0x1240f980490a3a 0x15b459683cc80fb 0x21f416e80af0732) (w 0x27fc34889790c62 0x16400d8bb30186 0x9942fe40af8b42 0x1d4c4f68ba708f2)))) (q (q (q (w 0x1a3c74c82cb030a 0x6c06189ff02fe 0x16b428e802f00b2 0x7cc03e8049015e) (w 0x154737407d8092 0x1240f9802f00fa 0x7ec067861880fb 0x89416582c103ce)) (q (w 0x203c2b28c7b1276 0x1a344fb86b50daa 0x147401789ff0d22 0x18c444683a31d2e) (w 0x12403e820d00b2 0x22640848e98815f 0x16405680ef0036 0x12403e80af0c62))) (q (q (w 0x105a024c04903e6 0x1c9c3808adf1882 0x1260248b6680fb 0x35c60982750121) (w 0xafc01b40ad8376 0x6ec05880bf0576 0x8140484037824a 0x376a048cbfd0376)) (q (w 0x21f41f2807506b6 0x1246fc802f0c62 0x195c04880a71d2e 0x2b203ac04917fa) (w 0xda048cbfd0ca6 0x203c455887d00aa 0x147415086311d32 0x29c74b802f0486))))) (q (q (q (q (w 0x2ff403a86530122 0x3ab201bcdc30092 0x223402a83670e02 0x22ec43e85651132) (w 0x18c445a880f1156 0x1d602c8037005e 0xafc605800511ed 0xd9c0d587010e26)) (q (w 0x1594681805503d6 0x22d440788ab10fa 0xbc3188e971cfa 0xdc02c80490ca6) (w 0x19345c9409180ea 0x376c6ba84050732 0x1dc31387010f2e 0x341c681805506ce))) (q (q (w 0x203c455887d0aca 0x3a6473e874b116a 0x142c01786311d2e 0xdc02c80750122) (w 0xb442ee40379b86 0x1d600b823b047e 0xda03bc6d50e36 0x34ac30940919832)) (q (w 0x1a3c2e988f90c1e 0x1541a9812d1212 0x754483833c815b 0xaec21782bf0566) (w 0x14ec2a9852f0402 0xf741f183df0b92 0x12043ec839913aa 0x7842c881690312)))) (q (q (q (w 0x96c0f189c100a2 0x2b405880b91bb6 0x147411c82410f2e 0x29c2d680550b36) (w 0x2264455880f17d6 0xbc02c86311d2a 0x37fc0ea40ad9d32 0x9642e4853b0a5e)) (q (w 0x78c4e081e10b22 0x376c1ee8cf704b6 0x1da405880b915a2 0x2b44f481250e4e) (w 0x3a6440788ab1132 0x166c28e82a10c62 0xbc02c80a700aa 0x1a8c1f940a797d6))) (q (q (w 0x8fc5ed8aab050a 0x24405340ad82fa 0xdc58d8049006e 0x267c08b40a79cde) (w 0x107418a40af9bbe 0x184c3078a7305a6 0x1bec1ef88f9133a 0x2e61aa8d7515ba)) (q (w 0x1bec2e9899d14e5 0x19f41cc8d750172 0x2c544ad40b98476 0x1c046b980050732) (w 0x2bc05f80b906ce 0x16473e8e9506aa 0x166445a880f1156 0x230401780550a16)))))) (q (q (q (q (q (w 0x21f42cc80871132 0xde0538091006e 0x1604d83550009 0xde6e18631006d) (w 0xda043c46b0261 0x1e5201bc0490a9a 0x40a024c7b7080a 0xe6419683dd14fe)) (q (w 0x133425a859f00aa 0xe346ed887d0aca 0xdc09d802f0c62 0xdc0a38141004e) (w 0x9c0768036804f 0x246318838c804f 0x376c3a580cb0725 0xdc0a380910c62))) (q (q (w 0x3242384027804e 0x1b9c01383a30b4e 0x1b4a048c0371d7a 0x26e01380910a16) (w 0x26c1b086310109 0x1ba042c027006e 0x3c2a037c05101fa 0x194c02f8edb043e)) (q (w 0x244040405f8276 0x206013854d010a 0x25bc02f84ad0515 0x4ec0408655004a) (w 0x9c0428037051a 0x3bf46a840259b86 0x27a013c6dd155a 0x296201bc0d51912)))) (q (q (q (w 0x9e1218c7b004e 0x19f2040c0f916c5 0x24620c80858af2 0x2162d080851909) (w 0x40c04280910271 0x2160128bfd00b2 0x210473280bb1d4d 0x376c43e88991a06)) (q (w 0x8cc74b801b0c62 0x2460428025193a 0x24404280590105 0x399415f806c8107) (w 0x21f444c835b1d0a 0xbc3188e9700b2 0x3422042c083004a 0xe6456e8e6502ca))) (q (q (w 0x19f400f83e506aa 0x21f444c88b5111a 0x2143188e9700b2 0xda042c083004a) (w 0x15e40814091808e 0x294c03383db0a72 0x21401285a706d6 0x1ecc3ad879880cf)) (q (w 0x26e70682c90f72 0x19c28586d30109 0x29e0ab8ac680cf 0x19e042854d00cd) (w 0x21609d8b750049 0x29c041406780ce 0x11d44364083804a 0x1c9c1e684e710f6))))) (q (q (q (q (w 0x79c04740b98e02 0x19bc63d8225061a 0x2e407440c98dbe 0x19f41cc80c90e02) (w 0x4e40238ac700b2 0x88c6608a4f01a2 0x19f205cc0d1158e 0x11c02c8ea3035e)) (q (w 0x2e444988771982 0x34456381390446 0x20c0338025005e 0x1c643d34067810a) (w 0x306403340839aa2 0x8ec3af8208810b 0x3e41538ef1131e 0x203c05d835706a6))) (q (q (w 0x3a646ed884110fa 0x61a05ccbbb0c62 0x3a646ed80b91a06 0x166432780a90c62) (w 0x1f7405c40d78b5a 0xe7205cc01b193a 0x54c43e879719ee 0xe6405c80d98c62)) (q (w 0x1f7406b40b98cfa 0x327406c40d78036 0xe6405c851d01ae 0x9401780590cfa) (w 0x37e404280670b5a 0x19f41cc80d8810b 0xbc02c80d10446 0x19c01285991532)))) (q (q (q (w 0x92033cdf9010a 0x18a033c067014e 0x3354033408586aa 0x26c0914067804a) (w 0x12446b640b9949e 0x5543588d8881af 0x376c43e88410f2e 0x19c1ca802f0c62)) (q (w 0x234012810303ce 0x340c6f8405980b2 0x3a5c380887d0f2e 0x293c63286311cfa) (w 0x4e40238bfd1636 0x2b1c1ca80d70ca6 0x92046c0d10272 0x14ec65f40438086))) (q (q (w 0x23e422b86151a06 0x1b5436c85d31346 0x11ec12082f11242 0x39f46ed879705b2) (w 0xe5402186311d32 0x4e40088013158e 0x19c02c808d01a2 0x940fe802f004a)) (q (w 0x460128cd500ce 0x4e77d8d510359 0x263c60a80550105 0x24ec12186d513da) (w 0x377c05881d8804b 0x10e00881c7005e 0x1ecc44382c3115d 0x3c402a81e51172)))))))) (q (q (q (q (q (q (w 0x1660178011038e 0x5dc04a8b0902c5 0x20043d380e710fa 0x1543b1868d0d02) (w 0x27b436a86d9009e 0x19e68a82431276 0x27fc4f6868d00ed 0x227c40488bb1076)) (q (w 0x3c3c44988770f66 0x19e68a801b00ce 0x9fc4fb80cf08a5 0x1a440bd81e703f6) (w 0x377c4d68d7912d6 0x90c28e801100aa 0xb24417408d805e 0x23477a40958f4e))) (q (q (w 0x2d940178067012a 0x35fc00881791a2a 0x19a067c6091806 0x56434740679afe) (w 0x6642aa85ec81af 0x8626581e10042 0x21c440081cb0f4d 0x15436f86950d06)) (q (w 0x11644848713009e 0x1f7403380210836 0xbc6bf80cf1776 0x5e468a801b16ca) (w 0x56441d40678022 0x27b434782431172 0x4401780551bbe 0x21ec0f7893a819f)))) (q (q (q (w 0xbc0678877105e 0x5d2067c01116ca 0x133437c852d076a 0x132c09d818b058a) (w 0x93c06740d98022 0x19c0598bbb01b2 0x19e00881791a2a 0x154312807d1559)) (q (w 0x20ba06cc93b0dbe 0x1a3406c87a70026 0x1fa2009c93b0daa 0x25cc00987e502d6) (w 0xbc033893b0dba 0x4e00881ed1afe 0x1a34556871b02d5 0x440178ddf135a))) (q (q (w 0x1a2c0d48c5481b3 0x4406c80b10856 0x7b401780550486 0x1f7a06cc0950022) (w 0x36406ec79b0592 0x4e6bf80670026 0x1ec444d80751169 0x27b44cd8aad0346)) (q (w 0x1a3438d86d500aa 0x1d442040d99bbe 0x36441a88330f42 0x1ad436a871b02fa) (w 0x27b46ef86910d1a 0x2c415a407580aa 0x1e0206cc02f00ea 0xbc11c82410116))))) (q (q (q (q (w 0x2cd2045c6510b32 0x18f439887451436 0x1da436a833116e6 0xe44c7823f0e76) (w 0x21f405b82a91e92 0x1e9c4178d5110ea 0x364438880110de 0x2de2d6802f0022)) (q (w 0x265c154898f00ed 0x77c281838281b3 0x263c152842b04be 0x1fac3ed801100ee) (w 0x1de01781a30fee 0x89c00b8053053d 0x1b5436e890512e6 0x36405a8077066a))) (q (q (w 0x1f7c3f787f70346 0x1fac3cd87e50fd2 0x5e01780b70fb6 0x4c00b8c191775) (w 0x2a8a009c0671afe 0xe40c987270c86 0x20bc6a8887510fa 0x4403a886f0f4e)) (q (w 0x68c06c4017805e 0x1fa43ef87ef0fee 0x1f6c3f5879b0fca 0x1ec200bc02f002e) (w 0x260401782c9010a 0x20e203aca57133a 0x1d441987a106ea 0x3740178ddf0d1e)))) (q (q (q (w 0x6c68a8017012a 0x4e0338d7f0026 0x210400e8abd0f81 0x153c0b7804a802f) (w 0x3c140d18ef70b32 0x1b5419880171336 0x9462989ed0d1a 0x356200bc0551bbe)) (q (w 0xbc00b836f00f6 0x2dec6d940178022 0x195436a840f0662 0x314c7a6898f0f0e) (w 0x35441b78f490552 0xbc00b87a7105e 0x1eea00bc0670026 0x19542078abd16f6))) (q (q (w 0x263c3f8877d0daa 0x265c15482430482 0x3452012c7f7005e 0x1fbc0d1802508c2) (w 0x4400b879b0fbe 0x5e0338013005e 0xb2403a81210f51 0x126c26484f88097)) (q (w 0x20ec6e4808b081e 0x12c09182430482 0x377c347868d0daa 0x3cc5dd8653005e) (w 0x5c04a8bbb0022 0x5c06e801300ce 0x1954043845a802f 0x176436581b50e22)))))) (q (w 0x68c1aa82a90e6e 0x6945dd85891952 0x1e416288e71a2a 0x4ec14681010316) (w 0xbc0338013002e 0x138022 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,86441406191729420733243414),(1,130869909533786226404089873),(2,826975079292578372223397715982),(3,17248256028),(4,1121528259214704673),(5,8892344040315849678878),(6,130875701991581452469534751),(8,115),(9,113261912768664),(12,423331371335533432464977019207046794764335),(13,14362787926),(14,123707273224246),(15,69521499733069779044368416),(16,1117025214242898034),(18,4563933366801030813162296198766614),(19,38219848648653855799907080865816330272),(20,67128042176668045927097068318628167694),(22,33853797202363193859080249),(23,46),(24,767557282543071790372944527375),(25,41376602795179631681776243646213005342),(26,1062277077235704667420574212128),(27,801667125105393678),(28,1072090532207275337998464704534),(30,9187514500331541938223),(31,8154402232967904018479),(32,86749282697123745713487904),(33,157242443956255),(34,136904298438801),(36,9445849982149989695504),(37,1042415034614637456389801697302),(40,1417387),(43,13097638680886774136866),(44,614090803521191638942613766175),(45,309521583406453126156691890208),(47,1121520016166207521),(48,7637388943512056365087),(49,59489890163013391590610494728813535254),(50,307045703955067151167474892825),(52,6125857214987270779585623482556458),(53,1121527164200149152),(54,34155733468823775514845216),(55,11946795165),(56,9187564028380088311922),(57,9187437913295058837618),(58,1042415031921120087652428079126),(60,12214255649),(61,118209714733110),(62,15938495839774561271822),(63,136904298455185),(64,2292152472179838134393857307254806),(65,6288116491816484115936362275135510),(68,4169450606596746240032),(70,571964570093754102245786640406),(71,1540266),(72,801719351974944800),(73,32946918167524209728962570),(75,15101239410),(76,39881505337842623694847602782835703855),(77,96722920708970823006150688),(79,1540274),(80,614083548195174838264646516872),(81,846820507706706249576388157522),(82,911198830801286066893874798640),(83,1695903),(84,141299459285046),(85,41210936217151952927231320315168219166),(86,50180425894264476946824897506767421454),(87,2454426607009606124568040807063574),(89,16711999713),(92,6490965352396184189005907762733088),(94,279803768724034196522601160718),(98,16175128690),(100,15975389300981798010894),(102,7637497035402818879510),(103,5030631862747538208716070431490070),(106,1458346),(107,86748950498109927931174934),(108,1393932703973424219648070046953038088396546070),(111,1010265462141227400649450840096),(112,9150625515233726873714),(113,36574286124867380379582496),(114,1378164161628233746),(115,8265105228602035347534),(117,8892371093803142553736),(120,12282388594),(123,9150602990636640854130),(124,11843246592869737431062),(125,1080994767620776106),(128,704545),(130,100616455241842),(131,12349530226),(133,4206235996806088712202),(135,62678806708234),(136,131957369094314),(137,1116979579207491614),(138,26297162157928486757777430),(140,16711606444),(142,136904365744242),(143,163834547757066),(148,56829527426906984994210541569772888146),(151,136355549864160),(158,134155586691186),(159,101167352037490),(162,11143175519600959127590),(164,100953570727747032017616910),(165,337599989490908789311275045379361833607200),(167,1157549361464795250),(168,14497276018),(179,513438948245331978),(180,132502762266769),(184,12282314866),(188,15503908978),(191,247723820377620494),(192,1695889),(197,86871888511009),(199,633900564601858813470908678258),(200,544754671618522574629923708950),(201,26296350438138847948963871),(202,1695886),(203,108505704541429080049254448),(204,12081004712),(206,12617965682),(208,56829162284100301369451494536578220087),(210,1121520013012082833),(217,1071983720075436201),(222,62480652685583583982843168605641965590),(224,1589839395790716960),(226,2213820975621899239441),(227,12281856078),(228,86743637538542289527496718),(230,1035907085977788447),(231,1072086298937728802744458010638),(232,36573216024530230370885646),(233,14429905010),(236,12282151026),(238,7748069404107633590286),(246,131955824672880),(254,15100797081),(256,14228750536),(257,119311441690777),(259,132506251927705),(261,12281938034),(266,2373319253934111589751169952899106),(267,123709286916303),(268,101167352078503),(272,299615645461887276137289482254),(286,1364621477110136854),(291,1843415),(295,16175128801),(304,38219483505848382429570116017480400910),(305,131957369094346),(312,34155954825249060334985233),(315,93696215596118192817561625),(318,36573216047057574356574222),(320,6774919088358464795380521730752559),(322,222653386473482),(326,1761313),(335,224852409729034),(337,1824012830304206920),(343,69518990660566599514447894),(348,108505704541429080116363312),(354,86871620321313),(359,1072090229865248056290104836127),(365,2434136757675242939008448914014232),(369,309519165997517732022256468002),(372,5030631862445970836595770831593519),(374,123709622419609),(376,1441182670238515217),(377,4868347825001918953385699486392367),(397,13893173405),(401,14942425704640249831496),(406,1013428677374115997),(407,4575283473772280610860),(411,13960339598),(420,9150296712869919252510),(423,136903761952921),(425,3579060206902842753046),(428,279804675603069032755804520479),(433,15052993577442018517068),(435,1072086300081431446061037387807),(443,123155503128600),(453,96719895442921293625950238),(454,123155906527265),(458,15100797073),(459,37783396411920547626352665),(473,14027407560),(475,123709286916241),(476,1080994767620636842),(484,26296202859673312393682958),(491,1085491219147604110),(500,1085494517279801458),(502,8855256894083166822423),(508,16175186127),(514,140752589103249),(520,247724369865023502),(522,1364706691409035286),(527,1080987066475348001),(532,14295916658),(533,14430134386),(542,1116992773749678110),(544,1121520016233332893),(545,96721666330352371823403040),(554,100948589850123809736286222),(576,16174915754),(595,91277921235013572783104045),(606,1099002567986659442),(613,15504007282),(628,132506319167658),(643,23757471843),(662,15168348274),(664,1117016966630621298),(704,127558852591730),(734,140752589152413),(744,9445854480805909438578),(785,34155991763778153507840032),(788,14429634674),(819,15089887040847405711394),(821,34156139337725794039750688),(823,3547439),(826,136903627317362),(838,3383583),(841,3514655),(842,3547423),(845,270241818246037521),(855,3350827),(858,3481903),(861,9150548930945954291766),(873,16107978959),(883,123155906691105),(892,1802445),(904,3514711),(907,16175087821),(933,1843405),(937,26296202859679909463449614),(938,8855364996965891448886),(941,11806479219253095694365),(945,8265069173412978876431),(1006,1117015867252736089),(1134,3383655),(1135,2941249),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,69518842983037269615321177),(1144,871584749913088801011032358944),(1146,2941215),(1148,3449209),(1154,3383599),(1156,26599578134303431016497166),(1181,1441214006924009504),(1182,14206428078128464511811598),(1186,34154220687175000105730080),(1194,1396182408629731366),(1205,2213825479221526577166),(1209,3514721),(1211,1445708812874547232),(1212,3481935),(1216,3449143),(1223,3383607),(1224,36574286156372784414244886),(1226,2629943),(1229,195611453197918226425913270294),(1230,3449175),(1238,23878056036510077672480790),(1240,14508844000472858901004302),(1243,9150593984536427307062),(1245,1117015865104793657),(1252,194067829227552),(1256,2213825487468333629454),(1257,3383631),(1263,123709354033359),(1269,13208413754460270542886),(1270,2066251526631850164238),(1275,3481969),(1276,1914091971019407408),(1279,10551929453568162258958),(1295,2213825487468602064910),(1302,13208332681418425950255),(1310,34154183771167204275593238),(1319,131951059410991),(1323,3449191),(1324,2213825487468602114080),(1325,13893181582),(1330,1704143),(1332,118211594543254),(1342,12323339334091253866566),(1350,8486186851289478258712),(1354,34156139337732942140399648),(1364,6715263390866586460175),(1366,8486511180284925698087),(1368,1720525),(1377,29319698144468883111936022),(1380,29319698112917294823981070),(1384,12987052816778589241376),(1385,1117015863494377505),(1404,810742502202261534),(1409,130855844045002),(1410,1071974922908721354),(1415,130855776895057),(1419,10551929453568162258970),(1421,1974497),(1426,7452921503326864146454),(1458,127004197142558),(1463,563003285641232413),(1465,15089999657227509891106),(1466,1310879),(1473,36574175471422334782791712),(1489,1585320400517685280),(1493,2097359),(1498,4169432579003828797472),(1501,136351656902713),(1505,1441205211099496473),(1520,297137347494716231541116469282),(1525,2097393),(1531,1071983720075436198),(1534,2097383),(1536,1071983720075436191),(1537,16712081639),(1546,7600878300365559554063),(1548,2040049),(1577,252227419736555537),(1581,4827785482278861670450123736801302),(1597,1441214007192444960),(1602,130857387704463),(1613,75264524574524632911257745),(1614,10671562897),(1618,711647911263723535),(1619,927828394320977935),(1628,34155954681116278529400854),(1632,1080987069696835665),(1641,8486321976872633163830),(1642,1302561),(1648,12987016787981637378080),(1662,871584748658485019619367772192),(1663,255041945181199821217651351566),(1664,108202698242195238399959087),(1666,74962256325246109491724454),(1674,963870386419859479),(1694,85772108693537),(1696,8486430102296889712670),(1704,8486430115490425069607),(1713,9150620988537844391975),(1722,100949106358957323512569887),(1723,11437373169657520111647),(1724,14508844018487257410486286),(1727,123155906756641),(1736,4612231005115496464416),(1753,113260167282749),(1754,108202661326189092844003375),(1770,34155364385307570097881113),(1775,10551893420373096783894),(1783,1116992772810154000),(1794,12986944727638753320992),(1797,29319661111355401872654367),(1798,11806997156850347401248),(1802,11843372698606636367901),(1817,13872496536165609562167),(1818,13097638680887109738530),(1819,141302681043040),(1821,1117005969499996217),(1824,55916988558237004380626976),(1825,9187311809207024689182),(1835,279803768576604364068803043350),(1836,8855473096552094556231),(1837,5030631862445306618670890688569376),(1842,963853891463290969),(1848,7261716728910819203424703360581662),(1879,36574175471422334178689049),(1880,1360149213027319846),(1887,1008919576832491553),(1888,1035951070201561121),(1903,871584749322576784880501506073),(1906,927828394321231905),(1909,16926990787607296603275286),(1910,8855364983771751915550),(1912,11807033199947459985440),(1915,8486322008206566809616),(1920,1035914782559182865),(1921,1117024661197946937),(1922,8855473083357954695207),(1927,8855364983772758269967),(1928,10671595673),(1933,8486322015906839584791),(1939,15200626076826045120544),(1961,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa7407d84e90331 0x4fc0ce82190362 0x2ff4265813d029e 0x67200bc0110b42) (w 0x1a3436a8331061a 0x5c2033c0110086 0x4fc0cd822903ce 0x19a03bc02f0022)) (q (w 0x1a4435a8077057e 0x440e380550086 0x440e94067805e 0x1fc460c87f4810b) (w 0x71c23b806d072e 0x1f9a043c02f0022 0x441058087010a 0x2962042c7e90f36))) (q (q (w 0x1fc4121817103ce 0x67460c819b061a 0x21415f8113027e 0xbc0088d7f00ce) (w 0x11402c40858026 0xbc470681ed0f22 0x1b5403b82bf1276 0x10c348868d0d6a)) (q (w 0x440e3802f00aa 0x116029810e8087 0x4408c805102e1 0x1fd41a48b8280b3) (w 0xbc12387e700b2 0x2c6c3f880170fde 0x1dc15f810680ef 0x21458d80170086)))) (q (q (q (w 0x3da021c0110026 0x67404b84b50af2 0x6940098171099a 0x4ec16280110316) (w 0x762009c043010a 0x10e009801101a2 0x4e203bc0d30c51 0x4a042c02f0122)) (q (w 0x662043c01100ee 0xe8402882010366 0x98c088811d0a5a 0x14600885a10996) (w 0x19ac07c863f1cc9 0x6c017802718f6 0x2460ad83768117 0xc3406a81e70116))) (q (q (w 0x8f4758408b813e 0x1eac4198aad0592 0xbc06a81e70116 0x28f46698ac28117) (w 0x26a04ac3e508ee 0x25140b080750db2 0x1ec413881a30ef2 0x6c01780950f42)) (q (w 0x1eac51e883280eb 0x3354007813500ea 0x4c017808b04be 0xb2406c400f8162) (w 0x3c1445d8cd50117 0x224c3d9889f1012 0xbc058800f1076 0x1154670400f8026))))) (q (q (q (q (w 0x1c0400d83e500ea 0x4ec12180c90e4e 0x37544194075805e 0x21412f80750f56) (w 0x11c00d802f0486 0x1d6099813b0272 0xfb4782808b1175 0x224c3d9889f1012)) (q (w 0x4cc09d80751076 0x4c00d802f001e 0x2ec0ad8080801f 0x1e9c41780e710ee) (w 0xbc028800f10de 0x20fa007c0870036 0xdfc476832f094e 0x2945da88eb0872))) (q (q (w 0x90c47883e500da 0x1b6c4fb86d5120a 0x1b649d86dd12e6 0x1ecc72c80651171) (w 0x4472d806d1076 0x22e2032c02f05d2 0x1940a587b3072e 0x195c5fe82e90122)) (q (w 0x2eec043801b0fba 0x3064007c02f001e 0x1b600880c480cb 0x16e3dc805b0f6d) (w 0x1b2c20d87110341 0x97c29682a70a62 0xc34047809f0af2 0x2ec07c8b251786)))) (q (q (q (w 0xd5400c405b80b6 0x21bc44b889104ee 0x1d6008802f0f56 0x4403a809100b5) (w 0x1b43ee801b1776 0x3e0078065010e 0x20cc41f83971081 0x6c00780790f42)) (q (w 0x3e03280870fba 0x97c77b804d006d 0xbc15380830552 0x1ec41388778806f) (w 0x16e1f680bb0f4e 0x16c041804b006d 0x20ba025c07f005e 0x263c4e9804b0502))) (q (q (w 0x6c05c86d50db2 0x16f403b8d3d149e 0x2cc329802f00fe 0x4c0088c19001e) (w 0x16842658c008097 0x4404b874b0402 0x3bc44ca803680cb 0xbc5dd8a4f00b6)) (q (w 0x4403b801b072a 0x4c007804b00ca 0x4c66a800f1636 0x2e0c5f5883a801f) (w 0x1e401780770d76 0x2a45fe8839107e 0x12c5dd800f0022 0x193a007c0430026)))))) (q (q (q (q (q (w 0x132c36940138b3a 0x300c008800f006f 0x12e2158b048087 0x16e1d183b314c9) (w 0x293c4d884111519 0x16c52d83fb008e 0x16e0078a65005e 0xbc23b803f0321)) (q (w 0x740b9406587ba 0x194419806b07fe 0x6c532805b0f42 0x168c1d1804b1a2a) (w 0x10c00883c7038e 0x32e43f7405b801e 0x16c3cd87df0fe2 0x168c1d1804b1a2a))) (q (q (w 0x3c00883c7038e 0x4a021c043005e 0x3c02180138ca2 0x132c64281948087) (w 0x16e00785a70022 0x168c00883a30095 0x6f2032c00f0097 0x8ec47c899d08f6)) (q (w 0x27b434781c91ac6 0x2a344ff87530792 0xbc0ca80470792 0xf1c0e3801b1776) (w 0x20ea035c011001e 0x3abc02e883307ae 0x20fc35d8781019a 0xe8c03587a11072)))) (q (q (q (w 0x71c5dd8c530036 0xbc008800f078e 0x10c0328d1500b6 0x4400783c7038e) (w 0x25cc6c88ede80bb 0xaa43f486cb090a 0x963fb87f5004a 0x2c468a842b14d1)) (q (w 0x1f7c3f781a3004a 0x2eec02d805d0f36 0xf1c0e3802f0086 0x2992012c011001e) (w 0x946bf82c507fe 0x3e00780a7001e 0x966b180cd1559 0x3a021c01102f1))) (q (q (w 0x63a02dc0110cea 0x237c516405d868e 0x3c6c6a087f10716 0x90c4d840658186) (w 0x1fa455687631126 0x27b402a8d5080d7 0x23d451640759c16 0x3c3c72c88af13fe)) (q (w 0x2dbc43e40778fe2 0x1fe72b82430f8e 0x10436a83e50885 0x222020c2430d1a) (w 0x200443e8db305c6 0x18bc29d80411bbe 0x1d415f82c70582 0x1fc121847308da))))) (q (q (q (q (w 0xe2c7768e148083 0x10602087f70f76 0x26c428382c11c69 0x3c1444f80770792) (w 0x1043f88f0f1012 0x106017801100d6 0x43c121805319fd 0x1fa43f887e51dda)) (q (w 0x30c78d80c100ca 0x2c92032c011005e 0x104235834f0742 0x3c017806500d6) (w 0x1065fe805b0036 0x20ec41784c506b1 0x20d43e088331082 0xbc02087df0ff6))) (q (q (w 0xf944fc86908083 0x24c01340018002 0x1d5c2d9863f0c82 0x21f44d88039009e) (w 0x354443a88711002 0xb04317853b0002 0x90c03a82bf058e 0x2ff400d8011005e)) (q (w 0x1ce446e8034804f 0x18bc1918e40806b 0x3404283853b0e5e 0x1f941a980351b6a) (w 0x9c3f587f70fde 0x6c017801100d6 0x36d2013cbfd00b6 0x90c01a8cff008a)))) (q (q (q (w 0x3043f487e51dda 0x4401380c31e36 0x16c00d8bfd005e 0x7e41608056804f) (w 0x24f44d6899b0a0e 0x1dc06189ff0392 0x202443b8f05113e 0xbc00887f11e1e)) (q (w 0x15e26886f8808b 0x16c00d80270089 0x10402b834f17fa 0xb3c03e4027801e) (w 0x20cc41d8c15105e 0x1f7c020c7fb106a 0x30645d5802f004e 0x440a8402780b2))) (q (q (w 0x194558820280cb 0x3c00880658856 0xb2c6b189ac80ef 0x1ac12180751c76) (w 0x1f600d802f0186 0x11403e80ab0fd1 0x2ff400880770036 0x88400d407d804e)) (q (w 0x20e460a82430eaa 0x1ec41f883b105e 0x44017807d1066 0x59a03dc02717fa) (w 0x3bac4c88287009e 0x23a40c983c9128a 0x1844dd88971126 0x4401780c3004a))))))) (q (q (q (q (q (q (w 0x2e0a012c04b0036 0x1fbc3f887f508ea 0x188a027c43d0fd2 0x20ec41c853d161e) (w 0x94419883f136e 0xe8c025801b009e 0x2ff4017807b0b46 0x8543094025804e)) (q (w 0x11d413e8e3300ea 0x5fc1a988b30596 0x377c34788f900aa 0xb422d40278186) (w 0x68c1aa8d011336 0x106c0ee83df004e 0x1a3c4ce8a570252 0x30c01780551bbe))) (q (q (w 0x2fac01240278036 0x138c0e080e2804b 0x14095402d9b22 0x1c6c34a89d3009f) (w 0x7a450f407b8e4e 0xb623a802c80fb 0x9403fc0cb03b1 0x2f82012c00f0022)) (q (w 0x25ac6bc8cff03f6 0xf941a9800102fe 0xb0412180c300aa 0x263c0188b168003) (w 0x30c008802f0d1a 0x2dcc1b184e28063 0x3c9c63d80818c86 0xe439380310daa)))) (q (q (q (w 0x21c4400887d1362 0xb1c0008d5110ea 0x114035824300ea 0x182401780110186) (w 0x16c01780410036 0x47c52c400180a2 0xc8c3578b73152a 0x1504397873100a6)) (q (w 0x34042838cff0a7e 0x68c01a8db50486 0x1fc43f28eed0fee 0x1fac3ef87e90fde) (w 0x6c02880010fb6 0x195c017801100b6 0x18471b4001804a 0x25dc3ad4031804a))) (q (q (w 0xfc25a4035898a 0xdc017801b0062 0x19340088b030096 0xc600083a3004a) (w 0x12ec02380bd0ef9 0xc6c25a819507f6 0x1fdc0d180350f76 0x1f7c3f487ef0fe2)) (q (w 0xdc58183dd0062 0xe8c012864d005e 0x82000c0110002 0xfa2018c9090836) (w 0x267422e820106a2 0x774347841b0852 0x1c5c01780551bbe 0xa8a01cc0110996))))) (q (q (q (q (w 0x20401483231c0a 0xf7c0e4868d0e36 0x230402a8ddf06a6 0x30c453880d10f6) (w 0xd44389845a8053 0xb2c23a8c5b001a 0xe2006c0c30c9a 0xbc006887b0052)) (q (w 0x30c00884cb0ca2 0x1d8c06b89fe801b 0x30c00689bb112e 0x6c0088b65005e) (w 0x9400086510086 0x440188b64801b 0xb4c05640298036 0x1c9c016866f06ce))) (q (q (w 0x802018cad11592 0x84011842901d6 0xc41ee83e70f02 0x26dc4208029017e) (w 0x20cc41f882f182a 0x6c00687fb106a 0x132c02180e10e2e 0x44017851d16ca)) (q (w 0x940008651001e 0x38ec016887a801b 0x6c71b802710fa 0x199c11d807c8043) (w 0xb5c1698b73053e 0x2fc03d802d01be 0x20e460a8841015e 0x20d4419883f105e)))) (q (q (q (w 0x1dc00d80210ff6 0x1944006802f0b5a 0x6a006c0250002 0x1fd43fb802d00ca) (w 0x44006843d0fd2 0x940008651001e 0x94326800107f2 0x6007801100fe)) (q (w 0x67c18c831d05b5 0xbc4d8896b13da 0x21ea006c00f01b6 0xaa2010cd63135a) (w 0x1b5402a898f1aa2 0x84165893b13da 0x5b427e40218486 0x1294017803d055e))) (q (q (w 0x8e329800f080a 0x11c6538217066d 0xbc02e8a4f1362 0x101405984a50022) (w 0x960008653001e 0xafc0f3848100e1 0x4c65383c9127a 0x30c01181a3004a)) (q (w 0x10140598011005e 0x4e0008653001e 0x168c1d182171605 0x1404b882f0047) (w 0xc7c0068701038a 0x2aa43e082410006 0x210400e88390f02 0xbc00987fb106a)))))) (q (q (q (q (q (w 0x101405986090022 0x6c0008653001e 0x84022400d80b6 0x3c0a009c0c3005e) (w 0x33c1658e3b011a 0xee2010c00d0186 0x66c0f38d05031a 0x90c18f89d1143e)) (q (w 0x7441d8c150f82 0x93c01b80211082 0x132c2d080430036 0x340008011005e) (w 0x9621489de8043 0x7444d882410091 0x101465382af0346 0x30c00982070caa))) (q (q (w 0x4e017800f01b6 0x1b54380868d009d 0x90c3ad896b039e 0x1c040024027863e) (w 0x1e04001869b038a 0x9c41d8655080a 0x305441787c1063e 0x20d4420801d1072)) (q (w 0x3c01780130ff6 0x1601280228007 0x84123801b0006 0xe00680010022) (w 0x1fc418f82070f75 0x1f94653827113a2 0x1df412081a3001e 0x44002400d805e)))) (q (q (q (w 0x1014006801a800b 0x1f7c007865300b6 0x140088b650fde 0x39c412181968027) (w 0x6c006800b008a 0x4c21e87f5048e 0x400780050fee 0x445b287ef0346)) (q (w 0xe01780030fbe 0x66c15f82b913d5 0x1f9c08282b71a82 0x3c400782470196) (w 0x90c10581c7078e 0x1fc43fa853d005e 0x5c3f780111636 0x4001805900ce))) (q (q (w 0xe60180508003 0x2fdc01580150141 0x3c02b852d0402 0x132c373818b0276) (w 0x414680e10b42 0x18a005c0030022 0x107a006c99d14ae 0x260400640139832)) (q (w 0x1d8c1aa82270d66 0x3601781011d7e 0x5600081810dcd 0x4040618243001a) (w 0x3b040a68aad00f2 0x4c01780010016 0x11bc085400d8002 0x8a422d845d0076))))) (q (q (q (q (w 0x1d8c1aa8d751ea6 0x1a4c38880151d7e 0x1b2436586b512f2 0x3456989bb1aee) (w 0x5340058ec1155a 0x62c086802f0186 0x408080790022 0x12cc20a80688017)) (q (w 0x27c06a811b03ce 0x1cc100802b01fe 0x3c02b834f005e 0x360088b651a82) (w 0x106c4bc8a7d0971 0x4e15581150d92 0x97c0378e430019 0x1fbc0d1800f0026))) (q (q (w 0x445b28d41005e 0x1cec3378144801b 0xa140fb8db50d5a 0x2c40608033021e) (w 0x90c67f8053001a 0x40409d80091dda 0x2d943f781a30fb6 0x15c1a7802f00f2)) (q (w 0x3c00880010316 0x326c2e88af88013 0x3afc004865102d2 0x3c02b8015069e) (w 0x437380110316 0x352004c00b0fd2 0xbc0d1822903ce 0x140c25e400d84be)))) (q (q (q (w 0x28c6da85ef0836 0x23e44ce8a570c26 0x184a009c011005e 0x2374072875f0bf2) (w 0x43c1428db50d7e 0x3200bc011005e 0x4c359801700a6 0x2554154825f013a)) (q (w 0x5475f8d410032 0x1fbc0d187db071a 0xbc03c801116ca 0x245698475087a) (w 0x2c3f480010202 0x3c008807e8013 0x98467f8f008017 0x3b946528a4f07ba))) (q (q (w 0x17c05981a50882 0x1e4080813b005e 0x3c0058009040e 0x3600880010316) (w 0x32945278cff0399 0xf741db85811dca 0x804196838f070a 0x12d404b82ed0746)) (q (w 0x4ec01784cd00ae 0x2410380790202 0x40c5800f0016 0x1473840138022) (w 0x68c121853d0572 0x1fdc21e87f10fea 0x340098b650fde 0x2c03c8009040e)))))))) (q (q (q (w 0xbc000828d0316 0x522000c00f0022 0x32438087271746 0x161f7804d0486) (w 0xe001806d025d 0x260008c9d001d 0x3c443e380050ef5 0x2640178035001e)) (q (w 0x1dc00d801f05e6 0x293c00180011982 0x4053802f0012 0xb2002c00119aa) (w 0x2e3c587951bde 0x38dc18f89c919f9 0x2c1208beb000e 0x7c00d8c19005e))) (q (w 0x14004800300ee 0x40078b7502be 0x466a8001014e 0xc0fe800e8007) (w 0x31c0ec40038002 0x3c00880010006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h32 h59 h61 h67 h77 h95 h96 h97 h109 h111 h117 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3993,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1087 18),Z2047,Z2995⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,(R u18 Z1302 18),Z2240,Z3434⟩,⟨Z619,(R u61 Z1467 61),(R Z2486 u111 111),Z3688⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),(R (R u117 Z2751 117) u125 125),Z3901⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4028,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R Z1150 u31 31),Z2080,Z3115⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,Z2266,Z3496⟩,⟨(R Z720 u77 77),Z1525,Z2598,Z3761⟩,⟨Z926,(R u117 (R u109 Z1886 109) 117),(R u127 (R u117 Z2843 117) 127),Z3923⟩⟩,⟨⟨⟨Z287,(R Z4049 u126 126),Z287,Z287⟩,(R u32 Z1190 32),(R u98 Z2148 98),(R u61 Z3186 61)⟩,⟨⟨Z528,(R Z4167 u126 126),Z528,Z528⟩,(R u32 Z1395 32),Z2343,Z3561⟩,⟨(R u32 Z780 32),(R u34 Z1723 34),Z2654,Z3795⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z2903,Z3944⟩⟩,⟨⟨⟨Z335,Z4088,Z335,Z335⟩,Z1236,Z2211,Z3324⟩,⟨Z586,Z1428,(R (R Z2456 u47 47) u64 64),Z3620⟩,⟨Z805,Z1780,Z2693,Z3860⟩,⟨(R u82 Z1011 82),Z2014,Z2948,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4009,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1103 82),Z2054,Z3071⟩,⟨⟨Z401,Z4121,Z401,Z401⟩,(R u18 Z1308 18),Z2250,Z3452⟩,⟨Z632,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u117 Z2525 117),Z3706⟩,⟨(R u18 Z896 18),(R u98 Z1828 98),Z2768,Z3907⟩⟩,⟨⟨⟨Z184,(R Z4033 u126 126),Z184,Z184⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2096 109),(R Z3119 u123 123)⟩,⟨⟨(R Z484 u2 2),Z4150,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1366 u31 31) u59 59),Z2270,Z3517⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z948,(R u34 Z1910 34),(R u127 Z2850 127),Z3929⟩⟩,⟨⟨⟨Z308,Z4056,Z308,Z308⟩,(R u32 Z1199 32),(R u98 Z2157 98),Z3197⟩,⟨Z545,(R u32 Z1400 32),(R u109 Z2356 109),Z3577⟩,⟨Z784,(R u98 Z1737 98),Z2665,Z3816⟩,⟨(R u18 Z981 18),Z1965,Z2908,Z3950⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4099,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3333⟩,⟨Z594,Z1440,Z2472,Z3637⟩,⟨Z812,(R u67 Z1790 67),Z2699,Z3864⟩,⟨Z1026,Z2021,(R (R Z2961 u123 123) u125 125),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4017,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1113 82),Z2058,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R u82 Z1322 82),Z2255,Z3464⟩,⟨Z680,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R u117 Z2783 117),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1177 u95 95),(R u34 Z2119 34),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,Z1381,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3536⟩,⟨(R (R Z772 u77 77) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2636,Z3774⟩,⟨Z952,(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨Z315,Z4061,Z315,Z315⟩,Z1212,Z2170,(R u127 Z3295 127)⟩,⟨(R u67 Z555 67),(R u32 Z1406 32),(R u109 Z2364 109),Z3602⟩,⟨Z790,Z1746,Z2678,Z3829⟩,⟨(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z2912,Z3955⟩⟩,⟨⟨⟨Z362,Z4106,Z362,Z362⟩,(R (R Z1282 u73 73) u81 81),Z2227,Z3352⟩,⟨Z610,(R Z1445 u96 96),Z2476,Z3661⟩,⟨Z821,Z1799,(R u117 Z2736 117),Z3872⟩,⟨(R u117 Z1058 117),Z2039,Z2966,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4023,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1121 82),Z2063,Z3109⟩,⟨⟨(R u1 Z415 1),(R Z4140 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1329 82),Z2259,Z3489⟩,⟨Z715,(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1852,(R u127 (R u117 Z2834 117) 127),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R u34 Z2128 34),(R u61 Z3182 61)⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,(R Z1391 u123 123),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3543⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R Z2646 u123 123),Z3791⟩,⟨(R u67 Z962 67),(R u98 Z1937 98),Z2896,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4079,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1224,(R (R Z2193 u47 47) u59 59),Z3317⟩,⟨(R Z561 u73 73),(R u32 Z1413 32),Z2435,Z3616⟩,⟨(R u32 Z794 32),(R Z1770 u3 3),Z2682,Z3842⟩,⟨(R u82 Z1000 82),(R Z2009 u111 111),(R u61 Z2931 61),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z378,Z4111,Z378,Z378⟩,(R u18 Z1290 18),Z2231,Z3395⟩,⟨Z614,(R u61 Z1456 61),(R Z2482 u111 111),Z3680⟩,⟨(R Z829 u96 96),(R u34 Z1803 34),(R u117 Z2745 117),Z3895⟩,⟨(R u18 Z1077 18),Z2043,Z2978,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3995,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1093 18),Z2051,Z3001⟩,⟨⟨Z392,Z4117,Z392,Z392⟩,(R u18 Z1303 18),Z2241,Z3439⟩,⟨Z620,Z1478,Z2488,Z3697⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),(R (R u117 Z2752 117) u125 125),Z3902⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4030,(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1151 u31 31) u55 55),(R Z2089 u45 45),Z3116⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1349,Z2267,Z3498⟩,⟨(R Z721 u77 77),Z1532,Z2604,Z3762⟩,⟨Z935,(R u117 (R u109 Z1892 109) 117),(R u127 (R u117 Z2846 117) 127),Z3924⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,(R u32 Z1191 32),(R u98 Z2151 98),(R u61 Z3187 61)⟩,⟨Z531,Z1397,Z2344,Z3566⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2655,Z3799⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),Z2904,Z3945⟩⟩,⟨⟨⟨Z336,Z4091,Z336,Z336⟩,Z1238,(R (R Z2217 u111 111) u123 123),Z3325⟩,⟨Z588,Z1429,(R (R Z2458 u47 47) u64 64),Z3632⟩,⟨Z807,(R u67 Z1781 67),Z2695,Z3861⟩,⟨(R u82 Z1012 82),Z2016,Z2958,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4011,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1107 82),Z2055,Z3085⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,Z1311,Z2252,Z3458⟩,⟨(R Z643 u45 45),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R Z2776 u53 53),Z3909⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z1158,(R u109 Z2102 109),(R Z3120 u123 123)⟩,⟨⟨Z497,(R Z4151 u126 126),Z497,Z497⟩,(R (R Z1367 u31 31) u59 59),Z2271,Z3521⟩,⟨(R (R Z748 u31 31) u47 47),(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),Z3769⟩,⟨(R u67 Z949 67),(R u34 Z1911 34),(R u127 Z2852 127),Z3931⟩⟩,⟨⟨⟨Z309,Z4057,Z309,Z309⟩,(R u32 Z1200 32),(R u98 Z2160 98),(R Z3203 u64 64)⟩,⟨(R u67 Z546 67),(R u32 Z1401 32),(R u109 Z2357 109),Z3578⟩,⟨(R u32 Z785 32),(R u98 Z1739 98),Z2670,Z3823⟩,⟨(R u18 Z982 18),(R (R Z1979 u47 47) u55 55),Z2909,Z3952⟩⟩,⟨⟨⟨Z346,(R Z4101 u126 126),Z346,Z346⟩,Z1265,Z2223,Z3335⟩,⟨Z601,(R Z1441 u96 96),Z2473,Z3639⟩,⟨Z814,(R u67 Z1791 67),(R u117 Z2729 117),Z3865⟩,⟨(R Z1048 u53 53),Z2025,(R Z2963 u125 125),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4018,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1115 82),Z2059,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1323 82),Z2256,Z3465⟩,⟨Z694,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R u117 Z2789 117),Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1179 u95 95),(R u34 Z2122 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z513,Z4156,Z513,Z513⟩,(R Z1388 u95 95),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3539⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2641 u123 123),Z3784⟩,⟨(R u67 Z953 67),(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3936⟩⟩,⟨⟨⟨Z316,Z4062,Z316,Z316⟩,Z1214,Z2174,(R u127 Z3296 127)⟩,⟨(R u67 Z556 67),(R u32 Z1407 32),Z2368,Z3613⟩,⟨(R u32 Z791 32),Z1751,Z2679,Z3830⟩,⟨(R u18 Z986 18),(R Z2005 u111 111),(R u61 Z2918 61),Z3957⟩⟩,⟨⟨⟨Z373,Z4107,Z373,Z373⟩,(R (R Z1285 u73 73) u81 81),Z2228,Z3357⟩,⟨Z611,(R Z1446 u96 96),Z2477,Z3665⟩,⟨(R Z824 u96 96),(R u34 Z1800 34),(R u117 Z2738 117),Z3874⟩,⟨(R u117 Z1064 117),Z2040,Z2968,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4025,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1126,Z2064,Z3110⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1331 82),Z2261,Z3491⟩,⟨Z716,(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨Z917,(R (R Z1877 u45 45) u53 53),(R u127 Z2837 127),Z3919⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1184 32),(R u34 Z2134 34),(R u61 Z3183 61)⟩,⟨⟨Z522,(R Z4164 u126 126),Z522,Z522⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3553⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),Z2647,Z3792⟩,⟨(R u67 Z963 67),(R u98 Z1942 98),Z2898,Z3940⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4081,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1227,(R (R Z2195 u47 47) u59 59),Z3318⟩,⟨Z565,Z1418,Z2446,Z3617⟩,⟨(R u32 Z796 32),Z1777,Z2690,Z3849⟩,⟨(R u82 Z1007 82),(R Z2010 u111 111),Z2932,Z3961⟩⟩,⟨⟨⟨Z380,Z4112,Z380,Z380⟩,(R u18 Z1293 18),Z2233,Z3397⟩,⟨Z615,(R u61 Z1457 61),(R Z2483 u111 111),Z3683⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R u117 Z2747 117) u125 125),Z3896⟩,⟨(R u18 Z1081 18),Z2044,Z2981,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4002,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1094 18),Z2052,(R Z3016 u126 126)⟩,⟨⟨Z395,Z4118,Z395,Z395⟩,(R u18 Z1305 18),Z2242,Z3445⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),(R Z2511 u53 53),Z3703⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z2753,Z3904⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4031,(R u67 Z174 67),(R u67 Z174 67)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2091 109),Z3117⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1363 u31 31) u59 59),Z2268,Z3501⟩,⟨Z724,Z1534,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R Z938 u3 3),Z1905,(R u127 (R u117 Z2847 117) 127),Z3926⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4053,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1192,(R u98 Z2152 98),Z3195⟩,⟨(R u67 Z543 67),Z1398,Z2345,Z3572⟩,⟨Z782,(R u98 Z1735 98),Z2656,Z3800⟩,⟨(R u18 Z973 18),(R u98 Z1950 98),Z2906,Z3947⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4095,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1239,(R (R Z2219 u111 111) u123 123),Z3327⟩,⟨Z590,Z1430,(R (R Z2459 u47 47) u64 64),Z3633⟩,⟨Z808,(R u67 Z1782 67),Z2696,Z3862⟩,⟨Z1021,Z2019,(R (R Z2959 u123 123) u125 125),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4013,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1108 82),Z2056,Z3091⟩,⟨⟨Z403,(R Z4123 u126 126),Z403,Z403⟩,(R u82 Z1316 82),Z2253,Z3460⟩,⟨Z671,Z1500,(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R Z2778 u53 53),Z3911⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,Z1161,(R (R Z2114 u73 73) u97 97),(R Z3121 u123 123)⟩,⟨⟨Z498,(R Z4152 u126 126),Z498,Z498⟩,Z1369,Z2273,Z3524⟩,⟨(R (R Z749 u31 31) u47 47),(R u32 Z1623 32),Z2623,Z3771⟩,⟨Z950,(R u34 Z1912 34),Z2859,Z3932⟩⟩,⟨⟨⟨Z310,Z4058,Z310,Z310⟩,(R u32 Z1202 32),(R u98 Z2161 98),(R u127 Z3250 127)⟩,⟨(R u67 Z547 67),Z1403,(R u109 Z2359 109),Z3579⟩,⟨(R u32 Z787 32),(R u98 Z1740 98),Z2671,Z3826⟩,⟨(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),Z2910,Z3953⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4103,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1268,Z2224,Z3337⟩,⟨Z606,(R Z1442 u96 96),Z2474,Z3641⟩,⟨Z816,(R u67 Z1792 67),(R u117 Z2732 117),Z3866⟩,⟨Z1051,Z2028,(R (R Z2964 u123 123) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4020,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1119 82),Z2061,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),Z2257,Z3467⟩,⟨Z695,(R u32 Z1504 32),(R u98 (R u82 Z2577 82) 98),Z3730⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2795,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1180 u95 95),(R u34 Z2125 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z515,(R Z4157 u126 126),Z515,Z515⟩,(R (R Z1389 u95 95) u123 123),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3540⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2642 u123 123),Z3787⟩,⟨(R u67 Z960 67),(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨Z320,Z4063,Z320,Z320⟩,Z1215,Z2179,(R u127 Z3298 127)⟩,⟨Z557,(R u32 Z1411 32),Z2370,Z3614⟩,⟨Z792,Z1763,Z2680,Z3831⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R u61 Z2919 61),Z3958⟩⟩,⟨⟨⟨Z374,Z4108,Z374,Z374⟩,(R (R Z1286 u73 73) u81 81),Z2229,Z3359⟩,⟨Z612,Z1447,Z2478,Z3668⟩,⟨(R Z826 u96 96),(R u34 Z1801 34),(R u117 Z2739 117),Z3875⟩,⟨(R (R Z1070 u69 69) u81 81),Z2041,Z2969,Z3979⟩⟩⟩,⟨⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1129,Z2067,Z3112⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2262,Z3493⟩,⟨(R Z718 u77 77),(R u32 Z1515 32),Z2594,Z3759⟩,⟨Z922,(R u109 Z1880 109),(R u127 Z2840 127),Z3920⟩⟩,⟨⟨⟨Z249,Z4047,Z249,Z249⟩,Z1186,(R u34 Z2137 34),(R u61 Z3184 61)⟩,⟨⟨Z524,Z4165,Z524,Z524⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3559⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2652,Z3793⟩,⟨(R Z965 u81 81),(R u98 Z1943 98),Z2899,Z3941⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4085,(R u67 Z333 67),(R u67 Z333 67)⟩,(R Z1234 u96 96),(R (R Z2196 u47 47) u59 59),Z3319⟩,⟨Z572,Z1423,Z2448,Z3618⟩,⟨(R u32 Z797 32),Z1778,Z2691,Z3854⟩,⟨(R u82 Z1008 82),Z2011,Z2946,Z3963⟩⟩,⟨⟨⟨Z383,(R Z4113 u126 126),Z383,Z383⟩,(R u18 Z1297 18),Z2235,Z3399⟩,⟨Z616,(R u61 Z1465 61),(R Z2484 u111 111),Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R (R u117 Z2748 117) u125 125),Z3897⟩,⟨(R u18 Z1082 18),Z2045,Z2990,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4005,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1095 18),Z2053,(R Z3017 u126 126)⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R u18 Z1306 18),Z2249,Z3449⟩,⟨Z630,(R (R (R Z1496 u77 77) u95 95) u125 125),(R Z2513 u53 53),Z3704⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),Z2767,Z3906⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4032,(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R Z1154 u31 31) u55 55),Z2093,(R Z3118 u123 123)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R (R Z1364 u31 31) u59 59),Z2269,Z3505⟩,⟨Z735,(R (R Z1548 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R Z941 u3 3),(R u34 Z1906 34),(R u127 Z2849 127),Z3928⟩⟩,⟨⟨⟨Z300,Z4054,Z300,Z300⟩,(R u32 Z1197 32),(R u98 Z2154 98),Z3196⟩,⟨Z544,(R u32 Z1399 32),(R Z2354 u45 45),Z3575⟩,⟨(R u32 Z783 32),(R u98 Z1736 98),Z2664,Z3813⟩,⟨(R u18 Z974 18),Z1958,Z2907,Z3949⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4097,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1260,(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨Z593,Z1436,(R (R Z2460 u47 47) u64 64),Z3635⟩,⟨Z810,Z1789,Z2697,Z3863⟩,⟨Z1023,Z2020,(R (R Z2960 u123 123) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4015 u126 126),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1109 82),Z2057,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,(R u82 Z1319 82),Z2254,Z3463⟩,⟨Z677,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R u117 Z2782 117),Z3912⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4038,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1176 u95 95),Z2117,(R Z3122 u123 123)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4154,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1370,(R u109 Z2307 109),Z3525⟩,⟨(R (R Z750 u31 31) u47 47),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2624,Z3773⟩,⟨(R u67 Z951 67),(R u34 Z1916 34),Z2871,Z3933⟩⟩,⟨⟨⟨Z314,Z4059,Z314,Z314⟩,Z1211,Z2166,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127)⟩,⟨Z548,Z1404,(R u109 Z2362 109),Z3582⟩,⟨(R u32 Z789 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2673,Z3828⟩,⟨(R u18 Z984 18),(R (R Z1983 u47 47) u55 55),Z2911,Z3954⟩⟩,⟨⟨⟨Z353,Z4105,Z353,Z353⟩,Z1274,Z2226,Z3339⟩,⟨Z607,(R Z1443 u96 96),Z2475,Z3644⟩,⟨Z818,(R Z1793 u97 97),(R u117 Z2733 117),Z3868⟩,⟨(R u117 Z1053 117),Z2031,Z2965,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4022,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1120 82),Z2062,Z3108⟩,⟨⟨(R u1 Z414 1),Z4139,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1328 82),Z2258,Z3488⟩,⟨Z710,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3745⟩,⟨(R u82 Z914 82),Z1850,(R Z2805 u126 126),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1181 u95 95),(R u34 Z2126 34),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨Z518,Z4162,Z518,Z518⟩,(R (R Z1390 u95 95) u123 123),(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3542⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 Z1632 32) u64 64),(R Z2645 u123 123),Z3789⟩,⟨Z961,(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z4064 u126 126),(R Z321 u3 3),(R Z321 u3 3)⟩,Z1218,(R (R Z2191 u47 47) u59 59),(R (R Z3316 u96 96) u126 126)⟩,⟨(R u67 Z558 67),(R u32 Z1412 32),(R Z2381 u126 126),Z3615⟩,⟨(R u32 Z793 32),(R Z1768 u3 3),Z2681,Z3832⟩,⟨(R u82 Z998 82),(R Z2008 u111 111),Z2922,Z3959⟩⟩,⟨⟨⟨Z377,Z4110,Z377,Z377⟩,Z1288,Z2230,Z3388⟩,⟨Z613,(R u61 Z1454 61),Z2481,Z3670⟩,⟨(R Z827 u96 96),(R u34 Z1802 34),(R u117 Z2742 117),Z3881⟩,⟨Z1076,Z2042,Z2977,(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4027,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1135,Z2068,Z3114⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),Z2265,Z3495⟩,⟨(R Z719 u77 77),(R u32 Z1516 32),Z2597,Z3760⟩,⟨Z924,(R u117 Z1881 117),(R u127 Z2841 127),Z3922⟩⟩,⟨⟨⟨Z262,Z4048,Z262,Z262⟩,(R u32 Z1187 32),(R u98 Z2145 98),(R u61 Z3185 61)⟩,⟨⟨Z525,(R Z4166 u126 126),Z525,Z525⟩,Z1394,Z2342,Z3560⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2653,Z3794⟩,⟨Z970,(R u98 Z1944 98),Z2900,Z3943⟩⟩,⟨⟨⟨Z334,Z4087,Z334,Z334⟩,Z1235,Z2200,Z3321⟩,⟨Z574,Z1424,Z2453,Z3619⟩,⟨Z804,(R u67 Z1779 67),Z2692,Z3858⟩,⟨(R u82 Z1009 82),Z2013,Z2947,Z3964⟩⟩,⟨⟨⟨Z385,Z4115,Z385,Z385⟩,(R u18 Z1299 18),Z2236,Z3412⟩,⟨Z617,(R u61 Z1466 61),(R Z2485 u111 111),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R u117 Z2750 117) u125 125),Z3900⟩,⟨(R u18 Z1083 18),Z2046,Z2994,Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
