import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2521582 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783085) (lf 12765570287955624935450) (lf 86871082516496)) (node (lf 113810124955787) (lf 103366643826842) (lf 860201) (lf 138554169589866)) (node (lf 50031738707987) (lf 50033081278475) (lf 16443408564) (lf 50031738707987)) (node (lf 12416524425) (lf 123709085573321) (lf 3473723) (lf 12416524425))) (node (node (lf 13356032135) (lf 1466419) (lf 8389369947) (lf 131951596797976)) (node (lf 936845489248239752) (lf 106115557187757) (lf 15772237994) (lf 936845489248239752)) (node (lf 10551960966121102983190) (lf 1053962173263995018) (lf 139104060407996) (lf 10551960966121102983190)) (node (lf 129205167055019) (lf 5704933395) (lf 3244363) (lf 129205167055019))) (node (node (lf 10403029131) (lf 12685090997) (lf 1135030266232520916) (lf 123156980039726)) (node (lf 99516071190675) (lf 12953551024) (lf 139104127639725) (lf 99516071190675)) (node (lf 2214797329) (lf 14027432077) (lf 3227907) (lf 2214797329)) (node (lf 11879686285) (lf 16443449557) (lf 3391851) (lf 11879686285))) (node (node (lf 25840603750411) (lf 101716906541208) (lf 123709890961617) (lf 128655746220096)) (node (lf 828746454143238280) (lf 5973286983) (lf 132506990739664) (lf 828746454143238280)) (node (lf 1324083581899038726) (lf 114363102445710) (lf 3195173) (lf 1324083581899038726)) (node (lf 792729753094504590) (lf 6510288969) (lf 3424633) (lf 792729753094504590)))) (node (node (node (lf 9799024774) (lf 97318524493969) (lf 120410684874907) (lf 105562780467216)) (node (lf 113811198697607) (lf 35738222026805) (lf 16108036264) (lf 113811198697607)) (node (lf 102815008776331) (lf 12175328513094859710474) (lf 1693423836420964408) (lf 102815008776331)) (node (lf 58827026571307) (lf 123709085573265) (lf 3408193) (lf 58827026571307))) (node (node (lf 110511187370119) (lf 1378133375302656018) (lf 6510321741) (lf 102265185058846)) (node (lf 5570224147) (lf 139101174472885) (lf 62129722712109) (lf 5570224147)) (node (lf 87421510402190) (lf 6241755211) (lf 8658067569) (lf 87421510402190)) (node (lf 1053937981860438154) (lf 14295916691) (lf 3277139) (lf 1053937981860438154))) (node (node (lf 13624270987) (lf 16443220149) (lf 6510338139) (lf 1523770)) (node (lf 17044108140563) (lf 1745097) (lf 1135039063399416012) (lf 17044108140563)) (node (lf 6509830161) (lf 1695823) (lf 3350935) (lf 6509830161)) (node (lf 1433647) (lf 14564352199) (lf 3309933) (lf 1433647))) (node (node (lf 43433863667727) (lf 33539064422427) (lf 15101264080) (lf 123159127523406)) (node (lf 972878684850667656) (lf 14027399367) (lf 7852548179) (lf 972878684850667656)) (node (lf 1384489) (lf 62127843434573) (lf 3211559) (lf 1384489)) (node (lf 96218677297294) (lf 15101272277) (lf 3375485) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 132503030849681) (lf 120960977551514) (lf 128652524994576)) (node (lf 7600842271574514024582) (lf 68723570860085) (lf 1630362445917470794) (lf 7600842271574514024582)) (node (lf 120409073868939) (lf 129207314784459) (lf 14020102025498824900700) (lf 120409073868939)) (node (lf 58827026554891) (lf 132505178579089) (lf 3178821) (lf 58827026554891))) (node (node (lf 900812294115631238) (lf 4094074931) (lf 123709890978005) (lf 123155906297886)) (node (lf 10403094675) (lf 1581121) (lf 68727060930605) (lf 10403094675)) (node (lf 87421510402190) (lf 5436448781) (lf 1056865) (lf 87421510402190)) (node (lf 7315234859) (lf 5973385299) (lf 3490139) (lf 7315234859))) (node (node (lf 95117487743115) (lf 35737953542169) (lf 6376087583) (lf 1835104)) (node (lf 87421443301511) (lf 5302181895) (lf 1974385) (lf 87421443301511)) (node (lf 160532187676712) (lf 12322848423588720590862) (lf 3383707) (lf 160532187676712)) (node (lf 25841409253391) (lf 1728711) (lf 3408241) (lf 25841409253391))) (node (node (lf 113809185431691) (lf 1414163272302936090) (lf 6644359207) (lf 123159932829786)) (node (lf 3959676955) (lf 14564335817) (lf 203417436438578) (lf 3959676955)) (node (lf 7046832169) (lf 53331750412305) (lf 3326251) (lf 7046832169)) (node (lf 35737416622097) (lf 14564270233) (lf 3359103) (lf 35737416622097)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 53332555817037) (lf 1245208)) (node (lf 936828446616682632) (lf 68723839311917) (lf 130307900137643) (lf 936828446616682632)) (node (lf 981886983952621706) (lf 129207314768011) (lf 139104127525053) (lf 981886983952621706)) (node (lf 102816082665643) (lf 132506252353681) (lf 3293509) (lf 102816082665643))) (node (node (lf 2885804043) (lf 12416622771) (lf 139103053766861) (lf 1425454)) (node (lf 12013756563) (lf 11806492703664302850080) (lf 139104396091627) (lf 12013756563)) (node (lf 6509830175) (lf 15906480331) (lf 8657838145) (lf 6509830175)) (node (lf 11879686315) (lf 14564368595) (lf 3490145) (lf 11879686315))) (node (node (lf 17043571204107) (lf 4362543129) (lf 106390194929471084095537232) (lf 119859250413626)) (node (lf 10671546503) (lf 13490512007) (lf 13577380161132188794928) (lf 10671546503)) (node (lf 12081004712) (lf 113813078204559) (lf 3473695) (lf 12081004712)) (node (lf 1360112928808026126) (lf 1777753) (lf 3391859) (lf 1360112928808026126))) (node (node (lf 96217938927759) (lf 103916399583387) (lf 1908841) (lf 128657893703776)) (node (lf 50029859659795) (lf 15638012041) (lf 958517) (lf 50029859659795)) (node (lf 15637749927) (lf 62128917192721) (lf 3162419) (lf 15637749927)) (node (lf 62126769446957) (lf 1794139) (lf 3473791) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 12765570287405265141786) (lf 95667175669776)) (node (lf 113811198697611) (lf 103366643761306) (lf 7584161865) (lf 138554572243056)) (node (lf 50031738707979) (lf 58829174300683) (lf 7852597337) (lf 50031738707979)) (node (lf 15637881001) (lf 132505178595529) (lf 3522875) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 68725987057749) (lf 138548666662936)) (node (lf 1204243) (lf 139101174472891) (lf 1941613) (lf 1204243)) (node (lf 10551960966121102983182) (lf 1053962173398212746) (lf 1056863) (lf 10551960966121102983182)) (node (lf 129204361715851) (lf 6107586579) (lf 3342667) (lf 129204361715851))) (node (node (lf 13624254603) (lf 12416622741) (lf 1135030266232520908) (lf 128654538260526)) (node (lf 117108257235091) (lf 12953518256) (lf 139104396091597) (lf 117108257235091)) (node (lf 4362346521) (lf 15906611405) (lf 3260675) (lf 4362346521)) (node (lf 15906250925) (lf 16443482325) (lf 3457387) (lf 15906250925))) (node (node (lf 43432789794827) (lf 1531963) (lf 123709823844560) (lf 131954281152576)) (node (lf 972861642219094152) (lf 7047028807) (lf 132506990739632) (lf 972861642219094152)) (node (lf 96218610196615) (lf 113813011087502) (lf 3227941) (lf 96218610196615)) (node (lf 96768768688294) (lf 53332287234073) (lf 3449251) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 132503030849705) (lf 120960977617098) (lf 113259361976336)) (node (lf 113811198828687) (lf 35738222026797) (lf 15638003880) (lf 113811198828687)) (node (lf 120407194820747) (lf 12175328519691929477130) (lf 1693423836420833336) (lf 120407194820747)) (node (lf 58827831877675) (lf 132505178595473) (lf 3440961) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 102816485367955) (lf 8389402717) (lf 105563719991326)) (node (lf 5570256915) (lf 139101174472877) (lf 68726792478797) (lf 5570256915)) (node (lf 10671571094) (lf 7315497035) (lf 8658067553) (lf 10671571094)) (node (lf 1053944578930204810) (lf 14698569875) (lf 3359067) (lf 1053944578930204810))) (node (node (lf 11476885643) (lf 16443154581) (lf 6510338127) (lf 1572928)) (node (lf 1252013892092182534) (lf 1745101) (lf 1080994218401956012) (lf 1252013892092182534)) (node (lf 6510092321) (lf 44535523139655) (lf 3482023) (lf 6510092321)) (node (lf 26941189349415) (lf 1777875) (lf 3342701) (lf 26941189349415))) (node (node (lf 81605370723237347941498886) (lf 32439015923739) (lf 876643) (lf 128656685744206)) (node (lf 972878684850651272) (lf 14564270279) (lf 7852417075) (lf 972878684850651272)) (node (lf 3288670247) (lf 53331750412361) (lf 3162411) (lf 3288670247)) (node (lf 1450033) (lf 14564368537) (lf 3391869) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 106114751766673) (lf 120410617757850) (lf 131951059927056)) (node (lf 114908697059465) (lf 68723570860077) (lf 1630362445917470762) (lf 114908697059465)) (node (lf 837756402512576650) (lf 129207314800843) (lf 14020102025498824900668) (lf 837756402512576650)) (node (lf 58827831861259) (lf 132506252353737) (lf 3195205) (lf 58827831861259))) (node (node (lf 900812294652502150) (lf 4094107701) (lf 123709890977997) (lf 128653464518686)) (node (lf 10403111059) (lf 35738222010417) (lf 13429734148749316948012) (lf 10403111059)) (node (lf 2214846489) (lf 7315628109) (lf 1056833) (lf 2214846489)) (node (lf 3288702989) (lf 6241820755) (lf 3318163) (lf 3288702989))) (node (node (lf 112711552868493) (lf 4362543157) (lf 6375989279) (lf 1917034)) (node (lf 10671562903) (lf 1468216364308684806) (lf 62129722695729) (lf 10671562903)) (node (lf 1417385) (lf 12322848423038629232654) (lf 3244303) (lf 1417385)) (node (lf 1360113478899417126) (lf 1728663) (lf 3441009) (lf 1360113478899417126))) (node (node (lf 87420906365063) (lf 1414162721943142426) (lf 196819561496646) (lf 128657491050586)) (node (lf 6107160603) (lf 15638077641) (lf 203416228479026) (lf 6107160603)) (node (lf 7046897705) (lf 62127843434513) (lf 3408175) (lf 7046897705)) (node (lf 62126769446959) (lf 123709622493337) (lf 3383707) (lf 62126769446959)))) (node (node (node (lf 11208351879) (lf 132504104607889) (lf 68725987057755) (lf 105563317338136)) (node (lf 7674638247921714299016) (lf 8389140541) (lf 15839617226) (lf 7674638247921714299016)) (node (lf 10478164998020239933460) (lf 1053962173398221003) (lf 139104597410012) (lf 10478164998020239933460)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 3342661) (lf 129204361732267))) (node (node (lf 5033287691) (lf 12685058227) (lf 139103322218709) (lf 105564793733166)) (node (lf 14161240211) (lf 106115490054320) (lf 132507057873101) (lf 14161240211)) (node (lf 35736342749201) (lf 13758980237) (lf 3162371) (lf 35736342749201)) (node (lf 12684992683) (lf 14832804051) (lf 3514795) (lf 12684992683))) (node (node (lf 25840603766799) (lf 3825541145) (lf 106390194929471084095537184) (lf 113262583201856)) (node (lf 1253401) (lf 13893165191) (lf 13577380161131920359472) (lf 1253401)) (node (lf 1368103) (lf 114363102478534) (lf 3490079) (lf 1368103)) (node (lf 97318524510375) (lf 6510288981) (lf 3424627) (lf 97318524510375))) (node (node (lf 113810124972175) (lf 102816351084699) (lf 925801) (lf 131956428636256)) (node (lf 32437673615371) (lf 1663051) (lf 139104664330421) (lf 32437673615371)) (node (lf 12416589993) (lf 123709085573325) (lf 3277107) (lf 12416589993)) (node (lf 35737416572945) (lf 50033349713947) (lf 3506559) (lf 35737416572945))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 121510733439131) (lf 1179664)) (node (lf 96217938911367) (lf 102816283967642) (lf 7584161833) (lf 96217938911367)) (node (lf 102815008776339) (lf 58829979607051) (lf 7047159865) (lf 102815008776339)) (node (lf 15637749897) (lf 114912858284177) (lf 3350935) (lf 15637749897))) (node (node (lf 84122371432583) (lf 3557187603) (lf 6510321749) (lf 95668115193886)) (node (lf 1812127763) (lf 139100906021045) (lf 68727060930667) (lf 1812127763)) (node (lf 10551960966121102950414) (lf 1679437) (lf 25636634718) (lf 10551960966121102950414)) (node (lf 129205167022219) (lf 1522266157712302098) (lf 3457359) (lf 129205167022219))) (node (node (lf 10403045515) (lf 16443187381) (lf 1135028616763703500) (lf 131953073193006)) (node (lf 116560313360530) (lf 178126521466952) (lf 139104396091565) (lf 116560313360530)) (node (lf 6509830169) (lf 15906480269) (lf 3293443) (lf 6509830169)) (node (lf 15906349229) (lf 14832803989) (lf 3178861) (lf 15906349229))) (node (node (lf 25840603750407) (lf 33539064487979) (lf 15101296856) (lf 138551351017536)) (node (lf 972878684850667668) (lf 5973352521) (lf 132506990543024) (lf 972878684850667668)) (node (lf 11678318759) (lf 1712209) (lf 3309861) (lf 11678318759)) (node (lf 96768768688270) (lf 6510288921) (lf 3187075) (lf 96768768688270)))) (node (node (node (lf 4764852231) (lf 106114751783057) (lf 990912328639266970) (lf 119856431841296)) (node (lf 7600770206283894702214) (lf 4362575931) (lf 1925227) (lf 7600770206283894702214)) (node (lf 120409073901723) (lf 120410416455883) (lf 1693423835615526968) (lf 120409073901723)) (node (lf 32438747488267) (lf 132506252353741) (lf 3473729) (lf 32438747488267))) (node (node (lf 110511187435657) (lf 12081062034) (lf 8389369941) (lf 113260301500446)) (node (lf 5570453523) (lf 1135011022429913260) (lf 68726792478765) (lf 5570453523)) (node (lf 10671571086) (lf 6241787981) (lf 8658067521) (lf 10671571086)) (node (lf 3288703019) (lf 119860996235410) (lf 3391835) (lf 3288703019))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 6510338079) (lf 1687630)) (node (lf 87421443301523) (lf 14228750536) (lf 1135037413930401964) (lf 87421443301523)) (node (lf 35736342700049) (lf 12322848423588720623686) (lf 3514795) (lf 35736342700049)) (node (lf 26941189349391) (lf 1777863) (lf 3285391) (lf 26941189349391))) (node (node (lf 87420906365067) (lf 1414163272303001642) (lf 7047241767) (lf 131955220676686)) (node (lf 1269787) (lf 15638012103) (lf 203417436569682) (lf 1269787)) (node (lf 3825541159) (lf 62127843434569) (lf 3244331) (lf 3825541159)) (node (lf 35737416622125) (lf 15101272265) (lf 3416479) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 132504104607917) (lf 1810525) (lf 138548129792016)) (node (lf 114910844559497) (lf 8389107771) (lf 1630362445917274154) (lf 114910844559497)) (node (lf 981871590588432522) (lf 120410416439435) (lf 14020102025498824769596) (lf 981871590588432522)) (node (lf 10994520702001000833034) (lf 123709085524113) (lf 3227973) (lf 10994520702001000833034))) (node (node (lf 900812294652559497) (lf 3825639445) (lf 139103322218715) (lf 131951999451166)) (node (lf 12013723795) (lf 11806492703664571351072) (lf 13429788191944845393964) (lf 12013723795)) (node (lf 2214846481) (lf 14027432139) (lf 8657969249) (lf 2214846481)) (node (lf 7315267629) (lf 6241853525) (lf 3375457) (lf 7315267629))) (node (node (lf 112161729912970) (lf 3825639449) (lf 1843297) (lf 1966192)) (node (lf 10268893319) (lf 13893181639) (lf 13577380161132188991568) (lf 10268893319)) (node (lf 1482921) (lf 114912858300615) (lf 3211543) (lf 1482921)) (node (lf 1360113478899417102) (lf 1630359) (lf 3457393) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 103916399648939) (lf 196819561496614) (lf 131956025983066)) (node (lf 6107389979) (lf 14027399305) (lf 2007157) (lf 6107389979)) (node (lf 11879653543) (lf 62128917192781) (lf 3457327) (lf 11879653543)) (node (lf 62125695688721) (lf 123709622395033) (lf 3408255) (lf 62125695688721)))) (node (node (node (lf 13355835527) (lf 7084346957107568115856) (lf 6510321755) (lf 113259898847256)) (node (lf 936845489248256140) (lf 8389107757) (lf 15839617194) (lf 936845489248256140)) (node (lf 10478164998020239933452) (lf 981897982156300426) (lf 139104597409980) (lf 10478164998020239933452)) (node (lf 129205167038635) (lf 1728595) (lf 3211591) (lf 129205167038635))) (node (node (lf 2885902347) (lf 12148170901) (lf 139103322218701) (lf 113261375242286)) (node (lf 14161436819) (lf 106115490054320) (lf 132507057873069) (lf 14161436819)) (node (lf 53328528793617) (lf 14832771277) (lf 3187075) (lf 53328528793617)) (node (lf 15906218155) (lf 16443416787) (lf 3424615) (lf 15906218155))) (node (node (lf 43432789811215) (lf 106115288703129) (lf 106390194929471084095471648) (lf 119859653066816)) (node (lf 48932092846103) (lf 113263121064070) (lf 132507057856689) (lf 48932092846103)) (node (lf 3154452519) (lf 936862535504150670) (lf 3522847) (lf 3154452519)) (node (lf 97318524510351) (lf 53332287332377) (lf 3252619) (lf 97318524510351))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 7584161833) (lf 138553498501216)) (node (lf 50029859659787) (lf 50033081294923) (lf 16913440980) (lf 50029859659787)) (node (lf 11879653513) (lf 132505178595533) (lf 3359035) (lf 11879653513)) (node (lf 62126769446953) (lf 12765570287955625001034) (lf 3539327) (lf 62126769446953))))) (node (node (node (node (lf 1204363) (lf 106114751783081) (lf 121510733373595) (lf 102264245534736)) (node (lf 113810124955783) (lf 1548349) (lf 132506789159081) (lf 113810124955783)) (node (lf 120407194820755) (lf 12175256455500821782538) (lf 1693423836420964440) (lf 120407194820755)) (node (lf 1400875) (lf 132506252353743) (lf 3375425) (lf 1400875))) (node (node (lf 92918464454791) (lf 3959840787) (lf 68725987057741) (lf 1294366)) (node (lf 3422740499) (lf 139100906021037) (lf 62129722712141) (lf 3422740499)) (node (lf 87421577519247) (lf 5436448843) (lf 1056893) (lf 87421577519247)) (node (lf 837765199746654346) (lf 14698586323) (lf 3490127) (lf 837765199746654346))) (node (node (lf 11476787339) (lf 12685058197) (lf 1135030266232471756) (lf 138550143057966)) (node (lf 1237015) (lf 1679561) (lf 139104127393965) (lf 1237015)) (node (lf 4362346513) (lf 8707854109071898132620) (lf 3326211) (lf 4362346513)) (node (lf 15906218125) (lf 16443416725) (lf 3244397) (lf 15906218125))) (node (node (lf 43432789794823) (lf 33539064487963) (lf 15101296848) (lf 119860592590926)) (node (lf 7969822186296669536392) (lf 7047094345) (lf 132506722107568) (lf 7969822186296669536392)) (node (lf 11275657350) (lf 53331750412365) (lf 3326245) (lf 11275657350)) (node (lf 96768768655502) (lf 5973286937) (lf 3219847) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 132504104607919) (lf 120960977617050) (lf 123154966773776)) (node (lf 7600842263877932630150) (lf 68723839311931) (lf 59930564976683) (lf 7600842263877932630150)) (node (lf 120409073868947) (lf 129206509478091) (lf 2072701) (lf 120409073868947)) (node (lf 58827831894059) (lf 123709085556881) (lf 3522881) (lf 58827831894059))) (node (node (lf 110512261243017) (lf 1482805) (lf 8389369933) (lf 119857371365406)) (node (lf 10134659219) (lf 1135012671898681516) (lf 68727060930637) (lf 10134659219)) (node (lf 10671538318) (lf 7315529805) (lf 1056881) (lf 10671538318)) (node (lf 4094009387) (lf 1744981) (lf 3473755) (lf 4094009387))) (node (node (lf 13624500363) (lf 1515577) (lf 6376087631) (lf 1785946)) (node (lf 10268893331) (lf 1630279) (lf 1135039063399170220) (lf 10268893331)) (node (lf 53330676293649) (lf 12322848423588720623630) (lf 3547567) (lf 53330676293649)) (node (lf 26941189316623) (lf 14564253847) (lf 3375473) (lf 26941189316623))) (node (node (lf 96216999387275) (lf 1414163272303001626) (lf 7047012391) (lf 138552290541646)) (node (lf 2080595979) (lf 13490512009) (lf 203417436569650) (lf 2080595979)) (node (lf 3825606697) (lf 62128917192783) (lf 3309867) (lf 3825606697)) (node (lf 35737416622121) (lf 15101272217) (lf 3539325) (lf 35737416622121)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 53332555817045) (lf 86871619387416)) (node (lf 792713258540826760) (lf 68723839311925) (lf 1630361895557480490) (lf 792713258540826760)) (node (lf 981886983952621714) (lf 129206509461643) (lf 14020102025498287898684) (lf 981886983952621714)) (node (lf 10994736881380184383498) (lf 132505178546321) (lf 3260741) (lf 10994736881380184383498))) (node (node (lf 1138699) (lf 7852236853) (lf 139103053766869) (lf 138549069316126)) (node (lf 14161207443) (lf 11806492703664571285536) (lf 13429788193594314162220) (lf 14161207443)) (node (lf 4362346527) (lf 14832738507) (lf 8657969217) (lf 4362346527)) (node (lf 7315365933) (lf 5973385237) (lf 3408225) (lf 7315365933))) (node (node (lf 1171471) (lf 4362543145) (lf 53332555735073) (lf 2064508)) (node (lf 10671546515) (lf 113812943986823) (lf 13577380161132188991536) (lf 10671546515)) (node (lf 1482925) (lf 114912858300559) (lf 3490077) (lf 1482925)) (node (lf 1360113478899384334) (lf 118761350283414) (lf 3482023) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 103916399648923) (lf 196819158614054) (lf 138553095848026)) (node (lf 32437673615379) (lf 15638143177) (lf 1024117) (lf 32437673615379)) (node (lf 12416524455) (lf 62128917192777) (lf 3522863) (lf 12416524455)) (node (lf 35737416605713) (lf 1008925627771322520) (lf 3441023) (lf 35737416605713)))) (node (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 68725718605901) (lf 119856968712216)) (node (lf 936845489248256136) (lf 106115557187765) (lf 129758144315562) (lf 936845489248256136)) (node (lf 1302559) (lf 1053955576194228362) (lf 139104597278908) (lf 1302559)) (node (lf 102816082649227) (lf 6107603027) (lf 3162443) (lf 102816082649227))) (node (node (lf 5033385995) (lf 16443154611) (lf 1008927827197329612) (lf 119858445107246)) (node (lf 7748434236364146507923) (lf 12953551032) (lf 139104127639757) (lf 7748434236364146507923)) (node (lf 53330676293663) (lf 15906513101) (lf 3195139) (lf 53330676293663)) (node (lf 12685025453) (lf 14832836821) (lf 3457383) (lf 12685025453))) (node (node (lf 43433863553039) (lf 106115288604825) (lf 106390194929471083827036192) (lf 123158187999296)) (node (lf 119309428007063) (lf 1646665) (lf 132507057660081) (lf 119309428007063)) (node (lf 3154436103) (lf 114363102478478) (lf 3178789) (lf 3154436103)) (node (lf 97318524477583) (lf 5973385241) (lf 3375481) (lf 97318524477583))) (node (node (lf 96217938911371) (lf 103366643826858) (lf 860233) (lf 131957099724906)) (node (lf 50031738740763) (lf 58829979639883) (lf 16913440948) (lf 50031738740763)) (node (lf 15637815465) (lf 114912858316945) (lf 3391803) (lf 15637815465)) (node (lf 62126769446929) (lf 12765570287955625000986) (lf 83572547584016) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x190630781f50c81 0x1a160fa81ff0c75 0x1a1430181f30c11 0x1a1617882cc8c07) (w 0x1a1e1b182e906bd 0x752344c60309b5 0x17cc2c3468b80b6 0x19ec1f286208d1b)) (q (w 0x1a3e1bf835e8c43 0x17822c7c54f0b1d 0x174a2c5c58b0bc6 0xae22e9c5e10bc6) (w 0xfc416645e183fe 0x1a4e23d85068d23 0x15462a885f10a49 0x17c234ac5f30b69))) (q (q (w 0x14942da86978be6 0x15f234dc45f0d33 0xde4300457d8be6 0x16cc2b2469d8c6a) (w 0xb1434fc1510b32 0x16fe2a585be8d43 0x1a5c2ef46a388ee 0x102a352c5250d2f)) (q (w 0xcd434246a78626 0x17c42f985ce8d53 0xdfc1c282cc8d57 0x1ab62a7855c870b) (w 0x158c357c5dd0b8d 0x1abc2ca46b1896a 0x7a225ac2c5096a 0x7cc15c46af8342)))) (q (q (q (w 0x1ad620e86748d67 0x17f22fdc5fb0a49 0x15762ae85250a9e 0x1ade09780b30259) (w 0x18a235cc28d0569 0x48a35dc6250342 0x11ec34446bd81fe 0x1afe0c781d48d13)) (q (w 0x4ee09f813b0c1d 0x117c360c50509b5 0x161c2da85cf0572 0x15e62f285788d87) (w 0x1382362c2ed0915 0xee435446c78972 0x1044207846508ce 0x1b2625c849a8d53))) (q (q (w 0x16da365c25d02b1 0x11a22dbc5eb0bda 0x34c09546cd870e 0x1b46069812e8d9f) (w 0x38a369c08b0259 0x193236ac3ef01a6 0x2236bc6390116 0x16e236cc63900fe)) (q (w 0x175c2d246db8b76 0x1b761c984688b4b 0x16222d3c5bb0b4d 0x16aa2c4c5eb0bda) (w 0x17b42bf45ab8be6 0x17ce1c082cc8aff 0x1194234843d0876 0x17ce21985f28dbf))))) (q (q (q (q (w 0x1492370c3ef08c9 0x10ec16645f78bee 0x70c16046e3887a 0x1b9e15585210dcb) (w 0x1042365c25f0d95 0x1a42374c439061a 0x22c33343eb87d6 0x152c2ba46918c7e)) (q (w 0x1bae1ea83628aeb 0x45e08c8007022d 0x15da08cc37b0599 0x80416045778a9e) (w 0x10e416646ed8556 0x1bc62f685ea8ddf 0x11722adc54d0ab5 0x1b2a2a6c54d0b72))) (q (q (w 0x8040ac45b98542 0x16e62dc86488de7 0x159a37ac5910589 0x1a7a2a4c1510a92) (w 0x104211ac2c5046a 0x3340954567862a 0x1bce10386f28d3f 0x2237bc2a30501)) (q (w 0x127a37cc109020a 0x22c09846fb8342 0x1bfe10782bc8dfb 0x4aa358c6b102a1) (w 0xe4c3714701820e 0x16b62f685ac8e07 0x1952382c2d506c1 0x1562381c6570e06)))) (q (q (q (w 0x14c432f45598b4a 0x14c432847078a66 0xaac10a82c08e13 0x1c361e280c48e17) (w 0xcdc166470f848e 0x1c3a388c46706b6 0xc54205470f815e 0xadc34685f08e27)) (q (w 0x1c5614d868d8a4a 0x1c3238bc29b0c8d 0x11ac319470d8162 0x1c6e23586788e33) (w 0x122a38ec19f03c9 0x1c7e27284e305e6 0x139a2aec55d0249 0x1752390c2f105ee))) (q (q (w 0x108433847238a96 0xcfc26747258cfa 0xa540c782708e4f 0x54c0ab82608e53) (w 0x1cb60f882b88e57 0x1cbe167839d07ad 0x9fc14180b90459 0x176e2f185da8e63)) (q (w 0xd841b183350641 0x1cd625184e28e67 0x139c271833f0999 0x1ce624584e68e6f) (w 0x1c7c26682c7067e 0x1cf616d83608e77 0x103c2098337063d 0x104c1e883628e7f)))))) (q (q (q (q (q (w 0x8e16d80228e83 0x4aa3a1c0870011 0x162415a474581ae 0xb6c1b145898a2a) (w 0x194422686268e8f 0xab612082ac8e93 0x3643a5c0d70011 0x42c06c80088e9b)) (q (w 0x1d3e097812d0166 0x1d4611c82410501 0x4bc09680d90df1 0x1c0606b87008ea7) (w 0x1d5604080870012 0xa0414281bb0351 0x1d662f2853a8eaf 0x1d6e0a880010abe))) (q (q (w 0x17623aec1890322 0xeac39f45d98bda 0x19343aa86268ebf 0x113422584490c9e) (w 0x1d860c781d88eab 0x18da3aac7550ca1 0x14ec000476389ee 0x1bc42e8453b8a7a)) (q (w 0x1d9627b84f08a7b 0x15ca3b3c1b90355 0x1d9c0f345738bda 0xbd401a476783d2) (w 0x1d3a011c1650046 0x112432740358eaa 0x1d3e16d873282cb 0xd601a81650ca1)))) (q (q (q (w 0x1d220b2c30d06c5 0xe0c1664035806a 0xd0c1ad84cf0e93 0x104c20883d1074e) (w 0x153e2a785828eab 0x4ba2c1c4f70a29 0x15f42f4476981b2 0x1dae043812e8afb)) (q (w 0x1db6025804d0941 0x1d523b7c4a30939 0xc4c250849b037a 0x11c02484a08eab) (w 0x1dce1e984128ee3 0x1dd61bc81f509b5 0x16323bbc4b90939 0x147a2a5c5d50a96))) (q (q (w 0x136a2eac4f5050e 0x12e428d477986f2 0x1df604280088ef7 0x12c3bfc0470259) (w 0x1bbe21b86ee8f03 0xeac20947838816 0x2dc0954785821e 0x1e1e1e08500816f)) (q (w 0x1e261f580cf07ad 0x1c4a3c5c10f081d 0xd8c1e882d50dde 0xb543774713862a) (w 0x170a3c6c3630816 0x16062c085c38bae 0x175e29082490a35 0x1e3e0dd81bf03c9))))) (q (q (q (q (w 0x59a3c8c17503c9 0x7940f48175003e 0xd8c1e8878c82eb 0x1d9c02581e88f1b) (w 0x146c12485008f27 0x160413847958a42 0x17022c0c18f092a 0x1dcc09847978bda)) (q (w 0x1e661c183608ee7 0x9b23cdc4df0995 0x15cc2e0479d8a9e 0x17061e185208ae7) (w 0x17ca2cfc5e50b3d 0x119423485f38862 0x1e861c384628f3f 0x41c3a1877d0c79))) (q (q (w 0x4bc09580450d22 0x178629185e08d23 0x13623a1c2a30a3d 0x7c4309477d83d6) (w 0x1e8e0e481f30c8a 0x13623d2c4a50a2d 0x178c2de47a7894a 0x178e022835e8b7b)) (q (w 0xb323d4c4330599 0x10cc20547ab877e 0x1ebe16a835a8f5b 0x1384272817f0915) (w 0xfa41f682cc8f63 0x1ed617582cc8f67 0xf5a3dbc7b308d1 0x1ecc23147b98f66)))) (q (q (q (w 0x1ea621887a88f77 0x4623dec46b0cc1 0x71437241198702 0x22c1b143818e4e) (w 0xb0c12082c08dcb 0x43ac85908f7f 0xa8c2224591858a 0xafc0bd82608eb3)) (q (w 0xe4c16642618582 0x1f0e036812c8f83 0x1f16327844f0c99 0x1f1e234833d08c9) (w 0x11923e4c0b3025d 0x146a3e5c46705e2 0xb2c22143c18782 0x20409744418882))) (q (q (w 0x1f36189835a8887 0x18e43e7c05b0c09 0x104c19b840e8fa3 0x1f561c784668fa7) (w 0x142e29286970a15 0x1a6422d469789ee 0x1f5e2d685f48d33 0xbf617e83010b21)) (q (w 0x103c205804d063d 0x14b414d82b48603 0x1f6e1a184cc8fb3 0x12423eec10d0501) (w 0xfcc16647df894a 0x11e427347e187ea 0x96415c850d03d6 0x1f061c687c08fc7))))))) (q (q (q (q (q (q (w 0x1f9617f80f30801 0x139c27081c30fb5 0x8fc124827e8fcf 0x1fae09a85fe8fd3) (w 0x7a23f6c41b0801 0x1342f147918f22 0xc3c25f849a8bc7 0x1fc603d83608fdf)) (q (w 0x117a3f9c36f09a9 0x85c16147f586d6 0x1fe62fa85248fef 0x1a623fdc42b0d31) (w 0x17b42fa47fd8836 0x14442f5c5250bd6 0x166e2cd82c48bdb 0x144a2fac1810585))) (q (q (w 0x20409847ff8bd2 0x17c434a84589003 0x1a562a785fc8be3 0x1892401c52504e6) (w 0x741ad480581e6 0xa54137480786be 0x202e02a809c9013 0x139c406c1830585)) (q (w 0x1a94349480f8432 0xd0c19f84628d4b 0x1aae35585249023 0xb12409c47b08e5) (w 0x14f428845958b2a 0xc443d6481589aa 0x3fe07f84008f5b 0x12d22ccc5990589)))) (q (q (q (w 0x17c429244b5836a 0x16c62dd85b08be3 0xc7234ac6950a49 0x205e24e849b009e) (w 0xffa34ac69504dd 0x11a23ebc5250fae 0x145240cc467077e 0x174091457d8afa)) (q (w 0xd941c486889037 0x1a4e29786928d13 0x1ff23f6c4490fd9 0x14b438a47fd8892) (w 0x1b0e29986c28e2b 0x22a2c5450001 0x14fc00045478a8e 0x15062a080008a7f))) (q (q (w 0x542000c5430001 0x15840a845438abe 0x15862b181508abf 0xb120a8c56502a1) (w 0x165c16245638b26 0x15962fe8524858b 0x155a292c5f90a49 0x17942b545578b76)) (q (w 0x14fe2f3853e8ad7 0x158a2afc5e70abd 0x17742a045638bce 0x15862ee85608a83) (w 0x22c9c5dd0b29 0x173416240018b9a 0x15162d98544858b 0x15c22cac5b30b31))))) (q (q (q (q (w 0x16142a345718b0a 0x16160bc86c48a8f 0x1ff22cbc33f0f35 0x54c39c45998a56) (w 0x1ec42d9c4cd0386 0x173607a88088b77 0x1a822eec34309c9 0x6a22f2c47f0902)) (q (w 0x2ec3ab45e78096 0x15442c345f9800e 0x1b1635584d88bfb 0x48a39cc4c30f61) (w 0x3b409645598ab2 0x100402b86250f37 0x16942d8834f0fca 0x169617f85250bf6))) (q (q (w 0xd841ad80490641 0x139c0e184cc8ffb 0x714265480989c2 0x10843f2481d8a3e) (w 0x208602381a8903f 0x143615c858b0a19 0xd3a2c5c21502b1 0x156602e83730ab2)) (q (w 0x1b12411c2a30a41 0xe7420746c5894a 0x209e19a840a904b 0x20a62fd855b0241) (w 0x20ae0f582870581 0x1c8c2f484db0a2a 0x10022d7c5af0b56 0x205c17d83570f36)))) (q (q (q (w 0x2014200479b8936 0x126c17d863f0f36 0x1ee43a686248f37 0xc5c1aa879b08a2) (w 0xe042d7849b102e 0x205425286430776 0x1054218863f06ca 0xb3421d86470c8a)) (q (w 0x174437885148b5f 0x205c31d86890e2e 0x129432185af0946 0x1054322847b102a) (w 0x10ec32384f70862 0xbf22d7c365059a 0x128c2f642fd8746 0x18f422784f7102e))) (q (q (w 0x190a2e8c63f070e 0x191c20a85d10b4a 0x18f422783650876 0x10c431f85af070e) (w 0x17ac28a45a5859a 0x17462c782b48b5f 0x16962d288190599 0xffa312c5fd0569)) (q (w 0x173628a85cd09d6 0x1df2275c4eb0a29 0x6f4267463b8946 0x18fe24d84a10c7b) (w 0x222d2c5a508c9 0xfa42d246438036 0x16542e445a5859a 0x12ce0db84b30b93)))))) (q (q (q (q (q (w 0x22322c073025d 0x191e20485e3100e 0x1192344c0d50011 0x12bc350471787d2) (w 0xa1c15f44b18962 0x85415082c08efb 0x1ee625284d48f37 0x18fa28dc81d0a35)) (q (w 0x3d42e648058626 0x152c26d45cd8842 0x924290454b8572 0x20761a187b08493) (w 0x12da416c3370935 0x17c2417c4910362 0x15242e545f186de 0xf061df83c08b97))) (q (q (w 0x11ec28448318f2a 0x20d625285109067 0x20de25c82c7102d 0x138241cc21b0581) (w 0x138a41dc2ed05d2 0xd32179c4e505e6 0xc7a196c32d0652 0x85c0ac483d8672)) (q (w 0x13b405683a4907f 0xc4424d43a589de 0x86c16143118976 0xd3401d830a9083) (w 0xccc25a430b86a2 0x12d623d84d509b6 0xca619983290921 0xa0a421c4f71069)))) (q (q (q (w 0x8ec11648458546 0x21261428283108f 0x212e17882f70d8d 0x119a426c5870571) (w 0xa3c346484f8f82 0x17e605e85f890a3 0xafc074870f01d5 0xa840ce82828e1f)) (q (w 0x215625784d490a7 0x104238bc717109d 0x130c3ca485785f6 0x3ac05780c490b3) (w 0x175415a40af81d2 0xd0c31e450b8a16 0x17ea2eac49b0942 0x15c096454d8a9a))) (q (q (w 0x216e25d849a8c7b 0x1a161df833d0d09 0x65242ec4bb09c1 0x13b242fc5430ad6) (w 0x872430c5f70bb6 0xb2c2d2421d8372 0xe7c17e45a58592 0x21763e0885c85fb)) (q (w 0x1ee2431c4a30a39 0x131428e47b986de 0x219e15082bc90cb 0x4b22e6c2950b99) (w 0xee4353486980f6 0x21b60de81a690d7 0x21be37a859f0611 0x1e52438c4c10a39))))) (q (q (q (q (w 0xd7a439c2cd097e 0xefc4354875808e 0x216e187885a90d7 0x1a9c20880bb0c8d) (w 0x30c05f46478626 0x16762b1859c8d4f 0x152243bc2c9087d 0x9fa0fcc1f903fa)) (q (w 0xb3c23948798546 0x1eae19b87aa90f7 0xafc16082130d95 0x16c4200487d8546) (w 0x15c1af487f8bf6 0x1a3e187868e9103 0x1d22441c33909c1 0xe0c3d7474986fa))) (q (q (w 0x212c1e082cc910b 0xce42d943c18972 0x220e44188088b67 0x8a22d9c5b30f61) (w 0xb9c23948878af6 0x22260c9849685cf 0x132a42cc2cb10b1 0xfb4231488b8596)) (q (w 0x21ce3718872911b 0xb1c175884b0ff9 0x223e1f686e29097 0x1382448c54f04e1) (w 0x1472449c2cd0686 0x1ec09748958386 0xffe07a83fe912f 0x6cc19883b70469)))) (q (q (q (w 0x46e08e811b02de 0x186208ec3e50c31 0x684142416f81a6 0x8d61f2816e8367) (w 0x792198c29b0cad 0x121425843b7830e 0x3ec2a344858906 0xa5c15a40f781ee)) (q (w 0x7bc2a140fb84a6 0x3f42a244b183da 0xcbc25b489981f2 0x7b40f781509137) (w 0xa0c11d8284913b 0xcc621e8330913f 0x79a450c3710c09 0x8440f248a380ea))) (q (q (w 0x229e0d08282914b 0x22a63c8816703d1 0x7a2455c23b0a3d 0x2ec20548ad8042) (w 0xee420748af8822 0xce418e48b1877e 0x119a459c4a1093a 0x97c16148b58712)) (q (w 0x97415f48b7842e 0xd8419b87b49173 0x14e42fd47b586be 0x7cc23d850c9177) (w 0x22f60bc81668a1b 0x22fe150829f02b1 0x230614180b904fd 0x18e436b80791141)))))))) (q (q (q (q (q (q (q (w 0x181403d864c8daf 0x1812450c37906de 0x48a461c65506e6 0x7a2462c0f308a2) (w 0x1dc1b048c782b6 0x1bbc20748c985b6 0x233611f822c9197 0x22467c4a309b1)) (q (w 0x752468c0b50032 0x8ec15748d38aee 0x235e05a800891ab 0x22a40b381530355) (w 0x2366454804b0ece 0x212246dc1af0eb5 0x5dc0b348dd833e 0x22a2470c1e711bf))) (q (q (w 0x8b2471c35f009e 0x23961418285053e 0x126a473c343099d 0x1252436c4a110da) (w 0x42c09645738ae6 0x23ae18984a091d3 0x23b60af815d0eb5 0x127a477c46b09d9)) (q (w 0xb4a478c2fb0946 0x176427842d38b3a 0x16762bb81d289e3 0x133a10ac21510cd) (w 0xa3c15b4867838a 0xb5c3cc48f383e2 0x23d617683608f33 0x14821c1c3831012)))) (q (q (q (w 0xce42504809898e 0x1a430048f7893a 0x16c30548f980be 0x136a47cc8f90c5a) (w 0x1a42ae48fb86e6 0x18ac09e860891fb 0x12f424e413d8cbe 0x24061b7834e91ff)) (q (w 0xa0a3f9c5350fe5 0x219e47b849d10ce 0x15ba3cec79d0ac9 0x208a2b7c1950a8a) (w 0x4ba481c4a3082a 0x1a7a482c0d1010a 0x6c0b3469f820e 0x664483c1e503c6))) (q (q (w 0x78c02286429213 0xa0c460864383ca 0x10141dd83ac9217 0x24360848008875b) (w 0x9fa487c0bd0825 0x5dc0f149118482 0xa9c398491382f6 0x17062e08500922b)) (q (w 0x245e0cd84c10939 0x24660cc878f0505 0x13fa488c2391221 0xde433644ff8b82) (w 0xf9430f45c186e2 0x246e3e084e68c3f 0x79248ec4b909c5 0x237c0f1491f810a))))) (q (q (q (q (w 0xbfc1a648df923e 0x248617f834e923f 0x1d120bac04b02e9 0x4341414923820a) (w 0x1d441168280924b 0x24a60278008924f 0x24ae20e842b0ced 0xa0a496c4f70c29)) (q (w 0x24be084812d008e 0x24c623287c70889 0x234609688d10501 0x25c04f834100a9) (w 0x234649788d08683 0x132a497c0850ed1 0x14740d089338686 0x24d612289110a3e))) (q (q (w 0x56414f822b04f9 0x9f60ee8201040e 0x128249bc1a11165 0x244c0ac49398342) (w 0x1cfa49dc2a1053e 0x111205bc007016e 0x1c9249ec2c70592 0x24f43e547259256)) (q (w 0x24ae25286328f97 0x24ce28e89330a3d 0x68439b493d848a 0x24d415f493f83c6) (w 0x58c4514935853e 0x67c00481591147 0x1bc00449418332 0x25064a081e500ea)))) (q (q (q (w 0x105421086a90c5d 0xe3c1ca82cc8d53 0x6400f81e69287 0x82c1028158928b) (w 0x1b8c377843e928f 0x117221fc3c3067a 0x11c0d5494986de 0x54c489894b83ce)) (q (w 0x135a4a6c17b02ee 0xa8c15e494f88f6 0x12e4124877a92a3 0x147421f85208493) (w 0x17ec2d3834e887f 0x118a4a9c44f05fe 0x12e428e49558f82 0x256617f862e92af))) (q (q (w 0xb324adc2ff0801 0x63c2494397872e 0x257e20d862e92bb 0xd7a4b0c31306bd) (w 0x14924b1c38900fa 0x21fa351c46b0d46 0xb2c1cd487f81ea 0x20c47149658592)) (q (w 0xb1c3f086dc91c7 0x162e10c858a92cf 0x1a1a1c1c2c70705 0x1c924b4c2c70642) (w 0x18c24b5c415081e 0x4ee09d8601029e 0x53e32a836f0c99 0x20fa4b6c04300a9)))))) (q (q (q (q (q (w 0x10cc3d9483f8426 0x25c61f7861892df 0xb324b9c0690c99 0x25bc3e2497589f6) (w 0x224b7c0350692 0x165a066c0cd01a2 0x2ec1d645978386 0x4ee09d813c8177)) (q (w 0x3fa09ec02102cd 0x14a43d340ff88a2 0x160e2938582875b 0x19123d2c5290f49) (w 0x113c3f247a781a2 0x206e229881a8fcb 0x1af240fc44f103d 0xbc442546bd88a2))) (q (q (w 0x3ee29380fa85e3 0x2522425c44d1175 0x14d43dc48bb8a6a 0x238e00188e28f73) (w 0x24d23dac3bf0f69 0x41c05b493582ae 0x1a9629786a4816f 0x205234bc5270d2d)) (q (w 0x14d42f848158a52 0x156622985588be3 0x1f8a2c4c52d0b11 0x112c48047e38a66) (w 0x22ee22588ba9203 0x23ca421c52f1085 0x1c46e48f38a5a 0x17c622585f091bb)))) (q (q (q (w 0x1432296c52d10a1 0x14bc25a450d8a6e 0x2146146868c896b 0x1aa4a4c1bd0995) (w 0xc82035c5410aa6 0x16222a0c04d080e 0x7c09745538536 0x25de23584748b13)) (q (w 0x230a4bcc3130e81 0x1852461c20d041e 0x119a4bdc66f06e2 0x13c0d3497d8f56) (w 0x5824bfc49d0936 0x21c3cc41618ad2 0x183c1b986688ad3 0x260e03c812e9303))) (q (q (w 0x160a4c2c0830011 0x23dc2674987852a 0xbfc24b4989893a 0x263616482dc9317) (w 0x30c05f83b901cd 0xce17c8032931f 0xd8217cc34500a9 0xa022c2c1e70b0a)) (q (w 0x96c35049918166 0x131427f886484b7 0x21961d383008d43 0x1a0a14ec29d02a1) (w 0x6bc42f499389ee 0x230e461864c932b 0xa024cbc30d0f65 0x2666087878b017a))))) (q (q (q (q (w 0x2304141804d0229 0x43c48782809337 0x26760d0890a921f 0xeb24cfc36506bd) (w 0xbec24f43ad8a7a 0x26860fc859a8a7b 0x147249ec1571279 0x222c28049a389fe)) (q (w 0x1272445c9331346 0x18020e1c9890386 0x157c0b049a583ea 0x157e17d841282c3) (w 0x17ae29385eb0b05 0x17aa321c10f0c85 0x18dc2158035050e 0x1c3a4d3c6310546))) (q (q (w 0x5f6161846502fa 0xd24d4c2a50501 0x66446049ab88d2 0x26be0788122935b) (w 0x15ce0c785730d7d 0x194a4d8c2a30a39 0x15324d9c649031e 0x14c434d49b58a62)) (q (w 0x6c0d581e4936f 0x114431649b98006 0x248432649bb889e 0xbec24a49218ca6) (w 0x16742b244958946 0x26f61c584e68b3b 0xada4dfc5290a49 0xd1426749c183e6)))) (q (q (q (w 0x133e0678688868b 0x24e17a80930061 0xbd63d186030cc5 0xb02301c6bf0ca5) (w 0x84c1604689841a 0x12e410d84e48f47 0x58e0b181e69387 0x4aa4e2c4230b29)) (q (w 0xdd442a48d191a2 0x271e0e2890a90ab 0x108e21384230b35 0x1fd218cc3190941) (w 0x109c4e247f587c2 0x272603c812c938b 0x124a38ec06f0e39 0xc4c45749cb8b86))) (q (q (w 0x273e1898806939b 0x26fe25289cb137d 0x15924e5c39909c9 0x4fc31248919122) (w 0x11e439a413f889a 0x18961c48468889b 0x11ca39ac1ff11f5 0x15c1db434b8696)) (q (w 0x8ec11c86fe876f 0x23ee3f084648477 0x1bba1bac3751341 0x6c45e49a185e6) (w 0x22f608c84628037 0x119423383f31285 0x60c48e894c93a3 0x20ce2978832929b))))))) (q (q (q (q (q (q (w 0xb324e9c41d0a99 0xd0e27287210686 0x1e724eac21b1379 0x1842a2479d831e) (w 0x12e427249d780ca 0xd0e1df834293b3 0x11924edc38709cd 0x12c3a049dd8dc6)) (q (w 0xe5a4efc4a10ee2 0x63c13643978722 0x2786120851c84db 0x27824a6c20b1299) (w 0x172c25b49e1848a 0x278e17d835c8b97 0x1cda243c4870599 0x6ec15749e58332))) (q (q (w 0x79a4f3c281050a 0x79c31c49e98112 0x27b6167835c93d7 0x39a0fdc1fb0571) (w 0x2240f449ef87b2 0x182c1b7861293e3 0x106c2d745c18b82 0x66410181e48b5f)) (q (w 0x25ce4b9862693e7 0x1a324fac2590c31 0x1aac26d49f783e6 0x27e60f886048d57) (w 0x126441e49fb856e 0xf1c062483d809e 0x106c30640b18162 0x257c31b49fd8c2a)))) (q (q (q (w 0x10a4212859a92bf 0x28062ad88c493ff 0x144428a832f0965 0x16b419384008967) (w 0x145620c87f90a9a 0x45600180050229 0x136a065c5550195 0x14dc4fb4555890a)) (q (w 0xefc1e280e28b5b 0x19ac252866c93ef 0x14e40a588509407 0x404081854490a3) (w 0x40e25288148203 0x5623f2c41d0fc9 0x20560bf81b98372 0x1562502c6cb12a1))) (q (q (w 0x24ca2acc2ff01e6 0x18d2503c1570552 0xaa445c49a5934a 0x5540ab821e9413) (w 0x4e40a486009417 0x283e0788648941b 0x1872508c2a10f45 0xf942ff461d87ca)) (q (w 0x116c22e861d06e2 0x285615587a29427 0x1882311c3e50c45 0x116c22e861d06de) (w 0x280c337445588aa 0x188625c897e8c3b 0xfda4bfc36f0d35 0x225449943f78596))))) (q (q (q (q (w 0x21c61558870912b 0x140426383bd0601 0x21c2501c51f0a42 0x130615584c109fe) (w 0x136227fc0f30cb1 0x11ec3ba45558aaa 0x1aae23d86aa8cb3 0x184430984a5129d)) (q (w 0x12942f647758c2a 0x285e215897a90e3 0x23a20d3c781034d 0xcdc2a0478180da) (w 0xce0c280328a83 0x24a17cc1c705f1 0x71c1a24093802a 0x2c612580b0838f))) (q (q (w 0x24f2125c1c905e9 0x113c48f42f58482 0x1cd629b8734868b 0x2642260c1570981) (w 0x97c0be48e9816a 0x1ace29b86b282fb 0x1fd242ac52910a9 0x14bc4a7444b8896)) (q (w 0x196629786588feb 0x1562350c1570d41 0x14e409f4559826a 0x14e629585ae827f) (w 0x1a622d7c45311f9 0x149c2aa48fd8a56 0x112e298844a8aab 0x1b12227c44f12b5)))) (q (q (q (w 0x112429c46c58a52 0x147c42c89748893 0x18f435f45398dde 0x196433a463d81da) (w 0xeb442146598c1a 0x19f439285ea875b 0x210e09a88c48d7f 0x18dc30a867700b6)) (q (w 0x1fae3f58616918b 0x1faa48fc7e108d1 0x156c4d7493d8266 0x7144c4494f8bf6) (w 0x25d621a846692b7 0x174e3fa85d30d25 0x18c2349c001110d 0x221e506860f026a))) (q (q (w 0xb4a320c6410cf5 0x1a024c8c4750026 0x10844c34a1988d6 0x1fac0a08600930f) (w 0x218c3fa47eb927a 0x24f64a581e290c7 0x204a4a5c2070585 0x1de43ba4a1b859e)) (q (w 0x964286477588f6 0x27b61b289ec8ef3 0x287618985d5115d 0xb3250fc1390c55) (w 0x21b2510c2d50dd2 0x68c18c4a238626 0x287e0a58a1e8633 0x21d22fec5fd0e59)))))) (q (q (q (q (q (w 0x95c0fd472d809e 0x21d639c82cc83f7 0x18843bb81bb0d41 0xb1c19c87b0944b) (w 0x21d2513c7fd06b6 0x142a43ac2cb06fa 0x2682285c5510b0e 0x8fc45549a18a32)) (q (w 0xbac17780e69157 0x28ae21586649453 0x18b2516c3570639 0x262a517c633089e) (w 0x28ce32d8a3188d6 0x199a51ac07d1149 0x199e4dd862f08a6 0x152a085c10b1001))) (q (q (w 0x966291847b04b2 0xad42f0828d0c0d 0x55c0e28a028a97 0xc041d387950996) (w 0x23ba2f0c035086a 0x148c2a54607873a 0x23be1d5878a8a97 0x26ee3d9833f1061)) (q (w 0x114c3264a0388ca 0x209c18044538c4e 0x1e5440885e0904f 0x1eb22f0c7c1006a) (w 0xd23d6c7b30796 0xf241ad4a37932e 0x118c2298a370816 0x1ecc01a43c9806a)))) (q (q (q (w 0xf24205c37b08ca 0x193a1e4c03508a6 0x1eca228c62708a2 0x119c01a430f861e) (w 0x28e63d986de946f 0x102e01a840b146d 0x1eda1e4c3c90cce 0x199e01a83c90866)) (q (w 0xf2401a85f308a5 0xb5437143c98cce 0x199e4cd84a088a7 0x114251dc3ed08d1) (w 0x43446843c98792 0x28f60a385fe88a3 0x21ca322c0d90c89 0x25bc3264a3f87d2))) (q (q (w 0x4aa4b7c9ab146e 0xf3451349ab8176 0x20641e68710946f 0x1c464b7803508d2) (w 0x25be49685530c29 0xf2416d80d907ad 0x9660ff82589483 0x26404f81c100a9)) (q (w 0x70622883c88133 0x11463888a3b0069 0x1c4632987290c91 0x193430287350ca9) (w 0x6ac0a9813c8e53 0x604049413d8ece 0x34c36886d501ca 0x114401a84610792))))) (q (q (q (q (w 0x4bc00e83d68e6b 0x11441b282589477 0xf244d583d684b3 0x26ae228803508c2) (w 0xf22521c6e10069 0x53412c474d8e9a 0xd41bd87b2829b 0x119401a425988a2)) (q (w 0x11441c38654948b 0x23640964a47806a 0x2432524c3c90116 0x22c524812d0d6e) (w 0x24b40814a498792 0x40e22883650c2a 0x40c0fa83ad0cad 0x194c23d845106ca))) (q (q (w 0x29242d28a470712 0x46429183bb1482 0x1f1412c8a45082a 0xdec51c8451006a) (w 0x40e22880350f8a 0x1c5a12cc19f1151 0x114401a83930f52 0x184c0a385528b4b)) (q (w 0xd420a84311286 0xf2c413455388a2 0x195251cc465125b 0x29122d2c1030b4a) (w 0x50c4b7492d925a 0x34c30c89f5029a 0x1ea44a182e91356 0xf2401a84150862)))) (q (q (q (w 0xd451c810308a2 0x5362d2810308a2 0xb0c160872b0559 0x7ac1d68652855b) (w 0xeb62288365055a 0x1d4c20980490e7d 0x1cae08183c9021a 0xf4c39584150759)) (q (w 0x1ea417489ab01a6 0x53432585a508a2 0x24b408183c9006a 0x53632b810308a2) (w 0x209c1d389bb0bc1 0x114401a814d086a 0x17cc01a414d8206 0x40c0a6840b08a2))) (q (q (w 0x1a0c4c985528207 0x114401a84310f82 0xeb606c8928829b 0x1c044d5849d0936) (w 0x1ea417481030792 0x1c8c4678451006a 0x152c4b7858d03fe 0x148c4a1814d0286)) (q (w 0x186420a845106ca 0x1f1401a843113ea 0x12741d685d4829b 0x40c1e487011356) (w 0x1ea43e082e90702 0x192c01a843108a2 0x29120a6c7c5029a 0x1f1408180350f5a))))))))) (q (q (q (q (q (q (q (q (w 0x20943b2414d829a 0xeb63b8812c8703 0x694004440b8eda 0x35c0818847050a) (w 0x704095812d0032 0x5343e283c9021a 0x7060438130829b 0x1d2c097452381b2)) (q (w 0x17545208357062e 0xf2423281190776 0x114401a83870206 0xd4228837b0f66) (w 0x1daa0a6c14d062f 0xf1439a437b81b2 0xd422887c10e2e 0x1f1c18e85d48a97))) (q (q (w 0x4bc09580451486 0x34c01a83ef0206 0x152e0a6854b0792 0x222a9ca430299) (w 0x11420283d7003a 0x34c34f812f0256 0x154c01a83ef0792 0x90c062414d829a)) (q (w 0x152a202c0e301d2 0x205a0a6c317029a 0xcfc24d43178972 0xd45018450867f) (w 0x102c3a6454b829a 0x152c37182e91356 0x53422883c9006a 0x50c51e40358206)))) (q (q (q (w 0x53601a85508207 0x1a04337844f0ced 0x186c099862a8793 0x114619e85dc8817) (w 0x20722a5c8390c09 0x20342714551867a 0x163610d87be8aa7 0x18d22d2c1bb034d)) (q (w 0x97c4a545dd9256 0x19be1ca84688bc3 0x1a0629785330cc5 0xd4338861f0d31) (w 0x197c09b86308c3f 0x8440f34683943e 0xbce25c82f28e57 0xae239ac2c710ed))) (q (q (w 0x14cc332474b93ea 0x50c30b474d8a4e 0x58a205c40b026e 0xfbc23446178416) (w 0x1d960cf80088ea7 0xad40f582871215 0x1dc60a386008ed7 0x1f5a3b5c76b0571)) (q (w 0x256431947c5806a 0x12e421f87b08faf 0x1dc609b8770903b 0x492090c0350241) (w 0xd422f4125806a 0x116e01a845a88bf 0x1002091c0350245 0xd41fe4401806a))))) (q (q (q (q (w 0x117601a845c87fb 0x100a22cc03508b1 0xd43614403806a 0xd3e01a834e8d87) (w 0xd321a8c03506a1 0xd41a9434d806a 0x157601a855c86a7 0x1a6238ac0350e29)) (q (w 0xd434b4699806a 0x159601a85648d2f 0x1fe22fbc0350bed 0xd42fd47f9806a) (w 0x149601a85248bf7 0x200a185c0350615 0xd44144803806a 0x173601a85cc904b))) (q (q (w 0x14b2196c0350659 0xd434d452d806a 0x209e01a887e8d37 0x1a8a1ffc03507fd) (w 0xd443046a3806a 0x153601a854c9053 0x2482352c0350d49 0xd42f64839806a)) (q (w 0x218601a89ae8bdb 0x1a522f5c0350bd5 0xd44db4695806a 0x21fe01a89b490ef) (w 0x1e72467c035137d 0xd4362479d806a 0x1a3601a868c8d8b 0x23f2490c03513a5)))) (q (q (q (w 0xd42ce48fd806a 0x145601a85148b3b 0x284a448c0351121 0xd422a4929806a) (w 0x214601a885088ab 0x21c22d6c0350b59 0xd435f4871806a 0x24ae01a894e8d7f)) (q (w 0x17f23fdc0350ff5 0xd44bf45fd806a 0x1aae01a86aa925b 0x17ea01ac0350a15) (w 0x16c42fd450b9402 0x78c00d81e49297 0x199e0d086668037 0xf761ee83e30b35))) (q (q (w 0xf8e38b834308d1 0x10661b3841908b9 0x1642064c0c90a8d 0x236a055c3b30156) (w 0x29401e800f02da 0x49409181d703aa 0xadc11986ad0aee 0x1592007c58f0572)) (q (w 0x1c3407143b38d5a 0x1bc43fc470d88ca 0x253e0d0879091b7 0xf5a4acc18f1005) (w 0xcd4516496f85ba 0x1a2e0fa868a92ff 0xf5a4c2c9f11309 0x12f443349938176)))))) (q (q (q (q (q (w 0x90428f44bd893a 0x26ae19b831c8483 0xd7c04d804305f1 0xbe648887308087) (w 0x9c24d7c5b1089d 0x192a4dac1b70362 0x1ecc38349b793ea 0x274e21e8858937f)) (q (w 0x1a04383874d137e 0x27c633789dc937f 0x1b8a36ec6dd13b9 0x1c1a41bc435106e) (w 0x1d344df86810dba 0x1c1e0a6884c8d03 0x10fa3a6c05b0245 0xcd440b484d8972))) (q (q (w 0x30c07549bf8936 0x27760d0876a8187 0x1362500c7230a49 0x1c8c3604a0383fe) (w 0x1fe2360c5250e0e 0xe2c27244f189e2 0x242c49d82c29427 0x159249dc1a1041e)) (q (w 0xc4c20945d18ba2 0x1d4012809e943f 0x28b620d845a813f 0x66415082011215) (w 0x28f62e185249473 0x1294294814d0ffd 0x290605e822c8fff 0x19ba521c37908b9)))) (q (q (q (w 0x27443718a4587ea 0x292620e8400948f 0xde4521890309b1 0x24cc11f888a9207) (w 0x1472526c1991497 0x1dda527c2a50fd2 0x271c39b4a518342 0x169c2fd49c789c6)) (q (w 0x295627d89b094a7 0x24443a884b90bcd 0x179c13f491193c2 0x27944e345e78502) (w 0x1ca6394864a938f 0x195425c88370a41 0x278415f49e58cae 0x148438184e50b16))) (q (q (w 0x14bc32a85270cae 0xafa4f0c6810e12 0x17c2b986491222 0x83c10d86390c0a) (w 0x131425181eb0b16 0xb0421a864f05fe 0x114e22987fc8ae7 0x10d438185730c9a)) (q (w 0x130c32987090d02 0x14bc32a85270cae 0xb0426f84668ae7 0x1c2429786550ae6) (w 0x11a22b9c9e10d02 0xe1c371843505e2 0x15cc25c89e50a42 0x14bc32a85270cae))))) (q (q (q (q (w 0x203448e45738e12 0x5623fec6550cae 0xaa42c582ab0aa6 0x149c32a86570ae6) (w 0xb0a2a9c6810a5e 0x3d42c08639129a 0x128c329864905fe 0xc041d387c08b03)) (q (w 0xa8c32685810c9e 0x154c2618519050e 0x162c15581590ffa 0x195432b85730552) (w 0x1a04384852f0a4e 0x195426187090f76 0x195c2a985190a5e 0x1e822c0c5730a4e))) (q (q (w 0x14642c087bb8f66 0x195c2b985530986 0x1c2429785270caa 0xec401d85908987) (w 0x14541ff80ff0152 0x156c091800b0b62 0xb9407888250bf6 0xc1a07fc54d0d32)) (q (w 0x61c24f43b1864e 0x2c0c5875a87ff 0x209409182710072 0x1fe42bf85fb0ab6) (w 0x9e444886488aa7 0x15ce0768287030e 0x15fe2c385df0fc5 0x16061b683690b35)))) (q (q (q (w 0xb0415f817b0371 0x6e6261869882f7 0x222c8c3b30245 0x1bf406c80d711ba) (w 0x22c3b447098df2 0x14ac215854c8ed3 0x1f0604588a88a9b 0x4f402583d51001)) (q (w 0x1da4384808b0f82 0x1d9c0a98166827b 0x4f41b1804f0356 0x22a43b487090116) (w 0x1f0209ec7690116 0x22c3e441ab8ed2 0x4f40d581a30012 0x35c37e47098ed2))) (q (q (w 0x68c00486fd8e12 0x1da409e81a38356 0x6ae07a8a48827b 0x240968175025d) (w 0x5d609780d90d6e 0x51c14686810d19 0x23c426c46b78562 0x169c2e78839069e)) (q (w 0x195426185fb029a 0x1adc325820f1186 0x4f432681eb03ba 0x192403c860500ae) (w 0x2408281070c9e 0x1c260ba808500fe 0xb04161857311bd 0x1e430286b70c96))))))) (q (q (q (q (q (q (w 0x1fc00481050c92 0x1ade3848175010a 0x1da636e89d30f65 0x192c45985730581) (w 0x19541b981ff1072 0x17ec2d3864f0ed2 0xbec1ff45738c9a 0x100444884a30ca6)) (q (w 0x108414a8517089e 0x16c42f485730cae 0x3b432685fb029a 0x1c2426186b70c9e) (w 0x4f408281070c92 0x21403f800900ae 0xffe0ba80790c0a 0x21403f87450011))) (q (q (w 0x2161ff807f82ea 0xf94108892d0ca9 0x2430c8145128a 0x1e0409780b3019a) (w 0x4f432680791392 0x1e604286510986 0x52408389210c9d 0x260c36b86d90c0a)) (q (w 0x1b3c0698905025e 0x21432884c30392 0x193c03c86048167 0x6e422f841d06e2) (w 0x130c09e864d028a 0x1944059861907ca 0x130c0a685b5010a 0x21627b85ec80f3)))) (q (q (q (w 0x28fa059c3930f51 0xbd4445413d87da 0xbd651e849682eb 0xe4e0a984c50e3d) (w 0x277a0e9c1f303a5 0x55c48a43ff8626 0x15ce01480e6898b 0x5fe4ec817f0d8d)) (q (w 0xafa35bc1e90c71 0x8744ec46d785f2 0x21320bfc77702fe 0x5ea10ec9d905e6) (w 0x25fa36cc2bf0472 0xfd443947098092 0x23a409843f587e6 0x1d1603483528e3f))) (q (q (w 0x27641c88a13102d 0x1a141a143918972 0x18d43dc86368687 0x25b23e0c6330c5a) (w 0xa9c40447c98676 0x3cc32e47e3887a 0x202634085fa8ffb 0x19ea406c29b0cbd)) (q (w 0x12722e0c5c11302 0xecc35e48178342 0x1af610682c28767 0x1a1c1af8597087d) (w 0x208c19c8948887f 0x8fc140843f0a82 0x68449981e70de6 0xd8219cc2a31472))))) (q (q (q (q (w 0x1b8a21fc363066a 0x1b7c4ba846705e2 0x1f41b042f1870e 0x165e13c86428a83) (w 0x246a343c8ab0459 0x10e442c4487890e 0x10d43d989548de7 0x252426284ca9073)) (q (w 0x22416d81648997 0xb241d388ca82cb 0x250c1c48864909b 0x35606a857290cb) (w 0x1822461c39d0601 0x1dc63b8862b026a 0x23fa42ec2cb10b9 0x14dc4e048df833a))) (q (q (w 0x23c629a8a428a6f 0x7ea482c52b1459 0xb1c2a841fb8a66 0x132626584c88aa3) (w 0x1fea265c52910e1 0x14bc35545298a56 0x14be069896e8a57 0x2932298c5310ee9)) (q (w 0x14cc01a46ab8342 0xe2403d835e806b 0xac434082b68a67 0x2162938084856f) (w 0x26ea293c5351259 0x68425e446188c2 0x14d60448162897b 0xc023bac3a71071)))) (q (q (q (w 0x213c1c683b90782 0x1e3c160438d92ea 0x140444a43b98402 0x1b9c155843b0582) (w 0xc6e19a831a8557 0xcd634d8a170d31 0x1382280c8ab02b1 0x12ec4df84e5102a)) (q (w 0x66c48344bb91ee 0x12602483228337 0xc8e00280070119 0x1386290863b0579) (w 0xc5a07fc41d01fd 0x1b6c2fd44bb8976 0x7fc300445588aa 0x33c05f463b8c6a))) (q (q (w 0x1a664c281e8819f 0x136c26b836f0c39 0xa76119829c89af 0xe24299897d0c49) (w 0x95412d45338f96 0x1ec212dc3df07ce 0xbc05743df911a 0xefc3428892805f)) (q (w 0x1a6e3fa865487cf 0x116c22f836b0845 0x46e172811a86d7 0x117e101820902b1) (w 0x102a373c2a30815 0x1e3e37386898d12 0x28143c78a470d05 0x117e0a9845f0f1e)))))) (q (q (q (q (q (w 0x17aa3c7c5e10d05 0xa6c31b89d1082a 0x1e3c2f0862b0c6e 0x250c3db445f88be) (w 0x18cc3b187fe8f1f 0x244a3fdc6350c6e 0x60c49f87fb0d76 0x83435e815902ee)) (q (w 0x98c0e4829f0542 0x1a24373840b050e 0x178445f82c082ef 0x10842f5440b841a) (w 0x18dc087862f0d13 0x1aa42f546e79282 0xa9c14386370dce 0x5dc205868302b2))) (q (q (w 0x274452287aa8d53 0x1772373c9630c4a 0x145c25189cb0df6 0x1ea44d587f90de2) (w 0x1c744e88a45082a 0x1a043738637050e 0x1f2404e45dd8816 0x1aa415285dc8dcf)) (q (w 0x17760bb840b0d06 0x258c03e89f30dcd 0x14418f46a98712 0x22028c7c900a6) (w 0x1bc02487a91332 0x27c050809d005a 0xfcc232402d933a 0xe544a1831b0f52)))) (q (q (q (w 0x26743548051005a 0xe543d48864805b 0x236c3d24049871e 0x18bc037c42100a3) (w 0x291c31b829b0092 0x18ac34083990c6a 0xc6e4ce86330816 0x108402883e30c69)) (q (w 0x267431786330536 0x144523863680a3 0xc6c205862b0d02 0x243c38e800880a3) (w 0xb418d809f00a2 0x5dc20586830bba 0x5dc0aa845e805b 0x29143d4846680a3))) (q (q (w 0x18cc037862f0092 0x18dc14d86350d02 0x2622024c40b0c56 0x98c0e480490d76) (w 0xb41018211148e 0x1440bb840b0d06 0x12631d868c805b 0x14621e843b0f1d)) (q (w 0x1bb42f08a0902b1 0x14602887eb0ee2 0x564154825d0575 0x1be3b887eb043e) (w 0x97c3f0802f0dc5 0xbe21e843b02aa 0x1bc0ab84c10555 0x1443f58771005e))))) (q (q (q (q (w 0x18142ac8652805f 0xc39940518caa 0x27e4a5844e80df 0x38e074824301c5) (w 0x22420bbc0f109fd 0x1243154203831e 0xdcc50140498d02 0x90e0f984d8843f)) (q (w 0x11ca12fc85d0f65 0x91412042ab9322 0xc9c19784908483 0xc6e23586528577) (w 0x7a4454802100dd 0x15f4138406f8116 0xc9e52287a883d3 0xc5e25c882d062d))) (q (q (w 0xe3e38b89670f51 0x136a1cac47910f5 0x16c007440b9402 0xbdc366405b83e2) (w 0x159217bc4890916 0x1d24513443b80b6 0xc041825888bf 0x6cc46a88a684b3)) (q (w 0x13062d884008913 0x21da27fc1f30e0d 0x12722acc1f30d82 0x54c484457d92b6) (w 0x1e6c0c181588bbb 0x17864e382c30f7e 0x27e33c809f0cd1 0x2ce38b80b30f6d)))) (q (q (q (w 0x18e22aaca010aa9 0x70c4ce41e383c6 0xafa0e1c1a10afa 0x288a11cc22d0472) (w 0x215c480457d87fe 0x2a4201463b882a 0x17ec2d880f9104a 0x1aa617d87ec81f3)) (q (w 0x46a35dc3ab143d 0x15342e886c18aae 0x1b9e21585fb0a52 0x1aba197c32f0d61) (w 0x153200fc01f0032 0x6843f446b186de 0x1bc64d0877a8ddb 0x131237dc7b508d1))) (q (q (w 0x52c490471d8332 0xd8c02787328ee3 0x32606483dc8ef7 0xc4c16d808906c5) (w 0x16162c284e687bb 0x1ce226ec4dd0035 0xe842794739858e 0x171c29d8593044a)) (q (w 0x134c25b85cb0b8a 0xec00681b502e2 0x25dc0ec859d05c6 0x14942df85650aee) (w 0xbd419587f90bb2 0xa542f5400d88d6 0x89627b87fe82e3 0x218a1a2ca530689)))))))) (q (q (q (q (q (q (q (w 0x17421d0c2870566 0x12de30d8681136e 0x134e2e785b51205 0x176302805d0c99) (w 0x9861608a0b04c1 0x6a400480bd143d 0x1f74492810b0382 0x292c2f3410b821a)) (q (w 0x1b7421a838c8383 0x5c01842f185e2 0x5e1eb80e71452 0xd7a018c435081d) (w 0xa8c2f340e7870e 0xb24176845e871b 0x1c2c2f3445f8916 0x170c23584928b8b))) (q (q (w 0x1a063ea87b28bb3 0xe641f1478f88ca 0x1ed610d8a128f57 0x20423dfc0c707ad) (w 0x146447747dd946e 0x164c17383448fc3 0x6542b7856d05a2 0x17dc2de82ff05ea)) (q (w 0x17a427542e78986 0x130c0a686950f8a 0x130c0348590868b 0x102e261840a89d7) (w 0xc2c196832b0bd9 0xec03385470b46 0x17ec2d3834d06a2 0x12bc2f6430b8986)))) (q (q (q (w 0x198a196c4c3083e 0x17c326434d9026 0x10ac2f843518c0a 0x193432a86570ca2) (w 0xae626182b8883f 0x141a22dc4c308b5 0x130c28444af8986 0x136626184d88a0f)) (q (w 0x144226ac4c309a9 0x130c28b45098986 0x144e26185128a23 0x116222ec4c308b9) (w 0x130c15a44598986 0x136e26184da856b 0x53228bc4c30ab9 0x130c2b2414d8986))) (q (q (w 0x159626185f68abb 0x17ea2b6c4c30ff1 0x130c29245918986 0x17b626188028a4b) (w 0x17322fbc4c31049 0x130c41345cd8986 0x1a5626189528bf7 0x20a2351c4c30d45)) (q (w 0x130c3ce47f98986 0x1a36261868c8f3b 0x12ca2cec4c30b39 0x130c2d744b38986) (w 0x145626185148b5f 0x24a23fdc4c31121 0x130c49547ff8986 0x17f626185fc9007))))) (q (q (q (q (w 0x1d2a30fc4c30c3d 0x130c3b5474b8986 0x1f1626187c48ed7 0x3a20cc4c30831) (w 0x130c383400f8986 0x154e26185528e0f 0x27ea35cc4c30d71 0x130c28548158986)) (q (w 0xbd626182f48a17 0x3fa412c4c313b9 0x130c19a40ff8986 0x13c626184f0866b) (w 0x174222ac4c308a9 0x130c10f45d18986 0x209e2618958843f 0xeca414c4c31069))) (q (q (w 0x130c1b543b38986 0x135e26184d686d7 0x10ea270c4c309c1 0x130c101443b8986) (w 0x27e261809e8407 0x7a227fc4c309fd 0x130c2ac41e98986 0x155626185548ab3)) (q (w 0x90a02dc4c300b5 0x130c37342438986 0x3e626180f88dcf 0x323b8c4c30ee1) (w 0x130c269400d8986 0xc9e19389d08987 0x1972269c5d30ca9 0x83c2f045d39466)))) (q (q (q (w 0x20b6311867c8bc3 0x20d621089af0b21 0x1fc082892f1219 0x20e623582f480ff) (w 0x215e32d837110fd 0x149242ec9f50e0d 0x218e33585d98bb2 0x88c136823709e1)) (q (w 0x25da136c55d0a9e 0xddc1ba486588f6 0x1c04337873486eb 0x11416e8009011e) (w 0xf5c03c812f003a 0x18640a281b8811f 0x10541f683f10ca2 0x5c4324470187b2))) (q (q (w 0x1bbc08686570e6b 0x270c3294871882a 0x1954227864b0c0a 0x17c42d8814b0292) (w 0x194422085910372 0xf6420a864d01da 0x21c6438864f0d0a 0x17ac127877d136d)) (q (w 0x10f41f786570d2e 0xb3443883d9082a 0x1c0405d808f077e 0x6e2047c0bb011e) (w 0x45c4ba86510272 0x37c16141178c4e 0x186432586050436 0x5140a581490caa)))))) (q (q (q (q (q (w 0x37e1ec81b90be2 0x23c06f888f0ca1 0xf6434281170c9a 0xf3c1b0408f882a) (w 0x13a435240df824e 0x193c32a87c51026 0xbac16686ef10ea 0xefc1ec8415059e)) (q (w 0xd6a093c5650b7a 0x41c327840105f6 0x110c1b080870012 0x1a1406f80ed082a) (w 0x3b408b808f024e 0x5c432b868507b2 0x16442d884150c92 0x189c3678618811f))) (q (q (w 0x19440dc8139028a 0x23c0b88657111e 0x23e32483d9082a 0x19441ec84150371) (w 0x21f430240df911e 0x52c0a486190c96 0x223c32880df028a 0x45e0a2852881bf)) (q (w 0xa1c14d82bf0c95 0x195c34b85eb049e 0x37e1ec841501be 0x61c093c5d90ca5) (w 0x1e1c25187e90dda 0xa721e7c7431046 0x120c217842d0b2a 0x5ce0b98829044a)))) (q (q (q (w 0x195410782150e6d 0x93c32b865302e6 0x128c289417388f2 0x1bfc2718215850e) (w 0x11e40b981c3041e 0x93c2ef85e9095e 0x195c27b8697029a 0x5ce06f83d9079e)) (q (w 0x14a44fa83ef0ca1 0x2214ec3d90d2e 0x193c471816511de 0x21dc20e864d06ca) (w 0x19541ec81b90a4e 0xfac1f788590ca2 0x4dc14e865701be 0x5cc325807f0c4e))) (q (q (w 0xf3c4fa8034879f 0x192c09b829d0cae 0x189c06f83d902e6 0x1f54302407f80fe) (w 0x274c32b41738282 0xf643bc829d0caa 0x18640b9807f0c72 0xf3e06f87b307de)) (q (w 0x1f8c15189d30381 0x213c32a41c190e6 0x70432b84f70d4a 0xfb41f483cf0c96) (w 0x1fc06f83d90f66 0x1954143854a8383 0x14a435285eb0292 0xf3e1ec84f70856))))) (q (q (q (q (w 0x10be25f84c70719 0x179c0f583c109a5 0x914217815712a2 0x13d43c3823f0946) (w 0x195c15187431046 0xd2122c3d9079e 0x192c1ec83eb136e 0x173c27a83a0806b)) (q (w 0x14340a686a50b5a 0x195c01a88590caa 0x914325814b053a 0x1fc31c81c10ca2) (w 0x195201ac3d901be 0x109432783750de6 0x6e443b8253083a 0xa341ec85d110a2))) (q (q (w 0x1fe01a814b0c92 0x18644db81730ba1 0x1fc328843d07de 0xd4324828d0562) (w 0x52c2e8407f8cae 0x1ecc1f58651136e 0xd4324828d0562 0x1fc0a5829c81bf)) (q (w 0x50c14e41c181be 0x70432883ef0c32 0x23a03fc0df00fe 0x954242408f806a) (w 0x1a5c28984af085a 0xf6414a84f702e2 0x19240a685e90bbe 0x37c230865681bf)))) (q (q (q (w 0xfa442784670caa 0x23c01a83ef0c32 0x70616383f681bf 0x13e41d885e50695) (w 0xe9424881930316 0x176c2de831b0bb2 0x16a429285c30aca 0x123437a859f058a)) (q (w 0x9562938654848b 0x91443b429d8c9a 0xa72162c2df07b2 0xb1432983c10f9a) (w 0xf6443b836505d6 0xf0414e42c58c9e 0x124214ec3d910d6 0xbec14e86530636))) (q (q (w 0xb1416683a70f06 0x193c41884a30382 0x105420e8429084a 0x45c0dc85c30cae) (w 0xd432483d90a4a 0x37c328814501b6 0x45e215817081b7 0x1b2c45088410ca9)) (q (w 0x189c3028a150da2 0x116c22c81390292 0x13640f582c28383 0xddc122429d88ae) (w 0x194c365829d10ee 0x20c425184bf098e 0x109432786f30caa 0x195c04781c1083a))))))) (q (q (q (q (q (q (w 0x5342da85cf022e 0x36c30c83eb064a 0x1fc32580df0ca2 0xd61ec80350c92) (w 0x1fe34f87810011 0x189c30c86050f4e 0x36e5238604811f 0x37e31381390ca1)) (q (w 0x37c3b48a47005d 0xba44c986ce805f 0x1b4206fc0d30d0a 0x27dc07281810126) (w 0x34c06f82cd078a 0xbe19e8685005e 0x37e37181450ca1 0x504302888f0cdd))) (q (q (w 0x186406f81450ca2 0xafc154883e81bf 0x39650a86cb0586 0x52c0a380db0ca1) (w 0x194421e87b681b7 0x394302802f0292 0xbe06f80db0c96 0x36e06d80e50c95)) (q (w 0x514328868113e1 0x36e06d8619005e 0x52430c86e10ca1 0xbc06d86050282) (w 0x1f1c0b98970805f 0x194c29e85fa81b7 0x14443d286490946 0x195414388bf034e)))) (q (q (q (w 0x210415f87f7041a 0x189c21586cb0586 0x18640a486050272 0x5342f48651028a) (w 0x6aa06fc02f0cae 0x19241a380e585f6 0x14c3d18a11038a 0x18142c885b101be)) (q (w 0x1fc32786510292 0x181409c86270f4e 0x19440a286190292 0x45c2dc405381b6) (w 0xbc32b82c30582 0x5ce32881450c32 0x1b2c0758247057d 0x5cc109883f012a))) (q (q (w 0xdfc1cb841f07b2 0x52430c860500a6 0xb2c06d8651028a 0x84c06f4053805e) (w 0x1e9c03f864f02e6 0x1e3c328407f93a2 0x1fe03f8619028a 0x52430c88fb0ca1)) (q (w 0x14c03f86050282 0x19444e8860480a7 0x4cc09c81350c32 0x23a029c0530c4e) (w 0x11040a281490272 0x1fe029802f0ca2 0x84c04a86cb01d5 0x1fc01a87c6811f))))) (q (q (q (q (w 0xbc2f5865681b7 0xb041438053082a 0x20641b2855481bf 0xbc32b8445075e) (w 0x7ac06d807f00a6 0x20fc117821b0caa 0xfb433740db81be 0x1fc02980db0f52)) (q (w 0x504368861881b7 0x186206fc0db0c0a 0x36c30281410ea6 0x1c3436740eb80fe) (w 0x24c387825d01a6 0x37c075868502fa 0x36c30281410c32 0x1cd2049c07f00a6))) (q (q (w 0x23c16186cb1422 0xfbc2348943078a 0x14c20a802f0cae 0x4cc30c81350c0a) (w 0x14e049862700fe 0x24c41e280950da9 0xc9c1f7846913a2 0x4dc31381430c32)) (q (w 0x19440a38605005e 0x1fe029864b0296 0x1b404b80410f85 0x24c44e889f7019a) (w 0x50c30c832707de 0x181409b8627005e 0x192c0a58651028e 0x14ba020c07f00a6)))) (q (q (q (w 0x24c41dd8041004a 0x14cc4e88a4507de 0x189c0a18619064e 0x51c302802f026e) (w 0x14c325814b0ca2 0x1b40398008804b 0x14e20d887e8083 0x1b635081bf0725)) (q (w 0x21fc391841509c1 0x954328407f8a4a 0x1762047c0250c9a 0x132c31b4093894a) (w 0x4641b0409592be 0x10744784097874e 0x194432a86050c9e 0x36e43f8650819b))) (q (q (w 0x37e2ae835111a5 0x3ae14380ed0405 0x83c16082a30bc1 0x1b140e186328267) (w 0x4d631486350c6e 0x4d4443814d0985 0x83431a869d0c02 0x18c431481eb041e)) (q (w 0x4de2df8524826b 0x3f603180fd0245 0x50e24687bd05e9 0x13ca0a2c39709c9) (w 0x273a0a3c4730e5e 0x5264028313067e 0x1e32039c0730261 0x22bc089414b8626)))))) (q (q (q (q (q (w 0x253c0b341138822 0xe9c3c141738d5e 0x227c0ac417d859a 0x6060d0894f1232) (w 0x23220dfc3a90d4d 0xf940dc41c18716 0x54e0a9819a838b 0x106c48285b70a11)) (q (w 0x7cc0f785ca8337 0x14dc32a41ef836a 0x3a109c14d0b0e 0xb32034c55d00d2) (w 0x194452289d10662 0xdbc3948245875e 0x1524295847b0b02 0x75c0ea816d035e))) (q (q (w 0x8cc29285750e46 0x26dc32681f30426 0x16520b6c2b109fe 0xda41b7836d048a) (w 0x6dc12b852b02a2 0x7cc29287230d36 0x181415889b70466 0x84c27f816d00be)) (q (w 0x12ba0b6c6550c9a 0x8ce23f847305c2 0x922122c20f0559 0x6943bb4249862e) (w 0x97641e879484ab 0x139a124c2490975 0x734430429d8416 0xb1641286388553)))) (q (q (q (w 0x262a094c07b0251 0x24f2163c2ff105e 0x245c25e42df9372 0xba615185c485c3) (w 0x1aaa07fc13901fd 0x134429842eb8546 0xc961138826862f 0x2362193c0f10ff5)) (q (w 0xc12c874107fe 0x1812041c083062a 0xcc632a865111e2 0x221a19ec3150e81) (w 0xcfe19e808100e2 0x17cc219891f0fd5 0x119c1d38118868f 0xc5419f8347081a))) (q (q (w 0x1c619e808100e2 0x159c3d485f30f5d 0xd9406d4119862a 0xc54208841506b6) (w 0x104c1e880710232 0x153431b4071862a 0x1f4409140db8c62 0x195a08cc5910ab6)) (q (w 0x11407687110e26 0x1c4088855d0a9e 0x116041863907fe 0x1c602289cd0011) (w 0x262c24881b10add 0x17c0ea408385fe 0x4dc4bb431583e2 0xcf637d8466826f))))) (q (q (q (q (w 0x1c1c14c82570a85 0x5342c380fb0d1a 0xc0e1818888867f 0x17621a3c5890011) (w 0x238435e400d801a 0x1b9c346434b841a 0x1b0434643518536 0x212c0dc887f027e)) (q (w 0x94411882b4827f 0xb441a942518452 0x14fc065406780ce 0xab610d82ac85a3) (w 0xd4e4f8888f0d01 0xfb41f3821905ed 0xe1c366871707c6 0xbde2d2817a8433))) (q (q (w 0x18221b4c0031165 0xd7a081c1030282 0x40c30c4141870a 0xdb62c7855c8207) (w 0x18e20f0c1e10c71 0x1f431c4375946a 0xe4e108863886ff 0xe5e0f9800f0ab9)) (q (w 0x13602684090641 0xe8601e803f05e9 0x18e20ccc1990c71 0x1dac31c43a59232) (w 0x6060c086388763 0x54a1ddc3a10245 0x24e431c41538402 0x81610285dc8403)))) (q (q (q (w 0x4da1bbc37710ed 0x61c0ad85d9089a 0x51610881448783 0x84615b81ff0c09) (w 0x193a1e2c1e50c71 0x3fe328864901fe 0x1b0a184c30901f1 0x11720ffc1ff06f2)) (q (w 0x232a1b3c367084e 0xbcc16686f1077a 0xdaa179c6f3043a 0xd9c225859b07b6) (w 0xdae02e886086cf 0xc9a04fc09f0ce1 0x3c42754327851a 0xbec442817c877b))) (q (q (w 0xf6c1f084b482fb 0xf6c25a43cf8b9e 0xdbc29388bb0896 0x1aa1f4c64d07cf) (w 0xd8c01b82fb01f2 0x15c1a481c90e66 0xf6c1f084b2806f 0x17a420d80530b32)) (q (w 0x12b4249406b829a 0x6d424943ed8316 0x1dd418041b58316 0xfbe37984350603) (w 0x21821fbc28d0c91 0x16442ad8327076e 0xaa419343b783d6 0x16442ad83b70c72)))))))))) (q (q (q (q (q (q (w 0xaa632483f70d1a 0x1fd426d81b7065d 0x11ec12982570566 0x95e0ad8864836f) (w 0xc9e15d84a709a9 0x1722154c2a90c95 0xaec172889b07b6 0x4da15dc87f0372)) (q (w 0x105c2c94137918e 0x1054133838085cb 0x3b427b80850a26 0x99e3a48360810b) (w 0xcbe1c287050599 0x12e436382ed0f61 0xe0652389b685db 0x18e21dbc6e31179))) (q (q (w 0xd943234145828a 0x1d603a863887ef 0xe1c1c185b301cd 0x14ec44e833e81cf) (w 0x161c07d806113ae 0x15c091433f829a 0x149c1e7887e8707 0x9415443cf829a)) (q (w 0xffe20a840c8553 0x1b8a206c2fb0e89 0x17423286570cde 0x119433787a8882f) (w 0x26cc4678656883f 0x109618d86530caa 0xe1404c82ef06b9 0x10dc377843900ae)))) (q (q (q (w 0xbec302811310c2 0xc6c32a84970d16 0x15dc2c8855b031e 0x10942b687970aba) (w 0x2663298045023e 0x26408f897310c1 0x9407f85910ab6 0xe741ff40998c72)) (q (w 0x9a417d84f30f4a 0xc6c04987df04d6 0x17a432a865301da 0x1e5c2b285db029a) (w 0x22a2089c6570ada 0x1ee2134c363115a 0xbec134864d08f6 0xc6c04987df030e))) (q (q (w 0x195404c86510ca6 0x15b43cb814d0b9e 0x195c089812300ae 0x6e2089c5910ab6) (w 0x148416884150192 0xcac05382870076 0x17b43fd84970946 0x2c2b687970bb2)) (q (w 0x17dc2c8855b0246 0x8dc23e875a8193 0x13cc27781470152 0x15942ed85bd04de) (w 0x8de063855d0a9e 0x9942a9847d026d 0x62c11b80a70446 0xd406481870326))))) (q (q (q (q (w 0x48c00580570636 0x3c42fb85910ab6 0x26432886530226 0x26601280ff0caa) (w 0x32a064c3db0555 0xf6c12d83e10ac6 0x11ec257883310aa 0x1fec053829309ee)) (q (w 0x262432b81870bda 0x5342ef85cf02a6 0x156c09186550016 0x26407885f70b22) (w 0x12340a583e88197 0x15c32a80cb0a1e 0x16d42e7855b0246 0x3c404c814d0b22))) (q (q (w 0x22ea065c0ff0ca2 0x15f432689730c76 0x18e408f80ed02ee 0x4de1f083768227) (w 0x166c43780f90a8d 0x145419783af026e 0x184347857d0c9e 0x1934302805700ca)) (q (w 0x44c275874d0246 0x16442da855b0b4e 0x195431c848d029a 0x52e20a83308227) (w 0x26406581130ca1 0xb8c1694099804a 0x1a8c4bb83af0656 0x56c3a485d905ea)))) (q (q (q (w 0x7940f38585030e 0x206c02b800b00ba 0x16f407885f70246 0x18142c885650ab6) (w 0x26410786530636 0x1cac1e088a48197 0x16442ad886100ae 0x1f42c24113841e)) (q (w 0x44c065407d8716 0x1e72065c6530132 0x1932089c2230522 0x3c427581190f6a) (w 0x18e40c785d90946 0x32e04c86530196 0x151c10e83670cad 0x17b413880a7050e))) (q (q (w 0x2c03181e5030e 0x156c2a7812300ae 0x5342c8855d0b6a 0x13dc14a81e88233) (w 0x1c40c38657082a 0xc4c1ee88eb0d92 0x193408c85f682a7 0x26407f820f02a6)) (q (w 0x126a078c0f10196 0x3dc2518011081a 0x19342d78367010a 0x17a42da81770afa) (w 0x169c5128657029a 0x18e42b285db0b22 0x193c354835e810b 0x181402b857d0716)))))) (q (q (q (q (q (w 0x13ac3a681230c9a 0x195c2ad85b1010a 0x3c431c8a250b22 0x9432880cb0132) (w 0xfc48040858c92 0x2012031c0630246 0xc4c24d86df1022 0x195a04cc0850f5a)) (q (w 0x16c42a785cd0dbe 0x5342c8855d0bd2 0x192404280350c9e 0x1f4204cc0990197) (w 0x3c601a88030c4a 0x21401a841f06d5 0x173420b40f78c92 0x3dc01a864f1006))) (q (q (w 0x17a42ad85b10a9e 0x2140a685910aba 0x2ca04cc0990c92 0x2ce04280990622) (w 0xecc10780570b09 0x2cc327838701e2 0x3c604280990c92 0xd1207bc6ff0c71)) (q (w 0x5dc32b82950842 0x2cc12486490c9e 0x266012809901e2 0x8341a583b905bd) (w 0x15c12b87668167 0x114329865510c2 0x15942de85910ab6 0x172078c6490132)))) (q (q (q (w 0x3c443080570166 0x2642c8855b0c92 0xd43cf40b3804a 0xef432640f1810a) (w 0x3c405986390c92 0x283c09140b3804a 0xab4122863911f2 0x2cc1c7811f05e2)) (q (w 0x21407885910ab6 0x1fac17882ac81e3 0x47c059838f01e2 0x32e06580b3810a) (w 0x16c422784150f1d 0x194c327864d0b22 0x5dc0658099010a 0x14432640f18166))) (q (q (w 0x2cc04c80f10c9e 0x1741d940518196 0x86407886490c9e 0x9404280b300a2) (w 0x21620a887e80a3 0x18e434883d50dc9 0x7242be40998692 0xfe418980990167)) (q (w 0x1bf41a387928133 0x1aa065c6d30116 0x12c065406b89ee 0xb02025c6d300de) (w 0x15c0f5812d01d6 0x15742bb87610b3a 0x2514097406f831e 0x22e04581a3041e))))) (q (q (w 0x41c45788690295 0x3ac1bd800881d7 0x3ae02280510c4e 0x3ac17d831b05e9) (w 0x26cc32985910db6 0x26402280cb0c72 0x125a075c0510c4e 0x26cc18d86f302fa)) (w 0x1e5c02280cb0c72 0x14431380990ada 0x1e3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,4575274454475914690598),(7,130868618266211813188427790),(11,534853572365972554773314044048),(13,128104917229738),(15,1058448728514551943),(17,4239536166933935209913535662506119),(18,33),(22,6899870500373311791134),(23,2072609),(24,1139534415481421978),(25,128103306305670),(26,217),(27,318540521099832605864570109338141866450950),(32,87420973490319),(33,71636529590043331395698824),(34,14698537099),(36,72542633438249964938723358),(37,8634058125026774081695),(38,1053958324973297819),(40,12953534495),(41,563003285842821152),(45,15975173127648921772049),(46,113259361591311),(49,827030388608137522873677111307),(51,1504245711217352711),(52,2914878324013321682975),(53,4612190479866279976992),(54,16980517037),(55,7121159343620470726694),(56,1058466873409659014),(57,716157013214765191),(58,79724190687278),(60,1433759),(62,1085481321462358161),(63,626455997486003321131781193760),(65,60149737269758787654810196241998233606),(66,121502545084448),(69,8892389103252842864799),(71,131956429406296),(73,68727060914218),(74,623987672086694262817761796126),(75,8302021237500062253198),(76,1058466322848366751),(79,70730425570698803507068954),(85,28110587807869520008265734),(87,7969948304130679447688),(88,16442941589),(89,1058466322848366639),(91,1053962723153666195),(93,14832787611),(97,7969952807728494829704),(100,886396503815640993730744909896),(101,8634008573885262585994),(102,12987588814962026479648),(103,7748434236364347834515),(106,7969898764532966391943),(109,9298167906332932571166),(111,927820691297132586),(113,972877035583225992),(114,1558357078010716219),(115,9298244509317771944078),(117,72543814304624903162642464),(120,76473450407670954105192555),(123,1085473625686343726),(124,409868250168680467),(125,1441220604597805088),(126,10551947481160811274251),(128,1824007880823758854),(129,105563317993505),(133,542280306054979657979772788886),(137,563008781253255215),(138,119857371897991),(139,8389402683),(141,5760432135305891039584357900877850),(142,10201342041),(144,1288047087694594070),(145,1288047087694594062),(146,1288047087694561294),(147,15704358954),(148,932332544376094865),(153,1085496166010282159),(154,67706967138865037586153502),(155,62128917127200),(157,1008911880251637793),(158,139103993340121),(159,29319845619331283319775258),(160,954876934013198478),(161,864749957293801514),(162,1085497266796634158),(163,111838847155969964563513394),(164,9298240006267497734279),(166,413),(167,131955220553809),(168,222104838832168),(176,1918668573440592896006),(177,792729753027199111),(178,986402131606364295),(182,1080977164629041184),(183,10671546392),(184,8389361723),(185,1058448728514478214),(186,9335133493863080468652),(189,106115490021547),(191,76473450479729097831727248),(192,1058448727105191982),(204,102815948431406),(205,37783211994024354503131168),(211,837765199746654367),(213,1558298803491651643),(217,1058448728716075162),(218,13355924648405873598509),(219,111225750706041200413483065),(220,53332488683552),(223,7859114700806605160595),(224,132505043869831),(225,1135039063264813231),(226,53332488224793),(227,138554573168781),(233,11142342363015744405542),(240,792727004046802990),(241,96768433111086),(247,37480722140570882396266543),(252,1842034374364004401),(253,1441187617638187025),(255,15200626076825239683089),(256,129206173786158),(257,481918149437284378),(258,132503701938349),(264,11806564787647223922720),(265,1080899648723738656),(266,1711498163213279348),(270,1139543212648005808),(271,13577312604387052888081),(274,68727060914236),(281,1693550280258109513),(282,87421308641369),(284,106115490013330),(285,1085473625216540847),(288,139102986379445),(289,13577312604387119996975),(293,1080969473349263407),(296,792374110366181861467627921426),(298,1139543212647997579),(300,113812004266123),(302,9335043409777113260203),(303,1085496718383653081),(304,8855306453474438480016),(307,1085484072321990798),(310,481930244065239087),(318,58337570675922776699854991),(334,1085495067505189033),(340,12886425631),(346,1441187618913452064),(347,1441187618913386528),(348,1441187618644951072),(349,60150082105389812032584157029074305056),(354,96722736381093845670412320),(355,7383693401798483610300884095459404),(360,108099036648652806),(368,1058448728514732186),(370,14647151694822637142088),(371,145657137931017299319758459804868308779018),(372,76473450475217251531636910),(373,76473413397078220318564523),(374,1139543212648169671),(377,9335137998014543954074),(378,58830449360938),(379,7121280980950302679199),(380,103366643884202),(382,3357681263619953197062),(384,626470506293123857879939006668),(385,13355924648407215857675),(388,6693457639999320171120349900070922),(389,2535588434585428005269529453387794),(391,1058469622054510795),(394,11142189240628413808657),(395,111230473617480518912974896),(396,129207314538635),(397,1917027),(401,927828394523099279),(402,481917598875992083),(403,111234531356220838533414989),(404,1630361895557636173),(406,563013732679770189),(407,954876934147416206),(410,9298086833844199817248),(412,5132043903511762050329466895646862),(414,123709018464398),(415,309504656600051881609282052102),(416,6494028612805793497224),(417,132505983983792),(422,13208949726246301384768),(423,1504246261309063182),(424,563003284097597466),(425,16980385937),(435,15054128499941815476256),(436,1058465773025312903),(438,321),(442,1085481321059459118),(445,13892837511),(447,113809185431598),(448,1139534413668950073),(449,1288108110657085466),(450,116562259992721),(454,76473192036149335736828076),(455,132506252435609),(456,9335137998014476845201),(457,132503030603822),(458,196828219367522),(459,4169256920474808737806),(464,58830448975883),(466,842268248410013742),(470,129203287834763),(472,96720965417101575888158752),(475,9335065929974676054216),(477,86442144147048117584379915),(482,96768432914478),(484,856730678146176996341057290266),(487,37480869849649054959132704),(495,1085497267669663952),(497,132506252345520),(499,911230258961467465011617718304),(501,14564294809),(502,13356005718149585920045),(503,9335137997465191145678),(506,1139539913442271385),(507,1058466873409658961),(510,1558296054712647754),(512,1558296054712582170),(513,1558295504352788506),(514,7969948287086235893896),(517,62129386946608),(524,12986944727088460570656),(529,1837537373954220104),(541,292759816450072593),(543,113813212414094),(548,563013731606028348),(549,1585320400450560032),(551,12765628834750780792858),(552,132505983885488),(553,626468390340880123453352042700),(554,8855364980473217122336),(557,1585320401323098144),(558,1585320401323032608),(559,8892384613948544639144),(579,8892344070006086434985),(580,76170997470230226033541274),(586,1630433370859986986),(599,206715971502168),(600,1747432393037717551),(603,864774695365640216),(608,1932094823784333338),(610,139100771688618),(612,1080994218401956027),(615,10268893322),(618,1657386792527921232),(619,7464550728467797728579036809797680),(620,1657386792527724592),(621,1657386792259289136),(622,1085497817961980074),(629,355810211233259546),(632,7785300018),(639,508942495779250208),(640,1139531664017686696),(643,206715971502136),(644,1711436585663037532),(645,50029926801422),(649,1711436585663037500),(651,17594266599438),(653,9335151511563212128460),(657,113810125045895),(658,424),(659,508960090113040416),(661,7583957040),(662,562985691509030944),(666,932341891634372743),(668,9335137989217175961781),(669,213856219643910),(672,936862535235526801),(674,222652312666118),(675,224851335921670),(676,224853617901608),(678,68725986951200),(679,3547451),(680,16175046861),(683,3514653),(684,4169401053807041175584),(685,3514655),(686,432),(687,120410617364555),(688,218256548134952),(690,420),(692,1085481323139948679),(693,3186987),(694,416),(695,17531121683048928624328710),(696,3350827),(697,65289410679054060817121415),(698,3481903),(699,3547439),(700,3186995),(703,124528251687747438365638681),(705,208915598639164),(706,8892267506061763010702),(709,132504104632497),(710,132504104640657),(711,3547457),(712,428),(714,222656742391880),(715,8080525187430506422427),(723,3514703),(725,3383643),(726,508942496047685664),(728,3514715),(733,9298244509316631068872),(734,3449191),(735,3481959),(736,1080987069696835665),(737,3481963),(744,35738154893344),(745,109415830383387161211174954),(746,1135039063265091786),(747,139104060407989),(748,7248633898),(749,3449203),(753,114363102093451),(755,8633923006042299809964),(757,8389361724),(761,1013431426891784399),(762,106114684625033),(763,17594266632214),(764,1053958323832209555),(766,292764765259038737),(769,11142887295272188502030),(771,203423812059243),(779,1085463728806281351),(782,9298240005716868702286),(783,8265123213309704355872),(784,9335137998012329345196),(785,1134990677303369817),(798,91279765927437541271003163),(799,1135039063264952522),(800,8855446057364291846193),(801,8080516174183870578843),(802,10671497351),(812,111230030823565154772009007),(819,8670951602728899829918),(833,123158188507169),(834,14832836817),(835,139102986330258),(836,8389353532),(837,11142342353119804121105),(838,35738154827808),(839,1058459725644046478),(841,2140056527769685803014),(842,481935193277063182),(844,932341341542989970),(848,139104395690157),(849,7181221926),(854,3547423),(856,563012082338488352),(857,11806425149669892284448),(858,1080983764853334109),(859,93469629595694),(860,1441187618846343200),(861,1058466322848104595),(863,1135030266030194748),(865,124523528821360612035919904),(868,139104396075210),(869,106115288629401),(871,10671571097),(872,10671562894),(875,106115490078890),(876,106115490013355),(877,3514721),(878,139104395993304),(881,139103322218696),(884,1139531116141191322),(885,113813010702478),(889,139104395944141),(890,213310893555784),(891,1139516821147631770),(892,102815008776326),(897,1013431426219999344),(899,35737886392352),(900,119860794843279),(901,139104395731117),(902,68010047157495888950247560),(906,68723839205408),(907,16175079644),(908,128653464461342),(909,128657893646432),(910,139100771705005),(911,6936818032266620067982),(912,132505715417264),(914,138553499271261),(915,1135039063399211180),(918,114363102224523),(920,103366643843242),(921,8634058125027579117706),(923,9298244509318241452204),(924,139104395854029),(925,9298244509314483323048),(926,114363101986951),(927,8634062630277010899082),(928,986402131404865678),(930,12322780866295170981919),(931,113813010628743),(932,132505379938511),(933,1441235448004739104),(934,10551749296938616569873),(935,8634058125023820988551),(936,102816753819802),(938,1135036313412165786),(939,8633918497494601515146),(940,66801195268999683409158331),(942,32340684347767820887670790),(943,8634062628074497925258),(945,138549069258782),(946,842269349062525062),(948,16980517089),(950,15771852939),(951,15771975789),(952,53332421509185),(953,986399379740115086),(955,139104396075178),(957,8634058125027579355278),(959,94018915745931),(960,120407194738827),(961,1139531116342493384),(962,120410080764051),(964,945868085222645907),(965,990912328639144083),(968,96218677321870),(970,139104060408020),(971,3416427),(972,1085481323139809415),(973,132504104689837),(976,1085491220020134095),(979,87421443252359),(980,123709890977992),(981,132506252083345),(984,132506990543048),(985,15101272268),(987,15101198540),(989,1085491220020060364),(990,128655746162752),(991,118761350283287),(992,7464550728467797728603775821422622),(995,15101264077),(996,13624508557),(997,138553566380233),(999,79167991570447),(1001,120410617782426),(1003,8634058098081557733406),(1004,1441220604597829664),(1005,1135037413930541228),(1006,596758736424455115552935502029),(1007,13356005721448725102666),(1008,9335119974817928274067),(1010,12765628837499559862303),(1011,9298244509318241820880),(1014,12765709902292852490266),(1015,139103993192653),(1016,936862535235395729),(1017,13577312604388730871887),(1018,202317723697200),(1020,7785431122),(1022,981890276178255899),(1023,106393072869272050417238048),(1024,932332544376094859),(1027,114363102478471),(1028,3506368),(1029,62871669684270892730925194),(1030,1008911878036652093),(1031,132505111371945),(1032,130307229155533),(1033,196820165476422),(1034,11806564761258609205280),(1035,129758144192687),(1036,15101239504),(1037,10551893412126692425745),(1038,1139543212648104124),(1039,12765709907790410670111),(1040,1053937981860438159),(1045,12952510513),(1046,1135030261601239129),(1050,563008783400951834),(1051,9335137998014946975950),(1052,7181254698),(1053,132506990485703),(1057,1288079523287539726),(1058,1139516821147566234),(1059,12685041810),(1060,102815746965650),(1062,139102919499930),(1064,53330676506672),(1065,1058452027854921882),(1067,62266763696777452650233873),(1069,132506923425997),(1070,83567246180384),(1071,17531343052985563827470346),(1073,1053955569750753322),(1074,196820165550118),(1075,9298240006265349947546),(1078,1058456975590146186),(1083,53332220182560),(1084,1139516821147631786),(1087,53332488618016),(1088,114363102478351),(1089,9298244509318241714379),(1090,132505044336841),(1093,9335133493863080427692),(1099,113810125013137),(1100,1824007878944710662),(1102,1819489987075645487),(1103,102816485294234),(1105,792729753027223687),(1107,1058449279075868826),(1108,96218677100678),(1112,120411087610010),(1113,1058465773025312906),(1114,123709823770769),(1115,106114214731921),(1116,106115490029721),(1117,12987016787981905813536),(1118,1013430876934668495),(1120,103366643761299),(1121,8634067138824441004115),(1122,86447494243330725455560751),(1124,114363102011527),(1126,16443138194),(1128,103366643671194),(1131,98416425255046),(1134,102816082509963),(1135,132506923262125),(1138,869297543829471378),(1139,1135039063399309484),(1140,103366643605651),(1142,1918673077040152985610),(1143,120960977428627),(1144,12987016787981905428497),(1145,96718677547955175890878481),(1146,1049453076279795854),(1147,15772262570),(1150,563003285909995552),(1151,132506923147434),(1155,96768768688296),(1157,846779546095444138),(1159,986399381686542483),(1161,101716571013289),(1169,12550660243),(1171,846779546699251858),(1177,9335151511563211866284),(1178,9335133471323024957615),(1179,8670951612624504479882),(1181,1085496715766096047),(1186,96768768532615),(1187,132503232192687),(1192,1139516821147680944),(1195,1139544862318485692),(1198,13355929156955920621615),(1200,1058466322915647630),(1202,1080981022584717456),(1204,8634058125027780444298),(1205,1135030265493799005),(1209,113260301246479),(1212,1058466322848104590),(1213,9298086833846011830353),(1219,208915598630971),(1222,117111814414470),(1223,527418073891008798754985894024),(1225,995414278193504406),(1226,18438258805648117498970122),(1227,1013430327245922507),(1229,8043694750228364476574),(1231,113813010628689),(1232,9335137990317962666160),(1233,139104060145844),(1234,8855148803289835233310),(1235,8265010643666361106462),(1236,1139513522210095258),(1237,995415378242396298),(1238,846779546028318867),(1240,1139544861982597307),(1241,128655343083563),(1242,1414190210337841178),(1243,12886147129),(1246,1085495067438088337),(1250,1824026575072108616),(1257,139104395993293),(1258,1085495067438227601),(1259,1823983689688825871),(1261,1085495068646301872),(1265,936862535235256395),(1267,9298023807094487400602),(1268,932341891634348167),(1269,96768164479022),(1270,932356183070220359),(1271,6789090952341407989849),(1272,139103322177681),(1276,79169199677487),(1278,9298140877039728304144),(1279,224306882388040),(1283,9335151511563211907253),(1285,1080963428250927248),(1286,86871083065377),(1289,1085497266461343889),(1292,138554169589859),(1293,196825936961634),(1294,9298240006267497734291),(1295,1058466323049865370),(1296,9335038906177552965786),(1298,1139543212647989422),(1299,8892384605701536342214),(1301,1135012665723953216),(1303,856725236946700783730016108570),(1304,1630361895087759402),(1307,8892384605702140330191),(1309,972892978904481927),(1312,14161445043),(1315,139103321661585),(1319,1139540460647653546),(1320,1139543212647997615),(1322,9335115467920034455733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521582,get4 s2521582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec101882b0c05 0x12ac2d08307007e 0x17641f684970ac2 0x15742bb831b0226) (w 0x3c432b856d0f2e 0x26cc1fc834902ba 0x114065863900de 0x14431380990c92)) (q (w 0x189c04c865301d6 0x394436403b80a2 0x14431380790c92 0x2043b6812c8133) (w 0x144313864f0132 0x2662c885b10ca2 0x88c13683fb04e5 0xc92065c55d0a9e))) (q (q (w 0x3960a888ed0202 0x125c25483050196 0x15b43cb831b0bb2 0x26cc037815f02ba) (w 0x264329804b0c72 0x193c02886270c92 0x1ac32b40998caa 0x1234268864f144a)) (q (w 0x14431386510116 0x18f44da408b8132 0xc1406580e5036a 0x57c2bb854f0f2e) (w 0x15742b682f502ba 0x26cc18d85d900de 0x22c329804b0c72 0x14431386490c9e)))) (q (q (q (w 0x55c0d3403b8076 0x230c3fc404b85ee 0x21dc43f8503082a 0x195424683ce80df) (w 0x19440a7864d0a1e 0x1ac4328408b8076 0x22c32b86550c9a 0x1e4310408b8076)) (q (w 0x26602886270e16 0x203c302858d02b1 0x23fc2a6836506e2 0x14431380790096) (w 0x26432b864d0ca2 0x542025c03b0116 0x1654111816b036a 0x4dc43281470816))) (q (q (w 0x195401a823508f6 0xed42b285db0b7a 0x15b43cb8329011e 0xc6c328814f10fe) (w 0x14431386490ca6 0x4c113853a8117 0x11d423986f5028e 0x1bc1da8329046a)) (q (w 0x16f401a887f10ee 0x1b6c22585650bb6 0xc6c18186510b22 0x1be326856d0f2e) (w 0x86c3c080411015 0x1c2c1b283710c0a 0x194405b86f300de 0x6aa020c6530c9a))))) (q (q (q (q (w 0x16c4020864f05fe 0x1944324808b0b22 0x194c02886270c9a 0x195a01dc03b0096) (w 0x1944324803b022e 0x10541fb87248077 0x164436d845b10ee 0xe742af82f48083)) (q (w 0x12e2b285db09e6 0xcd4311842b0ffd 0x18e2045c6db00df 0xa4202408f841a) (w 0x68431c409981a2 0x2260448638816f 0x18e2065c20b0c71 0x7240d440e5841e))) (q (q (w 0x3c60cf863881d7 0x18e207fc2070c71 0x724048410183be 0x41e0ee86388123) (w 0x18e2089c2090c71 0x724011411783b6 0x4663c886388047 0x18e208fc1c90bf1)) (q (w 0x237431c41479152 0x54e49a86388297 0x18e20aec90b0c71 0x244c31c416b928e) (w 0x5f649b863882ef 0x18e20c5c27d0c71 0x58c31c418f928a 0x64e4d6863882c7)))) (q (q (q (w 0x18e20cfc6430c71 0x72450541a18476 0x69e0e488208347 0x18e20d4c1c91449) (w 0x7243ab41ab8632 0x6e00d8638836b 0x18e20edc6670c71 0x6cc31c41dd914e)) (q (w 0x77e17086388367 0x179a0f2c93b0c71 0x1e431c41e78392 0x7a640b863880f3) (w 0x18e2103ca510c71 0xbac31c4209920e 0x83630b86388417 0x18e2107c5970c71))) (q (q (w 0x59431c42198672 0x88e29a863882cb 0x18e2016c02d0c71 0x228c31c42278d32) (w 0x5fe0e4817e846f 0x18e211dc2590c71 0x122431c41c38386 0x9264f48638848b)) (q (w 0x98200fc01f0c71 0x1c7431c42578392 0x96e0e482e884b3 0x18e2130c4dd0c71) (w 0x72408542658b0a 0x9a60e4838c8217 0x18e2135c7650c71 0x4cc31c4205840a)))))) (q (q (q (q (q (w 0x4d609a86388267 0x18e20b9c1730c71 0x724320426d853a 0x1f603e86388393) (w 0x18e201bc0370c71 0x9401d426f8a82 0x27c40fa86048077 0x5c426d865700f2)) (q (w 0x11a42e7841506ca 0x11ec01a814d08ca 0x189c01d86490caa 0x10540b8405180a2) (w 0xd436e84650cae 0xee028803b0c92 0xd82028c2870d19 0xe2c03d817185da))) (q (q (w 0x9c614685d083eb 0x9ce01d82a90c4d 0x1eaa13ec15b0d6d 0xa3c296881503d6) (w 0x5242ea80708523 0x3b409440718626 0x1f61c9807c8253 0x52651588570c11)) (q (w 0x19aa149c38b0fe1 0x16d433c867f07ce 0xd3a14ac14d0b9e 0x87c02f8373091e) (w 0x1641dd405f862a 0xf8a02cc55d0d5a 0x9ca10fc3990726 0x21fc35f429d80f2)))) (q (q (q (w 0xe1c19e42a98e4a 0x5342e781b68557 0xa72156c21309fe 0xa3410940b38166) (w 0xec3258649004a 0x46c22d42d3853a 0x1ae420e80f50ee2 0x1b6c2ab828d10a2)) (q (w 0x3d60a685870b22 0x192a08dc1710cad 0x193c324803b01ea 0xa4408d40b38166) (w 0xb4c0598651070e 0x161c324803b0c96 0x2052059c29d029a 0x192c14682030252))) (q (q (w 0x5342c386490076 0x15fc0b740f5853a 0x53411a887706ca 0x46c15586508237) (w 0xb4c059865301ea 0x2ce01d864b04e6 0x7540eb818d11d9 0x7c4144828b0146)) (q (w 0x20430288150012 0x15dc059805700f6 0x9cc0a6855d0b0e 0xa74324803b0c96) (w 0xa1c40e86568103 0x704302881511e6 0x2ce2b4814d0b0e 0x3d640384950f61))))) (q (q (q (q (w 0xb6c1eb804d06c5 0x46c43b83d90a46 0xe1c328404d810e 0x3d41b2837d009a) (w 0x15a405989b30ca6 0x19242b680810f2e 0xb4c14e803b0c96 0x2202026c02504e6)) (q (w 0x220c1af408186ca 0x160c4e2889c8167 0x3d629680fb051e 0x214408dc25303dd) (w 0x257424b832b0d72 0x6a418d86531366 0x170c22580f50cae 0x14942c385b50bd2))) (q (q (w 0x1924328864d029a 0x134169803b0c96 0x26dc138404d853a 0xe3c01d864b0c92) (w 0x11a201dc04d05a6 0x11942f489870e06 0x192401a864f029a 0xec02682d309a2)) (q (w 0x136131803b804a 0x7a400487e11181 0x3d601d80b70356 0x21e2094c7f50cc5) (w 0x101c0f581290d0e 0x3d40028849033e 0x128c05b84a10386 0x5342e7803b03d2)))) (q (q (q (w 0x1fcc282852681eb 0xb1432a864d0ca2 0xec0a685870b9e 0x128425183130d06) (w 0x3d415880b703d2 0xc4c10040f58076 0x206c30941298076 0x4d42e0807f0cda)) (q (w 0x41c04781170432 0x5d437b895101da 0xa8c32881990416 0x1fe01d804d004a) (w 0x2304047c8cd1265 0xa8c03f84c510f2 0x32443b407f8076 0xb3c193835b06ca))) (q (q (w 0xd3409b847b05f6 0x198c32f87bd0286 0x16fc0a685cf0cc2 0x3261a485250b86) (w 0x9bc17d88390c21 0x21fc478836506b6 0x13245108795082a 0x5342da86e9109a)) (q (w 0x101c3ca41178076 0x2240b283630992 0x222c00484fb05b6 0x66413c810f1266) (w 0x194209ac03b01e2 0x61c09a8655022e 0x22ec326411781ea 0x17642518795082a))))))) (q (q (q (q (q (q (w 0x50e426814d0b6a 0x115426783eb0ae5 0x1e543c184150872 0x13b425182fb073a) (w 0x176c23585d905ea 0x13ec05881870aca 0x24cc445800909ea 0x50c13c810f02ea)) (q (w 0x194401d81870caa 0x3d408b850f052a 0x1a0c01d80f10332 0x3d42ae86ad00fe) (w 0x21941bf827c8163 0x19540ff86530c0a 0x16fc0a6864b0ca2 0x1ab403f86830a4a))) (q (q (w 0x94c0b041178aba 0xa1c34685d103fa 0x128c2548a4f0e62 0x1fcc32641438076) (w 0x219440980130286 0x16fc0a685cf08f6 0x194432a846b0a4a 0x1a0c28782950c96)) (q (w 0x1b0c0fc89fe8287 0x4de0a6813704a6 0x1fc05881170285 0x2c607a855d0d5a) (w 0x195a016c1390059 0x28320a1c6550126 0x50c329402d805a 0xc5a0b7c18702c3)))) (q (q (q (w 0x1adc0f1837f03d6 0x5c632a886502b6 0x14942df814d0b9e 0x2941d0856e82eb) (w 0x78402b81230a2e 0x56c00981eb035a 0x219440987c109ae 0x5342e7846b08f6)) (q (w 0x14942df855d0d5a 0xea009c143009a 0x4c32a402d805a 0x19440ba802d0027) (w 0x3d4058816f0ca6 0x2c61128656805b 0xa140a58a410e7d 0xea07ac03b113e))) (q (q (w 0xa7c01d41438456 0x5d6152803a82b7 0xea0c6c19d0075 0x2dc01d419d834a) (w 0x446088803a816f 0xea087c10f0075 0x42401d410d821a 0x69613d803a8213)) (q (w 0xea0d4c2770075 0x9fc01d4105820a 0x78e141803a83c3 0xea0f7c2810075) (w 0x1340cb41f9850a 0x7f60268228832f 0xea0cac04d0329 0x3c401d41998332))))) (q (q (q (q (w 0x806151803a81e3 0xea101c2a10075 0xa9c01d421984ea 0x8a613c803a844b) (w 0xea115c6f90075 0x1d6401d42358ea2 0x9be3cd803a84c7 0xea08fc11f0075)) (q (w 0x1e2c01d427190a6 0x9d6460803a84e7 0xea13bc8670075 0x52c01d427991ca) (w 0x9ee422803a8297 0xea13ec04d0add 0x234401d415382a6 0x5760ae803a84ff))) (q (q (w 0xea140c9270075 0xe9401d417d82fa 0xa16491803a8507 0xea0c5c18b0075) (w 0x266c01d428991d2 0xa36026885e8517 0xea147c04d1329 0x26c401d4291921e)) (q (w 0xa7e4d3803a853b 0xea150c9a90075 0x21e401d41938326 0x67e0cf803a8547) (w 0xea152c3b10075 0x6d401d42a793ce 0xaae17c803a836b 0xea158c7310075)))) (q (q (q (w 0x77401d41db83b6 0x6ce0d9803a83bb 0xea0efc1df0075 0x79c01d41e583ca) (w 0x7a60f4803a83cf 0xea103c2070075 0x295401d420b8416 0xb4e264803a858b)) (q (w 0xea16fc8ef0075 0x1c7c01d420f841e 0xb8e424803a85c3 0xea174c8df0075) (w 0x1bdc01d42eb898a 0x8ee11d803a85db 0xea177c04d0d25 0x91401d41c38386))) (q (q (w 0x7e00f803a848b 0xea12cc2590075 0x227c01d425b84b6 0xb9e02682e685e3) (w 0xea085c10b0075 0x9ac01d426984d2 0x816102803a84d7 0xea17bc6d70075)) (q (w 0x1e1401d41338266 0x5ce0b9803a85f3 0xea0c0c1810075 0x134041403b84aa) (w 0x13602682508107 0x13ca08cc11902b1 0x29e05380a90636 0x8da054c2830231)))))) (q (q (q (q (q (w 0xd4432542378226 0x32c4d042518cae 0x8140ba815905be 0x6e41f284b684ab) (w 0x91c1d5896b019e 0x9ac12a8287054e 0x2dc016813303de 0x103c1b28084819f)) (q (w 0x21616d83a706c2 0xb32111c0cb0445 0x1e643a0830d010a 0xb406780858112) (w 0x32c4d08410819f 0x5d43798159063e 0x522123c0f1016e 0x5260f583930d1a))) (q (q (w 0xc6c32b84f709d9 0x56c0a4873a84ab 0xa0e05b828702b2 0x1bc365801513dd) (w 0x3140b1818f066a 0x5540658237055e 0xe9c00482470506 0x1cfc0a685b50756)) (q (w 0x8140f78651019e 0x33e05b80f1005a 0x36c1ec87bf0bed 0xd841d3836510ee) (w 0x2240b282db059a 0x36e01680890f32 0x19420b2c0e50e75 0x1e640ac853901b6)))) (q (q (q (w 0xb410280890446 0x1c844c982408447 0xb6407280f7031e 0x128c0a286088483) (w 0x18ac32d84931036 0x2dc0c387bd0cc2 0x13d418d84ec828b 0x264c1eb851f073a)) (q (w 0x15942ed818f0e42 0x2dc114853905b2 0xb4078810f0012 0xa41f880e2848f) (w 0x3c40f5885d099e 0x9040a282470053 0x157435685390592 0x2411185250b86))) (q (q (w 0x3b411480f1021e 0x176431940e3805a 0x83425180570246 0x81407181591346) (w 0x15743568187005a 0x8a4078810f0012 0x18ca071c0b701da 0x48c1eb87630c0e)) (q (w 0xcd402b801d07b2 0x32c11b8163031e 0x15942ed855d0d5a 0x5140b28250828b) (w 0x88c016820501c6 0x8a4078810f0012 0x33c32880b701da 0xd641aa8264819f))))) (q (q (q (q (w 0x1cfc0b5834307ae 0x2f40a1829104e6 0x3c4016826b11ae 0x2dc0678219034a) (w 0x33c0d2808501c7 0x1c6c0254085805a 0x1d404e404b8cf2 0x15cc43f87ff06ca)) (q (w 0xf4c02a84150052 0x140437985390796 0x8f40aa82190502 0x3c4002873f045a) (w 0x2dc0a685b5034a 0xa427b8a188053 0x13c42ed84f30f7a 0x21439f839d0aca))) (q (q (w 0x1411681a10096 0x61c016820501c6 0x69411080f1016e 0x52432f4029819e) (w 0x83c0f580e50d1a 0x4a40f081f9050e 0x794122404b840e 0x16d400b806e80ab)) (q (w 0x5e19a814d07b2 0x18c4334881b0c1d 0x8f42ae80170d5a 0xaac1c980cb003e) (w 0x67c2048009045a 0x154076810f0352 0x81c0d584a10096 0x4a4014802d040a)))) (q (q (q (w 0x6c1ab826c802f 0x5ac0ac81190826 0x3d417881f9017a 0x2200fc20505c6) (w 0x3b40b5817501b6 0x7c0cf810f0222 0x5c328802d0052 0x5240ba81588097)) (q (w 0x81414386510096 0x7c0cf80cb01ca 0x12e0168029002e 0x6e43ff83d901a9) (w 0x14e420a814d0b6a 0x94411e82050a02 0xac400482230ca2 0x32c02582ab03c2))) (q (q (w 0x43c0cf80e50726 0xb400f80ed0222 0x5e01280170052 0x290405a803507ad) (w 0x128417882e306b2 0x7e05b81810366 0xcbc1c2833b0135 0x133c015898f0282)) (q (w 0x84412789b706fe 0xa1c32a8159056a 0x163c0a581ef0542 0x222a014c1990aba) (w 0x12e10c802d8286 0x1fc06481990052 0x7c0c3855d0d5a 0x84399405584d6)))))))) (q (q (q (q (q (q (q (w 0x1d604482490043 0x52c03a802500a9 0x9aa02ac017003e 0xb6c016c199005a) (w 0x324346828703de 0x61c2ae86ad00fe 0x154083873303d6 0x1a0c0a58017003e)) (q (w 0x7c2ae86ad00fe 0x22ea00fc01f022e 0x1954326836f026e 0x163c1438651056a) (w 0x174c0a685b50aba 0x14942e1850f052a 0x15401681ee80ab 0x1574356807f030e))) (q (q (w 0x5c00f814b02fa 0xb4002808e805b 0x61c02a81ef0332 0x5f42ae86ad00fe) (w 0x9400b801f0296 0x94c031828c805b 0xad40d686550c9a 0x19443258627056e)) (q (w 0xa1c0b4868300aa 0xbc40f182eb02b2 0x1ab42d3807f005a 0x5f42ae85910b1e) (w 0x7e00b814b003e 0x5ba016c0b10ca9 0x18e00f80558386 0xb403ac28703c5)))) (q (q (q (w 0x18c0e180858ca6 0x3cc09f401f803e 0x192c313864f083a 0x14c32b4063850e) (w 0xda029c14f0c9e 0x17dc409800b059e 0x189c327831b0246 0x14942df855d0d5a)) (q (w 0x2dc0a680ed03fe 0x5c03f80c90caa 0x7c2ae86ad030e 0x286c3994037816e) (w 0x1ab4091805708d6 0x27629285bf0aba 0x27204ac7630129 0x194c32a80950476))) (q (q (w 0x7c0768017006e 0xac201bc025016e 0x76a04ac20102a6 0x2560e1809500c6) (w 0x1ab4329807f02e1 0x16fc0a685cf0aba 0x5c01b80950a4a 0x240808020813b)) (q (w 0x18c13a815d044e 0x5c04a809d0476 0x1932010c025006e 0xa5401bc64f1462) (w 0x61c05b81610a1e 0x8400b85250b86 0x2763b6817c812b 0x1ab4329807f0025))))) (q (q (q (q (w 0x8404e80950aba 0x782009c017003e 0x18c03fc275011e 0x8404e809505d6) (w 0x14c0098017003e 0x19440128021002e 0x2740a5817c8027 0x8630e8862803f)) (q (w 0x49407680570301 0xd640c040538242 0x10041ce80ed07ae 0x14c06382fb07fa) (w 0x17bc2f486ad0b56 0x106c0cd850907b2 0x128c327865709ee 0x2dc103849d0942))) (q (q (w 0x194431380170026 0x7941ba813a80a7 0x7c05b801300a6 0x4c0998053802e) (w 0x3cc1c1811880c7 0x107443f409582ea 0xbec44287b106ca 0x170c24984970946)) (q (w 0x7dc346409d8a4a 0xa94129828d051e 0x163c0fd809d030e 0x192c30280590aba) (w 0x1f4329864f0636 0x14c03180170c4e 0x1cda02cc6510026 0x4ea031c2050036)))) (q (q (q (w 0x4c03e80590266 0x1f94326405980a6 0x16442d8864f0ca6 0x1f60298059002e) (w 0x6c42e382e50575 0xbfc20c8491058e 0x18b438c8a310896 0x170c03e86330c5e)) (q (w 0x5c0a685250b6a 0x14c02c801309a2 0x15c40ca40138a1e 0x3f41b38449035e) (w 0x193432b84f7006e 0x1574356864f0ca6 0x14942e1814d0b6a 0x16400b80130c4e))) (q (q (w 0x4e012865100a6 0x5e059839506c1 0x14e0ac82250325 0xbfc23580670105) (w 0x1074227405981fa 0x4e03c801280cf 0xa1c2f585170c6d 0xf5c02b80c70512)) (q (w 0x17cc3d482d506c2 0xb7c0188997082a 0x9ac00983ab05f2 0x10542c1865680fb) (w 0x53420780310bd2 0xac40fc82871482 0x1f6009807d05e2 0xd8404b85f3081d)))))) (q (q (q (q (q (w 0x4c03e808905b6 0x2dc3af826a80fb 0x239c08984868107 0x56404680310862) (w 0x7a40ef83ab05be 0xb8c178818111ee 0x4c0a5808301ea 0x974208403180fa)) (q (w 0x4c1d38255086a 0x1cfc2b285db073a 0x1f40a582e3016e 0x2a2018c031000a) (w 0xc3c231407d85e2 0x6c4ed40838a32 0x1c2404181c302d6 0x77425081e905e2))) (q (q (w 0x6e05b801f0302 0xe1c07b818304d9 0xbb40a1820b02b2 0x2fa046c1990402) (w 0x146c29083c70432 0xf3445e82cb05a6 0x1dec37183d107aa 0x1ff204bc0f112d2)) (q (w 0x189c09181070052 0x156c04b8057011a 0xc4009801b0b22 0x664018801b0096) (w 0x114c3dd40298026 0x1dea046c38713a6 0xa4135808905b6 0x4c018801b011a)))) (q (q (q (w 0x25e2e986608053 0x27610883810569 0x7bc1768287012e 0x14942e1814d0b0e) (w 0x61c32a804b0153 0x26dc16e87888097 0x121c15a82c90752 0xa1c0ac80970196)) (q (w 0x61c0f782a105da 0x14942e1814d0b0e 0x664135804b13a6 0x121a058c0130036) (w 0x5ac059c3d7131a 0x50c05e88d702b2 0x12c4e987b30162 0x664009801b04d6))) (q (q (w 0x2a432a404b81e2 0x2a4423808e8153 0x15c421864e811f 0x8dc10686270c0a) (w 0x156c0cc82a102b2 0x128c09340a98b22 0x2a442388cd0a3a 0xa40258005011e)) (q (w 0x61c00980310036 0x142c32740298332 0xb601686528097 0x24c339408f850e) (w 0xa40b740938cee 0x2a601880130036 0x1332058c15b1171 0x39c08384e50fba))))) (q (q (q (q (w 0xc400d80a9070e 0x2fe01481990026 0x1cdc39d817913d5 0x9340df84fc818f) (w 0x30412782870286 0xae43468159099e 0x6640f580cb0e96 0x3060a6858701e2)) (q (w 0x4c063821f0645 0x2a409980970182 0xa40cc818704d6 0x6c05f85250b86) (w 0xaf2054c0310026 0x19d2060c15b046a 0x28c432940938126 0x170c0c380210126))) (q (q (w 0x18ba010c01b0a4a 0x24e319862d1462 0x193438a8a310ced 0x14942e180970ca6) (w 0x55411682a6812f 0x4cc04b81eb0e76 0x2fc05480050042 0x6c0c381990052)) (q (w 0xb0a010c0130062 0x1ada014c20902ee 0x25e1e280ff02ce 0x25c014818b05c5) (w 0xa400282e28053 0x25432e40298042 0x78c32a82870422 0xa1c1bf804904b2)))) (q (q (q (w 0x8404281e300fa 0x16442ad814d0b0e 0xa401880130036 0x5342c3809c8093) (w 0x18ac02c866080fb 0xa1c03e865b0cba 0xb8c0f180a30caa 0x16442d3855b0042)) (q (w 0x4c00d85250b86 0x21402480290062 0x8400980310036 0x5ac04680b28053) (w 0x1405e80b500a6 0xb8c17881f90f66 0x126009801b13a6 0x117c3f380350f41))) (q (q (w 0x1742854053870e 0x32c02986270c9e 0xa402480630726 0xc4009801b0042) (w 0x195c14d82b68037 0x207c32640218c96 0xa632786530cae 0x6c0b080b70269)) (q (w 0xeda018c0b7030e 0x2dc3998969079a 0x48c313404981e2 0x13ec024805380ae) (w 0x3b400989331116 0x156c00d82290332 0x15401880b70b22 0x126044873c8063))))))) (q (q (q (q (q (q (w 0x1e8408384510b75 0x289c51b80e705aa 0x124135810f011a 0x2dc0098031070e) (w 0xd440840318036 0x58421a852105a6 0x7ac0728020806b 0x161c0918057018e)) (q (w 0x189c2c8855b029a 0x4c01a83ef0093 0x8a40cc818701da 0x15605b80310036) (w 0x14942e180370ca5 0x2dc0188055006f 0x4f42324031830e 0x97c23140558026))) (q (q (w 0x1540e1826109be 0x12840f4819f080e 0x1f432540558026 0x17600980598caa) (w 0x1744e987bb0601 0x1a1c15181e1050e 0x1540878013086a 0xb202ec01b0062)) (q (w 0xd401c827d035e 0x17dc053800b011e 0x156c07680130246 0x1542b285db0b22) (w 0x189c00d805d0062 0x2c10280488017 0x6c076805500ba 0x4540b9400b8062)))) (q (q (q (w 0x1c2404181da805b 0x7a425081c3005a 0xb41c387b6805b 0x51a016c01311ee) (w 0x156c029823b0e9e 0x6c076802d0b22 0x162016c00b0062 0x1fc00982870402)) (q (w 0xb400f803104b2 0x16c401440358016 0x2c016801f0b22 0x59a014c627006a) (w 0x1adc1e280cb022a 0x156c076812300ae 0xd9434a40358b22 0x6c4173803907be))) (q (q (w 0xccc1cf83a30946 0x1c642018491082a 0x18bc3eb8093145e 0xa401a86330c5a) (w 0x164429285b10b86 0xc4005802d003e 0x2e00d80ed0026 0x2a009c36d0041)) (q (w 0x20d4332400b804a 0x6e330865b0cba 0x22005c0790015 0x1afa00fc10f0222) (w 0x1812014c67d101a 0x37c4d286550d16 0x1b62016c5250aea 0x26a018c2ed0402))))) (q (q (q (q (w 0xd60138077042e 0x231432c80f30fd9 0x201c17d87c9006a 0x1c9409c887f06ca) (w 0x156c143829f0d7e 0x5342e785910b62 0xe61c488c8806b 0x23142c184210c9d)) (q (w 0x17a401a80390093 0xa1c2c8814d0ab6 0x1c400481ef02b2 0xc4005819d031a) (w 0xe241544035845a 0x1cb4022802506ca 0xe60f78287036a 0xa1c0da80450091))) (q (q (w 0x5342f485910ab6 0x8b401a81ef0072 0x20b201ac0310016 0x2ba01cc7250b06) (w 0xe4365802b0186 0x1afc09c804107b2 0x17a40c68159053e 0x98a015c287029a)) (q (w 0x22d440c85d5066e 0x5ec50e802b0712 0x156c14380488057 0xe60a685e90b22) (w 0xac01c86d903dd 0x6ec0bd402b943a 0xd4003802b01d6 0x1932015c0310016)))) (q (q (q (w 0xd041b28057069e 0x169c3e482fb0142 0x1c9c05040358b22 0x9c01a849b038e) (w 0x6740158031042e 0x674004818d02b2 0x2c0c3802b005a 0x9e018818702c2)) (q (w 0x1c04885f50681 0x6340ac8217000a 0xac0138187005a 0xc40c381610016) (w 0x9c13d8276804f 0x9ec04782b08057 0x192a013c02b004e 0xa1c017800b0426))) (q (q (w 0xb60b6864a8057 0x204007402f8016 0x192c0f9816d0486 0x15744d184a30932) (w 0x2c313814d0b9e 0x1954013802b004e 0x6f44454031804a 0xc401580359346)) (q (w 0x94017402b804e 0xcb4184403180e2 0x18427b85a313ae 0x754327854902a2) (w 0xab40f98299052e 0x14942ba864b0426 0x189c01683490caa 0x5640b48031004a)))))) (q (q (q (q (q (w 0x9c005848d031a 0xac0c38161030e 0x192c03a82128057 0x9401580270016) (w 0x87400380ea804f 0x804385858b045a 0xe42003c27b05da 0x161c0f5881505e6)) (q (w 0x192c005814d0d1a 0x1c25c89a3050e 0xad2015c00b004e 0x268c143868d0236) (w 0x176417a84a30656 0xb60a685870a1e 0xc60e881cb001d 0x13e42bd804d09dd))) (q (q (w 0x443ae800105a2 0x161c0e68517014e 0x6442b285db029a 0x11d424084770ca6) (w 0x16fc18d855d0062 0xe2c1b040018a4a 0x1a4007864d00ae 0xc423b82cf0002)) (q (w 0x194c02d8605005a 0x14942df855d0636 0x192c31380018016 0x2c01380070056) (w 0x70401980428057 0x22dc1c58a1313aa 0x5640c28042805b 0xce4de838b1426)))) (q (q (q (w 0xe624e821503c5 0xc2a021c7550095 0x11e423784e706ca 0x3bc1684049891a) (w 0x29428384af01ba 0x1fe417e87448097 0x11fc236846f0092 0x16442d3815f0096)) (q (w 0x1934052814d0bbe 0x145c091804303b2 0x16442ad865709ee 0x1f3a021c5250aea) (w 0x10c02b89730066 0x5342f48039030e 0x2c2c5865709ee 0x189c01382e90056))) (q (q (w 0x1d1450f864c8067 0x11c444c803f0c9e 0x65a01cc15f11da 0xe7401c81d9007a) (w 0x15e40fe84f109de 0x7b444e84b10ad6 0x145c091800f014a 0x156c2ae864b091a)) (q (w 0x14942ba85910b4e 0x3e2007c5650bb6 0xe2c327835f05f6 0x25cc19f803992f2) (w 0x3ec007805700ca 0x53421d85870c0a 0x189c32b864b09ee 0xac013800b0066))))) (q (q (q (q (w 0x144c19980aa8067 0x2b417782310bd6 0x57c00886a2807b 0x145c09183a1007a) (w 0x13bc2f485910ab6 0x16fc11985650bb6 0xf60a685df0a4a 0x194411884230bd5)) (q (w 0x25cc07382ef0a8e 0xf402b806500c2 0x194c2778233015a 0x95432b831b09ee) (w 0x177c2df85db0c4e 0xf60a685250aca 0xac013800b0066 0x56c15f4027804a))) (q (q (w 0x143c0db402b846a 0x74c07c88ec8067 0x18fc14c818705f6 0x193c019865705e2) (w 0x25cc3e789790d1e 0xe5c359805700c2 0x1954015864b0b5a 0x9c117848d0c4e)) (q (w 0x15d40a685cf0b0e 0x281a015c00b0a4a 0xce0ab8269047e 0xcc0b0818703c5) (w 0x278c17a403f82b6 0x14ac0e882cf06ca 0x14942df88651026 0x7cc4b9804380ae)))) (q (q (q (w 0x194c01f864b072e 0xac31386550636 0x752015c0270016 0x75201fc5250aea) (w 0x61c15e821b0f9e 0x1260ad81e3046a 0x5342c386270042 0x12e00585250aea)) (q (w 0x25cc3e7803913ad 0x192c007889d00ae 0x13dc02581eb0182 0xac013822f0cae) (w 0x99a007c00b0c4e 0x207402b89731076 0x61c0f584fb03aa 0x1ddc25c821d12ae))) (q (q (w 0x14942ba800f02ea 0x3e01580270016 0x6440c480a711d9 0x15d401f81d70a2e) (w 0xe62b285db0a4a 0xb3c24b80310d45 0xe2c1af836105f6 0x15c4b987cf0c96)) (q (w 0x157411780390092 0x189c29285c30aea 0x11da018c6530636 0xe842a288ed0022) (w 0x156c28b8123014e 0x176c29285bf0b22 0x3423b40118aca 0x227400881cf039a))))))))) (q (q (q (q (q (q (q (w 0x7ac060864b03da 0x194c01e850f0062 0x14942df86270636 0x8bc005802b001e) (w 0x122a006c025004e 0x15c4ea838b11ea 0x156c3a681230c0a 0x189c27585910c9a)) (q (w 0x55400680ed0016 0x19340168604801f 0x48c02b81590b16 0x3407684eb0e9a) (w 0x16442ad800f05d2 0x1dbc28940118016 0x1d8c16082870452 0x17a4008858b0c6e))) (q (q (w 0x3e007800d029a 0x1fb420a88b50ca1 0x193c31f82fb0802 0x193430280710d1e) (w 0x1d3409180570cae 0x1644275855b0b62 0x2c007800d01da 0x1eec328400f8c4e)) (q (w 0xbec20087ed082a 0x15c4b0835f0c9e 0x16c442d838b0246 0x202432686050ab6) (w 0x195c32584eb0876 0x34076800b0c4e 0x7cc0104011801e 0x5342c386550c96)))) (q (q (q (w 0x3e007800b0022 0xd84008c057007d 0x7ac16687491076 0x101c19b89ab0786) (w 0x8a4290851d043a 0x12e401d86c9030e 0x1282010c00b0eee 0xb02013c2010516)) (q (w 0x1d1c004402b83d6 0xb63b6810f0626 0xc610082c51345 0x128c24c899f09a9) (w 0xcbc013847b0062 0x340108655005a 0x6dc2d640278fde 0x15c013864b09fe))) (q (q (w 0x173c3a681230c0a 0x16440a6864d0ab6 0x143c24680ed09d6 0x8432a800b0c4e) (w 0x8e2007c00d001e 0x9e100825b0172 0x7a016c1f30085 0x5d4190853905ae)) (q (w 0x178c39c836106be 0xb432a838b0002 0x1814329831b0c96 0x15c275864d0e9a) (w 0x1ab400680ed0246 0x189c007800b0aba 0xcc01a82b08003 0x400fc0270402))))) (q (q (q (q (w 0x6007800d0016 0x136417d89ed08ed 0x12943ef81d1039a 0x5342e7865502c2) (w 0x15b43cb85650b7a 0x195c02b86530636 0x9c1c58016804f 0x181432680570002)) (q (w 0x189c3a684eb0246 0x159435685bd0636 0x3400780ed0aba 0x1ca000c0250016) (w 0x61c008400d81b2 0x3aa007c1e305c2 0x6d4171822d02ae 0x26dc27f86548023))) (q (q (w 0x3a00bc80101a6 0x5c004865503e6 0x40058213050e 0xbc291864b005e) (w 0x156432840178002 0x19ec35a845c804f 0x9e2c886db004e 0x19443d383790c09)) (q (w 0x9c32a81f310ba 0x5c086822b0c96 0x5e01280010016 0x2402780470ee5) (w 0x22013c00105c6 0x186a016c001075a 0x6e441687d9038a 0x15742c789b70e4a)))) (q (q (q (w 0xb8c0c38036805f 0x41428027005a 0x18140f8864a804f 0x340988057007e) (w 0xb8c0c3800b01b2 0x9e0138001000a 0xc643f85eb12f5 0x4c4364835702fd)) (q (w 0xb400580d703ea 0xce0008017004e 0x197c32e806b0cc9 0x195c035864e806b) (w 0x1aec24684d10ca2 0xcc00b8027005a 0x3e028800e8067 0x9c00085230065))) (q (q (w 0xa4c1ea81308067 0x13c375403780f6 0x78c07581a71002 0xdc40a82870d42) (w 0xdc00040398c96 0x444fc800e806f 0x2c00080450c96 0x17fc4fe81c4801f)) (q (w 0x26dc32585fd0c1e 0xe401b800f01a6 0x2c000855d0b1e 0x4ac0138033002e) (w 0x235c0da400f8002 0x25ea013c00b008a 0xbc3d380310536 0x1c94014803508ba)))))) (q (q (q (q (q (w 0x13442c886db0042 0x5c007822b021a 0x194a017c48d0002 0x1944326864f00ce) (w 0x3b408685910b62 0xbe000800f005e 0xc6000822b001d 0x84392845d0051)) (q (w 0x164419083650db6 0xb6c21f836306c2 0x4340848031010e 0x5c0178001001e) (w 0x5e02382e2801f 0x332007c025001d 0x9fa010c5910db6 0x22014c0010402))) (q (q (w 0x3c00082790efe 0x8b2017c001050a 0xbb414082bd0346 0x22c0e440318402) (w 0x34018803f0b22 0x4c402b82e3030e 0x1b3c005800501b2 0xc60078001005e)) (q (w 0x12e417688cd0539 0x1b6c03786508067 0x4401880330b22 0x400586cf001a) (w 0xbc0028003001e 0x16000822b0007 0x61c114802b01bd 0x43400581091166)))) (q (q (q (w 0x3c00286450006 0x1b2c074400d8002 0x1ffc368826f002a 0xf2404f88fd07b2) (w 0x3400f87250042 0x16442d886db0c8a 0x3b4007800b01b2 0x140008003021a)) (q (w 0x50c00380208007 0x225c10082ed0216 0x1e18982f8800b 0x1234020806b0c45) (w 0x134432887250c3e 0x225c00280070042 0x2c016827101ae 0xc291800f0d9e))) (q (q (w 0xa400740058002 0xd6445883d6800f 0xb7c17c87d3088e 0x9c0048131023e) (w 0x26291800b008a 0x1c94328811d0371 0x1b3c00280070012 0x2002c0030002)) (q (w 0x12644d140078456 0x187a004c2010546 0x2439285910982 0xbec0118155045a) (w 0x1914368874706c2 0x1c04380d905b6 0x3b4001800f0016 0x4002810d020a))))) (q (q (q (q (w 0x8ac043874e800f 0x14084810d000e 0x42001c0030002 0x940014005802e) (w 0x1e142802c8007 0x17f42e8829b0c29 0x364db864b0013 0x1a007c05f0ca9)) (q (w 0x4095812d0032 0x2c06b8004800f 0x1c000812b025a 0x1e000822b000b) (w 0x192a008c0010c8a 0x26dc081824b0e0e 0x268c114849e802f 0x12e441b831d0bae))) (q (q (w 0x424005801713a6 0x440008005021a 0x40c00640198006 0x3600580110032) (w 0x1b40f384150d0d 0x182c3068287089e 0x192c2fe85d10c22 0x26dc40485b1002e)) (q (w 0x34086810501da 0x1400881030016 0x2400d40178002 0x4400b8103136e) (w 0x434076800b001a 0xe6a006c001000a 0x11a400389650132 0x291c1fa86dd0f8e)))) (q (q (q (w 0x40068005020a 0xacc00940178006 0x192c004c009102a 0x1e9c012855d0b1e) (w 0x340058017000e 0x3c30240138002 0x20242d386530c9a 0x5342e7855d0aee)) (q (w 0x5e3b48002801f 0x2c009800f0c95 0x3400b8003148e 0x15742c78008801f) (w 0x6c11587a7004a 0x4c007810d01da 0x4002800b001a 0xd4c3b482568013))) (q (q (w 0xc004800b0402 0x95c1148368801b 0xefc51d400f821a 0x36405d8551088a) (w 0x4002810d0e2e 0x44003800f0006 0x14004800d0016 0x1a2432b400f8002)) (q (w 0x4612b82870c9e 0x1f6c4c986850f61 0x74008826f0e2e 0x8ac32280d9025e) (w 0x2c00687cb001e 0x140048003021a 0x5ec17b400b8002 0x31407086cb0406))))))) (q (w 0x4bc00a870d07e6 0x2c058822b01a2 0x1408280030012 0xdec00340038002) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h78 h80 h95 h97 h107 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u14 := (R (R (R Z3944 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521582 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1210,(R Z2300 u61 61),Z3897⟩,⟨Z341,(R (R Z1496 u95 95) u125 125),(R u60 (R u51 Z2656 51) 60),Z4161⟩,⟨Z637,Z1867,(R (R (R Z3015 u114 114) u121 121) u124 124),Z637⟩,⟨(R u82 Z1010 82),Z2042,Z3594,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u14 Z2339 14),Z3936⟩,⟨(R Z405 u80 80),Z1528,(R (R (R Z2752 u113 113) u119 119) u125 125),(R Z405 u80 80)⟩,⟨(R Z747 u31 31),(R Z1903 u97 97),(R (R Z3227 u125 125) u128 128),(R Z747 u31 31)⟩,⟨Z1064,(R u57 Z2074 57),Z3665,Z1064⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),(R Z2378 u78 78),Z4025⟩,⟨Z488,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2788,Z488⟩,⟨(R u14 Z788 14),(R u98 Z1944 98),Z3321,(R u14 Z788 14)⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3803,(R u82 Z1114 82)⟩⟩,⟨⟨Z314,(R (R Z1444 u91 91) u124 124),Z2472,Z4074⟩,⟨(R Z612 u80 80),(R u34 Z1801 34),(R (R Z2906 u119 119) u128 128),(R Z612 u80 80)⟩,⟨(R (R Z938 u17 17) u27 27),(R (R Z2009 u111 111) u119 119),Z3489,(R (R Z938 u17 17) u27 27)⟩,⟨(R Z1176 u95 95),(R u60 Z2240 60),Z3860,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1214,Z2320,Z3903⟩,⟨Z345,Z1501,(R (R (R Z2695 u114 114) u115 115) u124 124),Z345⟩,⟨Z658,(R Z1875 u33 33),(R u60 (R Z3093 u59 59) 60),Z658⟩,⟨Z1027,Z2046,Z3615,Z1027⟩⟩,⟨⟨Z176,(R (R Z1256 u17 17) u27 27),(R u14 Z2344 14),Z3965⟩,⟨(R u1 Z421 1),Z1539,Z2757,(R u1 Z421 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 Z1910 34),(R u63 Z3266 63),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1072 u81 81),(R u107 Z2094 107),Z3703,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R u63 Z2385 63),(R (R Z4034 u27 27) u91 91)⟩,⟨Z513,(R u98 Z1736 98),(R Z2800 u114 114),Z513⟩,⟨(R u14 Z792 14),Z1958,Z3328,(R u14 Z792 14)⟩,⟨Z1129,(R u107 Z2198 107),Z3816,Z1129⟩⟩,⟨⟨Z320,Z1455,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4105⟩,⟨(R Z616 u80 80),(R u98 Z1826 98),(R u57 Z2920 57),(R Z616 u80 80)⟩,⟨Z970,Z2014,Z3500,Z970⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2250 107),Z3873,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1218,(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z352,Z1507,(R (R Z2721 u55 55) u61 61),Z352⟩,⟨Z664,Z1886,(R Z3198 u61 61),Z664⟩,⟨Z1039,Z2053,Z3632,Z1039⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1293 18),Z2356,Z3972⟩,⟨(R u65 Z437 65),Z1606,Z2768,(R u65 Z437 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1918 34),(R u63 (R u60 Z3270 60) 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3739,(R u18 Z1083 18)⟩⟩,⟨⟨Z276,Z1406,(R u63 Z2398 63),(R (R Z4041 u27 27) u91 91)⟩,⟨Z543,(R u51 Z1765 51),Z2859,Z543⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1983 u55 55),Z3341,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1141,(R u123 (R u107 Z2210 107) 123),Z3827,Z1141⟩⟩,⟨⟨Z330,(R (R Z1471 u31 31) u61 61),(R u51 Z2610 51),Z4124⟩,⟨(R u14 Z621 14),(R u98 Z1836 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u14 Z621 14)⟩,⟨(R u18 Z983 18),Z2020,Z3525,(R u18 Z983 18)⟩,⟨Z1190,(R u107 Z2258 107),Z3880,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,Z2331,(R (R Z3923 u27 27) u91 91)⟩,⟨(R Z401 u80 80),Z1515,Z2736,(R Z401 u80 80)⟩,⟨(R Z668 u78 78),Z1898,Z3223,(R Z668 u78 78)⟩,⟨Z1051,Z2057,Z3639,Z1051⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),Z2363,(R (R Z4017 u27 27) u91 91)⟩,⟨(R u65 Z449 65),(R Z1631 u31 31),Z2781,(R u65 Z449 65)⟩,⟨(R u14 Z781 14),(R u98 Z1937 98),(R u63 Z3274 63),(R u14 Z781 14)⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3762,(R u82 Z1103 82)⟩⟩,⟨⟨Z302,(R u60 Z1413 60),Z2456,Z4055⟩,⟨(R u107 Z556 107),(R u107 Z1781 107),(R Z2883 u55 55),(R u107 Z556 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1997,Z3464,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2223,Z3835,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z334,Z1481,Z2647,Z4136⟩,⟨Z631,(R u98 Z1841 98),(R u60 (R u57 Z2969 57) 60),Z631⟩,⟨(R u82 Z1000 82),Z2031,Z3553,(R u82 Z1000 82)⟩,⟨Z1197,Z2276,Z3884,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,(R Z2302 u61 61),Z3900⟩,⟨Z342,(R (R Z1497 u95 95) u125 125),(R u60 Z2664 60),Z4164⟩,⟨Z638,Z1868,(R u60 Z3085 60),Z638⟩,⟨(R u82 Z1011 82),Z2043,Z3596,(R u82 Z1011 82)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2341,Z3939⟩,⟨Z406,Z1530,Z2753,Z406⟩,⟨(R Z748 u31 31),(R Z1904 u97 97),(R u63 Z3235 63),(R Z748 u31 31)⟩,⟨Z1065,(R u57 Z2083 57),Z3670,Z1065⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),(R Z2379 u78 78),Z4029⟩,⟨Z489,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2793,Z489⟩,⟨(R u14 Z789 14),(R u98 Z1948 98),Z3323,(R u14 Z789 14)⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3806,(R u82 Z1115 82)⟩⟩,⟨⟨Z315,Z1447,(R (R Z2482 u111 111) u128 128),Z4075⟩,⟨(R Z613 u80 80),(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),(R Z613 u80 80)⟩,⟨Z949,(R (R Z2010 u111 111) u119 119),Z3491,Z949⟩,⟨(R (R Z1177 u95 95) u119 119),Z2241,Z3861,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1215,(R (R Z2323 u111 111) u125 125),Z3906⟩,⟨Z346,Z1502,(R (R (R Z2697 u114 114) u115 115) u124 124),Z346⟩,⟨Z659,(R Z1877 u33 33),(R u60 (R Z3094 u59 59) 60),Z659⟩,⟨Z1032,Z2047,Z3616,Z1032⟩⟩,⟨⟨Z184,Z1267,(R u14 Z2345 14),Z3966⟩,⟨(R u1 Z424 1),Z1541,Z2761,(R u1 Z424 1)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1911 34),(R u63 Z3267 63),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R Z1074 u81 81),(R u107 Z2103 107),Z3733,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),(R u63 Z2390 63),(R (R Z4035 u27 27) u91 91)⟩,⟨(R (R Z536 u27 27) u43 43),(R u98 Z1739 98),(R Z2802 u114 114),(R (R Z536 u27 27) u43 43)⟩,⟨(R u14 Z793 14),Z1959,Z3335,(R u14 Z793 14)⟩,⟨Z1130,(R u123 (R u107 Z2199 107) 123),Z3817,Z1130⟩⟩,⟨⟨Z323,Z1464,(R u57 (R u51 Z2499 51) 57),Z4109⟩,⟨(R Z617 u80 80),(R u98 Z1827 98),(R u57 Z2922 57),(R Z617 u80 80)⟩,⟨(R u18 Z971 18),Z2016,Z3517,(R u18 Z971 18)⟩,⟨Z1182,(R u107 Z2253 107),Z3874,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1222,(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨Z386,Z1509,(R (R Z2722 u55 55) u61 61),Z386⟩,⟨(R Z665 u78 78),Z1892,(R Z3199 u61 61),(R Z665 u78 78)⟩,⟨Z1043,Z2054,Z3633,Z1043⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1299 18),Z2357,Z3976⟩,⟨(R u65 Z443 65),Z1617,(R Z2776 u50 50),(R u65 Z443 65)⟩,⟨(R u14 Z778 14),(R u34 Z1922 34),(R u63 (R u60 Z3271 60) 63),(R u14 Z778 14)⟩,⟨(R u18 Z1088 18),(R u34 Z2122 34),Z3756,(R u18 Z1088 18)⟩⟩,⟨⟨Z289,(R u60 Z1407 60),(R u63 Z2402 63),(R (R Z4045 u27 27) u91 91)⟩,⟨(R u107 Z545 107),(R (R Z1768 u33 33) u43 43),Z2872,(R u107 Z545 107)⟩,⟨(R u82 Z906 82),(R Z1984 u55 55),Z3385,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u123 (R u107 Z2212 107) 123),Z3828,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z331,(R (R Z1473 u31 31) u61 61),(R (R (R u51 Z2615 51) u55 55) u59 59),Z4128⟩,⟨(R u14 Z622 14),(R u98 Z1837 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u14 Z622 14)⟩,⟨(R u18 Z985 18),Z2021,Z3538,(R u18 Z985 18)⟩,⟨Z1191,Z2262,Z3881,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1228,Z2332,Z3925⟩,⟨Z402,(R u14 Z1516 14),(R (R (R Z2747 u113 113) u119 119) u125 125),Z402⟩,⟨(R u14 Z694 14),(R Z1899 u97 97),(R (R Z3224 u125 125) u128 128),(R u14 Z694 14)⟩,⟨Z1053,Z2060,Z3641,Z1053⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2367,Z4019⟩,⟨(R u65 Z450 65),(R (R Z1653 u80 80) u95 95),Z2782,(R u65 Z450 65)⟩,⟨Z785,(R u98 Z1938 98),Z3317,Z785⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3763,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,(R u60 Z1414 60),Z2458,Z4067⟩,⟨Z565,(R u107 Z1790 107),(R Z2884 u55 55),Z565⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3465,Z917⟩,⟨Z1156,(R u60 Z2235 60),Z3837,Z1156⟩⟩,⟨⟨Z335,Z1490,(R u60 (R u51 Z2652 51) 60),Z4137⟩,⟨Z632,Z1852,Z3010,Z632⟩,⟨(R u82 Z1007 82),Z2039,Z3559,(R u82 Z1007 82)⟩,⟨Z1199,Z2294,Z3885,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2309,(R (R Z3901 u27 27) u91 91)⟩,⟨Z343,(R (R Z1499 u95 95) u125 125),(R u60 Z2665 60),Z343⟩,⟨Z656,Z1872,(R u60 Z3091 60),Z656⟩,⟨(R u82 Z1012 82),Z2044,Z3613,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,(R u57 Z1245 57),(R u14 Z2342 14),Z3963⟩,⟨(R u1 Z417 1),Z1533,Z2755,(R u1 Z417 1)⟩,⟨(R Z749 u31 31),Z1905,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z749 u31 31)⟩,⟨Z1069,(R (R Z2086 u33 33) u43 43),Z3684,Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R Z2380 u78 78),Z4030⟩,⟨(R (R Z510 u66 66) u78 78),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2794,(R (R Z510 u66 66) u78 78)⟩,⟨(R u14 Z790 14),(R u98 Z1950 98),Z3325,(R u14 Z790 14)⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3810,(R u82 Z1120 82)⟩⟩,⟨⟨Z317,Z1452,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4078⟩,⟨(R Z614 u80 80),(R u34 Z1810 34),(R (R Z2909 u119 119) u128 128),(R Z614 u80 80)⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2011,Z3495,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2242 60),Z3866,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1216,(R Z2324 u111 111),Z3908⟩,⟨Z348,(R u14 Z1503 14),Z2700,Z348⟩,⟨Z660,Z1880,(R u60 (R Z3096 u59 59) 60),Z660⟩,⟨Z1037,Z2051,Z3617,Z1037⟩⟩,⟨⟨Z185,(R (R (R Z1285 u81 81) u91 91) u121 121),(R u14 Z2348 14),Z3969⟩,⟨(R u1 Z426 1),(R Z1551 u78 78),Z2762,(R u1 Z426 1)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1916 34),(R u63 Z3268 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R Z2115 u97 97) u121 121),Z3735,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1337,(R u63 Z2392 63),(R (R Z4038 u27 27) u91 91)⟩,⟨Z539,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2804 u114 114),Z539⟩,⟨Z794,(R Z1979 u55 55),Z3337,Z794⟩,⟨Z1132,(R u123 (R u107 Z2204 107) 123),Z3823,Z1132⟩⟩,⟨⟨Z328,(R (R Z1469 u31 31) u61 61),(R u51 Z2598 51),Z4110⟩,⟨Z618,(R u98 Z1828 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z618⟩,⟨(R u18 Z972 18),Z2017,Z3521,(R u18 Z972 18)⟩,⟨Z1184,(R u107 Z2254 107),Z3875,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1223,Z2329,Z3917⟩,⟨Z398,(R u14 Z1510 14),(R (R Z2724 u55 55) u61 61),Z398⟩,⟨(R Z666 u78 78),Z1893,(R Z3200 u61 61),(R Z666 u78 78)⟩,⟨(R Z1044 u17 17),Z2055,Z3635,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1302 18),Z2358,Z3977⟩,⟨(R u65 Z446 65),(R Z1629 u31 31),(R Z2778 u50 50),(R u65 Z446 65)⟩,⟨(R u14 Z779 14),(R u98 Z1932 98),(R u63 Z3272 63),(R u14 Z779 14)⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3758,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u60 Z1410 60),Z2435,(R (R Z4046 u27 27) u91 91)⟩,⟨(R u107 Z547 107),(R u107 Z1777 107),(R Z2880 u55 55),(R u107 Z547 107)⟩,⟨(R u82 Z907 82),Z1985,Z3424,(R u82 Z907 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u123 (R u107 Z2216 107) 123),Z3829,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1478,(R (R (R u51 Z2616 51) u55 55) u59 59),Z4129⟩,⟨(R u14 Z628 14),(R u98 Z1838 98),Z2965,(R u14 Z628 14)⟩,⟨(R u82 Z997 82),Z2025,Z3540,(R u82 Z997 82)⟩,⟨Z1192,Z2267,Z3882,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1229,(R u14 Z2333 14),Z3928⟩,⟨(R Z403 u80 80),(R u14 Z1520 14),(R (R (R Z2748 u113 113) u119 119) u125 125),(R Z403 u80 80)⟩,⟨(R u14 Z695 14),(R Z1900 u97 97),(R (R Z3225 u125 125) u128 128),(R u14 Z695 14)⟩,⟨Z1058,Z2064,Z3644,Z1058⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),Z2369,Z4022⟩,⟨(R u65 Z452 65),(R (R Z1654 u95 95) u128 128),Z2783,(R u65 Z452 65)⟩,⟨Z786,(R u98 Z1942 98),Z3318,Z786⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3787,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,Z1432,Z2459,Z4069⟩,⟨Z575,(R (R Z1795 u97 97) u115 115),Z2898,Z575⟩,⟨(R u51 Z924 51),(R Z2006 u111 111),Z3467,(R u51 Z924 51)⟩,⟨Z1158,Z2236,Z3854,Z1158⟩⟩,⟨⟨Z336,(R Z1494 u95 95),(R u51 Z2654 51),Z4140⟩,⟨Z633,Z1854,(R (R (R Z3012 u114 114) u121 121) u124 124),Z633⟩,⟨(R u82 Z1008 82),Z2040,Z3589,(R u82 Z1008 82)⟩,⟨Z1200,(R Z2297 u61 61),Z3886,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1213,Z2311,Z3902⟩,⟨Z344,Z1500,Z2692,Z344⟩,⟨Z657,(R Z1874 u33 33),(R u60 (R Z3092 u59 59) 60),Z657⟩,⟨Z1023,Z2045,Z3614,Z1023⟩⟩,⟨⟨Z173,(R u57 Z1254 57),Z2343,(R (R Z3964 u27 27) u91 91)⟩,⟨(R u1 Z420 1),Z1535,Z2756,(R u1 Z420 1)⟩,⟨Z761,(R u34 Z1906 34),(R u63 (R u60 Z3265 60) 63),Z761⟩,⟨(R Z1070 u81 81),(R u107 Z2091 107),Z3686,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),(R Z2381 u78 78),Z4033⟩,⟨Z512,(R u98 Z1735 98),Z2799,Z512⟩,⟨(R u14 Z791 14),Z1955,Z3327,(R u14 Z791 14)⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3813,(R u82 Z1121 82)⟩⟩,⟨⟨Z318,Z1453,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4104⟩,⟨Z615,(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128),Z615⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2013,Z3496,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 Z2243 60),Z3868,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1217,(R (R Z2325 u111 111) u125 125),Z3909⟩,⟨Z349,Z1504,Z2710,Z349⟩,⟨Z663,Z1881,Z3177,Z663⟩,⟨Z1038,Z2052,Z3619,Z1038⟩⟩,⟨⟨Z187,Z1288,(R u14 Z2349 14),Z3971⟩,⟨(R u65 Z434 65),(R Z1552 u78 78),Z2767,(R u65 Z434 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1917 34),(R u63 (R u60 Z3269 60) 63),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2117,Z3738,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R u63 Z2396 63),(R (R Z4040 u27 27) u91 91)⟩,⟨(R u107 Z542 107),Z1746,(R Z2805 u114 114),(R u107 Z542 107)⟩,⟨Z797,(R Z1982 u55 55),Z3339,Z797⟩,⟨Z1135,(R u107 Z2205 107),Z3826,Z1135⟩⟩,⟨⟨Z329,(R (R Z1470 u31 31) u61 61),(R u51 Z2604 51),Z4113⟩,⟨(R u14 Z620 14),(R u98 Z1829 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u14 Z620 14)⟩,⟨(R u18 Z981 18),Z2019,Z3524,(R u18 Z981 18)⟩,⟨Z1187,(R u107 Z2256 107),Z3879,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,Z2330,Z3919⟩,⟨(R Z400 u80 80),Z1513,(R (R Z2726 u55 55) u61 61),(R Z400 u80 80)⟩,⟨(R Z667 u78 78),Z1894,(R Z3201 u61 61),(R Z667 u78 78)⟩,⟨(R Z1048 u17 17),Z2056,Z3637,(R Z1048 u17 17)⟩⟩,⟨⟨Z194,(R u18 Z1306 18),Z2361,Z3980⟩,⟨(R u65 Z447 65),(R Z1630 u31 31),(R Z2779 u50 50),(R u65 Z447 65)⟩,⟨(R u14 Z780 14),(R u98 Z1936 98),(R u63 Z3273 63),(R u14 Z780 14)⟩,⟨(R u18 Z1094 18),(R u34 Z2132 34),Z3759,(R u18 Z1094 18)⟩⟩,⟨⟨Z300,(R u60 Z1412 60),Z2450,(R (R Z4049 u27 27) u91 91)⟩,⟨(R u107 Z551 107),Z1779,(R Z2881 u55 55),(R u107 Z551 107)⟩,⟨(R u82 Z910 82),Z1988,Z3456,(R u82 Z910 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u107 Z2218 107) u111 111),Z3830,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,Z1479,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4132⟩,⟨Z630,(R u98 Z1839 98),(R u60 (R u57 Z2966 57) 60),Z630⟩,⟨(R u82 Z998 82),Z2028,Z3543,(R u82 Z998 82)⟩,⟨Z1196,(R Z2275 u124 124),Z3883,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1231,Z2337,Z3930⟩,⟨(R Z404 u80 80),Z1527,(R (R Z2750 u119 119) u125 125),(R Z404 u80 80)⟩,⟨Z724,(R Z1901 u97 97),(R (R Z3226 u125 125) u128 128),Z724⟩,⟨Z1063,(R u57 Z2070 57),Z3661,Z1063⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),(R Z2377 u78 78),Z4024⟩,⟨Z455,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2787,Z455⟩,⟨Z787,(R u98 Z1943 98),Z3319,Z787⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3789,(R u82 Z1113 82)⟩⟩,⟨⟨Z310,Z1437,Z2460,Z4070⟩,⟨Z601,Z1799,Z2901,Z601⟩,⟨(R u51 Z936 51),(R (R Z2008 u111 111) u119 119),Z3488,(R u51 Z936 51)⟩,⟨Z1161,(R u60 Z2239 60),Z3858,Z1161⟩⟩,⟨⟨Z340,(R (R Z1495 u95 95) u125 125),(R u60 (R u51 Z2655 51) 60),Z4158⟩,⟨Z634,Z1866,(R (R (R Z3013 u114 114) u121 121) u124 124),Z634⟩,⟨(R u82 Z1009 82),Z2041,Z3591,(R u82 Z1009 82)⟩,⟨Z1202,(R Z2299 u61 61),Z3895,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
