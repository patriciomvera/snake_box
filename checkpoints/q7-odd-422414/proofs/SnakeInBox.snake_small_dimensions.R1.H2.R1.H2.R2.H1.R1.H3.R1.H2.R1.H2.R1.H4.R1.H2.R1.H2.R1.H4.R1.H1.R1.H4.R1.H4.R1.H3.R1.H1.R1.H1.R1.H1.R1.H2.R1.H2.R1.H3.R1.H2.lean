import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2576098 : Store4 := (node (node (node (node (node (lf 1138823) (lf 14564270279) (lf 737326) (lf 1138823)) (node (lf 7969822186296669536392) (lf 4501428942933745877018) (lf 16643981402) (lf 7969822186296669536392)) (node (lf 15906349229) (lf 139104933028083) (lf 15906349229) (lf 15906349229)) (node (lf 136901614280857) (lf 3162411) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 7305658333200028598407) (lf 62128917192783) (lf 12214648886) (lf 7305658333200028598407)) (node (lf 1581213) (lf 6376087639) (lf 16643981414) (lf 1581213)) (node (lf 97318323159184) (lf 7986896951) (lf 97318323159184) (lf 97318323159184)) (node (lf 35738221912093) (lf 9664413712) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 12013707411) (lf 14564368533) (lf 1597518) (lf 12013707411)) (node (lf 1417385) (lf 531481937547378758) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 8389615707) (lf 16443187381) (lf 16443187381)) (node (lf 4362592303) (lf 136349643374616) (lf 4362592303) (lf 4362592303))) (node (node (lf 10268893319) (lf 53332287348761) (lf 16643981390) (lf 10268893319)) (node (lf 12416589993) (lf 576522881959002192) (lf 12416589993) (lf 12416589993)) (node (lf 1515577) (lf 1007679) (lf 1515577) (lf 1515577)) (node (lf 1646787) (lf 1335374) (lf 1646787) (lf 1646787)))) (node (node (node (lf 1204363) (lf 14564270217) (lf 835630) (lf 1204363)) (node (lf 1269907) (lf 53332555816989) (lf 917600) (lf 1269907)) (node (lf 279249568330498062) (lf 139104933028053) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 9150449853405299277976) (lf 3318163) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 9597722763) (lf 1728595) (lf 138550679928886) (lf 9597722763)) (node (lf 12953297049) (lf 576514084926357592) (lf 16912449648) (lf 12953297049)) (node (lf 133602945179827) (lf 2039929) (lf 133602945179827) (lf 133602945179827)) (node (lf 12953559197) (lf 138548129792016) (lf 12953559197) (lf 12953559197))) (node (node (lf 12013756563) (lf 4353854988144777773126) (lf 1876163) (lf 12013756563)) (node (lf 1876141) (lf 136904835670185) (lf 1876141) (lf 1876141)) (node (lf 1499191) (lf 4722929499901061333084) (lf 1499191) (lf 1499191)) (node (lf 576496490592567352) (lf 105563585773596) (lf 576496490592567352) (lf 576496490592567352))) (node (node (lf 118209782161559) (lf 66526963769369) (lf 15369683030) (lf 118209782161559)) (node (lf 15637749897) (lf 1990771) (lf 15637749897) (lf 15637749897)) (node (lf 66524816023607) (lf 8658067569) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745097) (lf 1335398) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1597587) (lf 1679437) (lf 16912449582) (lf 1597587)) (node (lf 12684861589) (lf 139103053652125) (lf 1876070) (lf 12684861589)) (node (lf 35737416622125) (lf 9298262528114529304756) (lf 35737416622125) (lf 35737416622125)) (node (lf 12013887643) (lf 3187075) (lf 12013887643) (lf 12013887643))) (node (node (lf 918828892453707914) (lf 963886882651390098) (lf 12885639232) (lf 918828892453707914)) (node (lf 1368227) (lf 1859683) (lf 1368227) (lf 1368227)) (node (lf 133602945163411) (lf 136905641107641) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980091053) (lf 105563317338136) (lf 16980091053) (lf 16980091053))) (node (node (lf 954848893111279762) (lf 119311441748167) (lf 16241942642) (lf 954848893111279762)) (node (lf 56628540203047) (lf 15906660523) (lf 56628540203047) (lf 56628540203047)) (node (lf 101717107957927) (lf 139104597409980) (lf 101717107957927) (lf 101717107957927)) (node (lf 12953526449) (lf 10469900316) (lf 12953526449) (lf 12953526449))) (node (node (lf 12282159239) (lf 119311441666201) (lf 136353804124246) (lf 12282159239)) (node (lf 1417387) (lf 134706483585203) (lf 1417387) (lf 1417387)) (node (lf 101717107974297) (lf 8658034785) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876181) (lf 16644333688) (lf 1876181) (lf 1876181)))) (node (node (node (lf 13355835527) (lf 15906611405) (lf 117659958689846) (lf 13355835527)) (node (lf 1269903) (lf 138553297830044) (lf 16644874360) (lf 1269903)) (node (lf 62125695688721) (lf 8121147479) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366039781530) (lf 100065222246416) (lf 103366039781530) (lf 103366039781530))) (node (node (lf 9731956871) (lf 16443416787) (lf 12885819456) (lf 9731956871)) (node (lf 10773348927599370633250) (lf 1876195) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685058227) (lf 136905573990584) (lf 12685058227) (lf 12685058227)) (node (lf 139101174472861) (lf 10201284632) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 47832447000599) (lf 118761685827734) (lf 786510) (lf 47832447000599)) (node (lf 11879653543) (lf 13429788191944442740780) (lf 11879653543) (lf 11879653543)) (node (lf 101167352135846) (lf 1056891) (lf 101167352135846) (lf 101167352135846)) (node (lf 1663171) (lf 1335342) (lf 1663171) (lf 1663171))) (node (node (lf 12416393367) (lf 977398781112287384) (lf 1876058) (lf 12416393367)) (node (lf 12684992683) (lf 134156727763122) (lf 12684992683) (lf 12684992683)) (node (lf 101717107875993) (lf 8657838145) (lf 101717107875993) (lf 101717107875993)) (node (lf 118210990497927) (lf 548910) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1204359) (lf 15638012103) (lf 786478) (lf 1204359)) (node (lf 1269787) (lf 1810525) (lf 16912449626) (lf 1269787)) (node (lf 15906218125) (lf 136905641320629) (lf 15906218125) (lf 15906218125)) (node (lf 136902151184553) (lf 3227973) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 110512261177481) (lf 53331750412305) (lf 12214730806) (lf 110512261177481)) (node (lf 1253521) (lf 6376087631) (lf 16912449638) (lf 1253521)) (node (lf 1466419) (lf 7986798679) (lf 1466419) (lf 1466419)) (node (lf 68723839311901) (lf 9664462864) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403111059) (lf 16443482325) (lf 14362894422) (lf 10403111059)) (node (lf 1482921) (lf 531481937547149350) (lf 1482921) (lf 1482921)) (node (lf 12685058197) (lf 8255332443) (lf 12685058197) (lf 12685058197)) (node (lf 4228309039) (lf 138548666662936) (lf 4228309039) (lf 4228309039))) (node (node (lf 12282175639) (lf 66526426882073) (lf 16912449614) (lf 12282175639)) (node (lf 15637815465) (lf 576522881959002160) (lf 15637815465) (lf 15637815465)) (node (lf 35737953558581) (lf 974911) (lf 35737953558581) (lf 35737953558581)) (node (lf 1679555) (lf 14362632278) (lf 1679555) (lf 1679555)))) (node (node (node (lf 1335435) (lf 1663051) (lf 917550) (lf 1335435)) (node (lf 1269899) (lf 68725718605853) (lf 16241279072) (lf 1269899)) (node (lf 279249568330465294) (lf 139104933028021) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 12685041835) (lf 3309923) (lf 12685041835) (lf 12685041835))) (node (node (lf 13624254603) (lf 63228026216531) (lf 13087801408) (lf 13624254603)) (node (lf 105563586494608) (lf 576514084926357584) (lf 136355683172466) (lf 105563586494608)) (node (lf 16308936883) (lf 4722911483303528562776) (lf 16308936883) (lf 16308936883)) (node (lf 16980123837) (lf 10939990040) (lf 16980123837) (lf 16980123837))) (node (node (lf 14161240211) (lf 4353854988144777773078) (lf 1597542) (lf 14161240211)) (node (lf 1876149) (lf 128108407095464) (lf 1876149) (lf 1876149)) (node (lf 4353710855362368127014) (lf 4722929499901061201980) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 576496490592567344) (lf 117658213859356) (lf 576496490592567344) (lf 576496490592567344))) (node (node (lf 12282159251) (lf 136903762043093) (lf 14362132566) (lf 12282159251)) (node (lf 1400875) (lf 4501537042520552914994) (lf 1400875) (lf 1400875)) (node (lf 66524279136281) (lf 8658067553) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876169) (lf 917539) (lf 1876169) (lf 1876169)))) (node (node (node (lf 873787397950750854) (lf 7315628109) (lf 105565330604086) (lf 873787397950750854)) (node (lf 14832607389) (lf 138553297895628) (lf 917605) (lf 14832607389)) (node (lf 35737416622121) (lf 9298276040562678857908) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617924778) (lf 83572547584016) (lf 12617924778) (lf 12617924778))) (node (node (lf 1171471) (lf 1089987672217763986) (lf 12885688384) (lf 1171471)) (node (lf 1400995) (lf 13060808269526108487714) (lf 1400995) (lf 1400995)) (node (lf 16308920467) (lf 136904835801273) (lf 16308920467) (lf 16308920467)) (node (lf 16980091037) (lf 13087473688) (lf 16980091037) (lf 16980091037))) (node (node (lf 954862087519248530) (lf 119311441748119) (lf 16644595832) (lf 954862087519248530)) (node (lf 100616656707719) (lf 1859755) (lf 100616656707719) (lf 100616656707719)) (node (lf 101717107957911) (lf 139104597278908) (lf 101717107957911) (lf 101717107957911)) (node (lf 106115490054320) (lf 133051376877596) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 14429642887) (lf 136903762043033) (lf 138552827412566) (lf 14429642887)) (node (lf 1400971) (lf 133605898215603) (lf 1400971) (lf 1400971)) (node (lf 136901614297269) (lf 8658034753) (lf 136901614297269) (lf 136901614297269)) (node (lf 1026937276964864194) (lf 16912769148) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 11208417415) (lf 14832738445) (lf 12214550582) (lf 11208417415)) (node (lf 10335993998) (lf 6510338139) (lf 16913309820) (lf 10335993998)) (node (lf 62126769446929) (lf 8121147447) (lf 62126769446929) (lf 62126769446929)) (node (lf 11946770586) (lf 105562780467216) (lf 11946770586) (lf 11946770586))) (node (node (lf 79174434898054) (lf 14295916693) (lf 133053792796736) (lf 79174434898054)) (node (lf 1384611) (lf 1908965) (lf 1384611) (lf 1384611)) (node (lf 12148170901) (lf 136904768684216) (lf 12148170901) (lf 12148170901)) (node (lf 139100905906333) (lf 10201333784) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 10268893331) (lf 118211594469526) (lf 835662) (lf 10268893331)) (node (lf 12416524455) (lf 16980484301) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135830) (lf 1056887) (lf 101167352135830) (lf 101167352135830)) (node (lf 1728707) (lf 12215148598) (lf 1728707) (lf 1728707))) (node (node (lf 14563877013) (lf 1117012018828214424) (lf 835674) (lf 14563877013)) (node (lf 15906218155) (lf 133605831098546) (lf 15906218155) (lf 15906218155)) (node (lf 136901614297257) (lf 3350935) (lf 136901614297257) (lf 136901614297257)) (node (lf 109964519030918) (lf 1597486) (lf 109964519030918) (lf 109964519030918))))) (node (node (node (node (lf 1335431) (lf 14564335817) (lf 827438) (lf 1335431)) (node (lf 1286299) (lf 53332555817045) (lf 1876064) (lf 1286299)) (node (lf 8707709976289488486540) (lf 139104664576213) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7084382990303170461848) (lf 3293509) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 900812294652559497) (lf 62127843434513) (lf 133053121708086) (lf 900812294652559497)) (node (lf 1581209) (lf 6376054863) (lf 16241279088) (lf 1581209)) (node (lf 12282405043) (lf 7986798647) (lf 12282405043) (lf 12282405043)) (node (lf 12953559221) (lf 9664593936) (lf 12953559221) (lf 12953559221))) (node (node (lf 12013723795) (lf 14832803989) (lf 1597530) (lf 12013723795)) (node (lf 1876137) (lf 1908841) (lf 1876137) (lf 1876137)) (node (lf 16443220149) (lf 2072701) (lf 16443220149) (lf 16443220149)) (node (lf 1581121) (lf 10469359644) (lf 1581121) (lf 1581121))) (node (node (lf 14429659287) (lf 66526963769429) (lf 14362034262) (lf 14429659287)) (node (lf 12416524425) (lf 576522881958805552) (lf 12416524425) (lf 12416524425)) (node (lf 35737953558569) (lf 778303) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745091) (lf 1335386) (lf 1745091) (lf 1745091)))) (node (node (node (lf 1597579) (lf 13758980235) (lf 16241279022) (lf 1597579)) (node (lf 14832345243) (lf 68725987057693) (lf 16643981408) (lf 14832345243)) (node (lf 279249018239107086) (lf 9298276040563618513076) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 12685041819) (lf 3244397) (lf 12685041819) (lf 12685041819))) (node (node (lf 11476787339) (lf 133605092925651) (lf 12885540928) (lf 11476787339)) (node (lf 352291) (lf 576514084926324816) (lf 138554706460786) (lf 352291)) (node (lf 12282388627) (lf 4722911483303528431672) (lf 12282388627) (lf 12282388627)) (node (lf 12685058205) (lf 10200924184) (lf 12685058205) (lf 12685058205))) (node (node (lf 14161436819) (lf 4353854988144777674774) (lf 917571) (lf 14161436819)) (node (lf 1026919682631073954) (lf 1941731) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 4353710855362368028694) (lf 139104664527037) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 576496490592534576) (lf 10469720092) (lf 576496490592534576) (lf 576496490592534576))) (node (node (lf 14429642899) (lf 119311441764505) (lf 14362214486) (lf 14429642899)) (node (lf 1342096881098178570) (lf 134706483716307) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 66524816023577) (lf 8658067521) (lf 66524816023577) (lf 66524816023577)) (node (lf 1745101) (lf 1335408) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 14832738507) (lf 13087719478) (lf 10134610055)) (node (lf 8117414155484147122316) (lf 121510263619740) (lf 1876080) (lf 8117414155484147122316)) (node (lf 35737416622097) (lf 8121147507) (lf 35737416622097) (lf 35737416622097)) (node (lf 12617924762) (lf 85771570872336) (lf 12617924762) (lf 12617924762))) (node (node (lf 43433863553039) (lf 14564368595) (lf 15369502784) (lf 43433863553039)) (node (lf 1466531) (lf 1089996469384528034) (lf 1466531) (lf 1466531)) (node (lf 8929043885775664726162) (lf 136905574121688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139101174472885) (lf 10201186328) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 954862087519273109) (lf 118761685926086) (lf 16913031292) (lf 954862087519273109)) (node (lf 100066833784994) (lf 129757540335786) (lf 100066833784994) (lf 100066833784994)) (node (lf 100617327796375) (lf 139104060407996) (lf 100617327796375) (lf 100617327796375)) (node (lf 811075) (lf 136349911810076) (lf 811075) (lf 811075))) (node (node (lf 14429905047) (lf 136903762026649) (lf 786522) (lf 14429905047)) (node (lf 7315267629) (lf 134156727894226) (lf 7315267629) (lf 7315267629)) (node (lf 106115288719529) (lf 8657969249) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630279) (lf 12214255662) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355901063) (lf 423382350740111374) (lf 12214599734) (lf 13355901063)) (node (lf 1286297) (lf 6510338135) (lf 917606) (lf 1286297)) (node (lf 106114751766673) (lf 7986896999) (lf 106114751766673) (lf 106114751766673)) (node (lf 1548349) (lf 9664315408) (lf 1548349) (lf 1548349))) (node (node (lf 7674638247921714299016) (lf 14832836821) (lf 136352327729216) (lf 7674638247921714299016)) (node (lf 1417379) (lf 1941733) (lf 1417379) (lf 1417379)) (node (lf 16443154611) (lf 1121530463204868280) (lf 16443154611) (lf 16443154611)) (node (lf 9298023808193998979228) (lf 10201464856) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 100615582834835) (lf 1777753) (lf 917582) (lf 100615582834835)) (node (lf 11342766217) (lf 16980484269) (lf 11342766217) (lf 11342766217)) (node (lf 101167352037526) (lf 1056831) (lf 101167352037526) (lf 101167352037526)) (node (lf 1859779) (lf 12886237248) (lf 1859779) (lf 1859779))) (node (node (lf 14564139161) (lf 67626206978131) (lf 917594) (lf 14564139161)) (node (lf 12685025453) (lf 2007157) (lf 12685025453) (lf 12685025453)) (node (lf 136901614297241) (lf 3178789) (lf 136901614297241) (lf 136901614297241)) (node (lf 1646665) (lf 639022) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1597575) (lf 15638143177) (lf 1876014) (lf 1597575)) (node (lf 10537361547) (lf 68725987057755) (lf 835680) (lf 10537361547)) (node (lf 279249568330498086) (lf 139104664576181) (lf 279249568330498086) (lf 279249568330498086)) (node (lf 9150418326558640242840) (lf 3342661) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 2885804043) (lf 62128917192721) (lf 136351656640566) (lf 2885804043)) (node (lf 1581201) (lf 4722803383716721393744) (lf 16643981424) (lf 1581201)) (node (lf 100617462112403) (lf 7986667575) (lf 100617462112403) (lf 100617462112403)) (node (lf 12953559213) (lf 136349106503696) (lf 12953559213) (lf 12953559213))) (node (node (lf 14161207443) (lf 1761367) (lf 1597536) (lf 14161207443)) (node (lf 1482925) (lf 66528037642343) (lf 1482925) (lf 1482925)) (node (lf 9002857885867424759956) (lf 68727731888189) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 4722659250934311747632) (lf 100066027552796) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 118207768879239) (lf 66526963769417) (lf 14362083414) (lf 118207768879239)) (node (lf 15637881001) (lf 576522881690370096) (lf 15637881001) (lf 15637881001)) (node (lf 35737953558553) (lf 576527830432333886) (lf 35737953558553) (lf 35737953558553)) (node (lf 1679561) (lf 1335392) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1335443) (lf 112163810721930) (lf 16643981358) (lf 1335443)) (node (lf 121508719730843) (lf 139103053717661) (lf 16912449632) (lf 121508719730843)) (node (lf 1450033) (lf 9150688575524852891828) (lf 1450033) (lf 1450033)) (node (lf 12684976283) (lf 3252619) (lf 12684976283) (lf 12684976283))) (node (node (lf 13624369291) (lf 133605092909203) (lf 117660629778496) (lf 13624369291)) (node (lf 811043) (lf 576514084792107088) (lf 138555109113976) (lf 811043)) (node (lf 16308953267) (lf 4722911483302723125304) (lf 16308953267) (lf 16308953267)) (node (lf 16980091061) (lf 100065759117336) (lf 16980091061) (lf 16980091061))) (node (node (lf 7748434236364146507923) (lf 4353854987594686316566) (lf 1597552) (lf 7748434236364146507923)) (node (lf 1368103) (lf 1941675) (lf 1368103) (lf 1368103)) (node (lf 4353710854812276670486) (lf 139104597410012) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 12953559225) (lf 10469769244) (lf 12953559225) (lf 12953559225))) (node (node (lf 118209782145171) (lf 136903762043081) (lf 133055269191766) (lf 118209782145171)) (node (lf 11611234443) (lf 134706483716275) (lf 11611234443) (lf 11611234443)) (node (lf 106115288719541) (lf 8658034801) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876173) (lf 16241680498) (lf 1876173) (lf 1876173)))) (node (node (node (lf 11208351879) (lf 14832771277) (lf 12214452278) (lf 11208351879)) (node (lf 1269911) (lf 138553297895580) (lf 16242221170) (lf 1269911)) (node (lf 62126769446959) (lf 8121147495) (lf 62126769446959) (lf 62126769446959)) (node (lf 12617859226) (lf 9664053264) (lf 12617859226) (lf 12617859226))) (node (node (lf 9731956875) (lf 14832804051) (lf 12885737536) (lf 9731956875)) (node (lf 1859747) (lf 827491) (lf 1859747) (lf 1859747)) (node (lf 12416622771) (lf 136905574121656) (lf 12416622771) (lf 12416622771)) (node (lf 139101174472877) (lf 117657945423896) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1237015) (lf 118761685926038) (lf 737358) (lf 1237015)) (node (lf 92370185240710) (lf 1941613) (lf 92370185240710) (lf 92370185240710)) (node (lf 828762948696850582) (lf 1139544861982818492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1630403) (lf 138548935098396) (lf 1630403) (lf 1630403))) (node (node (lf 118209782145159) (lf 136903761928345) (lf 827482) (lf 118209782145159)) (node (lf 11879686315) (lf 134156727894194) (lf 11879686315) (lf 11879686315)) (node (lf 136902151184567) (lf 8657969217) (lf 136902151184567) (lf 136902151184567)) (node (lf 56630687948871) (lf 12885426222) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 13356032135) (lf 53331750412361) (lf 15369420854) (lf 13356032135)) (node (lf 1286289) (lf 6510338127) (lf 16241279078) (lf 1286289)) (node (lf 105564995944616) (lf 7986896983) (lf 105564995944616) (lf 105564995944616)) (node (lf 35738221977629) (lf 117657408552976) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 10403094675) (lf 16443449557) (lf 138551351017536) (lf 10403094675)) (node (lf 1482915) (lf 2007269) (lf 1482915) (lf 1482915)) (node (lf 12685090997) (lf 8389615731) (lf 12685090997) (lf 12685090997)) (node (lf 4362592311) (lf 133051108442136) (lf 4362592311) (lf 4362592311))) (node (node (lf 118207768879251) (lf 66526963769431) (lf 16241279054) (lf 118207768879251)) (node (lf 15637749927) (lf 15906480301) (lf 15637749927) (lf 15637749927)) (node (lf 100617260679318) (lf 1007735) (lf 100617260679318) (lf 100617260679318)) (node (lf 11953940565911115726914) (lf 1597603) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 119309428007049) (lf 4501428942933745877066) (lf 16241279066) (lf 119309428007049)) (node (lf 15906250925) (lf 68727597867123) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184565) (lf 3326245) (lf 136902151184565) (lf 136902151184565)) (node (lf 14027399367) (lf 14362001454) (lf 14027399367) (lf 14027399367))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c61d181190805 0x12ce08c811b07ed 0x12cc1cb81170735 0xb0618b82c08967) (w 0x123225ac1150399 0xef225bc487058e 0x12e6253848904d2 0xcaa138c27103e5)) (q (w 0xfd225dc2c7062e 0x56a25ec1c1037e 0xc5c1b344bf81b6 0x6fc0b4814a8983) (w 0xe0c1c7838c8987 0x41a16cc1df05b2 0x45c0e6438381a2 0x11f414483d0871b))) (q (q (w 0x131611382ac871f 0x11aa263c06704b1 0x11c2264c3170632 0x132626484a10646) (w 0x132e18b831b0841 0x132c21383250941 0x2d409980128997 0x133e03a809a899b)) (q (w 0x962268c1410625 0xcba0ffc1ff040a 0x3ec1a844d3858e 0x9cc19d44d581f2) (w 0x6cc0d4843e89af 0x110c1f1801289b3 0xdb61b6848e87c7 0xf9622283e50025)))) (q (q (q (w 0x110e1f984550025 0xf7621583dd0025 0xf9e1f384470025 0xdfc0ef837b070d) (w 0x9b6136827086f7 0x9c615e82bf069d 0xdfe21783270825 0xe1e20a83db0025)) (q (w 0x107421981690919 0x136e0be815a87b7 0x137615e82bf06a1 0xfce24d83f30199) (w 0xbda26fc3010671 0x138e15c84e1857e 0x57a272c02d0335 0xf92273c0b1016a))) (q (q (w 0x96a274c08b0112 0xfda275c1d703b6 0xc7c21d44ed8386 0xc0417b44ef885e) (w 0xdbc1ba848c89e3 0x10cc1b8843c89e7 0xde41b9848c89eb 0x68c20844f589ea)) (q (w 0xfec00944f7878a 0x139c00943d987b2 0xf8400944e789d6 0x4ec02943e18882) (w 0x35e05880d680a7 0x4ee191831d08dd 0x13cc2448371094d 0xaec15f83368883))))) (q (q (q (q (w 0x174096815a89e7 0xffc12f840e89f3 0x123c145847489f7 0x31c0c343cf879e) (w 0x36c06a44fd8182 0x106c068847a89ff 0x140e08c82e48a03 0x141609b813f0329)) (q (w 0x141e22c82a308e9 0x142627480390741 0x422285c10f0215 0x5ac0a6450d822a) (w 0x59c0b483c0829b 0x35605880d48a1f 0x141c14d829f08ad 0x2dc15c82b48a0f))) (q (q (w 0x14460b481cc856b 0x4220a5c0d10295 0x8fc18745138066 0x145e068810a8a2b) (w 0x72a157c227055d 0x90c1aa4519833a 0x14760d583528a37 0x147e20581150749)) (q (w 0x12cc28f4521822e 0x148e0b5843c8a3f 0x96a25fc4bf01ad 0x7ca292c01b003e) (w 0x7c12c4527847a 0xb8e16382e28a53 0xcd419c80e70595 0x14b606d80d68a57)))) (q (q (q (w 0x4a297c4bf02bd 0x4a1d5c3b30756 0x4bc0af40bb8176 0x14c608c810a8767) (w 0x65a299c12f0335 0xdec05c4535834e 0x14de11f834e86f7 0x14e61ff82a10801)) (q (w 0x8e062802303e5 0x14ee1fe829f0805 0x14f61b58379087d 0xa5e14b81ed0531) (w 0x72214cc26d098d 0xcd2263c36106b2 0xce229fc2c904de 0xf2073c33501ce))) (q (q (w 0xbea10bc2170436 0x49c0ad421b825e 0x150618a8366824f 0xc3a2a1c22b0501) (w 0x7222a2c13d05e2 0xddc1b3454786e6 0xbf41954549897a 0x4f40a281928657)) (q (w 0xb1c134832e8a97 0x153e0b6832e8a9b 0xb822a8c12f05ed 0xa2415445538442) (w 0x155e1a084108aab 0xaa22acc0f30a65 0xa1c154455b84d2 0x157e11182ac8abb)))))) (q (q (q (q (q (w 0x35a2b0c2830551 0xa1c1a4456381b2 0x159e14682a88acb 0xa2420881b30789) (w 0x15942084569850e 0xc142ab82fd060a 0x102c16382c08aaf 0xa1c15345658812)) (q (w 0x15b616385528ad7 0xd9a2b7c2cd05e9 0x155c2b745718682 0x3cc266455785ae) (w 0x10042ab84028adf 0x95400e82568aaf 0x15d61ba84028ae7 0x155e2ab85778816))) (q (q (w 0x15e62b981fb04a9 0xbd41a4c2fd0691 0xb5c166841106d2 0x104414383410816) (w 0xfec2ab81f305b6 0x8841724557880e 0x14ac12e82a685cb 0x155c201457b880e)) (q (w 0x56c00d80d68aaf 0x155c200457d82b2 0xdd4178857a8aaf 0xdd41a4457b8816) (w 0xb342bd82f68693 0xb5c1fe82210692 0xd04143840b0aae 0xd2614d82db0822)))) (q (q (q (w 0x7cc11a82390a55 0x155c1fd84070692 0x154e1ba85528693 0xd2420782c707fa) (w 0x100c20482d70816 0x155e0fb82488693 0xaa21a4c3490801 0x884153457b89f6)) (q (w 0xa022c0c3fd0aff 0xa6c2b545838106 0x161614182a68ad7 0x15ac2088301069e) (w 0x15e412e829b0692 0x102c1fe822107f6 0x161e180834e8ad7 0x15ac20045618ac2))) (q (q (w 0xcc40ad456b8806 0x88414e82a68b13 0x98405283ac8b17 0xff42a483f70b16) (w 0xa7420483230816 0x10041a0828707fe 0x102c2ba856b0806 0x14e42c084028a93)) (q (w 0x161c295828304ba 0x101c2a484110602 0xd2420585750ad6 0x152606f82ca8a73) (w 0x18c0ae85818676 0x97413083ad02fa 0x15d420383fd0b16 0x100414383ff0816))))) (q (q (q (q (w 0x14e420585750ad6 0x162c1fe45398806 0x14ac141825d0806 0x14e420883010b0e) (w 0x15d42b583ff080e 0x57229cc3490816 0xe140ef456b8a92 0x8841b782a683bf)) (q (w 0x15d61438400870b 0x7dc1604385870a 0xac419582f48583 0x1024163831706de) (w 0x19412d432b8816 0x9ec195856503ea 0x103c1fd857904ba 0x5b40e4458b8a72))) (q (q (w 0x7dc19585648b1b 0x103c20484fb07fa 0x14e42c5840307fe 0x3d607a82d88657) (w 0xa9a16cc58506a9 0xeb216cc2d90ad2 0x974134825700be 0x13ec25d840a8b0b)) (q (w 0x103c20483fb0af2 0xcac11f82fd0a72 0xe1420544bb8806 0x14e4207840307fa) (w 0x8f41a7841104ba 0xcae1a484bb0656 0x102c1ff82c70581 0x10241fd83fd0af2)))) (q (q (q (w 0xbd41588539081e 0xac629d832b0976 0x12f2160c12f0979 0x7d42b2432b80ea) (w 0xac41b88402870b 0x26a158c539081e 0x7d410e44bb8076 0x14ee0b381cc8a73)) (q (w 0x14a15ac1dd0569 0x76c11840418082 0x8c615f830e80a7 0x4d2187c2bf0621) (w 0x76c1194135816a 0x83e0ec820e8467 0xc320fdc1d703f5 0xafc268430d857e))) (q (q (w 0xc4e15f83128623 0x147a165c2bb0595 0x2c427f44d1838a 0x145615f851489ff) (w 0x3b228fc2bf0a89 0x2bc15940ed815a 0xace1ba84c4815f 0xaa214ec29d0499)) (q (w 0xa7c15644c586f2 0x157614d855c8a8b 0xb822b6c3750ad9 0xa6c140458b86ea) (w 0x15361b8854c8b1f 0x2e2157c375055d 0xe441c040b986fa 0x77e1c481de86fb))))))) (q (q (q (q (q (q (w 0x4a058c0b10025 0x2dc00940bf817e 0x2ce0598012816f 0x4a05ac0b50025) (w 0xfa400940bd817a 0xe261f780128703 0x4a1c8c3ed0025 0x14066401387e2)) (q (w 0x2e00580cc800b 0x332007c00f0199 0x75405740cd87be 0x8e428f40af856e) (w 0x2de0ee80b683ab 0xe02066c4490199 0x11441c442b78896 0xe2622783908703))) (q (q (w 0x130a009c4530025 0xdac2ae43918636 0xfa618b854c87bf 0x2d21f6c01702bd) (w 0x158a1f7c00b000a 0xfc60ad815900e2 0x112617b823905f5 0x2da228c0850329)) (q (w 0x14a261c07100d6 0x134029451f808e 0x3c00283d88a9b 0x8a417c455d8016) (w 0x4c4035815a8ac7 0x16460d583548263 0x101c0bf81830ab9 0x16561a183668b27)))) (q (q (q (w 0x15022cbc2d705c1 0x5b426945418686 0x155e115855689a7 0x15722ccc01904b5) (w 0x15fc205455d880e 0x95c03283ac8aff 0x167603282568b37 0x167e147829103e5)) (q (w 0x102229bc23d0a6d 0x11c11945a1862e 0xa022d1c25904aa 0x9622d2c0830452) (w 0x5c40ad45a780ca 0x103c2d083668b53 0xc1411682f48b43 0x16b603482588b57))) (q (q (w 0xab22d7c2210559 0x84c07a45b189f6 0x3d616382e105ce 0x65a020c0410101) (w 0x9f415340818356 0x88420481f70492 0x84e200835f0816 0x1682124c35f0491)) (q (w 0x84e27d83ff0426 0x66a13ec1390269 0xa1407a42e1899a 0x9a42cd40f5854e) (w 0x102c11080f504ba 0x101415881fd0812 0xa16206840107f2 0x8841a082d90821))))) (q (q (q (q (w 0x1941c2825885b3 0x77c1d6838b015e 0x974133826504d2 0xd240f9821105b2) (w 0xfe4202840707f6 0x84c142840b045a 0xd0c2068341081e 0x169a16cc5a10802)) (q (w 0xe1613483ad04ba 0xbc416a802f0335 0xb5c1a780f305da 0xe140fc856d07b2) (w 0xb640fe840901ea 0xa14117840b0442 0x84c20783f9080a 0xd042088343081a))) (q (q (w 0xa9a07ac5a10802 0x7f6141840f070a 0x21e0798087032d 0x77c1c580af0ac9) (w 0x7cc13382650422 0xfec158822d0afe 0x103c1fc8405080e 0x21a057c343081a)) (q (w 0x8bc2c241df8366 0xa542bf81df07b2 0x2bc0f381e903f2 0x102c11081fd03ea) (w 0x10341a08411081e 0x84c2d084010686 0x65a057c0f50506 0x77e0d380f581e2)))) (q (q (q (w 0x100a0fac12f02b1 0x88415540af815e 0x102418e836683fb 0xa160bb81d28427) (w 0x26c12c80330a71 0x9bc13581f285b3 0x9dc13a81f284d7 0xc2c0b9833684eb)) (q (w 0xb740d88354870b 0xc2c0d783528717 0x65c024813487f3 0xb3c1a684058326) (w 0x95c2d282d889f7 0x4b40af453980ea 0x15b60b983388acb 0x103420083430425))) (q (q (w 0x161602c83f48427 0x15aa2abc31d0aad 0xc941ff83f504a6 0xbda2b5c4090646) (w 0x9742bf45898b12 0x9522bfc401050e 0x15b22cdc2b10406 0x88429c456d8606)) (q (w 0xa1c2bf835f0816 0x102419283f50822 0x14e419183fe8a73 0x14e620184010812) (w 0xccc103856b0561 0x6c41a8456b880e 0x5ec16d855d0aff 0xffc1fa826b070a)))))) (q (q (q (q (q (w 0xcdc2048323064a 0xc0420383fb0ad6 0x8b40f38294870b 0xd440dd859b0a56) (w 0x15b42ae82dd0b0e 0xe140738335080e 0xc941ff83f50602 0x84c29c84090646)) (q (w 0x4bc0ca41bb815e 0xfd60dd8570870b 0x100229cc1bb06cd 0x4ac17c43f587ea) (w 0xfd4208456b8606 0x9ac16d856087eb 0x974201840707f6 0x158610983f5015e))) (q (q (w 0x9dc1d6812f0b09 0xa7411482b105f2 0x7dc29c825d0492 0xc040dd84030812) (w 0xffc10983f5015e 0x6cc14a41bb8ac2 0x926180858706a2 0x14ac0f381e90b2e)) (q (w 0xc0419a82c5080e 0x84c0dd84030442 0x2be20580af07ea 0x6ee17a854d05ed) (w 0x15f2109c1a703a5 0x38c1654277825e 0x7a4184852a8563 0x101e16e835087eb)))) (q (q (q (w 0xa5229cc2270555 0x854293454d83d2 0x8bc03782568a4f 0x15b611a82328ac3) (w 0xe5a057c0af07f9 0x8ac12545858566 0x165e26483668497 0x2ba2cdc30b0671)) (q (w 0xc1c1a940af8aee 0x2842b383c4860f 0x100c20880af06ba 0x8fc187456784ba) (w 0x14e629c83968aef 0x14e22d0c26107fd 0x102c057835d014e 0x100c20885750806))) (q (q (w 0x15d6039809a8a73 0xa2421481b3078d 0xa2426245a5850e 0x16ce07581088b4f) (w 0xeba2dac16d084d 0xaca2dbc42704d2 0x3cc0cd45b984d2 0x16f608b81ca8b77)) (q (w 0x107c007800b070d 0x1706144858e8b7f 0xbd22dfc0050b7d 0x65a2e1c23f046a) (w 0x8d402945c58366 0x172609c83528b8f 0x151228fc2350a3d 0x4ac0c945cb8446))))) (q (q (q (q (w 0x9742d282a88b9b 0x16fe20f85be8b4b 0x10722e7c1330329 0x104c05383990566) (w 0x64a2e8c4230382 0x105a2e9c1970092 0xc7c12545d58442 0xf6c13983ba8497)) (q (w 0x39401245d782ce 0x4f409a402580fe 0x12de25b82e680ff 0x96209cc1390379) (w 0x1cc1f3456d8ada 0x176e02280b48bb3 0x95c2eec20103f5 0x9a415745df84b6))) (q (q (w 0x175e2eb841c8bc3 0x14aa2f1c4b10a2d 0x86414a45e584a2 0x12622f3c35306a2) (w 0xdf405c45e989e6 0xdf608b853a8173 0xb0a2f5c10f020d 0x80c12c42c381a2)) (q (w 0x642ee45ed840e 0xd422eec25b04ae 0x65c0ca82cf03aa 0x17c608b81088bdf) (w 0x17ce038806b07c5 0x176a2fac0cf020d 0x17de0ae815900e2 0xf922fcc0d1090d)))) (q (q (q (w 0x532030c05b00c2 0x4540e5414d80b2 0x17f618085508bf7 0xd4410a818b05a9) (w 0x6ea1a7c2db069e 0xbd41a781db04d6 0x17fe2e1830105ee 0x170c2ff82bd0491)) (q (w 0xd3e18082f7069e 0xfbc2bfc2dd0afd 0x39c19a81370576 0x76c026834f0672) (w 0xd3e18082f705ea 0x116423183df08ad 0x180611282e68bff 0x147a301c4b30211))) (q (q (w 0xcc04d860580e6 0x108c24e80d1021a 0x26c01c80330c06 0x2ba301c2f50c0a) (w 0x180e30186058a0e 0x13b625e84ed0825 0x15bc0c581d30c06 0x76c19980eb0322)) (q (w 0xbd410382cb01c6 0x17542c5433385ee 0x12222c5c423083a 0x1756254847d07be) (w 0x17542a985e3090d 0x162c05381c30bfe 0x15c22c5c033037a 0x121c23a8369064a)))))))) (q (q (q (q (q (q (q (w 0x154c20e85e3891e 0x104a2a9c5ff0baa 0x6a42a984bd0386 0xb5c1a4809b0b16) (w 0x13641ef84308693 0x17e420e44d98866 0x12cc1bb81ca8aa7 0x13b40ce85d509b2)) (q (w 0x10720d4c1a90072 0xd740e1841b0b4a 0x10741ba85a489b3 0xdd42d7458b8836) (w 0x17542c585e30b4b 0x159c12e84d90bfe 0x2d401081a9037a 0x141c1a482d5041a))) (q (q (w 0x65c0dd825304a2 0x1524162825d069e 0xb2c06180e90182 0x81c0f982f7009a) (w 0xaec17a81db0b86 0x8404580ba8353 0x6ec12982510132 0xbd402685c303b6)) (q (w 0x6a4074854905ee 0xaec10383330596 0x52e0a580ae8353 0x52c27681c30a71) (w 0x169420e414b864a 0x1272106c4170846 0x52c22d84870b4a 0xcdc0b08507041a)))) (q (q (q (w 0xbdc091834f0352 0xbc107414b84ba 0x22c03980b4805f 0x6120d4c101032e) (w 0x6a408281a700ca 0xfbc078852b0bda 0x1340738339026e 0xaec17b82f503b6)) (q (w 0x65a082c14b066a 0x3fc07e82d5005e 0xac107402f81e2 0xbc082810305aa) (w 0xfbc078852b03ce 0x1340738339026e 0xaec17b82f503b6 0x7a40dd814b066a))) (q (q (w 0x52c19a82bb0a56 0x2c00283808057 0x141f2402f892e 0x22c0cb404d8016) (w 0x40e11b823281fb 0x4161a882430461 0x14005800f07b9 0x1124188414b886a)) (q (w 0x22404d41a985ee 0xbac21d405b80b6 0x6ee1b183610766 0x10bc106c07d0b39) (w 0x10ec21882290456 0x18c05283b30376 0xb2e12f842e8377 0xbae044808b07b9))))) (q (q (q (q (w 0xc460cd80f90329 0x6ea199c2230555 0x10ec17f815f0246 0x13b40be843d0766) (w 0xb2c15741bb814a 0x1f41cd843304b2 0xf2414584390146 0xbac0428431003e)) (q (w 0x10f40dd81510336 0x5c40a580f102fa 0x6ee05284ed02f2 0xabe21b81f7085d) (w 0x2940dd806309d9 0xb2e09f81928377 0x6c416e81050715 0x6c40c9812f020b))) (q (q (w 0x5f40bc814b01e2 0x6ec21f84ed02e2 0x6c420241bb814a 0x136611b80528693) (w 0x16c2118c51b0461 0xd9416c836506ba 0xe5c1fe84030446 0xa24200451b8146)) (q (w 0x5f403e851a8acf 0x6ea28dc1bb0382 0x1e428d84bd897a 0xb2e09b82ca80f3) (w 0x1172118c2310619 0xf5a186c223044e 0x15ea1ebc2870512 0xd941ae8229041a)))) (q (q (q (w 0x100c200828902fa 0x1e404283c5097a 0xa242c781bb0382 0x100404283c50806) (w 0x20c0dd81c106c2 0x7042ae407980f2 0x8361f484388377 0x10cc25ec3610b81)) (q (w 0xf1228dc3c90862 0xee225ec401097a 0x157a2aec48104d2 0x9a42afc36506ba) (w 0x100c1f4840a8af7 0xfa620783ad0812 0x157a2c5c2f10bc9 0xa022cec25704ba))) (q (q (w 0x8bc2ef45af8512 0x149400f856c8b63 0x15ee2bd84808bab 0x96401082090049) (w 0x6ee0dd814a804b 0x100420185690b1d 0x17041e4456986c2 0x15a40e084310866)) (q (w 0x21427385250452 0x64c041808b0112 0x1d41b081510336 0x640fd415189da) (w 0x8cc0f4823504b2 0x63404d85650766 0x15a6276807502be 0x1d401b803909cd)))))) (q (q (q (q (q (w 0x26c2b485dc8b83 0x13b403a815f031a 0x10cc2aa83c88ad3 0x155420145e38862) (w 0xd941ae8401078a 0x15540e085e28aab 0xd941ae825704ba 0xf142d784028aab)) (q (w 0x8a428d81c10802 0x133c04180850aaa 0x13b403a836506c2 0xa404a80aa8a37) (w 0x96400c84e70116 0x1d411a823b046e 0x139a014c2330b82 0xa412d801901fa))) (q (q (w 0xecc2b285690a36 0x13b403a807902a2 0xb400c84e68053 0x139c292815e812b) (w 0x254267808b0322 0x26a07ec07504b6 0x3f404481518bba 0x14140dd40fd80ea)) (q (w 0x36c276812d0622 0x13b403a80890aca 0x8d41d982328477 0x2542738259002e) (w 0x3f403a809b005a 0x25611d84ed0052 0x6240a082d305ed 0x3c40dd431180f2)))) (q (q (q (w 0x8d4119831102e6 0x57c06d801f04b2 0x254045819109ce 0x1d401480fd0476) (w 0x70c2c9402989da 0x60c0bf81770b7e 0x26401280b4812b 0x77c2e981930116)) (q (w 0x29c0bb84ff01e2 0x2541298251039e 0x26a012c1db0052 0x3c404a40fd8032) (w 0x64c2c5813483bf 0x96405e81f903be 0x3d404b808b0112 0x3240bf8177004a))) (q (q (w 0x76c01481cf012a 0x2f62ed84ba804b 0x2f407ac07301f9 0x2dc17a40fd83ae) (w 0x1b40398331026a 0x3bc07e825b04aa 0x5fc0bb8197032a 0xa40e780a7012a)) (q (w 0x167420b40fd804a 0x14e40e18399083a 0xcc413582df06a2 0x3f404b84eb04ae) (w 0xd9405381cf004a 0xa404a80c902ee 0xee42bd83a0804b 0x3bc0cb409588ae))))) (q (q (q (q (w 0x13f403a84e70116 0xa40e7802500f2 0x95c299823281fb 0x7c4267827b005a) (w 0x139c005808b03d6 0x77e03a817502de 0x22c11dc0f3032d 0xc4601481cf05bf)) (q (w 0xc441ec81c3070d 0xa401280fd03be 0x70c20e40fd80f2 0xa342ad41df8806) (w 0xf1c21384290623 0xd941ae81c3075e 0x1b425d451b80f2 0x29c07e80090112))) (q (q (w 0xc4420740fd8052 0xd741d683c50822 0x284012807906ca 0xb4c0d443118052) (w 0x120a25dc12f0326 0xa361eb83cd051a 0x20c146858f0129 0x8cc11a825901ea)) (q (w 0xc053807906c2 0xc4428d80730976 0x73c07e80250142 0xaa204ac2290052) (w 0x2542b9825d051a 0x3f4050836506ba 0xd7419640958052 0x974196431186c6)))) (q (q (q (w 0x9642c180f487af 0xd841148233046a 0x3d6039800306ca 0xf3c07a83d70ae5) (w 0x12ec24582ff08ea 0x254246848f03be 0x940b0836306ba 0x3f401481cf0142)) (q (w 0x9ec11e8352812b 0x96c1d982010a2a 0x164207ac5250ae6 0x64c14a800501f6) (w 0x9ec09781e703d6 0x3ee00182350466 0x57c08181d506a5 0x3ec12c801f0766))) (q (q (w 0xc0ba816f01ea 0x16dc2e840f580e6 0x17ba07dc3650386 0x40e11484bd0106) (w 0x15cc10c823d0529 0xbf4081835106a6 0xeb420782690622 0x58407a81df01f6)) (q (w 0x73c050802500f2 0x9604a80fd0052 0xa621181c30815 0xe6204ac30106a1) (w 0x64a07ac3970386 0xbf42b140fb835e 0x40e130829c81fb 0xbe20e7c28d079d))))))) (q (q (q (q (q (q (w 0x15220eac5cf0096 0xa3619b8339040e 0xc3c11f81e90b01 0x45c171423f851a) (w 0xb8e0d581d2853b 0xde429d42ff8306 0x168c00181fa861f 0x9ac2e343118466)) (q (w 0x14f41b6843286cb 0xf3e05885f686db 0xf5e12f82630775 0xf5c1e082610919) (w 0x119c13483b68783 0x12ee130843287af 0xf061e083d708e1 0x2241ebc4e707c5))) (q (q (w 0x12f603a84cf0116 0x139e12a82030675 0x7b60f381ed04f1 0x1522129c2530a3d) (w 0x1d42f945158576 0x147e0ec85268a37 0x92a1f7c00f07dd 0xa8c2ab45278542)) (q (w 0x7160e285d68547 0x7f21b2c1db06c9 0x31c08241fd86ea 0xa761b7829c820b) (w 0xa62273c26f09cd 0x7c41fa4299800e 0xdf60df837c87eb 0x1632146c4f30519)))) (q (q (q (w 0xa8413f453986e2 0x4260e0810884ff 0xc3a150c37309a5 0x7041c641bf837e) (w 0xfbe06683ee861f 0x7520fec29f03f9 0xa7c2d241d58266 0xdf61bb837c89a7)) (q (w 0xc3a150c3170541 0xc4c17b430f86ee 0x542cc43138892 0x13f627e81d28a77) (w 0x14f60b781b503a5 0x49a2a4c16f03a5 0x7ec12c412780d6 0x155e00a815c8aab))) (q (q (w 0x3a2adc06b0165 0x29c0904127824e 0xe8c11284588ac7 0xf8c28d84ea8ad3) (w 0x940ad4573800e 0x160602181948af7 0x6a22c1c06902b5 0xb1c30041a9825e)) (q (w 0x2c00780b68b17 0xfba2c6c2b9000a 0xad416a4593824a 0x167609781928b33) (w 0x4bc0fa801b02b5 0x34c2c9815a83eb 0x8c41a8401b8036 0x3c42ce81048b47))))) (q (q (q (q (w 0x98c2934105834e 0xc2411e8338834f 0x155e00b85568b4b 0xd2a2d7c06f02b5) (w 0xcea07ec28101fa 0x1632140c3370aee 0x6521a5c17302f6 0x140594577835e)) (q (w 0xc0419b45b7801e 0x171e0d581928b7f 0x127a2e8c1ab06a1 0x141f345d7864a) (w 0x1216242800b001e 0x2c0078005056d 0x3c01745dd8922 0x178e2838366805f))) (q (q (w 0x16722f2c0eb020d 0x3440a645ed81e2 0x17c03380b28be7 0xafc15d833480bf) (w 0x1484259843880cf 0x47e070811e8577 0x87219ac12f05f1 0x9c07644b383ee)) (q (w 0xc3a013c1070216 0xc9423540ed82c2 0xbec2248052820f 0x11261bb81cc8217) (w 0xa9a1a9c30106a5 0x41c20c426784ce 0xa9e05083ca820f 0x1486146813d047d)))) (q (q (q (w 0xac22fcc05d07c5 0xac626f85bf040e 0x16fc1a982070b3d 0xa0c0fe45ff89be) (w 0x181e01a81088c07 0x6f219fc33f08fd 0x18260ca819b01f2 0x108a07ec34101f9)) (q (w 0xd0419f460b83fa 0xbc4179802a867f 0x18360e782aa8057 0x120e25683430905) (w 0xe92256c3410861 0xc36186839d0442 0x122219fc33f0905 0xc8c210436986d2))) (q (q (w 0x59c2634483864e 0x8f41038278898f 0xcea307c339066e 0x16d41d7461184f2) (w 0x148c1d845b58a1e 0x7041d6450f8a1e 0x2c2db45238762 0x3ac28645b7819a)) (q (w 0xd0c04383808a1b 0x18560b4838c8c27 0xba086c0330219 0x45c172402f892e) (w 0x125e18682ac85cb 0xe62303c1150c0d 0x72408a83a702d2 0x2c40ac43998396)))))) (q (q (q (q (q (w 0xe6a30bc0050016 0x100a30cc42d006a 0xf7230dc4330382 0x12a230ec3d90382) (w 0xb0a0d1c3d10346 0x3ac08442c383ee 0xd1e1a385468213 0x15f230fc0b70215)) (q (w 0x150423746218b26 0x68a237c46508e2 0x15da0d1c1c9071a 0x185a238c00b0b26) (w 0x6c42f6457787de 0xdce1b986148c2f 0x99a30ac0d10721 0xc0c19c421f843e))) (q (q (w 0x4415b41818302 0xd0423e4267801a 0x5a423043038952 0x120c0834623882e) (w 0x120e14481fc820f 0x4ec235831f093d 0x11ae0e081ca8277 0xe22312c08b0161)) (q (w 0x2e0058005001e 0xfac249844d06f5 0xfae10a835486f7 0x10fa093c1270aed) (w 0xd0c218444d895a 0x12b614483c88927 0x10822bbc0f70b6d 0x1092210c321063a)))) (q (q (q (w 0x16322ebc4210bae 0x12a2313c1b7036a 0x49a1b5c37506d6 0x1042c140cd819a) (w 0x31c090404180d2 0xd0423d41278186 0x1060f480408b07 0xefa314c34108f1)) (q (w 0x132315c3b90686 0x1254005400f801e 0x1360fb849c8017 0x12561da826908c1) (w 0x171a007c479001d 0x4bc228462d8b6e 0xf0c13084728c5f 0x125411084b888e7))) (q (q (w 0xe8224ac2a90556 0xe842988457006a 0x2140cb44b988fa 0x18c60fe84388a63) (w 0x13c2319c5e907dd 0xb2413c44f187de 0xb262df84df0b86 0xd4c13c86270b85)) (q (w 0x16fc26f860f040e 0x541d942078602 0x189e14381fc8b87 0xc5618a8317093d) (w 0xc54250831d0955 0x12721b3c367062b 0xc7422f449f863a 0x1429744a188b6))))) (q (q (q (q (w 0x6e414a463587de 0x101e0db84068373 0x95c12d820104f5 0x18de180828c8403) (w 0x56c0ae80d90b25 0x18e60d584dd05c6 0x4820bac1750c69 0x514142463581fe)) (q (w 0x4641734145824e 0x11f2142c2c7044e 0x165625282e78b2a 0x157a020c04103f5) (w 0x98423641fb84c2 0x1d42bd455f877a 0x18ee05284ec8af7 0x12f22b9c00d0ae5))) (q (q (w 0xa9425944bd848e 0x1160228580854b 0x87a259c1c10969 0xdbc142421f86e2) (w 0x53618d814c850b 0xdca1b7c1c30a2d 0xdc419643738386 0x71e0e081c6865b)) (q (w 0x8fa125c29b0495 0x13cc290423f89e6 0xa6e14d854086e3 0x87a25ac0110ae5) (w 0xddc172421f853e 0xb0e19182c2853f 0x14d2172c2d30625 0x1832109c21301ee)))) (q (q (q (w 0xc4e05380a1061a 0x156228bc0710ab5 0x175425e45218116 0x15b22a0c0750132) (w 0x168a2adc53b0032 0x2040ca8125059e 0xe522b6c3130356 0xacc1cac3a10512)) (q (w 0x18e22b9c2a9071e 0xc4c2b68097020a 0x78407985f68adb 0xcdc19d830904f2) (w 0x84c2db80d901c6 0x2940d584dd0102 0x8542cc427985c6 0x3dc1aa85a5052a))) (q (q (w 0x9e404b863901fe 0x6ac171856d024e 0x9e605380a10626 0x9e40bb83c10ae5) (w 0x9e605080a7014a 0x152219bc3ef0c59 0x125a093c1b5024e 0x152605280a70782)) (q (w 0x183c16482cd0b0d 0x15240bb8301040e 0x81e1898279014a 0x137408281750c71) (w 0x1d418981270356 0x84a082c0a7040e 0x56c31c812d0a82 0x18dc0bb807502ba))))))))) (q (q (q (q (q (q (q (q (w 0xc4c082817702ba 0x12da082c20700ea 0x29c24484b10ad2 0xd41524127820a) (w 0x81e107859882eb 0x122213cc2250549 0xbda164c0a70962 0xd442c682bd07de)) (q (w 0x4b42d74313880e 0x15260b6830e896f 0xeae1ee83890756 0x70421c82b30735) (w 0xfdc0b683e88adb 0x35a1f4c5230ada 0x14b41d940dd81ba 0x18742b9c13100d6))) (q (q (w 0x12fc1d945818a42 0x1bc29745a3825e 0x70420545a5825a 0x14b42b245af8872) (w 0x65227cc05d09f2 0x92c217452d8a32 0x15922eac05700ea 0x187425fc12d097e)) (q (w 0x10c2306c09b006e 0x10ec1f4860d0baa 0x15b21f4c12705d6 0x49c1fb83e90146) (w 0x27406e804087d3 0x1a412c802502ba 0x97c134842f0762 0x10609383e904ba)))) (q (q (q (w 0x49c1b1854f0a45 0x1040e08409058e 0x374051858481bb 0xf1206ec0410382) (w 0xff404e81fd0ace 0x70406e82690a46 0x49c2c081270082 0x65c0d884708083)) (q (w 0xfa6125843081bb 0x10609380410b5d 0x156421783e90875 0xbac035807507ba) (w 0xfa61d8826900ae 0x10ec24984c1086d 0xe6a1f4c3e90b46 0x2bc21b80a3050a))) (q (q (w 0x3740778470850b 0x49c14283e881bb 0x5b41c940ef8082 0xee2142c30f0566) (w 0x5b41db83bf0496 0x15c03a8559061e 0x26c01b828482db 0x3bc02080af02da)) (q (w 0xeac096852c82db 0x3bc08b812702da 0xefa0b6c041015e 0x1524125c3b90536) (w 0x22c1d580430b46 0x104057812702da 0x1d41e0416d81de 0xb42e280aa850b))))) (q (q (q (q (w 0x92a14dc09b006e 0x5b414285a304d2 0x28c24b416d8082 0x8ee28c823a8497) (w 0x65c0ca812d0165 0x5b21c9c519050b 0xd0c22b424b8496 0x45c11d43ab88be)) (q (w 0x8ee02080af01de 0xe4a1dfc0690bf1 0x8ec1df83d70022 0x10405780ef022e) (w 0x3be125825f02da 0x168c1eb85a508dd 0x97c077808b077e 0x3be0b680410496))) (q (q (w 0x156425281a708f9 0x5b602b807508da 0x168c252831705cd 0x127402083bd02da) (w 0x168c2ca416d81de 0x1040b68063034f 0x5b6077849d062e 0x14e41de805d034d)) (q (w 0xe240088285033a 0x49c21c804102da 0x176077849d062e 0x22c1c48043034d) (w 0x127418b804100ba 0x8b417c404181de 0x17603785648087 0xa12077c4ad0861)))) (q (q (q (w 0x15641b3416d8366 0x165a0d3c40f0382 0x7040d380130b4a 0x104093843d081e) (w 0xd0c2ac84aa834f 0xf042d3422d8902 0x12bc0b684f907aa 0x4c22984810682)) (q (w 0x49c020843d045a 0x1694009416d834e 0x1040d3816d045a 0x4a0d3c08b02db) (w 0x5b402081a70112 0x7a411a85548027 0x1722020c5df0466 0xabc216416d827a))) (q (q (w 0x6a60d481f4834f 0x10a116c0030ab5 0x75c12a4043860a 0x18c0c441d783b6) (w 0x2c405a83cf02be 0x1392058c0bf0176 0x2fe25e812f0116 0x102c21186150939)) (q (w 0x3140c284f2846b 0x22c1c4423b8196 0x3cc059424b8112 0x71e0ce81c684ab) (w 0x962157c50f0825 0x10da00cc019002a 0xaa2173c413064a 0x1cc2ed43678a0e)))))) (q (q (q (q (q (w 0x79c0f482928727 0xcce2838332877f 0xf3e22d8325082d 0x108a1f4c0670a55) (w 0xaaa22dc49d064a 0x11be14182ab8a0e 0xa62238c3170939 0x141c24a429983f2)) (q (w 0x11c623884a6892b 0x122224bc1e70a99 0x10e2224c4330892 0x10721bcc37506f2) (w 0x79414944ab864a 0x14a42d144ad83c6 0x7042de44c18766 0x1d405f83d689cb))) (q (q (w 0xccc1cd40bf848e 0x13b42f143d7885a 0x105c0df83b489f3 0x143e1298588837f) (w 0x1122255c4ab090d 0xed20e2c433038a 0x10b422e841706fa 0x4bc287821a8893)) (q (w 0x146604285748a1f 0x14a611b823d0af1 0xb9200cc0190a31 0x6b60ca819b035a) (w 0xbcc16a80190add 0x27413d8579035a 0xa4c10c8215010a 0x661df82970a52)))) (q (q (q (w 0x6b611b82430669 0x26c05980930089 0x108a022c0850a32 0x65a172c49d01a2) (w 0x112049c0850126 0x24c07580f30a26 0xb9c28380af022e 0xdb427684f908b6)) (q (w 0x15e417683e88127 0xbb62f282d485cf 0xc0c23181fd091d 0xa5c14180930682) (w 0xdac1b4848e8127 0xa5c050809285e7 0x1dc12a82d48127 0x95626082e70ac2))) (q (q (w 0xb4c2ce808f0a65 0xefc14b82550a1e 0x6b414982150432 0x11f200cc0190126) (w 0x115c23a828303fa 0x5fc18940198032 0x188c187845c811f 0x67c132837a8127)) (q (w 0x141c0e482a9043e 0x5a428881130222 0xa0c25383d10912 0x44627a80930422) (w 0x4441b981fd0919 0x1072088c0930506 0x2bc04981110c16 0x125c1418529052a))))) (q (q (q (q (w 0xa0c31840938a0e 0x13b40498433085a 0x17bc29d80448127 0x65c0ca80870ade) (w 0x6404981b3010a 0x21e2ae832c808b 0x11741da85e10739 0xe8a049c45908c2)) (q (w 0x121c24482c90b16 0x110424a848d014e 0xa0c05280a70126 0x3841584045808a) (w 0x4462c684f08127 0xaec0e284c50c61 0x44e283825d0892 0xdc04c803905c1))) (q (q (w 0x3a4089819f842e 0x44c05740e98506 0x3940cf850709da 0x24c16980e90b7e) (w 0xa5427680af0506 0x6c42c680e704e6 0x125c29485e7035e 0x11400c8301069e)) (q (w 0x39c04740af8a0e 0x137410c826b09be 0xc0405781ab0ba2 0x1632047c019008a) (w 0xd3c16e82d10596 0x167c18085ff0a7e 0xa3c12481b309ba 0x64022808f0522)))) (q (q (q (w 0x56c03e827a808b 0x125c09780750982 0x18ba047c045035a 0x64022808f0366) (w 0x137c129815a811f 0x4bc19a86170696 0x11404783010bfa 0x18541fd40198032)) (q (w 0x86c1c3842b04ce 0x48c003800d0022 0x114c0ee81db05f6 0xa54054827a808b) (w 0x78c0f281e103ae 0x12b417a8301008a 0x6600c81dd03b6 0x642bc85290621))) (q (q (w 0x23e28382ac808b 0x932054c5070565 0x141c12740af8a0e 0x3a6283821c81cb) (w 0xb62089c5070989 0x141c2dc419f8a0e 0x7162838570835b 0x41207ec50701f9)) (q (w 0x141c2a141058a0e 0x49e283812683c3 0x1292009c5070025 0x4a431941e386ea) (w 0x84602c80ae83cb 0x8b210bc1f701c9 0x6742724015802a 0x8760a485d68433))))))) (q (q (q (q (q (q (w 0x56a10fc2390465 0x41421d422d80ea 0x122c10e842506b6 0x109403a813a8473) (w 0x584259424d843a 0x94e045829a849f 0xcec101851502b9 0x9cc0be820384b2)) (q (w 0x8e4076820284ab 0x4ec18a84a5081a 0x3b610e8425049a 0x884076825d011d) (w 0x122c1ad84a508be 0x16ea101c5e301db 0x12ec1d8421d8116 0x149c03a842f00c6))) (q (q (w 0xf742ac843b0862 0x1ac038842f05d6 0x14ba11cc05700ea 0x9841b3424d87da) (w 0x7d42a042658762 0x39611580e484cf 0x3a2057c263015d 0xa2c07e40e9844a)) (q (w 0x89611c84ec81fb 0x2741cd81fb0761 0x7ee219842d013e 0xf24144835d04c9) (w 0xf5a11cc4330862 0xf2414482390146 0xd74219843103f6 0x224133815c83f7)))) (q (q (q (w 0xa1c1eb423980e6 0x150404d85c10862 0x13b425b812f02ba 0x10bc012835d087e) (w 0x996112843303f6 0x37406f84d70025 0x155c2e080bd04a6 0x4bc0ae85410136)) (q (w 0xd742158435096e 0x10cc0fd842f004a 0x3762768265044a 0x10bc06e857b09d9) (w 0x85410740dd83f6 0x12241bb843281bf 0xb2c20241fb86f2 0xec402c8412841f))) (q (q (w 0x94e2da82ae844b 0x26a132c0350c09 0xc01d852f0092 0x1812024c06b0012) (w 0x160c251426789da 0xa461be83b6851f 0x202149c2270555 0x12c02942978b66)) (q (w 0xdd414482aa80a7 0x28c1cf822708ca 0x1064148809d0796 0xa24153429187fe) (w 0xa6e11383750556 0x119414d80a7073d 0x11b42338291085e 0x5a60b485468523))))) (q (q (q (q (w 0x147417c81d509b1 0x14e11b805283ab 0x9c0b280ad0171 0x9e06881cd0706) (w 0x49a056c4930875 0x1dc1c440b982ee 0x98c108406f80de 0x59612f836680ef)) (q (w 0x7cc01182050079 0xd8414f86048047 0xd0c23e420585ae 0x2840568205094a) (w 0x34c0ae42058756 0x2cc03f851702f6 0x1fc00180bc80ff 0x3c409e85b70462))) (q (q (w 0x81404f82bf032e 0x1fe0d98085032a 0x1c00886130889 0x2f403f8350817b) (w 0x3a03fc1b3040a 0xeaa017c02f0686 0x1fc1e9828903fa 0x3cc245847f067e)) (q (w 0x8841d5407f894a 0x14c205ec4a50916 0x2f4155413d8366 0x1fc09e83d30512) (w 0x122c23f833f06b2 0x2f609e829480ff 0x6ac1ac80b9041d 0x26414b40b9867e)))) (q (q (q (w 0xcfc01983610c0a 0xe8408c847c840b 0x181403f8343014e 0x11f208cc20506c2) (w 0x1fc1a18359071a 0x81605683610c0a 0x11f2107c1610232 0x155c059421189ca)) (q (w 0x8c6096844501e6 0x65c1d0819d0bf5 0xd641f284e9006e 0xd84302807f0686) (w 0x8c42ab8119015a 0x83c03f8343025a 0x9f404c8196841f 0x18ac051803a8133))) (q (q (w 0x242e9819d098e 0x106c08c80ad0006 0x26403f8343041e 0x17c4302403b841e) (w 0x3ac056803306c2 0xd0c23e81190076 0x6cc228403b80fe 0x64c28685088133)) (q (w 0x65e0198361032a 0xec0cb819d0421 0xd0c1ac8119015a 0xee1b0860500fe) (w 0x16f208cc0610135 0xd0c23e836106b2 0x6741b0860500fe 0x65e19f81ab015a)))))) (q (q (q (q (q (w 0x11d41d583590b95 0x1fc1a180a30742 0x57406784b8841f 0x8e20bec36102fa) (w 0x120412f8465049e 0x4641ac820f02fa 0x18405280ad08ea 0x28c1d083610c0a)) (q (w 0x16c0cb82df07ca 0x5f603f83430076 0x11f4113846f02d9 0xd640c9817d026a) (w 0x28c1d08475067e 0xd0c01d805b032e 0x9c23d405b80fe 0x7340e581630342))) (q (q (w 0x45423b836106b2 0x2b404283cd0742 0x28c1b08605014a 0xec0cb82df0232) (w 0x3a013c07f0686 0x55a09ac17902e2 0x9c20d81350bea 0x16c07580f10322)) (q (w 0xe8405280ad022a 0xd0c08c80610146 0xec1b0860500fe 0x1882013c19705be) (w 0x1fc1a1847901e2 0x55c06984e88077 0x34c2fb405b832a 0x16c0c8828500c3)))) (q (q (q (w 0xd0c22285170076 0xee0cb82df00fe 0x174c1f2844500c1 0xb7c03f83430076) (w 0x8541c5405b832e 0x3c16e8599040e 0xec0c9812500b6 0xb7c03f8343067e)) (q (w 0x158c171400f832e 0xec1be80ac8077 0x101406180c708fa 0x65c1b08605067e) (w 0x3c20d80270c56 0xb8a01dc07f0686 0x11f41be80ad0bd6 0x181419f847b01a2))) (q (q (w 0x106c013862b06c2 0xd0c01d80eb001e 0x584102400f80fe 0x21c240403b801e) (w 0xbf40a0802f0306 0x3c0b0802706be 0x1fc1a1803b08ea 0x11f416b8502804f)) (q (w 0xe84111802706a2 0xd0c1ac80a708ea 0x65c1b0860500fe 0x3c41d5833f0076) (w 0xec05c800e804f 0x85c1f0400f804e 0x8ac18f8057056e 0x146c097838107ca))))) (q (q (q (q (w 0x3c2f14027825a 0xee18f80ec805f 0x9a02dc1f701c9 0x70406e402780e2) (w 0x168203fc5e300c3 0x21e291861b00c2 0x412056c1fb00fd 0x122205cc08105e6)) (q (w 0x1fc20540e58abe 0x85c204407f83f6 0xff4115860506c6 0x3b620683ff0802) (w 0x3b40fd821905bd 0x2b605683f681db 0x3b600780ed09de 0x3b4236803b00fd))) (q (q (w 0x12c4300403b801e 0xbcc22c84890746 0xa0405382c50172 0x4bc079803b0102) (w 0x1d40a98057024a 0x1222013c0270116 0xd9a01dc30d0ad2 0x4a42d4407f810e)) (q (w 0x5dc2f480cc8173 0x14142db40cd8652 0x70c1fe40ed81b6 0x4660828458822b) (w 0x105a094c06106ba 0x4561fe8129022a 0x14f4092816f07e1 0x11641ba845c8253)))) (q (q (q (w 0x9c0ae41198232 0x7c00e83b2804f 0x7e00b85c2803b 0x3e4076858d09c1) (w 0x4fc06d812f0a66 0x2dc0ed821a81f3 0x3e41c241358166 0x3e6097815b02be)) (q (w 0x71a0a9c0030ae5 0x1174216859d022e 0x7ec08a860505a6 0x4bc0ad81610232) (w 0xcc412c810a82af 0x740a981b10352 0xbdc0a082bf000a 0x4bc0af815b01b6))) (q (q (w 0x57c06d80050bda 0x56c17b8141057e 0x3e40a98625025e 0x55c10d81db02be) (w 0x148409a40db825e 0x22c30f41578a66 0x4bc038807502ae 0xd22038c0db02a6)) (q (w 0x9c0ac40db818e 0x54e069817b004f 0x16920abc30105e9 0xddc27241598006) (w 0x58e1ba829282bf 0xa620b6c003097d 0x75c022416f83ce 0x5c60e08398808b)))))))) (q (q (q (q (q (q (q (w 0x68a011c0c50045 0x7ac0b7417b8382 0x5f6044854082df 0x752034c06904a9) (w 0x6bc2c641918356 0x110409341978362 0x6860da8306824f 0x68e0d584dd066d)) (q (w 0x9c17180d90241 0xa92090c12702ee 0x29c1ba81190ad2 0x6be1ba84868353) (w 0x6ba066c0cd024d 0x2540be41a98352 0x6ac09080ff0426 0x29c179846705c6))) (q (q (w 0xdd40938177004e 0xd420141218352 0xdd408c80a70746 0x99408c41218242) (w 0x46405383a48233 0x142c302411986ba 0x46401382e3019e 0x4841ae812702ee)) (q (w 0xd413c40cf85e6 0x49c0bb82e28233 0x166416f80de8243 0x3342ce80ff0b22) (w 0x6ac06c81290aee 0xca42f48121004e 0x8fa066c12702ee 0x33406380c104ee)))) (q (q (q (w 0xdc2090c12702ee 0x5dc194857d03ca 0xf9a094c0cd024e 0x30c069823f0262) (w 0x49c0bb81210252 0x17dc06780cd020a 0x414223812702ee 0x156411f40cf819e)) (q (w 0x9c146808b028a 0x33c066812702ee 0xa1c1dc40cd814e 0x23c155826108e6) (w 0x4cc17d40cf848e 0x8341d84105845e 0x4862198437087a 0x49e1a981010b0d))) (q (q (w 0x4a623a8341091d 0x1272026c04d08b9 0x23a0a2c45d054a 0x584116408f8076) (w 0x6a60fa85a282ef 0x444073c30101cd 0x6d600185b0835f 0x39c033813f0221)) (q (w 0x2b2088c35309be 0x2b620983210686 0x12dc02e80f101d9 0x10ac21a802d0166) (w 0x26c17480ad002a 0x159400a804080bb 0x2b603a80f9099e 0x1740cd812d0081))))) (q (q (q (q (w 0x1d407c843b0862 0x5e26780ad002e 0x17609c810105a9 0x1732056c1270221) (w 0x24c17f40ed834a 0xc040c880ed07de 0x3b603084088127 0x3a080c5490775)) (q (w 0x44615c82bf0aa2 0x42c025804701f1 0xf0a023c12f0436 0x132a085c3b90682) (w 0x1fc30d41398292 0xb7a03fc09d06ba 0x35c1ec80c1037a 0x5740b68557024a))) (q (q (w 0x184133809b02b6 0xcac02d83fe81af 0x102408a836300ae 0xb7a02dc06101ba) (w 0x102a016c02d00ba 0xf6401c839701d2 0x8ac13f820b005a 0x93401283ff03ee)) (q (w 0x5b404d80d70066 0xd0417482b500b6 0xd142048267022a 0xb603083c50516) (w 0x14cc07c80f30a2d 0x1841fd8267081a 0x3f2016c02d00b7 0xf141ae840d0582)))) (q (q (q (w 0xb404180dd09ee 0x8e202ec061068a 0x1740f083ff004a 0x20c044808b07b2) (w 0xd041e2828b005a 0x133a016c06104ce 0x1d40ac8041002a 0xba4030826707fe)) (q (w 0xa1c30d404180b6 0x214020824700fe 0xccc07a402d805a 0x28405381df039e) (w 0x33408a834506ba 0x534246402d805a 0x58a02ec41d0776 0x334212407f8512))) (q (q (w 0x80c20681c300c2 0x3f60f1848a81af 0x35e07e800f01ad 0x5e06682eb002d) (w 0x35a07ec075033d 0xdd420e4125869e 0x3c406d413f8846 0xc0427e40db819a)) (q (w 0x6ac06684d501ee 0xd4c31a84fc8293 0x3040d580cd0b22 0xa5410a82d4829b) (w 0xd44046830505de 0xb8c08e80ff029a 0x2940a481930a6a 0x101a046c1ab01b6)))))) (q (q (q (q (q (w 0x29404681870602 0x33406380c101b6 0xd3c1688092811b 0x2340d584dd012a) (w 0x91401f80508127 0x1460bf8146807f 0x384071823d0679 0x3060d185e705fe)) (q (w 0x2840ca803f00a2 0x284060403f8356 0x29c31a40518356 0x144061813705c6) (w 0x184201fc5d1007e 0x3840718243092e 0xfc18581a305fe 0x164201fc08d0142))) (q (q (w 0xfc1fc8405059e 0xfe0d58093019a 0x121c1d1817508b1 0x152a028c03b0806) (w 0x14742c884fb059e 0x154c02e408d819a 0xef402c842280bb 0x174053808e80b3)) (q (w 0xf0406682910c0a 0xa202ec03f0882 0x17408a81df09a6 0xfe01f83c1019a) (w 0x176054839506cd 0x512047c0a5007d 0x35a01ac3a5006a 0xdd4242409385f6)))) (q (q (q (w 0xdd424e400b8016 0xdd422340a9890e 0x5fc00540c1889e 0x114050849681b7) (w 0x101c0e983550662 0x1160fd82f3036e 0x36e0fd818301b5 0x7ec179804505c6)) (q (w 0x38600c8586808b 0x9ac0e9834d0671 0xaf416e82db01b6 0x30417981fb008a) (w 0xcec071800a808b 0x36c135800b8b36 0xbcc15e82dd05b6 0x2c17940e38182))) (q (q (w 0x6ac179400b81b6 0x147c17640ff83f6 0x2c13780ff06aa 0xbcc1ae80db09e6) (w 0x7ec066813f01a2 0x139a005c0e3021e 0x240f9821f03a2 0xc242cc80df042a)) (q (w 0x6dc20380f706aa 0x38415a800b0192 0x7ec054804501c6 0x1172005c2f30182) (w 0x2c0474035806a 0x181422081fb05e6 0x1162f1800b86ba 0x2a625783410901))))) (q (q (q (q (w 0x712060c1b501ad 0xd0423140db8016 0x38609580d681bf 0x35a071c2f901ad) (w 0x2c0e640f7899a 0x43e174823281ff 0x35a08ec00b06cd 0xc1406b412b8602)) (q (w 0x516005832e827f 0x35a0a3c22f01ad 0x2c155414985e2 0x4be09780d6829b) (w 0x722099c13301ad 0x86c06b41638016 0x5fe005854482eb 0x35a0c1c58701ad))) (q (q (w 0x16ac06b41878766 0x4c609880d68323 0x35a0cac24901ad 0x17f406b419f84ee) (w 0x6d62e780d6834b 0x35a0dbc1f501ad 0x25406b41bd8aa2 0x7062b580d6812b)) (q (w 0x35a0e2c2e90b31 0x137c06b41c786a6 0x72e15880d68393 0x4ea0e6c00b08d5) (w 0xba418a413b85d2 0x74e17484a083a3 0x5f20eac2e9040d 0x2c009417d85d2)))) (q (q (q (w 0x10e02180d68027 0x35a00ac2e90029 0x185c06b40198032 0x2fe05f80d683af) (w 0x35a015c02b01ad 0x2c0b8415782ae 0x596005816482e3 0x35a067c00b019d)) (q (w 0xba4007407180e2 0x4d609a80d6801f 0x5ea07cc0f901ad 0x7c06b417b8016) (w 0x78627180d6803f 0x35a00ec01d01ad 0x6bc06b4127824e 0x6860d080d6835f))) (q (q (w 0x35a073c0e701ad 0x6a406b4105820a 0x2b605680d68353 0xba023c04701ad) (w 0x232017c00b05d2 0x2c02e408d85d2 0x1760c080d68017 0x8205cc0b901ad)) (q (w 0x80413d82510412 0x106c01684288043 0x606210804481af 0x904048814300a9) (w 0x51c12b804f00f6 0x13e0368133036a 0x1044302802d0801 0x1ee141811c80ab))))))) (q (q (q (q (q (q (w 0x35a048c06d0bb1 0xf405540d78386 0xfcc0168478807b 0x32c06281ba805b) (w 0xe4424c41438192 0x18142ee819501a2 0x78420f849b0246 0x11e400781110682)) (q (w 0x52c15e81f103de 0x50c06480cb018a 0x52e31483f28223 0x8ea0cac31d0921) (w 0x6f2033c06704e6 0x65615f82b9032a 0xc6c23480670931 0x1140ca841f064e))) (q (q (w 0x9c2033c1110286 0x7c40f784dd0372 0x3140a5811180ce 0x50e02280cb0192) (w 0x32406281110059 0xc94248402d8196 0x19e03380cd083e 0xb6033802d0285)) (q (w 0x7ca033c00f0301 0xb413640c5805a 0x1601680048193 0x9d2065c02d04d5) (w 0xb41b24111805a 0x52e01685928287 0x6ba00dc02d0035 0x6740b4402d805a)))) (q (q (q (w 0x5cc00d802682d3 0x97407e40c7818e 0x54c00240fd82fe 0x3c400d80b282a7) (w 0xe404d417381e6 0x1cc036844282ff 0x5cc037815c8303 0x312037c4b701e6)) (q (w 0x5ce16d82d10322 0x5bc12b81470165 0x17e0f380c900be 0x32600782d30209) (w 0x3cc06480730165 0xd840864105889e 0xb8c01180aa821b 0x13fc06a803101b2))) (q (q (w 0xb9408680210a32 0xd8430280f101d6 0x50c02f81e90606 0x3c082825b04b2) (w 0x113c07980b303f2 0xf2010c1e70192 0x7c08f80990062 0x84066806f025e)) (q (w 0x4140ff82590412 0x17c06480b303f2 0x3c07880f303ce 0xe92010c303089e) (w 0x1cc04d80390c0e 0x3ac0c7804f0166 0x1174227860501e6 0xd842c883550872))))) (q (q (q (q (w 0x3c18181730032 0x16ba010c44f0042 0x35c02a4023819a 0xeb40e183ae8063) (w 0x70c21340398c76 0x454301808c807b 0x334018802903be 0x6b401e840e80bf)) (q (w 0x23c01282e30396 0x3d401c802900be 0xc406681df014e 0x5f40204029819a) (w 0x91c03a815d0352 0x3a41cb40318052 0x18408a8033006e 0x7dc011809b0052))) (q (q (w 0x184204803107fe 0xde014808b022a 0xde01b81550439 0xb740ea83eb0389) (w 0x6c02a81b101e2 0xa403080370c3a 0x18c05785228037 0x9c0ae840f00ae)) (q (w 0xffc0fb83630036 0xa403084090062 0x22c02d401b822a 0xa403081b707b2) (w 0x1ac0b6401b8036 0x98c150401b8036 0x75c1a5840f0046 0x148c01280dd008e)))) (q (q (q (w 0x18402a801b00f2 0x31c0a940238052 0x1e40128086804f 0x8c15180290036) (w 0xa403081150802 0x8c01480ec8047 0xa4012806107fe 0x6e01484ed0036)) (q (w 0x6c06d4023808a 0xa600d8066804b 0xc6002814b01f5 0x34c181802103ae) (w 0x1d409781870a5e 0x1b40604037801e 0xe6007821d0712 0x6c1de816702c5))) (q (q (w 0x28c1398170807b 0x64c302819d007a 0xdc211807304b2 0xc0c2e384390072) (w 0x5a40c9403d8036 0x129c00d80370846 0x7e406282db0306 0x10c2e38439007a)) (q (w 0xe422783030032 0x131c1de40398042 0xf601b842300ca 0x177c0158391094d) (w 0x2040ce8439007a 0x1814172824b05be 0x108c181844f016a 0x4cc0918021006e)))))) (q (q (q (q (q (w 0x8600d800f0072 0x5fc21c84d10399 0x18140ce818d0356 0xdc11a403d8036) (w 0x2941004037894e 0x10e428e8149027e 0xe4c01e81c7006e 0x48c00c8303089e)) (q (w 0x84000800f0072 0xe3c01d814c8003 0x86051809d0912 0x1224072838f0239) (w 0x224190804e806f 0xe600d8001008a 0x44001819d0509 0x5840b180890012))) (q (q (w 0xe421184b7002e 0xe3a01cc01b0006 0xf7c08e84a90132 0x394244847d025a) (w 0x12a201ec0210072 0x3dc01b809907be 0x39401e80590a4e 0xc244803908da)) (q (w 0x8423e80090022 0x2600d85f28007 0xfa010c3030045 0x3fa01bc3030002) (w 0x6c0a740398036 0xfe00d8604807b 0xd1a020c01b0971 0x6c01740438036)))) (q (q (q (w 0xe3c08984388037 0x71a017c1b30356 0xf7c254802f00f6 0x11622d8022805f) (w 0x13e22d80010045 0x156000801d0089 0x15400080bf0089 0x8a001c2590006)) (q (w 0x974017800108e2 0x6244847d0006 0x60008075009d 0x1da001c0890369) (w 0xc5c004402f8632 0x11606680b08013 0x12a2027c1d10045 0x33421f803f061e))) (q (q (w 0x30c0cf405582c2 0x181c1d4809f0c12 0x22c0cd80eb007e 0x15409881b70886) (w 0x33421f812f00e2 0x13ac02b803c80ab 0xd041928022807b 0xb0c1f1405787ca)) (q (w 0xe241aa82c70032 0x114c01f82cf07c2 0x62c02b845502ae 0x2dc09a8093070e) (w 0x15e15b80b303b6 0xadc02b831d0035 0x16625a841480af 0x16202dc1070045))))) (q (q (q (q (w 0x15a02cc323064a 0x120c1e340578022 0x50409b80e280bf 0x196255802280c3) (w 0x43a020c5010081 0xb6c0c1404b8096 0x11d4012848e80cf 0x2e12f800a80d7)) (q (w 0xe2037c0df08ad 0x10c0b240398236 0x1c60ce815e8087 0x1de03380cb0159) (w 0x15e003800d00ad 0x10c201cc0390745 0x6403b4079804a 0x1e603c843e80ef))) (q (q (w 0x7740ec805705a9 0x1ee080848880af 0x10c421b83230049 0xfd40254087887e) (w 0x7f420b404b84ae 0x1ee03d848c811b 0x12c01383310afd 0x170426784bd0472)) (q (w 0x8a025c15900ea 0xa402580998276 0x1084011404b801e 0x3cc00a80b2813f) (w 0x1a426780ab027a 0x21405540158092 0x27c04c8069002a 0x40a00ac00f0096)))) (q (q (q (w 0x10cc0d383b1044a 0x88407e4049848e 0x74c09d849f090e 0x6e014801b063a) (w 0x74c24f81fd090d 0x3c01181cf063a 0x5600a801b010a 0x5600a800f009d)) (q (w 0x3c00a80cd013d 0xe6c08c8438802b 0x5ea00dc42d086e 0x14c0cc402982c2) (w 0xd4407081c105a2 0x39c0568197030a 0x12e092812b0392 0x1162027c30f0001))) (q (q (w 0xc9403c4053837e 0x1a600a843700ee 0x104c03482530241 0xa441bf804880d3) (w 0x18641b7404980d2 0x49c22640698576 0x3bc00c84310b1e 0x149428c80830452)) (w 0x61c07c801f004e 0x540248075002e 0x178866 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429339760),(1,12617670770),(2,98967590600839),(4,4464575984431777832985),(5,5756032735871759032407),(7,1007731),(9,136351723864161),(10,1589363),(11,9187446929292755402816),(12,14832820338),(13,864770299131330607),(14,109413688991858),(16,16912400496),(17,999542),(18,8389574747),(20,1135008821392449583),(21,1121512317907263602),(22,9335174016363585175666),(23,544983388365709337),(24,9334876754598251790471),(26,648579924831633455),(27,106113073635440),(28,648580475191304248),(29,1179729),(30,7932978218497321877542),(31,46),(32,100065222541359),(33,37783470306988181324046392),(34,9150458859502760444038),(35,124259176734834),(36,873803893041201216),(37,626472923480630745493197226098),(38,7516905543),(39,968336596409974831),(40,9664462935),(41,819738700300165168),(42,138550747037810),(43,1933507),(44,13087203431),(45,14362787962),(46,1121515066619011186),(47,55011880685576715143602230),(48,115461137539186),(50,12214812768),(51,1139547609688023154),(52,7084198299279953420335),(53,16912400480),(55,16912441422),(56,103911432658991),(59,1139547609352388722),(60,138551350968384),(61,1116976276914577455),(63,508960090313957393),(64,139101174317210),(67,138551350714432),(70,819717261098713142),(71,16980295873),(72,118207634554976),(73,124258908258418),(74,1139547610761625714),(84,138555109105784),(92,824258247879999602),(93,873791246241448070),(94,1139532215988355242),(98,116561924391106),(102,1581239),(103,1134990675491348560),(115,1139547609419292786),(124,100615649935474),(131,14362787959),(132,770151273629868046),(133,138548666654744),(136,1121515617918664857),(137,53332488683585),(144,1116998270905221176),(146,139104932872306),(148,16912441440),(151,12282388594),(156,16643973175),(159,139104664330354),(162,545000433077911608),(164,134704335839346),(166,6510313552),(168,118211594109078),(171,1139547610090717298),(182,12282151059),(186,124258908299378),(187,118209782366265),(192,1135025313731919996),(193,1139547610761887858),(195,100616455241842),(203,139103456174248),(208,1139531664957284466),(209,1139516820677820584),(210,1139547610090496114),(212,101167351906418),(231,16912711773),(235,139100503253106),(246,119311374590104),(254,62128917282895),(270,1458315),(297,1116998272919207993),(327,16912441446),(328,14362787926),(334,4464621031976145002543),(367,1540235),(391,62126769504303),(421,1121521114201645228),(441,544997681681326127),(452,80273610948720),(453,16980345005),(487,12214788174),(493,1116998272918749241),(498,80273610948698),(548,864791194214449199),(597,12214788192),(609,124806851911818),(612,16644751479),(620,121510397894802),(621,1121496924475826326),(654,139104597278913),(667,139104060383445),(726,972895730301067417),(739,139101174382762),(787,563012082338586703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576098,get4 s2576098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x6941a584c30351 0x54097821d03ae 0x10bc0248087003f 0x5840904017802e) (w 0x4bc03a802782b6 0x1d600b80150092 0x1d402384c3004d 0x54024812f043a)) (q (w 0x189c0c04017802e 0x1b4039809107ca 0x9c03882de804f 0x66c0198108804f) (w 0x4a2019c03f0136 0x73c011804983fa 0xac019406d810a 0x5c000811702a2))) (q (q (w 0x12aa015c015007e 0x1b40e7803383fa 0xfc013802b010a 0x5403b8001002e) (w 0x5c000811700a6 0x60a013c015007e 0xb4c0f68537017a 0xae092804b059a)) (q (w 0x840358221019d 0xa4401581070892 0x8601f8015004e 0xfc00b8015009d) (w 0x129a013c02104a6 0x108c1de804d005e 0x94c00b803f061e 0x8601382910042)))) (q (q (q (w 0x4bc01f8177009d 0x13641ab4027802a 0x65c0a0806105a2 0x5b406981890062) (w 0x130c009818702b6 0x7c013804700f6 0x5c01f821d03ae 0x4e00a8021025e)) (q (w 0x3e40ad80850051 0x4c00a812f007e 0x130a009c0170042 0x9c0238013043a) (w 0x54010812f002e 0x42c00480a88027 0x122004c291051e 0x1dc000806f039e))) (q (q (w 0x5e00980150142 0x1bc0e78049006d 0x4c0508017011e 0x25c0a4825a802f) (w 0x2042e380bb03f2 0xb3c09f81a3018a 0x14740d0838b05b6 0x64001835505be)) (q (w 0xe00a80130356 0xb1c0b582690289 0xa3c054810b0252 0xd7c00980370006) (w 0x23c0044003802e 0x4c066803f0006 0xcc1e74003802e 0x1dc00081cf0046))))) (q (q (q (q (w 0x4c00180a1019a 0x4c066805b002a 0xc01140098006 0x108a001c0090272) (w 0xf1c20d8289011a 0x4c00180cd0142 0xc00980cd083a 0x65c16e80948007)) (q (w 0x5402e80e7005a 0x2600a81250006 0x28c00d811300a1 0x44414880670506) (w 0xfc004807704ba 0xa004c0150006 0x1a421b40138146 0xf6c01c40178826))) (q (q (w 0x120403f83a68033 0x17c20b401b87aa 0x6400d804106e6 0xc00a809d0002) (w 0x6a000c03f002e 0x414880510016 0xa005c0130012 0x2c01a4017813a)) (q (w 0x4c01d80010522 0x600b8009007e 0x73c0a6812900c9 0xec0008003013a) (w 0x10c23240018026 0x9401184750902 0x13240eb805500f2 0x1400e807d0b5a)))) (q (q (q (w 0x2240b08179008a 0x56c26d80b90116 0x4097806301f2 0xa000c003002a) (w 0x774000c001014a 0x1600380008007 0x2003c1db0001 0x440004009801a)) (q (w 0x3602c80008017 0xa7401e808f0855 0x55c068812308a6 0x115420a82d70126) (w 0x3c1a0817500ae 0x1114225800d0712 0x2400380030002 0x3401180050016))) (w 0x1f80010896 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u125 := (R u127 (R u117 (R u93 Z3165 93) 117) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576098 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1827 98),(R (R Z4024 u87 87) u109 109),(R u65 Z24 65)⟩,⟨Z615,(R Z2299 u173 173),(R Z4131 u109 109),Z615⟩,⟨(R u82 Z1120 82),Z2992,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1436,Z3517,Z1436,Z1436⟩⟩,⟨⟨Z139,Z2019,(R Z4044 u115 115),Z139⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z2394 63),(R Z4156 u115 115),(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R Z1231 u87 87) u120 120),(R u63 Z3031 63),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1514,(R Z3908 u109 109),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2158 98),(R Z4080 u103 103),(R u65 Z440 65)⟩,⟨(R u82 Z906 82),(R (R Z2615 u55 55) u179 179),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3127 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u63 Z1562 63),Z3938,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u79 Z543 79),Z2230,(R Z4112 u103 103),(R u79 Z543 79)⟩,⟨(R u82 Z1007 82),(R (R Z2880 u55 55) u184 184),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1394,(R u63 Z3240 63),Z1394,Z1394⟩,⟨(R u98 Z1730 98),(R Z3994 u103 103),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1840 98),(R (R Z4028 u87 87) u115 115),(R u65 Z28 65)⟩,⟨(R u93 (R u79 Z656 79) 93),Z2333,(R (R Z4137 u112 112) u120 120),(R u93 (R u79 Z656 79) 93)⟩,⟨(R (R Z1153 u55 55) u151 151),Z3003,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1446,Z3756,Z1446,Z1446⟩⟩,⟨⟨(R u65 Z221 65),Z2064,Z4049,(R u65 Z221 65)⟩,⟨(R u80 Z815 80),(R (R Z2458 u16 16) u176 176),(R Z4164 u120 120),(R u80 Z815 80)⟩,⟨Z1265,Z3071,Z1265,Z1265⟩,⟨(R u93 Z1529 93),Z3917,(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2191 u171 171),Z4090,(R u65 Z449 65)⟩,⟨(R u82 Z912 82),Z2693,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1341,(R Z3198 u190 190),Z1341,Z1341⟩,⟨(R (R Z1629 u16 16) u160 160),Z3946,(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩,⟨⟨Z548,Z2242,Z4117,Z548⟩,⟨(R u82 Z1012 82),Z2912,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1401,(R u63 Z3266 63),Z1401,Z1401⟩,⟨(R u98 Z1736 98),(R Z4006 u115 115),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1905,(R Z4033 u87 87),(R u65 Z32 65)⟩,⟨(R u80 Z709 80),Z2375,(R Z4142 u115 115),(R u80 Z709 80)⟩,⟨Z1184,Z3016,Z1184,Z1184⟩,⟨(R u93 Z1490 93),Z3866,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨(R Z298 u66 66),(R Z2112 u109 109),(R Z4069 u109 109),(R Z298 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2488,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1277,Z3113,Z1277,Z1277⟩,⟨(R u93 Z1535 93),Z3925,(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩,⟨⟨(R Z507 u66 66),Z2198,Z4098,(R Z507 u66 66)⟩,⟨Z935,(R u117 Z2733 117),Z935,Z935⟩,⟨Z1369,(R (R Z3225 u125 125) u128 128),Z1369,Z1369⟩,⟨(R u80 Z1649 80),(R Z3957 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩,⟨⟨(R u79 Z555 79),Z2258,Z4122,(R u79 Z555 79)⟩,⟨(R u117 (R u93 Z1058 93) 117),Z2948,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1423,(R u63 Z3270 63),Z1423,Z1423⟩,⟨(R u98 Z1742 98),Z4014,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1948 98),Z4039,(R u65 Z127 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2379 u109 109) u112 112),Z4150,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1192,(R u63 Z3024 63),Z1192,Z1192⟩,⟨(R (R u93 Z1498 93) u125 125),Z3901,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2151 98),(R Z4075 u120 120),(R u79 Z331 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2577 82) 98),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1319 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1542,(R Z3930 u109 109),Z1542,Z1542⟩⟩,⟨⟨Z522,(R (R Z2221 u111 111) u123 123),(R (R Z4105 u103 103) u112 112),Z522⟩,⟨(R u82 Z997 82),(R Z2778 u53 53),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3232 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3982 u87 87),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u80 Z597 80),(R Z2271 u112 112),(R Z4126 u109 109),(R u80 Z597 80)⟩,⟨(R u82 Z1107 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1428,(R u63 Z3274 63),Z1428,Z1428⟩,⟨Z1781,(R Z4020 u87 87),Z1781,Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1828 98),(R (R Z4025 u87 87) u112 112),(R u65 Z25 65)⟩,⟨Z618,Z2329,(R Z4132 u109 109),Z618⟩,⟨(R u82 Z1121 82),Z2995,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1438,Z3635,Z1438,Z1438⟩⟩,⟨⟨Z186,Z2020,(R Z4046 u120 120),Z186⟩,⟨(R u80 (R u79 Z808 79) 80),(R u63 Z2396 63),(R Z4157 u115 115),(R u80 (R u79 Z808 79) 80)⟩,⟨Z1235,(R u63 Z3035 63),Z1235,Z1235⟩,⟨Z1516,(R Z3909 u112 112),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2160 98),Z4082,(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R (R Z2619 u55 55) u179 179),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1331 82),(R u63 Z3136 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u63 Z1571 63),Z3939,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z544 79),Z2233,(R Z4113 u103 103),(R u79 Z544 79)⟩,⟨(R u82 Z1009 82),(R (R Z2881 u55 55) u184 184),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1395,(R u63 Z3243 63),Z1395,Z1395⟩,⟨(R u98 Z1731 98),Z3996,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1852,(R (R Z4030 u87 87) u120 120),(R u65 Z29 65)⟩,⟨(R u93 (R u79 Z658 79) 93),Z2339,(R Z4138 u112 112),(R u93 (R u79 Z658 79) 93)⟩,⟨(R (R Z1154 u55 55) u151 151),Z3004,(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨(R u93 Z1478 93),Z3773,(R u93 Z1478 93),(R u93 Z1478 93)⟩⟩,⟨⟨(R u65 Z227 65),Z2076,Z4066,(R u65 Z227 65)⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z2459 u16 16) u176 176),Z4165,(R (R u80 Z829 80) u112 112)⟩,⟨(R u93 Z1268 93),(R Z3092 u188 188),(R u93 Z1268 93),(R u93 Z1268 93)⟩,⟨(R u93 Z1530 93),Z3921,(R u93 Z1530 93),(R u93 Z1530 93)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2193 u171 171),(R Z4092 u115 115),(R u65 Z450 65)⟩,⟨(R u82 Z914 82),(R (R Z2696 u115 115) u120 120),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1363 u155 155),(R Z3200 u190 190),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R (R Z1630 u16 16) u160 160),Z3950,(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩,⟨⟨(R u79 Z550 79),Z2252,(R Z4118 u115 115),(R u79 Z550 79)⟩,⟨Z1023,(R Z2935 u185 185),Z1023,Z1023⟩,⟨Z1404,(R u63 Z3267 63),Z1404,Z1404⟩,⟨(R u98 Z1737 98),(R Z4009 u120 120),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 Z1922 34),Z4035,(R (R u65 Z34 65) u66 66)⟩,⟨(R u80 Z713 80),(R (R Z2376 u109 109) u112 112),(R Z4145 u120 120),(R u80 Z713 80)⟩,⟨Z1187,Z3017,Z1187,Z1187⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),Z3895,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩⟩,⟨⟨Z300,(R Z2115 u109 109),(R Z4070 u112 112),Z300⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2513 u53 53),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u93 Z1280 93),Z3117,(R u93 Z1280 93),(R u93 Z1280 93)⟩,⟨(R u93 Z1536 93),Z3927,(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩,⟨⟨(R Z510 u66 66),Z2200,Z4100,(R Z510 u66 66)⟩,⟨Z951,(R u119 (R u117 Z2739 117) 119),Z951,Z951⟩,⟨Z1370,(R (R Z3226 u125 125) u128 128),Z1370,Z1370⟩,⟨(R (R Z1654 u95 95) u128 128),Z3958,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z2259,Z4123,(R u79 Z556 79)⟩,⟨(R u117 (R u93 Z1069 93) 117),Z2958,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1424,(R u63 Z3271 63),Z1424,Z1424⟩,⟨(R u98 (R Z1745 u66 66) 98),Z4016,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1949 98),(R Z4040 u109 109),(R u65 Z128 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u63 Z2385 63),Z4152,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1202,(R u63 Z3025 63),Z1202,Z1202⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z3903,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u98 Z2152 98),Z4076,(R (R Z349 u87 87) u103 103)⟩,⟨(R u82 Z901 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u82 Z1322 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1546,(R Z3931 u112 112),Z1546,Z1546⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2222 u111 111) u123 123),(R (R Z4108 u103 103) u115 115),(R u79 Z539 79)⟩,⟨(R u82 Z998 82),(R u117 Z2787 117),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3233 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3984,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u80 Z604 80),(R Z2275 u112 112),(R (R Z4127 u109 109) u115 115),(R u80 Z604 80)⟩,⟨(R u82 Z1109 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1429,Z3328,Z1429,Z1429⟩,⟨(R (R Z1795 u103 103) u115 115),(R Z4021 u87 87),(R (R Z1795 u103 103) u115 115),(R (R Z1795 u103 103) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1836 98),(R Z4026 u87 87),(R u65 Z26 65)⟩,⟨(R u93 (R u79 Z647 79) 93),Z2330,(R Z4134 u112 112),(R u93 (R u79 Z647 79) 93)⟩,⟨Z1126,Z2997,Z1126,Z1126⟩,⟨Z1441,Z3639,Z1441,Z1441⟩⟩,⟨⟨(R Z193 u66 66),Z2021,Z4047,(R Z193 u66 66)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u63 Z2399 63),(R Z4162 u120 120),(R u80 (R u79 Z809 79) 80)⟩,⟨(R u93 Z1262 93),(R u63 Z3036 63),(R u93 Z1262 93),(R u93 Z1262 93)⟩,⟨(R u93 Z1527 93),(R Z3914 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2161 98),(R Z4084 u109 109),(R u65 Z446 65)⟩,⟨(R u82 Z909 82),Z2647,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u82 Z1332 82),Z3177,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1606,(R Z3943 u87 87),Z1606,Z1606⟩⟩,⟨⟨(R u79 Z545 79),Z2235,(R Z4114 u109 109),(R u79 Z545 79)⟩,⟨(R u82 Z1010 82),(R (R Z2883 u55 55) u184 184),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1399,(R u63 Z3246 63),Z1399,Z1399⟩,⟨(R u98 Z1732 98),(R Z3998 u109 109),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u117 Z1888 117),(R Z4031 u87 87),(R u65 Z30 65)⟩,⟨(R u80 Z701 80),Z2345,(R Z4139 u112 112),(R u80 Z701 80)⟩,⟨(R (R Z1155 u55 55) u151 151),Z3013,(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,⟨(R u93 Z1479 93),Z3813,(R u93 Z1479 93),(R u93 Z1479 93)⟩⟩,⟨⟨(R u65 Z232 65),Z2093,(R Z4067 u103 103),(R u65 Z232 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2460 u16 16) u176 176),Z4166,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u93 Z1273 93),(R Z3094 u188 188),(R u93 Z1273 93),(R u93 Z1273 93)⟩,⟨(R u93 Z1532 93),(R Z3922 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2195 u171 171),(R Z4095 u120 120),(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u119 (R u117 Z2727 117) 119),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1366 u155 155),Z3221,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R (R Z1631 u16 16) u160 160),(R Z3951 u109 109),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩,⟨⟨(R u79 Z551 79),Z2253,(R Z4120 u120 120),(R u79 Z551 79)⟩,⟨(R (R Z1048 u29 29) u53 53),Z2946,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1413,(R u63 Z3268 63),Z1413,Z1413⟩,⟨(R u98 Z1739 98),(R Z4010 u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1936 98),Z4037,(R u65 Z125 65)⟩,⟨Z722,(R (R Z2377 u109 109) u112 112),(R Z4146 u120 120),Z722⟩,⟨Z1190,(R u63 Z3019 63),Z1190,Z1190⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),Z3896,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩⟩,⟨⟨Z310,(R u98 Z2145 98),Z4072,Z310⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2538 u115 115),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1285,(R (R Z3118 u123 123) u128 128),Z1285,Z1285⟩,⟨Z1539,(R Z3928 u103 103),Z1539,Z1539⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z2217 u111 111) u123 123),Z4102,(R Z511 u66 66)⟩,⟨(R (R Z965 u87 87) u115 115),(R (R u117 Z2751 117) u125 125),(R (R Z965 u87 87) u115 115),(R (R Z965 u87 87) u115 115)⟩,⟨Z1381,(R (R Z3227 u125 125) u128 128),Z1381,Z1381⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3959,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z557 79),Z2265,(R (R Z4124 u109 109) u112 112),(R u79 Z557 79)⟩,⟨(R u18 Z1089 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1425,(R u63 Z3272 63),Z1425,Z1425⟩,⟨Z1746,(R Z4017 u87 87),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1983 u55 55) u167 167),(R Z4041 u112 112),(R u65 Z129 65)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u63 Z2388 63),(R (R Z4154 u115 115) u120 120),(R u80 (R u79 Z804 79) 80)⟩,⟨Z1222,(R u63 Z3029 63),Z1222,Z1222⟩,⟨Z1500,(R Z3906 u103 103),Z1500,Z1500⟩⟩,⟨⟨Z402,(R u98 Z2154 98),Z4077,Z402⟩,⟨(R u82 Z902 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u82 Z1323 82),(R Z3123 u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1552,(R Z3936 u120 120),Z1552,Z1552⟩⟩,⟨⟨Z541,Z2223,(R (R Z4110 u103 103) u120 120),Z541⟩,⟨(R u82 Z999 82),(R u117 Z2788 117),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3236 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3988,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u80 Z610 80),Z2282,(R (R Z4129 u109 109) u120 120),(R u80 Z610 80)⟩,⟨(R u82 Z1113 82),Z2965,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1430,Z3488,Z1430,Z1430⟩,⟨Z1799,(R (R Z4022 u87 87) u103 103),Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1839 98),(R Z4027 u87 87),(R u65 Z27 65)⟩,⟨(R u93 Z652 93),Z2332,(R (R Z4135 u112 112) u115 115),(R u93 Z652 93)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2998,(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,⟨Z1444,Z3641,Z1444,Z1444⟩⟩,⟨⟨(R u1 Z206 1),Z2031,Z4048,(R u1 Z206 1)⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z2456 u176 176),(R Z4163 u120 120),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1264,(R u63 Z3037 63),Z1264,Z1264⟩,⟨(R u93 Z1528 93),Z3916,(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩,⟨⟨(R u65 Z447 65),Z2170,(R Z4086 u112 112),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2652,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1337,Z3187,Z1337,Z1337⟩,⟨(R Z1628 u160 160),Z3944,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨Z547,Z2240,(R Z4115 u112 112),Z547⟩,⟨(R u82 Z1011 82),(R (R Z2884 u55 55) u184 184),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1400,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z1400,Z1400⟩,⟨(R u98 Z1735 98),(R Z4000 u112 112),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1900 u103 103) u109 109),(R Z4032 u87 87),(R u65 Z31 65)⟩,⟨Z707,Z2374,(R Z4140 u112 112),Z707⟩,⟨Z1182,Z3015,Z1182,Z1182⟩,⟨(R u93 Z1481 93),Z3854,(R u93 Z1481 93),(R u93 Z1481 93)⟩⟩,⟨⟨(R u65 Z238 65),Z2106,Z4068,(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2461 u16 16) u176 176),Z4167,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u93 Z1274 93),(R Z3096 u188 188),(R u93 Z1274 93),(R u93 Z1274 93)⟩,⟨(R u93 Z1533 93),Z3923,(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩,⟨⟨Z455,(R Z2196 u171 171),(R Z4096 u120 120),Z455⟩,⟨Z917,(R u119 (R u117 Z2730 117) 119),Z917,Z917⟩,⟨(R Z1367 u155 155),(R (R Z3224 u125 125) u128 128),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u80 Z1644 80),(R Z3952 u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩,⟨⟨Z554,Z2257,Z4121,Z554⟩,⟨(R u93 Z1057 93),Z2947,(R u93 Z1057 93),(R u93 Z1057 93)⟩,⟨Z1421,(R u63 Z3269 63),Z1421,Z1421⟩,⟨(R u98 Z1740 98),Z4012,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1942 98),(R Z4038 u103 103),(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2378 u109 109) u112 112),Z4148,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1191,(R u63 Z3023 63),Z1191,Z1191⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z3900 u87 87),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2148 98),(R Z4073 u115 115),(R u79 Z328 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u18 Z2551 18) 34),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1316 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1541,Z3929,Z1541,Z1541⟩⟩,⟨⟨Z512,(R (R Z2219 u111 111) u123 123),(R (R Z4104 u103 103) u109 109),Z512⟩,⟨(R (R Z966 u87 87) u115 115),Z2753,(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,⟨(R Z1388 u95 95),(R Z3229 u128 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3960,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z558,Z2269,(R Z4125 u109 109),Z558⟩,⟨(R u82 Z1103 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1427,(R u63 Z3273 63),Z1427,Z1427⟩,⟨Z1763,(R Z4019 u87 87),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2016,Z4043,(R u65 Z130 65)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u63 Z2390 63),(R Z4155 u115 115),(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R Z1230 u87 87) u120 120),(R u63 Z3030 63),(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z1512,Z3907,Z1512,Z1512⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2157 98),Z4078,(R u65 Z437 65)⟩,⟨(R u82 Z903 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u82 Z1325 82),(R u63 Z3125 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u63 Z1560 63),Z3937,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z542,Z2229,(R Z4111 u103 103),Z542⟩,⟨(R u82 Z1000 82),(R u117 Z2789 117),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3237 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3992,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z611,(R Z2297 u173 173),(R Z4130 u109 109),Z611⟩,⟨(R u82 Z1115 82),Z2966,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1433,Z3496,Z1433,Z1433⟩,⟨(R u98 Z1826 98),(R Z4023 u87 87),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
