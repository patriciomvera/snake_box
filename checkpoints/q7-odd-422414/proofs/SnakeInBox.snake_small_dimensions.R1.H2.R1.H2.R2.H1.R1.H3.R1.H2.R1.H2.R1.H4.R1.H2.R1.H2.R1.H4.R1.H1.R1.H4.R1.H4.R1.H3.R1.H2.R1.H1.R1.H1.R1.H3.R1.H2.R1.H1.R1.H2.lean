import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16643981414) (lf 155659) (lf 155659)) (lf 4058562945784431820814) (lf 14295916693) (lf 1007711)) (node (lf 11745222791) (lf 1499191) (lf 68725987057755) (lf 9663922192)) (node (lf 972878684850651272) (lf 12617973936) (lf 1908841) (lf 16241279006)) (node (lf 30239724216359) (lf 14832738507) (lf 1085497268139327664) (lf 133053390143546))) (node (node (lf 4765048839) (lf 11879702701) (lf 119311441649815) (lf 3350935)) (node (lf 3422724115) (lf 66524279021593) (lf 995415378645057692) (lf 85772107743256)) (node (lf 120409073868939) (lf 1679555) (lf 67627280850987) (lf 835619)) (node (lf 15637749927) (lf 1712209) (lf 68727597867093) (lf 16107724912))) (node (node (lf 92919001391241) (lf 63225610018867) (lf 119311441764505) (lf 3277107)) (node (lf 99516339658901) (lf 4501284810151336230938) (lf 4722803383716721393696) (lf 10201563160)) (node (lf 990895282651873428) (lf 5436416071) (lf 68726792478765) (lf 11677769774)) (node (lf 90068884532266470469812234) (lf 123709085556881) (lf 66528306077753) (lf 123159932829786))) (node (node (lf 24740957921293) (lf 1482805) (lf 4501428942933745877018) (lf 3162451)) (node (lf 1253401) (lf 68723570745373) (lf 827491) (lf 10469998620)) (node (lf 811043) (lf 8560262142083443769480) (lf 1974385) (lf 12214648886)) (node (lf 7315365933) (lf 133605361377491) (lf 8255332443) (lf 15033401440)))) (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 16443482325) (lf 778303)) (node (lf 97316511015053) (lf 279253966913847318) (lf 68725987057741) (lf 102264245534736)) (node (lf 50029859676187) (lf 1507504) (lf 66527500754985) (lf 11678277678)) (node (lf 56628540137479) (lf 14027432077) (lf 549502933931933778) (lf 14362894422))) (node (node (lf 13355786375) (lf 132503030849705) (lf 972895731106496662) (lf 3326229)) (node (lf 10403094675) (lf 12416639129) (lf 6510338079) (lf 100065759117336)) (node (lf 1286173) (lf 1876169) (lf 4501501009324950503466) (lf 16107462768)) (node (lf 12416524425) (lf 53331750363153) (lf 1117027414004498644) (lf 1015875))) (node (node (lf 900812294652502150) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3326265)) (node (lf 30238650343447) (lf 103916399648923) (lf 123709890961617) (lf 100066027552796)) (node (lf 18144022470673) (lf 5436416009) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 102815948431499) (lf 8855446076609772716176) (lf 576527279736946744) (lf 128657491050586))) (node (node (lf 112710479126669) (lf 4094107701) (lf 121510733439131) (lf 3309923)) (node (lf 84122774184073) (lf 103916399665309) (lf 1876195) (lf 12214255646)) (node (lf 1859747) (lf 14698520779) (lf 4722875450107926216784) (lf 136351656640566)) (node (lf 15906218155) (lf 8929188018558074372242) (lf 8255135803) (lf 15705350250)))) (node (node (node (node (lf 1335435) (lf 16107143280) (lf 1335435) (lf 1335435)) (lf 96218677297294) (lf 1761367) (lf 8658067553)) (node (lf 114910844559501) (lf 12282388647) (lf 123709890978005) (lf 123154966773776)) (node (lf 50029859659787) (lf 680003) (lf 136905372803241) (lf 1597603)) (node (lf 100617059360903) (lf 14027415695) (lf 16443662547) (lf 827459))) (node (node (lf 11208417415) (lf 16174686381) (lf 66526963769431) (lf 3309861)) (node (lf 14161207443) (lf 136901614280857) (lf 1843297) (lf 119856968712216)) (node (lf 86322065875085) (lf 1026937276964864194) (lf 129207851638955) (lf 1335420)) (node (lf 1400875) (lf 14027432081) (lf 2040051) (lf 14362124374))) (node (node (lf 10403029131) (lf 133602810945683) (lf 136904298930377) (lf 3260741)) (node (lf 100615582834835) (lf 103366643826858) (lf 15101264080) (lf 119857237147676)) (node (lf 53328528793617) (lf 15638012103) (lf 1067481769849749676) (lf 102266795671606)) (node (lf 129205167022219) (lf 63228026200147) (lf 16712016057) (lf 14630748250))) (node (node (lf 1171471) (lf 12685058227) (lf 990912328639266970) (lf 3342701)) (node (lf 101715094446217) (lf 851282596235411612) (lf 61029942616135) (lf 14362001438)) (node (lf 1417385) (lf 14698504331) (lf 132507057856721) (lf 117660227125306)) (node (lf 12684992653) (lf 5704933397) (lf 4722929499901061333052) (lf 16242221170)))) (node (node (node (lf 873787397950750854) (lf 26941189333009) (lf 423386749323493398) (lf 3162371)) (node (lf 936845489248256140) (lf 66524279136309) (lf 121510733389981) (lf 131951059927056)) (node (lf 102814874558603) (lf 1728707) (lf 1117020815994978472) (lf 15033172003)) (node (lf 7046766601) (lf 114362766901390) (lf 16309182643) (lf 1597542))) (node (node (lf 40133852274697) (lf 16174686353) (lf 66526963769417) (lf 3162411)) (node (lf 7748434236364146507923) (lf 9150418326558640242840) (lf 53332555800657) (lf 128653061865496)) (node (lf 121508719730837) (lf 14430052551) (lf 129207784521898) (lf 13087653934)) (node (lf 58827831894059) (lf 16175079633) (lf 1990839) (lf 131955757547606))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3293511)) (node (lf 819738705199775878) (lf 1548349) (lf 106993846205060452603936802) (lf 128653330300956)) (node (lf 53328528744465) (lf 14027399305) (lf 7584210991) (lf 119858981978166)) (node (lf 8633913990596238000266) (lf 118211795902611) (lf 8389615723) (lf 128657893703776))) (node (node (lf 9731956875) (lf 16443187381) (lf 120410617757850) (lf 3187075)) (node (lf 972861642219094152) (lf 4228309039) (lf 495453140528414790) (lf 1875998)) (node (lf 1876141) (lf 6241755211) (lf 132506990739664) (lf 15369453626)) (node (lf 61026184060967) (lf 7852433429) (lf 1056879) (lf 1876092))))) (node (node (node (node (node (lf 548875) (lf 1015910) (lf 548875) (lf 548875)) (lf 4058562945234340462606) (lf 14832836821) (lf 1007679)) (node (lf 783705509597364358) (lf 30239992635415) (lf 53332555816989) (lf 10939924496)) (node (lf 1269787) (lf 12617973936) (lf 66528037642343) (lf 16643981342)) (node (lf 56628540153895) (lf 15906480331) (lf 1990771) (lf 136351925076026))) (node (node (lf 9597689991) (lf 97318524526737) (lf 14430134471) (lf 3178773)) (node (lf 5570224147) (lf 11511308765289616048152) (lf 1008927826794610844) (lf 10200793112)) (node (lf 837755303000948874) (lf 1745091) (lf 59930564976683) (lf 1335398)) (node (lf 12416589993) (lf 62128917192781) (lf 68727597867061) (lf 16241942642))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 123709622509769) (lf 3309875)) (node (lf 117108525703317) (lf 4501284810151336165402) (lf 4722803383716721328160) (lf 10469228572)) (node (lf 990895282651873420) (lf 5973286983) (lf 68727060930637) (lf 15369355310)) (node (lf 102816082665643) (lf 132506252353737) (lf 576527280542384216) (lf 14630559834))) (node (node (lf 42333143965709) (lf 3825639475) (lf 4501428942933745811482) (lf 3277139)) (node (lf 48932092846103) (lf 12685107381) (lf 860261) (lf 286750)) (node (lf 1368227) (lf 1663051) (lf 62129856946257) (lf 128655075131446)) (node (lf 11879686315) (lf 120410953375891) (lf 8255332411) (lf 835685)))) (node (node (node (node (lf 1335431) (lf 15704490090) (lf 1335431) (lf 1335431)) (lf 96768768688294) (lf 14832803989) (lf 576527829895462974)) (node (lf 97316511015049) (lf 279253416822489110) (lf 53332555702301) (lf 13087408144)) (node (lf 50031738724379) (lf 1597507) (lf 66528037642281) (lf 12215148598)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 549502933931933746) (lf 14631329882))) (node (node (lf 10134610055) (lf 11879702673) (lf 1777753) (lf 3178789)) (node (lf 12013707411) (lf 16711622839) (lf 6376087639) (lf 102264782405656)) (node (lf 3394471143134332141588) (lf 1745101) (lf 4501501008774590709802) (lf 16241279011)) (node (lf 15637881001) (lf 62128917192721) (lf 1117027414004498612) (lf 1597564))) (node (node (lf 2885787659) (lf 102816619602099) (lf 136904298930389) (lf 3350935)) (node (lf 47830836387863) (lf 103916399583387) (lf 123709823844560) (lf 102265050841116)) (node (lf 53328528793629) (lf 7047028745) (lf 132507057873101) (lf 133052584837166)) (node (lf 129205167038635) (lf 1728595) (lf 16712114409) (lf 131956025983066))) (node (node (lf 112711552966797) (lf 3825639445) (lf 121510733373595) (lf 3342691)) (node (lf 101715094462613) (lf 103916399599773) (lf 1908965) (lf 12482723870)) (node (lf 10773348927599370633250) (lf 15772262603) (lf 4722875450107926216752) (lf 12214829110)) (node (lf 12685025453) (lf 8929206034056095482002) (lf 68727329366077) (lf 16107044965)))) (node (node (node (node (lf 1597579) (lf 136355683172466) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 52232775721031) (lf 8658034801)) (node (lf 114910844559497) (lf 828762948696850582) (lf 123709890977997) (lf 15369109520)) (node (lf 50031738740763) (lf 811075) (lf 132506789159081) (lf 14362001443)) (node (lf 819747502366670982) (lf 14027382927) (lf 16443662515) (lf 1876035))) (node (node (lf 13355901063) (lf 11879653521) (lf 53332287348761) (lf 3326245)) (node (lf 12013756563) (lf 12416524441) (lf 53332690051161) (lf 123155503644696)) (node (lf 103914386186389) (lf 1630279) (lf 129758144512202) (lf 100067235512366)) (node (lf 32438747504683) (lf 15101206729) (lf 2040023) (lf 15369683030))) (node (node (lf 11476770955) (lf 102816619585683) (lf 123709622395033) (lf 3293509)) (node (lf 118207768879251) (lf 103366643826842) (lf 123709823844560) (lf 123155772080156)) (node (lf 18143888220177) (lf 13490512009) (lf 1080994217999302828) (lf 12214362166)) (node (lf 6862972516324592599178) (lf 63228026216531) (lf 16711884985) (lf 15033213024))) (node (node (lf 25840603766799) (lf 12148170901) (lf 120960977617050) (lf 3285391)) (node (lf 119309428007061) (lf 4228341815) (lf 57731273252903) (lf 14630469662)) (node (lf 1482921) (lf 15772246155) (lf 132507057856689) (lf 119859250413626)) (node (lf 15906349229) (lf 6241853525) (lf 4722929499901061201980) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 62125695688745) (lf 423386199232135190) (lf 3187075)) (node (lf 936845489248256136) (lf 31339772715033) (lf 123709890928797) (lf 133050571571216)) (node (lf 120407060603019) (lf 1859779) (lf 1925227) (lf 15033720928)) (node (lf 11879653543) (lf 13960298638) (lf 1099011914909499570) (lf 15704342595))) (node (node (lf 84122371432583) (lf 8855234388183685070992) (lf 66526963769369) (lf 3326251)) (node (lf 10182981059645284720658) (lf 1531963) (lf 53332555800609) (lf 131951596797976)) (node (lf 121508719730829) (lf 13490512007) (lf 1941613) (lf 117659421818926)) (node (lf 58827026554891) (lf 15101206673) (lf 1761463) (lf 133055269191766))) (node (node (lf 11476885643) (lf 8929061901273753084066) (lf 9150562459341049888920) (lf 3342663)) (node (lf 963870386017198226) (lf 68723570860085) (lf 106994141370980030466244642) (lf 131951865233436)) (node (lf 319523) (lf 15638143177) (lf 7449960551) (lf 123157516910646)) (node (lf 3288703019) (lf 133605361361107) (lf 8389615707) (lf 131956428636256))) (node (node (lf 9731956871) (lf 12685058197) (lf 1810525) (lf 3219847)) (node (lf 972878684850667668) (lf 4228309023) (lf 495453140528414758) (lf 835614)) (node (lf 1876149) (lf 6241787981) (lf 132506990739632) (lf 12483084346)) (node (lf 61026049810471) (lf 14564368595) (lf 1056863) (lf 15704342630))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131957099724906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 16443449557) (lf 909407)) (node (lf 1187857) (lf 279253966913945638) (lf 68725718605853) (lf 95667175669776)) (node (lf 17044376608787) (lf 1540280) (lf 62129454243913) (lf 1015838)) (node (lf 30239724199943) (lf 14832771277) (lf 67627817787443) (lf 12483264570))) (node (node (lf 10134560903) (lf 132503030849709) (lf 14430134423) (lf 3277077)) (node (lf 5570453523) (lf 12416639157) (lf 6510338139) (lf 10939990040)) (node (lf 981870491076804746) (lf 1679561) (lf 4501501009324950700106) (lf 15704342563)) (node (lf 11879653513) (lf 53331750395921) (lf 112434676543674628493180980) (lf 16643981379))) (node (node (lf 110512261177481) (lf 63225878470707) (lf 136904298930391) (lf 3211577)) (node (lf 954862087519248530) (lf 4501284809600976371738) (lf 4722803383716452892704) (lf 10940022812)) (node (lf 990895282651824268) (lf 7047028807) (lf 68727060930605) (lf 11677777966)) (node (lf 96218878664843) (lf 123709085524113) (lf 576527280542384184) (lf 15369715802))) (node (node (lf 86321394720907) (lf 3557187605) (lf 4501428942383386017818) (lf 3244381)) (node (lf 3246879176145877778452) (lf 12685107373) (lf 893029) (lf 1335326)) (node (lf 1400995) (lf 12175256454401242972170) (lf 62129856913489) (lf 131953610063926)) (node (lf 12684992683) (lf 133605361344659) (lf 8255266907) (lf 1876070)))) (node (node (node (node (lf 1597575) (lf 133057014022256) (lf 1597575) (lf 1597575)) (lf 96768768688270) (lf 16443416725) (lf 8658067577)) (node (lf 114910844559503) (lf 12416639155) (lf 68725987057693) (lf 117657408552976)) (node (lf 32437673615379) (lf 581699) (lf 108807456308923179341512744) (lf 12483584058)) (node (lf 100617059377319) (lf 14832738445) (lf 549502933931802674) (lf 15033172035))) (node (node (lf 11208351879) (lf 16174686383) (lf 53332287348821) (lf 3195173)) (node (lf 10403111059) (lf 12416622745) (lf 6376087583) (lf 13087473688)) (node (lf 3394471143134332141580) (lf 1876173) (lf 130307900334283) (lf 16241680498)) (node (lf 15637749897) (lf 15101206733) (lf 1103514964915290292) (lf 119861129461846))) (node (node (lf 5033517067) (lf 102816485367955) (lf 123709622493337) (lf 3178821)) (node (lf 47832447000599) (lf 102816351084699) (lf 15101296856) (lf 13087506460)) (node (lf 18144022437905) (lf 14027399367) (lf 132507057873069) (lf 136351119769646)) (node (lf 102816082649227) (lf 50033618231379) (lf 16712114361) (lf 133055537627226))) (node (node (lf 918828891648401546) (lf 7852204085) (lf 120410684874907) (lf 3309929)) (node (lf 101715094462601) (lf 12685058205) (lf 1941733) (lf 548894)) (node (lf 1384611) (lf 129207314784459) (lf 4722875450107926020144) (lf 12482797626)) (node (lf 11879686285) (lf 1744981) (lf 68727329235005) (lf 16108003440)))) (node (node (node (node (lf 1335443) (lf 16241361010) (lf 1335443) (lf 1335443)) (lf 26941189365777) (lf 423386749323591750) (lf 8658034785)) (node (lf 792713258540826760) (lf 1515577) (lf 123709890977949) (lf 9664512016)) (node (lf 102814874558611) (lf 1630403) (lf 1117024664621449384) (lf 14362632278)) (node (lf 1384489) (lf 13624729743) (lf 16309313747) (lf 1876163))) (node (node (lf 13356032135) (lf 16174686377) (lf 66526426882073) (lf 3309863)) (node (lf 14161240211) (lf 16711622825) (lf 53332690051153) (lf 15369175064)) (node (lf 103914386186381) (lf 56630687883271) (lf 129758144512170) (lf 102266258800686)) (node (lf 58827026571307) (lf 16174948553) (lf 2039991) (lf 14362132566))) (node (node (lf 10403045515) (lf 133603213631667) (lf 136904298930329) (lf 3342661)) (node (lf 100615582834823) (lf 103366643761306) (lf 1859683) (lf 15369207836)) (node (lf 53328528777241) (lf 14564335817) (lf 7584211051) (lf 13087719478)) (node (lf 8633913991695816810658) (lf 102158438020455122562727954) (lf 1121530463204868280) (lf 15369764960))) (node (node (lf 25840603750411) (lf 12685090997) (lf 120960977551514) (lf 3309941)) (node (lf 119309428007049) (lf 4228341807) (lf 61029808365639) (lf 15033171998)) (node (lf 1876137) (lf 129207314768011) (lf 132507057660081) (lf 123157785346106)) (node (lf 1433647) (lf 7852499029) (lf 4722929499900524331068) (lf 16644874360)))) (node (node (node (lf 2617319431) (lf 62125695688721) (lf 14564384979) (lf 3285391)) (node (lf 936845489248239752) (lf 66524279136297) (lf 123709890863261) (lf 136349106503696)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 61030211084363) (lf 1876003)) (node (lf 12416524455) (lf 13960265870) (lf 2007157) (lf 15705071722))) (node (node (lf 92919001325703) (lf 1466419) (lf 66526426767385) (lf 3326257)) (node (lf 10182981059645553156114) (lf 67623924949035) (lf 53332555735073) (lf 133051108442136)) (node (lf 846763051944411276) (lf 14430036103) (lf 68727060930667) (lf 119858445107246)) (node (lf 90067113590792198824411146) (lf 16174948497) (lf 136355683942582) (lf 136353804124246))) (node (node (lf 13624369291) (lf 8929043885775664726162) (lf 1794139) (lf 3162443)) (node (lf 963870386017198214) (lf 68723570860077) (lf 1053967672365564066) (lf 133051376877596)) (node (lf 352291) (lf 14564270217) (lf 7449960495) (lf 12214640694)) (node (lf 3020251149) (lf 120410819158163) (lf 8389615675) (lf 133055940280416))) (node (node (lf 11745239183) (lf 16443220149) (lf 53332555817045) (lf 83572547584016)) (node (lf 7969822186296669536392) (lf 4228243487) (lf 495453140528185382) (lf 15704342558)) (node (lf 1026919682631073954) (lf 7315529805) (lf 132506990543024) (lf 128655343566906)) (node (lf 4058562945784431853606) (lf 14832804051) (lf 1056831) (lf 16107044966))))) (node (node (node (node (node (lf 1138823) (lf 133056611369066) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 14564368533) (lf 909375)) (node (lf 2951695242168969052168) (lf 279253966913945622) (lf 68725987057749) (lf 100065222246416)) (node (lf 32437673631771) (lf 1540272) (lf 62129454243881) (lf 11677319203)) (node (lf 56628540203047) (lf 15906513101) (lf 64329148424243) (lf 14362001475))) (node (node (lf 11208302727) (lf 11879702697) (lf 14430036119) (lf 3293461)) (node (lf 10134659219) (lf 12416639145) (lf 6510338135) (lf 95667712540696)) (node (lf 981886983751221386) (lf 1745097) (lf 4501501009324950700074) (lf 15704809578)) (node (lf 15637815465) (lf 62128917192777) (lf 134706483601589) (lf 16644595832))) (node (node (lf 900812294115631238) (lf 63225610002451) (lf 123709622509721) (lf 3277113)) (node (lf 1237015) (lf 103916399648939) (lf 4722803382616941264928) (lf 95667980976156)) (node (lf 18144022470681) (lf 7047094345) (lf 68726792233005) (lf 128654538260526)) (node (lf 129204361732267) (lf 132506252353681) (lf 576527280542253112) (lf 14630568026))) (node (node (lf 95118293082253) (lf 7852171315) (lf 121510733439179) (lf 3318163)) (node (lf 3246879176145877778440) (lf 12685107357) (lf 958565) (lf 11677319198)) (node (lf 1466531) (lf 12175328511995280900106) (lf 62129722695761) (lf 133053121708086)) (node (lf 11611234445) (lf 8043744303020015894674) (lf 8255266875) (lf 15704342629)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 96768768655502) (lf 9003002018649834406036) (lf 8658067569)) (node (lf 97316510998665) (lf 12416639143) (lf 105181121517887267174711324) (lf 119856431841296)) (node (lf 32437673615371) (lf 614467) (lf 136905372803273) (lf 1335363)) (node (lf 96218610196615) (lf 14027415751) (lf 549502383035138098) (lf 15033983072))) (node (node (lf 13355835527) (lf 11879686289) (lf 53332287348809) (lf 3260709)) (node (lf 12013723795) (lf 16711622837) (lf 6376054815) (lf 117657945423896)) (node (lf 3394471143134332092428) (lf 1876181) (lf 130307900137643) (lf 16644333688)) (node (lf 8560118009301034123400) (lf 16174948557) (lf 1117027413064843444) (lf 123159664394326))) (node (node (lf 9597722763) (lf 133603213615283) (lf 136903762026649) (lf 3227973)) (node (lf 47832447049751) (lf 846779546229620890) (lf 15101296848) (lf 117658213859356)) (node (lf 53328528793625) (lf 14564270279) (lf 130307900154029) (lf 11677958190)) (node (lf 129205167055019) (lf 63227757764691) (lf 16712016089) (lf 136354072559706))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 120960977617098) (lf 3309933)) (node (lf 119309428007063) (lf 12684992669) (lf 2007269) (lf 1597470)) (node (lf 1417379) (lf 15772377291) (lf 4722875450107657584688) (lf 13087752250)) (node (lf 15906250925) (lf 6241820755) (lf 4722929499901061333084) (lf 16241279077)))) (node (node (node (node (lf 1597587) (lf 16644014200) (lf 1597587) (lf 1597587)) (lf 62125695688749) (lf 423386749323591702) (lf 8657969249)) (node (lf 936828446616682632) (lf 31339772813337) (lf 121510733455517) (lf 128652524994576)) (node (lf 120407060603027) (lf 1663171) (lf 1080992018976014504) (lf 14631067738)) (node (lf 3825541159) (lf 13960298694) (lf 16309313715) (lf 835651))) (node (node (lf 1122313) (lf 132503030800529) (lf 66526963769429) (lf 3326247)) (node (lf 14161436819) (lf 16711622809) (lf 53332690051105) (lf 10201382936)) (node (lf 103914386137229) (lf 12027736542807803314182) (lf 129758144315562) (lf 11677491246)) (node (lf 32438747488267) (lf 14027399313) (lf 1990871) (lf 128657222615126))) (node (node (lf 11476787339) (lf 133603213598867) (lf 136903761928345) (lf 3162439)) (node (lf 118207768879239) (lf 102816283967642) (lf 63229100089443) (lf 10469818396)) (node (lf 53328528777233) (lf 15638077641) (lf 7584211047) (lf 117659958689846)) (node (lf 8633859947400709554314) (lf 120410953392339) (lf 8389615731) (lf 15033221216))) (node (node (lf 25840603750407) (lf 12416622741) (lf 990912328639266970) (lf 3252619)) (node (lf 828746454143238280) (lf 4228341791) (lf 61029808136231) (lf 827422)) (node (lf 1482925) (lf 8634058123378647646346) (lf 132506789224625) (lf 12483076154)) (node (lf 26941189349415) (lf 6241820693) (lf 1056891) (lf 1015909)))) (node (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 14564384967) (lf 3326211)) (node (lf 1812111379) (lf 66524279136281) (lf 1008927827197329612) (lf 9664692240)) (node (lf 120409073868947) (lf 1646787) (lf 61030211084331) (lf 1876131)) (node (lf 11342766217) (lf 13557612686) (lf 68727597867123) (lf 16107044931))) (node (node (lf 110511187370119) (lf 32439284441139) (lf 123709622509781) (lf 3162419)) (node (lf 86321931657363) (lf 4501284810151336230954) (lf 4722803383716721393744) (lf 136349643374616)) (node (lf 990878240020267148) (lf 963880284776317062) (lf 68726792478797) (lf 123156980039726)) (node (lf 90068884478223274941366282) (lf 132506252353741) (lf 2039929) (lf 14362312790))) (node (node (lf 13624500363) (lf 8929061901273685835922) (lf 4501428942933745877066) (lf 3342667)) (node (lf 963870385950048390) (lf 68723570860061) (lf 1089996469384528034) (lf 136349911810076)) (node (lf 417827) (lf 15638012041) (lf 7449927727) (lf 15369420854)) (node (lf 7315234859) (lf 133604958691475) (lf 8255332459) (lf 136354475212896))) (node (node (lf 11745222795) (lf 9002857885867424759956) (lf 53332555817037) (lf 85771570872336)) (node (lf 972878684850667656) (lf 12685090993) (lf 495452590436827174) (lf 16107044894)) (node (lf 1368103) (lf 14027432139) (lf 132506722107568) (lf 131953878499386)) (node (lf 4058562945784431853582) (lf 16443416787) (lf 1007727) (lf 16241279078))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2066348821d0e7d 0x15643a2807d0d29 0xd54198481b8aae 0xe7c1a6839a903b) (w 0x1ff42ac8744903f 0x155c2af87489043 0x1cc0ff48219042 0x20960c384fe9047)) (q (w 0x209e3eb85030fbd 0xe6a414c43b0d6d 0x20a43eb482b8762 0x44c3ba48299002) (w 0x20be2248330905b 0x1312418c5030b85 0x44c3bd48338952 0xeac34a48358f8e))) (q (q (w 0x155c30548378ffa 0x20ee1b7846e9073 0x20f601580590031 0xe7441fc37f1039) (w 0xec41db83309083 0x21160e782109087 0xb42423c18703f9 0xccc1cf484984aa)) (q (w 0x1b9c0e786ea9097 0x213e28085c2909b 0x21461d581590989 0x214e2aa855b0ff9) (w 0x1bca420c841073d 0x1bd242ac4a50952 0x215642a87c1095a 0x6242bc1b903fd)))) (q (q (q (w 0x18fa42cc16704ae 0x9e42d7463f8cf2 0x86c285856a90b7 0x217628184fc8a17) (w 0x183442fc5030b91 0x218e137825890c3 0x20fa432c3b90af1 0x11cc26684cf07f6)) (q (w 0xab40be486788ea 0x21ae1dc84d090d3 0x21b63c487150031 0x1342437c2350611) (w 0x12a426148718786 0x21d625586f290e7 0x6243bc2f30dd5 0x1e1243cc1170236))) (q (q (w 0x1dca43dc7730bb6 0x21f63b7870d10f2 0x1c5e3c587170031 0x21f408e81150232) (w 0x1cc43d5801890fb 0x1c6c3c7801890ff 0x1dbc38680189103 0xc7431086548e1b)) (q (w 0xecc19848838c66 0x7bc18348858926 0x21a61598868910f 0xcc2417c441105d) (w 0x12bc3df4889875a 0x5c091488b8e0a 0x1c7c00c488d8026 0xc5c18c846e8e3f))))) (q (q (q (q (w 0x2246122828a911f 0x224e3aa870b0031 0x1da244ac221060d 0x225e3ad87570862) (w 0x5ac322867b0c59 0xb8c113817c8c5b 0x1d7c38587330c8b 0x1cea33dc1eb0ea2)) (q (w 0x1dc43d987150c8a 0x1cc4434464583d6 0x5f244cc2e50ff2 0x1fe4398874f0442) (w 0x1c2c17288689137 0x17ca385c7510ebe 0x1874320489d8bae 0x1d3a30ec62f0492))) (q (q (w 0x5f2317c89b044e 0xc72320c7b30e2a 0x1cc40be47158c9a 0x188431947318ff2) (w 0xdc423a462182d6 0x12bc25386f48c67 0x227e0f182d09137 0x82a450c2e50606)) (q (w 0x73c29b48a3839e 0x229e1168302914b 0x1c12454c3710031 0xf4c23048ab8c1a) (w 0x184430687de915b 0x22c61188306915f 0x9ec20581390189 0x1b9c257873a9167)))) (q (q (q (w 0xe5c02c8082916b 0xc5419f48b7873a 0x1be425787b29173 0xc5c1c083309177) (w 0x1cea45ec4cf072e 0x155c3d048bf8832 0xeb445e48c18f32 0x231605388b29187)) (q (w 0x231e37382f70e69 0x231c17e82f50dd5 0x21d643a86f09193 0x21d425784ad0f59) (w 0x1bfc2aa86fc90eb 0x1bbc25787889197 0x233e1e987c6919b 0x1f3a468c5d70c15))) (q (q (w 0x1ef2469c703095a 0x6246ac703095e 0x1bc246bc7090e72 0x236644d87af0952) (w 0x236e3eb84a90df5 0x237638084d70df9 0x12a43ee84d70fb1 0x123426348df91ba)) (q (w 0x238637a86c30e0a 0x238e37c84a90fa9 0x239638d84a90dc9 0x239e03f81cd0419) (w 0x1462474c2fd0401 0x23ae2be857b06ae 0x23b62ad85571009 0x1dec37d81070dad)))))) (q (q (q (q (q (w 0xb8c12582d091df 0xca4197845891e3 0xd541ad857e91e7 0x20142ae874891eb) (w 0x15642aa874691ef 0x10c43a648f791ee 0x15743ec48f98e76 0x12143e048fb8e7e)) (q (w 0x154a47ec6d30fc2 0xc1a47fc4ed070e 0x9e42e682b90346 0x24062cf85c68b9b) (w 0xb0a481c0cd0511 0xae2482c2df0372 0x171a483c17102ee 0x9141604909886a))) (q (q (w 0x162a486c2df1217 0x1f5c26b890f8c02 0x1f7c3f0859f0fb2 0x244e29e85269223) (w 0x16c0eb822d0fb6 0xbfc16982d10362 0x1f6438d86050c02 0x245e2bd87da922b)) (q (w 0x154248cc53b0a7a 0x246e2bf857b070a 0xae40d589190be1 0x245418382d904ea) (w 0x135c30085fb120e 0x1f842cf87d90fae 0x9143ba823d0fbe 0x1d6c2db87dd1222)))) (q (q (q (w 0x245644d87af0b76 0x21a4172889f060d 0x8f41228775122a 0x1d6c3ea871b1222) (w 0x1ebc2db87dd0b76 0x1804489489b9136 0xe1c2a8489f8c0a 0x5d40d5857f0af6)) (q (w 0x245619e839c9223 0x14f448cc5030ad1 0x236c48fc6ff123b 0x248630285fb0dfa) (w 0xe7a491c3d70851 0x249642a84790846 0x249e18a83190851 0x24a63ac81870f8d))) (q (q (w 0xda41ca882f0851 0x24ae1f180d308f2 0x10a4496c3cb0b11 0x167c300833d01ae) (w 0x1bbc41785b70e02 0x24c621d85c6925f 0xda449789338d46 0x167c2fd833d073e)) (q (w 0x24d625485b70e02 0x1bfc49bc53d0bdd 0xcc419c839d076a 0xf8c239847b092e) (w 0x24941b883690032 0x18042fd893510f2 0x1bbc47288e310aa 0x23642db87010b3e))))) (q (q (q (q (w 0x24ac49949258952 0x1bbc2fd83710032 0xed448f49338952 0x17ec1c283a10662) (w 0x11e248fc6ef0c0a 0x180443c8933125a 0x16dc380859f0dde 0xf5c48f49358952)) (q (w 0x247e23c8475072e 0x10a41b083d70661 0x171c2e2842b0a02 0x1bbc2fd83690722) (w 0x24e6122858a86c3 0xd8448f811d0dd6 0x24d419e80230056 0x238c42a8601124a))) (q (q (w 0x236c2dd86e911ca 0x23642db87010b3e 0xe1425149258952 0xf2c214846f0806) (w 0xcf401583970b12 0x215430080550106 0x108c23c493591b2 0x180449c491f923e)) (q (w 0x20403d89349277 0x1bbc47280550032 0x1c0449d86eb023e 0x23642dd86e90b6e) (w 0xcf41cf493590aa 0x47c49a81210032 0x23944718855123e 0x24ec37588db0dde)))) (q (q (q (w 0x1ba42db87010b3e 0x24d638288d90b76 0xe8421d8155098d 0xcf4497839d0d46) (w 0x131e24684a90bf6 0xbfc490891102f9 0x2bc48382d304ea 0xe7421483a101a6)) (q (w 0xf8c23984a30806 0xda42638019023e 0x24d41b886ef11c6 0x1b0c49d86eb11ca) (w 0x167c14a86fd124a 0x16dc46e87010e06 0x23642dd86e911b6 0x215444d84a90e0a))) (q (q (w 0x24be11e858a9243 0x102c49084270172 0xf8c08f84730946 0x238c30084c70032) (w 0x24ec37586ef11ca 0x16ec37487010b3e 0x1b0c49a836906e2 0x16dc46e8705124a)) (q (w 0x1c0c37e88d911b6 0x215444d84a9052a 0x2408f89329243 0x20f401183609267) (w 0x24841ca89330032 0x24ec375893506e2 0x2374380859f124a 0x16ec2db86e911b6))))))) (q (q (q (q (q (q (w 0x239438286fd0dde 0x1c0c46c885511c6 0xd8644d84a9052a 0xbc241ec4030851) (w 0xe841ce489b84ea 0x1ee42db880c9243 0x24fe2768550927b 0x25062bf857b075e)) (q (w 0x250e3da85b70ffd 0x247630285fb1239 0x2516137827505a5 0x80a4a3c2df0be9) (w 0x182430289498372 0x25360f281d69297 0x23624a7c2d305ae 0xd861b089518b66))) (q (q (w 0xb4c16b80571299 0x254e33c8618929b 0x25560b580050c56 0x80c0dac1b50376) (w 0xb8c0be81950377 0x6c45081d705a2 0x15442a811f1102 0x91c1208775129a)) (q (w 0x1c6c3ea87dd1296 0x1824302878d0fa6 0x57c0fa807106c2 0x1ec00c4957847a) (w 0x23943778681023e 0x1bac16b805510aa 0x6c0da49598952 0x1540fa86ed0106)))) (q (q (q (w 0x6c411e815f05ae 0x257625486ea92b7 0x8644ae86f712b5 0x8040d88959010a) (w 0x252c12382410406 0x8f403886090c0a 0x255c25487010952 0x1f6425486fc8433)) (q (w 0x16dc46c42198432 0xe442bf42198432 0x255e2cf87029297 0x86630482190509) (w 0x24ec49a893312b9 0x1fc492859f0032 0x1b9c38187010102 0x12a438286fd0dde))) (q (q (w 0x16cc47288e310aa 0xa22492c8d90b6e 0x47c49586b30192 0x1dd2499c78f0c12) (w 0x220449989359272 0x1f742cf808100fe 0x1f8439f86f50fbe 0x16cc2db88df124a)) (q (w 0x180446c885511c6 0x15f43ed42198432 0x8140f2889f0aa2 0x1dd416982d70362) (w 0xe44487823d048a 0x1f64471847906d2 0x1f842d987df0b3e 0x20444083e30fba))))) (q (q (q (q (w 0x237c492873f00fe 0x61c46c88550b6e 0x24343ba489f8432 0x243643c811f0da6) (w 0x1fc440889f0206 0x1f8439f87dd0102 0x16dc46f89250f1e 0x61c46c885511ca)) (q (w 0x236c30486010432 0x227e2dd86e88433 0x243e46c84a90432 0x243c3ad85bb11b1) (w 0xa7c35942198432 0x24961098200921f 0x47c00c801b0375 0x181412282470eea))) (q (q (w 0x1e3438c80710c12 0x15438d878f0fa6 0x22020ddc6010b16 0x1e3c3048601121a) (w 0x6ea3c6c1030e36 0x1e34040873f030e 0x1dd20ddc4d700aa 0x162c11e8245129a)) (q (w 0x1f6426b871b0c02 0x20403f88808f1b 0x21540dd892b0f1a 0xa7414c829f0d66) (w 0x1f7c3eb87dd0b3e 0x16ec2d985b70eb6 0x1f543f087d911b2 0x620ddc2190f1e)))) (q (q (q (w 0x239437786a31256 0x1baa3c6c07f11c6 0x1e3400c811f1276 0x1fc42a88e50dde) (w 0x3da3c6c4a90102 0x34c05483090116 0x1bbc35180830032 0x3da045c05511ca)) (q (w 0x2272486c3050266 0xc0a499c5fb05b2 0x1b0c2468933124a 0x1b9c3518187121a) (w 0x181404580230056 0x12a403883610c12 0xa042df85bd0f1a 0x6ec10c829f0b06))) (q (q (w 0x1e361ae80468117 0x1a8c48f892b1151 0x215447188e50dde 0xda441780fe9153) (w 0x215447186a3123e 0xa042df85bd0952 0x34011802b0b06 0x12a41b0808b1152)) (q (w 0x135c10c829f0376 0x160c14085bf0b7a 0x236c0dd84a90e0a 0x20042d987b48117) (w 0x23642d987028433 0x22e04581bb0952 0x25021b0c9570e09 0x25441b048a98a22)))))) (q (q (q (q (q (w 0x6ec25486fd0116 0x16c42d987ba8117 0x204c2db87bc921b 0x16dc380491f921a) (w 0x6ec254808b11b2 0x1d5c2dc87ba8117 0x16ec2db8766924b 0xb7c44e4925924a)) (q (w 0x22c44f88d89257 0x12045c1bb0952 0x22e20ddc61b0c32 0x8f41454619869a) (w 0x227e14f89308c37 0xc12498c53d0be9 0xcc1ce493385b2 0x16362cf858c9273))) (q (q (w 0x18661cf86190735 0x253610681b10585 0x84410781e303b1 0x255e1fe84a292a3) (w 0x8424acc23d050d 0x25464a8816302ca 0x256e3c181b90e99 0x17ca4aec05f08f1)) (q (w 0x18042fd82d305b2 0x1804239847b125e 0x167c300892c925f 0x16dc3ee85b30fbe) (w 0x20bc48785c692bf 0xa22487c78f0856 0xa7c39f8961830e 0x35c01886b30422)))) (q (q (q (w 0x6c44878429018e 0x181430085fb0a56 0x167c2dd875b0c12 0x16dc3ee85b30fbe) (w 0xda419e839f06c6 0x484440833d073e 0x1f7c2cf892f023e 0x257c2db87dd0b66)) (q (w 0x1f7c3ee859f126a 0x18043f087d90eb6 0x21542d985bb0116 0x236c2db88df11c6) (w 0xa7c2e3490f91b2 0xe7c1b484c6926b 0x48400c86c3067a 0x1bac497811f023a))) (q (q (w 0x2154300858b048a 0x16ec37488e511c6 0x16cc381859f0dde 0x24b42db84a90e02) (w 0x1c1438187010b3e 0x236c46f890f0952 0x22c46c85b30b6e 0x2040e9408b8c02)) (q (w 0x11d4470811d10f2 0x11ec25b84b50966 0x167c30085fb0bde 0x1c0438285b30e06) (w 0x15c29981e90a76 0x137c42a836f0a72 0x238c47284a90dde 0x12ce04588d90b6e))))) (q (q (q (q (w 0x154c25ac3b50661 0x108c1eb838b072e 0x6225bc47908ea 0x80a263c02b015a) (w 0x11ec2f74879830e 0xe7c211c42308de 0x14cc2cf853b0966 0xdbc26f87030e02)) (q (w 0x1c1437785b30b6e 0x236442a88e311ca 0x12a404586010bf6 0x236e29d85f48967) (w 0x237e0b484e909bd 0x17ba470c36f0a71 0x17429c48e3891a 0x14ec2f848e580b6))) (q (q (w 0x24b61b7839e921f 0x236e0d888db0a6d 0x16dc3ef859f0fb9 0x17ec211492f8b66) (w 0x14ec3f0892f0c02 0x237c42a836f0a66 0x2364259878f0b6e 0x20f423744238116)) (q (w 0x23fc1da833107ae 0xe7c1cb84c7070e 0x14e429981e90846 0x16dc46f88e506de) (w 0x1c6c3c7808b11b2 0x108e42a84b30faa 0x14e429981e9096d 0x12de2db88df06de)))) (q (q (q (w 0x1e3c3ea88550846 0x14e2045c4b30116 0x2362211c05700b2 0xd4107408b8116) (w 0x131e0e7820c8967 0x15ba38dc2450509 0x16d43ef483d8756 0x16cc3ab48558eb6)) (q (w 0x9142c748d98b6a 0x24be2d884de91cb 0x7fa4afc5b909bd 0xf8c23c4963843a) (w 0x181443c4965823e 0x61c10049678c12 0x25ae064828692d3 0x34c214496d853e))) (q (q (w 0xa1a4b7c017105e 0x8b437f4971848a 0x1cfc25486e692e7 0x25de08f847292eb) (w 0x25e60f281eb0419 0xfa24bdc19b0419 0x8cc04a497d87fe 0x26061da839c92ff)) (q (w 0x260e30286010a55 0x15e24c2c23d0509 0xc6423c49878a76 0x19e43304989862e) (w 0x260e1b189828cc3 0x193432ec6790cb9 0x22121b2c31d06ca 0x133426888858922)))))))) (q (q (q (q (q (q (q (w 0x26361dc84ca9317 0x253a4c7c36f08f1 0x2724a7c2d702ca 0x10d42e4499186ba) (w 0x26562fd885e9327 0x11e24cbc34f09a1 0x14f42b643e187c2 0x266e24983309333)) (q (w 0x17124cec49308dd 0x100c198499f8a06 0x268e19c83969343 0x15e42be81a70a31) (w 0x10141ae8330934b 0x10fc2218330934f 0x26ae1dc857c9353 0xcc24d6c4510661))) (q (q (w 0x167c2c449af869e 0x26ce4d484d09363 0x11ca4dac9a90851 0x119c4da49b78702) (w 0xdfc26749b58702 0x26ee248899a9373 0x15ba4dec5030ad5 0x14f42b449bf8426)) (q (w 0x22261d988889383 0x221e47f81f3110d 0x624e1c3b9072d 0xc1a352c6ad0d4a) (w 0x19324e2c30904ea 0x193618e800512a6 0x8fe11f824312a9 0x624a9c27d0b5d)))) (q (q (q (w 0x68c15c416d82da 0xcc24aac307060a 0xe1426643c38786 0xcac22d89c789a2) (w 0x87410049c9864a 0xb9416a49cb8d1a 0x220e441816a939b 0x273e18481eb0609)) (q (w 0x274626783550999 0x274e4e781a70475 0x275639d84ab0e79 0xcc226ec4e909b9) (w 0x1312022c175008a 0x16c43a649d78756 0x276e1b7839693b3 0x130230ec61d02d5))) (q (q (w 0x26dc23c49dd88f6 0x277e1e084ce936f 0x12944f0c6110c15 0x137e2db84de93c7) (w 0xb0a4f2c5e91159 0xe2c2a849e7820e 0x27a629882d68aa3 0x14924f5c2350af5)) (q (w 0x27b62ec85550a7a 0xcc24f7c11308c5 0x26b24f8c453089a 0xefc1e149ad8896) (w 0x15e40f78550877f 0x10ec2e443c38afe 0x10cc20c49f38a06 0x52435049f58196))))) (q (q (q (q (w 0x8c02449f78cfa 0x220a011c09d0132 0x120423140498482 0x25ec10840998bb6) (w 0x17402a839a92f7 0x6a60d4804693f3 0x15a24fdc8210c15 0x1062282c505074e)) (q (w 0x33435349fd819a 0x18343a749ff889e 0x280e06784189403 0x1d3a502c4830981) (w 0x1302503c60b0bb6 0x12042604a098876 0xc22506c74f1417 0x52c3634a0f8466))) (q (q (w 0x284e24085ee9423 0x52c50ac48d0981 0x1d3a50bc6c70dce 0xb9c1824a198902) (w 0x195632a831c9437 0x130250ec5dd0c15 0x284623d84971422 0x1b9c256814f1419)) (q (w 0x287e4188748941b 0x2084510c50309f1 0x14ec5094a238e92 0x28963a785db0b3a) (w 0x25aa511ca230e89 0x176c305496b85f6 0x28a624084be944f 0x208448c4a2b8e9e)))) (q (q (q (w 0xe845154a2d8e92 0x28be0a884c49457 0xcfc1cb88f91455 0x1722515c5b10e72) (w 0x270c5164a31853e 0x16c43a68a2b0e7e 0x275419f83970742 0x1d1429d87390b6e)) (q (w 0xbec3054a2b8e7a 0x28ce4348308945b 0x16dc2d888f91421 0x1b9c248873f12ea) (w 0x2846515897588de 0xee450fca1f0e89 0x1d34512873f0996 0x10142ce873d0b62))) (q (q (w 0x133439f4a2b8812 0x102451588f9146b 0x28ae2d885b7080a 0x15340be886910dd) (w 0x1cd41798a271042 0x1c2400c885904a2 0x21a639987390e86 0xdcc4348a0d0d4d)) (q (w 0x16dc4ea873d0b72 0x1cfc2968a2b0b36 0x1b9a434ca110e9e 0x28de3998a0d85f6) (w 0x1a9c066829f050d 0x42c1604a39889a 0x126c3638a3b85be 0x2ac39a8a39081e)))))) (q (q (q (q (q (w 0x176c1b9801910b2 0x1cec39987390e12 0x8f42d8874d0b6e 0x103e2dc859b146e) (w 0x1d3a51cc3a10ad1 0x28ac39e8869081e 0x1b9a207ca110a5a 0x21ac41048698212)) (q (w 0x23e439f8a37140e 0x1cf44ea840f0856 0xdbc2d885b70b72 0xbc1cb440f9422) (w 0xe8425f402f8736 0x1cf2508c02f140f 0x10d449a4a25944a 0x10145128a349457))) (q (q (w 0x2896204883b0812 0x140c2b483a1005d 0x1d1429d87491042 0x28f611a8306946b) (w 0x23e43a784811421 0x103c2db85b113aa 0x288a508c73d0e7e 0x199c199866909b6)) (q (w 0xc7403d8653073a 0xe9c1d583a30d0a 0x1d0438387370742 0x208448c87490a36) (w 0x288e3a2853b0e92 0xc2251fc2950611 0x8d42bf8a418356 0x5f425f83a11487)))) (q (q (q (w 0x27543a18709049e 0x29162db85b111f2 0x96443182710609 0x288c2a68a4510c7) (w 0x2844296859b1432 0xfb42c187090e7e 0x16c43a685b90012 0x284639e840f144a)) (q (w 0x103c2d88a350e99 0x28d61dc802e9447 0x288e508840f1446 0x176c3998a2d0dcd) (w 0x28b6410874f0e7a 0x1c241278a4302f9 0x153443183b90e86 0x16e40048709145a))) (q (q (w 0x14b42cd85b713aa 0x103c5128a111446 0x1332431c975081f 0xdbc43149758856) (w 0x28044ec440f881e 0xbc19f440f881e 0x32c20c433f872e 0xe0c2db833e90c7)) (q (w 0x1ce42078331070e 0x44c230440f8e86 0x2846252845e93b3 0x1a14511c1510dcd) (w 0xe2c1c384ca944b 0x29161b1845e945b 0x169432986670ce9 0x8e45194a47863a))))) (q (q (q (q (w 0x5440a786850d4e 0x1302384c7430e12 0x193c18e4a3391f2 0x292608982c28c9f) (w 0x1ce41c18387067d 0x176c2408a109497 0x7a429c874f06c6 0x132a508c7430aa6)) (q (w 0x1cf4508873f1472 0xcc41ed83fb07fa 0x1d2441085031496 0xf2c29d87390e86) (w 0x16dc3a2840f0b2a 0x28462d8874d1402 0x1ccc20b80cf0dcd 0x1cfa51cc8f90e76))) (q (q (w 0xff44ea8a39131a 0x152c19883db07f6 0x16e42db85b11422 0x1ce43a1840f0796) (w 0x284624084c2881f 0x222451cc36b067d 0xdb44ce4a4b8662 0x194e329831c933b)) (q (w 0xbec2ed84ad0c15 0x281e503833e949b 0x184c2e14a4f86d6 0x185425f4a518a06) (w 0x54411c868494a7 0x295e090847894ab 0x118a4f7c5e913dd 0x269252cc5e90216)))) (q (q (q (w 0xbcc39a4a5b8772 0x20ec248873e94bb 0x297e39d89d5094e 0x23aa529ca1914a5) (w 0x1d0c3848a5502e2 0x2084526873294c3 0x133c20184d094c7 0x16e453186e694cb)) (q (w 0x124441d4a638e9e 0x1cf452d8a6294cf 0x16c4207874314ce 0x29a617382d294b7) (w 0x294a535c5010af5 0x296c39f88f90742 0x16c44d285b70e9a 0x294e5318743081e))) (q (q (w 0x20ec1b7847b140d 0x296c39f88f90e72 0x294c39e85b70b62 0x294e2db8a4a940f) (w 0x296e3a18739140e 0x286639c8a19149d 0xdb42378385067d 0x23e439c8a190e7a)) (q (w 0x281c1988a5b0e7e 0x16c42db87390e86 0x22c52f8a4a940f 0x16dc50387390e86) (w 0x281e2d8874d1402 0x283650682ab0e65 0x237a50cc10908c1 0x5a426e48df8636))))))) (q (q (q (q (q (q (w 0x16a627785a889bb 0x16b21f3c31907cd 0x59c12e45ad89de 0x74e0b281d284bb) (w 0x7620eac16503a9 0x5940eb41d982ca 0xfa618c83e883af 0x64a1f5c31907d5)) (q (w 0x59c12f419382c6 0x16ae27785aa84bf 0x96212dc16704b5 0x13bc42d425982ce) (w 0x16be27785ae90b7 0x20fa1bbc31706ed 0x13ac28a483f862e 0x145e27585168a2b))) (q (q (w 0x14622a9c4ed0aa5 0x13bc4d3451989d6 0x25f618c897c934f 0x257a497c169125d) (w 0x10244a9495f82d2 0x137e0b484de92a7 0x14320dfc15d037d 0x139c2d2450d89c6)) (q (w 0xd9e18783668b4b 0x9220e0c15d0381 0x13942a4424982be 0xf5618883d48a93) (w 0x62a0dec15d0379 0xc3419b415b82b6 0xcde0b084d88317 0x1c2a26cc16109b5)))) (q (q (q (w 0x185444f44db8552 0x26625280988e17 0x142a428c61710a1 0x185c4eb450b8c26) (w 0x12de4c484b6913f 0x278a482c5dd1209 0xbcc14549d78bb6 0x278e17d896c85e7)) (q (w 0xa1a0dac15d0369 0xbdc4f34a4f85f6 0x296e2ed845e93cf 0x282a4dac3171369) (w 0x12a44fa4a0b894a 0x297e252846093eb 0x27ca461c3251185 0x10cc4fe49f38c2a))) (q (q (w 0x22fe45a88be93fb 0x5aa002c61f0009 0x18c40b5461f8c56 0xc76328831c82d7) (w 0x18e2315c6790cad 0x19dc32746318cf2 0xc76339831c8c73 0x1962313c6670c4d)) (q (w 0x199c329464f8cce 0x18a632586288ca3 0x18ea31bc64b0c6d 0x192c31e463b8c96) (w 0x192632586488c7b 0x62002c64b0009 0x5a400c416382c6 0x5960b2801882d3))))) (q (q (q (q (w 0x620b3c1670031 0x1c3c00c416f82de 0x194e37280188c97 0x6232bc7230031) (w 0x1ca400c46598e5a 0x19ce36280188ccf 0x6233bc72f0031 0x1a0c00c46798e4e)) (q (w 0x2e005817c8033 0x5f2008c01102f9 0x1c440be4015802a 0xcde189833682fb) (w 0xcda26cc31309b1 0x138426c433789c2 0x1a0e3ca871e89b3 0x24ba362c31b09b9))) (q (q (w 0xc6c4af46e58636 0x1c4627789528e1f 0x5a226fc31b09bd 0xc2c32541698636) (w 0x5f63ca817c8617 0x195a325c6ef0ca5 0x1e8c32c46538f32 0x19663d086668caf)) (q (w 0x19da333c6cd0ce5 0x1e7433c46738f4e 0x6634580188cef 0x2412285c5590a15) (w 0x12b44f7467985ea 0x1c8e3088a0a8e3f 0x230a393c4af1405 0x12ac4f24729865a)))) (q (q (q (w 0xff41fd84cc8e5b 0x281c3a187390662 0x230e19983968e5f 0x1ce4397832b14a5) (w 0x14f43a7472f8e86 0x1d1c2ad85030ad2 0xee43a4472f8e5e 0x15fa397c3a10e5e)) (q (w 0x24fc0f781710a32 0x59a497c9a5120b 0x182a4a9c0110016 0xe2c2be495f8ab6) (w 0x27be02d81d693cb 0x1d12501c369067d 0x29942d8874d0e5e 0x280439c87430662))) (q (q (w 0xcfa397c5b10e9a 0x1ce439783850702 0xeb42674a018b6e 0x1cbe3978a0114a7) (w 0x182a500c0cf149d 0x1641bb4a6391ee 0x24fa536c39d072e 0x29be2bc857f03de)) (q (w 0x29c63a389ed0e91 0x277a539c2ef060d 0x15c0eb4a75893a 0x5400588d694ef) (w 0xab41188a798022 0x1d0c18283070566 0x29f62ec8a6294f7 0x133a53fc23d13c5)))))) (q (q (q (q (q (w 0x21a42314a818772 0x21a629983630e7a 0x221c43484ad0dcd 0x1d1c46f849b0d8e) (w 0xe8441085690a7a 0x1d2c248873d0bc2 0x1d3c3a4847b0e5e 0x140c39c87430662)) (q (w 0x1a9a434c7450e92 0xee443448878552 0x178445648698e9a 0x2a1614f85c49507) (w 0x1ce43a18a650661 0x2864373486990d2 0x2a1e14a83049433 0x1cec1e985e11431))) (q (q (w 0x1b1c3a5873d0b66 0xcc4248849b08f6 0x21a439787390e86 0x2a262c384609433) (w 0x124450c85b313a9 0x21a439c87430662 0xabc15a8a7890d3 0xee453249d58e86)) (q (w 0x2a2e08584609433 0x16400388b90739 0x2a2451d4a8d86ee 0x42c16f85e10be6) (w 0x2a2629d85689477 0x2a3e21a80cb082d 0x14e4548c1e90aa5 0xa541814a938a66)))) (q (q (q (w 0x21a643484cc952b 0x58a54bc59f143d 0x17843054a99805a 0x2a7654b874e9537) (w 0x1d2c434842b0e9a 0x28641984a9f8e5e 0x286654f87390e86 0x19be2a486510cdd)) (q (w 0x167c5284a9f83c2 0x2a8e038839e9543 0x235a552c3331259 0x2a9e23689f9005e) (w 0x24aa554c53d0be1 0x150c441492b890a 0x26fc18445438a8a 0x8ea2a2c2950b82))) (q (q (w 0x1706184830503d6 0x15162e185450b91 0x220e11882e5060d 0xcc450c844b10d1) (w 0x1d3a434c7390e86 0xdbc54949bf8bae 0x2a4e2a6857a9433 0x118251dc4851475)) (q (w 0xc12555c109090a 0x2abe1738aad8552 0x2ac617d88c90e66 0x17ba53cc74314f1) (w 0x8e41834ab38b3e 0x2ade11c857e956b 0x170c2e4826d0b49 0x106405183d49573))))) (q (q (q (q (w 0xf6c50340a3882a 0x2aee3a187390662 0x123e31c8665091d 0x18e62a5836d0a65) (w 0x24da332c2ed0021 0x18d40ad49378b3e 0x285e08e8a168c6b 0xb5455ec27104b9)) (q (w 0x46416a4abf85ae 0xfa2561c1d11583 0x2674562c475016a 0xdb6195849306da) (w 0x29ba563c3bf099d 0x72c2a94ac986b6 0x402565c5390a66 0x231618280ff118a))) (q (q (w 0x2b36563843f0999 0x3fc08080a70189 0x126424b8330814f 0x2b4611c8308959f) (w 0x14cc29c838b1521 0x2b4e2a585329523 0x14e42a7805b03a5 0x113c198454f8a66)) (q (w 0xadc1844ad588ae 0x100c1c2881c95af 0x2b662a58578903b 0x11ba56dc1a314f1) (w 0x45c2394ac5958a 0xb54059825c95bb 0x18c40de4adf85a2 0x9f42d641bd8c3e)))) (q (q (q (w 0xc9c195886895c3 0x2b9646f853295c7 0x2b62573c3a10afd 0xd8c4f64ad9877e) (w 0x2bae1c2833095d3 0x12fc2f783a1130d 0x2b6a4c3c4810bb6 0x2b6e2bc857f0a9a)) (q (w 0x2b12576c2e50605 0x2bbe50c8a910656 0xd92578c14f0dcd 0xf4c20a4365809a) (w 0x295652a86e695e7 0x2bd6215857f0982 0xebc19889ff082d 0x23444108af506aa))) (q (q (w 0x10ac3a1873907a6 0x280c19849ff8e76 0x1a9c1d08457089e 0x1ce42608af1097e) (w 0xcfa22bc42b0e86 0x20ea57ac397069e 0x115c39e4af787f6 0x16cc2e7873313fe)) (q (w 0x1d2c39f874f0b6a 0x27fe1b48ac488af 0x235a57cc1e903a5 0xd9a57dc07b00f2) (w 0x20ea32ec7150cba 0x212a1ffc40907fe 0xdbc5774afd80e2 0x2bfe4108a9a95df))))))))) (q (q (q (q (q (q (q (q (w 0x143c02b8ab70105 0xcfc29c839b005e 0x1d0c3728a450e72 0x1cec57f83d30bc2) (w 0x6940234a458b66 0x288c2614ab78612 0xe8457f83bd0d0a 0x156c54d4a45948a)) (q (w 0x29163a28a450e8e 0xba456d85ad0ba9 0x2dc1698a190946 0x2b140e9811f08f2) (w 0xc9c1a8805711ae 0xe5c1cd802f064a 0x14cc0f48739067e 0x1a9a174c36f0a72))) (q (q (w 0x12fc109843315ae 0xe842d9873b0ada 0x14cc29d88210e92 0x2b6e3a186e506de) (w 0x175257fcacf08e9 0x15c419883ff13aa 0xba41c38adb076a 0xdbc299853903d2)) (q (w 0x1d0c37285b30e72 0x1d2c22b8a450e7a 0x257c3a242e98e7e 0x1d2c3a385df07ff) (w 0x213c4c342e985d2 0x15c1cd44578b3e 0x2bda2b8c3730a72 0x175c559484f8806)))) (q (q (q (w 0x27561b58ad2930f 0xbc0e9896511ad 0x14cc29c81e90ae2 0x2d45534a4586de) (w 0x2a9e1b7883b08ea 0x1d3a44ec59f1139 0xe84522873d08ae 0x1d0c26f8a9d097e)) (q (w 0x1cfc3a582e90e9a 0x9a414e854288af 0x167c2f985ef0b8a 0x1c1c39b87410e9e) (w 0x10dc21c85bb0e66 0x2ace3a287490a06 0x291429983a11511 0x2acc2f0873d06de))) (q (q (w 0x137c3a488210a06 0x29ea522c7450e86 0x1d3c2cf85f305b2 0x10ec353874d14f7) (w 0xba43a68457148a 0x1d2c4df873f0e96 0x2bc453d86a688af 0x29ee54e8a458982)) (q (w 0x1426284818309f5 0x162c2a0853f0091 0x1d3c2ef859f0bde 0x29ec21c84370a12) (w 0x1d1426b85df0ab6 0x1cdc38385bb0e66 0x1cfc22b87470e82 0x1263a582e90e9a))))) (q (q (q (q (w 0x167c25f85630bdd 0x1d343a4860b0e9e 0xba402488f90e96 0x1d2c3a68a450e7e) (w 0x1cfc174804911f2 0xc12024c74b137e 0xe044d042e98556 0x1a141f28afa8873)) (q (w 0xe841d584790736 0x177439a84bf142e 0x1cf43a4836f13f6 0x142653e874688af) (w 0x2bec46b83730735 0x2bec1db839d0676 0xe6c1d88aba8a7f 0x14fe1b78afb0a7e))) (q (q (w 0x15061f2811f08f1 0x15e22b1c36b1055 0x257c3a347078706 0x20ae1b583968e6b) (w 0x29ba25ac3af0969 0x26fe19883b50a1e 0x296a50bc3251471 0x116251cc73d06c6)) (q (w 0x257a522c3250656 0x24124afc7470bb2 0x9c412c49058706 0x29ee13e830494b7) (w 0x269253ec70714dd 0x2a2619f8905920a 0x28fa54ec25705ad 0x14f42b585c90426)))) (q (q (q (w 0x1d1c51384569567 0x1d2441085031566 0x2aec51c44578e8a 0xf2c2ca89d50a66) (w 0x2a22207ca07081e 0x1ce420784bf0742 0x1d343a784570e86 0x103e2db85b111f2)) (q (w 0x1242db85b11465 0x29843734a078e7e 0x153438486e69467 0x1d3c22b8a071466) (w 0x16dc2d888f90e9a 0x28fa384c73f0092 0x130451985c90ae6 0xed43848a6f0a02))) (q (q (w 0x1d3c22b840f064a 0x1d3439f85b711f2 0xd92024c0490b62 0x135c53885270a0a) (w 0x23dc2eb87370e82 0xd963a387490a7a 0x1d12207c3331241 0x153c50c436586ca)) (q (w 0xdbc23a811d11be 0x1224243847b06ca 0x120439e848d0d8e 0x1d2c39f80490e9e) (w 0x115e46f8aee86cb 0x2a9c1d084c50e7d 0x74a2a7c04908f6 0x237c29985390a9a)))))) (q (q (q (q (q (w 0xdbc23a811d0236 0x1cf424686c708f6 0x1c2639f80490902 0xffa490c59f0b85) (w 0x1d3c38487470bae 0x16dc1b2c74b06ca 0x1c261f28adc87ff 0x1cf43a2854f12bd)) (q (w 0x12439f874f0902 0x153c2d888f88a9f 0xffe39f836507fe 0x2ae22a7c3870661) (w 0xe7247cc6510cea 0x2bec512495f8676 0xa5442f874c940f 0x30c07c80f7089e))) (q (q (w 0xcec01480330662 0xe741b8836911ae 0x12ec3a187390736 0x1c245038af10d4e) (w 0x1cf424686c706ca 0x12423d874f0902 0x1d243a2873f07fe 0x76c31e821e889f)) (q (w 0x141429485070caa 0x11bc1b185690ada 0xcc42ec853d07b6 0x14fc1d883b70e8e) (w 0x1d043a187390d0a 0x122424384bd0e6e 0x1b1c1b2870907fe 0x1d3c240873d091a)))) (q (q (q (w 0x113c024847b0e7e 0x14fc3a3855b0e92 0x1c241ff8a230d0a 0xd9423d848d0d8e) (w 0x1243a784810e7a 0x26a0edc7450e7e 0xdc446b802914aa 0x76c1de839b073a)) (q (w 0x1c245038a230d0a 0x1234363847b06ca 0x1243a784810e7a 0x105a024c73f07fe) (w 0x2bcc39d41db87a6 0x1ccc2788a30843f 0xf4c3a585b90e8a 0x1d3430588bf08be))) (q (q (w 0x1b9c065874f0bb6 0x216416943658e76 0xffe06581da876f 0x1245718889099d) (w 0x4f2227c7390e86 0x11ec1b2445f85da 0x27c4353842b0e7a 0xd8c24a89ad1352)) (q (w 0x21a4268834f072e 0x2b8c444844f093a 0xd9639c87430092 0x11143a689a5152d) (w 0x1d0c0248ae31112 0xccc10f842b0e72 0x128419287290716 0x222426884cf0856))))) (q (q (q (q (w 0x1ce43a1804915c6 0x87e1b2874f0e7a 0x1cd2227ca1f0e99 0x113c3a288df0c72) (w 0x11144d4874d0b3e 0x160c39c87430092 0x298a227c42b0bae 0x21a41a7839706de)) (q (w 0x12457188890926 0x87c2eb87390e86 0x2b8c44484cf0e9e 0x12ee39c87430092) (w 0xd6c1a789db14dd 0x1d0c571888910d2 0x124c4ff44bd8e72 0x2b8c22784bb097a))) (q (q (w 0x87c2c1874f0092 0x124571888909a2 0x133a10fc7390e86 0x1d0c57188890942) (w 0x1cbc19283650e72 0xd96024821f0e96 0x12f41cb836f0a11 0x1d0c5718889069e)) (q (w 0x1cbc192874f0e72 0xd94024821f0e96 0x1d0c571888909a2 0x2b12024c0490e72) (w 0x87e4d684450926 0x15e21b2c6110e9d 0x122227c3310716 0xe0457a436586ca)))) (q (q (q (w 0x1ce44d68445099e 0xee4306874d0e86 0x1cfc024860f0e92 0x1d241dc84d106ca) (w 0x1cfc024874f0c1e 0x914179404986ca 0x12ee1d689ac86cb 0x17ca25ec2e314f1)) (q (w 0x135427d4505891a 0x29e411786848a0f 0x1ccc35382a510a2 0x68c02482fb1562) (w 0x14a607981448a13 0x1b9a29fc5fd1201 0x17f444e45098a12 0x168c2d085428c7b))) (q (q (w 0x53c44387328e13 0xb9c464472f85f6 0x130a39ac48d0d8e 0x8cc0a586850756) (w 0xb8c1738a790d8e 0x7ac2fe86e71192 0x12418287350612 0x1d0639f874f0e92)) (q (w 0x1242fe872f0981 0x142418346e78dce 0x1b9c24687350d8e 0x28da284c7490092) (w 0x1d3421d86a70552 0x1d040248509141a 0x1daa284c73f0e9e 0x277423a46e78902))))))) (q (q (q (q (q (q (w 0x1cd624184c28e5f 0x227a3a0c1cf05ad 0x15544cc48698876 0x22fe2ee8750910f) (w 0x1246bc5d91261 0xcc2086c10d021e 0xb5a4ccc49d0936 0x224a4eec2d504e2)) (q (w 0x27fe3af80150022 0x1cca503c11d05a9 0x15fc3b0855f045a 0x1d942ab8760941b) (w 0x1d82506ca0d143f 0x2832511c7630ab6 0x82a506c35b06aa 0x2c4ff4a25845a))) (q (q (w 0xc240f982b31463 0x8e418382ed0afa 0x52c35486870d92 0x28ce3af814f02a2) (w 0x1ba251cc5cf0af1 0x12042608a55829e 0x26b456a875b0d52 0x1d543b58a390a96)) (q (w 0x18142fc842b0ebe 0x17e45094a399446 0x1d6a509c59f0bfe 0x1dac2018a13099e) (w 0x1d5429d854b0662 0x1d9c5118a0d0ebe 0x17e421589209427 0x284c2bc85010ece)))) (q (q (q (w 0x24863b58a390ed2 0x288c49089db0eb1 0x15fc0d0820a9243 0x166c12889ff0452) (w 0x26942a6852d0a5e 0x224c20283fb0b62 0xdac1b980810662 0x1d7c3aa8397073a)) (q (w 0x1ccc5118921141a 0x248650f87610abe 0x27fe30285f91451 0x287a509c1cf05a9) (w 0x12fa514c9210772 0xe8437386050bf2 0x10ac4908a290eb6 0x2042ac87328dcf))) (q (q (w 0x2d41d788930eca 0x11d4420833100aa 0x2834427836f1076 0x1d543af8921103a) (w 0x28a437387589453 0x1a1c51786e88dcf 0x1d6c2158605077a 0x1d941d085f90772)) (q (w 0x248437387630aaa 0x248603f839e8dcf 0x8421fdc3fb07cd 0x2692514c97b0326) (w 0x27541d7854b0dca 0x1d7c3b085570eca 0x14bc1084a2f941a 0x13041d08a329473))))) (q (q (q (q (w 0x120430285f913fe 0x28ce01a821093ff 0x1d943b5842b13fd 0x213c3ac87610aae) (w 0x1d543af8a0d0662 0xd451c49ff945e 0xcfc4d288b9072a 0x1b9c4d689a90772)) (q (w 0x157c39985570eca 0x1d7c5068a2f0ec2 0x27fc37443958eaa 0x266a1cac3950eb6) (w 0x2d423746e78806 0xe54511499b88ea 0x112c56c89ac872b 0x13742cd85bc93ff))) (q (q (w 0x28be1bf8376941b 0xb4251cc9d108b5 0x12143b54a61849e 0x28c63af8a3094c7) (w 0xc22538c3bb099d 0x2a5e1198a898566 0xbb4553c2ad0609 0x2ace1178a729563)) (q (w 0x26ba55cc25705a5 0x26be1cd839d0702 0xc1255dca7513e1 0x23643b44ad385da) (w 0x28c256dc43b0866 0x51256ec2ef05da 0x8a054c1430152 0x6b604e81ad06be)))) (q (q (q (w 0x12fa1afc1a10325 0x28c2578c6010c2e 0xb4257bc2e505c6 0x1b257dc2d50166) (w 0x2c0609f814103e2 0x28c233cc10b0cf1 0x1692581c2ad0566 0x190c33a82490bba)) (q (w 0x55c36145a584ce 0x190e0dc852682af 0x19d619e807b0739 0x14aa582c3b5072d) (w 0x8944754b078372 0x7dc2934b0982e2 0x18142fd856b09f6 0x2bc0b341f78c02))) (q (q (w 0x11d41fe8aea9617 0xe721a6c34d08f2 0x135c27f4a2f945e 0x2c362cf870a95d7) (w 0x2c3e0b281630421 0x154a588c3630a55 0x2be42994b138716 0xd341cd4af98a72)) (q (w 0x14ec29b434d873e 0x61c27e4b1586c6 0x2c5e1188aec89fb 0x61c58cc4d709f5) (w 0x2c760dc82be9637 0x295c1f483fd08e9 0x2c8621a8a50963f 0x1f5a591c3fd07d1)))))) (q (q (q (q (q (w 0xcec4c04b25830e 0x29bc1a8839c9303 0x126c44443b5876a 0x1334594c4d1164f) (w 0x222424e84ce9657 0x149a596c44d13e2 0x29944d74b2f89ae 0x26be1dd8a7109a2)) (q (w 0x2cc626684bb099d 0xd4445c4b338116 0x2cde1a788b8966b 0x14e259cc4d70b15) (w 0x1ba259dc5350706 0x1d6a59ec2fd05f2 0x33c20b4b25964a 0x2d062a68534967f))) (q (q (w 0x1e0a2b4c60f0ad1 0x1a6a5a1c7510b6a 0x2c32b4b458456 0x2a5a3c7f10022) (w 0x2c0a5a4c2270442 0xbec17b84db112a 0x1be400a4b4b8552 0x44005870c969b)) (q (w 0x21dc3744b4f8ef2 0x29725a5cb4b10ef 0xbd43994a5d85f2 0xbd61548a5d09b6) (w 0xbd226dc59f1255 0xc1c15482e51696 0x5940b1820a85eb 0x58e0be80110016)))) (q (q (q (w 0xbec53c8b4d0df2 0xaa417a8a3105f2 0x2a6217ac2b3055a 0x24ae106820b00aa) (w 0x297617d82f70ea1 0x192a54cc015169d 0x1be45a48011002a 0xaa41108a3105f6)) (q (w 0xbd617a82b3055a 0xbd451bcb3d146d 0x297443b42f58552 0x2d2e57d892a967b) (w 0xb520b1c01502c5 0x2d360e18b4b9696 0x1be400580110c95 0x2d464cf86fa969f))) (q (q (w 0x2d3e37c8015169d 0x82a5a9c28d05a1 0x17f44cf4b55851e 0x16261e9858896af) (w 0x141a5acc4850c79 0x9d41684b5b8a06 0x68c0ce820a96bb 0x2d4e0f48b5296bf)) (q (w 0x3e25b0c3fd07cd 0x25e416a4b63807e 0x9bc5ae4b658386 0x120424186e096bb) (w 0x2da61df857e96cf 0x2b32428c43b10a1 0x51248dc22d1236 0x2dae24e84cf0712))))) (q (q (q (q (w 0x2db615782b50015 0x2dbe39f82f90eb5 0x1f425b8c48d1411 0x2d9e5b386d1091a) (w 0x2dce34f859f0d35 0x171a5bac59f0f99 0x10ec29f4b778bfa 0x1d345ac874a8a7f)) (q (w 0x12825acc6c70e9e 0x1cea4e3c4cd138e 0x9725bcc75705f2 0xe240374b7b8b62) (w 0xc125bec0950136 0x19ec1844b7f85c6 0x1aa417a867b860a 0x2e0e17a83089703))) (q (q (w 0x89c1108b7f169d 0x28dc35182f51706 0x2e0c17d8b809707 0x2e0651b81f50576) (w 0x54171824d059d 0xb3e1028221044e 0x28c25c1c2e70601 0x28425c2cb4f05f6)) (q (w 0xe340364b878756 0xc125c4c13d0282 0x2e361718b8b96ba 0x58a5c7c1cf0a71) (w 0x2e4617282e316be 0x2e4e19283270941 0x274247ecb6711f9 0x174c26649d19726)))) (q (q (q (w 0x1bd417d875a972b 0x1d9417d86fe972f 0x18242fe8a089733 0x1dac2468b81028e) (w 0xc1c17382fb0d92 0x2e7615a83089737 0x283405c840d0b5d 0x5c00485b701ba)) (q (w 0x246c5ab8b988173 0x167c3b48a0d0ec2 0x38405c85ab0ece 0x1dac5c28175002e) (w 0x271a05cc2fb0ed2 0xf661f1841d07b2 0xf2c1ec8a8f0ead 0x2d7c16582c70172))) (q (q (w 0xb9c51b86091146 0x6ac0ce82951702 0x1da45cd875b0612 0xb8c5c282fb173a) (w 0x2e6205cc30705ca 0x73c37e89411552 0x17f4380836116be 0xf660d587050c06)) (q (w 0x17c2206c4d50a4d 0x16ae29e86030bfa 0x140c2db89930de1 0x73c4a08b990df6) (w 0x1c0c14f85fd16be 0x2e41ec81ab0dd2 0xb941718b85173a 0x28dc5c0830705b2)))))))) (q (q (q (q (q (q (q (w 0x73c26e40b98612 0x2ae405a8afb0b36 0x4545c443d9802e 0xd845a844dd801e) (w 0x9e438183d90e02 0x9341718295055e 0x8b45cc85fd060a 0x8841138b8505c6)) (q (w 0x17ba48dca370172 0x1d8c3ac853d14c6 0x2bec16981cf023e 0x1dac2cf86030bfa) (w 0x13743b386c905f6 0x9e413b876907b2 0x9341718b99055e 0x89c5c2891b05f6))) (q (q (w 0x2e41158221045a 0x246c17d867b146e 0x2e651b81f50576 0x28dc0fa82bb0cf5) (w 0x21843b043d985f6 0xe8448c876089bb 0x1d6c26e842b09a2 0x73c3b1853d10d2)) (q (w 0x182430385fd16ba 0xabc3b482951702 0x8b45cc822b0d0e 0x11ec4ba44dd946e) (w 0x53426e876a90d3 0x2e0451b822b0d0e 0xb8c18383d905f6 0x18242fe8b7087b3)))) (q (q (q (w 0x82c0e7894089bb 0x121443387589237 0x235c3af875508f6 0x2d7c0e782cb0ec6) (w 0xb9c36482d90bfa 0x6740d5891b1732 0x28dc18382e515ee 0x51c3b484dd0eb6)) (q (w 0xb9c57b86c9173a 0x19ec17d8b81060e 0xbec51b81f50576 0x2e1226ec2fb0ed6) (w 0xf6426e8221044e 0x11a45b043d9946e 0x1c04206859b0b6e 0x180c2fe847b126e))) (q (q (w 0x103637e853d0c0e 0x133421588610df5 0x9bc14a8945081a 0x1c0c42886f504f2) (w 0x2e43048b81055e 0xb8c18287050362 0x2e641108227170a 0x28dc1158681045a)) (q (w 0xc1413782d107b2 0x8841138b8505c6 0x213416840b9946e 0xaec182826f0172) (w 0x2e1417183d903ea 0x2e651b8221044e 0x1bea13cc50309f5 0x219c379440d93e6))))) (q (q (q (q (w 0x1be4377847b090a 0x73c16586fd11ae 0x82c38282d90bfa 0x67414a840d0dea) (w 0x6ac48d8b990e06 0x2d3c3618b9d033a 0xc2417282e705c6 0x2e041ec80b9060e)) (q (w 0xf1419840b9946e 0x71c5a043c18782 0xdd408d8474881b 0x13762ac856e86eb) (w 0x15be03c807b0c95 0x1c142ed89bb0de5 0x762304c6f90dde 0x2d7c33dc20f00ae))) (q (q (w 0x21460d1819d02e2 0x162a4bac5e91515 0xf4c4ba499391ba 0x270630789c092eb) (w 0x1bca4f9c47b0be5 0x16d43814a638902 0x2dc61b7839a9517 0x2e061dd807d0735)) (q (w 0x2e1637585dd0e09 0x205a5c4c60f1551 0x22be45787e10c2a 0x1aaa5ccc2f501f5) (w 0x1cea5cdc783086a 0x16d42dd874d086a 0x1cce3998b9f8d4e 0x2e8635485bb0d5d)))) (q (q (q (w 0x2cf45d1c5bb0de1 0x2e9421a8702974b 0xbdc35182bb05ee 0x2e942da8b3c974b) (w 0x7cc4754ba58576 0x1aca5d4c179174f 0x1f7a5d5c431086a 0x2eae5d586bf0866)) (q (w 0x2eb63d7843b0d5d 0xc225d7c43b0d45 0x2eb43de4bb1854e 0x10cc35c4bad9756) (w 0x10cc3ee4bb38fb2 0x15c1054bb58d7a 0x2e9e0b88ba6976f 0x13425dcc359008d))) (q (q (w 0x40406a804706b2 0x8ac5a7827b1732 0xc1418482270442 0x10c43784b9985ea) (w 0x1bd42da85bb0e06 0x21dc5d2842b1732 0x21de15d88c905ee 0x2e6617782ed169d)) (q (w 0x21c25d2cbb7041d 0x2d3a5dbc32513e2 0x2d3a5ddc2350462 0xed25dec2b5055e) (w 0xadc18243b5864a 0x4400a8676977f 0xad415787e916da 0x197e31d865e9783)))))) (q (q (q (q (q (w 0x11a5e1c2b71435 0x8c45184bc586a6 0x52c5024bc7846a 0x2f260d88536940b) (w 0x2f2e11782331461 0x2222433c49510cd 0xb025e6c4cf087e 0x2f4616f8bcf820e)) (q (w 0x182a5e9c0c10201 0x157442b4bd58aba 0x2b541588bd290af 0x1b9627486e497af) (w 0x137a387c4e90e1d 0x102457044df89d2 0xf661ec8a5c95c3 0x2c0a2a8c4ed0aa1))) (q (q (w 0xc5c21c4a5d8552 0x221e30788868873 0x16924a9c01512a5 0x183444e45a58b0a) (w 0x235e30788d6913b 0x76a581c4af167d 0x12b45554b3f8956 0x142604585089557)) (q (w 0x1ca2321c5e70c85 0x129c4fe47298656 0x2a0e2558a8293fb 0x2692480c60d1201) (w 0x177c49b4bd98b66 0x1976187865c926f 0x2f5a454c1711151 0x18343054bd782f6)))) (q (q (q (w 0x280e1928a0297b7 0x150a547c4af151d 0x1294261454389ca 0x1416308850497bb) (w 0xffa384c4e50e11 0x12bc43143ff895a 0x2f7e2aa89c090c7 0x1312575c55b15d5)) (q (w 0x112c10f4be18c2a 0x15163098544843f 0x36e06d800901b9 0x2aaa06ec17d12a5) (w 0x12ac57949538bb6 0x190e2ae86428957 0x2c2249bc613126d 0x175c5ed4aab82f2))) (q (q (w 0x29363068a4c95e7 0x1b82584c2e30b5d 0x2a625f1c7e10296 0x240914a998ef2) (w 0xdbc5c04123800e 0x28862ab8a209703 0xd325f2c4851139 0xd41af4be786de)) (q (w 0x2fae15d8b3c97d3 0x17c5f6c1e903b1 0x2e945f64bef8a5e 0xa941814bed8416) (w 0xa9c152816297e3 0x2fd6192893e97e7 0x29e25fbc2df1139 0x15ea5fcc2a7054a))))) (q (q (q (q (w 0x23aa5fdc4eb09da 0x1c3c147840d17da 0xbdc37c82a717e6 0xa3e15d8beb1192) (w 0x23aa206c1f31555 0xa3c1844bed831a 0x2fd65fa8518851f 0xa3e5f585b5051d)) (q (w 0x2faa5fec05f0c31 0x217c37d4bff8b6a 0xbdc2fe86ff0e06 0xa545ff828f10ee) (w 0x140c40b428f8612 0x167c2824bff9006 0x2322600c2df0a0b 0x17c0e94c038576))) (q (q (w 0xc12602c5350a66 0x11ec44e4c0797f2 0x20403f864a9813 0x21dc1b08a509817) (w 0x1c0c2dc87010df6 0x21de17b8beb0b6a 0x207a5f5cb990609 0x2cec2a94c0d86de)) (q (w 0x140c40945538a6a 0x545874c0f8ffe 0x5f45a48011161f 0x194a608c221044e) (w 0x8845a48011002a 0x1f941528c13844e 0x4400a8672982b 0xaac60bc7f50016)))) (q (q (q (w 0x30660d18221054a 0x306e00383730c31 0x30763dd859f0f7d 0x25ca60fc5750a65) (w 0xbdc1478c0310ee 0xbde21d8b76851f 0x2e4184888317e5 0xa3c375822d17f6)) (q (w 0x2fcc155840c90ef 0x2fec184830707b2 0x58a206c877045a 0x14ca43bc2e505c6) (w 0x29e24b9c57d0722 0xb4a5bbcbbb05fa 0x5dc47889ef93de 0xa941824c0385c6))) (q (q (w 0x28dc4648c2185c6 0x8d45bb4c23881a 0x2dde611840d0462 0xa9c5fc82fd169d) (w 0x28dc46483091106 0x10365bb8c23081a 0x2dde37d82fd0e89 0x308e38282fd0e9d)) (q (w 0x2d4e1dc8b530af9 0x171a612c49d1351 0x28dc14085fd0e66 0x3845cf8a368e67) (w 0x1cf44dc8ac4973f 0x27c431e8b5908f6 0x16e4053874b088e 0xb8c1738a79034a))))))) (q (q (q (q (q (q (w 0xc2418282d903d6 0x2b8c39c874305ea 0x232439985bf0bfa 0x2a0a31ecc23146e) (w 0x26e60848733890a 0x16d43a68a3f0c79 0x10ac5284a83946e 0x2b8c18282e7014e)) (q (w 0x2e7c52840a78bfa 0x28dc2da874d16ee 0x5aa5acc40d0e92 0x2d6435342e185c2) (w 0x2ddc0b981a5014e 0x18f414a8a830e92 0x232451b85b50e9a 0x14d43a340a7881a))) (q (q (w 0x78c0f7856b0a7a 0x17f446f80a70476 0x2ddc28182130c0e 0x308c2da874d1506) (w 0x2142068749146e 0x8bc25e8304814f 0x16e405386850466 0x1d3431e82951506)) (q (w 0x29e51b88c90b6a 0x16e43a6859f0e95 0x28dc61180a70b6a 0x8ee2748bf2814f) (w 0x1fd43f8859f0ff1 0x21fc2cf8b46897b 0x2c00880150ce6 0x70c5aa463d897a)))) (q (q (q (w 0x16e431e86858442 0x29c15282ab054e 0x29e34280a68e8f 0x1f92342c5031631) (w 0x23262fe87ed133e 0x19cc3298b570cb1 0x28de0058011002a 0x103451b88c90fe9)) (q (w 0xa9c15582a5052a 0x5a2053c0a70e8e 0x13a40058011002a 0x23261108aec8e8f) (w 0x28de408859f1019 0x2a0e36f84850f9d 0xe7a58cc0b91679 0x1c02259c0810966))) (q (q (w 0x2bec5bd4b3d86c2 0xc541cb4b5585a2 0x73c5a54af595ea 0xc5c1908aca96af) (w 0x16d459e4b598636 0x16ac37e4b3d8b72 0x180c46e852696ef 0x1c1437e853d0c0e)) (q (w 0x1bfc5a781cb0a4f 0x1bec153840d054a 0x6c414786eb0b72 0x2e7e1728b4e96f7) (w 0x2dec1688b5d054e 0xa3c3758b19051a 0x1a8c21a8ba2851b 0x2dde2a98b7696f7))))) (q (q (q (q (w 0x1bfa5d1c5b51631 0x2cf420682e516ee 0xb6458c870f0e0a 0x1bfa5bbc28f0dd6) (w 0x167c16c840d0b56 0x1bac5bb82d08b57 0x180c4c94bf3851e 0x2c645bb88490e02)) (q (w 0x2fcc11e828f0dd6 0x154c0f785349327 0x308e10e868097e7 0x2fcc5bb828d0605) (w 0x2ddc42488df1326 0x103414786eb1632 0x212438083610df6 0x1bac58c8b771746))) (q (q (w 0x2fd44a04849851e 0x2dde21a89009327 0xc125d1c5b91631 0x66c1844bf5851a) (w 0x2fd40f282e3169e 0x2124146828f0dd6 0x2dee5bd8a508337 0x1bec20686ff01a2)) (q (w 0x2c642da83610e06 0x192c06a8b7a97eb 0x103437f836117ea 0x1bec1498ba30e02) (w 0xa340cd85b50e06 0xb1c182419b9632 0xa3414786eb0336 0x17c1cd419b9092)))) (q (q (q (w 0x16ac380428d80ae 0x2c6416987050b72 0x66c0e886fd00b6 0xb1e424828f0dd6) (w 0x1bfc0d885270df5 0x9540cd81d1081a 0xa3c37588491632 0x66e58c8a8b058e)) (q (w 0x1c0a12acaa10dfd 0x155c37d42c7913a 0x149e08f892a881b 0xdbc4ed8315067d) (w 0x13340d288c48b57 0xa7c48148498612 0x2a2e2eb858a9207 0x2dee14780b90d55))) (q (q (w 0x2e8e35884ad0d45 0x2fd635784af0d45 0x1aac16982d91139 0x16cc35f859f1276) (w 0xdc40158b0b1742 0xe5c1ce89b508d6 0x135c20886c108f6 0x1ae435b85b70d7a)) (q (w 0xcc45fa833913b6 0x124c35686b50922 0x2e8a49dcba30116 0x1ab435a893b110a) (w 0x54352493b8116 0x1ad400586b50022 0x4400586768d4b 0x5924dac7e9002a)))))) (q (q (q (q (q (w 0xb0a5d0c0150016 0x15743fd4bf5851e 0x231c0244c278abe 0x30a608386d0918f) (w 0x190a42bc28f10ad 0x1cc4744c2b89ae 0x242e2f1890a985b 0x1c6a614c1131851)) (q (w 0x2a64617c2f9030e 0x30ce5fd81629863 0x30d60bf81b10415 0x30de2f185df0ef9) (w 0x30e606780c90d5d 0x30ee3a881b90ec5 0x282261ec6150c15 0x22c3ee86bd0c2a))) (q (q (w 0x5400588809413 0x1440364c3f8022 0x1c6a620c1450282 0x44c361471b851e) (w 0x32c3ab4c438216 0x1ada622cc390d52 0x1a42623c1870192 0x62624c14d029e)) (q (w 0x1f5461f4c4b8022 0x540058652987f 0x2d1a626c7e50022 0x61c4744b47802a) (w 0x314621a83fe989f 0x314e3b481871001 0x15fa62ac08b0c15 0x33c3a84c57877a)))) (q (q (q (w 0x31662db85b90ee2 0xb0262dc0cf0511 0x26141684c5d851e 0x317e0d881fc930b) (w 0x592630c1871205 0x16a2631c0d301ae 0x1a424f4c65880a 0x182a633c141027a)) (q (w 0xbf40cd4c698abe 0x190e29e864298d7 0x1b3c24e878913e1 0xc1a636c4470f66) (w 0x8bc1834c6f8456 0x7e00f80e698e3 0xa3c3ab8c4512e1 0x31d60c7820e98e7))) (q (q (w 0xefc4e189970661 0x1bc24cbc7b30f12 0x7cc5a54c7780e6 0x1224243865498f3) (w 0x31ee16e8620890f 0x2c4263ec3630e3d 0x44c3d64c7f8362 0x320e03f820c9903)) (q (w 0x2542642c36f1335 0xdbc0174c878102 0x29261478a489913 0x2872645c36f1469) (w 0x27c42684c8d851e 0x17742aa8912991f 0x32461e3857c9227 0x265a649c28f0c15))))) (q (q (q (q (w 0xee43c4833f064e 0x152c1b58536932f 0x325e1b78874992b 0x315264cc3bb09a1) (w 0x326264dc5dd051e 0x126c1e04abb9576 0x327e2688c9d899a 0x31763788c8118b9)) (q (w 0x148e2fa852308c5 0x28940c98b5f0611 0xa3c04082c30362 0x2534089822d0bba) (w 0x1dc42ee828f0226 0x236c161494d845a 0x266c23c847b0206 0x186403f886d07ca))) (q (q (w 0x25343d6836f0966 0x155c3db87b9045a 0x177414789430ab6 0x1bc42fc85830ee2) (w 0x1ee4116830691b7 0xb642c189430aae 0x2f6c48f48db91b6 0x25362c185dd051e)) (q (w 0x2532512c2ef0c81 0xacc3204bdb90ea 0xc1c18482ef1903 0x41c43386ce9943) (w 0x328e3c487b30206 0x2532650cab11941 0x3102652c77111b6 0xbb456989c904ee)))) (q (q (w 0x280a653c4951562 0x27c44c54ca9875a 0x10f40c187089957 0x26542e282890ad6) (w 0x84c11687b90a06 0x1d5c14787130f0e 0x30d4144443d8bf6 0x1abc622843d0586)) (q (w 0x1ed448f8ca91956 0x1ecc652808b1946 0x17743ab828f0f12 0x236c5ed85830de2) (w 0x2c38ee2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,26598987721399481596559367),(17,62871522110316104501043340),(23,13960298631),(34,7822338328240803946633),(36,95663820357678),(69,1835103),(76,563003285842771994),(81,836881924411169340971496931398),(83,8301877108016723517486),(84,990895282651816076),(92,12550848575),(109,117659959230615),(110,1026919683100868776),(134,123615100291544634567647238),(145,102265051635847),(171,702614870398582801),(173,10847144907794660253702),(177,8412526042313250930856),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,873793445264703622),(190,107214464712872),(197,1468229558448218118),(201,100066833784966),(205,516126),(212,900821639964467334),(214,8597119583838369095820),(218,2170465435547780508135207559380998),(221,14351864145614343323654),(222,2028384577127457100133599765872650),(223,10994736874783114616842),(224,10994736881380184383498),(233,837765199746654346),(234,1053944579064430763),(235,1053937981860438154),(236,1053944578930204810),(237,4243174525351855054870),(251,279807093823697199881435996207),(268,8053899350),(271,616567287988934789903635005634),(285,8375655076012326510764),(287,16616688732438838669006218255830958086),(292,11289920815357093109778),(298,72540161407894961613635614),(300,837769598330101906),(301,1089973376620331187),(302,1089971177462849682),(303,1089973376620322962),(316,4464621033075656900646),(326,13960044683),(327,516155),(353,4929155428245936070898585826721848),(355,9150148073741452017694),(359,68915671597550781978534031),(368,1000293334364073782189368819741),(372,16711647415),(377,265742617940377622),(378,12416393279),(379,4464634536725028732953),(389,80273610948675),(398,14794739153262386675778),(411,194620672491619),(415,963884683024203970),(422,8412701696993644462222),(431,128105319817350),(432,136347294523422),(434,517946396431925270),(435,1486246156249423882),(438,8929282601297611768013),(442,1058466873409249419),(443,1053962173263995018),(458,119309226336310),(474,132506856267918),(475,73449401725068866288173190),(479,8892357587952331268290),(480,8412728724089973784721),(481,8892384613399460028624),(490,12470512453668838203410),(492,12214329375),(496,1094495120404332698),(499,981902380739747986),(500,1089988771796639890),(501,1089990970954113170),(509,981904030141407378),(511,4243161012903637934105),(518,7584210974),(519,9530122311),(529,129207784038539),(540,1026942225639629000),(551,596757225045801650684908077250),(555,1090003066991370454),(559,815237854552817804),(579,123315045737123898500644930),(583,2515266406971510306941989988876316),(597,517963990832963654),(601,111062486999175),(602,1085492868750647490),(603,1058471271456235674),(605,9187505493132019638466),(606,136355684065397),(611,1058448728581857422),(620,194621209395299),(621,38690238458685343916318749),(622,4722875446807511826479),(623,1859799),(638,4058752127206894788655),(642,37783433413509930180640797),(643,1022377595532795942),(644,131956429144110),(645,544997684566941737),(646,13282160193960348811304),(650,136355549880488),(651,131957033337000),(652,136355079848104),(657,21270183535848822244973651831625703450),(659,66195846802871445708161179),(660,66498926812511039862808716),(671,37783396492990287110930457),(672,1094495119531794579),(673,2535581007851665260734022372622370),(674,4464621033075723927632),(676,13429734148749316948012),(679,8744783628215627874498),(680,130307833176236),(681,1080993118353195178),(689,129206374768782),(692,4612194985665668907088),(695,80274080784414),(696,129207784571019),(708,4501528034770401583191),(710,4612235524110098776114),(722,14905523218638552064018),(724,136355885498580),(725,1058466323318309064),(726,134706416484532),(727,136355885252788),(736,1080965077316993168),(742,1103485275215413400),(772,1013431425616011294),(780,117661301325958),(781,806178421851078678),(782,2312442300355490579888528234397714),(783,14315123789751604543522),(784,15089887040847405711394),(787,3318037),(788,3350805),(789,3187015),(790,11548112178695171801122),(791,98967925784622),(792,3186987),(793,120960977158283),(794,14905428604010761609222),(795,3350823),(796,1085496717980950733),(797,3350827),(798,9150675030637351862389),(799,3186995),(800,963869287847886934),(801,4612194984015730008111),(802,7896057741189812011054),(804,3350841),(805,80273610948638),(806,2028448957264014187361744988487686),(807,3318087),(808,14942313105852063088706),(809,80273610948710),(810,15052993570294320398402),(811,1089951383434608754),(812,1080944184179867760),(814,32040223946946570214768650),(815,2711851),(816,3187027),(818,8412566572510404124811),(819,702641815480746012),(823,2271899778577775247328590166507564),(825,1116972981198831736),(826,118211459817607),(827,1053922586415644778),(828,4612167953619255418909),(829,70729023428980979902275750),(833,125903880405126),(834,36574249303446723945619494),(850,810742502202212376),(866,1917155),(882,2040035),(883,68917073748282960992862402),(899,1085495067505434827),(901,544999333096251417),(902,837749804301860922),(903,1859767),(904,136355885326525),(906,14315123807345938333762),(907,981864992377716826),(909,517946396499173414),(911,414381198463688735),(913,563003285842886688),(915,396364600662482975),(916,15101173958),(918,4243165518152532975642),(919,542278793643060787966607294496),(920,98967590600828),(921,4612203982418153283610),(922,38689205319406831364472861),(928,1058448728716075162),(931,124806650757288),(966,977373487780929670),(1036,8264925050529462878257),(1037,78622665596944),(1038,1026942225639678146),(1039,13557637262),(1040,16107552879),(1041,33247747651866065744683025),(1042,4058747620858488348719),(1043,1117015860474355808),(1044,1117015863091576921),(1045,129206576586950),(1046,8264979067335235330075),(1047,8412692696941886718105),(1048,4722911482203815600216),(1049,4722803380417380745247),(1050,981886980193509403),(1051,1080943082252017745),(1052,4722915984153504366654),(1053,129207382008018),(1054,38689795687281932074614801),(1055,1026940026280878283),(1056,8412692695292216623246),(1057,1026937277300359313),(1058,1058448728514674830),(1059,33249260347934903160397866),(1060,1013428675763576985),(1061,13557153863),(1062,1058439924568932382),(1063,129207314882773),(1064,1053944579802652841),(1065,16107036779),(1066,123153356161078),(1067,481917598943272974),(1068,8965991420966902775942),(1069,136355885252793),(1070,4464621033075656671270),(1071,4722911480553876947000),(1072,4612231016111619637304),(1073,396364600662286361),(1074,132506990739681),(1075,8412728727937257545882),(1076,15100256345),(1077,16175079640),(1078,963850593868234838),(1079,16174743721),(1080,132506252411081),(1081,4722803382616404000799),(1082,14631485535),(1083,8412566580757278351528),(1084,33249260347934903093248014),(1085,119859250683962),(1086,707150362641645626),(1087,80273610948732),(1088,1008886590141939808),(1089,16174768301),(1090,8412728729038447321282),(1091,563012083009585200),(1092,1026944424327389378),(1093,14362312799),(1094,107214867234971),(1095,14765744323),(1096,4243030392569378160662),(1097,819735405792378934),(1098,12617900205),(1099,9150593984536427307062),(1100,851283146326614140),(1101,851282596570955932),(1102,563016481593065532),(1103,4169401061505165950993),(1104,102816686686381),(1105,1058448728581857446),(1106,1062978718233223343),(1107,132503769120943),(1108,1121528814071316649),(1109,8658034718),(1110,36876480672772091640733722),(1111,16644833409),(1112,16174776493),(1113,121508719665298),(1114,117659421892654),(1115,936857585822335110),(1116,117661167575174),(1117,15369683039),(1118,8412728724089906725062),(1119,837769594638655542),(1120,16107724911),(1121,13960298567),(1122,995414277253963912),(1123,102266259095598),(1124,102816686661805),(1125,131957099716638),(1126,14362894431),(1127,981847947531182163),(1128,4722929496052367867966),(1129,136354072559711),(1130,136353804124255),(1131,563012083009683516),(1132,16710811702),(1133,601703543487052743029612732502),(1134,1089999759597133854),(1135,1982691),(1136,129207784661162),(1137,38690238463189494440665117),(1138,4501523521823851372599),(1139,102816149790859),(1140,4058499894839288782862),(1141,9150670557827808231592),(1142,131957099716711),(1143,102265051201563),(1144,102816619602090),(1145,1117018616703426774),(1146,132505715417264),(1147,131957100232815),(1148,174245177351909003295848051172846326054978),(1149,1053965469784858720),(1150,123159933321309),(1151,131957301846188),(1152,563016481593032760),(1153,4464503913093844484121),(1154,74962293200718207926231240),(1155,1116994424628682904),(1156,4722911482202070384665),(1157,4243030393119402549274),(1158,16711041110),(1159,8744333220418295857212),(1160,8892384587557446713513),(1161,4612194984015730008106),(1162,118211459793031),(1163,8707908161061572706400),(1164,38690090848701209583083600),(1165,72846340763301508094984358),(1166,37783396483988588099002448),(1167,8053997654),(1168,111063963394187),(1169,8080646800016091431062),(1170,7651115062),(1171,118761685803158),(1172,981884780365078567),(1173,7158129430352400441490),(1174,129207314727054),(1175,74962293200718207926239432),(1176,38690238463187845106073660),(1177,1507389),(1178,4722911482202137485337),(1179,4612231017211802509404),(1180,114359343890567),(1181,121506236194840),(1182,131949046661206),(1183,130307833036972),(1184,1085496168627437740),(1185,7651246166),(1186,102816753819802),(1187,38690238463185095320100893),(1188,33249407921889691792883726),(1189,1085495067169652879),(1190,8965680630255711862843),(1191,8633918497494601515146),(1192,8633913992245169733770),(1193,562999986703556637),(1194,1116996073896181912),(1195,1008927826727501980),(1196,806178421918326806),(1197,9150422825756194070571),(1198,986403778591932555),(1199,114362699333767),(1200,3800308533151081553942),(1201,34156212967058508525740046),(1202,986406529451647123),(1203,3800457151388492054542),(1204,33249260347934903160397838),(1205,252231819058208793),(1206,4464391319254533922841),(1207,68916704763853643288092819),(1208,4243030392569445408790),(1209,8892393622247847624847),(1210,34760085716187645504610333),(1211,990912328639144083),(1212,103915594293390),(1213,96218677321870),(1214,1103514963975757970),(1215,761188061149233288),(1216,132504641192071),(1217,914289554805743658),(1218,56826413369817163855487014),(1219,4722929499351238410332),(1220,14698438810),(1221,1026944424797208770),(1222,132506252443864),(1223,129207314825370),(1224,8006823787225169404044),(1225,74962293214232303195488424),(1227,8892344071105598275670),(1228,8412728729037172129949),(1229,120960977551507),(1230,1058469622188753101),(1231,4722911482203815600184),(1232,8412710712439907877058),(1233,118211460284617),(1234,9150670557827808493768),(1235,1103501219409182857),(1236,8412728726839155589314),(1237,132506990682288),(1238,9187505493132019597506),(1239,1026944423118905486),(1240,4612235524110098907218),(1241,8412728725739174199490),(1242,1053941280395296874),(1243,120410617782426),(1244,4612203982418153299997),(1245,8412728729038447247554),(1246,38690090848701209583083568),(1247,75264524655621865488351426),(1248,4612194985665601798224),(1249,132506252296390),(1250,1482928),(1251,1013429777423040668),(1252,1117016417008984216),(1253,4340792216068984735397028978540558),(1254,102815948423322),(1255,1507501),(1256,123709689503900),(1257,8855486595260711551120),(1258,132506923581645),(1259,563010433071145022),(1260,36875705900513246224801823),(1261,129207314809030),(1262,102816485294234),(1263,123709823754385),(1264,4612235518061576962110),(1265,544965794837291033),(1266,1085489020191482032),(1267,4501275802401184669725),(1268,8670992143371883397274),(1269,132506990739625),(1270,563012083009732682),(1271,70729097265498520043225259),(1272,8412728726838417309849),(1273,8154037410059590205500),(1274,436896997308620825),(1275,5756068777307792465944),(1276,13959913611),(1277,8855220852092679471166),(1278,436896997308817433),(1279,616566986015765833424005963970),(1280,391843957598208031),(1281,986405980098633922),(1282,38689205319406831901335581),(1283,986391685037899933),(1284,73148276912643758413807648),(1285,4722929486155488100384),(1286,614092012594585221007691661490),(1287,12349415569),(1288,38690238350587407987507232),(1289,1058449279075868826),(1290,38690238350587407785787421),(1291,1058463574136561858),(1292,1080993118353580236),(1293,12550865053),(1294,4722929493302514794555),(1295,131953610055734),(1296,544997684231815238),(1297,128655075172406),(1298,7896057742844583190614),(1299,4722929493302515032126),(1300,819751350858530950),(1301,4722911482202070376473),(1302,130307229155533),(1303,8634058122828555862154),(1304,819754099772031030),(1305,896312544523829383),(1306,132506252296327),(1307,1090003059340124272),(1308,74961702841851407526166680),(1309,316950433232094832885995364381),(1310,16174776489),(1311,1441849),(1312,15637807273),(1313,16174940329),(1314,1117015867454570701),(1315,2515308503280075497729613917339700),(1316,4501415414540529909791),(1317,71032804631084653700776130),(1318,4612231014461546618911),(1319,252231819058208790),(1320,544999334170386520),(1321,15101296845),(1322,819708462119526425),(1323,986403780672577675),(1324,3468402267055859392541),(1325,851282596369686674),(1326,101716369547318),(1327,4501442453732627988506),(1328,1094478076094881962),(1329,981853444753825822),(1330,15101239504),(1331,1058469622188777682),(1332,102816283861146),(1333,132506990280809),(1334,1053962173532438726),(1335,1085496168627699916),(1336,15101296785),(1337,11812577437),(1338,123708816728209),(1339,1053937981860438159),(1340,810743601982406702),(1341,16443179189),(1342,1085496168627699915),(1343,806210857444040729),(1344,16175079644),(1345,9150566931049000927325),(1346,4722911482203211227161),(1347,1540153),(1348,11812544665),(1349,563013732814045234),(1350,70730204191756627243262152),(1351,544983389170819097),(1352,1080993118353596618),(1353,1085496718383251629),(1354,12617908281),(1355,11342651537),(1356,837768498281513018),(1357,4722884457306241327166),(1358,1094477525197996179),(1359,2271899778577775247328590166507581),(1360,4612231017211802476632),(1361,13557612559),(1362,129207314268231),(1363,12617949337),(1364,38690238463189494776291388),(1365,1117025214578155693),(1366,12617965721),(1367,102816619405465),(1368,12147990681),(1369,11611119761),(1370,16174776465),(1371,900821090208653446),(1372,1094478076094660755),(1373,8412728714190879137937),(1374,1089975025887764626),(1375,8929066404872709161106),(1376,846779545692643467),(1377,1058449279075721355),(1378,8929215044004330766538),(1379,8892357587952868163778),(1380,8892384605151780503753),(1381,8855495625551522644155),(1382,8892357587952868188354),(1383,8412710713539151020189),(1384,16174743697),(1385,12349513885),(1386,9187505488733100589209),(1387,16711549081),(1388,596758131887771846590951170242),(1389,819708464468508697),(1390,851280396406726710),(1391,8929070911221921120426),(1392,134706416558269),(1393,1013427025824710702),(1394,133056746578122),(1395,132506721845329),(1396,914299451417124962),(1397,517972787932479526),(1398,102816686669997),(1399,8929305124793776562390),(1400,4538408002222931247184),(1401,4612231017211601076286),(1402,119311374614730),(1403,851283146125410358),(1404,8670987639222433071242),(1405,103366643761299),(1406,13556572175),(1407,68916852301775236653883546),(1408,66498447057536491931697290),(1409,396364601467789343),(1410,132504708784326),(1411,36876296263881447094837295),(1412,1117027411990913211),(1413,873796744135131270),(1414,4612231017210728341529),(1415,4624869764775942602002249773301894),(1416,7489927593560938135594),(1417,131957301944492),(1418,129204025663563),(1419,132503702012077),(1420,1491007),(1421,34760676079559146520109103),(1422,36876185380734129878220847),(1423,599229175598864247485581377675),(1424,4464634545523806363673),(1425,1089992620221554834),(1426,1008906378531954727),(1427,8412728729037776109725),(1428,8412728729038245871773),(1429,1026944424595701917),(1430,8412728726837745918105),(1431,36876480744838482845556778),(1432,1121521666642116802),(1433,1121521666306359391),(1434,128107467563142),(1435,119311374540934),(1436,4501528034771005661234),(1437,129207784546474),(1438,12281880606),(1439,517963990832963606),(1440,1085496717980573866),(1441,102262634922038),(1442,1089968428347703312),(1443,8929251051358054056050),(1444,1026919682966675591),(1445,7158183480145401471146),(1446,7158183480145401471149),(1447,98967590600734),(1448,4722911482203815215134),(1449,596755107949724661954672722093),(1450,9187325328253854843050),(1451,8670843516337842946223),(1452,131957167513787),(1453,8375366807148838051878),(1454,102816753819818),(1455,101716571013289),(1456,995415378779332754),(1457,7969898747490334834823),(1458,842269349196808334),(1459,119857237205085),(1460,72846340947976033335263408),(1461,1013422628717961364),(1462,1121521663957368967),(1463,1008906383766847551),(1464,129207314808974),(1465,1089950282781990928),(1466,8929205985121787617370),(1467,4612231017210057261081),(1468,963870387493060671),(1469,100065759191064),(1470,53199082445646305766228104),(1471,12550865077),(1472,1058469622188466321),(1473,102816686669981),(1474,12483256350),(1475,316950433158321369041252646929),(1476,4612235521361185693756),(1477,103366643851434),(1478,12550840490),(1479,1058470170803527855),(1480,68915745429568572125208746),(1481,121510666248348),(1482,136904298954937),(1483,123157516910655),(1484,103915124400158),(1485,9150422813659485626426),(1486,16711549097),(1487,851283145991192606),(1488,68915929865476964667949194),(1489,119856968753176),(1490,96768768655499),(1491,9150670553427144474797),(1492,9150670531985795293352),(1493,1117015863091470423),(1494,1117015867252736089),(1495,684613670324084766),(1496,12282364073),(1497,8634085116382599127127),(1498,8929233021562488823895),(1499,8892357587951592947865),(1500,941344690761965702),(1501,132503232192542),(1502,136901614207006),(1503,16711647385),(1504,1121524962492252266),(1505,136901748301977),(1506,896308694488260742),(1507,1085467577835462710),(1508,129758144315435),(1509,819754100107386934),(1510,8412728728488557338818),(1511,36874525164759746403885085),(1512,37783433147766762685849629),(1513,7969822201690302128264),(1514,4722915980854365241391),(1515,75263159416390583672053896),(1516,8892393618398818992328),(1517,73450287285843906844606523),(1518,4722803382617142591520),(1519,563012083009781840),(1520,4464548966684519170080),(1521,1008892086759727135),(1522,4612231017210325729309),(1523,8670996655768073355406),(1524,128106460790951),(1525,101166345330718),(1526,614091105974070521880817033383),(1527,130305752514731),(1528,103366375415984),(1529,1080993118353236138),(1530,549472143847800858),(1531,4612231017210392829981),(1532,833266548055834670),(1533,16175112368),(1534,963864338032058502),(1535,136347764269161),(1536,37783433413509930180632605),(1537,8633918500243850543278),(1538,8707921672960638042284),(1539,846777346937946158),(1540,995364245246730300),(1541,96217066496030),(1542,129207314751630),(1543,1117025756146180201),(1544,1026919682966675598),(1545,1026919682966675558),(1546,833266548257185894),(1547,1116991675178483832),(1548,833266548257185912),(1549,129206978723979),(1550,1089988765688963158),(1551,8892389113699277291697),(1552,12550856885),(1553,648580472037040158),(1554,68917073748281861346967709),(1555,15704383535),(1556,981870484633411611),(1557,4243237584543737667631),(1558,4058499894839288782865),(1559,4243215040154167599151),(1560,3772973896683362303161559100612655),(1561,8892141388229699272872),(1562,96768767647783),(1563,128655343706227),(1564,963853886832238615),(1565,8633913996085943459883),(1566,4501550550019692281918),(1567,1008905284121591904),(1568,66498447197157976588845200),(1569,85768014356507),(1570,963870386016215063),(1571,5608057922228349820951),(1572,1008885483583037465),(1573,564555065922452710034360025104),(1574,98967590600806),(1575,33249260316405857410867214),(1576,4464630029828476887065),(1577,1116992771199459367),(1578,1008876693463351358),(1579,132506721845393),(1580,1094476967924981783),(1581,3210012722792375828511),(1582,65894352924947275275788338),(1583,6309281903255759478822),(1584,36573806464468972835561497),(1585,7932973744041330139274),(1586,136355885498585),(1587,554663031879285610749623435409),(1588,4722915978655341985839),(1589,516143),(1590,8302030247994227081244),(1591,12617900177),(1592,12617883793),(1593,529893348547263382932085473311),(1594,792729753027199111),(1595,963817602411536399),(1596,71636012991137276994363562),(1597,1012672734756927588787456114722),(1598,914281307998478367),(1599,7490148276539950456930),(1600,7896039728446342111318),(1601,96768768688267),(1602,129207382007955),(1603,8633913992245169700999),(1604,129207314808967),(1605,1085496717913841799),(1606,576529479162904635),(1607,8412728721890614984857),(1608,1085497267669303441),(1609,576527829895462971),(1610,132506923409578),(1611,129206979223647),(1612,15101264017),(1613,1008876693664677947),(1614,68917073725759463754014865),(1615,8412728726287990104209),(1616,963867087817875542),(1617,68010157991044779077787675),(1619,614086269643539713363430056080),(1620,1013430327044579522),(1621,8412728727937928937625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae221ec94d0ee1 0x32ac1138221194e 0x29c45998307060a 0x10f404584951952) (w 0xb0c16c82df0d9e 0x1e243d988db17b6 0x32a465542c38ee2 0x1abc21e808b10ea)) (q (w 0xb0c46d891f053e 0x160c3ab87890f66 0x19045588c728587 0xc141138221052a) (w 0x1ee42ab87b4887b 0x1b3a384c22d0ad7 0x17741478ca1179e 0xafc61a828a8e27))) (q (q (w 0x17741478713188a 0xb02389c757048a 0x1c2438948db9946 0x31ca384c7bb0ee2) (w 0x1eec1818ca1052a 0xb7c367843d0ee2 0x1eec3b8870905b2 0x1c262ee8c5c887b)) (q (w 0x2ac411382210c81 0x229c3dc47139942 0x31cc30582950c1e 0xb6416f86cf0e26) (w 0x177414788750e12 0x1c263ab82450de2 0x1eba4a6c60f1935 0x1774147808b13c2)))) (q (q (q (w 0x9142ee828f11b6 0x1d5c378843d0e12 0x329a46dc7710f76 0x19044a68305055e) (w 0x89c11582210f72 0xb7c36782d9045a 0x1c2446d82d9060e 0x1dc43dd86f1087a)) (q (w 0x1c261768a24887b 0x1eb2161c2c30879 0x2fd221ec1131946 0x183c62a48db8362) (w 0x26563078b86929b 0x2f42512c3ad13e1 0x2842599c5dd051e 0x4f2254c6110952))) (q (q (w 0x160c4a14a1183da 0x3dc013878c970f 0x2f3e13a827b01f6 0x324a5e8c02d06bd) (w 0x143c5b44bdb8bd2 0x2b1c22584cc96d3 0x101e2038144986b 0xf02485c28f1215)) (q (w 0x315626684cf089a 0x1efa4cfc613133d 0xe2c19842c38586 0x31ce2be88f518bb) (w 0x326e39d855f0f69 0xa3c15f4ca38586 0x315a652c245057f 0x184450e4ca78472))))) (q (q (q (q (w 0xa3c04587bf0f5e 0x242a651cca30ee2 0x32be16f8cad820e 0x10f4658c5dd17e9) (w 0x1efc3b886f11946 0xb0c64d8c8c9967 0x1dc43df87bd0c1a 0x87444387b6996b)) (q (w 0x22243dc868d109e 0x13341d083b90776 0x32d443a8495099e 0x1ecc65982df0d9e) (w 0xb0c39d87710f12 0x3232659cca30f7e 0x9e43dc4c8d8c1a 0x32a426a8187132e))) (q (q (w 0x21d464b85390f6a 0x6c40dc87b7191a 0x1d5c3c487bd1966 0x328c64d87bf0e76) (w 0x8fa13cc7710586 0x6cc0db81850302 0x6ce5df8c44830b 0xb120dbc5b104f1)) (q (w 0x1efc2ee828f087a 0x1eec3ab82450de2 0x9e664687be847f 0x325c29c84d51515) (w 0x9143df8c1d04f2 0x2a1c4b842798f76 0xb643ab828f0366 0x1774147843d0582)))) (q (q (q (w 0x1ef43dd82450f7e 0x1edc3ab81b104f2 0x1bc464d823f0372 0x1dc465181b70e76) (w 0xabc18241b38586 0x2f5211fc641036f 0x26b44384279851e 0xb0e4d684d08583)) (q (w 0x126c24e843d9112 0x134424e89ac932f 0x30242674a8b899e 0xf1c2674bd58772) (w 0x323662286f09813 0x132a639c40318e5 0xee42bf4c9b8856 0x32ce16c890a9947))) (q (q (w 0xd324b1c07312c5 0x32d629c842300b6 0x14da65bcb3513b5 0x13720f7c1e303de) (w 0xa3c41c4cb98a06 0x22744348a509073 0x32ee4f884ca90d3 0x9c40b98bcf0525)) (q (w 0x1b742cf86e08527 0x214c47687fa979f 0x17642ed87c890a7 0x32fe2eb87cc997b) (w 0x330640b84810f9d 0x2b02661c1c31281 0x23f42604ac1839a 0x331e2188a14998b)))))) (q (q (q (q (q (w 0x83a664c3cb1605 0x29ac3ed4ccb8102 0xc34188841a94d7 0x103620686fe999b) (w 0xf4c667c42b1605 0x334e03f897a99a3 0x32fa66acc691005 0x175c4034cbf8bb6)) (q (w 0x2041084cd78bb2 0x1f442f0881499b3 0x10c44074cbf997e 0x336e26184c10756) (w 0x1daa66ec5d90fb1 0x183c3ed4cdf8bb2 0x144411b857e99c3 0x88c1064237877a))) (q (q (w 0x1a8a671c1c30447 0x33962088c45019a 0x2052673c1cb1681 0x2e82674c7d107fe) (w 0x4925d0c17d0022 0x2cfa092c0150022 0x309c3054ceb819e 0x25a62af896899db)) (q (w 0x2d1a4f7c9ef05a1 0x12045ee4b478fe2 0x298e531870497bb 0x33be36d81090f95) (w 0xb5a678c5d70f75 0x1f42679cba1024a 0x138c2e14cf58bba 0xdf454f44e389ce)))) (q (q (q (w 0x2b7a1bec5ef0be6 0xd0c0c54a9f8396 0x33e6218872299ef 0x33ca67dc0410129) (w 0x546254cf381ba 0x175c34d4c4b8016 0x240934cfd8d3e 0x17743bf4cff800e)) (q (w 0x44c3a84d019022 0x125c061813e9a07 0x33d62f48cf4892f 0x2cfa4adc95b1011) (w 0x4544404d058856 0x17644024d078232 0x17944054d099022 0x3e265eccbd0fa2))) (q (q (w 0xb4a685c4030816 0x5c3294d0d849e 0x176c3e54d0f8026 0x543334d119022) (w 0x1962333c0110016 0x344e008800b002a 0x345640584810f91 0xb42316c62d0545)) (q (w 0x7cc2bd4d178c36 0x2661b180989a33 0x1b2a68dc1e31741 0x179c4034d1d8296) (w 0x202a68fcc370f02 0x179c4044d218bbe 0x54433f4d238f06 0x308c37f4d258296))))) (q (q (q (q (w 0x349e2ee877c9847 0x34a62f385d90f09 0x34ae30b86111021 0x1c125f1cbe30e09) (w 0x1a02696c6fd0bb2 0x21ea0abcd2502ae 0x177440a487b99ea 0x175c3c04cf58bc6)) (q (w 0x1a3a697ccf50f0a 0x176c3e34d318bb6 0x34c6698869e9a67 0x2fd269ac1490da5) (w 0xb946384d3785be 0x17842f487809a73 0x1dcc2f187cc8bc3 0x17a43a845e18bc2))) (q (q (w 0x2c38b4d3b8eb2 0x1a9269ec0150022 0x5440a7867d045e 0x53c0a586a09a7f) (w 0x1a8c0aa86c29a83 0x1fb46894d419a82 0x34f63e28d3c9a27 0x1b7a6a1c6931895)) (q (w 0x123436d4d45891a 0x10cc3df4d479022 0x8e46894d498d82 0x351440b4d4b845e) (w 0x35361198b9c9a8b 0x353e0a881590d45 0x353c340814f0cf9 0x354e153886e9aa3)))) (q (q (q (w 0x2d1a6aac4330d6d 0x30742f94d5795e6 0xc0260ec7bf0f7a 0xbb45a34d59845e) (w 0x349e6948d269ab7 0xdbc23a802f10f9 0x357622e85dd1a4e 0x15c46afc36f15f1)) (q (w 0x15c60fa870f184e 0x31ac2b88d5d0c15 0x182c2af86d68ae3 0x31ac2b886cb0bba) (w 0x3576635860a8ae3 0x15c26b0c55f0df5 0x131424683a108f6 0x1c046b08af28ae3))) (q (q (w 0x28726b1cc6b0b72 0x15c40a786eb1ac2 0x2876260857198d6 0x159e2f785670b85) (w 0x14f446b850b18f5 0x28c19989db0dfa 0x168c32a87150cc2 0xe9c2b383610b42)) (q (w 0x1bfc25f83a10746 0x17741748703156a 0x1bb437186f70dd6 0x353c0a78b990d02) (w 0x3842b88a1d1a82 0x157c40140a388ba 0x16e467a8cd485d3 0x28e63580a30f0a))))))) (q (q (q (q (q (q (w 0x142e17782ed1a79 0x31ac305855f0f8d 0x33a4051887b0902 0x28c2dc814f0982) (w 0x30845d040a38866 0x14cc29c84ed0a9a 0x348440a456786de 0x1686305857199ae)) (q (w 0x28c3878567184e 0x2bba051cc6b0b72 0x23dc2d045678e1e 0x7d405185678ace) (w 0x28e2dc841118d6 0x157c3e38a0b1005 0x28c2d0ccbf0c16 0x10cc0a78c6b0b72))) (q (q (w 0x34a4693880a8147 0x10446a985668b47 0x31ac0fa85b90b42 0x28e0518433029e) (w 0x35622b3c2ef1421 0x8d445445a185de 0x1e1408987d08cc3 0x1cc46ab8c168dc7)) (q (w 0x199617786648def 0x2032505c11b08e1 0x202a50ec81115e6 0x31a263dc7850372) (w 0x335e3da8cd58bae 0xa042dd89250f7e 0x300a051c0a318d6 0x28744074c038496)))) (q (q (q (w 0x1a645b98a50943b 0x21025b9c69d106e 0x358c3824841862e 0x28e05185b50e06) (w 0x157c2dc88d10e01 0x344a674cc6b0df6 0x312a67acab105de 0x54469286931562)) (q (w 0x348656886969897 0xe7a332c6650601 0x34bc30548419082 0xeac10e84dc9a4b) (w 0x177463444dd8a06 0x31ac35586c10d6e 0x3012693c0a318d3 0x8d4398863d121e))) (q (q (w 0xc1418482d905de 0x243e69781f51562 0x1ffc36b8c011001 0x35742af877b1006) (w 0x34bc4fd890f1a5e 0x7d469385b90e1e 0x26f2487c5b518d6 0x1a7c34b86990a7a)) (q (w 0x168c6358cec93f7 0xaa4634490f921e 0x2be2487c90f0146 0x30061b785bb1836) (w 0x3572634c2330ccd 0x349e0fa8ced9042 0x205c4098cd51001 0x335663585b90b6a))))) (q (q (q (q (w 0x31ac2dc88d10d79 0x1b0405186b70abe 0x4644e640a38146 0x59429c41c98392) (w 0x34a62eb8730939b 0x1cc67e4d4f968e 0x2fc40d8821303fe 0x182c6a782e311e2)) (q (w 0x243c58b85b918d6 0x7fe05182a915a2 0x200c36b8cc70f69 0x286c66a81ff0abe) (w 0x16ec48780a30552 0x199e36a866683ff 0x13145b983ab1a8d 0x25343df4b738982))) (q (q (w 0x12c45b984310f72 0x7fc676494d8b7e 0xb8c1814b7383ea 0x2bb40e58bf297e3) (w 0x2bb45bf8d4e95db 0x243c0ff8b730ae2 0x16e446f80a30552 0x1ffc28286d683ff)) (q (w 0x157c6ae45059006 0x16e44878a1b0a0a 0x8d418182d919aa 0x141605182a903fe) (w 0x255e23a895708f1 0x2bb61b785390596 0x2bb25b9c5d70f7d 0x141465f85710c72)))) (q (q (q (w 0x286c25882350606 0x16e446f890f0552 0x15c2282c0a303fe 0x2534576ccbf15de) (w 0x7fc54b85051042 0x286c2dc88df0b76 0x33544878c6b03ea 0x55a0ffc0a30552)) (q (w 0x28c0ff82a91436 0xb946344505921e 0x1b54182830905c6 0x14140a58aaf18d3) (w 0x243c05182a903fe 0x7fe50d8c688147 0x28c38280a319d1 0x14166498a988147))) (q (q (w 0xc1a487cbb30f6d 0x1e0a557c2311a32 0x1aac3c287810a7e 0xbbc458453f851e) (w 0x2ece1408ce49163 0xb12634c2331a95 0x1f9460942c5851e 0x280e1908a029827)) (q (w 0x285a56cc32d15b1 0xc7c5db4a178642 0x21261598848976f 0x26f2471c61111c5) (w 0xc8465449bd8c26 0x265625289949953 0x137258ec5e71639 0x17744a344dd8c26)))))) (q (q (q (q (q (w 0x23ae5fd88ea928f 0x6f2053cc6b014d 0x1394337415d82ba 0x9e62f38278837b) (w 0x2da2149c2750525 0x57c0c244e5864e 0x6162528a0482bf 0x2bfa337c2f912d1)) (q (w 0x18542e349699312 0x129e2538cda940b 0xa2a0edc4a503b5 0x15744a44aff85f2) (w 0x129625287349293 0x27ea39ac28f1475 0x176429149fb91da 0x23e627188f88a47))) (q (q (w 0x2eda190c32115b1 0xbec62d4a3b8652 0x25c6147897095b3 0x2c724dec5571379) (w 0xc7c2724b1d851e 0x13965fd8c72863f 0x372252c14b0949 0x23c429a82d109da)) (q (w 0x199c29e88e291e3 0x26d468987310c7a 0x274c18448e38ae2 0x2da60f48ba093a7) (w 0x1edc3dc821d10ad 0x2ec61198bb0976f 0x1a3c3e784dd0f95 0x14f43ec44dd8f8e)))) (q (q (q (w 0x31ce1ff87ca98b7 0x2bb63878aed1a4d 0x1b5a663c3b913b5 0x23bc3e388030e66) (w 0x335619989da8e67 0xee41ff88630f8e 0x157c37d8c270d6e 0xccc66343ff95da)) (q (w 0x175c38286c110c6 0xffc6ae8cbf0ae2 0x331c2b843ff95da 0x1ffa663c333197e) (w 0x331c3058cdb8abe 0xffc38086bd10c6 0x1ada1ffcaed18d6 0x1af436088d10abe))) (q (q (w 0xffe63583ff086a 0xffc3df8cd70f75 0x47453443ff98d6 0x1a7c2ec8696998f) (w 0x1af42f186aa99af 0x1a242f4868e99cb 0x1f7446887e099d3 0x1cc10e88e891a3)) (q (w 0x26f629e89bc99db 0x116e2688a6508b5 0x2f9267ecb9b0ee1 0x15641004d1985be) (w 0x351e08586e09a4f 0x1f3c54189750f05 0x1416697850492eb 0x25d636f8975102d))))) (q (q (q (q (w 0x2ffe2e48af317fd 0x101e24d84070999 0x1bcc347814d0d61 0x19fe0a6867e9a97) (w 0x1f743f088fd1139 0xa9c2824d4f8fbe 0x27de4fb86a29aaf 0x356638281470dc1)) (q (w 0x357637f81470db5 0x358e17282e3182d 0x359617282e3168d 0x1b9c267883f1589) (w 0x281e1738a06907f 0x1f82562c2ed0601 0x359e3ef87dd15e6 0x305a6b4c2a50ded))) (q (q (w 0x35a418282e307fe 0x2bb46b38d531106 0x19fa6b3c0a318d6 0x349233fc9f7028e) (w 0x305a6b3cc6b1ace 0xb8c5a3873117aa 0x11345634bd585b2 0x2f546924d69899a)) (q (w 0x23446a9830903d6 0x359c15483050146 0x1f5a468cc6b15da 0xffc4004bd58abe) (w 0x23442af80a317aa 0xee44f984ce87ff 0xb642ff82e90b3e 0x157c18280a30fae)))) (q (q (q (w 0x2bb446883ff0552 0x2004468855f0ffe 0xba62da88d10abe 0x8a1ffcccd0f0d) (w 0x154a011c4d11322 0x10d435c48d183e6 0x16e417449918f6e 0x27ce29e8b2e85d3)) (q (w 0x1d3c3638be50e79 0x129c34e46c78e96 0x1a92253c7df0f7a 0x23c217bc63d05ee) (w 0x227c3ba473d839e 0x23c6147877f0d12 0x2bb63b884310ee9 0x15aa478c28f11e2))) (q (q (w 0x34bc4a68cc50862 0x1dd426d86d28ad7 0x15ac3f087dd0f82 0x203c41c880089b7) (w 0x2d645a5456b8f06 0x167c590494d839e 0x1cec3a286a7165f 0x1d2c3a4874d0e9e)) (q (w 0x17245ff8c0e8e8b 0x1ed421a86b68e93 0x1dec5cd8aa08e9f 0x1dc43c287810efe) (w 0x1e0a5ffc28f16b3 0x2cbc3bd4c0f9926 0x1dc43c287810efe 0x1b02597c7830d56)))))))) (q (q (q (q (q (q (q (w 0x1a8635086bd17ee 0x2bbc3da87330ffd 0x237c3a487338aae 0x154a662cb2f051e) (w 0x25d2666c2e5039e 0x25d63de881315de 0x18f43988aa91a25 0xb6417182e5136a)) (q (w 0x324c5ac4aa98ae2 0x2d6642985711552 0x214c5ac8d63181d 0x333453c4b598ae2) (w 0x3492607c2e305ca 0x237c3998b2f051e 0x26e457787ca8e67 0x20443dc86ff0db6))) (q (q (w 0x303c46f8733101a 0x29e2399c8df16b2 0x26e646382e305ca 0x14fe147853f0ee9) (w 0x29e6403855b0ffd 0x2f3a4c9c99311d5 0x2dd42fa85f1090a 0x266c32b45f18be2)) (q (w 0x1bdc17b8c3e965f 0xa541528c1910a6 0x89c46f83050e7a 0x3334554473d8442) (w 0x237c113873d1553 0x214c17b86f68e7b 0xa541538c3f182e 0xc1c18482e5199a)))) (q (q (q (w 0xbde46f873d138a 0xb8c66688e3187d 0xc2418288c9044e 0x142446f82f70552) (w 0x18bc4308d1285ef 0x30641108c15175a 0x2ab414a82a50346 0xbdc1738305060e)) (q (w 0x344a17bc2e90a12 0x305428286f78aae 0x14161108227054a 0x182a26dcaef09b5) (w 0x1bd239ecd2f11e2 0x23260ab86911a6a 0x1cf43ef8d45094d 0x136a253c8c910a6))) (q (q (w 0x25d446488df11e2 0x129e11588df094e 0x205c4048d451261 0x214c50e87490fbe) (w 0xb6469788df0a6a 0x2eb429f81e503e6 0xc2417882950552 0x129e25389c5060e)) (q (w 0x305c31e8a511825 0x141418282ed1a26 0x88411384a7175a 0x304c2188a5089b7) (w 0x33d461f8c170c7a 0x136c55687131562 0x136e25382270442 0x344c2ab87e502c5))))) (q (q (q (q (w 0xbbc29fc2a71aae 0x136c4e283070612 0xba428482f7094e 0x129e174874485ef) (w 0x344c320843510c1 0x306460a862f0d4a 0x89c1828295054a 0x89c55484db8442)) (q (w 0x129e17488df094e 0x1b1a284c47b126d 0x26e44248453107e 0x1ce43a1874d15c6) (w 0xc1416c82f705d2 0x26f44da46c78552 0x84c46f8c13199a 0x7ac17182271a26))) (q (q (w 0x18bc36382271ac6 0x129c154830505c6 0x29c02444a785d2 0xb9c1828aad09b6) (w 0x29e17b82e9094e 0xa9c5fc823b1551 0x29c183830905ca 0x51c37d40a785d2)) (q (w 0x89c399423b8dae 0xba44638505060a 0x18f459042a7814e 0x304c3528d13182e) (w 0xc1415382ed0e12 0x231c11082270a0a 0x1dfa153c2e9014e 0x129e3c287811542)))) (q (q (q (w 0x134457a84530871 0x155c2a283a1099e 0x1fc60d44db8a06 0x182c2a2c8530a0b) (w 0x129c14784db0cb2 0x2ee408044a79a5e 0x292c42944db89a2 0x194c147860b0026)) (q (w 0x113422984a70ef6 0x34406a84db0856 0xbc40bd827b0526 0x88411582271a5e) (w 0x2d1a068c2a9060a 0x18bc609863d10d2 0xbdc06882ed19ea 0x29c4638221044e))) (q (q (w 0xaa418282d905d2 0x20e45a140d1854e 0xa04068880f1002 0x2872068c0a71a5e) (w 0x31cc37f42938e92 0x2bbc40687b90d76 0x237c14988530aae 0x2e6c21a86a08527)) (q (w 0x133423d8d2f183a 0xb645ff82930856 0x2bcc66288528527 0x200c3ff87fd0e9e) (w 0xbbc2b58bff0526 0x231c69782f70a7e 0xc1c4e282e9014e 0x34418482a9052a)))))) (q (q (q (q (q (w 0x3464dc8c06814f 0x34411689c51865 0x2e9c18340d19aa6 0x29c06881790462) (w 0x10c43df40a785d2 0x16e405340d18fc2 0xa4e1778894814f 0xa9e3be855b0ef5)) (q (w 0xaa636b855b0db1 0xba63e3855b0f91 0x204217bcd5d0d75 0x175c40b44a78bae) (w 0x15ae0a386d28a7f 0xe6a350c481126d 0x1b72363c537040a 0x2fd2384c6bd028e))) (q (q (w 0xa94569471385b2 0x29e2dd80a6854b 0x1cce37f8b510e05 0x1ce63bd85e90f8d) (w 0x27dc36181530d01 0x51c5a741538cfe 0x54c11786a50cce 0x1dfc2ab877a8cff)) (q (w 0x1d0e2ab87d68e7b 0x19ec10547458fb6 0x305c2188c3e8cf7 0x11ec41d47498c82) (w 0x178c3bf474d8796 0x1ee421887da9073 0x2bb43c1483f901e 0x21a6113830890c3)))) (q (q (q (w 0x22563ba85e70fb1 0x231e6218c290de5 0x2e82471c2330601 0x20f44fd48f18386) (w 0x155c400483d8a06 0x5942a94931901e 0x1bde37b8c4c926f 0x194a4bac5570d6d)) (q (w 0x266a4dcc6590aae 0x1c5a4fbc36f1522 0x3da386c70d0bd2 0x1e3407b49fb817e) (w 0x17a43e5478d81f6 0x177440b4a1d8efe 0x156c33b4aa98f06 0xe0c4d24aad8ca6))) (q (q (w 0x29b41cb8325065a 0x2aae2a68aaa95c7 0x2c861a7835301f9 0x15fa5a1ccf10f7d) (w 0x12d41cb4b518452 0x273644789cc96b3 0x2dd637d855b0df9 0x2e6e02e80550c31)) (q (w 0xdc403f83e10c31 0x2ee623d8c7c974f 0x1eda5e7c3db1111 0x26b25fcc6fd095e) (w 0x28d45774bff86d2 0x222a603c95106de 0x1cc5db4c0f8c86 0x303c37f4bb78de2))))) (q (q (q (q (w 0x1bec26b88b50dd6 0x1c3c6008bf90e02 0x2412607c5b9095e 0x22c51a83b91302) (w 0x2edc3464c159176 0x30546078771135e 0x22d42da88bb001a 0x26be045870f1802)) (q (w 0x1bac37f86430e09 0x190c5888a348c87 0x1c0437d81b909ae 0x180430284af0dd6) (w 0x190e04585b9116a 0x6e45db89831469 0x1ed43b8868d09ae 0x22c5fc8643124a))) (q (q (w 0x26bc03d88b50502 0x190e38780071abe 0x190c0c88081180d 0x1c045870f0b72) (w 0x181420984f88c87 0x222c29e81f68827 0x22d45fc88dd03ef 0x1bfc46a86fb0a06)) (q (w 0x26f437d44f9895e 0x13e24c1c4af0dfe 0x7da27cc5b90b6a 0x1ed43dc84d70a06) (w 0x235414084f9124a 0x7de45a8bf90b6a 0x2c5c172823116a5 0x29f42898c030016)))) (q (q (q (w 0x7dc51a83b9125e 0x32a432185b51176 0x27cc3dc41f78116 0x222c4c189250f6a) (w 0x235414086010c0a 0x33640d88bf90b6a 0x2040c8820f0426 0x260449744f983ee)) (q (w 0x7dc04084f90772 0x22ec2da808b1952 0xeb43878a1883ef 0x7dc1b78a35005e) (w 0x12f452841f78116 0x26a43fa87e50fda 0x321a27cc42b0116 0x68c47841918322))) (q (q (w 0xba321c20f0422 0x23c6006808b1112 0x7de43a85bb03ed 0x260e3e384ad0df5) (w 0x26be3e884ad0e09 0x26f637c84ad0f89 0x2e9a0fbc5bb03ed 0x73416b49f39736)) (q (w 0x192c2568716946b 0x1f2c25686fe8e2f 0x1bec12a87009623 0x21b4257864a84ab) (w 0x1ed425786fa962f 0x1ee425786fe96a7 0x104e2098a50974f 0x140c38088dd06c2))))))) (q (q (q (q (q (q (w 0x104a5dbc8d5095e 0x140c25788dd167a 0x2ba4284899a8827 0x222c20987bb09ae) (w 0x16e45fc85b511aa 0x2c5c5d38b5310ea 0x16e446f8aef03ee 0x48458f441390ea)) (q (w 0x12441f448dd801e 0x2e6c045847908ea 0x16e443a800f06e2 0x1f320fbc1f70826) (w 0x260c5508255095a 0x12b437e42559622 0x12b438044138f92 0x16ec0fb4ae98f9a))) (q (q (w 0x2a862158aa083ef 0x2bbe18a8317072d 0x12f62fd84bd1061 0x20c600980170cb1) (w 0x1c5e00980170e2d 0x2c7e30086050a49 0x2bd43738c971591 0x22ec466886b099e)) (q (w 0x21d404583b91406 0x29f20fbc1f71593 0x24ba482c90509d6 0xe2c497ca6f09d6) (w 0x2cf65718339134a 0x29f20fbc5bb03ed 0x2bd41b7890506b6 0x3006267808a94fb)))) (q (q (q (w 0x300e27584ed0af1 0x27e61b889f908e9 0x25da5ffc31717fd 0x12bc346497787c6) (w 0x301e5d3821d1846 0x1dc63b884af0dd5 0x10764d4841d1339 0x267618b83691351)) (q (w 0x12f63f284bd0fd9 0x1d5a27cc36909f1 0x303e0fb86e9095e 0x1fd260ac4af0e01) (w 0x10ac22289a9097a 0x135c58f44bd8116 0x12f42664b1f8a7a 0x223c60083b9075a))) (q (q (w 0x2a843dd44bd8116 0xee45d38b53176e 0x2354445808b1802 0xdc446e4aa1897a) (w 0x22c55084cc91bb 0x22c60083b908ae 0x30544864aa1897a 0x11bc1b18b1f121b)) (q (w 0x300444583b9174e 0x2d4c5fc808b1542 0x23943b8446f897a 0x22d258fcc0f0c02) (w 0x2ede1098c070966 0x31d45b685170ba9 0x22d41c8846d16ca 0x221c1098c07176e))))) (q (q (q (q (w 0x135c58f88dd162e 0xf2c1ee897d121a 0xe845fc8b5308de 0x22241dc8ba70766) (w 0x300425d888b0776 0x2a8425e88bb111e 0x12f41dc84570116 0x1d6222bc08b1802)) (q (w 0x11b60fb86e9095a 0x10ac22389351745 0x21d404585fb131a 0x2ba4469859f08da) (w 0x326c12a446f88ae 0x956469808b08de 0x24644c1446f88ae 0xe841dc8b110a7a))) (q (q (w 0x18142fd841308de 0x11be22b88d30116 0x12b618b836b1351 0x95622b8255135d) (w 0x12b44d488f10e2d 0x26f443a808b087e 0x26bc23783ad099a 0x16cc22b808b04aa)) (q (w 0x1c5a12ac45710ea 0x16dc12a4457801a 0x266c0178b1688df 0x24745a944ad93f2) (w 0x30041d083b9174e 0x222c46a8bf90116 0x2ecc64644bd88de 0x12f246ec2890e2f)))) (q (q (q (w 0x12b225ec2550b62 0x22ec64b883b179e 0x22c44784bd08de 0x16dc43a446f84aa) (w 0x22f212ac25508de 0x124c22189a9062a 0xe5a237cc030922 0x11bc20f8aef09f2)) (q (w 0x134412a808b088a 0x24ea237c5b70116 0x2702256cc63150a 0x1f943f484bd8a06) (w 0x18143f687f90fea 0x343c25e879c89f3 0x343d588310f4e 0x16cc50c84f9110a))) (q (q (w 0x124c30283b909be 0x11bc1d082550116 0x1b3c25786c288df 0x11bc12a808b092a) (w 0x11bc0fb85bc895f 0x7dc4d6898a83ef 0x22ec46682550926 0x22d20fbc08b08de)) (q (w 0xcec58b89f309fa 0xcc460786050666 0x95424884931176 0x140c0fb88cd0116) (w 0xcee2378ba716a6 0xcec4a385410ee1 0x11bc445847b0bf6 0x12f60fb84af04aa)))))) (q (q (q (q (q (w 0x1dc227cc46f1591 0x251c16c846b1572 0x17ec19d88d7097a 0x23540fb84af08f6) (w 0x2fe427c8ba70a7a 0xcee12a846f1116 0x6c404089671169 0x1dc42cd82d510b2)) (q (w 0x17bc4a382d90b3a 0x11ac1b8807111ae 0xcec1cb839d08ce 0x1b1427c8ba70a7a) (w 0x11ec30085fb17f2 0x22ec442888b181e 0x12bc04588cd04aa 0xcee23781f716a6))) (q (q (w 0xcec1b78af51315 0x22ec4668255110a 0x7dc2d8808b08de 0x22c1dc8b3c83ef) (w 0x7dc4de887504aa 0x26bc28482548677 0xcec58881f70826 0xcee0fb8ae911a6)) (q (w 0x115c4de89a910d5 0x27540fb88750116 0x104e0fb887509be 0x2a44237c43909a1) (w 0x7dc4de82550116 0x21d422184d0895f 0x137c25781f70116 0x7dc43a833b0826)))) (q (q (q (w 0x10a42568534895f 0x15a41b9838f0a76 0xff44d78a910b3e 0x12bc1d084c91112) (w 0xcec2098b110a06 0x17ec57484df1306 0x21d412a808b0c0a 0x234c22b846d137a)) (q (w 0x7dc43a85b703ee 0x22e0fb88750b66 0x215a0fbc9bb099d 0x1c44182425580e2) (w 0x5a40b789368677 0x104e23384ca871f 0x226a22bc1cd1451 0x11b61848307120e))) (q (q (w 0x12b63f687a10661 0x3e407f82770189 0xe1e1c38532895f 0xae225ec08b0c15) (w 0x183440844f9938a 0x351c3e844fd8c26 0x1834307880e8a13 0x17ee04589d88ad3)) (q (w 0x35443598c490de9 0x18166258c3e8c03 0x6da261c08b0985 0x22c52c460b85da) (w 0x130604584c08ee3 0x127a418c8711331 0x2e7224fc325064e 0x15345a74875846a))))) (q (q (q (q (w 0x222e2bf857d0a22 0x279244dc08b1925 0x182c61f48b5870a 0x278245dc8751162) (w 0xf1426848bd8116 0x233610e866e878b 0x6b61c2838d0359 0x1f6a27ec4fd102d)) (q (w 0xacc43448d398b6 0x1186045846090d3 0x235605f80d301f1 0x17ea478c08b17b5) (w 0x31bc30045fb8bd2 0x13f62b484fc921b 0x14f629e860f0bdd 0x15a612781c301b9))) (q (q (w 0xb4a1dbcac1076d 0x5a22b4c2d50ad2 0x5941684919822a 0x2b041db8859022a) (w 0x246608c8918876f 0x2e0a469c8d30fc1 0x7340b2491d8566 0x24ee0a88d30926f)) (q (w 0x259e6958ce10fc1 0x30f24c1c0eb0279 0xe84252498b8116 0x22c20a49af8afe) (w 0x131604584c4882b 0x12fa231c08b08c5 0x22c20c44bf8116 0x106e045841a8833)))) (q (q (q (w 0x119220bc08b082d 0x22c44f44658116 0x26f60458af2913f 0x2a6a39ac08b0e69) (w 0x22c02449c18116 0x27660458be08093 0x148a4f0c08b144d 0x22c13c45238116)) (q (w 0x28e04580a284f3 0x2852456c08b1159 0x22c1ff49e58116 0x29e04580a687ff) (w 0x12f2045c08b0e5d 0x184440a472f8ab6 0xcfc1c18a8c93e7 0x13421c1c3b90afa))) (q (q (w 0x11ba4fcc3b908a2 0x1c1a237c3b90fe2 0x1c1e1dc89ad0b9e 0xcfc383846f1319) (w 0x1e8c3f885b313f2 0x1c5c374446f8772 0x300c5ff4707988a 0x1c5e22283b915ea)) (q (w 0x2fec4fcc22d0091 0x1dc62428770942b 0x1062513c0cd0831 0x61c57f4a598666) (w 0x15340f7857c950b 0x11be2d8846e83df 0x5c40d185510b01 0x1bec50087609537))))))))) (q (q (q (q (q (q (q (q (w 0x223c61a4aa18f6a 0x2b842bb85d49573 0xc2455c8ac189a2 0x2b262378583060a) (w 0x4c1e182e315f1 0x26ec21c84c902fa 0x2ae443a8aaf045a 0x173c2288309060a)) (q (w 0x64a564c6e51592 0x5f44dd4ae9805a 0x174455c8871155e 0x2b242e982b5055e) (w 0x2b261dc8c029573 0x26ec2654ab99572 0x2bfe2e8857a95e7 0xabc0b14b118606))) (q (q (w 0x2f441064b17856a 0x31dc3464b1f8416 0x344c3078730967b 0x2e8e15a82af16a7) (w 0x2ba61068ae90415 0x130a5d3c60f1029 0xe725d9c6dd091a 0x13942684bb780f2)) (q (w 0xfdc04f864c979f 0xfde2ac84bc813f 0xbb409a897f168d 0x185c1fb413585de) (w 0x3b4184464d851e 0x25fe34d8b45012a 0x2542d08233168d 0x3a607480eb0182)))) (q (q (q (w 0x193611c864d1019 0x25402080ed0cc9 0x17844bf874b0c9a 0x15408c811b0f02) (w 0x1a6c35e87f100ca 0x17861568b4680cb 0x207411782330202 0x3a404b8095028a)) (q (w 0x49a04bc7a30fe2 0x9fa326c45d03fe 0x1f3408e825f18ca 0xab45eb81010c9a) (w 0x4d43d18233168e 0x1b74098806900ce 0x178615985e08263 0x25c03381310602))) (q (q (w 0xac06a8025026a 0x1af405680650cae 0xc22032c6dd0d36 0x35603380978bc2) (w 0x9fc05781ff04bd 0x28c0a084030b52 0x3041768bd717a6 0x1d2c4068b470c2e)) (q (w 0x8ac11c8233011e 0x19c03485e101aa 0x33ea034c6dd0f46 0xbbc1768b470466) (w 0x1b7403480e9027a 0x2d1c060845e80d3 0x25e04b80890466 0x19c17789830b41))))) (q (q (q (q (w 0x1b740328069012e 0x5440a586bd0d36 0xcc2032c701029e 0x3fc04e83550762) (w 0x3045a382330082 0x17843d187f10186 0x1046ad40699566 0x178403480f7027a)) (q (w 0x238c5a340699566 0x17840608137012f 0x23c5628b468147 0x1a405180f70082) (w 0x1a6c36e8ab30bc2 0x19438081510296 0x1045588b4680d3 0x25a051c5e101ee))) (q (q (w 0x178405181330182 0x3e440e809c812f 0x30e1fb874a8147 0xe5a04bcab3012d) (w 0x25c36e40d594b2 0x1940a8814b0d36 0x22bc25e406580d2 0x196032870080d3)) (q (w 0x1af404bc14f0e01 0x183c25e406580ca 0x4c630984bc81d3 0x12f2099c0910289) (w 0x8ac06141359a5e 0x97e27284ce83ff 0x30a1d8c239078e 0x7fc04e813b18de)))) (q (q (q (w 0x133c1ae8495197e 0xeec3ee413b88b6 0x29c1ec813b00ca 0x204c1d8880d0c26) (w 0x1c0464f89a9135a 0x1f743d187f114ea 0xa3c061413b80ca 0x7fe11a84e48187)) (q (w 0x4ec34d814d0e01 0xd8c5e4413b8d7a 0xf6665f84bc8763 0x16d405343f7892a) (w 0x4ec384870088b7 0x1a6c0a487008277 0xe2c36e857d0472 0x134426789f11332))) (q (q (w 0x1f7451d87a30fe2 0x1f741dc813b00ca 0x4e4529445f80ca 0x27c407b81490dba) (w 0x8cc42481a50d36 0x1c0409d87a30fe2 0x1943ee83050612 0x183c5a280c28273)) (q (w 0x1b7440a8d2f0292 0x2d1c6b282ed0f02 0xc2418281eb0272 0x30e380845f101a) (w 0x2dac34d81490db9 0x27c42f082ff045e 0x1943ee87a30fe2 0x315209cc13b01e6)))))) (q (q (q (q (q (w 0x1b740a4869b0146 0x4e418381f105de 0x1e8c3f880f301ea 0x178438080650fba) (w 0x1a6a051c13b0186 0xbbc36e81491932 0x1b7207ac70101e7 0x1a6c2ac814907ee)) (q (w 0x4e6110822f0e96 0x28c26680f5060e 0xadc2f088130c26 0x1943ee80c305ea) (w 0x1c0422f880d0276 0xbd409c87008147 0x28c07784cd0bc2 0x204c30980650fba))) (q (q (w 0x117c406813b056e 0x30c07983068187 0x1943ee85e101de 0x28e05187010276) (w 0x359417e85590269 0x2d145d382330e96 0x203436e81490d36 0xc24182870108be)) (q (w 0x2cb442440c38146 0x7ac0618ab1168e 0x1fc40518309060a 0x4ec03287dd0f46) (w 0x15c41b68cbe80cb 0x133c51284cc8147 0xd541a789da8187 0x31ac2ac896281df)))) (q (q (q (w 0x336403f816681e7 0x4e6517839e81eb 0x280209dc1cf1451 0x121445642f5848a) (w 0x87e2c1821e87ef 0x117e008800b161d 0x764003807f17f9 0x1c5fe41d583aa)) (q (w 0x2b7a2d4c1d714ee 0x1b9429a464d96ba 0xac615885d48e13 0x29b2471c4d70fb9) (w 0x1c3c506496386a2 0x77c5fa470f8b36 0x31407c41e183c2 0x25fe2d98788818b))) (q (q (w 0x11924c1c50f0afd 0x347c25e44658226 0x28362ad87d8935b 0x200a512c2251699) (w 0x197c0df4a2f9a66 0x71c111436786ce 0x197e23d84608447 0xc22529c3bd0af9)) (q (w 0x73c1168b4b1722 0x29b630684bc94b3 0xaac3de860d014d 0x6cc11c87bf0612) (w 0x30240ff84d08557 0x1abc0aa87af078e 0xb9c32086cf0566 0x34e455a89c50612))))) (q (q (q (q (w 0x55615587890472 0x7fe1e38bcf1811 0x1efc30788d9014d 0x5543dc81b30502) (w 0x2ec461086408557 0x1efa46cc2ab1a72 0x8ac39d8559149a 0x4743d687bd0f72)) (q (w 0x1bc40a386cf128a 0x1abc0aa89c50eae 0xb8c18282af055a 0x1bc20aac8d90556) (w 0xacc36786af028e 0x8cc183830905ce 0xaac69c81550c82 0xaae17382d482ab))) (q (q (w 0x1a343d781510de1 0x14a450d48d982aa 0x184c05381b305ce 0x133c56383890f72) (w 0x11344f88c6d0f7a 0x23643d9878908aa 0x1ecc3c48b2b0252 0x524378452991b2)) (q (w 0x55434685290d9e 0x1abc0a686f08a53 0x5560aa868d0a52 0x14a62da84fd08b5) (w 0x1a3651d89991ad1 0x312357c2b31435 0x130a062c32706aa 0x8845a543558756)))) (q (q (q (w 0x190246cc1c305ca 0xc0a526c2e305ca 0x176425e4a77855e 0x2b1e2ec8b88958b) (w 0x3ca074c5d901d1 0x155425e856d0a42 0x29341824521843a 0x2d0c25e456d941e)) (q (w 0x6cc2b68b3c961f 0x15b40d94b2d8e76 0x1d5c0c38b2d1396 0x15b639d855916f2) (w 0x1ed24e5c5d70979 0x1564474456d8ada 0x2cf605b825c965b 0xc1a5a1c4530789))) (q (q (w 0xab46404b4d8426 0x237646e87569713 0x1d5c5c8c1870f69 0x2de40fe4bb18e76) (w 0x2f265d8873b0ab2 0xa545bc89850ead 0x6c45d881b30ada 0x23724c2cb4d1792)) (q (w 0xb945c4829516f2 0x2e442b689850366 0x2ba22b6c73b0eae 0x155c25e48dd83d6) (w 0x2d3605c81b2930b 0x1edc2aa80e90f7d 0x2d6a5a6cb4d01d3 0x1ed42a9891f0aae))))))) (q (q (q (q (q (q (w 0x23640e785610b06 0x6cc3c4856d169a 0x73c46f8552923f 0x2d3448f878911b2) (w 0x247e0d985610ada 0x2bec02a8cd910d9 0x211410586451426 0x15b40fa82bb039e)) (q (w 0x3a448f817f0366 0x3a63ab86f105f6 0x15b62bd8c791281 0x14e2322c5bf0b79) (w 0x834454857f0722 0xc0a48fcae9163e 0x70c4548b17149a 0x247c11687b3039e))) (q (q (w 0x6cc32287bd045a 0x191646f80e90f72 0x2c3a48fc55d0979 0x1cec5bc87b50abe) (w 0x293411f46458c8a 0x18343de888310ea 0x6cc32287bf047f 0x2902322c0e90f72)) (q (w 0x293407487b9046a 0x14742314a418366 0x73c4c94b0f8bea 0x28945a581ab162e) (w 0x1e245bc822d114e 0x6cc07487b90f66 0x29041834a259482 0x2d6e56287b6969b)))) (q (q (q (w 0x250c423c55f108d 0x190412782d10362 0x160c3ab82311713 0x6cc07487b90c8a) (w 0x69c1098a251482 0x28945a689f9169a 0x1ee24fcc0e90f72 0x2e22512c0e9045a)) (q (w 0x1d5c11a8231149a 0x3a43dc86450b06 0x1cec5bc82130366 0xee43dc4a25944a) (w 0x3a43dc857f01d2 0x2d6a520ca2513f2 0x2162526c7bf047e 0x2b0c1818bad16da))) (q (q (w 0x123436782e71942 0x29342a684c3098a 0x1ebc2bf83a10af6 0x1ecc0aa87891482) (w 0x1ee43df823f0c8a 0x28944fc81b301d2 0x15363ab855f05f2 0x130c2468cc70d9d)) (q (w 0x176c3d6857f0742 0x1efc11f8155097a 0x27e40d980e90f72 0x1d5c2af82f9144a) (w 0x1d5c65187ae8eaf 0x27e407487b90a9a 0x15363228b87144a 0x1b3a2b6ccc30ad9))))) (q (q (q (q (w 0xb5c08a87ad094a 0x21b437887af0a82 0x239c651839110b2 0x15fc1d087bf047e) (w 0x73c105820d005a 0x1e2432289f90ada 0x1cec51280e90f72 0x1c0a074c1b30a9a)) (q (w 0x18343b541b39156 0xc944b1423f8ed2 0x153620f8ae2894b 0x15b614780b90ea1) (w 0xe0619f83811519 0x1b144d2852d067d 0x137c37284e90636 0x10b421786548a5b))) (q (q (w 0xc140d18d1a8c8b 0x18444f241a3860e 0x1daa367c76b0cab 0x26a44c6473b8c22) (w 0x1e262eb876a8eaf 0x2c042678389027d 0xd3e1a784388713 0x13423d6c39b073a)) (q (w 0xe6c1ce84cf069e 0xa4614882d6869f 0x1ebe38087270ecd 0x326462a8b430dcd) (w 0x1f2c089877e8dcf 0x1efe44d87748f67 0x11ca436c5d90fc1 0x1644388c2d30e22)))) (q (q (q (w 0x2b122c8c5b10b26 0x16c45cb87e1115e 0x1f643eb855b0b72 0x22ae2d888ae8b27) (w 0x1f6a13cc2790e7d 0x135c3f088eb13da 0x29aa473c7d90fae 0x2ba439f8b1b13da)) (q (w 0x239c2df85b510aa 0x1f843eb855b09ae 0x164c3ee836302e2 0x7940f981eb0fb2) (w 0x91458e873e91cf 0x16fc2da885515d2 0x156c2ef8c7e92c7 0x164c3ee87d709ae))) (q (q (w 0x2c1c3ba49f98fb2 0x16d45748b550e7e 0x156c2ef817102ee 0x234a512c7d709ae) (w 0x2ba4105853b17da 0x14ac0dc80490a4a 0x177c0bc8171051e 0x28943eb84d70ab6)) (q (w 0xd8c3ee88e713f2 0x1f82520c5930fb2 0x8f4526c58b0b3e 0x1f7c520877505a2) (w 0x1f5c26b89f9144a 0x164c3ee85df06c6 0x1f5a4fcc8e70fb2 0x177c168823d1672)))))) (q (q (q (q (q (w 0x8940244a258fba 0x14ac29281b911a6 0x26f2469c28f0fb2 0x167c5128775051e) (w 0x78c3ef87dd0fc2 0x1f642c988e713f2 0x155411287da944b 0x234a520c7d911f6)) (q (w 0x1f5c26b85df06c6 0x16d45aa87750fb2 0x289447381e302ee 0x164c3ee89f91482) (w 0x8f452688548b27 0x5dc56f82d10502 0x290403445df8b06 0x215442387d680d3))) (q (q (w 0x1dd40dc80690b7e 0x7ac10987d90bbe 0x212c27f406983c6 0x1d6c337818700e2) (w 0x1a43ee85b90fae 0x1a652082130b26 0x177e2fe845b16dd 0x12f2425c8e30fad)) (q (w 0x212a469c5df1482 0x1f6403488d31156 0x21b411085df0e7e 0x2a5461740698fb2) (w 0x234e2e883029097 0x6c44898b110fb5 0x1f84425804915d2 0x16fc42a85b5051e)))) (q (q (q (w 0x1cfa425c7d709ae 0x14ec0f48ae91856 0x5c42da87d71096 0x212c457889a9097) (w 0x1f5a425c7d900d2 0x212e3ec884b0ab6 0x13ec0bf820b04f1 0x156c26b87db104e)) (q (w 0x5c445787d711d6 0x7940f980690fb2 0xb640f289631096 0x1a43ec81711096) (w 0x21e457e8aea84f3 0x70c39f85df030e 0x2b7a425c55b0362 0x21543eb884b05ca))) (q (q (w 0x160c0bb85bf0b6a 0x140c0f989169097 0xa0458d8adf0a02 0x21562ad858302ee) (w 0x1cfc42a80a70eb5 0x1dd442588af0fbe 0x1f5c2c9806904f2 0x149c6a748558fb2)) (q (w 0x2ba416c82eb0522 0x5c442a8b4b0416 0x1dd442585830f1e 0x1f642c9806904f2) (w 0xbae2ef84bc8523 0x22bc14881c311f6 0x1f6413c87751096 0x156c17542798b26))))) (q (q (q (q (w 0xa440e187be8523 0x1f643eb855b1156 0x2172148c2790fba 0x61c5ef83a11186) (w 0x5c41488ae90e7e 0x1d6c3ef80690b26 0x1f643eb855b0b72 0x9e43ee85b1104e)) (q (w 0x2ba417542918fc2 0xa443ed88eb03d2 0x16e445587d70ab6 0x5c413c87dd0b62) (w 0x1f6443680690fb2 0x9e6307898480d3 0x2332148c435144d 0x10c426042eb80e6))) (q (q (w 0x177e067841a8b27 0x1834406846f1025 0xbec0cd473f8c1e 0x274027806e8f7f) (w 0xdbc65a484b8136 0x8c411a8b4690ab 0x21b65da84c490bb 0x22ae182826f0345)) (q (w 0x3dc07d835d1341 0x233640e84e49187 0x12f2471c22501b9 0x53c35b48e79042) (w 0x1af2489c6fb0fae 0x1bd248bc6c10bae 0x73c29a496394c6 0x1dec2ee88029343)))) (q (q (q (w 0x2896115830893f3 0x14b2513c7bf0979 0x14b619289d5075e 0x2c62520c0071735) (w 0x12f4526c5fd08b6 0xc5418b839e94d7 0xe7c1bf839c951b 0x206459686f486ff)) (q (w 0x183439848198fb6 0x2052561cc17152b 0xa94561473f8e7e 0x139421c823113a2) (w 0x21ac2678af514fa 0x22bc1dc8aef1806 0x14a42dd85b508b6 0xe72152c5291aa6))) (q (q (w 0x2a546b1445b80fa 0x10c426244e585c6 0x47c090865694fb 0x2b16288857e952b) (w 0x105a57ec5b31011 0x2da24c8c7b71322 0x2edc45b4b0789da 0x2c462dc8570916f)) (q (w 0xc0258cc5b10ae1 0x54a58dc2330566 0x47415689ef18de 0xb4c16881a303c6) (w 0x26d258ec305060e 0x7d431782270bb2 0x1ae40a38d2c965b 0xb8c36c89b50566)))))))) (q (q (q (q (q (q (q (w 0x1b0259cc2e705ca 0x2ce42ec88991ab2 0x34b259cc5a305ce 0x26d411986970292) (w 0x5243824b4b8db2 0x1b8439882330d3e 0x2ce41848b4b0bb2 0x168c17182e505ce)) (q (w 0x5ec59689ee9673 0xc1c1688b1d03c6 0x78e2d18cbd1672 0x19de33b85d910fd) (w 0xc7a190c32b0641 0xbe4423431f8652 0xd5630b8354908f 0x2522252c3570949))) (q (q (w 0x18540534617851e 0x25264c48866814f 0x233258ec5b516a9 0x300c1e148cd97f6) (w 0x269660189a48787 0x80a19fcaef067d 0x157c43c42fd85fa 0xbee17d828890f3)) (q (w 0x117a54dc1ab1535 0xd64062445f82fa 0x15362d9854c818b 0x32e245bc007116d) (w 0x18544f24b398c26 0x17c630685f093cb 0x13f230ac6151079 0x16fc053483d9746)))) (q (q (q (w 0x16362eb858c814f 0x21e242fc61310bd 0x18344c342f985f2 0x2156009885490f3) (w 0x18522f8ccbf0be1 0x16dc074461591da 0x1c3c42d88c491db 0x11a424889bb06b2)) (q (w 0x10d436084cd09a2 0x342b8842b01a2 0x32f4090811f0cee 0x205c3fc84110b46) (w 0xcee19d84cc90b7 0xa2c279c4f30315 0x198c31583d5014a 0x122c1f7831d0e2a))) (q (q (w 0x2c221a2c3450982 0xf5619d8305080a 0x171c14a83450fc2 0xf2c387859d0b86) (w 0x205c42d84170832 0x15c42c186030bee 0x6c006845d03c6 0x48408f867707fe)) (q (w 0x4743708411019e 0x16c43fb8cbd0b46 0x68c16843458ae2 0xfbe3f4817705ca) (w 0x122e15982ad0015 0xf2c484859d0e1d 0xfbc24589910d72 0x342b885f7052a))))) (q (q (q (q (w 0x20243f480cf0822 0x10c419d87d887df 0x13343ec433b8856 0x11a4581842b0862) (w 0xcec40444698796 0x19541ea87d88677 0xfbc234870f0676 0x176436c8b191012)) (q (w 0x4740f18571068a 0x48408f8677001a 0x78e20885a3197a 0x1c3a19dccdf0ec5) (w 0x32f42d185710e22 0xd644dd43458f56 0x13342688899118a 0xf563d587f905a6))) (q (q (w 0x3441ea8a8f0d81 0xf2c2088b030856 0x168c65e8817068a 0x2c4419d81e30822) (w 0xd321a2c5710b62 0xb5c4a7805700be 0xcec0f18cbd0b46 0x17643ce87e91622)) (q (w 0x166a1eac1f5068a 0x20463a43ef8b22 0xfbc1f2867708d3 0x73465e85710d8a) (w 0xd142ec87e91742 0xb4c0f282e3165a 0x2c4419d81e305ae 0x180c1ea80490b46)))) (q (q (q (w 0xd162fb893483c7 0x2c442b881e311d9 0xf5666e87e083c7 0x205a0f1c1e31a59) (w 0x1db22c8c8090bb2 0x166a2cec79b0bce 0x1e722e1c70f0636 0x28d22f2c78b0bca)) (q (w 0x210c33a46638242 0x1c3e55881a28ceb 0x153e40f854f0735 0x23aa388c069187d) (w 0x18343c2471583d2 0x183c36d47f78f06 0x2ccc37d47f98dc2 0x1dd242dc6d71006))) (q (q (w 0x1b2a44cc7e10bba 0x11ec246847510fa 0x1204358445d88ba 0x131426184331a92) (w 0x15ac35948eb8822 0x2fcc106456b9a82 0x24262ed876a91db 0x71c57449358eb2)) (q (w 0x261e06482fa838f 0x1bea202c4050b5d 0x20bc46a45af8cde 0x1f042ed87e091ab) (w 0x61c48489289323 0x176c3824909945e 0x8a44714a358de6 0x2c0e2db8cbe91c7)))))) (q (q (q (q (q (w 0x11e207ac0f50421 0x2322584c4751646 0x2c8e3008b119562 0xbe2170c26905c1) (w 0x153c02481b100e2 0xcac2998b8f0a72 0x2c1c29c454f86d6 0xee41464b4b8a66)) (q (w 0x20442ab8802969b 0x22fe45f876a96ab 0x100e201881d089d 0x1aaa227c2a501d1) (w 0x1dba5adc6c10bba 0x2b125b4c7ab0bba 0x177434f4ac58452 0x17743704b6d8d12))) (q (q (w 0x16c46974b6f8d96 0x1e0c2f487ce96f3 0x21a43004b8796f2 0x219e08e88669713) (w 0x35024aac2a512a9 0x29c25c8c6f505ce 0x1c1437e88d708f6 0x21345af48d78dfe)) (q (w 0x6740d5891b11ae 0xb941158a25169e 0xb6415d81f505c6 0x12f2426cc6f1722) (w 0xb8c5cf48d78ae2 0x21341158869060e 0x7de5a181f6909b 0x29d44d989a91939)))) (q (q (q (w 0x2bce38b8af294eb 0xee443c853b1349 0x1c04381870508f6 0x1c0c351829f0e66) (w 0x1ba438083610366 0xb6454385c48e67 0x17163808503113a 0x21e65538bbb060d)) (q (w 0xb8c5dd8a89169d 0x171437f888310f2 0x11ec68c86eb0e66 0x1b0c38289bb0de6) (w 0x6cc38186fb1332 0x1c0437c86ef06c2 0x10e457a4361854a 0x1bbc222881d0b8b))) (q (q (w 0x1bfa1b0c3610df2 0x1c14304819b04f2 0xd8443546098df6 0x1cce2d883618c12) (w 0xee45328c5d1349 0x182439986ef0df2 0x12ac071841a8c13 0x155c3f240e387a6)) (q (w 0xd5c2bb85168837 0x42462186ca86af 0x2a3a255cc290ee6 0xa7c50045178796) (w 0x8cc022884a8e67 0x212e6818758808b 0x188a05cc2a50171 0xe405e818b0c56))))) (q (q (q (q (w 0x39407383f104ca 0x7c21a8a8f014a 0xa7c21a80c912d6 0xe619089a8803f) (w 0x17e419a818909fd 0xc6c18b8538814b 0x93c0d1418b839e 0x2dfa132c2d305aa)) (q (w 0x11445254335855e 0x107c41543f18896 0x93c0f1441f9352 0x12d44c144358ae2) (w 0x18442f7462b8662 0x1df426b877a9057 0x213c077833090f3 0x27e1a4809e81df))) (q (q (w 0x1221a4c4df0a71 0x14bc17c8973040a 0x2092427c0710362 0x10c420b49738abe) (w 0x18c400081c09307 0x3432000c61f0c3a 0xb8c53041c185c6 0x187e01a86188c3b)) (q (w 0x20ea318c5db1315 0x2f9c1ed8123159e 0x10c44ec4123864e 0x14641ad886a934b) (w 0x16243d8435b8a2a 0x139c27087c30fde 0x10c420a44e7997e 0x14562af89d6882b)))) (q (q (q (w 0x1ed44008a7d0fad 0x32e0658d048b13 0x24e23d8c0730d3d 0x1c0c847b58056) (w 0x1ac42ed86c08323 0xdcc14685368f87 0x14de308880a851b 0x115e003807f08ad)) (q (w 0xe161c2838b0b01 0x177a2c0c5db04f1 0x29c0c949398666 0x217a013c027033e) (w 0xef43da41938862 0x12f42ab86d694c3 0x29f636f85d70c26 0xb12468c8d10a69))) (q (q (w 0x1b1c0e94a8f8362 0xdac2a581ef0afa 0x520e9c3af192a 0x1f5a0f7c2ed05de) (w 0x187446f46c79aaa 0x131c1168c1111da 0x16cc07448ed839e 0x2e4644189409687)) (q (w 0x1b2444b89e50ed1 0x220c0d5816293cb 0x2e445fd8309138a 0x1acc48187de9723) (w 0x1c5458f4b978eb6 0xab41728a9e8e2b 0x261a54fc2a50bc2 0x15d41834b9b853e))))))) (q (q (q (q (q (q (w 0x14cc54a82cb005e 0x34bc1b784b711c2 0x15c465f84df0fe2 0x2e7e03982fc805f) (w 0x73c4688bf31299 0x1444504881291a3 0x28261378304929b 0x2e8e2b8898f197d)) (q (w 0x282655e8a0904b9 0x15645d18ba714d5 0xbe01784bc9763 0xa542f0896b0d79) (w 0x203442e88830612 0x2ec615287671762 0x3dc07d835d156d 0x8f45d8874a956f))) (q (q (w 0x2dc12680b30e02 0x2ed621886549763 0x28224a1c55f1285 0x3222504c2a51762) (w 0x12342618bb18742 0x111c05189f0976f 0x1f741828d651092 0x1e8c3f88065176e)) (q (w 0x20542b88a9f197e 0x184c25e8cbf152a 0x1d2c4098a4d0ab2 0x1eec4a1802e8147) (w 0x1c3c168402f949a 0x250e1738a090fe2 0x2176406885d0611 0xb8c3a581b101e6)))) (q (q (q (w 0x217254fc2e50bc2 0x1a6c54f82d70146 0x359417185e1141e 0x250c36e8a0905ca) (w 0xb4455381a28147 0x28e50487f10146 0x17841828a0f1ac9 0x28c380485d9a72)) (q (w 0x1ffc4108c4e8147 0xc141098d6510ea 0xadc152876715ae 0x217434d870100e6) (w 0x2051c74b0146 0xa2410b821b04c6 0x1cac47482fd0516 0x652685590fde))) (q (q (w 0x146c00081870ffd 0x293406484bd0ae2 0x1af415d82a50ece 0x28c3a587010ab2) (w 0x1d2c2ac8a6a8003 0x44064217901a 0x6de0db81a28003 0x64068ba70001)) (q (w 0x85a10dccbf14d5 0x237c50c4217997e 0x293425e85710ac6 0x20342ac8ba7042e) (w 0x1c04039869b00e2 0x2ad2000c74b0002 0x336c10d421785ce 0xe844a6857e8437))))) (q (q (q (q (w 0x1d2a131c7dd0986 0x1234131421b8436 0x28c35e87dd012e 0x8d440a8cc70dba) (w 0x86c50482d31aca 0x144c2d540978002 0x328c1dc894f096e 0x359411a8097169a)) (q (w 0x28243f882d705a6 0x201a04bc21b0002 0x98e5268571123e 0x98c54a8c8b0001) (w 0x1a6e3a580970436 0x322401783a110d9 0x51c131869b0fba 0x1b7404b8a950e02))) (q (q (w 0x28243a5821b198e 0x600080a30d7a 0xbe4f9873f0fb9 0x7c3d740018002) (w 0x28e017821a812f 0x4d652689f30269 0x30d424982c11375 0x98e42a8d5e8437)) (q (w 0x26b2160c9f314d5 0x1ffc46f855f04c6 0x43a58a4d0fe2 0x2cba000c02f0146) (w 0xbea051c36f1912 0x97c435469b830e 0x1cae1168b9084bf 0x1d2e018802b1089)))) (q (q (q (w 0x29aa3d7c57114d5 0x18ec33847ef805e 0x18c28f81bf0a92 0x4b42fa81dd0096) (w 0x12c0318366837f 0x4b45fa846303ba 0x33fc1b78ae48097 0x2fd416c830680c7)) (q (w 0x1eb4268412d8bba 0x217c04b870083bb 0x13444d9842b0f76 0x2dac62089990766) (w 0x1af415782771026 0xa542f0880d168e 0x8841168227168a 0xc1c1828c6f0dba))) (q (q (w 0x1d9c65882d905be 0x43d187f1054a 0x9de1dc834e812f 0x28c32b88ff00c5) (w 0xdbc1ba899b08ea 0x130c23d84810f9a 0x221c4038bb3005e 0x8b45a2880d0756)) (q (w 0xaec00082130442 0x4b404b87dd005e 0x18e1168000805f 0x19ea017c02f1029) (w 0x2ea04bc1710342 0x2fa41ce40a38142 0x2cf44c7412d841e 0x9c465f8571054a)))))) (q (q (q (w 0x2d5c0e7852705ae 0x15c465f87a3026a 0x2d1a09ac0010582 0x7ac00082e3044e) (w 0xa9456f4135826a 0x42b881cf026a 0x5fc07a41a18582 0x92c3b380cf0516)) (q (w 0x2bec52687a30342 0x73c38082d1047a 0xb040008571026a 0xcf4040839e8343) (w 0x6843dd824b86de 0x409a8a13152a 0x34bc1608cbf0ae2 0x4b42bf41358582))) (q (q (w 0x4e601a8138825b 0xba0d0ca790269 0x2f9c0d887cd0226 0x43d187f1041a) (w 0xb060d0870100ca 0x2e3c016835f1295 0x15fa016c8a3098e 0xd3e4278391163e)) (q (w 0x12dc193862b0b79 0x44c36e87cd12d2 0x14e40d8802f020e 0xb43c082c1069e) (w 0x452687f10ece 0x14b446f870100ca 0x4d43ff8557101a 0xd0c7a30342))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241770610),(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,20106642457449452346293632247106052113),(17,68009751991583457846370444),(19,91818415824993),(22,72846451619412383603490991),(23,8928737574471355072538),(28,596758131887771846591286796482),(34,524949448326766572244862992529),(36,11677450286),(37,166075409194569127064610619286742699819025),(49,133057081647218),(50,16241279009),(52,128657894252640),(69,66196141802131443843530784),(75,8634125667475641458857),(76,914299450343251994),(79,136128400686889749762659555718424179056646),(81,10182981059647096684565),(82,4759723895660592160775),(83,12281913441),(84,990895282651816076),(92,1531967),(97,1026944424864137369),(98,63173790476715710720688274),(101,8006404891980710797337),(104,1008923972597653593),(106,936859779073761302),(109,117659959230615),(110,1026919683100868776),(113,4243161012352741482521),(116,14362787926),(119,8670996655769617268930),(121,508932599234945041),(122,7158142941151282643090),(134,123615100291544634567647238),(145,4929207434422672393059918133969031),(146,68916815309192502525001883),(150,8892267492317867663502),(152,549505682576883774),(153,66498631664601462463430801),(154,133048558272609),(156,8634058103033588433031),(157,8670811987841110884486),(169,85772108693537),(170,14362001441),(171,85771571437601),(173,10847144907794660253702),(174,247605539200129040543652315146),(175,247607957310063223079140941863),(177,8412526042313250930856),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,873793445264703622),(190,107214464712872),(194,4722803382067185049629),(197,129205704024239),(200,1053944579668435079),(201,4464621029226963460152),(205,516126),(208,8929043883574963355745),(209,125356943507627),(212,900821639964467334),(214,8597178146578054185105),(217,16644055070),(218,2170465435547780508135207559380998),(219,136904500019371),(221,14351864145614343323654),(222,277331515939597768003812868140),(223,11693407061298538010510048744618281780711736426513),(224,133603213615258),(227,8670789466544439402664),(228,102815948316811),(233,1085496716571394186),(234,1053959973032525995),(235,1053937981860438154),(236,1053944578930204810),(237,4243188036150737166358),(238,1026944424931360910),(240,549499081882705946),(241,15704932475),(247,1026924630164873363),(251,68917073739269712880279697),(255,1085491218274975889),(267,132503701790865),(268,8053899350),(269,9187564041576979849410),(271,616563056637858651560983674995),(273,1058442131310518414),(283,136905372278929),(285,85768752341017),(287,136351656714294),(292,11289920815357093109778),(293,1058466323385147527),(298,644073574545883183),(300,837769598330101906),(301,1089973376620331187),(302,1089971177462849682),(303,1085491219214647472),(305,8670996659618042036398),(306,1094500066394595482),(315,132506453811342),(316,563017031214751806),(326,129758144364683),(327,516155),(328,544983388365709337),(329,11745468573),(338,183),(339,128655343607866),(340,128653330341916),(341,102815746990234),(344,9187577554574280925337),(351,549472143847866410),(353,9187505493131415617730),(354,549471593488007194),(355,9150148073741452017694),(359,68915671597550781978534031),(368,1000293334364073784938147889181),(372,128657491091546),(373,4169428061659701960721),(377,265742617940377622),(378,4243142982560129671199),(379,1080949682677350433),(380,463901001343385614),(381,252231818252902422),(382,4058495388490882342926),(389,80273610948675),(398,14794739153262386675778),(399,1121528813467541680),(400,1085496718383653069),(410,16711639221),(411,194620672491619),(413,128655075270710),(415,117661704470728),(418,4538444041465041969177),(420,129207046324394),(422,8412701696993644462222),(423,328071252368488089776305885688438121283639),(426,508960090381090833),(427,128107131838632),(429,136355080052904),(431,128105319817350),(432,1089994819714482206),(434,517946396431925270),(438,8929282601297611768013),(443,1053962173263995018),(446,1427417854162500322854617336213607913999630402),(447,13758939278),(448,70730314890238766813348034),(449,596757829398017483857330716848),(450,1085495068377850032),(451,1058470171273437386),(452,68010194627865137105731722),(455,8855495607955443761286),(458,119309226336310),(472,129758143275051),(474,132506856267918),(475,73449401725068867697614982),(479,8892357587952331268290),(480,8412728724089973784721),(481,1085496168627806416),(482,123709555286161),(490,128657893843040),(492,1089990965181923390),(496,1094495120404332698),(499,981902380739747986),(500,1089988771796639890),(501,1089990970954113170),(503,73450582456313818746601626),(504,75264303267669734277693634),(507,37783433386475137605541914),(509,981904030141407378),(511,14361845782),(513,72846340947973834647601346),(514,136355885293748),(515,1013427026764472460),(518,16107036702),(519,9530122311),(521,8302021240249109840075),(522,544988887064920134),(523,48384350765078),(524,48384350666774),(525,15368855663),(526,71032804631087402815512770),(527,71032804631086303169609922),(529,129207784038539),(538,128655411290235),(540,1026942225639629000),(542,9187505493131684053186),(551,1753174),(555,102816552444043),(557,114362498277521),(558,542278794823679445675146977338),(559,8412526041763293757582),(560,549489738181656602),(561,549489738181591066),(562,4501415426636164587551),(564,96768768680071),(566,9150422830157999079576),(567,136905372737650),(579,123315045737123898500644930),(581,1026922431410020487),(583,2515266406971510306941989988876316),(587,8080633257327412322444),(591,123160135155913),(594,128658498601161),(595,131949650665584),(596,4612122917624390877215),(597,981886983817388059),(598,1080980472493310064),(599,65289816381322892860866696),(601,111062486999175),(602,1085492868750647490),(603,1058471271456235674),(605,9187505493132019638466),(606,70376932360254),(607,576514084792107088),(608,576514084792107040),(609,576514084792041504),(610,576514084523606048),(620,194621209395299),(621,557138306461838821665126088838),(622,74962256235126279530823727),(623,1859799),(625,70376865177688),(626,9150436343705391923329),(627,133055538446437),(633,12027750053606685204486),(636,9150418326558371807384),(638,16644964481),(642,129206978994315),(643,1022377595532795942),(644,981870488995717147),(645,981888633891168346),(646,13282160193960348811304),(650,4612149942521428426799),(651,950326047667380249),(652,136355079848104),(656,316946806159425017480409767953),(657,316950432936937920507253448730),(659,66195846802871445708161179),(660,1966263),(662,16175161549),(667,128651518361697),(670,4612235521361185693788),(671,136347697217651),(672,1094495119531794579),(673,2535581007851665260734022372622370),(674,1080981570058281071),(678,8892384605702140387536),(679,4766930825827929530130866299715639),(680,130307833176236),(681,1080993118353195178),(689,129206374768782),(691,797232252337733780),(692,73450656103665879947215002),(693,1008892088638775327),(694,12214329398),(695,80274080784414),(696,16242262139),(704,563012082741239870),(708,74961665921292726558130208),(710,563016481592983602),(712,136355146326136),(713,4722911471757045719072),(718,128655343706179),(720,101166680875153),(721,15704998011),(722,14905523218638552064018),(724,1053959972227219627),(725,1058466323318309064),(726,134706416484532),(727,247724370938806286),(736,1080965077316993168),(737,74962403921718345767469234),(738,8412710712440579031240),(742,1103485275215413400),(751,391858252256043039),(754,128657491779707),(760,73148055569731471901818940),(765,414381199000559647),(768,123155504037921),(770,554651545608169671683456901151),(772,123709890822174),(773,16711590045),(778,594281946330637278670882611248),(779,481917598876090382),(780,117661301325958),(781,806178421851078678),(782,133603213615274),(783,963881384287723662),(784,15089887040847405711394),(787,3318037),(788,3350805),(789,75264524628591471094153392),(790,297135834677144667480610062360),(791,98967925784622),(792,4612231014461949567038),(793,120960977158283),(794,14905428604010761609222),(795,3350823),(796,1085496717980950733),(798,9150675030637351862389),(799,3186995),(800,963869287847886934),(801,68915671633582329186009230),(802,123314123386405015691821122),(804,3350841),(805,80273610948638),(806,8929070911222122463402),(807,3318087),(808,14942313105852063088706),(809,80273610948710),(810,563003285641101341),(812,1080944184179867760),(814,32040223946946570214768650),(815,995362593965752346),(816,136905372811433),(817,986391134678147211),(818,8412544056711290527883),(819,810742502202245148),(823,463901001410535438),(825,1116972981198831736),(826,8412683688092693045383),(827,1053922586415644795),(828,4612167953619255418909),(831,6641625096038930120737),(833,125903880405126),(834,36574249303446723945619494),(838,8892357587951122882713),(845,3800281511003024515094),(848,37783396492999086157078619),(850,810742502202212376),(855,102815679881369),(866,1917155),(867,1008889886260535383),(871,6715051740376267489309),(881,981886981669904411),(882,2040035),(883,8412728727937257513105),(891,1080962878159519855),(899,117659959230487),(900,136905037275306),(901,544999333096251417),(902,8043618165941666365563),(903,1026924080610386073),(904,1053965470187978848),(905,851247403742085146),(906,614091105863182888007342858408),(907,1121528813467689177),(909,517946396499173414),(911,414381198463688735),(913,563003285842886688),(915,396364600662482975),(916,15101173958),(917,132506856153263),(918,4243165518152532975642),(919,576527829694210110),(920,98967590600828),(921,4464503909245218185241),(922,4722929496051092512797),(924,119859250684006),(925,100064215965750),(926,131953878491194),(927,133056007512178),(928,1058448728716075162),(929,123152886521952),(930,131956428628064),(931,124806650757288),(932,74961665921321318558793817),(933,1058448728514551943),(934,129207313866835),(935,963853891262005337),(939,72846193360509896199078082),(952,562999986166915101),(964,100063813460022),(966,55616786497414924738887814),(982,1026942225639669902),(983,133056611483758),(984,648586519216644111),(985,8855419042361449373723),(986,13959880839),(991,516151),(993,119856968982552),(1015,133049095176302),(1019,136351925149754),(1020,131951865372700),(1036,594278925122996459962341048334),(1037,78622665596944),(1038,1026942225639678146),(1039,13557637262),(1040,16107552879),(1041,33247747651866065744683025),(1042,4058747620858488348719),(1043,1117015860474355808),(1044,1117015863091576921),(1045,4612235521360850067548),(1046,8264979067335235330075),(1047,8412692696941886718105),(1048,72846193360510446021918877),(1049,4722803380417380745247),(1050,981886980193509403),(1051,1080943082252017745),(1052,1080966173405634672),(1053,129207382008018),(1054,131953811882113),(1055,9150666047630171045977),(1056,1026940026280788110),(1057,1026937277300359313),(1059,463901001410535466),(1060,123709555024025),(1061,8043618185727237677083),(1062,842269347316768798),(1064,1053944579802652841),(1065,16108044399),(1066,1058471271926030475),(1067,481917598943272974),(1068,8965991420966902775942),(1069,85768752554034),(1071,544997684231733304),(1072,9150593984536695742522),(1073,396364600662286361),(1074,132506990739681),(1075,8412728727937257791645),(1076,11745435801),(1077,16175079640),(1079,16174743721),(1080,132506252411081),(1081,4722803382616404000799),(1082,16712081577),(1083,8412566580757278351528),(1084,1053944575104409658),(1085,14631256187),(1086,707150362641645626),(1087,80273610948732),(1088,1008886590141939808),(1089,16174768301),(1090,8412728729038447321282),(1092,1026944424327389378),(1093,75264524660114467851730974),(1094,107214867234971),(1095,14765744323),(1096,4243030392569378160662),(1097,819735405792378934),(1098,1053965470590263392),(1099,9150593984536427307062),(1100,123157785567328),(1101,70376932360251),(1102,563016481593065532),(1103,508960090112655377),(1104,102816686686381),(1106,1062978718233223343),(1107,132503769120943),(1108,1121528814071316649),(1109,125356943499435),(1110,4501523518525920698394),(1111,16644833409),(1112,16174653597),(1113,121508719665298),(1114,132505983885488),(1115,114362498269323),(1116,117661167575174),(1117,1121528813400072288),(1118,563017031013376062),(1119,102266796204086),(1120,16107724911),(1121,564567458592812495182448738452),(1122,995414277253963912),(1123,119857236893723),(1124,123155772473377),(1125,131957099716638),(1126,1085489020795371696),(1127,981847947531182163),(1128,1080993118353318063),(1129,136904835563696),(1130,564565645204083058395279679624),(1131,1089999761274945598),(1132,106665178685613),(1133,770182610516664346),(1134,6973689011213270597800),(1135,1982691),(1136,129207784661162),(1137,8892357563211104788655),(1138,4501523521823851372599),(1139,1080959576671469630),(1141,65892065555709782181675040),(1142,1058471269308424334),(1143,102265051201563),(1144,70376126898235),(1145,1117018616703426774),(1146,132505715417264),(1147,131957100232815),(1148,21270163250965454503833656164096737346),(1149,1053965469784858720),(1150,123159933321309),(1152,563016481593032760),(1153,4464503913093844484121),(1154,9150670556726954647752),(1155,1116994424628682904),(1156,981884782579671079),(1157,517946946456313882),(1158,1008909682369298465),(1159,8634085150470546735193),(1160,8892384587557446713513),(1161,123155503693857),(1162,118211459793031),(1163,133051108515864),(1164,1022419930287661190),(1165,72846340763301508094984358),(1166,842269898684211353),(1168,111063963394187),(1169,8080646800016091431062),(1170,7651115062),(1171,118761685803158),(1172,981884780365078567),(1173,7158129430352400441490),(1174,129207314727054),(1175,9150670556726954655944),(1176,136355548954735),(1177,1507389),(1178,119858982248502),(1179,7158178969948368552070),(1180,896264160105914399),(1181,8043429002110180794399),(1182,131949046661206),(1183,130307833036972),(1184,1085496168627437740),(1186,102816753819802),(1187,4722929492202868924445),(1188,1026944424796725402),(1191,8633918497494601515146),(1192,8633913992245169733770),(1193,562999986703556637),(1194,136352059785368),(1195,8265127745504016564378),(1196,806178421918326806),(1197,9150639005139001606187),(1198,986403778591932555),(1199,114362699333767),(1200,3800308533151081553942),(1201,123159932805150),(1202,986406529451647123),(1203,16107962497),(1205,252231819058208793),(1206,4464391319254533922841),(1207,68916704763853643288092819),(1208,517946396499173398),(1209,463924642386993199),(1210,83570467921944),(1211,990912328974688403),(1212,103915594293390),(1213,96218677321870),(1214,1103514963975757970),(1215,16711704662),(1216,132504641192071),(1217,544988887064920086),(1218,576527830096863294),(1219,252231818252902425),(1220,14698438810),(1221,549505682375450686),(1222,132506252443864),(1223,129207314825370),(1224,123159933050976),(1225,9150670556724806910120),(1226,4612194978517701885969),(1227,9187505493132287951005),(1228,8412728729037172129949),(1229,120960977551507),(1230,8412728727938801524939),(1231,544999334170386488),(1232,1062978719843836079),(1233,118211460284617),(1234,544988887064903712),(1235,1103501219409182857),(1236,8412728726839155589314),(1237,132506990682288),(1239,596757223126921369023997534237),(1240,4612235524110098907218),(1241,8412728725739174199490),(1242,1053941280395296874),(1243,120410617782426),(1244,1080944184179867759),(1245,8412728729038447247554),(1246,563016481593212990),(1247,75264524655621865488351426),(1248,576523981604741182),(1249,132506252296390),(1250,1482928),(1251,1013429777423040668),(1252,1117016417008984216),(1253,576529479498580030),(1254,581900130890490747562029564038),(1255,1507501),(1256,123709689503900),(1257,1080992016023011472),(1258,132506923581645),(1259,563010433071145022),(1260,544988887132012576),(1261,129207314809030),(1262,102816485294234),(1263,123709823754385),(1264,576529479162880062),(1265,544965794837291033),(1266,5030592243527460782357832106688544),(1267,4501275802401184669725),(1268,8670992143371883397274),(1269,132506990739625),(1270,563012083009732682),(1271,8633923006042299809964),(1272,8412728726838417309849),(1274,436896997308620825),(1275,1080993118353580179),(1276,12483256422),(1277,6789108968389319221384),(1278,436896997308817433),(1279,616566986015765833424005963970),(1280,391843957598208031),(1281,120410886242509),(1282,544999333096521784),(1283,120409073991837),(1285,8117553796212875042955),(1286,1053965465556934752),(1287,12349415569),(1288,6936773003967129141396),(1290,132506519584814),(1291,129206979264717),(1292,1080993118353580236),(1293,12550865053),(1294,1080983769819603056),(1295,131953610055734),(1296,544997684231815238),(1297,128655075172406),(1298,12349464721),(1299,70376932360247),(1300,819751350858530950),(1301,4722911482202070376473),(1302,130307229155533),(1303,14630740070),(1304,819754099772031030),(1305,896312544523829383),(1306,14630739998),(1307,1090003059340124272),(1308,74961702841851407526166680),(1309,132506252288153),(1310,16174776489),(1311,1441849),(1312,14362566795),(1313,16174940329),(1314,1117015867454570701),(1315,2515308503280075497729613917339700),(1316,4501415414540529909791),(1317,71032804631084653700776130),(1318,63),(1319,252231819058208790),(1320,544999334170386520),(1321,132506990280849),(1322,819708462119526425),(1323,986403780672577675),(1324,8892389114797782163631),(1325,851282596369686674),(1326,101716369547318),(1327,4501442453732627988506),(1328,132501285773447),(1329,119853277749278),(1330,15101239504),(1331,1058469622188777682),(1332,102816283861146),(1333,8590934126),(1334,563017031751680062),(1335,1085496168627699916),(1336,15101296785),(1337,11812577437),(1338,8412728725738234290321),(1339,136901815607472),(1340,133056611369071),(1341,16443179189),(1342,74959156763271189135605788),(1343,806210857444040729),(1344,16175079644),(1345,9150566931049000927325),(1346,463901001544753174),(1347,1540153),(1348,11812544665),(1349,9187505493131415535773),(1350,1597582),(1351,770182610449481754),(1352,1080993118353596618),(1353,1085496718383251629),(1355,11342651537),(1356,837768498281513018),(1357,8892384607350803603625),(1358,1094477525197996179),(1360,963870382660976690),(1361,13557612559),(1362,129207314268231),(1363,12617949337),(1364,136351925100664),(1365,1117025214511046829),(1366,1053922586415644783),(1367,16175136941),(1368,12147990681),(1369,11611119761),(1370,16174776465),(1371,6789090952341408055430),(1372,136905372737755),(1373,8412728714190879137937),(1374,1089975025887764626),(1375,8929066404872709161106),(1376,5050919227134362721644771410378929),(1377,1116991675178483841),(1378,1121528812326477993),(1379,563013732679901244),(1380,16175112417),(1381,8855495625551522644155),(1382,8892357587952868188354),(1383,8412710713539151020189),(1384,16174743697),(1385,12349513885),(1386,9187505488733100589209),(1387,16711549081),(1388,391843957598109727),(1389,819708464468508697),(1390,851280396406726710),(1391,8929070911221921120426),(1392,134706416558269),(1393,9150670556727625777350),(1395,132506721845329),(1396,819751900950118568),(1397,517972787932479526),(1398,8265105217604838694970),(1399,1704131),(1400,4538408002222931247184),(1401,616566985757479886245737332930),(1402,119311374614730),(1403,851283146125410358),(1404,8670987639222433071242),(1405,103366643761299),(1406,128657289838698),(1407,1121528814205608112),(1408,66498447057536491931697290),(1409,14631493755),(1410,132504708784326),(1411,130304208887976),(1412,8929210537655118545042),(1413,873796744135131270),(1414,4612231017210728341529),(1415,2596457951153568316700270065582106),(1416,1008905832602140705),(1417,131957301944492),(1418,129204025663563),(1419,9187505471139035340972),(1420,16712024187),(1421,103365435662481),(1422,1121499673859096746),(1423,1049438780548047018),(1424,7416487435122425118868),(1425,123157450194977),(1426,1008906378531954727),(1427,8412728729037776109725),(1428,8412728729038245871773),(1429,1026944424595701917),(1430,8633886971747521364091),(1432,1121521666642116802),(1433,562982392370028573),(1434,128107467563142),(1435,119311374540934),(1436,4464621029225822289967),(1437,129207784546474),(1439,517963990832963606),(1440,1085496717980573866),(1441,16711598166),(1444,1026919682966675591),(1445,1058470170803470504),(1447,98967590600734),(1448,1085495067505189033),(1449,1080962878159519873),(1450,16107143279),(1451,8670843516337842946223),(1452,8892357580804834508994),(1453,102264782938136),(1454,102816753819818),(1455,101716571013289),(1456,995415378779332754),(1457,7969898747490334834823),(1458,842269349196808334),(1459,119857237205085),(1460,13087752315),(1462,102264246067216),(1463,102265051373596),(1464,129207314808974),(1465,117655999504470),(1466,15704383518),(1467,4612231017210057261081),(1468,16711630971),(1469,100065759191064),(1470,53199082445646305766228104),(1471,12550865077),(1472,1058469622188466321),(1473,102816686669981),(1474,12483256350),(1475,119859250684024),(1476,1008902535140999201),(1477,103366643851434),(1478,12550840490),(1479,1058470170803527855),(1481,121510666248348),(1482,136904298954937),(1483,614085966046746478339783376934),(1484,103915124400158),(1485,544965794031984665),(1486,16711549097),(1487,4058495388490882342929),(1488,1026919682631098536),(1489,133055001084027),(1490,96768768655499),(1492,9150670531985795293352),(1493,1117015863091470423),(1494,1117015867252736089),(1495,684613670324084766),(1496,129207314210897),(1498,4612231007314452414493),(1500,995407124186488863),(1502,136901614207006),(1503,16711647385),(1504,1121524962492252266),(1505,136901748301977),(1506,896308694488260742),(1507,1085467577835462710),(1509,819754100107386934),(1510,8412728728488557338818),(1513,7969822201690302128264),(1514,123152752181295),(1516,8892393618398818992328),(1518,4722929486155488034848),(1521,123155772309537),(1522,4612231017210325729309),(1523,8670996655768073355406),(1525,101166345330718),(1527,130305752514731),(1528,102816686710960),(1529,1080993118353236138),(1530,549472143847800858),(1531,4612231017210392829981),(1533,16175112368),(1537,16175112400),(1538,8707921672960638042284),(1541,96217066496030),(1542,129207314751630),(1545,98967926202470),(1547,1116991675178483832),(1549,129206978723979),(1551,8892389113699277291697),(1553,1080943078694838302),(1554,68917073748281861346967709),(1555,15704383535),(1558,4058499894839288782865),(1559,4243215040154167599151),(1560,3772973896683362303161559100612655),(1562,9187564041576979857602),(1563,128655343706227),(1564,963853886832238615),(1565,8633913996085943459883),(1567,1008905284121591904),(1571,5608057922228349820951),(1573,51990009038567735256424479),(1574,98967590600806),(1575,33249260316405857410867214),(1576,4464630029828476887065),(1577,1116992771199459367),(1579,132506721845393),(1580,1094476967924981783),(1583,6309281903255759478822),(1584,36573806464468972835561497),(1585,7932973744041330139274),(1587,554663031879285610749623435409),(1588,98967925956720),(1591,12617900177),(1592,12617883793),(1597,1053944575707963435),(1598,914281307998478367),(1601,96768768688267),(1602,129207382007955),(1604,129207314808967),(1605,1085496717913841799),(1607,8412728721890614984857),(1608,1085497267669303441),(1612,15101264017),(1617,132506722246832),(1618,4501523500931586908202),(1619,16175136913),(1620,123709756719309),(1621,8412728727937928937625),(1622,4243021385370123362333),(1623,4612203964823819771933),(1625,851243555451494426),(1627,8671019173767552827526),(1629,68917073743773313179074713),(1630,15705260155),(1631,16242131067),(1632,1117012562409168989),(1635,120409074057373),(1636,950307905725718559),(1637,96768768655495),(1639,977328953398583327),(1640,8006404891980710993951),(1641,96218677321867),(1642,129207314808903),(1643,128652525133840),(1644,96218677297287),(1649,842269349196734606),(1650,1089973374606598168),(1651,1085496717980688557),(1652,981886983012835344),(1653,4243161012903638130719),(1654,4169459582458443063313),(1655,8855419025868774957083),(1657,68916815340722098231640220),(1659,1468229559589068806),(1660,4612231007314721300512),(1662,9150548933144977547322),(1663,119859250946183),(1664,131953878589552),(1666,977344347165614102),(1667,8264983604474263158880),(1668,131957099815024),(1669,995412625906122888),(1672,131956026073200),(1673,1080962878159519856),(1674,1053962166686457949),(1675,56826413369817163788238870),(1678,6862891410292029530143),(1680,1085496165405638672),(1681,1117021362931589240),(1683,4169243410226689130510),(1684,810742502201974899),(1686,15704481822),(1687,16241868923),(1688,119856432111632),(1691,4612235490020338933786),(1692,12550774929),(1693,981886985562972214),(1694,981883686357368922),(1695,54408192786748712834834463),(1696,85772108308513),(1697,810742502202146832),(1698,1116978477548707933),(1701,981868291314892833),(1702,16711491729),(1708,85770228736025),(1712,7449468958),(1713,1116996623987441784),(1716,8892357587952868016281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e2da80a71025 0xd3c29c41a18342 0x1e0401781b1041a 0x29340538767005a) (w 0x68408180650002 0x155c4068a7911be 0xbe03181350ffe 0xbc40685570ffd)) (q (w 0x103c262402f826a 0xb7c02540638832 0x19646688308097 0xbc3ee873f0f5d) (w 0xbc1d987dc814f 0x21c411688f4826b 0x686000802f0fba 0x217a160c8d11a5d))) (q (q (w 0x134435e842b053e 0x20341618813191e 0x1fc419281350342 0x1ffc01787dd0f46) (w 0x237c1608000826b 0x68456685bc8343 0x16fc3f78cbf1376 0xbc3ee87a30fe2)) (q (w 0x4d609a80a70502 0x2de40d0c1cf11c1 0x405388df197e 0x29e3f781351026) (w 0x14bc1cb89b31669 0x15f40408b1f0a96 0x1fc4116812d1946 0x29e414080010f46)))) (q (q (q (w 0x203401787dd0772 0x63ff80a70aae 0x1d9a017c573163d 0x107a000c001054a) (w 0x29b2053c6b50d5a 0x156c52686c10bb2 0x111435f86b70d72 0xb062db8000826b)) (q (w 0x1ab444480a70269 0x1aaa053c43f0d6a 0x185a05cc28f0172 0x29c4354135830e) (w 0xb0e67284bc851f 0x2ce21a7c0a71931 0x237c46886a7043a 0x167c29e86b90d6e))) (q (q (w 0x1b0435d8001122e 0x133423d828f0b6e 0xd3c33e84d10742 0x29e2d980a70d7e) (w 0x1adc2ab85b70585 0x1aec30980a70172 0x2e62d986bf051e 0x239a147c5b10001)) (q (w 0x2dec2db890d122e 0xa9435986c10c22 0x315c35d42c3956a 0x2dec0d584bd12ea) (w 0xbb417786a50466 0x25d425e434f854a 0x2d6c1a78ad10d76 0xa945bd82c305ce))))) (q (q (q (q (w 0x180435986c10c22 0x1b02161c6b31a82 0x1f7a1a7c6b30c22 0xd9e381869d02a2) (w 0x157c17e81b11a2d 0x2c945cb4375830e 0x1aec0668764872f 0x107e1e9865e881f)) (q (w 0x2c9434880731031 0xc245608304898f 0x115415b846f0b06 0x115426685370fb2) (w 0x3a228fc5370fb2 0x61c2d982f3019a 0x91428f86b90ff6 0x1f64152876308de))) (q (q (w 0x31ea28fc8050a6e 0x1df428f895b0c1a 0x2f045bf451f83ea 0x202443a8883136a) (w 0x201428f880b0c1a 0x147c307880a8a3f 0x1dd43088c7a8a3f 0x1e9a29bc51f0372)) (q (w 0x2b0a2a4c7ab0c1a 0x2e2a2f0c17b02ea 0x15f411a8ac309ca 0x26a41df8acd0716) (w 0x13f444185490bc2 0xe2e0d88445087e 0x2b0c11a8a9b0611 0x132427e8883171a)))) (q (q (q (w 0x2ae459f8d3c877f 0x21d45e386a5019a 0x171221fc2a508de 0x273c21f8b5302ea) (w 0xa94074842b0612 0xefc22884550992 0xefc2e981b10716 0x6c41df83350362)) (q (w 0x2b0c11a8910877f 0x313221fc4fd1106 0x1a9451880cd12c2 0x115415285fd1106) (w 0x12b430787aa8ba7 0x114426783ad0976 0x2564168444b8896 0x17f43b2840f0c27))) (q (q (w 0x184a30bc295054a 0x183c3b586c1019a 0x174c5a982e50c2e 0xa5421f8455056a) (w 0xe2c0748b8d0bfa 0x112a1c5c1b1054a 0x2e345408b5302ea 0xe2c4e781b1077e)) (q (w 0x13f411a8ac2877f 0xe2c18489cf077e 0x13421c5c1b1171a 0xc2457085d506ae) (w 0xe2c4354357860a 0x13f41528b42877f 0x5dc1728b1c8ba7 0x2b840d385d482ef)))))) (q (q (q (q (q (w 0x20f4184830506ae 0x1a620bbc4fd02ee 0x1d921abc69f0c1e 0x184e152876b0c1e) (w 0x16c40d881770999 0xe2e1c583bf09fa 0xa6c12380a50369 0x334144828b052e)) (q (w 0x6e43b687770bfa 0x115443540a5830e 0x1fdc23780a50d56 0x21e45a181b90ef6) (w 0x1fdc307877f08de 0xa941c58c3b18f6 0x1cc2052c51f0372 0xcd40dacc3f0c22))) (q (q (w 0x259c457888310ea 0x1e82052c0a50a6e 0x1bfa0dcc7ab0c1e 0x29a14bc7050c1e) (w 0x313a053c7070192 0x1cc4088803043a 0x1f5c30888028537 0xefe17181b48717)) (q (w 0x11a28fc73b0eb5 0x10a407e8b210052 0xefe17283be8a6f 0xa2a28fc2a50a3d) (w 0x211c62646178bfa 0xa94137863b978e 0x8c411a8213014a 0x183c3604657860a)))) (q (q (q (w 0x19c606480b88cbf 0xa5c2fe85f91045 0xc1441e822f06ae 0xc1c32b80a50426) (w 0xb9441e83088caf 0x9c415285b104b6 0x183c3fe467b89fa 0x19ec32b46a79006)) (q (w 0xa942d8825a8cf7 0x16c427e46ad84e2 0xa5c05386168d7b 0x2ac35380f7030e) (w 0x1ab435e825d015e 0x13f43098b53034a 0xa9433d82ff03d6 0xbfe32b8271047a))) (q (q (w 0x313405382950d35 0x2b5c1848af7169e 0x160c12d82e510ea 0x195c13882a508de) (w 0xafc3fb425b85fe 0x2942fb8ac305ca 0x195c13882d9047a 0xf1c1c4461784b6)) (q (w 0x2ac0ba8a4300ca 0x296c178800f0166 0x5c42a48271054a 0x2ce152823e80cb) (w 0xc2414a80a7149d 0x6cc54480b3054a 0x185c32b823d00ca 0x18ea032c25b05fe))))) (q (q (q (q (w 0x19410981eb046a 0x195c13880a5054a 0x18443c2406585fe 0x17dc15f81b38eea) (w 0xefa11fc2d9047a 0x259c457823f0cc2 0x196052865700ca 0x329211fc661115d)) (q (w 0x294147825b8bee 0x6cc16c851f115e 0xe2a138c23f077e 0xabc1818213108e) (w 0x147c0528271115e 0x6d411888d2857f 0xafc13888af0a22 0x30bc32681b285ff))) (q (q (w 0xc0c2bd8295160e 0x411f81b50462 0xafc17f85b10716 0x22bc28f82a504e2) (w 0x27145d48ac2847f 0x2442138ca8915ae 0xafe15282b9120e 0x96c51881f31355)) (q (w 0xa9415f846f056a 0x9d416c823f014a 0xc7c2d9838284b7 0x1de410d87f70ede) (w 0x8fc12d87f70ede 0x30d212dc30904e2 0x2d3a138cbfb119a 0x350c0c385f9173e)))) (q (q (q (w 0xb9415282b515ee 0x29412d830905c6 0x13940d58ca2857f 0x96c1728309057e) (w 0x183440042bf847e 0x21d462642ff9006 0xc7e17282e305fe 0x1d82138c27110d5)) (q (w 0x17dc237877b194a 0xc7c16c80a5054a 0x97a18fc23f057e 0xc7c17f43898772) (w 0x10fc17842bf857e 0x9c4561431f82e2 0x3242138c23f02fa 0xafc4e2827103e6))) (q (q (w 0x21d418f4271847e 0x9c613889c50612 0xc1c13882e704b5 0x9c61dc839a84b7) (w 0x215c3b8807106c6 0xc1417686d7057f 0xabc40187fb0ef6 0x84c1188235189a)) (q (w 0x24a45bf823f04b6 0x1e643f282af0436 0x8fc1188235189a 0x1b2218fc25b054a) (w 0xb8c1768751057e 0x86c1578929060a 0x1d543b18bc70ed6 0x84c18f81870ebe))))))) (q (q (q (q (q (q (w 0x7f4152823f04b6 0x96c10985fd0bf2 0x183440441fd814a 0x13944f7421b9016) (w 0x7d412d8231046a 0x1eb215fc1fd00ca 0xee443584cf04aa 0x178410d82bf0fee)) (q (w 0x96c109823103fa 0xc5c4e141fd847e 0x135c000421b862a 0x9562c185bc847f) (w 0x96e405860f1009 0x197a15fc60f0f95 0x184c152840f019a 0x26d409a8c4c863f))) (q (q (w 0x1a9a09aca991462 0x16c42d6439b830e 0x69c26685d50936 0x132422541a78612) (w 0x17040ba8a8b034e 0x2144b381b903ea 0x69e0fe84fd0c16 0xc1c0f684071111)) (q (w 0x20f40bc82ef1516 0x259c0dc84fd034e 0x2e544b341a783fa 0x1f2a203c1fd09fa) (w 0xc7c06a440f8cf2 0x1144264843901d2 0x13f4152842b088a 0x2fd206ac1fd12ce)))) (q (q (q (w 0x1dfa21cc7850a12 0x1fe412d860f081e 0x10e412dc1fd034e 0xb9416c80a50bee) (w 0x22140fe81a7107a 0x259c0dc80d509a2 0x20f40bc84fd056e 0x2212207c40703fa)) (q (w 0x101c41e81790372 0x10e60fe896709a2 0x1f44074872d051d 0x96c2d987850a12) (w 0x5e415280d50872 0xadc203847b107a 0xb440fe81a709fa 0x20f40bc840f036e))) (q (q (w 0x1960fe84fd00ca 0x13f422284c90b89 0x1942e0817512ce 0x35604281f503fa) (w 0x10442d485b102ed 0x259c27e80d50ba6 0x273c0d3830505e2 0x7f403285c102e6)) (q (w 0x10f206ac08503ea 0x6e406a8325064e 0x170427e896702ea 0x2140fa81fd00ca) (w 0x1942e081751662 0x6e427e81f5010a 0x2d4a032c1fd12ce 0x2160bd817502f2))))) (q (q (q (q (w 0x184c05288470d4d 0x20f4184821303fa 0xeec01140a583fa 0x31c411782b703e2) (w 0x1941ab80a5139e 0x35340fe896709fa 0x7f427e806506ae 0x1dfc30787848047)) (q (w 0x8c0fa8af880cb 0x29618b80130636 0x14e40be82e3036d 0x1e5418d88751106) (w 0x8c05281b9062e 0x35615f87d0814b 0x184c122839b05e5 0x274a0d3c28f063e))) (q (q (w 0x6de0fa8c990ba2 0x72c204883d0ba9 0x133426881771112 0x341401181b7010a) (w 0x16cc0748001063e 0x16c406a82a5014a 0x16cc07481a700ca 0x112c26640d5854a)) (q (w 0x124c248843c82ef 0x29406a808502ee 0x21ac2e789fe81ab 0x29401180d51592) (w 0x35623d85fa814b 0x273a0bbc26f0605 0x9da0d3cac30572 0x2714109820100e2)))) (q (q (q (w 0x13f40bd85fd0bf2 0x8e464841b7814a 0x72e11c81fe8373 0x6dc059818705fd) (w 0x29415281a7014a 0x2cc11a83888167 0x296052854909fa 0x1782059c5490711)) (q (w 0x271456141a782f2 0x27c464788490aea 0x8d454441b7834e 0x7f601284da83e3) (w 0x2b0c15680fb0202 0x27c419881b90816 0x7c40d381b71ad2 0x14641908aaf1476))) (q (q (w 0x7c401185491476 0x3ea0d3c0a509fa 0x11c00480251166 0x1344462809306b2) (w 0x2efc56b8849099a 0x2940d382b708aa 0x2961578a7a8127 0x69e3e886110f81)) (q (w 0x6de3c786110f55 0x6d20dcc2311525 0x7fe049827d10ea 0x80615a82af0369) (w 0xc0c11a80a50369 0x8c2e581b90402 0x172c0dc81ff0126 0x22440d940a58046)))))) (q (q (q (q (q (w 0x7fe28f81870bfa 0x27ac60283bf0609 0x24c10086e503ea 0x2cfc0d3425b8046) (w 0x2b541a780cd01de 0x4296825b09da 0x10ac2d985b101d2 0x6dc01182a50baa)) (q (w 0x24c28f80a50402 0xd3a0d3c5cf014b 0xc14066827b01f6 0x7fa066c51f018e) (w 0x317c38441b78126 0x6dc5f882130ae6 0x16cc00080e9019a 0x14440da81a70b62))) (q (q (w 0x8041c58187014a 0x8c15285fd0bf2 0x2d02052c0930a3e 0x8c4011830303ca) (w 0x14042fc8507014a 0x2941c581870372 0x336049851f0046 0x20d3c5f90a0d)) (q (w 0x339c2d881b30e36 0x61c0668295034e 0x2940dc85010716 0x259c04980230a3e) (w 0x8e04988af0126 0x3a2049c6711871 0x2962158445167e 0x13f411680b3115d)))) (q (q (q (w 0x2ce2fe80230092 0xa5a066c54d1459 0x17f40118049045a 0xa945ce8ae8834f) (w 0x2cc2fe80230092 0x2ba20d3c1a70367 0x124152822d10ea 0x6d605985fd0046)) (q (w 0x8845a9883d15a5 0x1240d98227036a 0x2ca0dbc5fd0046 0x32b403241b98b62) (w 0x2d4c30982d905c6 0x69c0db87f90442 0x6cc11381b90002 0x6d42fe80230092))) (q (q (w 0x6cc110883d060a 0x6d42fe80230092 0xc1c0f28b16834f 0x2fec0d380b30612) (w 0x17f40118049045a 0x1944f382968167 0xb6417682e30ff2 0x1960d381b10bee)) (q (w 0xc2441e81e5060d 0xc12059c1a70166 0x69c1138ba100ca 0x8b40428221107a) (w 0x17f401180490166 0x14aa032c4bd0047 0x78c2ad85b7047e 0x6c40e782cd1012))))) (q (q (q (q (w 0x2041cf83631002 0x358c5c54085867a 0x25ec3d3892b1692 0x21400487f50102) (w 0x162c2f58816810b 0x91426b890b0a4a 0x156c2db87690002 0x20044048d230322)) (q (w 0x2041cf83630206 0x49a059c783067a 0x2400380b3125a 0x216042833d0102) (w 0x203a059c72f1011 0x82c25e8557045a 0x118a0c8c023149a 0x2e3c40b83631506))) (q (q (w 0x26bc3ef41a78f9e 0x237c2dc835f1946 0x1b7c3818207034e 0x28a20d3c0230f9e) (w 0x203a0d3c1a7054a 0x2452681a7130a 0x40c05980230322 0x8c08f8115149a)) (q (w 0x6462ed88168167 0x47c05981a78f9e 0x33043ef40b39002 0x155c231880f0772) (w 0xe7c1ce84bd06c6 0x19cc0408cd9006a 0x293408184111482 0x6ce01187cf1002)))) (q (q (q (w 0x237c5758b8f1011 0x16e40bf83330002 0x17422b82111242 0x78a02ec80100fe) (w 0x1c0c06784bd0c36 0x8c52688090ab6 0x1f3c0c881b2836b 0xa943b481b5125a)) (q (w 0x200404287bd02fe 0x19cc66c80350102 0xb3c105405d80ba 0x20433987f50166) (w 0x2702042c97b19a6 0x153c3e788090ab6 0x1afc07e882f136e 0x1fd406780c90f7a))) (q (q (w 0x2ac05b8a4d0f4e 0x8f4585828b0046 0x2d7c52687a705ae 0x67c0bf80010e06) (w 0x2cc54e88df1002 0x334c4bd80810ce6 0x216042818d0ed2 0x277412988dd182d)) (q (w 0x2140598afb05ae 0x320c040816e8167 0xb5460b81eb12f2 0x2cc04287a713ba) (w 0x214059805c810b 0x78c42c857080bb 0x2042c00f0012 0xa742a140b3953a)))))))) (q (q (q (q (q (q (q (w 0x5be01189e081fb 0x1b020c6c023161d 0x1fea0c8c6b90bb2 0x312c5a741b38bb2) (w 0x6de1158ad6836b 0x282a0dcc023144d 0x226a0ffc371159e 0x16dc56f42018046)) (q (w 0x8fe01189ca840f 0x2129cbaf0e05 0x93c000425b8b72 0x9461288000849f) (w 0x2137c5a70001 0x216400042778b36 0x9f62ca800084f7 0x97214bc5970001))) (q (q (w 0x8c262425d8b06 0xafe01184c0855f 0x1722167c0230b8d 0xf6c00042f38046) (w 0xc7e1ef800085ff 0xfaa190c58307d1 0xf9400043258b06 0xd5e2cc8000869f)) (q (w 0x17d21acc0230bdd 0x8c261435f8046 0xe6e01184be8717 0x21dfc0230be5) (w 0x8c439425784ae 0xf7e1f0800087b7 0x237a1f0c58312f9 0x8c41943e58b06)))) (q (q (q (w 0xfae0118a2a87d3 0x2203c0230e69 0x160c1b6440f8a82 0x10e62c18abe86db) (w 0x28da21ec02311f1 0x160c31e443f8b06 0x114662c80008897 0x23c222ac0230a45)) (q (w 0x8c0c2446f8046 0x126e01184e2830b 0x2b7a1bec02306f9 0x160c2f844bd8b06) (w 0x13062c18d2e897f 0x22a261c023128d 0x8c535408b8046 0xede1db8000898b))) (q (q (w 0x2af2271c5690001 0x170c00044e58b06 0x1426011852089fb 0x23aa28cc0230b25) (w 0x160c65f451f8046 0x148e2c185708a43 0x22a0c583122d 0x160c58443ef87de)) (q (w 0x99613280008a87 0xf66011858307b1 0x2f721b0c58306c1 0x70400045498046) (w 0x153e30e80008383 0x26122b4c0230b11 0x160c27345718046 0x6fe01181be89cf))))) (q (q (q (q (w 0x22b9c5831745 0x8c03140018246 0x160c01188d680c7 0x12b420d83308047) (w 0x48e4298b4b06d6 0x1921b5c8fd057d 0x11545fa441b9606 0x1774085848505be)) (q (w 0x11561d0838a8217 0x12b63e084310f9d 0x15ee303855d0091 0x50a2c1ca4d0091) (w 0x192054c0a9024e 0x52c37e458990a6 0xe54032458b8db2 0x1922cac56d0b27))) (q (q (w 0x12345fb459791ee 0x166e0a586e88b33 0xe542b6823f0ed5 0x169e2b68064847f) (w 0x16a60a78bbf0d51 0x1d9457882c1112d 0x16b623d84b10742 0xe842d8c47b0715)) (q (w 0x1b2410b86868b6f 0x16dc2d6814b02a2 0x1dac2eb88bf0dd2 0x1dac2eb828e8b5b) (w 0x1d7c442875b0b5a 0x29722d6c9350eaa 0x5bc3b545b79566 0x166c3ad45b98ada)))) (q (q (q (w 0xeec343459b8d92 0x166c26885bd8292 0x176c2c986e90d92 0x1d7c2de81f70eb2) (w 0x51c35481490d0e 0x166c3aa86c90dd2 0x230a0fbc56d0ed6 0x2f2a2b6c32b0816)) (q (w 0x2f2a2c9c1f71562 0x164c04d459b8182 0x7dc09b83008b27 0x2460488308826f) (w 0x4cc2dec2ed1795 0x1d543af8101103a 0x24404a859b03ee 0x2b72048c1f70b26))) (q (q (w 0x2440468301152e 0x16f409e408d83ee 0x7ba099c1f7013a 0x4cc0448301152e) (w 0x7dc3af8893015a 0x24407b802b011a 0x37c11f82c08113 0x3dc0158089001e)) (q (w 0x272044c0910202 0x236044808d026e 0x224046859b03ed 0x2aea044c1f70b6e) (w 0x2363af81f70eaa 0x2240208add03ed 0x10407683048083 0x16dc07d40918112)))))) (q (q (q (q (q (w 0x3b60fb8091047e 0x1162099cc7114b9 0x1d7c09980fb0ada 0x16a407682c10eaa) (w 0x234020875b0dd2 0x10e04880890086 0x3040788bcb0601 0x2974180408d83ee)) (q (w 0x10c0a28067011e 0x7dc0448041011a 0x544061875a8083 0x1a1c3aa875f0dd2) (w 0x54437440438082 0x2c9c34380678eb6 0x1040fb87550ebe 0x127464740898086))) (q (q (w 0x1d54021808900ce 0x7dc02086870ebe 0x176c43387588083 0x1d543af8595117e) (w 0x2caa021c1f70ed6 0x10c0fb87550ebe 0x19e2ac80648087 0x1aa40218a550eb5)) (q (w 0x22fc2d340418082 0x1d7c2dc875910ce 0x2f3426640438eaa 0x12741d989b28113) (w 0x2ca2044c0891332 0x2361ca87550ebe 0x10c04683950999 0x2a2c25d8b2a8087)))) (q (q (q (w 0x23e1738264811b 0x192048c50105e5 0x61437540ed8abe 0x1b2c3b9877515da) (w 0x5c40e18ae881e3 0x3ec0d48d0a8267 0x151c1af41378816 0x7de00b88d48353)) (q (w 0x1f5437c814b0da9 0xab4159801084cb 0x22040a88018872b 0x11664348b4e8033) (w 0x1f5435a81590d25 0x12766a086f482b3 0xaba2a3c5e300cd 0x46c44945938742))) (q (q (w 0x2ac12e4595822e 0x2ae169814104e6 0x24021f5c59f07d5 0xf407b459b8862) (w 0x4fc24f8046807b 0x71400880c117a6 0x62c5ab40c180a6 0x13a443281228b4f)) (q (w 0x13b4275832f0652 0x16a60bd81750f2a 0x5d40bd8d2900ca 0x56415745b782f2) (w 0x13ac2bc8ca70742 0x1920acc7d509da 0x1f5421981590246 0xcbc19484e90b6e))))) (q (q (q (q (w 0x5ec1478d290f2a 0xadc35a817902ea 0x56627784eb0baa 0x1de2275cd2900c9) (w 0x28643f442018402 0x1942ed85d90f8a 0x5d4398832d09d2 0x16a42b0817b02f2)) (q (w 0x13b456487ec89db 0x157c50a44ed949a 0xcbc19484e90246 0x5d40bc8c4d0f2a) (w 0x275c3e2412382f6 0x1f5419684e91432 0x5d40bd873109da 0x10ac0ac432d82f2))) (q (q (w 0x190427687d5055e 0x5d40bd81790b66 0xcbe1b1833e82b3 0xcb43f484d713da) (w 0x313439883290fda 0xe840bc817502f6 0x48c0ac83a11806 0x3f20acc28f0b66)) (q (w 0x267c44e882b04d2 0x112c52884b9086e 0x1cc43c9871d1a52 0x1fd40bd817902ea) (w 0xe8460187ed074e 0x4c207ec4ed0faa 0x1f142d587e90bb2 0x3f416087490e46)))) (q (q (q (w 0x5d43988329189a 0x5643fa817b02f2 0x1f541d08c030fda 0x269432040fd89da) (w 0xca6694898a8263 0x13b43ea82c10261 0x5ec0ba81590fea 0x13b43ea832902f2)) (q (w 0x5ec0ba81590fea 0x3f43af413182f2 0x1fd44de873081fb 0xca60ba817902f6) (w 0x4c4194825b01f9 0x1be207ec12302b2 0x1f5411c869302a2 0x4c607e8bfb09da))) (q (q (w 0x3ec0acc29505e5 0xd3c05f82771616 0x1e5427784e90d06 0x96466482768653) (w 0x1d7c27784e902f6 0xaac1ab895c84b3 0x3c08d8259198e 0x56450d432d854a)) (q (w 0xcb4194800904b2 0x5e40ba817b169e 0x18c43ea4159854a 0x5e427681230e62) (w 0x9663fa817b02ea 0x56435a829f0325 0x13b43a488f30faa 0x140c15282550ebe))))))) (q (q (q (q (q (q (w 0x313432081310fda 0x1fd40bd817502f2 0x13b413282590f8a 0x267c634413181fa) (w 0x5660bd8307150e 0x312c0ac82e70401 0x34a438586b5189a 0x1fd42dd875f0246)) (q (w 0xb0422584ed0faa 0x4c40ba817902f6 0x13b413286f901fa 0x13ac14740fd81fa) (w 0x5e40ba817b01fa 0x211a07eca4d0246 0xb9c18341238362 0x223424a888e8263))) (q (q (w 0x309c1b9865282b3 0x28343eb41758abe 0x3b652680ec82f3 0x5ee07e84950185) (w 0x64e3e084650ee9 0x134a100c82100c9 0x20fc20b42598776 0x214c1dc87b484cb)) (q (w 0xca60158033125a 0x2934444802305fd 0x32ea011c0fd0632 0x8c1cc846706d2) (w 0xcc49680db0632 0x2c406f83290056 0x2542011c0fd054a 0x3f42ea82b10c86)))) (q (q (q (w 0xca629184c48563 0x37c019802b125a 0x332a196c2a50162 0x309c02482b10aee) (w 0x1c52683c9065a 0x1ed4011892d0062 0xdfc18c80db15aa 0xa9406f80330056)) (q (w 0x2c4190832707c2 0xef42c4402381fa 0x24b452685230046 0x37c019802b0f6a) (w 0x192011c2a50162 0xa6c34f42b19a5a 0xa3a14dc33b0bb2 0x34440b40238046))) (q (q (w 0xd5c0f1806481a3 0xbfc25a8853149a 0xcc49687b50632 0xa9405880df0056) (w 0x8c152825501fa 0xcb61ea80648047 0x23a1b4cb011191 0x61c676408f81fa)) (q (w 0x20143b186970ff6 0xe9e0c38ad886e7 0xc641f0c0fd0185 0x36c01180b116c2) (w 0x155c3e34437854a 0xf243da44678f96 0xc9c15280df086e 0x2c401183e70656))))) (q (q (q (q (w 0xe2c2188cc0886f 0xa3c0c984b9882e 0x3a41e5812706d2 0xf9c19284010656) (w 0x2d844c6839f06c6 0x33e4401419387f6 0x404441848a89af 0x31c3da83a10326)) (q (w 0xac012800701b6 0xf9c21b83fb0802 0x2c406f80330046 0x30fa012c0fd054a) (w 0x5444418ab10d5e 0x176c3e041019192 0x105c14784b901a2 0x34c43da83a10202))) (q (q (w 0xf2c063802510f6 0xa9406f80db01d2 0x2d8421b898d064a 0x96058802307f6) (w 0xcc0038377073d 0x1454024402b8056 0x11543da40db949a 0x36c3a5812706d2)) (q (w 0x1bd453186f30e0a 0x263401580250df6 0xa9406f8007086e 0x10041958b6107f6) (w 0x96058802307ce 0x1f02015c9831001 0x1f8206dc7cf1306 0x1f043eb87db0b02)))) (q (q (q (w 0xae2ab802a8203 0xac4eb80d1082d 0x99407480c701b6 0xa3c07480c70202) (w 0x298419283cb149a 0x941fd8b6104b2 0xa9405880df0046 0x643254023884a)) (q (w 0x1bac0a786aa804b 0x2c652685888057 0x15bc0248c230cdd 0x36e526807100fe) (w 0x3ae09e80eb0609 0xf5c44484130731 0x1dfa080c0fd0632 0x2222093c77b0ae2))) (q (q (w 0xc6406184d107fa 0x1c3c16a40c381fa 0x2c20c9c0fd05ce 0x67c33242598a42) (w 0x14c1158ba5012a 0x25607e81c5072a 0xe5404a88690181 0xa94514805b038a)) (q (w 0x1fc0098089000e 0x1104420409581fa 0x252060c0fd0842 0x28a402f881f03fe) (w 0x1c152807f0182 0x17e07e80230026 0x2561b8811b08f1 0xbbc09a839510dd)))))) (q (q (q (q (q (w 0x13c0c980eb04b2 0xe7c038842300aa 0xa941608ab109be 0x254526805f0092) (w 0x36421380fd0046 0x306152800701be 0x1240ba80950835 0x30452680d900be)) (q (w 0xa9400380df0046 0x17e07e8a748047 0x58a04ac4c100c9 0x168a060c0fd0526) (w 0x3f419840d9886a 0x4d607e882e81d7 0x25ba0bac0fd096d 0x3f4444419381fa))) (q (q (w 0x71607e89a8833f 0x27c20ffc0fd1495 0x3f400a426581fa 0x4607e8010802b) (w 0x2f62005c0fd0015 0x3f44df432581fa 0xda607e8acc8663 0x2b3a1bbc0fd1039)) (q (w 0x3f410f439981fa 0xf9e07e84ba843f 0x3721a6c0fd0699 0x3f45a440dd81fa) (w 0xf0607e83c087f7 0x12d2209c0fd1109 0x3f40b1441b81fa 0x108607e887682c7)))) (q (q (q (w 0x32aa211c0fd132d 0x3f455d442581fa 0x10d607e8cf2884f 0x2e82092c0fd0249) (w 0x3f420e443781fa 0x110607e8b58883b 0x138a25ac0fd1339 0x3f44dd44b781fa)) (q (w 0x12ee07e8c248973 0x117a271c0fd1331 0x3f458b445f81fa 0x13ae07e868c89d3) (w 0x2522276c0fd1365 0x3f452c44ef81fa 0x68e07e81a28a2b 0x210a2b7c0fd1185))) (q (q (w 0x3f442a457181fa 0x160607e86748aef 0x122a2d4c0fd0e1d 0x3f4579448b81fa) (w 0x16e607e862a8b6f 0xfc2201c0fd0805 0x3f401c43f181fa 0x16f607e88e28073)) (q (w 0x7722e0c0fd17cd 0x3f40f741dd81fa 0x170e07e88ec83df 0x22aa131c0fd04c5) (w 0x3f400045c581fa 0x3be07e80ee8003 0x1b9a2e3c0fd1869 0x3f464745c981fa))))) (q (q (q (q (w 0x15b607e856c8b97 0x2caa044c0fd0111 0x3f404645cf81fa 0x174607e8756811b) (w 0xe520fbc0fd03ed 0x32b43ba40fd81fa 0x1d6c3df832c872b 0x1f6c2aa832d854a)) (q (w 0x214438845d38fb2 0x8b44e283090e56 0x27c07345d38ba6 0x12204fc37b01ca) (w 0x11620cdc19b1ac2 0x12a22cc2931562 0x12e242810b118e 0x42e3c380cf07fd))) (q (q (w 0x175618883131361 0x302085c10b0dd9 0x178611688691562 0x17ea2eac5d70ba9) (w 0x178c47245eb8902 0x1ea22f7c3110626 0x42a2eac7a50baa 0x17c62f7810b8582)) (q (w 0x2684017822d0afd 0x1db40e7810b07ca 0x1db22f8c2810be2 0x15d401645ef8bde) (w 0x17c42f783e51342 0x1cda016c2810216 0xc4c186802d12e6 0xc344b9402d8f2e)))) (q (q (q (w 0x1cda2f8c7970626 0x16cc1ff45f3904a 0x1e6c2ec87a887ff 0x98400a45d9805a) (w 0x57418582250452 0x60c0ef8cd90416 0x6c427f852502fe 0xaec22b85d90a56)) (q (w 0x1e44189830f061a 0x1e6c2ad82810006 0xe0fa8797005a 0x156c001859d0989) (w 0x17cc3cb802d0f36 0x1e5c016879b0ab6 0x1cda001c313061a 0x155c262402d8be2))) (q (q (w 0x148c0d0852082bb 0x1e9414183fe8307 0x60c51084ff0b1e 0xb41888313061a) (w 0x17bc001879f0aae 0xe3cb810b07ca 0xb6001825b0ea5 0x1d4c01685b50ba9)) (q (w 0xb0422740038006 0x21f42ed887e805b 0x42e08c81150576 0x10e20d0c49509a5) (w 0x14820efc12103a2 0x3222141c52302ea 0xc2e50c836f070e 0x21fc290852307ca))))))))) (q (q (q (q (q (q (q (q (w 0x13042908283023e 0x16cc29f42838bae 0x1242a081871736 0x148c301874b01ae) (w 0x175c26087051006 0x10a41eb8440861b 0xc3419e836f061f 0x175c3b5842b0f56)) (q (w 0x175c43f85210a46 0xf8c2b942838506 0x13042908283023e 0xa0c00781de8507) (w 0x16ec26085230a42 0x148c1b7852083bf 0x25b42c283448507 0xc362eb86030e0a))) (q (q (w 0xa0e29182830691 0x4d406b833d061d 0x1dac0ef830d0d82 0x14844b281650b76) (w 0x175c14181d10f56 0x148c26084df1596 0x1c120efc5b30a7e 0x110434f84a701e6)) (q (w 0x77c195833d0b02 0x1eac290896502ca 0x1240e881b10bae 0x148c2608283039e) (w 0x148c290836f0c06 0x3ce0b881c68093 0xc23f847d148d 0x77e4ef81c4838f)))) (q (q (q (w 0x5343f0805f0d3d 0x1eac3828d59029e 0xc360fa82008507 0xf620b7ca4d02dd) (w 0x2934143430f949a 0xc4614f82f2850f 0xb9c55885a9040d 0x20e40324207854a)) (q (w 0x27dc4294313949a 0x47c12d83e50626 0xcae54785388627 0x20e4081885306de) (w 0x1d9408f877f048a 0x20e403283e50626 0x192189ca4d023e 0xd16526811f1a02))) (q (q (w 0x5243ed85c90d31 0x1b6c37f82f70296 0xb7c0df8bf4870f 0x2e044088699037f) (w 0x1b6c08f877f0206 0x1ff42af88210bfe 0x214c05a883b08f6 0x5c08b8387068a)) (q (w 0xa3c160883e87af 0x11ec1eb87db057e 0xe1c1a288531076 0x45c05a80170626) (w 0xd160f184c48627 0x214a1c3cc690611 0x34041ebc065131e 0xf661a78313149a))))) (q (q (q (q (w 0x11cc1ffc47b0a31 0x9ec4f483ee894f 0x11e41ec80170012 0x134e0078313069e) (w 0x9ec26986c507dd 0xd3c1ec80170012 0x1ff21ecc00f0626 0xf642ef858f09ea)) (q (w 0x1bfc1f187b90796 0x1622269c0650bfe 0xc4c00b8741010a 0x91426944f5949a) (w 0x1d941ec877f1072 0x2dc27a8a4d054a 0x13d60f1859689a7 0x5c00480830b82))) (q (q (w 0x134c05b8313001e 0x24e44ed4525949a 0x2dc1e584f50a57 0x5c2b886ff149a) (w 0x134c1f187b907ba 0xf7629285290eca 0xf642b98a4d07ad 0x203a189c31307ba)) (q (w 0xab468943d78b66 0xa7c4b843d98566 0x114e22984e287bb 0x2042269ccb30609) (w 0x293463044e38e46 0xc4c68884c489eb 0x208409d88528a4b 0xc142e682768277)))) (q (q (q (w 0x119416c823d0796 0xd8c2988a49058a 0x214c51486190362 0x1ecc41085ff0112) (w 0x149409d877f002e 0xc4c3e580090502 0xddc0ee413b8dfe 0x5c09d83e10b9e)) (q (w 0xa0622983e08277 0xa4448184f7003d 0x12ec00fc80f0f72 0x29340a681290846) (w 0xf9c0e2801e86ef 0x5341bb84cf075a 0x1a642e782810d76 0x1494410813b00fa))) (q (q (w 0x293409486ff002e 0x7c12d8764803f 0x4ee14085ce803f 0x16d44078c510d76) (w 0x16ec3dc801f002e 0xa0618987cb0dfe 0x1bfa100ca4d0401 0xf4c1408765199e)) (q (w 0x1ee418987cb003e 0x5c2e74377888e 0xf4c06a437786ee 0xeb600b808881ab) (w 0x20441f58423101d 0x1aec1408765002e 0x7c1d687b906ee 0xa0406584cc8503)))))) (q (q (q (q (q (w 0xc4c3e583ad0f72 0x1bfc1bb86bb003e 0x1f2c1fb8810803f 0x7c67785210db6) (w 0x2012065c6ff0626 0xd8c29d851d114a 0xd6421f83d68503 0x101c231877f0502)) (q (w 0x1b6c3e58811090a 0x7c677852100ca 0x32c3dc86ff0626 0x14840328821149a) (w 0xf82065ca4d0626 0x8840794281802e 0x19427e882106ef 0x4dc26d80af07b2))) (q (q (w 0x102c68888490776 0x271c193831f0812 0xc4c00f800909a2 0x24f415284110502) (w 0x7e52680cb051e 0x99439383330e51 0xa943b2801f0856 0x32c37f8017127a)) (q (w 0xa4427b8902803f 0x1ee43fe828f101e 0xa943b280650582 0x7c35d8d11149a) (w 0xe1a00fc0cb0626 0x544271406582e6 0x29144d340af8d32 0x319c05689fb01f6)))) (q (q (q (w 0x344c128827f04de 0x5c057806503de 0x20fc0c286db017e 0x1f2c00f87db051e) (w 0x2842032c6ff0626 0xbbc3c68301015a 0x2403281710b42 0x20fc0c286db017e)) (q (w 0x1f2c00f87db051e 0x71a004c6ff0626 0xb3c15f872304ce 0x1c9c1f48a010682) (w 0x544638869880cb 0xacc1ec81ef00ca 0x203c3f58009052a 0xa3c41f81850db6))) (q (q (w 0xc4c3e5801f0fb6 0x1bfc3dc825b0eca 0x53c14f80648013 0x203c41f80090d76) (w 0x1f2c3f587b9051e 0x7c3ed86ff0626 0x71a004c25b0eca 0xafc3918267068e)) (q (w 0xfa414382cf05e6 0x261608008803f 0xa22032ca4d0405 0x293414240ad949a) (w 0x32e526828a815f 0x1207dca4d1379 0xc24740058006 0x80e001831c838f))))) (q (q (q (q (w 0x6ea128c0030ca1 0xc08641bb8006 0x9fe001843c821b 0x6f2140ca4d1205) (w 0xc24341bd8006 0xa26526898a850b 0xdf20afc00302bd 0x2934693428b8006)) (q (w 0xc765268508859f 0x9e218fc0030c89 0x293445e4279949a 0xe1e526863086fb) (w 0xe5a1d6ca4d14f9 0x29341ba4397949a 0x19e526806686eb 0xac204aca4d0129))) (q (q (w 0x293409342b1949a 0xf5e5268546824f 0xc32001c003013d 0x1fc32c409f949a) (w 0x8e0078022861b 0x10e21f3c56b0939 0x16cc1f843f7854a 0x10262aa868487e3)) (q (w 0x1852060c8690181 0x5c402244238ac2 0x5c6152846c808b 0x131221ec5451041) (w 0x309c262443f8af6 0xdc4007854288a7 0x2902236c25b0b76 0x28a2236c46d0b76)))) (q (q (q (w 0x11b403f800700b6 0x1fc1b88013069a 0xd96067836480ff 0x121e00983710699) (w 0x123e2c184c70de9 0x1a4437a82eb0fad 0x160c20a82eb8fb6 0x8c42bf441586ce)) (q (w 0x3fc15b80fd082a 0x3a4020807f0c02 0x2cd4199846d01be 0xf2c1a98393166e) (w 0x1e400388b9001e 0x12bc0a940ff890e 0x68407f8478882b 0x2cdc1938353082a))) (q (q (w 0x1e41b883931172 0x11b4003800f01be 0x54444c4007890e 0x80406fcb6d170a) (w 0x125c22080570556 0x13c03c86011192 0x4c0038371090e 0x100451c400780fe)) (q (w 0x11c409f84cd011a 0xdc4009817b092a 0x13e0038487009e 0xf8420984930b95) (w 0x1c027815301ff 0x1e24380790026 0x13041f2826308a5 0x1fc2c1800f07ee))))))) (q (q (q (q (q (q (w 0x1c1ef848700ae 0xa6c262400786e2 0x23dc2c1804f86e6 0x1ba406d86fa80af) (w 0x3c4e189db00ae 0x1e403f846d06e2 0x121c31980130826 0x1ba461185ae81b7)) (q (w 0x5ee13e8576827f 0xc8403c813f00ae 0x121c038800f0922 0x18cc236807f0b06) (w 0x15c0bd8a6e80af 0x12e419080db06a2 0x124c24880130826 0x114a02bc00f0c66))) (q (q (w 0x15c52b898f0b46 0x268c03f858306e2 0x4c31984b90826 0x309c194405786e2) (w 0xf7c1f2857701b7 0x4fe03f858306e2 0xafa027cc27009d 0xccc19885df112e)) (q (w 0x13c20d84411406 0x1c24380790026 0xf2c09f80e900ae 0x11e423a83fd08f6) (w 0x1fc2c1846d06e2 0x1fc2c18c27065a 0x66c158400780ae 0x11e40bd807f000e)))) (q (q (q (w 0xdc409f800f0a86 0x3e22a852a800f 0x16c1b883491835 0x1312027c00700aa) (w 0xb045204055986e 0x309c003812100aa 0x1e03f8583009e 0x5a40038c851399)) (q (w 0x15fa027c99b000e 0x15615783a10122 0xebc2a5828d03a5 0x133420984d080af) (w 0x1e6582833e80b7 0x1fe16e81e106bd 0x44423f858714bd 0x6ec10185a50492))) (q (q (w 0x188c31286270c7e 0x7405083f9017a 0x53c07380e50696 0x1c2c17980ad04ce) (w 0x24621d80c912d6 0x27142bf81ab0571 0xdbc02740a18612 0x8b405040bd9912)) (q (w 0xef44e2888b0143 0x244c5ba85570dfe 0x12c430082a50456 0x53c0cd814f01c2) (w 0x2ac40f881b481cb 0x44625886011162 0x4fe34c81510dfd 0x2ac414988691a85))))) (q (q (q (q (w 0x12c4300815102f7 0x44409f85590b06 0x4fc2ac858308b2 0x68625886010222) (w 0x6d617782ed1a85 0x160a0d0c1a102ad 0xe6423b41bb8abe 0x74e1918327022e)) (q (w 0x1e820f0c59f06b1 0x2a8c17c42498436 0x194c18a81b11126 0xa940b283170b06) (w 0x5945b484c484cf 0x17941668478851b 0xa340c584c503c6 0x99c0b283170632))) (q (q (w 0x1e2c2d8888e8317 0x68457783a10a92 0x270c440839f00fa 0xc5c18a89b910fe) (w 0x62e0c5826702ca 0x278a0acc1591311 0x5fc0574267848a 0x6c4181820b052a)) (q (w 0x91448582c505b2 0x68e0d184bc815f 0x1c0a146cd1d0dd5 0x23a14dc6bf029e) (w 0x12426242ab823a 0x39616080e50563 0xbe61f18117131d 0x2faa18aca250b05)))) (q (q (q (w 0xaec04a43199a9a 0x2acc5de8318812b 0x12c407282c28633 0xb0e0d084c481cb) (w 0xd6a190c0b90d65 0x110c2228403046a 0xee4435836904be 0x1e9a193c21b0647)) (q (w 0x5c2196c41112fe 0x5c602f822b0b66 0x246c17b83ad0581 0x199c6a681ab033a) (w 0x5c44268d39028e 0x8ac07283210506 0x17c5128c6f04ea 0x16fc5af82b882e3))) (q (q (w 0x4c00b832d0316 0x31bc13a8171001a 0x1a2a0b8c2a5144a 0x1a3a0d5c6ef029a) (w 0x2fd4081811309de 0x1a2416c820b0362 0xc240ce82e716da 0x2220dac1b5044e)) (q (w 0x5c40a981ab8356 0x169a0b8c0e50642 0x25c4160427585ce 0xc846a687df053e) (w 0x174c11582750eea 0x22ec27c8ad08507 0x1d0c04a42b9854a 0xa0c15c82c10fb6)))))) (q (q (q (q (q (w 0x8ac06482750eea 0x18041f386f50ba6 0xc84152804102e2 0x2b443ed417181ca) (w 0x2e0c44c84c50ab2 0x9d60b8858301ca 0xa541528b250159 0x10437a80c904ea)) (q (w 0x160c0728321054a 0x1564124427582e2 0x4c43b782c1012a 0x5c42c1827500be) (w 0x2b4c5ae876e8493 0xb040c58559012a 0x4c00b87a102fa 0xac202fc05f001a))) (q (q (w 0x17c16087db0ab2 0x8bc11985830472 0x17e0b880e50492 0x110c0e2860913bd) (w 0xd8416041c58dde 0x7160e284cd078a 0x1b3425c8b030989 0x51c0b885830ab2)) (q (w 0x39419083e7038a 0x110c1e2417180be 0x77e0ef84cc8493 0x7140a386cd02e2) (w 0xc8402f83e70492 0x6b41c2417181ca 0xbdc11c83c709da 0x51c36681df02e2)))) (q (q (q (w 0xc8402f83e7038a 0x6ac190405f81ca 0x17c300815301ca 0x14f445887a080bf) (w 0xd24424879d02fa 0x62c558859f0bb6 0xcb43d5878b0582 0x340098017062e)) (q (w 0x133423d84950112 0xeb436d40e5888e 0x2a9c0d141478dc2 0x2274344817185b2) (w 0x52434e869f17ee 0x5c437541a3854a 0x1c0c3828bf7113a 0x11ec2d981470346))) (q (q (w 0x17c0728447099a 0x3961608327054a 0x3940b8c4471931 0x2a5c02f40e580be) (w 0xbb417787308347 0x2fcc56389b48357 0x6b621b823918d2 0x58c2c1855f0129)) (q (w 0x6ac54c844b035a 0x25655982d905ce 0x12f42c182951861 0x10dc04a8c6f060a) (w 0x137c5598a97189a 0x10416085b31562 0x30fa04ac05f054a 0x6ae3338b4f0296))))) (q (q (q (q (w 0x6aa0d6c0fb0581 0x25402f8b1b18e2 0x2e1426241c581ca 0xa342cc82c083bf) (w 0x6ac3818d3917c6 0x1bd402f82b3056e 0x92604a86c301ca 0x92413ac22f0611)) (q (w 0xa0c5078b4e8507 0x68c0d542498492 0x1f620d1c0e5012a 0xe5436942838b16) (w 0x7cc1178a528563 0x160a0f9c1c50346 0x51c36d81b707ae 0x25402f814b051a))) (q (q (w 0x7140d182e50492 0x68c17282b103e6 0x25407282a50082 0x68e12481c505b2) (w 0xb020dbca970355 0xab456841a38346 0x1b6a0e2c05f0346 0x68a0f9c6ff0296)) (q (w 0x7cc3ed4249938a 0x160c0e2806703e7 0x25407282490456 0x22640a58b84838b) (w 0x39404a81c516de 0x17c0d182ad16fe 0x17c0728b11012b 0x5c00c86ee8347)))) (q (q (q (w 0x2a00cc00d0026 0xf606b848b007a 0x920e2cb890f19 0x232402f80d30046) (w 0x2e62011c0e5012a 0x232417782b30c0a 0x2540e2805e81a7 0x520e2c02301ca)) (q (w 0x51402880250526 0x71415980d30282 0x39404a88c900be 0xa4c01e42498346) (w 0x254464805f0492 0x4c2124c1a301ca 0xac601e8cff03da 0xacc07b81a50601))) (q (q (w 0x7dc5e281928573 0x2d415c801500d6 0x1441588023004a 0x232402f8141028a) (w 0x1460d180e5012a 0x2d626281a117a9 0xb9c43d82490b06 0x39404a88c900a2)) (q (w 0x46c08b802480a3 0x34c55b411b9192 0x17c177803d0046 0x68c07280951192) (w 0xa449180ea8327 0x1ac09a80f9007e 0x51408d80d7007a 0x17c02881930282)))))))) (q (q (q (q (q (q (w 0x39404a80191192 0x35c5b140298346 0x159c07e403f8892 0x10a41f18307004a) (w 0x15bc07c80d306a6 0x112401f80230236 0x232402f83990932 0x68c07280950032)) (q (w 0x21ec05a403f8052 0x6940e28b830b06 0x17c24f80470566 0xa407280951192) (w 0x34c1834047807e 0x68c011804701ee 0x14602f80e5012a 0x23241188111187d))) (q (q (w 0x160c1eb82c080d7 0x341c3ed82210eea 0x4d41c6813d187e 0x2324014801901f2) (w 0xacc028806b01a6 0x17c011804701ee 0x6607280950346 0x11ec42f88370735)) (q (w 0x1440358019027e 0xacc15b842b06ce 0x11c07b80f9052a 0x39404a805f0046) (w 0x33fa00cc0290346 0xfc0f6813d040e 0x23240d1803d05de 0x17c00c80e5012a)))) (q (q (q (w 0x6401e82ef060e 0x25402f88c90346 0x8d4035401981ca 0x2c00880248047) (w 0x2fc0118a89004b 0x254464805f0032 0x8c53981a301ca 0x39404a88c90346)) (q (w 0x1a7c0a887048047 0x273c01240298fc2 0xb0c03387da807b 0x2fc0d1803c807f) (w 0x25402f88c90032 0x37c01f403d81ca 0x39404a88c91436 0x17c01e88690b06))) (q (q (w 0x6840d6403d8046 0x39404a85b306ce 0xc1c2d48bf2807f 0x9401f84df00d2) (w 0x68c06980bf0566 0x39404a88c90046 0xa402f8019007a 0x160a00cc0e5012a)) (q (w 0x1f42c1402381da 0x1c43378582807b 0x2ac454b89b4807f 0x53c34b86b91566) (w 0x12c437e828302a2 0x14665e84c4808f 0x160a02fc1bd0985 0x32bc3be40678e56))))) (q (q (q (q (w 0xa943b1880b0e56 0x160c2f086d90dfa 0xb041948c2710a6 0x11c391880a80d3) (w 0x202204ac7c900d7 0x25405ac431051e 0x1b6205fc0690f6e 0x10c408488091786)) (q (w 0x33c68a81db08c2 0xf4c37e82a50ec6 0x1edc3e48cbd017e 0x34542fd40d380d2) (w 0x2fc1e980d30efa 0x1bf403487b70f92 0xb740d48202817f 0x34e151862d0c8e))) (q (q (w 0x9a406bc26d077d 0x65c216842f01a6 0x25c40658519057e 0x11c3f38725048a) (w 0x148c3be880b01c2 0x1bf41528763019e 0x1df2069c0690f6e 0x1bf4152876305ea)) (q (w 0xaba072c0690f6e 0xa1418f84190682 0x6243fd40f78912 0x188207cc2a50ec6) (w 0x43448582dd05b6 0x32c0cb80f701f2 0x91440580d301ca 0x11c3f387250efa)))) (q (q (q (w 0x1d8c03487b7019e 0x2aa069c6fd054a 0xb9c08e880907fe 0x1edc15280471786) (w 0x39605f80d300d2 0xa8c13582690255 0x33c50080cb032e 0x2ec499812a81ef)) (q (w 0x192407b82470482 0xa943b180e10c52 0x201207bc809056e 0x3e61d183a51a42) (w 0xadc07c80f7063d 0x123440483db085a 0x39436c8655176a 0x1bf43db80470fce))) (q (q (w 0x4ba072c0691016 0x283c310869700c2 0xb6417189b5032a 0x90445082d30176) (w 0x1d8c3f38725047a 0x1b6431480e1054a 0x35a030c8091786 0x32c0cb82a305c2)) (q (w 0x3e412880cf1402 0x1b6408280610716 0x10c421788091786 0x11c3f38725085a) (w 0x1bf407082a50ec6 0x34c40585230f6e 0x1924072810300d2 0x18415b880880c3)))))) (q (q (q (q (q (w 0x1edc02382bf0862 0x166c404406180d2 0x202c3db8295056e 0x11c15f40bb80d2) (w 0xc7c07c838a81af 0x1f9c03080bb01ae 0x18603487b7008e 0x123436c82e70155)) (q (w 0x394081806108f6 0x18615280d31016 0x26d40eb82271239 0xb540a181e700a6) (w 0x331c173811d049e 0x2ae2f0885280a7 0x13140558c270b05 0x123436c80530b46))) (q (q (w 0x202c23d8061017e 0x2ae2d184c480a7 0x18405a805301ad 0x243a029c0690f6e) (w 0x10ec40484b10b66 0x1a5a030c0530d72 0x8b41158805113e 0x13a41814069808e)) (q (w 0x229a05ac8d90842 0x7640f281e915fe 0x214c45480b515d2 0x1e7414780690652) (w 0x2d60038061054a 0x1fec42f80551009 0x14c35c829f00d2 0x2d440482a50ec6)))) (q (q (q (w 0x75202ac04700c2 0x18658f80970e2a 0x2bf202ac0550129 0x14c48786b90876) (w 0x114a02ac4b100aa 0x1a602a85831632 0x1a4404843b00d5 0x71a035c0530d72)) (q (w 0xfd41a3837b0bda 0x2fd438582f3057e 0xbec11e815f03c6 0x10ec14f83e9050e) (w 0x7400140958192 0x39c05689d9057e 0x43c001c43b053e 0x11c3f38725012a))) (q (q (w 0x1a440480550b06 0x1d8c37e80c900d6 0x7602986b9054a 0x743be8a7f198d) (w 0x202415287630dfa 0x1b6402986b900d2 0x202a00ec06b0f92 0x10ec15f801d091a)) (q (w 0x14c35c80691012 0x23642c1401d808e 0x1560e1858280a7 0x160a034c16f0fc1) (w 0x944334406b96ca 0x25e14d87de812b 0x19b42b284f10a19 0xf3423f825104fe))))) (q (q (q (q (w 0xd0420b82bf0e46 0x1d6437489f507d2 0x2d614f82a10eba 0x27d43b084f105e5) (w 0x7a05dc0b50dd2 0x13dc140401f8936 0x1bec069c291017f 0x3a405d80b5003e)) (q (w 0x2d61e985ea803f 0xdda05dc22501e5 0x2e3c2c140d7854a 0x3de41687c081cb) (w 0x5c18b818b0a71 0x20042ab846e81f3 0x131207ec431107e 0x894099410582f2))) (q (q (w 0x9600a80248213 0x1c0a086c1e502c5 0x3c43c14111976a 0x1f5c0ae87da81e3) (w 0x1cf405d82a68237 0x1364002866a8177 0x4be1068582800b 0x612099c49b0fe5)) (q (w 0x24c143413d8862 0x2041864141848a 0x51619b858e8287 0x32220aec5930179) (w 0x11ec0ae415f8b26 0x134162415d8862 0x5e6429832882df 0x2a920c4c2a70989)))) (q (q (q (w 0x57428c418b80e2 0xb20c9c75b02bb 0x2414138402d819e 0x113a0cac3b9076a) (w 0x69616081a382ba 0x17041a780810ce5 0x6a600387a7131e 0x6b62318b1506bd)) (q (w 0x6f626683c50971 0x22520e1c5d30b05 0xaf406541c5803a 0x5ec33e406580ca) (w 0xdec128863482f7 0xafc1e783410042 0x105c0998419055e 0x105c3a682be8267))) (q (q (w 0xd940cb8132838f 0x4ce12280cf149e 0x65e5d585e10da5 0x1f420eac4b106d5) (w 0x75e3e786b1161a 0x76616281fb0195 0x1b4409d83dd0d61 0x33c12287d11666)) (q (w 0x1f3c3e081db8f16 0xde41f9809483cb 0x17ec1a184e1066e 0x33ac2ef858f08ca) (w 0x25612281e507a6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,581898015011939406141994360946),(1,20106601917384209350618678038861365258),(2,34458297014635613919461382),(3,1794187),(4,131951261270128),(5,98967590600839),(7,4766908503915195264610581161967647),(8,98967590600843),(10,98967590600851),(12,1761313),(14,15704342625),(15,2431072538588313603704876128704776119525777430),(17,11677941863),(18,8264952087524081270817),(19,91818415824993),(20,123154967003169),(21,837753100084658209),(22,62675854024727),(23,8892398124745010569386),(28,72846451646454874437771458),(30,9731956782),(31,783704957156515888),(32,12214255649),(33,123707273224246),(34,64080743203950997387051153),(35,128649974784033),(36,14429413491),(37,36224627250559012613631352162518016017),(39,1058466873409618054),(40,15705260142),(41,106665178669102),(42,102815948431406),(43,132506923409594),(45,123709756735682),(46,1116995523670524024),(47,20771459326486016222956539699920207901),(48,5030634339535307412498162122096815),(49,5239312214481717952534),(50,304566497301206474445795016718),(51,132506856153134),(52,123152685072475),(53,842268248410013742),(60,1085485171900760262),(63,4612235508163421773850),(66,1053948977983152251),(68,123709488119965),(69,8080583716078418067488),(70,136904298741917),(71,102814874550386),(72,164713282907300581937537245383196120678425),(73,1013393482733314071),(74,337596331923194824608041456471604982112287),(75,1117015863091724321),(76,914299450343251994),(79,16107126831),(80,9150670542431558426776),(81,10182981059647096684565),(82,75263934283225017839476758),(83,68008977255345157205909527),(84,66498963705999737037619338),(85,15704997998),(86,30790016876566),(87,53199192972971862447808538),(88,16108044410),(89,842266599142613106),(90,37783175050993312379396127),(92,123709487775768),(93,6863008546771012804666),(94,129207382008016),(95,36574101684445491195469849),(96,810744701695271065),(97,123709555368089),(98,63173790476715710720688274),(101,30239925518358),(102,596758736424455115553405272269),(104,1117015867252506713),(105,4464612022027037368345),(106,8153978844570387439647),(107,15772016813),(108,15704957051),(109,15704416303),(110,98968060395688),(111,1008908580777058337),(113,4243161012352741482521),(114,1058470170803527726),(116,14362787926),(117,116561924391106),(118,8188125231),(119,1058466323519602882),(120,74961665939354409705373754),(121,1058445979802788013),(122,7158142941151282643090),(123,8265123232001669980187),(124,1058470170333364358),(125,68727597850734),(126,5030631860632212789452848977600571),(127,123709756555417),(128,68010158000122907034435726),(130,128657893834848),(132,1085470326748733613),(133,842259452384034939),(134,6973680004563905896616),(136,74958012939022430978162717),(141,131956428718176),(145,770172164820566063),(146,8043591158639566749851),(147,131953878581306),(150,8892267492317867663502),(151,96768432914478),(152,12550799517),(153,337579217707056330461010380548040634400799),(154,977399330331181209),(155,547234787217611050929297162374),(156,8634058103033588433031),(157,123708078530713),(158,4464548965035184218141),(159,1080943082923106337),(160,68007685681467695280087071),(161,1080960127635415152),(162,106994436559420905201745970),(163,1117024659453141020),(169,85772108693537),(170,14362001441),(171,85771571437601),(172,123709756563642),(173,10847144907794660253702),(174,8670956069488847151136),(175,8670956077185428553760),(177,810744701695393960),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,4501343356396132057099),(184,123709487784081),(186,129207314866330),(187,103366241181872),(188,16108044403),(189,788216256116490256),(190,107214464712872),(193,1017916331867988083),(194,436899197539835933),(196,128655343697978),(197,129207313686543),(198,309521886154502435021900972058),(200,128653062004760),(201,581899526390520774379629363232),(202,1117025214444347534),(203,614091105531109925496942157852),(205,11677851678),(207,123709286916290),(208,79172287078433),(209,8670956120617748537376),(210,8670956069489988083744),(211,136354072584312),(212,74962071772206188318359666),(213,8264952087524081369121),(214,581883202423697859108082778138),(217,128651250065510),(218,68009051010799009404280848),(219,67706487500990677305663521),(220,8188182583),(221,11677851751),(222,1013430327178707089),(223,170161456459309677803928302797018867384337),(224,102816485163122),(225,128657893621806),(226,1053965470590263402),(227,71032472013161297002889238),(228,102815948316811),(229,132506252230801),(233,8080633286467691716755),(234,981870487184015392),(235,74961444281133517985497143),(236,302090919454090619203161899030),(237,4564081939253003471039272468275231),(238,123709890887822),(239,12483149854),(240,4612235524110098989148),(241,15704932475),(242,5030577358322902185093314522832927),(247,103915124400275),(248,16174620825),(249,1080987066341130273),(254,4564077006535383627082362455720073),(255,8670983142221620510914),(256,16107552890),(267,132503701790865),(268,8053899350),(269,16175079619),(271,75263934292251464387018867),(273,1058442131310518414),(283,136905372278929),(285,85768752341017),(287,119309226369078),(293,1058466323385147527),(295,102816485367922),(297,1116976276981882910),(298,136353804632179),(299,102816350888050),(300,131957100593267),(301,1499250),(302,819754100241612915),(303,1085491219214647472),(305,1058470171944370350),(306,1013429226861772953),(307,4464630012234143359001),(311,134704470073458),(314,12349448337),(315,1099002567986659442),(316,68727664943207),(317,7158178972145177116786),(318,15235440754),(319,307045703955143722258691358792),(320,544983387358937113),(324,67078330368097),(325,20771662175346898966231294447360548936),(326,837755299107913761),(327,2039922),(328,544983388365709337),(329,11745468573),(331,15235178610),(338,183),(340,128653330341916),(341,120409073885298),(352,1761394),(354,549471593488007194),(355,9150148073741452017694),(359,508933149326360590),(372,128657491091546),(373,8855446040868395868207),(377,66527433523256),(380,1058466323385000083),(382,4058495388490882342926),(383,120410819158130),(389,1080993118353580167),(391,14630674542),(392,544992735422504985),(393,131956093378672),(394,12349218862),(396,136899734937630),(398,4169446089802106789905),(401,132506252402882),(402,1085497266998477000),(404,15704416366),(405,71032730740474979629285402),(407,117661704454219),(410,16711639221),(413,128655075270710),(418,15704932462),(422,986399382088925326),(423,120410684416114),(426,508960090381090833),(427,14161436786),(428,563017031416119388),(431,563017030879117372),(435,1117015862554853409),(438,8670983144970533838963),(442,465521975853646970280265039886),(446,68727664918625),(447,13758939278),(448,70730314890238766813348034),(449,596757829398017483857330716848),(451,563016481257562203),(452,132506252230832),(453,53332488618016),(455,8855495607955443761286),(459,74961665777190732219211823),(467,3800421123141765816351),(472,129758143275051),(475,58639839069350577887559794),(480,1013426478418247825),(481,1085496168627806416),(482,123709555286161),(490,128657893843040),(492,1080965626938466416),(496,123709823664281),(498,1859699),(499,123155772538913),(500,436897547735531551),(501,4612231017210057252889),(503,68312389427989571186147442),(504,1121525514932789442),(509,98967926202503),(514,136355885293748),(515,563013181447299101),(516,4464630041924447559718),(518,16107036702),(519,986399381619105906),(521,1013431426891784386),(524,48384350666774),(525,132505379938498),(526,8670983144970735247554),(527,8154010382962187231258),(529,70727473654746719302983728),(530,1013430326373400729),(531,1013416579323601041),(538,8043622688235273388188),(539,98967590625448),(540,6899902032168378056819),(542,131955757768815),(543,11677941867),(551,1753174),(552,837732206746263575),(553,15704473647),(555,102816552444043),(557,114362498277521),(558,542278794823679445675146977338),(559,810744151738220686),(560,549489738181656602),(562,4501415426636164587551),(563,131956025974874),(564,96768768680071),(567,7382720571),(581,101716369547399),(583,8855446061764352016480),(594,128658498601161),(595,66196436950032774905651232),(596,4612122917624390877215),(597,981886983817388059),(598,9150593986729276547159),(601,111062486999175),(602,1013430327245988043),(603,6936818041063652671602),(604,1013431426891710658),(607,65892213116164768994787388),(608,12483256435),(610,999534),(617,828725557314641946),(619,4464571486332124848160),(622,74962256235126279530823727),(626,851280397144834163),(627,119861129666661),(628,1121498023853416620),(629,1085491218274820249),(630,1013428127618662594),(633,12027750053606685204486),(634,4464575984431777832985),(642,129206978994315),(643,1022377595532795942),(645,981888633891168346),(650,1085496715833204911),(651,950326047667380249),(652,544988887400505376),(655,8043465016612877893664),(656,14630740083),(657,15704481907),(659,66195846802871445708161179),(662,16175161549),(667,4381532852081048213366829793575056),(673,8080637785666051260531),(678,8892384605702140387536),(679,102816485294194),(680,130307833176236),(681,1080993118353195178),(689,129206374768782),(692,9150593984531058524192),(694,8154420253965228908694),(696,116562259886225),(701,11677851755),(705,1425454),(710,563016481592983602),(712,136355146326136),(713,114905475383328),(714,8080493645739030790198),(721,15704998011),(724,103365569912985),(725,1058466323318309064),(726,995410428828803126),(731,75264524615084520771223746),(732,9187564032779477336240),(734,1085466478256726191),(736,1058466321975689358),(737,129205167054990),(738,12617932971),(739,1121528813467697346),(741,1013424279059447961),(743,123709555228829),(744,8892344074404871372994),(751,391858252256043039),(752,132502896484505),(765,414381199000559647),(768,123155504037921),(783,963881384287723662),(787,3318037),(791,98967925784622),(795,3350823),(796,1085496717980950733),(804,3350841),(805,80273610948638),(807,3318087),(809,80273610948710),(814,32040223946946570214768650),(817,986391134678147211),(825,1116972981198831736),(827,1053922586415644795),(831,6641625096038930120737),(848,37783396492999086157078619),(850,810742502202212376),(855,102815679881369),(866,1917155),(867,1008889886260535383),(871,6715051740376267489309),(881,981886981669904411),(891,1080962878159519855),(899,117659959230487),(902,8043618165941666365563),(905,851247403742085146),(907,1121528813467689177),(911,414381198463688735),(915,396364600662482975),(920,98967590600828),(921,4464503909245218185241),(924,119859250684006),(926,131953878491194),(928,1058448728716075162),(930,131956428628064),(931,124806650757288),(935,963853891262005337),(964,100063813460022),(984,648586519216644111),(993,119856968982552),(1037,78622665596944),(1040,16107552879),(1043,1117015860474355808),(1044,1117015863091576921),(1050,981886980193509403),(1051,1080943082252017745),(1053,129207382008018),(1061,8043618185727237677083),(1062,842269347316768798),(1064,1053944579802652841),(1065,16108044399),(1069,85768752554034),(1071,544997684231733304),(1072,9150593984536695742522),(1073,396364600662286361),(1076,11745435801),(1077,16175079640),(1082,16712081577),(1085,14631256187),(1087,80273610948732),(1088,1008886590141939808),(1089,16174768301),(1097,819735405792378934),(1099,9150593984536427307062),(1100,123157785567328),(1107,132503769120943),(1108,1121528814071316649),(1110,4501523518525920698394),(1112,16174653597),(1114,132505983885488),(1115,114362498269323),(1116,117661167575174),(1120,16107724911),(1122,995414277253963912),(1123,119857236893723),(1124,123155772473377),(1125,131957099716638),(1127,981847947531182163),(1128,1080993118353318063),(1133,770182610516664346),(1136,129207784661162),(1143,102265051201563),(1147,131957100232815),(1149,1053965469784858720),(1150,123159933321309),(1156,981884782579671079),(1157,517946946456313882),(1161,123155503693857),(1162,118211459793031),(1164,1022419930287661190),(1165,72846340763301508094984358),(1170,7651115062),(1171,118761685803158),(1172,981884780365078567),(1174,129207314727054),(1175,9150670556726954655944),(1176,136355548954735),(1179,7158178969948368552070),(1181,8043429002110180794399),(1183,130307833036972),(1184,1085496168627437740),(1186,102816753819802),(1191,8633918497494601515146),(1193,562999986703556637),(1194,136352059785368),(1195,8265127745504016564378),(1199,114362699333767),(1201,123159932805150),(1211,990912328974688403),(1213,96218677321870),(1216,132504641192071),(1219,252231818252902425),(1220,14698438810),(1222,132506252443864),(1223,129207314825370),(1224,123159933050976),(1225,9150670556724806910120),(1226,4612194978517701885969),(1232,1062978719843836079),(1249,132506252296390),(1250,1482928),(1251,1013429777423040668),(1252,1117016417008984216),(1256,123709689503900),(1258,132506923581645),(1261,129207314809030),(1262,102816485294234),(1265,544965794837291033),(1266,5030592243527460782357832106688544),(1269,132506990739625),(1276,12483256422),(1278,436896997308817433),(1281,120410886242509),(1282,544999333096521784),(1283,120409073991837),(1287,12349415569),(1291,129206979264717),(1292,1080993118353580236),(1293,12550865053),(1294,1080983769819603056),(1295,131953610055734),(1297,128655075172406),(1300,819751350858530950),(1302,130307229155533),(1303,14630740070),(1305,896312544523829383),(1306,14630739998),(1310,16174776489),(1311,1441849),(1313,16174940329),(1319,252231819058208790),(1323,986403780672577675),(1326,101716369547318),(1330,15101239504),(1331,1058469622188777682),(1332,102816283861146),(1336,15101296785),(1339,136901815607472),(1344,16175079644),(1346,463901001544753174),(1350,1597582),(1352,1080993118353596618),(1355,11342651537),(1360,963870382660976690),(1363,12617949337),(1364,136351925100664),(1365,1117025214511046829),(1366,1053922586415644783),(1368,12147990681),(1378,1121528812326477993),(1384,16174743697),(1387,16711549081),(1388,391843957598109727),(1389,819708464468508697),(1393,9150670556727625777350),(1395,132506721845329),(1396,819751900950118568),(1402,119311374614730),(1405,103366643761299),(1417,131957301944492),(1421,103365435662481),(1423,1049438780548047018),(1425,123157450194977),(1426,1008906378531954727),(1430,8633886971747521364091),(1433,562982392370028573),(1434,128107467563142),(1437,129207784546474),(1439,517963990832963606),(1441,16711598166),(1448,1085495067505189033),(1450,16107143279),(1459,119857237205085),(1460,13087752315),(1464,129207314808974),(1465,117655999504470),(1466,15704383518),(1467,4612231017210057261081),(1468,16711630971),(1470,53199082445646305766228104),(1474,12483256350),(1475,119859250684024),(1476,1008902535140999201),(1481,121510666248348),(1484,103915124400158),(1494,1117015867252736089),(1496,129207314210897),(1500,995407124186488863),(1505,136901748301977),(1522,4612231017210325729309),(1527,130305752514731),(1530,549472143847800858),(1541,96217066496030),(1542,129207314751630),(1545,98967926202470),(1551,8892389113699277291697),(1555,15704383535),(1558,4058499894839288782865),(1567,1008905284121591904),(1571,5608057922228349820951),(1574,98967590600806),(1576,4464630029828476887065),(1577,1116992771199459367),(1585,7932973744041330139274),(1591,12617900177),(1598,914281307998478367),(1604,129207314808967),(1605,1085496717913841799),(1612,15101264017),(1617,132506722246832),(1619,16175136913),(1620,123709756719309),(1627,8671019173767552827526),(1630,15705260155),(1635,120409074057373),(1640,8006404891980710993951),(1642,129207314808903),(1643,128652525133840),(1644,96218677297287),(1649,842269349196734606),(1651,1085496717980688557),(1652,981886983012835344),(1653,4243161012903638130719),(1659,1468229559589068806),(1662,9150548933144977547322),(1668,131957099815024),(1669,995412625906122888),(1672,131956026073200),(1673,1080962878159519856),(1684,810742502201974899),(1686,15704481822),(1688,119856432111632),(1691,4612235490020338933786),(1692,12550774929),(1693,981886985562972214),(1695,54408192786748712834834463),(1698,1116978477548707933),(1701,981868291314892833),(1702,16711491729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c3ac80b50ed5 0x79e077805a816b 0x920f4c01906da 0x89c11582211646) (w 0x8ac0b141ed8612 0xa4c5588869004a 0x29c41dd81dc804b 0x21a40be41f780fa)) (q (w 0x5f6149813b1562 0x10400c8cd102a9 0x80c06a84cc8407 0x356152801902aa) (w 0x524355813b0d95 0x5263b78689029a 0x12ac089878b0119 0xa9405780408407))) (q (q (w 0x15ec02388fa840f 0x2ccc09d86d0808f 0x8e459f87d11a96 0x33c43583890856) (w 0x104122801902aa 0x8b4057420d854a 0x1dbc0e581488443 0x7162f381c48397)) (q (w 0x1a92112c42b1931 0xa4c17681b5029a 0x7600e87d88483 0x28a2123c1c50161) (w 0x3132124c39f1466 0x946558829310d2 0x7cc35d829307b1 0x3c22741f383da)))) (q (q (q (w 0xf2c329847b05f2 0xdbc4c7808108ea 0x23bc41a80070b82 0xa943cc87d70ec2) (w 0x1702134c103048e 0x230423383130286 0x44c13484c50aae 0xcaa0a1c2470206)) (q (w 0x9a61b783e5048a 0x9a414781a51261 0xe2a134c2a5143e 0x120c057822b106e) (w 0x1adc3a282510dae 0x16cc49882670aae 0x134a135c2a5143e 0x99c13586bb07b2))) (q (q (w 0x119c06b85b31262 0x1972133c2a5143e 0x17ec270837902de 0x10b4217858f08ca) (w 0x99c2278ceb07a6 0xa9450f851b048a 0x50c3a2826908ce 0x20da0b7c4c5048e)) (q (w 0xd0403e827f09e2 0x18c23f847d0902 0x33c28c872707d2 0x24c4160844f01fa) (w 0x9a4233816f051e 0x50c2628745143e 0x2aa207ec247054a 0x113c0a1cb7902ba))))) (q (q (q (q (w 0x116c674416f8582 0xfa419983a10756 0xb0422784ad0e4e 0x22645bc816f143a) (w 0xb040d1876882df 0x5bc3ad87590347 0x3f42f18b790bd2 0x1207ec247054a)) (q (w 0x3f4100400582c2 0x5842f1802c82c3 0x5be2f182c0805b 0x314c27f818b00c9) (w 0x98c0ae84d51002 0x20842c1816f089e 0x90c002416f96f2 0x32c27d807700ea))) (q (q (w 0x2c94413800580ca 0x1d62f187d70fb6 0x2e1c49485030009 0x1d40b78739143a) (w 0x91c28d82a5005a 0x178c07e88210b06 0x160b085e916f2 0x143ad81a31a75)) (q (w 0xa940b085e316f2 0x6e40204005848e 0x83a016c005054a 0x1f41b7892d0c3e) (w 0xb40d0822b00eb 0x8040028019048e 0x8ac10340778236 0x46e128891281fb)))) (q (q (q (w 0x2df408d855703e5 0x3f41478931004e 0x1f408980f3041e 0x2084233822b087a) (w 0x91c0a7802d0342 0x1dc15280050032 0x9c3a281b8804f 0x9e15280050082)) (q (w 0x1f42016c17b1191 0x53c016822b00ea 0xb644c801902a2 0x1d600280df004d) (w 0x24b407580011171 0x21ec000ca8d181a 0x61c03280710ac6 0x554067807513f2))) (q (q (w 0x17fc15280410032 0x17a42ee802d0b06 0x91c00280270bc6 0x1f8c0018218800b) (w 0x1adc08780c90e42 0xe08382a90bc2 0x20445381ef1559 0x4cc03182951152)) (q (w 0x91411681f5149e 0x1b1c2f086b70192 0xba42f080070006 0x44c262855b0552) (w 0x2bc002801d020e 0x1312001c005045a 0xe15280031446 0xa3c0308ae70ad1)))))) (q (q (q (q (q (w 0xa94262855b0582 0xc002822d003a 0xef403e812c8007 0x74001843e804f) (w 0x11d41fe85b88007 0x5d41b7898f04aa 0xa9431c8989005b 0xf940818005045a)) (q (w 0x10cc2c98ac480c3 0x16cc453844f0a16 0x178435881d709d2 0x44c06b822d0956) (w 0x186001800500c2 0x6a203ac0bf13f9 0x1d4358407782ba 0x12ac41a87cf0bc2))) (q (q (w 0xa3c160844f00ee 0x40c08984c500c2 0x12030c0050006 0x2c7a03ac0610442) (w 0xe9402f40af97de 0x10bc1c5807f0dbe 0x11ec08b8817085a 0x1a740278673038e)) (q (w 0x141403b815d0966 0x1584152802706de 0x113c147822d0a36 0x2bc03c405f8582) (w 0xe84199857d0afe 0x2eb428f841900ef 0x12c36f407f889e 0x146406884ad0d3a)))) (q (q (q (w 0x1fc2f08b6703aa 0x33c02f802703ea 0x1d414782c1089e 0x14116800300c2) (w 0x236c58f405f854a 0x40c1b7808a80c3 0x1b242f086a915b6 0xc152884b020e)) (q (w 0x1daa03ac05f000a 0x16540d886c91a6e 0xa940ba824b11c2 0xa2c2c382c480ff) (w 0xe941e8865d009a 0x12a42fd871f0752 0x9c343876b0902 0x146c2b0807f0eb2))) (q (q (w 0x1d740018005045a 0xa941f2807500be 0x6c438988a680ff 0x2d412a88e109d2) (w 0x8b41f2807f089e 0x17c00180d7000a 0x1b2203ac075054a 0xa9438385e10d9e)) (q (w 0x106403b83e880ff 0xb04492889700fe 0x8b402f8075051e 0x20d202fc005054a) (w 0x13142c1855f04c6 0x313203bc3e500eb 0x216c55881f11162 0x914262855f0d6e))))) (q (q (q (q (w 0x17c00285830192 0x1fc0ec84c480ff 0x160c001824500ee 0x11ec007407780be) (w 0xdbc4c784750796 0x1fe03b82c0801f 0x22e0ae828f1001 0x1f1c14784d71001)) (q (w 0x157c03f844f0116 0x160c0018077098a 0x3b43b0400380be 0x17c001858300ef) (w 0x8b40164003854a 0xf9431c82a50f1e 0xf9408180f700ea 0xb60028003020a))) (q (q (w 0xc15282210eb5 0x1f5c011802d000a 0xc082402d8006 0x113c28b898e80bf) (w 0xa3c16086b30fbe 0x1b4c02f80230bc2 0x14081810701ee 0x1d601680030fae)) (q (w 0x263c08b81bf0da5 0x2204027834f08f6 0x15841b784b30fc2 0x1fe160850503ea) (w 0x65c35980bf0e4d 0x1d6c3ef81290bc2 0x12c3f0408b854a 0x1fc3e0808b0da6)))) (q (q (q (w 0xb04013844f0d22 0x7d411684c5051e 0x1d400187d7054a 0x8c016805f000a) (w 0x2ba2001c0030fae 0xc1c4e28851021a 0xb6152822d03da 0x1401680470989)) (q (w 0x9c5c4402d8006 0x8b406b89c502c6 0xd442d54027854a 0xef4653883513b6) (w 0x6426281a10abe 0xc01680270b06 0xec45c4047800a 0x329c1ce809b06a2))) (q (q (w 0x244c34a8239077a 0x2643e3404b8032 0x200c59a89db00f2 0xef4653804b00f6) (w 0x11c26281a10abe 0x54401680270b06 0xb60018019000a 0x1f5c08280270045)) (q (w 0xe0028003005a 0xb04227814310f5 0x8e00181c50bc6 0xa016c18700c9) (w 0x30436040479132 0x2aac18389c505e2 0x7142ee8b79045a 0x8c0a780050006))))))) (q (q (q (q (q (q (w 0xb44fc404b808e 0x178c2ff800100e2 0x12c2c1805710f6 0x640aa8041019e) (w 0xc0e280470046 0x624001c2a5000a 0x8e0018126800b 0x1aaa016c00308a1)) (q (w 0x1dcc078801f0bc2 0x1e0c227886102ba 0x157c2c1828f0582 0x1dec011802d098a) (w 0x140018775054a 0x2b414a8ad0803f 0x9c016c583030e 0x54406786890046))) (q (q (w 0x1dec00f801902aa 0xc3ba82a50ea2 0x13a43c1401f800a 0xd6416c859f114e) (w 0x1e1422e802786be 0xdbc29984b30a76 0x14ec0134047845a 0x12041c583a10afa)) (q (w 0x1dd402387730f0a 0x8b4002801f07ca 0x157c2c180bb0046 0xa94001877b098a) (w 0x7e51f80ac800b 0x94067802d0d11 0x5540a8828d0056 0x1dec01180050032)))) (q (q (q (w 0xc3ba82a50ea2 0x13040d2887a800b 0x145bc87830eea 0x142d180238006) (w 0xb62838262804f 0x1dd414680250055 0xb443d40478006 0x11c2c18187005b)) (q (w 0x1dec3bf85030bfe 0xa943a88b790f06 0x168c0028003004e 0x14040164027800a) (w 0x160c0c385ff194e 0x9434482a50ea2 0x8c0a8828d0056 0xc00287750ef6))) (q (q (w 0xe00285a3004e 0x2744002c33d026d 0x16c4e380c30852 0x4ec1f08171088e) (w 0x31c0678093089e 0xa943a8876f0006 0x218c0cf8cd48047 0x9f43558cfd14ce)) (q (w 0x2de46548a19084a 0x131426082c1089e 0x21ec001876f0e7a 0x2862012c73d098a) (w 0x9e1b78533145a 0x9c10f841d04a9 0xc152836f02b2 0x14214402787ca))))) (q (q (q (q (w 0x30c49383b3033e 0x7dc22384d1099a 0xc0678093089e 0x287c2624005818e) (w 0x242c16c8aa68057 0x5f425584c50dee 0x24c2016c00310d2 0x222023c4c513c6)) (q (w 0xc08984ab0f16 0x2e42d980468097 0x9c01682450006 0x1aea02dc02501ae) (w 0x79423780470aae 0x91400184b1012a 0xfcc1a1865c808f 0xb142738379009a))) (q (q (w 0xf4c23285fb0bbe 0x80c262846719d6 0xb402d844f008e 0x9428d8003048a) (w 0xa94015802701ae 0x32a40f340278402 0x9c1608159005b 0x15b40ff40478006)) (q (w 0x10c52e83e113a2 0x31c00287070eaa 0x1606b8003054a 0xb6438f83b117e9) (w 0xf84553847b1626 0x131446084670dee 0x94434817d0956 0x10e001804701ae)))) (q (q (q (w 0x1362ab80d30d75 0x13cc0ad86370cb5 0xbcc010834b0332 0xa0414f829101ce) (w 0x24c402686b70e9e 0x10c015844f098a 0xb041478047000a 0x80401382a503ea)) (q (w 0x86160802c800b 0x140ac80250bc6 0x16002887b0006 0xd44041822d1945) (w 0x124c25c80ef078a 0x322c5b889db017a 0x564012c3b9000e 0x1e0a013c0050006))) (q (q (w 0xc942d9853b03c2 0x22423d87851726 0xc10d83b90ba2 0x1e0c1f586e28057) (w 0xc10d84ab011a 0x2632021c2a50ea2 0x11843c1847b014a 0x113c1e9804318a2)) (q (w 0x27542e586ab0056 0xc10d83b9054a 0x1dcc01183e5000a 0x1846514023804e) (w 0x160c3b5822d05be 0x1d8436484c50abe 0x1c1c049804b0112 0x172c01182a5004e)))))) (q (q (q (q (q (w 0xc002821b0772 0x1f3c0ed844e8057 0x44c42582030096 0x160a021c003054a) (w 0xb6414a81fb114e 0x242c0a082c50196 0x101c3b54047848a 0x86c15280890d92)) (q (w 0x113c20f898c8097 0x11c3ac804b047e 0xee42e5802b098a 0x10c15280030436) (w 0x275400280270046 0x772011c00507ca 0x133c0508213007e 0xee4152808d04be))) (q (q (w 0x1404188402b8436 0xa3c651878319fa 0x157c2c1822d0582 0x1dec3a886ab098a) (w 0x2bd201fc003054a 0x21ac26787c71772 0xe22021c3b90056 0x11e001821b045a)) (q (w 0x11ec5c9832f0e3d 0x160c2af87c71502 0x13141608043008e 0x8c02b85cb007e) (w 0x9c001821b0772 0x11c0dd4043800a 0x10c3b0875908de 0x8c02b85cb007e)))) (q (q (q (w 0xc15283b90436 0x3e2011c027000a 0x9e18d800d0026 0x14001802510f5) (w 0x160118b690046 0x1dcc0a48225167d 0x119a011c01902aa 0x7a401184c501aa)) (q (w 0x640aa80cf0006 0x8e15280050082 0xc0f4820d0395 0x2312011c023000a) (w 0x1bdc156856d03fa 0x271c0a9840b10d2 0xfe41085cf099a 0x28fc35d885f0d6d))) (q (q (w 0x9040da8227029a 0x132463e8af48087 0x1b402180a908f6 0x7dc00c813b1392) (w 0x7fa021c42b0006 0x10c0a989d1089a 0x7dc1478931007e 0x2084233843d01ae)) (q (w 0xb40118127098a 0x8e00180050032 0x11ec1b1871f1a95 0x133c57a85cb0472) (w 0x15c43583890396 0xc01680230772 0x2302011c0050032 0x8c262803f8436))))) (q (q (q (q (w 0x6401640238006 0x8c43d8003000a 0x5c0ac870c800b 0x8c002800d0026) (w 0x168c05840038006 0xc05540058006 0xc0238583184e 0x67422f4003800a)) (q (w 0x83c1118315138a 0x160fa807d0456 0x1a0437f89950e09 0xc5c240238de6) (w 0x10e001840c805b 0xbc432582f904a9 0x271418384b309d2 0x98c06b822d0612))) (q (q (w 0x1c00182a507ca 0x106a023c04306de 0xbc4521834f03a6 0x271418381631816) (w 0xb0406b822d0002 0x10c023819b00ae 0x13145ba800306de 0x8a000c003005a)) (q (w 0x1bfc2ac8583000a 0x13a416c82c68047 0x35c1168309060e 0x1c1437d855f0b06) (w 0x1c0a011c0030046 0xa3c22780478a32 0x13144b180230582 0xc37a8001005a)))) (q (q (q (w 0x120c0c687048047 0xb645cc88c70d86 0x8b4184830710a2 0x8c00e88cb0af6) (w 0x1bd4375802d098a 0x600180010de6 0x1bba011c0030dd1 0x1c0a000c0010006)) (q (w 0xc0ef402d81f6 0x20ec17f841a8097 0x2dd4262404d817a 0x16e115858280af) (w 0x285c132802b0941 0xc8c4358a65099e 0xf0a012c0250772 0x1c5c2db84cb0a1e))) (q (q (w 0x73c2c1402b8772 0x186040858280bf 0x20a032c18f0b05 0x82c2c1406d83ea) (w 0x1e6114858280eb 0x160a03ec22d0b05 0x7342c1407f8422 0x20e0fa88208103)) (q (w 0x160a044c2270b05 0x8142c1408b8412 0x2560fa88f68127 0x160a04cc97b0b05) (w 0x246c2c1409b87f6 0x29660985828143 0x160a054c5270b05 0x338c2c140ab99b2)))))))) (q (q (q (q (q (q (q (w 0x2be1db8582815b 0x160a05ac4b70b05 0x7d44a740b998de 0x2f658f85828177) (w 0x160a05fc45f0b05 0x14542c140c18e82 0x31e4d085828187 0x22da064c6630b05)) (q (w 0x2cb42c140d183ea 0x356234858281a7 0x160a06fc84d0b05 0x16f42c140e781ea) (w 0x3c622b858281df 0x160a079c8d10b05 0xbc2c140f58b86 0x17602e8582805f))) (q (q (w 0x160a07bc9370b05 0x60c2c140f98212 0x3f65a8858281f7 0x160a082c1f5091d) (w 0x9242c140d781ae 0x160028582820f 0x682084c01902a9 0x12c37d855f000a)) (q (w 0x600186f50002 0x1bac00081c500ad 0x10c02540018006 0x157403e8388800b) (w 0x12c00080030dfa 0x9437d4043800a 0x1400080030086 0x8c000804b007e)))) (q (q (q (w 0xb043784001854a 0xc2c548804e8007 0x33c5a1400586de 0x961b785428047) (w 0x201fc2ff08e5 0xf9407940438576 0x1840b4404b8002 0xdbc083840f01ca)) (q (w 0x96c000805f01e2 0x41b780e507ca 0x37a02bc179009f 0x108a06fc1570296) (w 0x1fc03a803d0426 0x203fc40902fe 0x37c00040e5940e 0x41e126800081bf))) (q (q (w 0x2086c24f0001 0x744000410f85c6 0x17e02f80008227 0x208bc27b0001) (w 0x47c000411b8242 0x47608e8000823f 0x2090c2cd0001 0x46400041278592)) (q (w 0x4b617380008233 0x208ac1150001 0xb54000413385a2 0x4ee1698000826f) (w 0x20a0c2d70001 0x204000405580aa 0x50e12b80008103 0x20a4c2cb0001))))) (q (q (q (q (w 0x103c000414b9106 0x2ce059800082a3 0x20aacafb0001 0x284000415994ae) (w 0x1ae03580008143 0x20adc9450001 0x2a400041619786 0x2b605680008153)) (q (w 0x20b1cd390001 0x2bc000416f9436 0x5c648c8000815f 0x205ac0b50001) (w 0x10d400040bb8176 0x306060800082f7 0x20bec6af0001 0x30c000418394d2))) (q (q (w 0x31e06380008187 0x2029c0530001 0x324000418992ee 0x62e21c80008193) (w 0x20c6cce70001 0x85c000418f87de 0x6660e08000832f 0x20cdc54f0001)) (q (w 0x3c4000406780ce 0x3ce079800081e3 0x207ac0f50001 0x29c000419d998e) (w 0x2160428000814f 0x20d0c3350001 0x2774000405d80ba 0x6961ba80008347)))) (q (q (q (w 0x207bc0f70001 0x3e4000408f811e 0x4c6098800081f3 0x207dc0fb0001) (w 0x724000410b8216 0x10e02180908353 0x2fa000c2ab0001 0x26603580918132)) (q (w 0x35205fc04f0161 0x2bc0cc80b50136 0x63a04dc11d025a 0x2be07b8117069e) (w 0x66421b808901aa 0x129a040c08100aa 0x48416080e906ae 0x2fc1ea81e30b22))) (q (q (w 0x15c1478057009e 0x6442198062816b 0xb0407480c5019e 0x1ac05683c9023a) (w 0xc4048837f073a 0x19dc0738061006a 0xcec1ea8d2d03c6 0x1c05f808501b2)) (q (w 0xc605a8057009e 0x2040ab81490171 0xc402b86c50136 0xd602781c3009e) (w 0x14c048803d02ad 0x2fc1ea819b0136 0xc402b804f006a 0xd609480de8063)))))) (q (q (q (q (q (w 0x19c018c2a50061 0x1e406a405780be 0x260450180ea80c7 0x9da035c0610836) (w 0x1ac00582ff04de 0x3f2031c2c100c6 0x24423c80bd0722 0x50405b80ef002a)) (q (w 0x5607c818b0346 0x15c00a807d0151 0x18c556406b8062 0x3240f1811f098a) (w 0x1e636280f90282 0x5b402c835702b1 0x37403a812f00ca 0x1e4086814301de))) (q (q (w 0x3e402b804f00d6 0x200a018c2a50062 0x96202bc7c70d42 0x1661f280f30062) (w 0x2c202bc07f00ad 0x32f4058406581e6 0x262035c03100be 0x68c0a0816700c2)) (q (w 0x3c403580798166 0x214c1a2406b80b2 0x1ac02f807f8242 0x26602581788103) (w 0x2d9c26283551035 0x1841c781710012 0x66c06b80910aa6 0x3c404080990062)))) (q (q (q (w 0x18409c400980d6 0x4cc0aa811701ce 0x2600480b08123 0x5c46988b6706a9) (w 0x3d46888061007a 0x1ac0048cbd01e6 0x15c09f40098062 0x74096830700b6)) (q (w 0xd41f280f3028e 0x5c4464403580ba 0x3cc07a8061007a 0x55c0db83e6807b) (w 0x2440cd8053025a 0x2401a803d0062 0x1ac01880f10102 0x1f043a280688013))) (q (q (w 0x192004c0310012 0xa3a018c52107ca 0x30c004c00900b2 0x3e405e8940806b) (w 0xd40338008807b 0x15f40584009854a 0x154419c839d0126 0x240c484130972)) (q (w 0x1541f280fb009e 0x2c201ac0f704aa 0x3ec0278035002a 0x104c239401587ca) (w 0x12d419e839d0202 0x540308255069a 0x257c07540158012 0x124401f4035833e))))) (q (q (q (q (w 0x32a40308034807f 0x1e436282c1015e 0x2401f8007009e 0x2f46514015802a) (w 0x68c07980ef006b 0x15e1f2805f0182 0x5429080090162 0x16e0878aa680b3)) (q (w 0x15f459a80cd127d 0x18404580930142 0x1641dc819515c6 0x154004801500ae) (w 0x13940bb825c80cb 0xf603e803c80cf 0x2402b806500b2 0x32f402f80b080af))) (q (q (w 0xe0a02cc05f002a 0x244c98ca30a26 0x194049819480cb 0x15402c82c100cb) (w 0x15c00a800900be 0x540788078802b 0x17c0bc401580ae 0x166030891480af)) (q (w 0x263404988b5125d 0x2b8c2a681950672 0x95402c80f7023e 0x17c00480570772) (w 0xe42654057802a 0x3cc017857504aa 0x14e406380a908d6 0x5e2017c3e50012)))) (q (q (q (w 0x15c01780a900fa 0x13b412a402f802a 0x2459d804b0772 0xf412c403987ca) (w 0xbe01780570072 0x121436d82790dad 0x119c5aa81ad025a 0xe616c805f098a)) (q (w 0x42c0cd80890249 0x5fc03a80ab03d6 0x28bc688850309f6 0x5408180390bfe) (w 0x17c02e804f005e 0x4ca01cc0f309aa 0x17c0178039052e 0x1f401a403981e6))) (q (q (w 0x2402f8039006b 0xe403f80148073 0x47c03180f6807b 0xb04032812100aa) (w 0x540048055007a 0xf601c86c5005e 0x22468980d304f1 0x66c029862f014a)) (q (w 0xf401780150152 0xe442980510072 0x56004803d006a 0x2400a804f0055) (w 0xbe018802b8132 0xf0a018c5b30029 0xee42e38381094a 0xbc00480150056))))))) (q (q (q (q (q (q (w 0xfc4268402b8062 0x2400a83b90056 0xa9400a828f005e 0x47c08d86528013) (w 0xae47e8518802b 0x4ca017c11f071d 0x27c004403181ba 0xf94002830e806b)) (q (w 0xca201cc0090106 0xe600480390106 0xf611e80cf1509 0x22025c0050a41) (w 0xb645f2404f88a6 0x8f40c1813b0dae 0x1f1c0f88c47149e 0x14611a8a3f1006))) (q (q (w 0x28fc0f889870d6d 0x2004626823500a2 0x24262855f02ea 0x2403b83e5031a) (w 0xb2028c03904aa 0x14437d87050abe 0x3b437d402d8012 0x24016845280a3)) (q (w 0x1cc411b869e805b 0x156076800880a7 0x15e03982370d29 0x6bc1d08037010d) (w 0x7e415a82350afe 0x8dc34a851102fe 0xde0048057098a 0xb643eb848d06bd)))) (q (q (q (w 0x4ec651853b0dae 0x8f411a89eb0306 0x144401b80230196 0x63402a8803189a) (w 0x1441f28039005a 0x2403b804f0012 0x200414a8b768047 0x7c443a83090d6e)) (q (w 0x52c4018c4d046a 0x8c084803900aa 0xbf40d888e08047 0x1cc029402d830e) (w 0x17fc0248255005a 0xf940c685d70a42 0x8a016c0090a46 0xb440140378f12))) (q (q (w 0x175c01b87050bae 0x14da011c0390046 0x318c09a858d0796 0x200412a89e30d6e) (w 0x4ec11e81370226 0x33dc071402d9006 0x19ac32786490546 0x233c59f81450cd2)) (q (w 0x32c0c080250f8e 0x16cc10c8aa1019e 0x3b437d802d0b7e 0x59c11c801b13aa) (w 0x8f4083827300ce 0x4dc09d815b0226 0x5cc1f28009021e 0xd428d802304c2))))) (q (q (q (q (w 0x960d881a28037 0x1da016c10f14ed 0xb200dc0090036 0x6c22940378472) (w 0x9417e401b8012 0x1702012c5ff0012 0x148c290802500e2 0x6c2eb8803030e)) (q (w 0x175c38280090046 0x6c2eb876b0036 0xdbc60f8c888037 0x2343eb4015802a) (w 0x254c45686d70902 0xb400a87c7119e 0x40c1f2841104aa 0xab44148a04802b))) (q (q (w 0xc8c18287d7052a 0x3a410c85b30b3e 0x6c37d8803002a 0x69200ac055021e) (w 0x95406780370f62 0x2dcc40187050ed6 0x43c00a85d70092 0x14ec25f40158012)) (q (w 0x524096853511c2 0x21d44008a3d05b2 0x63400d8c4d1006 0x2407683e5002a) (w 0x12443a82548037 0x63400a801b1a52 0x2404f801587ca 0x5600a83e50096)))) (q (q (q (w 0x7c40a58ad71325 0x5406d401b8472 0x61402140158012 0x19cc5d8838a8047) (w 0x96003815d1a8a 0xb6003802f0b81 0x6aa00ac2a50029 0x30fa017c8c902c6)) (q (w 0x4c4300822f1a7e 0xde0d0802f02c2 0x674072812d0b89 0x10e02d817a8073) (w 0x2322024cd4d006d 0xdc02482b502de 0x23246a6802e806f 0x584300402f8342))) (q (q (w 0xa3a017c02f0632 0x541604049802a 0x1f0c48482808097 0x6cc401404f834e) (w 0x3c08e802480a3 0x3e00a836f02a2 0xa940748009072e 0x2402780258092)) (q (w 0x12402582a501d2 0x64411e873280a7 0x3a4029859103c6 0x14e02482a50096) (w 0x13c010c0150041 0x14c02580e90012 0xe9a027c2a50092 0x16440c88051053e)))))) (q (q (q (q (q (w 0x2402580e9009e 0x57a027c049054a 0x54437a864b04a6 0x28d4003836f0042) (w 0x12400a804f1a5a 0x8a029c4c5009f 0x20043eb87c7053e 0x157c35b87e30e42)) (q (w 0x12c5d6802500a6 0x2422980490012 0x66c0054023809e 0x1b411a82310a5e) (w 0xe746538ca30af2 0xccc28089c301a2 0x3a4004841905e6 0xee415280150582))) (q (q (w 0x1d3c14f84c50106 0x12400486b71002 0x8c16080a7009e 0x15422982a5002a) (w 0xa011c04f0012 0x1a8c37d870309ea 0x12400a80090046 0x840c980e88007)) (q (w 0xcec2ed87590582 0x1dac0248769002a 0x157c26282a50006 0xa9400480030ec2) (w 0x8601b802e8007 0xa2451a814f0f85 0x240008083072e 0x65c1528109002a)))) (q (q (q (w 0x8404b83e70c02 0x1bc04e40018006 0x1141ae80110cfe 0x1244e483c101d6) (w 0x54c0b181bd0032 0x4600080030072 0x7a011c23b0d6d 0x9dc3a3801f8466)) (q (w 0x4417f803f024e 0x1243838955080a 0x54c0b181bd0032 0x5401c8023030e) (w 0xa9400180410002 0x84c09140018012 0x10400a89c50336 0x4600482a50006))) (q (q (w 0xc01c80230002 0x4400f817a8003 0x54c0118163030e 0x6438380410012) (w 0x6600082a50006 0x53434a8197013d 0x4437d86b7145e 0x400c812d12aa)) (q (w 0x602480030012 0x2644001c0550fad 0x122c507800a8023 0x58c02140198002) (w 0x65c00fc001152e 0x34c41aa8d108047 0x87416740259322 0xa940048d311212))))) (q (q (q (q (w 0xde02d8000805f 0xbfc0198d0b1075 0xec03d8571125a 0xdbc0a881691912) (w 0x1c0008015000a 0xbcc14a8274800b 0x19dc28184310032 0x3424042859101b2)) (q (w 0xdc005401980a2 0xce0008a9702c6 0x3a400380190989 0x1402582a50092) (w 0xd200cc0090106 0x7c002801907aa 0x66406e8182800b 0x6600a81190352))) (q (q (w 0x60c099811502c9 0xcc0968015022e 0x140968b1b0032 0xdf444040058002) (w 0x78c04a811f10fe 0x1b408b802d0176 0x1c00280150012 0x34241d5831c8033)) (q (w 0x241ea8cd71a5a 0x76262801d000a 0x414024815d1a89 0xa9402580e90012) (w 0x32241d0838b000a 0xa9400481050032 0x24041801d000a 0x23f400280248033)))) (q (q (q (w 0x2404184c50032 0x1cc01740198072 0x7651a8d311a22 0xd400c80050012) (w 0x6401c88c88033 0x24ec4c84025800a 0xe1c26e402d946a 0xd9c01282eb0106)) (q (w 0x6402080210052 0x161528009000a 0xef46538033196d 0x5416080010036) (w 0x6e00a804c8033 0xcec0f1803d00a1 0x3a4004847b0036 0x8615280150582))) (q (q (w 0x54444985ad1911 0xa3c1b7800f0036 0xa9400a82c101d2 0xe400c88c9000e) (w 0x14642c84007800a 0x3a41478021000e 0x232415280150582 0x1e00280390032)) (q (w 0x9638281110d85 0xb04074828f000e 0x6446482a5002a 0x28a003c0050072) (w 0x5ac09580cb0c4e 0x85416c810307da 0x255c2518299053a 0x6c56c8c2d034a))))))))) (q (q (q (q (w 0x33c039836f0a5a 0x2c943ef86d30042 0x1d6c34887d707aa 0x1c37a87d30e32) (w 0x407080090bfe 0x5416080e9051e 0xe400c88c9054a 0x27943b54007800a)) (q (w 0x5416082a5051e 0x2400784528037 0x5416080e9051e 0x9401c801b054a) (w 0x5416080e9051e 0xe400c88c9054a 0x1c0018007000a 0xb0401580e88007))) (q (q (w 0xa3c0d38991054a 0x14011802d002a 0x2c08540078006 0x22c40478ab102fa) (w 0x140008015000e 0x1f1c09e86d6800f 0x4400380551002 0xa9414782c101d2)) (q (w 0xc2003c003002a 0x22c455885a902fa 0x11a005c001025a 0x3a41478011000e) (w 0x23f415280150582 0x232400180050016 0x1400180230016 0x1600080ff0007)))) (q (q (w 0xc0008427003d 0x24002801d000a 0x7c40a5817a800f 0x4001805b09d6) (w 0x27c0038001800a 0x34000c0090002 0x1600980008007 0x2003c0170001)) (q (w 0xc33b8001804e 0x2ab42628005000e 0x1c0008003000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h79 h80 h95 h96 h103 h115 h123 h125 h126 h128 h143
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4156 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1154 u151 151),(R u98 Z2152 98),(R u63 Z3239 63)⟩,⟨(R u103 Z345 103),Z1341,Z2332,(R Z3897 u79 79)⟩,⟨(R Z617 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2647,(R Z3978 u79 79)⟩,⟨Z922,(R u98 Z1936 98),(R Z2911 u128 128),Z4062⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1210 96),Z2205,Z3328⟩,⟨(R u1 Z414 1),Z1414,(R Z2380 u126 126),Z3918⟩,⟨Z664,(R u98 Z1731 98),Z2709,(R Z4005 u115 115)⟩,⟨(R u82 Z1000 82),Z2011,Z2977,Z4096⟩⟩,⟨⟨Z184,Z1239,Z2253,Z3559⟩,⟨Z497,(R Z1470 u157 157),(R Z2458 u176 176),(R Z3939 u126 126)⟩,⟨(R Z720 u80 80),(R u34 Z1800 34),Z2762,Z4026⟩,⟨Z1048,Z2052,Z3086,Z4124⟩⟩,⟨⟨Z261,Z1288,(R Z2299 u173 173),Z3697⟩,⟨Z565,Z1520,(R u34 (R u18 Z2551 18) 34),(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2859,(R Z4044 u115 115)⟩,⟨(R u18 Z1094 18),Z2102,(R u63 Z3136 63),(R Z4140 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1167,(R u98 Z2160 98),(R u63 Z3246 63)⟩,⟨Z382,(R (R Z1366 u59 59) u155 155),Z2343,Z3902⟩,⟨Z622,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2656,Z3982⟩,⟨Z937,(R u98 Z1944 98),(R (R Z2933 u59 59) u185 185),Z4082⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R Z2218 u111 111),Z3420⟩,⟨(R u65 Z437 65),(R u96 Z1426 96),(R u63 Z2392 63),Z3923⟩,⟨Z671,(R u98 Z1737 98),(R Z2724 u181 181),Z4010⟩,⟨(R u82 Z1010 82),Z2029,(R Z3012 u126 126),(R Z4101 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1260,Z2258,Z3587⟩,⟨Z518,Z1479,Z2472,Z3944⟩,⟨Z779,(R u34 Z1812 34),Z2776,Z4030⟩,⟨Z1057,Z2063,(R (R Z3096 u59 59) u188 188),Z4128⟩⟩,⟨⟨Z288,(R u18 Z1299 18),Z2309,Z3773⟩,⟨Z593,Z1532,(R u98 (R u82 Z2577 82) 98),(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1880 103),(R Z2880 u184 184),Z4048⟩,⟨(R u82 Z1109 82),Z2114,(R u63 Z3140 63),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4164 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1181 u95 95) u119 119),Z2170,(R u63 Z3267 63)⟩,⟨Z395,(R u123 Z1382 123),Z2356,Z3909⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),Z2691,Z3992⟩,⟨Z960,(R u103 Z1988 103),(R u123 Z2941 123),Z4087⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1223 96),Z2229,Z3495⟩,⟨(R u65 Z447 65),Z1436,Z2435,Z3930⟩,⟨Z702,(R u98 (R Z1745 u66 66) 98),Z2745,(R Z4016 u126 126)⟩,⟨Z1023,(R u103 Z2041 103),(R u127 (R u123 Z3045 123) 127),Z4116⟩⟩,⟨⟨(R u65 Z225 65),Z1271,Z2266,Z3637⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3951⟩,⟨Z786,(R u98 Z1828 98),(R Z2804 u126 126),Z4034⟩,⟨Z1069,Z2070,(R u123 Z3106 123),(R Z4132 u126 126)⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R Z2324 u111 111),Z3817⟩,⟨Z605,(R Z1551 u126 126),Z2600,(R Z3970 u79 79)⟩,⟨(R u82 Z906 82),(R u103 Z1893 103),Z2897,Z4054⟩,⟨(R u82 Z1119 82),(R u34 Z2126 34),(R Z3199 u190 190),Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1188,(R (R Z2195 u59 59) u171 171),Z3317⟩,⟨(R Z403 u80 80),Z1398,Z2364,Z3914⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),(R Z2697 u115 115),Z3999⟩,⟨(R u18 Z986 18),(R (R u103 Z2006 103) u111 111),(R u123 Z2954 123),(R Z4092 u115 115)⟩⟩,⟨⟨Z159,(R u96 Z1228 96),Z2240,Z3517⟩,⟨Z455,Z1444,Z2446,Z3935⟩,⟨Z716,(R u103 Z1777 103),(R (R Z2752 u119 119) u125 125),Z4021⟩,⟨Z1038,(R u103 Z2045 103),(R u127 (R u123 Z3057 123) 127),Z4120⟩⟩,⟨⟨(R u65 Z233 65),Z1282,Z2270,Z3649⟩,⟨(R Z559 u79 79),Z1500,Z2511,Z3956⟩,⟨Z795,(R u98 Z1838 98),(R u63 Z2815 63),Z4040⟩,⟨Z1074,Z2094,(R u63 Z3126 63),Z4136⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3866⟩,⟨(R Z613 u80 80),(R u63 Z1571 63),(R (R Z2615 u59 59) u179 179),(R Z3974 u79 79)⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z4058⟩,⟨Z1136,(R u34 Z2137 34),(R u63 Z3234 63),(R Z4152 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4157 u115 115) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1155 u151 151),(R u98 Z2154 98),(R u63 Z3240 63)⟩,⟨(R Z347 u79 79),Z1355,Z2333,Z3899⟩,⟨Z618,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2652,(R Z3979 u79 79)⟩,⟨Z926,(R u98 Z1937 98),Z2912,Z4063⟩⟩,⟨⟨(R u65 Z115 65),Z1211,(R u123 Z2210 123),Z3412⟩,⟨(R u1 Z421 1),(R Z1420 u32 32),(R Z2381 u126 126),(R Z3919 u79 79)⟩,⟨(R Z665 u79 79),(R u98 Z1732 98),Z2710,(R Z4006 u115 115)⟩,⟨(R u82 Z1007 82),Z2025,Z2978,Z4098⟩⟩,⟨⟨Z185,Z1247,Z2254,Z3560⟩,⟨Z498,(R Z1471 u157 157),(R Z2459 u176 176),(R Z3940 u79 79)⟩,⟨(R Z721 u80 80),(R u34 Z1801 34),Z2767,Z4027⟩,⟨Z1051,Z2054,(R (R Z3092 u59 59) u188 188),Z4125⟩⟩,⟨⟨Z262,(R u18 Z1290 18),(R Z2300 u173 173),Z3703⟩,⟨Z575,(R u96 Z1527 96),(R u34 (R u18 Z2557 18) 34),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2862,Z4045⟩,⟨(R u82 Z1103 82),Z2103,(R u63 Z3137 63),(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4161 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z385,(R (R Z1367 u59 59) u155 155),Z2344,Z3905⟩,⟨Z628,Z1659,Z2665,Z3984⟩,⟨Z940,(R u98 Z1948 98),(R (R Z2934 u59 59) u185 185),Z4084⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1216 96),Z2223,Z3488⟩,⟨(R u65 Z440 65),(R u96 Z1427 96),(R u63 Z2394 63),Z3924⟩,⟨(R Z694 u142 142),(R u98 Z1739 98),(R Z2726 u181 181),Z4011⟩,⟨(R u82 Z1011 82),Z2031,(R Z3013 u126 126),(R Z4102 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z1262,Z2261,Z3613⟩,⟨Z519,Z1481,(R (R Z2482 u111 111) u128 128),Z3945⟩,⟨Z781,(R u34 Z1815 34),Z2782,Z4031⟩,⟨Z1058,Z2064,(R u123 Z3099 123),Z4129⟩⟩,⟨⟨Z293,(R u18 Z1302 18),Z2311,Z3774⟩,⟨Z594,Z1534,(R u98 (R u82 Z2583 82) 98),(R Z3965 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1881 103),(R Z2881 u184 184),(R Z4049 u126 126)⟩,⟨(R u82 Z1113 82),Z2116,Z3195,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4165,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,Z2175,(R u63 Z3269 63)⟩,⟨Z398,(R Z1388 u95 95),Z2357,Z3911⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z2692,Z3995⟩,⟨(R Z967 u115 115),(R u103 Z1991 103),(R u123 Z2942 123),Z4088⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),Z2230,Z3496⟩,⟨(R u65 Z449 65),(R u96 Z1437 96),Z2436,Z3931⟩,⟨Z703,Z1746,(R (R Z2747 u119 119) u125 125),Z4017⟩,⟨Z1025,(R u103 Z2042 103),(R u127 (R u123 Z3050 123) 127),Z4117⟩⟩,⟨⟨(R u65 Z226 65),Z1273,Z2267,Z3639⟩,⟨Z542,(R (R Z1496 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3952⟩,⟨Z788,(R u98 Z1829 98),(R Z2805 u126 126),Z4036⟩,⟨Z1070,Z2076,(R u123 Z3107 123),Z4133⟩⟩,⟨⟨Z308,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z607,(R u63 Z1566 63),Z2604,(R Z3971 u79 79)⟩,⟨(R u82 Z907 82),(R u103 Z1894 103),Z2898,Z4055⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),(R Z3200 u190 190),Z4149⟩⟩⟩,⟨⟨⟨Z88,Z1189,(R (R Z2196 u59 59) u171 171),Z3318⟩,⟨(R Z404 u80 80),Z1402,Z2368,Z3915⟩,⟨Z653,(R u98 (R u65 Z1695 65) 98),Z2700,Z4000⟩,⟨(R u82 Z997 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R Z2963 u125 125),Z4093⟩⟩,⟨⟨Z172,Z1231,Z2242,Z3525⟩,⟨(R Z483 u2 2),Z1447,Z2448,Z3936⟩,⟨Z717,(R u103 Z1779 103),Z2753,Z4023⟩,⟨Z1039,(R u103 Z2046 103),(R u127 (R u123 Z3063 123) 127),Z4121⟩⟩,⟨⟨(R u65 Z237 65),Z1283,Z2273,Z3651⟩,⟨(R Z561 u79 79),Z1507,Z2513,Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R u63 Z2817 63),Z4041⟩,⟨(R u18 Z1077 18),Z2096,(R u63 Z3127 63),Z4137⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1331 82),Z2329,Z3868⟩,⟨(R Z614 u80 80),(R u63 Z1572 63),(R (R Z2616 u59 59) u179 179),(R (R Z3975 u79 79) u115 115)⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),(R Z4059 u115 115)⟩,⟨Z1142,(R u98 Z2145 98),(R u63 Z3235 63),(R Z4153 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4158,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,(R u98 Z2157 98),(R u63 Z3244 63)⟩,⟨Z353,(R (R Z1363 u59 59) u155 155),Z2339,Z3900⟩,⟨Z619,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2653,(R (R Z3980 u79 79) u126 126)⟩,⟨Z934,(R u98 Z1942 98),Z2919,(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z116 65),Z1212,(R u123 Z2212 123),Z3417⟩,⟨(R u1 Z426 1),(R u96 Z1421 96),(R u63 Z2385 63),Z3921⟩,⟨(R Z666 u79 79),(R u98 Z1735 98),(R Z2721 u181 181),Z4007⟩,⟨(R u82 Z1008 82),Z2026,Z2990,Z4099⟩⟩,⟨⟨Z186,Z1248,Z2255,Z3582⟩,⟨(R Z510 u66 66),(R Z1473 u157 157),(R Z2460 u176 176),Z3942⟩,⟨(R Z723 u80 80),(R u34 Z1802 34),Z2768,(R Z4028 u115 115)⟩,⟨Z1052,Z2055,(R (R Z3093 u59 59) u188 188),Z4126⟩⟩,⟨⟨Z275,(R u18 Z1296 18),(R Z2302 u173 173),Z3745⟩,⟨(R Z588 u140 140),(R u96 Z1528 96),(R u34 (R u18 Z2560 18) 34),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1874 u39 39),Z2865,Z4046⟩,⟨(R u82 Z1107 82),Z2109,(R u63 Z3138 63),(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),(R u63 Z3265 63)⟩,⟨Z389,(R u123 Z1371 123),Z2345,Z3907⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2670,Z3986⟩,⟨Z948,(R u98 Z1949 98),(R (R Z2935 u59 59) u185 185),Z4085⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1217 96),Z2224,Z3489⟩,⟨(R u65 Z443 65),(R u96 Z1432 96),(R u63 Z2398 63),Z3927⟩,⟨(R Z695 u142 142),(R u98 Z1740 98),Z2732,Z4012⟩,⟨(R u82 Z1012 82),(R u103 Z2039 103),(R Z3016 u126 126),Z4114⟩⟩,⟨⟨(R u1 Z213 1),Z1267,Z2262,Z3632⟩,⟨Z522,Z1490,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3948⟩,⟨Z782,(R u98 Z1826 98),Z2783,Z4032⟩,⟨Z1063,Z2065,(R u123 Z3101 123),Z4130⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1303 18),Z2320,Z3799⟩,⟨Z599,(R u96 Z1538 96),(R u98 (R u82 Z2586 82) 98),(R Z3967 u79 79)⟩,⟨(R u82 Z901 82),Z1886,(R Z2883 u184 184),Z4051⟩,⟨(R u82 Z1114 82),Z2117,Z3196,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1185,(R (R Z2191 u59 59) u171 171),(R u63 Z3270 63)⟩,⟨(R Z400 u80 80),Z1394,Z2359,(R Z3912 u115 115)⟩,⟨Z650,(R u98 (R u65 Z1689 65) 98),(R Z2695 u115 115),Z3996⟩,⟨Z970,(R u103 Z1997 103),(R u123 Z2952 123),Z4090⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1226 96),Z2233,Z3505⟩,⟨(R u65 Z450 65),(R u96 Z1438 96),Z2437,Z3933⟩,⟨Z705,Z1766,(R (R Z2748 u119 119) u125 125),Z4018⟩,⟨Z1027,(R u103 Z2043 103),(R u127 (R u123 Z3051 123) 127),(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1274,Z2268,Z3641⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),Z2488,Z3954⟩,⟨Z790,(R u98 Z1836 98),(R u63 Z2808 63),Z4037⟩,⟨Z1071,Z2089,(R Z3123 u128 128),Z4134⟩⟩,⟨⟨Z314,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3848⟩,⟨Z611,(R u63 Z1568 63),Z2606,(R Z3972 u79 79)⟩,⟨(R u82 Z909 82),Z1898,Z2901,Z4056⟩,⟨Z1129,(R u34 Z2134 34),(R Z3201 u190 190),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1192,(R u123 Z2199 123),Z3324⟩,⟨(R Z405 u80 80),Z1403,Z2370,Z3916⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2703,Z4002⟩,⟨(R u82 Z998 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z2965,Z4094⟩⟩,⟨⟨Z175,Z1235,Z2243,Z3551⟩,⟨(R Z484 u2 2),Z1465,Z2450,Z3937⟩,⟨(R Z718 u80 80),(R u103 Z1790 103),Z2755,Z4024⟩,⟨Z1044,(R u103 Z2047 103),(R u123 (R Z3068 u115 115) 123),Z4122⟩⟩,⟨⟨(R u65 Z238 65),Z1285,Z2276,Z3661⟩,⟨(R Z563 u79 79),Z1509,(R Z2537 u115 115),Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),(R u63 Z2821 63),Z4042⟩,⟨(R u18 Z1082 18),Z2097,(R u63 Z3128 63),Z4138⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1332 82),Z2330,Z3895⟩,⟨Z615,(R u63 Z1573 63),(R (R Z2619 u59 59) u179 179),(R Z3976 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z4060⟩,⟨(R Z1151 u151 151),(R u98 Z2148 98),(R u63 Z3236 63),(R Z4154 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4159,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,(R u98 Z2158 98),(R u63 Z3245 63)⟩,⟨(R Z378 u136 136),(R (R Z1364 u59 59) u155 155),Z2341,Z3901⟩,⟨Z621,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2654,Z3981⟩,⟨Z935,(R u98 Z1943 98),Z2922,Z4081⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1213 96),(R u123 Z2216 123),Z3418⟩,⟨(R u65 Z434 65),(R u96 Z1425 96),(R u63 Z2388 63),Z3922⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),(R Z2722 u181 181),Z4008⟩,⟨(R u82 Z1009 82),Z2028,Z3001,Z4100⟩⟩,⟨⟨(R Z190 u66 66),Z1251,Z2256,Z3585⟩,⟨Z512,Z1478,(R Z2461 u176 176),Z3943⟩,⟨Z778,(R u34 Z1811 34),Z2773,Z4029⟩,⟨Z1053,Z2057,(R (R Z3094 u59 59) u188 188),(R Z4127 u115 115)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),Z2307,Z3756⟩,⟨(R Z590 u140 140),(R u96 Z1529 96),(R u34 (R u18 Z2561 18) 34),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1875 u39 39),Z2871,Z4047⟩,⟨(R u82 Z1108 82),Z2112,(R u63 Z3139 63),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1180 u95 95) u119 119),Z2166,(R u63 Z3266 63)⟩,⟨Z391,(R u123 Z1376 123),Z2354,Z3908⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2690,Z3991⟩,⟨Z949,(R u103 Z1985 103),(R (R Z2938 u59 59) u185 185),Z4086⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1222 96),Z2228,Z3493⟩,⟨(R u65 Z446 65),(R u96 Z1433 96),(R u63 Z2401 63),Z3929⟩,⟨(R Z697 u142 142),(R u98 Z1742 98),Z2736,Z4014⟩,⟨Z1021,(R u103 Z2040 103),(R Z3017 u126 126),Z4115⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2265,Z3635⟩,⟨Z531,(R Z1494 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3950⟩,⟨Z784,(R u98 Z1827 98),Z2789,(R Z4033 u126 126)⟩,⟨Z1064,Z2067,(R u123 Z3105 123),Z4131⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3816⟩,⟨Z601,(R u96 Z1540 96),(R u98 (R u82 Z2587 82) 98),(R Z3968 u79 79)⟩,⟨(R u82 Z902 82),(R u103 Z1892 103),(R Z2884 u184 184),Z4052⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),(R Z3198 u190 190),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4167 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1186,(R (R Z2193 u59 59) u171 171),(R u63 Z3272 63)⟩,⟨(R Z401 u80 80),Z1397,Z2362,Z3913⟩,⟨Z651,(R u98 (R u65 Z1692 65) 98),(R Z2696 u115 115),Z3998⟩,⟨(R u18 Z972 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z2953 123),(R Z4091 u115 115)⟩⟩,⟨⟨Z141,Z1227,Z2235,Z3506⟩,⟨(R u65 Z452 65),(R u96 Z1439 96),Z2439,(R Z3934 u115 115)⟩,⟨Z714,(R Z1769 u39 39),(R (R Z2750 u119 119) u125 125),Z4020⟩,⟨Z1037,(R u103 Z2044 103),(R u127 (R u123 Z3056 123) 127),Z4119⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2269,Z3642⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),Z2499,(R Z3955 u115 115)⟩,⟨Z792,(R u98 Z1837 98),(R u63 Z2811 63),Z4039⟩,⟨Z1072,Z2091,(R u63 Z3125 63),(R Z4135 u115 115)⟩⟩,⟨⟨Z317,(R u82 Z1328 82),(R Z2327 u125 125),Z3854⟩,⟨(R Z612 u80 80),(R u63 Z1569 63),Z2613,(R Z3973 u79 79)⟩,⟨(R u82 Z910 82),Z1903,Z2904,Z4057⟩,⟨Z1130,(R u34 Z2135 34),(R u63 Z3232 63),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1203 u32 32),(R u123 Z2204 123),Z3327⟩,⟨(R u1 Z411 1),Z1404,(R Z2376 u126 126),(R Z3917 u126 126)⟩,⟨Z663,(R u98 Z1730 98),Z2704,Z4004⟩,⟨(R u82 Z999 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z2966,Z4095⟩⟩,⟨⟨Z176,Z1236,Z2250,Z3553⟩,⟨Z486,(R Z1469 u157 157),(R Z2456 u176 176),Z3938⟩,⟨(R Z719 u80 80),(R Z1796 u115 115),Z2761,Z4025⟩,⟨Z1046,Z2051,Z3071,(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1287,(R Z2297 u173 173),Z3670⟩,⟨(R Z564 u79 79),Z1510,(R Z2538 u115 115),Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),(R u63 Z2824 63),Z4043⟩,⟨(R u18 Z1083 18),Z2100,(R u63 Z3135 63),Z4139⟩⟩,⟨⟨(R u103 Z342 103),Z1337,Z2331,Z3896⟩,⟨(R Z616 u80 80),(R u96 Z1643 96),(R (R Z2620 u59 59) u179 179),(R Z3977 u79 79)⟩,⟨Z917,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z4061⟩,⟨(R Z1153 u151 151),(R u98 Z2151 98),(R u63 Z3238 63),(R Z4155 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
