import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2575691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12550774955) (lf 119311441748119) (lf 10469228572)) (node (lf 43433863536651) (lf 100617327796375) (lf 1876195) (lf 14362001454)) (node (lf 118209782161559) (lf 4228341807) (lf 7986896999) (lf 1876046)) (node (lf 35736342749213) (lf 6241787981) (lf 3244315) (lf 35736342749213))) (node (node (lf 4764917767) (lf 279249568330465294) (lf 119311441764505) (lf 286750)) (node (lf 97316510998665) (lf 1531963) (lf 1941707) (lf 15369420854)) (node (lf 972865490711134356) (lf 581699) (lf 136905574121688) (lf 835680)) (node (lf 106113677893785) (lf 423382350740111374) (lf 3244381) (lf 106113677893785))) (node (node (lf 92919001391241) (lf 1466419) (lf 120960373571738) (lf 16643981342)) (node (lf 14161191059) (lf 846779546229620890) (lf 1990771) (lf 136351925076026)) (node (lf 12550627475) (lf 1876181) (lf 139104597410012) (lf 16643981414)) (node (lf 1384611) (lf 14430150867) (lf 9664053264) (lf 1384611))) (node (node (lf 13624500363) (lf 8929061901273685835922) (lf 1135028616360984732) (lf 1335392)) (node (lf 17044108140551) (lf 139100906021037) (lf 112434676543674628493180980) (lf 14362001475)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 8658067553) (lf 8117288054694580748428)) (node (lf 92370185240710) (lf 16443416787) (lf 10939990040) (lf 92370185240710)))) (node (node (node (lf 1597575) (lf 4094009387) (lf 118761685827734) (lf 102265050841116)) (node (lf 43433863667727) (lf 12282282134) (lf 65427854647335) (lf 835630)) (node (lf 963853893275631750) (lf 4228243487) (lf 7986798647) (lf 16643981390)) (node (lf 53328528793625) (lf 15906480331) (lf 3162411) (lf 53328528793625))) (node (node (lf 10134610055) (lf 26941189365777) (lf 136903762026649) (lf 12482723870)) (node (lf 7674566190327676371080) (lf 67623924949035) (lf 15906463915) (lf 136351656640566)) (node (lf 1269787) (lf 1630403) (lf 8255332411) (lf 16912449632)) (node (lf 105563922071704) (lf 62128917192783) (lf 3309923) (lf 105563922071704))) (node (node (lf 1138699) (lf 92487031319405306755432466) (lf 53332555767837) (lf 12214255651)) (node (lf 12013756563) (lf 35738222026781) (lf 134706483716307) (lf 12885540928)) (node (lf 51129237069837) (lf 56630687948871) (lf 1139544861982818492) (lf 16912449648)) (node (lf 1482921) (lf 14295916691) (lf 13087408144) (lf 1482921))) (node (node (lf 112710479093899) (lf 12685058227) (lf 6376054863) (lf 1335408)) (node (lf 30238650327059) (lf 106115557073053) (lf 139104664576181) (lf 1876163)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 8658034753) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 14564368533) (lf 105563317338136) (lf 11879653543)))) (node (node (node (lf 1335443) (lf 11611234445) (lf 53332287348809) (lf 117658213859356)) (node (lf 9597698182) (lf 35737953558569) (lf 531481387455791142) (lf 16912449582)) (node (lf 3246879176145877778452) (lf 4722659250934311682080) (lf 4722911483303528562776) (lf 15369683030)) (node (lf 35736342732825) (lf 14027432077) (lf 3178821) (lf 35736342732825))) (node (node (lf 13355901063) (lf 62126769446959) (lf 14832787659) (lf 639006)) (node (lf 1812111379) (lf 103916399648939) (lf 15235375275) (lf 12482887738)) (node (lf 32437673615379) (lf 11953940565911115726914) (lf 68727732084797) (lf 1876080)) (node (lf 417827) (lf 62128917192777) (lf 3252619) (lf 417827))) (node (node (lf 2885902347) (lf 133603213615283) (lf 12839492372788570325020) (lf 12885426211)) (node (lf 86321931657363) (lf 68723839311901) (lf 134156727894194) (lf 15369502784)) (node (lf 86322065875085) (lf 1646665) (lf 1007735) (lf 86322065875085)) (node (lf 1876149) (lf 16309182611) (lf 9664512016) (lf 1876149))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 4722803383716721393696) (lf 16912449571)) (node (lf 47830836371463) (lf 139100905906333) (lf 9298276040563618513076) (lf 16241279043)) (node (lf 17044242358287) (lf 1679563) (lf 3162371) (lf 17044242358287)) (node (lf 15637815465) (lf 1761367) (lf 117657945423896) (lf 15637815465)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 66526963769429) (lf 10469900316)) (node (lf 97316511015053) (lf 66524279136281) (lf 136355080077512) (lf 12214452278)) (node (lf 119307817394327) (lf 12953551024) (lf 136905641238745) (lf 136353804124246)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 3162443) (lf 53328528744465))) (node (node (lf 92918464454791) (lf 62126769446929) (lf 14765670602) (lf 1875998)) (node (lf 5570256915) (lf 846779546229620890) (lf 16980484301) (lf 15369453626)) (node (lf 10537361555) (lf 1679561) (lf 139104664527069) (lf 16912449637)) (node (lf 1466531) (lf 14027423888) (lf 83572547584016) (lf 1466531))) (node (node (lf 10403045515) (lf 133603213598867) (lf 14832738461) (lf 1335374)) (node (lf 954862087250813074) (lf 139101174472891) (lf 2007157) (lf 136352327729216)) (node (lf 103914386137229) (lf 5436416009) (lf 778303) (lf 103914386137229)) (node (lf 56628540203047) (lf 6241853525) (lf 138548129792016) (lf 56628540203047))) (node (node (lf 25840603766799) (lf 4353710855362368127014) (lf 13060808269526108487714) (lf 12885426222)) (node (lf 100615582834835) (lf 4362592315) (lf 8121147507) (lf 16913031292)) (node (lf 3468267126078467915790) (lf 1679437) (lf 3326211) (lf 3468267126078467915790)) (node (lf 32438747504683) (lf 4353854988144777773126) (lf 10201464856) (lf 32438747504683))))) (node (node (node (node (lf 1138823) (lf 11611234443) (lf 118761685926086) (lf 10940022812)) (node (lf 25840603750407) (lf 12282380454) (lf 1908965) (lf 786478)) (node (lf 118209782145171) (lf 4228341791) (lf 7986896983) (lf 835662)) (node (lf 53328528793629) (lf 6241755149) (lf 3178789) (lf 53328528793629))) (node (node (lf 10134560903) (lf 279249018239107086) (lf 136903762043081) (lf 1335326)) (node (lf 114910844559501) (lf 67624059232307) (lf 1941675) (lf 12214648886)) (node (lf 972861642219094152) (lf 614467) (lf 16712007896) (lf 917600)) (node (lf 106113677893777) (lf 423381800648753166) (lf 3318163) (lf 106113677893777))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 14094516378) (lf 16912449566)) (node (lf 10403111059) (lf 102816283967642) (lf 67627817787443) (lf 138550948364346)) (node (lf 12550627467) (lf 1026937276964864194) (lf 139104597409980) (lf 16912449638)) (node (lf 1417379) (lf 133605092925651) (lf 100065222246416) (lf 1417379))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 6510338135) (lf 1876131)) (node (lf 30238650343447) (lf 139100906021021) (lf 139104933028083) (lf 14362894422)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 8658067521) (lf 8117414157133615939732)) (node (lf 100066766635142) (lf 14295916693) (lf 10200924184) (lf 100066766635142)))) (node (node (node (lf 1204363) (lf 4094042157) (lf 118211594469526) (lf 105563585773596)) (node (lf 81604190059559036492267526) (lf 100617260679318) (lf 531481937547378758) (lf 917550)) (node (lf 963870385950048390) (lf 1581121) (lf 7986667575) (lf 16912449614)) (node (lf 35736342749201) (lf 13758980237) (lf 3326251) (lf 35736342749201))) (node (node (lf 11208351879) (lf 62125695688749) (lf 136903761928345) (lf 12885426206)) (node (lf 7674638247921714299016) (lf 67623924949019) (lf 1859787) (lf 138550679928886)) (node (lf 17044376608787) (lf 1663171) (lf 1702428837122293818) (lf 835685)) (node (lf 105563922071696) (lf 53331750412305) (lf 3342691) (lf 105563922071696))) (node (node (lf 1812062219) (lf 102816619602099) (lf 68725987057741) (lf 12215148598)) (node (lf 14161240211) (lf 68723839311931) (lf 134706483585203) (lf 117660629778496)) (node (lf 88521223397525) (lf 118210990497927) (lf 1056891) (lf 136355683172466)) (node (lf 1876137) (lf 16309215443) (lf 9664315408) (lf 1876137))) (node (node (lf 95118293082253) (lf 12148170901) (lf 6376054815) (lf 16241279011)) (node (lf 47830836371475) (lf 139101174472877) (lf 139104933028053) (lf 1597542)) (node (lf 18144022454295) (lf 8560262142083443769480) (lf 8657969249) (lf 18144022454295)) (node (lf 11342766217) (lf 16443482325) (lf 10201096216) (lf 11342766217)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 66526963769431) (lf 10469769244)) (node (lf 1187857) (lf 35737953558553) (lf 1908841) (lf 102266795671606)) (node (lf 3246879176145877778440) (lf 4722659250934043246624) (lf 4722911483303528562744) (lf 14362132566)) (node (lf 53328528777241) (lf 15906611405) (lf 3227973) (lf 53328528777241))) (node (node (lf 13356032135) (lf 62125695688721) (lf 14832787611) (lf 14362001438)) (node (lf 1812127763) (lf 103916399648923) (lf 129757540335786) (lf 117660227125306)) (node (lf 32437673615371) (lf 1646787) (lf 4722929499901061201980) (lf 16241279077)) (node (lf 811043) (lf 53331750363153) (lf 3187075) (lf 811043))) (node (node (lf 5033385995) (lf 102816619585683) (lf 16980353237) (lf 12886237248)) (node (lf 117108257235091) (lf 106115557187765) (lf 134156727763122) (lf 12885737536)) (node (lf 103914386186389) (lf 5436416071) (lf 1007711) (lf 103914386186389)) (node (lf 1026919682631073954) (lf 8929188018558074372242) (lf 9664593936) (lf 1026919682631073954))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 4722803383716721328160) (lf 16912769148)) (node (lf 47832447049751) (lf 7084401006900703232156) (lf 9150688575524852891828) (lf 16241942642)) (node (lf 3468267126628559306774) (lf 13758980235) (lf 3187075) (lf 3468267126628559306774)) (node (lf 15637749897) (lf 48934106488855) (lf 10201333784) (lf 15637749897)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 66526963769417) (lf 133051376877596)) (node (lf 97317584773263) (lf 66524816023605) (lf 136355080077480) (lf 117659958689846)) (node (lf 119307817394325) (lf 12953551008) (lf 136905574121688) (lf 138552827412566)) (node (lf 53330676293657) (lf 44535523106831) (lf 3244363) (lf 53330676293657))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 120960373571738) (lf 835614)) (node (lf 10134659219) (lf 103366643826858) (lf 16980484269) (lf 12483084346)) (node (lf 102814874558603) (lf 1745097) (lf 139104664527037) (lf 16913309820)) (node (lf 1859747) (lf 14027391120) (lf 85771570872336) (lf 1859747))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 16980353181) (lf 14362001443)) (node (lf 954862087519248530) (lf 103916399665309) (lf 68727597867123) (lf 138551351017536)) (node (lf 121508719730837) (lf 14027399367) (lf 576527830432333886) (lf 121508719730837)) (node (lf 56628003266567) (lf 6241820693) (lf 85772107743256) (lf 56628003266567))) (node (node (lf 43432789811215) (lf 4353710855362368126998) (lf 1089996469384528034) (lf 548910)) (node (lf 118207768879251) (lf 4362592311) (lf 8121147495) (lf 14362001486)) (node (lf 1318945) (lf 5436448843) (lf 3350935) (lf 1318945)) (node (lf 32438747488267) (lf 4353854988144777773078) (lf 133051108442136) (lf 32438747488267))))) (node (node (node (node (lf 1204359) (lf 12550758539) (lf 972895731106496662) (lf 10469359644)) (node (lf 43432789794823) (lf 12282380438) (lf 1941733) (lf 827438)) (node (lf 118209782145159) (lf 4228309039) (lf 7986896951) (lf 917582)) (node (lf 18144022437905) (lf 14027432139) (lf 3309861) (lf 18144022437905))) (node (node (lf 11208302727) (lf 1450033) (lf 119311441666201) (lf 376862)) (node (lf 114910844690577) (lf 67624059232299) (lf 15906660555) (lf 12214730806)) (node (lf 972865490711134344) (lf 680003) (lf 8389615731) (lf 16241279072)) (node (lf 106113677861009) (lf 1712209) (lf 3162467) (lf 106113677861009))) (node (node (lf 110512261243017) (lf 32439284424723) (lf 1810525) (lf 376867)) (node (lf 12013723795) (lf 1548349) (lf 63228563054643) (lf 12885450816)) (node (lf 837755303000948874) (lf 1630279) (lf 139104597278908) (lf 16241279088)) (node (lf 1482915) (lf 118211795902611) (lf 102264245534736) (lf 1482915))) (node (node (lf 24740957921293) (lf 3825639475) (lf 6510338127) (lf 1335398)) (node (lf 47830836387863) (lf 106115557138589) (lf 136905641320661) (lf 786499)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 8658034801) (lf 8117414157133615939724)) (node (lf 1384489) (lf 14832836821) (lf 100065759117336) (lf 1384489)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 1777753) (lf 13087506460)) (node (lf 9664848010) (lf 35737953558581) (lf 531481937547378726) (lf 16241279022)) (node (lf 1253401) (lf 4722659250934311747632) (lf 2039929) (lf 14362083414)) (node (lf 53328528793617) (lf 14832771277) (lf 3309875) (lf 53328528793617))) (node (node (lf 13355835527) (lf 35737416622121) (lf 977398781112287384) (lf 548894)) (node (lf 7674638256168252850312) (lf 4501284810151336230954) (lf 1859755) (lf 105565599039546)) (node (lf 17044376608779) (lf 1728707) (lf 2072701) (lf 1876070)) (node (lf 319523) (lf 62127843434513) (lf 3285391) (lf 319523))) (node (node (lf 2885804043) (lf 133602945179827) (lf 53332555702301) (lf 12482723875)) (node (lf 14161436819) (lf 68723570860061) (lf 133605898215603) (lf 12885688384)) (node (lf 103914654638235) (lf 109964519030918) (lf 1056887) (lf 138554706460786)) (node (lf 1482925) (lf 14430134419) (lf 117657408552976) (lf 1482925))) (node (node (lf 112710479126669) (lf 16443154611) (lf 6375989279) (lf 16241680498)) (node (lf 47832446984211) (lf 139101174472861) (lf 139104933028021) (lf 917571)) (node (lf 18144022454287) (lf 1663051) (lf 8657969217) (lf 18144022454287)) (node (lf 15637749927) (lf 14832803989) (lf 13087473688) (lf 15637749927)))) (node (node (node (lf 873787397950750854) (lf 11879686285) (lf 53332287348761) (lf 15369207836)) (node (lf 2951695242168969052172) (lf 66524816023607) (lf 66528037642343) (lf 105565330604086)) (node (lf 84122774184073) (lf 106115557105825) (lf 4722911483303528431672) (lf 14362214486)) (node (lf 53328528777233) (lf 14832738445) (lf 3293509) (lf 53328528777233))) (node (node (lf 7305658333200028598407) (lf 62126769446957) (lf 14832722075) (lf 786462)) (node (lf 5570224147) (lf 103916399583387) (lf 1941613) (lf 12483035194)) (node (lf 10404224881745549475850) (lf 1679555) (lf 4722929499900524331068) (lf 16242221170)) (node (lf 1368227) (lf 62128917192721) (lf 3244411) (lf 1368227))) (node (node (lf 5033517067) (lf 133603213631667) (lf 14832803997) (lf 1597603)) (node (lf 99516339658901) (lf 106115557187757) (lf 1099011914909499570) (lf 12885819456)) (node (lf 121506572230805) (lf 5973286983) (lf 1007679) (lf 121506572230805)) (node (lf 1368103) (lf 6241820755) (lf 133050571571216) (lf 1368103))) (node (node (lf 1171471) (lf 1098981675319574676) (lf 4722803383716452892704) (lf 12214255662)) (node (lf 47832446984199) (lf 9298023808194401697964) (lf 9298262528114529304756) (lf 16644595832)) (node (lf 3468267126628559306766) (lf 13758980235) (lf 3227907) (lf 3468267126628559306766)) (node (lf 1044931881915957384) (lf 65426915254295) (lf 15369175064) (lf 1044931881915957384)))) (node (node (node (lf 4764852231) (lf 279249568330498086) (lf 66526963769369) (lf 136349911810076)) (node (lf 114909770817679) (lf 66524816023593) (lf 128108407095464) (lf 12214599734)) (node (lf 720660063086346376) (lf 106115489988768) (lf 16712106216) (lf 827488)) (node (lf 53330676293649) (lf 423382350740144198) (lf 3342667) (lf 53330676293649))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 14765670554) (lf 917534)) (node (lf 10403094675) (lf 103366643826842) (lf 15906480301) (lf 12483166266)) (node (lf 10537361547) (lf 1876169) (lf 139104664395965) (lf 917606)) (node (lf 827437) (lf 1728595) (lf 9663922192) (lf 827437))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 139103053717661) (lf 14362632278)) (node (lf 1237015) (lf 139100906021045) (lf 66528306159701) (lf 639043)) (node (lf 121508719730829) (lf 14564270279) (lf 8658067577) (lf 121508719730829)) (node (lf 100616656707719) (lf 14564368595) (lf 10200793112) (lf 100616656707719))) (node (node (lf 43433863553039) (lf 4353710855362368028694) (lf 827491) (lf 1597486)) (node (lf 100615582834823) (lf 4362592303) (lf 8121147479) (lf 786510)) (node (lf 18144022470681) (lf 6241755211) (lf 3293455) (lf 18144022470681)) (node (lf 10994520700901422022666) (lf 4353854988144777674774) (lf 136349643374616) (lf 10994520700901422022666))))) (node (node (node (node (lf 1335431) (lf 837764100167843978) (lf 118761685926038) (lf 100066027552796)) (node (lf 43433863536647) (lf 100617260679318) (lf 2007269) (lf 1876014)) (node (lf 819738705199775878) (lf 4228309023) (lf 7986798679) (lf 16241279054)) (node (lf 35736342749209) (lf 14832738507) (lf 3326245) (lf 35736342749209))) (node (node (lf 13355786375) (lf 35737416622125) (lf 136903762043033) (lf 12214255646)) (node (lf 6493974569610265067656) (lf 67624059232283) (lf 15906660523) (lf 133053121708086)) (node (lf 972865490711117960) (lf 811075) (lf 8389615675) (lf 16643981408)) (node (lf 88521156264080) (lf 53331750412361) (lf 3260771) (lf 88521156264080))) (node (node (lf 900812294115631238) (lf 63225878470707) (lf 68725987057749) (lf 1335342)) (node (lf 14161207443) (lf 35738222026797) (lf 4501537042520552914994) (lf 13087801408)) (node (lf 1286173) (lf 47834058006599) (lf 139104060407996) (lf 16643981424)) (node (lf 1417385) (lf 16309199059) (lf 105562780467216) (lf 1417385))) (node (node (lf 86321394720907) (lf 4094107701) (lf 6510338079) (lf 917539)) (node (lf 47832447000599) (lf 139101174472885) (lf 136905641320629) (lf 1597536)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 8658034785) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 16443449557) (lf 102264782405656) (lf 3825541159)))) (node (node (node (lf 1597579) (lf 12684992683) (lf 53332287348821) (lf 10469621788)) (node (lf 9664848006) (lf 66524279136309) (lf 531481937547149350) (lf 16643981358)) (node (lf 48929945346057) (lf 4722659250934311747616) (lf 66528440164409) (lf 14362124374)) (node (lf 53330676293663) (lf 15906513101) (lf 3350935) (lf 53330676293663))) (node (node (lf 11208417415) (lf 35737416622097) (lf 1117012018828214424) (lf 1597470)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 1663147) (lf 13087752250)) (node (lf 32437673631771) (lf 1859779) (lf 68727732084829) (lf 917605)) (node (lf 352291) (lf 53331750395921) (lf 3277173) (lf 352291))) (node (node (lf 5033287691) (lf 102816485367955) (lf 68725987057693) (lf 12483584058)) (node (lf 7748434236364146507923) (lf 35738221977629) (lf 134156727894226) (lf 12885729344)) (node (lf 121506840682651) (lf 117661100425350) (lf 1056831) (lf 138555109113976)) (node (lf 1876141) (lf 133605092909203) (lf 9664462864) (lf 1876141))) (node (node (lf 112711552966797) (lf 12685058197) (lf 4722803383716721393744) (lf 16644333688)) (node (lf 30238650327047) (lf 139100905971869) (lf 9298276040563618513108) (lf 1597552)) (node (lf 18144022421519) (lf 1486229663507824650) (lf 8657838145) (lf 18144022421519)) (node (lf 11879653513) (lf 16443416725) (lf 10201186328) (lf 11879653513)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 66526426882073) (lf 10469818396)) (node (lf 2951695242168969052168) (lf 66524279136297) (lf 136904835670185) (lf 13087719478)) (node (lf 119307280507029) (lf 106115489988768) (lf 4722911483302723125304) (lf 133055269191766)) (node (lf 53330676293661) (lf 15906480269) (lf 3342661) (lf 53330676293661))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 14161633435) (lf 827422)) (node (lf 3422773267) (lf 102816351084699) (lf 68727060930637) (lf 12483076154)) (node (lf 102814874558611) (lf 1745091) (lf 4722929496601989447740) (lf 16644874360)) (node (lf 1400995) (lf 14027423944) (lf 3342715) (lf 1400995))) (node (node (lf 10403029131) (lf 133602945163411) (lf 16980353229) (lf 639011)) (node (lf 117108525703317) (lf 106115557187741) (lf 133605831098546) (lf 133053792796736)) (node (lf 103914386186381) (lf 4899528713) (lf 974911) (lf 103914386186381)) (node (lf 30239724216359) (lf 7852433491) (lf 136349106503696) (lf 30239724216359))) (node (node (lf 17043571204103) (lf 1499191) (lf 1859683) (lf 12482723886)) (node (lf 84023517438318590189256710) (lf 9298010295745849426076) (lf 9298276040562678857908) (lf 16912449603)) (node (lf 3468267126628559273998) (lf 1663115) (lf 3293443) (lf 3468267126628559273998)) (node (lf 1400875) (lf 47834326425623) (lf 10201382936) (lf 1400875)))) (node (node (node (lf 2617434119) (lf 279249568330498062) (lf 136903762043093) (lf 138548935098396)) (node (lf 114910844559503) (lf 66524816023577) (lf 1941731) (lf 12214640694)) (node (lf 7969714099905612644488) (lf 12953452704) (lf 16712106200) (lf 1876064)) (node (lf 88521223381137) (lf 423382350740144142) (lf 3342675) (lf 88521223381137))) (node (node (lf 110511187370119) (lf 97318323159184) (lf 14765605018) (lf 16241279006)) (node (lf 12013707411) (lf 103366643761306) (lf 1135037413527748780) (lf 133053390143546)) (node (lf 12550643867) (lf 1745101) (lf 139104127525053) (lf 16241279078)) (node (lf 10773348927599370633250) (lf 12470512450370236071954) (lf 10939924496) (lf 10773348927599370633250))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 139103053652125) (lf 786467)) (node (lf 17044108140563) (lf 103916399599773) (lf 66528306159669) (lf 1597518)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 8658067569) (lf 6936696433977169445004)) (node (lf 100066833784994) (lf 14832804051) (lf 10200834072) (lf 100066833784994))) (node (node (lf 25840603750411) (lf 4353710854812276670486) (lf 958565) (lf 639022)) (node (lf 118207768879239) (lf 4362592287) (lf 8121147447) (lf 827470)) (node (lf 18144022470673) (lf 5167996941) (lf 3162391) (lf 18144022470673)) (node (lf 102815948431499) (lf 4353854987594686316566) (lf 138548666662936) (lf 102815948431499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0a3a8c3cb0805 0x19e23a9c5cf0466 0x171a11cc2330472 0x8e611c85c10462) (w 0x1d561d484650739 0x122a3abc3610685 0x1e410f475989f6 0x1d760ec84908eb7)) (q (w 0x1d7e39084950e4d 0x17e23b0c41d0bed 0x1d8e3a38723083a 0x1d863a087610e41) (w 0x14423b2c4250685 0x5da3b3c49509f6 0x13ec2ad476985fe 0xbec14a82788ed7))) (q (q (w 0x1dbe1c287568edb 0xc4a3b8c1d90439 0xb2430c47738462 0x1dde06e82848eeb) (w 0x1de61da819908e9 0x10223bdc3010cf1 0x13f4389477d81fe 0x141c38c477f89f6)) (q (w 0x1aa23c0c77f0e82 0x1a6a3c1c4fd0a16 0x1e0e3c1871909fe 0x1e1627d84ff0d45) (w 0x1e1435485090e81 0x63c0c585ce8f0b 0xbf417c86768f0f 0x1e2e20984748f13)))) (q (q (q (w 0x1e360dc82590029 0x10223c7c2310439 0x123a3c8c35b06c2 0x1e5627d8793892a) (w 0x6243cbc0e302ed 0x6843664799860e 0x1e7621385228f37 0xc423cfc4e309a5)) (q (w 0xb5c36147a185fe 0xb8c35647a38db6 0x523d1c7a305da 0xc423d2c6e30cba) (w 0x4f400a47a785f2 0x4fc357864f0272 0x19cc37c80148f53 0x1b1c32980148f57))) (q (q (w 0x198437380148ca7 0x1abc32780148cc3 0xc7c10982f68c9f 0x15ec2cb47ad8636) (w 0xc723d7c5870662 0x1ec61758547042e 0x1bea3b2c4210ec9 0x5123d9c63108d6)) (q (w 0x18ca3dac00f0026 0x1ece3d9846d08d2 0x10e2331c6630029 0x15023dbc32b065a) (w 0x1a623dcc485090e 0x523ddc70909fe 0x1c62325c6970c96 0x1ef6365869b052a))))) (q (q (q (q (w 0x1aa23dfc4570685 0x1f0634e869b0826 0x74a3e1c4270a3d 0xa5439347c583da) (w 0x1c9a3e3c69d0d9a 0x14ca3e4c70d09fa 0x19740e947cb8a4a 0x1644198465d8e22)) (q (w 0x121424385428f9b 0x1cec33981d28f9f 0x18cc27e86408ce7 0x1f4e27f86408fa3) (w 0x15ec2c347d58c4e 0x138c28f457b837e 0x1f5e0a182be8b0f 0xb5418c820d0575))) (q (q (w 0x121c27387c48fb3 0x1f160da851f0a46 0x1f6e240848709a1 0x101a3eec2d90579) (w 0x6e414547df879a 0xcb420547e1836a 0x138c26847e38652 0x1f9e23184728fcb)) (q (w 0x1c9a3f4c4e30a35 0x36a3f5c5650ad6 0x9be13783ed02b6 0x9ba3f6c2690505) (w 0xc0c33b40bb8176 0xc04314426f8c4a 0x18c2180c26f0612 0x11b431247ef8742)))) (q (q (q (w 0x95431447f18cfe 0x190c29285270c7e 0xb2c164861e8fe7 0x1fde292855a8feb) (w 0x1fe631582fd0c49 0x1fe417f83090cf1 0x1fbe0bb87ee8ff3 0x1fee323867d0029)) (q (w 0x1f8c3f0c7e10029 0xfb40aa80da8ffb 0x196400a40bd817a 0x9ac06d41558dbe) (w 0xfb622c816084d7 0x19662408487099d 0x7823ffc3090441 0x140438b41e1836a))) (q (q (w 0x4bc30b48018a0e 0x1d1a30bc6bb0c76 0x1fae3f587230ace 0x200e169824b0575) (w 0x201624184870a39 0x3e4403c2530509 0x1a04209868e9013 0x203612382ae9017)) (q (w 0x88a407c3c10809 0x16cc2b8481183ee 0x6fc00085831027 0x205e26d8640902b) (w 0x88240cc1d50921 0xfa406d481b844a 0x205e40b864287d3 0x15c62b985710001)))))) (q (q (q (q (q (w 0x11822b9c29904f9 0xb14187481d87be 0xa4c14a85fc903f 0x77e0da81de9043) (w 0x88a411c2f70631 0x120423d482583b2 0x11b431a447b8376 0x76411048278dfa)) (q (w 0x119423386309053 0x91c13c4827904e 0x20b614a862a9057 0x10e4229c4530f7d) (w 0x5041e684428f7f 0x20c61f384f2905f 0x10f2419c26d0a89 0x9c42a048358282))) (q (q (w 0xf841e948378a8e 0x20ee11e80a69073 0x151a41ec2c50621 0xcb4221483f87d6) (w 0x16cc2cc48418656 0x210e16c85448b33 0x8be345822f0ba5 0x8e411748458462)) (q (w 0x211e14c86d8845f 0x102a424c3cb0885 0xd0a425c02f0066 0xa2434a484d87ca) (w 0xe1c21e484f8532 0x124c0ec848c90a3 0x21560f8852290a7 0x17862f685e10029)))) (q (q (q (w 0xcc400088130b21 0x17b6134831a8b23 0x204e12182451029 0x215e29e827109ed) (w 0xa2a0e0c1c10029 0x8cc110485984aa 0x954161485b8b9a 0x217e16a82be90bb)) (q (w 0xc6a3d7c7af037d 0x1a02430c31f0426 0x1502431c67f08d2 0x15bc36d486589c6) (w 0xed423a48678ac2 0x21ae1e5840690d3 0x21b622b8371087d 0x1e9a3bec7650ef9))) (q (q (w 0x152c187486f8592 0x105423848718aaa 0x146a439c5530a96 0x101a43ac4970846) (w 0x170a43bc40b06ba 0x1d1243cc67500f2 0x2aa43dc5290796 0x5ca43ec38d072a)) (q (w 0x4a40b9487f8aa6 0x214642884429103 0x220e23580e502e5 0x156a442c25509ad) (w 0x132c279488789f2 0x15a4187488984da 0x22362b6855a9117 0xe7a447c4b10585))))) (q (q (q (q (w 0x68418d48918752 0x9b413882ba9127 0x225e03d8174912b 0xc0e181812f02e5) (w 0x226624a841d0a2d 0xe7a44dc25509a1 0x5da44ec07b0756 0x3cc0b9489f80f6)) (q (w 0x81442e48a1860e 0x229620e84709147 0x122a453c23d063d 0x111423848a98926) (w 0x22b60f481e09157 0xc6a457c1830c09 0x6242f148b185da 0x22d61a483fc9167))) (q (q (w 0xa2245bc44f08e1 0xb5c44948b983ba 0x165e2cb83309177 0x47245ec5270ab5) (w 0x22bc0b948bf806e 0x19d2457c129027e 0x1d9c34548c1860e 0x1a2c24a87588ecf)) (q (w 0x127c26748c38d12 0x231e283855a918b 0x101a3b3c7670d11 0x2312464c4030062) (w 0x2316250843907d6 0x232e464834d0805 0x782466c40d08dd 0x233e1418285005e)))) (q (q (q (w 0x206628388190505 0xe261c983890871 0x1a1c33e88c50686 0x23461d4846e918b) (w 0xfe2469c2cb0559 0x118c1fc48d58692 0x148c23c88a891af 0xcc42ca85a30b52)) (q (w 0x235c2068411081e 0x191433d867f0692 0x23141de84c10d0a 0x11ca454c6890a0e) (w 0x22a434048d78306 0xf1c1a183790796 0x1a0c343867d118a 0x202c46a867e86f3))) (q (q (w 0x1a04283846306f2 0x23141de86830796 0xc1c31243798d12 0x1fe416c83009153) (w 0x23661b6839c918b 0x134246dc0c70509 0xcc246ec4e7049a 0x233446545938b26)) (q (w 0x22cc31248df8752 0x191c00a80fb1167 0x1fc446f48e18cfa 0xdc421c84450cfe) (w 0x1a2c343867d0686 0x38c0b948df8d06 0x23962b5868291c7 0x239e1d4846308dd))))))) (q (q (q (q (q (q (w 0x19dc31280f3115d 0x2144454855b0a4e 0x1a1c33e834308c6 0x19d434486810a0e) (w 0x1a2c47288df0d06 0x22be22988649153 0x1a1c33e88a90d22 0x11dc40c48a986f2)) (q (w 0x2066180888504aa 0x148c474c1ed0939 0x1a0440c868891d7 0x178c07e82849033) (w 0x5431281831106 0x19dc0a1814104aa 0x191c40c855b0a4e 0x1a0423186890a0e))) (q (q (w 0x19f41a188510252 0x181433f83490d0e 0xd0c1b8843908b2 0x237c34086870cfa) (w 0x22a4344868b11ca 0x239c33f46478d06 0x147c222840d0d06 0x191c34884e310ca)) (q (w 0x1a2c47288df0d02 0x404217464786f2 0xcc240cc4030816 0x159423743318b2a) (w 0xdc421c45958752 0x10342ca84451153 0x1a0c33f87f11196 0x1a2c343867d0686)))) (q (q (q (w 0x13da46fc6470d1e 0x239626784d704da 0x1d62473c84b0511 0x202c2ca47598692) (w 0x1114341867f10c6 0xd0c46f83710872 0x1a3c34586870cfa 0x159428845958c8e)) (q (w 0x178a288c49509f6 0x103420e840701f6 0x147c1f284388c8f 0x50c22148638956) (w 0x23b61a4875491bf 0x16542728863099d 0x23be3aa868a90c7 0x19fc46586810692))) (q (q (w 0x1a2433e843906da 0x1a0c2ca83eb07ce 0x133c255843891e3 0x1656478859507ca) (w 0x1a2c34084950eb1 0x1a2433e867f1196 0x133c23b88630d1e 0x18922cac59511e2)) (q (w 0x235c30247599182 0x2306222847290c7 0xaf246bc18302e5 0x157c2ad48f185ae) (w 0x235628388d491e7 0xe8247ac29f1115 0xa4c18948f7868a 0x11ee197847a91f3))))) (q (q (q (q (w 0x97a135c0bf04d5 0x6d40f1425f8372 0x13be24384ee83c7 0x13d2279c48709e5) (w 0xca41a744f5890e 0x9760dc825c869f 0xf4a103c1b7040d 0x6e413043d3865a)) (q (w 0xd36194834c84c3 0x96a278c48709e1 0x121c27b425b8372 0x1dbe195876e89ef) (w 0x126224dc4830935 0x120c24e44998906 0x12fe24284be893b 0x20e2117c30b045d))) (q (q (w 0x121c4184839865a 0x222624388889063 0x138242bc3eb10ad 0xc8c1b7447f88fe) (w 0x7f60d781fc86df 0xefa124c1b10491 0x6cc23c43bf864a 0x1386233879888f3)) (q (w 0x1de23ccc0fd1171 0x15ac43447798ad6 0x213e14f884e90d3 0xff213dc30704f5) (w 0x15bc23848b988c6 0x225e236889691f7 0x11ba233c46702e5 0x159c44c48fd8ad6)))) (q (q (q (w 0x23fe285855a9133 0x23f7c7b30fdd 0x15e400045778aee 0x62ba80008af3) (w 0x6fa2bac583037d 0x16d429541bf8b0a 0x14ae2db852a8b07 0x15fa2c2c5b30b49)) (q (w 0x16cc2c4457f8b66 0x62d880008b13 0x169a2c9c5b10b25 0x168c2be45a58b5a) (w 0x15de2d185768afb 0x162a198c5a30661 0x163c2bc458b8b1e 0x6d60da80148af3))) (q (q (w 0x520e2c1c50029 0x6dc00a41bb8376 0x6e60dc8014836f 0x520e1c1c30029) (w 0x199400a458f8c46 0x169e33680148b47 0x522d6c6690029 0x19bc00a45b18c06)) (q (w 0x562df80148b67 0x74a003c00703a5 0x440e9400d801a 0x74e32a81d28023) (w 0xc9e23e832708f1 0x222223cc6e90cc5 0x121c42b447d87c2 0x6ee19781ba8b6b)))))) (q (q (q (q (q (w 0x163a0e9c6e903a5 0x1bac2d1458f8c5e 0x169e37985a68b47 0x16c22d6c6ef0b59) (w 0x1bd42d945b18c1a 0x562e480148b67 0x22822dbc4ff0ed9 0x119444845bf88d6)) (q (w 0x180e0c688968b93 0x2352306c4fb1131 0x1c0dc462388d2 0x14242ad4655801a) (w 0x199616587a68cc7 0x135a2c6c5770b19 0x9ea334c4d107c2 0xd141ce427b81e6))) (q (q (w 0x19be14f830e8cdb 0x1fea374c0e50605 0x1db60068011000e 0x5da42bc2d90a8d) (w 0x4143fd488981e6 0x7a414148918206 0x4a41de843c9133 0x39444188a187f6)) (q (w 0x24061f0854491ab 0x1022481c0dd02e5 0x9043bb490581ba 0x241e26d85108eef) (w 0x1fea484c3bd07f1 0x17c20388c90186 0xf04485c439087a 0x243e294855a921b)))) (q (q (q (w 0xc7c18d8213047d 0x244e162831a9223 0x5da48ac4eb0a3d 0x14042ad491781ca) (w 0x150248dc6891233 0x4a42df491d89d6 0x248606688da923f 0x102a491c27109e5)) (q (w 0x248c2a34925805a 0x1a1c3b649238a82 0x249e0cb88fa8edb 0xd0a494c8d10d15) (w 0x49222ec45d08be 0x642bc445f83e6 0x167c1d0839d009e 0xfe41fe80b5077e))) (q (q (w 0xb9c11e876c8033 0x17043d8831b063e 0x5ec0cb81950cf2 0x164c2d08450816b) (w 0x1146172800c877f 0xe841ce804f06dd 0xe2e1c580a88b3f 0x168647080ff1165)) (q (w 0x1a3c2ad84fb0d11 0x22ce1a284088f63 0x1182470c3cb1215 0xc3a485c849027a) (w 0xcec485492b831e 0xf2c2ca83770672 0x24b610782069217 0x212205ac0b50c09))))) (q (q (q (q (w 0x404435492f827a 0x24ce1bb843e9263 0xddc22049358286 0x9ac09149378286) (w 0x24ee21a82bc9273 0xafa49ec3a908e9 0xdb4477493f85b2 0x1a0434483490872)) (q (w 0x250609f82bc91df 0xcec26984610b6a 0x19dc2ca82550672 0x24a24a1c6910a4e) (w 0x23bc4058945888a 0x251e0c1862491df 0x1a241a4890911dd 0x202c34087b10aa2))) (q (q (w 0xb8c05a847491df 0xea43b384d90a8a 0x14a433b868f0d16 0x1ec434685250d22) (w 0x3fc3368404816b 0x10e40a0836d0ff6 0x24d434583a9087a 0x19b6134825c880b)) (q (w 0x10223b3c2c3057e 0x12e41a189498696 0x149434886870cfa 0x19dc49a87fb081a) (w 0x3fc491868d0a52 0x10141e683c10ff6 0x2d4206841d0bc6 0x14a43488677126a)))) (q (q (q (w 0x1ec4347868d0a4a 0x119c31240b591de 0xd7420580dd0b42 0x10e402f81290b2a) (w 0x2d41e588e1087a 0x4bc46b40b591de 0x103420380dd0c4a 0x181434583a908de)) (q (w 0x1a3434883cb08b6 0x101622285290a4e 0x1a2c1d4894708e5 0x1494348845b0c0a) (w 0x1ec405a84450d1a 0x178c14c860c8b43 0x230c1a28403084a 0xcec34488e508ee))) (q (q (w 0x1a1c4a186750b2a 0x230e34583cb0d1e 0xea422288cd0805 0x50c46c8848919b) (w 0xd2c49486470ff6 0x230c22988cd068a 0x16841e5868b0752 0x2d422284050cee)) (q (w 0x1ec434786870cfa 0x4ec15f40b591de 0xf4a2d0c205080b 0x49a323c43f0196) (w 0x2ee18d81250176 0x1ec616a8201057d 0xa0a461c0dd02ed 0x2d434148cd84aa)))))))) (q (q (q (q (q (q (q (w 0x235e2278472816b 0x236622c84550685 0x1f32477c3a908e5 0xdf42ccc59f0b32) (w 0xea447684110692 0xea4345459f87b2 0x250e206851e9253 0xd0a4a3c53f057d)) (q (w 0x81a4a5c423083e 0x103c237494d80ba 0x10a41a1494f888e 0x1d5a4a8c42b0853) (w 0x147a3abc3e5071a 0x191c21c495389ea 0x255625c83428c8f 0x24a443149578a8e))) (q (q (w 0x5da431c44508b6 0x10f2087c097021e 0x246c34649298272 0x256617685469237) (w 0x151a4adc4ed0a39 0x15124aec4bb05c2 0x191a4afc4ed05ba 0x1a0448a88ed06da)) (q (w 0x2d434186890d16 0xad425949618d22 0xdc443684b90a8e 0xafc064825c92c7) (w 0x128c29d89658576 0x25a624b852292cf 0x24344b1896b8686 0x25744af876d12c2)))) (q (q (q (w 0x11ec05a86870cfa 0x149434885290cee 0x189434188630d1a 0x1a3448d85250d22) (w 0x243607288b890c7 0x178c21589630851 0x1a2423d8349121a 0x2d4343867d0d02)) (q (w 0x11ec4b14429881a 0x19f4214894b12c3 0x10344a280b50d0e 0x14a4348867710c6) (w 0x189448d85510a4a 0x13d2214c68d0d06 0xbc42a3467784e2 0x10409248638976))) (q (q (w 0x1a0428386889237 0x108c1e58594928b 0x1a24283868112db 0x100a4b7c0b50852) (w 0x147a4b8c59506be 0xf2c4b8497389ce 0x2244284867492e3 0xf2c48584070d12)) (q (w 0xf4426b489191c2 0x25bc448894491c3 0xde445748918852 0x251233ec6870cfa) (w 0x25c44a246878846 0x138c33e86870a36 0x19f605a84291122 0x2192343c19b11f5))))) (q (q (q (q (w 0xe244a5489188ae 0xe341a143898796 0x251612a82bc9217 0x25b6214896d0169) (w 0x10ac2f1890d0c49 0x1a0c484840d0b2a 0x1a241a4840d0cfa 0x25b43408429016a)) (q (w 0x24264a780188b2b 0x2242486c3650a39 0x22a1c4c94b0712 0x15f400d819d031e) (w 0xc9c2d4848f08e6 0x23b41d0804f0916 0x14da027c3490752 0x11cc26c817b1226))) (q (q (w 0x13c25b86790a3e 0x2344208840f0b32 0x1a141d486890692 0x124c34884c10cf6) (w 0x2422027c9710d02 0x13c34483490b3e 0x25c4340868b0752 0x1304322867b0d0a)) (q (w 0x1a0c33e85230d22 0x161c05a84290b2a 0x13e05a84290b2a 0x233a045c2d50631) (w 0x7c424e40b584aa 0x12de25d85428853 0x14de229891d0685 0x15f61da819508e5)))) (q (q (q (w 0x11a027c04f0cfd 0x33a2cac31f03de 0x136c3e540d381a6 0x167e16c82ba8b33) (w 0xc6a322c1a30635 0x50c451467985b2 0xf3c08184068cf7 0x139627284ce8cfb)) (q (w 0x2462342c2590585 0xf4449447cb8a4a 0x242643485c09123 0x147a489c2e502bd) (w 0x13a42a2491989da 0x13c2b5868a923b 0xb5c180404f8d06 0x25b645b86049253))) (q (q (w 0x14744b7c3e709e9 0x25d6138851c92e3 0x24224bbc44f0a65 0x153c4b6817b0346) (w 0xc6c484c17b009e 0x18124b6c40d0d06 0x11bc4bcc44f1252 0x10342a7867f0752)) (q (w 0x25b6341896d009e 0x1a2a4bdc1e9047d 0x11ca4b6c69112da 0x60c2e0897d876a) (w 0xb5c3b68605047a 0x153c312830105a6 0xc6c4bc831f0426 0x11c22e0c68b009e)))))) (q (q (q (q (q (w 0xea433f476d8a9e 0x5ec027854f08e6 0x1a4434185c10d16 0x1a3c20e890892f3) (w 0x83411f81f10a46 0xc0418c813f057e 0x68c0d089290bc6 0x17044bc844f0c0a)) (q (w 0x1a0c348868b009e 0x66423945c192da 0x22ac21e45e3876a 0x1a2e455843e8c0b) (w 0x23ea348c1f7043d 0xa7c3544909889e 0x23de47b84089253 0x11d24b6c05d036d))) (q (q (w 0x149c34949798326 0x2606044817492ff 0x15d24c1c2310621 0x6fa4c2c227045a) (w 0x243a4c3c227045a 0x9a4161490f8a02 0x343254989857e 0xafa4c5c6a10022)) (q (w 0x1c4c5498d827e 0xf9c1ee84ce9317 0x26461348544931f 0x264e21f80cb0871) (w 0x262a4cac4690031 0x63c313498b8d42 0x26660c18626932f 0xaf24cdc2e50635)))) (q (q (q (w 0xb944c5499d84b2 0x154c47e499f85d2 0x192c3c688e08aa7 0x32415d48e18d2e) (w 0x109c2f948fd857e 0x18024d0c2930f8e 0x114c21e49a3832a 0x269e0ea8220934b)) (q (w 0x12324d4c0c30885 0xf9421e49ab8926 0x3140dc49ad8686 0x10fc1ef890a935f) (w 0x9b412d490b8886 0xd324d8c4d7099e 0xd36205840706ba 0xf2c26b49b3879a))) (q (q (w 0x133c13684d6936b 0x82440a49b78796 0x26dc12d84d6902b 0x21444d649b98796) (w 0x26864d0869c935b 0xafc16182d304b9 0x26f61c984be9377 0xa124dfc3450921)) (q (w 0xa240f081c904be 0x270e11887a69383 0x1cda4e2c2330b89 0x16242ba49c7900a) (w 0x27260ec848e8b13 0x272e1b2835f0811 0x8824e6c4370815 0x14f433b49cf80fa))))) (q (q (q (q (w 0x10fc1c984b28cef 0x86c25f49d186e2 0x2756118821e93a7 0x10fa4dfc1d9137d) (w 0x275e46f83d307be 0x1c824ecc3df07a5 0xf1c4d249db83b2 0x39c2b949dd8686)) (q (w 0x12cc158825a8ae7 0x15042a1838704d2 0xac425949df8972 0x27862a085430862) (w 0x277c196890d0685 0x138c26884cf019a 0x278412d490d931e 0x33448681d1090a))) (q (q (w 0x147c27184d1099e 0x157c45e490d89c6 0x1b2431186d293bf 0x1cf24f0c9d50d96) (w 0x1fba4f1c6a5104a 0x1f41a481830756 0x18642e9863d0e7a 0x1fbe38287150e46)) (q (w 0x279603e80890b79 0x279431880790b95 0x279e43e843e93cb 0x27923f8c7f1009d) (w 0x25e24f3c07513ce 0x17a430588670752 0x25e620689d50d9a 0x183c433818f116d)))) (q (q (q (w 0x1bf431886c90e16 0x11c24bcc40d12f2 0x1e5c2f949e990ce 0x11144f4869d0c6a) (w 0x1b40af839902f6 0x103421380d912f2 0x3341de89e1104e 0x279c0e4840d09a2)) (q (w 0xd0c24e81f303e2 0x133c196898f06ca 0x8e410f40d98906 0x1fe43f889e701b2) (w 0xd0c24e81f303e2 0x133c196898f06ca 0x1fc44f389e30906 0xcb44c783430ff2))) (q (q (w 0x7c40f98483099e 0xdc42518365093a 0x7dc15b82b10632 0xcb44c78343121a) (w 0x72412d81f10906 0x133c0668365093a 0x15ac49e40d989a2 0xc24182862692f3)) (q (w 0x278e044817693c3 0xd0a4edc9db0d39 0xcb44c7836513a2 0x1e824f3c483099e) (w 0x1b342af82d10462 0x1c8c31a87290c26 0x27a611887fe8f43 0x1a6438186c903b2))))))) (q (q (q (q (q (q (w 0x27ae3d989790c62 0x27ac3a488b70c31 0x2ac03a87a110ce 0xfea0d5c7b30356) (w 0xde23d9c0f30a16 0x4fc25983970356 0x103448683710796 0x133c06681c904b6)) (q (w 0x27ac3f741ab89a2 0x4744f280dd0f42 0xe5c1bc842d015e 0x4fc25987f904d6) (w 0x6ac206890d06e2 0x72412d82b30632 0x3644f384d1019a 0xd0c24e81f303e2))) (q (q (w 0x120c267832d131e 0x6ae26783cb06ca 0x1b34315818d0b8d 0x18ec311863086f3) (w 0x2bc1bc87870c66 0xdc41e584b3072e 0x10341de81ab02f6 0x279c159831903e6)) (q (w 0x134406681c904b6 0xd0c06c849d03e2 0x133c196898f06ca 0x183a06cc51d0906) (w 0x6ae3588631025e 0x1af431e812f0c31 0x1c2c45b860e872f 0x72415b825a8f43)))) (q (q (q (w 0xe3c24e890b0966 0xedc28e880506e2 0x133c1b080cd065a 0x133a06cc0d909a2) (w 0x8c4364438f8796 0x36606c851e8fdf 0x234a433c9d3057d 0x22431548d38a4e)) (q (w 0x1c2d3490b8d92 0x424f3c735001a 0x1c32749eb8c72 0x163a4f6c6b9001a) (w 0x27ac31c800d000e 0x27be4c5830713d7 0x1d624f6c01113d9 0xfac279475993c2))) (q (q (w 0x27c62a389e18a86 0x1c00680110ca5 0xef431149f38da2 0x27de066844293eb) (w 0x1ab24fcc3ab08e5 0xd24365477b8ef6 0x27844ae49fb8da6 0x25924f0c2e10976)) (q (w 0x20fc27949fd85c2 0x27fe01f811e907f 0x1c12278c83f09e1 0x1b5241fc3ab076a) (w 0x1e243bd4a018c1a 0x1de620e87788ef7 0x1a023c4c3cf0699 0x150a501c69b060a))))) (q (q (q (q (w 0x1f41d04a0589c6 0x281e2ac8349075a 0x1db2504c3490d31 0xe44039476d8ab2) (w 0x22921c8c0a7015a 0x22962ac854f0326 0x27ac505c2d30635 0x1db620a876c941b)) (q (w 0x22e2507c0e71171 0x50415e4a11882a 0x101c46481069427 0x147c1b288e8942b) (w 0xcec4754a178a3a 0x23ae50b84f507ce 0xddc50cc13d087d 0xf2c263863e9437))) (q (q (w 0x40414287f3077a 0x1fce2ee852d0c66 0xee61dc83390775 0x26321ddc043023d) (w 0xb6418c498d85c6 0x287e22d81a6943b 0x288627682dd0a85 0x1512511c13f0879)) (q (w 0x149c3214a2585de 0x148c3204a278c52 0x1a0a514c40d0826 0x105c2f9480b9016) (w 0x10543934a2b8826 0x17c2515ca2b0bfa 0x97a516c70d083a 0x9b42658a2f819a)))) (q (q (q (w 0x28ac51687189463 0x1ff63fe87a49457 0x28b6201835f1195 0xa2414180c504bd) (w 0xba417289ea9467 0x238e0be88e2946b 0x28aa51bc3491171 0x10f251cc40d0a46)) (q (w 0x6f40fe4a3b888a 0x166c2ce85930b16 0x11bc02a844b06de 0x156c10f8527129e) (w 0xe7c1d08323068e 0x1561d4856b08ca 0x18d20dec2d70635 0x6763c385bd033a))) (q (q (w 0x162e35283a90d31 0x262a2c9c12f02e9 0xaba2cec23b047a 0x49a166c2cd025e) (w 0x22434c478781aa 0xb240cb8310929f 0x28f64a887869317 0x23a233bc3eb0ced)) (q (w 0x6741bc44838906 0xde60d0899a833b 0x1992474c1a5114d 0x4432a45638ac6) (w 0x16662ae85988cab 0x1702332c46b0f65 0x11ac44445c1904e 0x222618589a08f67)))))) (q (q (q (q (q (w 0x23ba4bcc46512f1 0x7344f048ef8ad6 0x21fe2aa887e9343 0x23923bec0090ef9) (w 0xbf44ea48e58cb2 0x27864028a1693ab 0x28f2484c1971211 0x15744434a1783a2)) (q (w 0x221e2b5855a8abb 0x87a51ec5670cdd 0xbec47c4a3f85fa 0xbe617c88d285f7) (w 0xfe2235c46b122d 0x159c23a48d388d2 0x245e42089ac91f3 0x23a4d6c2fd0ee5))) (q (q (w 0x1952046c08d0006 0xc1c3d9408f83a6 0x23be23288ee8cab 0x15724b1c45712c5) (w 0x1194443455d8a4a 0x28f60cd8a3c88cb 0x26b24b0c45712c1 0x141c4ca49ad8ada)) (q (w 0x290623189de932b 0x290e39481830c3d 0x13424f6c6b913d9 0x2492268c66909ee) (w 0x140a244f78052 0x153c45b41458006 0xb9c18c46698ab2 0x1c2c1d585d8924b)))) (q (q (q (w 0x16ec1d5860e948b 0x97c00281e0948f 0x234e1a488d29493 0x292e38583490e85) (w 0x25de2aa854f12ed 0x293600681d30369 0x22d2527c3a90741 0x28da45ac5590aae)) (q (w 0xea431a4a378aae 0x1d0c24a874e94a3 0x2956150830094a7 0x1bf252bc1e91465) (w 0xc6a52cc5cf075a 0x442d94a5b82f6 0x297639b8007001a 0x136e38b84db0e35))) (q (q (w 0x101a52fc45b0a89 0x205c4bb4a6187c2 0x69a531c6350c7e 0x30c15e4a65829e) (w 0x1fec184858e94cf 0x29ae080828494d3 0x298e3218a630c01 0x100a536c4130c69)) (q (w 0x105c45a4a6f8862 0x2d40f488cc882f 0x3400881ba916b 0x23a538c481000e) (w 0x440da4a738496 0x29de0e9800d14eb 0xaf253cc3e109e9 0x26524fbc14113ee))))) (q (q (q (q (w 0xf2c46449958692 0x4b4095857894f7 0x29fe22788ee94fb 0x15f2540c13f087d) (w 0x28322bec5590a9e 0x283618f823d0476 0x101a541c23d13d5 0x205c20986330fe6)) (q (w 0x14b42ab88eb0c82 0x92c120840d0c72 0x295431482550c7e 0x24da3f9c7590502) (w 0x147c27a883907d6 0x104c3208a550c52 0x3f4080858f0c66 0x95412587f30512))) (q (q (w 0x1d64404840d0a5a 0x18d42ee8a550c52 0x8140a182c28fe7 0x1fcc14280fd0b1e) (w 0x18a42ee87591012 0x28342de47f394aa 0x65c315817b032a 0x153c49bc471032b)) (q (w 0xddc46f4a858ab2 0x153c3f98936950f 0x18d452a86290ab2 0x24de47786308fe7) (w 0xb0c53982df057d 0x180445d87f89513 0x295431485dd0fe6 0x2a2e23d84b28fe7)))) (q (q (q (w 0x18f42ac854f0bc5 0x8ec11e8a728bc7 0x16f40d18317151b 0x1fe431c82d70bc6) (w 0x2a3e52a86290eb2 0x4143b6c76d0c65 0x29cc0ee8a918512 0x18e4546831905aa)) (q (w 0x64c52a86290eb2 0x2a4e3f986350c02 0x2a4c2bec57d0b79 0x1fcc31a8a8f0c02) (w 0x16f2547c7f90c7a 0xb5c18e85e30346 0x1c0ee82829527 0x1d6415d82d305aa))) (q (q (w 0x163c31c8a550c52 0x2a3e3fc858f151e 0xae454685e30b79 0x18a43ac82d70276) (w 0x178e3fc863914aa 0x18a43ac8a8d0af9 0x2a5631e863914aa 0x18a454a81430571)) (q (w 0x178c30087f914aa 0x2a563f98635151e 0x2a5418a8a0d0af9 0x295431485e30c02) (w 0x1fe431e87f30c6a 0xdd44a54315951e 0xa2423d81090966 0x147c28e81ed119a))))))))) (q (q (q (q (q (q (q (q (w 0x25da2bec00f0006 0x2294320857d09b2 0xb4c4f58639096a 0x1d6452a862905aa) (w 0x14d408687f9058a 0x2a3c2aa854f058a 0x12d63f986350c02 0xc6229ac2550575)) (q (w 0x2a4c18a87f9096a 0x18d452a8629062a 0xae218ac7f90fe6 0x1db215cc2d7026e) (w 0x18040c982850206 0x1d6418a82530572 0x1fcc31a8a550c52 0x105433442b98ff2))) (q (q (w 0x64c14281030c66 0x94c3fc82d70c02 0xc5652a86290eb2 0x18a43ac82531425) (w 0x1fcc31a831514aa 0x64c0de8600862b 0x1fe452a862902f6 0x15f60188288896b)) (q (w 0x954466802f0509 0x77453982848bc7 0x163c5488669805e 0x18a43ac82050402) (w 0xc5425a863914aa 0xae631a87f30572 0x147c18ac3650851 0x18a43fc82d50632)))) (q (q (q (w 0xd9428f442994aa 0x21323b6c49d096b 0x101c20587e306ba 0x13de1e584f68fe7) (w 0x2296004800f0b1d 0x25de27583e50a3d 0x23f4452863908a5 0x18a2509ca550c52)) (q (w 0x2a162228a55150a 0x2a14547c45b0c01 0xc6c3fc4a91881a 0x3f40914a93829e) (w 0x100c31984150bba 0x180454281430b1e 0x148c1af83691526 0x2f421988fd1522))) (q (q (w 0x18a415f82bb0496 0x2f6509875914aa 0x18d2509ca8d034d 0x12ec53940bd817a) (w 0x148c25c8343092e 0x229415d87590c72 0x151c2a284eb11fa 0x2a1652a8629017a)) (q (w 0x1fe418d8a130631 0x1d6415d86390856 0x18e44aa8a550c52 0x151427588fd114a) (w 0x295431480bd0a8e 0x2954314898d150a 0xb5c20240bd918a 0x18d415c844f0c02))))) (q (q (q (q (w 0x190c3fc8a550c52 0x13d2202c58f017a 0xa0a452c2550496 0x25bc45281cd0cd2) (w 0x10142f1851d07ce 0x1d6452a86290c72 0x113c15c4405817a 0xc6416b86010c6a)) (q (w 0x1fe421489eb03e2 0x14644f082830496 0x190c52a86290eb2 0x10f215cc405017a) (w 0x13d4159867707c2 0x2334202c2830632 0x18a40e481ed03e2 0x148c28f80bd14aa))) (q (q (w 0x10a615c87590ff2 0x127228cc1430b1d 0x27ac3ec88a50676 0x147c29184291006) (w 0x295431482b90ff2 0x23aa05ec0bd0eb2 0x2954314863905a6 0xa1406182c28573)) (q (w 0x18a405e842984a6 0x1d6205ec75914aa 0x10a652a86290852 0xa0c142802f0a31) (w 0x18a416184290eb2 0x2f4531442994aa 0x9543fc88c505ae 0x1d6452a86290852)))) (q (q (q (w 0x29441d04519858a 0x100c31889e5068a 0x189453686330ab2 0x29543148639151a) (w 0x18f405e86410eb2 0x14441de8319081a 0x19042ab8555098e 0x146429a863f017a)) (q (w 0x90452a86290eb2 0x10a6315863d0852 0x1fe2263c2330b79 0x10a631d84290616) (w 0x1941bf83570f5d 0x25404b83a1073e 0x79431889e514a2 0x5ec0a78a730c02))) (q (q (w 0x151431285bd1342 0x28741128a8d0636 0x18dc310862d0c72 0x137426f84d90ab2) (w 0x205c15d82bf0c82 0x2f429a863f0852 0x295431487590a32 0x163a032c63d0ff2)) (q (w 0xa0c142802f0186 0x2954314805d056e 0x163a04bc0650eb2 0x18a4142802f040a) (w 0x1d64141806514aa 0xae420b8640805f 0x18cc25688850c62 0x202408180c70bba)))))) (q (q (q (q (q (w 0x1fe4462863b005e 0xa0c14282bd01ba 0x1943ac8a550c52 0x2a344bd402f812e) (w 0xac43fc8319041a 0x4145038632812f 0x8142c7863b0c62 0x189431e80970512)) (q (w 0xc6454685bd04a6 0x18e401780650562 0x1fe43ac8a550c52 0x1960818284805f) (w 0x283204bc3bd1475 0x25c429140bd834a 0xae6280863a83cb 0x65616b81950c01))) (q (q (w 0x621abc3490c61 0x65449b40198692 0xb643218635089e 0x65631e82d70c02) (w 0x25bc27a83e11191 0x105e16e82bc86ff 0x10a602e80611091 0x17d400680110bc1)) (q (w 0x6da26ec5f5000e 0x55226fc011000e 0x1c04008800d000e 0x1c0c0ec86988a33) (w 0x9be137804e8ab3 0x20322fac4e30a39 0xb642a146258a52 0x1ebe284873e8c5b)))) (q (q (q (w 0x200e07980e30be1 0x3400880070cc1 0x205e52a882a901b 0x200c2f280e50d35) (w 0x6140c485ce9007 0x203638f880c830b 0x3400880070b45 0xb9c18d482b8e5a)) (q (w 0x23f600889e6918b 0x24de35481d90e81 0xf2c42887f30879 0xd7c1b2875092ab) (w 0xd6c1b0875092df 0x25ee23683a292e3 0xaba4efca5513bd 0x80429a42af94aa))) (q (q (w 0x16ac193848c93cf 0x284e122827e940f 0x28ee07d80ff036d 0x1ffa528c0890df9) (w 0x1fdc3924a638112 0xc240174a6d8e52 0x2a4652a855a950b 0x2a4e38d8a5f0c21)) (q (w 0x2a56282850b0e2d 0x1b5254bc8270ab5 0x2392422c8450472 0x2a66197832d066e) (w 0x253625989631299 0xc7254dc25509a5 0xd241d04a9d8476 0x2a8603c8174953f))))) (q (q (q (q (w 0x7f2198c4470661 0x111c2cb404d809a 0x13411041fd8896 0x112c198404d843a) (w 0x112e0fc821c8663 0xa3e14b828f0af5 0x20d22bdc2050fad 0x236c26b47d787a2)) (q (w 0x15e40fe48db84ae 0x2a8e1b685c883fb 0xf4426a84b10885 0x135609985708963) (w 0x2a42552c12f0c21 0x29544954aa78a4e 0x2aa652a8a969257 0x1972555c18f0e19))) (q (q (w 0x13842f84aad85d2 0x2ac60d0831e955f 0x15c2556c2e51559 0x29541664ab381de) (w 0x15bc18842cd8a4e 0x2ade2b68312956b 0x2a424c5c56f1315 0x14a45484ab98ade)) (q (w 0x2af62948aa89577 0x1512312ca550c49 0x14a438b4abf89c6 0x198e52a86629583) (w 0x12422b1c2310ac5 0x15fc07b8021064e 0x90c12289850b0a 0x76413c827d102e)))) (q (q (q (w 0x295413c402194aa 0x91604486fa81ef 0x22f2248c13109a9 0x29543868561104e) (w 0x1c4a26ac6b30e36 0x135634d84d50a12 0x24aa074c0e91565 0x84186457f8ade)) (q (w 0x14242b78a55147a 0x1c3c38c87bd0afe 0x1a6c365870d0cb6 0x123423b890c8043) (w 0x764271851d0926 0x198a2bfc69b0a12 0x1a6c386856f104e 0x198e11887148b0b))) (q (q (w 0x10ac4a884b9115d 0xc3414985870be2 0x161429487170cc6 0x295437187110042) (w 0x1354340869b0d66 0x8638686cb0ade 0x1c4a186c18f0c65 0x1e0c55c40218042)) (q (w 0x1acc413870d0d96 0x1c4c0ec85b68b0b 0x1a6c38c85850546 0x1b2c35980210d02) (w 0x16de22d8abe8b0b 0x29542db8a950ab5 0xb14386856f104e 0x1c5a2dbc2c90c22))))))) (q (q (q (q (q (q (w 0x16dc2948a9309c6 0x8416282c90b0a 0x14b434d86b30d96 0x5c4319402189aa) (w 0x16de24a87148b0b 0x1aca2f8c327091a 0x159c3c188271522 0x1c52331c70d0e32)) (q (w 0x1fc319422b8456 0x16942d7847e8f7b 0x144c28b83270832 0x1c642968567091a) (w 0x18ca121c24303b2 0x1ef411588130106 0x1c3c3708223043a 0x1c6414b8a550cb6))) (q (q (w 0x16dc154824303b2 0x135438687830a52 0x1a6c38c86b30d02 0x7643c180f68487) (w 0x90c35986810d36 0xa3c50340f78cc6 0x1c3c10e822b0487 0x8ae0ec8a550cb6)) (q (w 0x3dc11581f90485 0x196c38781d90b6e 0x1e0c38c86810d36 0x3de35986630a52) (w 0x1c4a0fcc5c90df5 0xdb40fc40f781ee 0x10fc29f831883f3 0x88411281f91516)))) (q (q (q (w 0x9fc094858503ee 0x1c5c1238625055a 0x295428481d90afe 0x8438987150d36) (w 0x1acc34084d50e1a 0x1fc2bb402181ee 0x26ac2fa41f98106 0x243423b871303b2)) (q (w 0x842a885290e2e 0x1a0434d86b301ee 0x82c225402189aa 0x13042f840f794aa) (w 0x8ae066825a8417 0x295428488870e29 0x1c34413869b0d66 0x16ac10542438e26))) (q (q (w 0x76407b8279051e 0x1a6c52a865b0e1e 0x154434087130e2e 0x90c29480210546) (w 0xd9422940f78d66 0x1c6455f85870bea 0x90c294871701ee 0x1b8c3888021058a)) (q (w 0x18ca010c4d50d66 0xb2c4e140f79006 0x934467420b8ade 0x96e52a890e8487) (w 0x1acc34085630e29 0x23aa13cc6cb0e36 0x9e2147c9e104da 0x9e638686cb061a))))) (q (q (q (q (w 0xa5e2b787a70d65 0x1e92151c4f90e2d 0xc542fa42a981f2 0xd9422e42ad8b0e) (w 0xc562c385f5157e 0x1db2225c90f0e2d 0x112a23fc95b09da 0x2243194315862a)) (q (w 0x2ae418882a5043e 0x8c42b78a550f02 0x112e37d87150d02 0xb1416483150c21) (w 0x1c4c118844b052e 0x1b8c38886810e2a 0xa5e2b786b314aa 0xa5a18ac44511dd))) (q (q (w 0x9e4365870d104e 0x9e6365870d061a 0x191a14bc0dd0511 0x112e275830d8942) (w 0x12363658aab0c65 0xc6c18f823d1559 0xa5418744d584f2 0x161614a86068aff)) (q (w 0x104c38483ab0fcd 0x140c3a545a588e2 0x163412444fd89fa 0x9601281228493) (w 0x4d22c6c13f1511 0x92209ac0010b02 0x1d7205bc1b1016e 0x10409141b18692)))) (q (q (q (w 0x16062df86aa8493 0x16be26584cd01b1 0x22e213dc50b04f5 0x5da1a3c3470822) (w 0x1046315804f1216 0x169423884130bad 0x1874523878a8b6f 0x1d3c522878a8be3)) (q (w 0x16de2db85f1089e 0x174a023c369008d 0x17c641f85cb0752 0x229232dc97d0c79) (w 0x157c391466387d6 0x142c28386a28dc3 0x1c3e14988708dc7 0x14741f283650859))) (q (q (w 0x25e435247118a3e 0x253c313475d8d32 0x1e0e4bc86c88edb 0x1ef641089290bc9) (w 0x1f9e41088470bd1 0xfc440180e70bb9 0x205e07289e29027 0x137e0e9800d09bd)) (q (w 0x1dca410c41310d1 0x196439a4773852a 0x211e39a88fc907f 0x1a52443c6550d49) (w 0x24a648588fd8caa 0x11d2495c93d0c79 0x12a4220494f8be2 0x151415e854708fa)))))) (q (q (q (q (q (w 0x110622d82e3027e 0x24a4315447d931a 0x256e0da82829253 0x242a4c2c0dd13c5) (w 0xfbc13549ab8462 0x1134224859687df 0x189c2bf86409387 0x9601281e0940f)) (q (w 0x27224d3c9a70511 0x2242c94a458692 0x5dc06e89a68b27 0x21be437860e948f) (w 0xc4a51fc1f7147d 0x2a260c7856f05fe 0x592548c1ff057d 0x1040534a9380d6))) (q (q (w 0x345398416952b 0x50c0a081549557 0x15bc17f881e955b 0x149c35e481f831e) (w 0x14a43834ab38e92 0x2a4e1788a929573 0x2b0e3a488bd0d79 0x115622a80d702c1)) (q (w 0x2b1606a82ef02c5 0x298a563c1b912b5 0x24dc5314ac983b2 0x279e17089e69597) (w 0x2a22b4c5690ee5 0x229428f477380ce 0x2b36020811c914b 0x1c621cac3950151)))) (q (q (q (w 0x18ea151c4fd0546 0x104c28b44fd8a12 0x6c2567c56f052a 0x94415e41b18a16) (w 0x16162c2861c95a3 0x2b4e34c82950e11 0x1b8c38985090d35 0x1c00885b095ab)) (q (w 0x65c55a4ad7801a 0xbc417789ec956b 0x1c4c281873e95b3 0xbf418848019002) (w 0x2b7622d854695b7 0x3400380110b59 0x641ea83f895bf 0xd2420983a911a2))) (q (q (w 0xbd410c81608033 0x2b8648a896a91a3 0x182a571c4e70a39 0x14a43564ae58306) (w 0x2ba609d865295cf 0x189a575c20d09bd 0x1a8a576c63f0a0a 0x1a9a577c5050a02)) (q (w 0x9fa3d7caef0f5e 0x104c45c4af181e6 0x6342dd4af38692 0x230442b4af58306) (w 0x5d4263863c95ef 0x15843a444c78442 0x290c3214af98ad6 0x40449c8a6a95f7))))) (q (q (q (q (w 0x7240e6823e9273 0x2bd44d185bc95fb 0x1ac404486289347 0x27164e286bc95ff) (w 0x1c6c3088a7f0df5 0x18fa580c1010e2a 0x13f43134b038a52 0x27b4293867289fb)) (q (w 0x14a4293874c960b 0x1b0c29286be8e9b 0x6342e5474d8e9a 0x225c2e74b078c62) (w 0x4a4348893e912f 0x2084319469182ea 0x208631e86410b7a 0x16ea584c17f0c25))) (q (q (w 0xe5c11985c5025e 0x2c364f281749617 0x2c3e38582cd0c1d 0x16dc552caa50d65) (w 0xddc0e045b782ea 0xb5454e4b118656 0x2c5608c82889627 0x2c5e2fc819b0da9)) (q (w 0x2c660c781890bd1 0x2c6e0c7819b0bb9 0x1372177c2ef13e5 0x6340c485b90476) (w 0x6240c185da963b 0x17740c98600963f 0x1cc456f4b21963e 0x2c8e0d5817295bf)))) (q (q (q (w 0x176c2f785930bcd 0x1bec55289808b27 0x2c9e4f18704964b 0x1c52594c08908d5) (w 0x1c22595c6fb127a 0x18c2596c5ef083a 0x1074360492b9256 0x2cc626f859e965f)) (q (w 0x2cce2ff841d0e9d 0x1872597cb2f0bcd 0x113c3854b35889e 0x8ec56f4b378c1e) (w 0x2cd659a874e9673 0x2a862e68aa10c65 0x8f459dc1a3063d 0x7c446681e4967b))) (q (q (w 0xa2259fc1c903d2 0x6642ee428f851e 0x6242dc4199831a 0x183a5a0c1990b7a) (w 0x18625a1c5ef0326 0x28ca0c9c5f90326 0x4c40fe4b458fda 0x5cc1d8807f0106)) (q (w 0x195c37f870502ee 0x271c0474b478dba 0x2a760d18a9c9693 0x5ca5a5c2e5108d) (w 0x62446a48a19142 0x2cf441148d59156 0x19161768644969b 0x1c0a3f2c08f0fc9)))))))) (q (q (q (q (q (q (q (w 0x2a142838189102e 0x10b624b842c902f 0x2d3e2fa8587131e 0x30c34284ad1109) (w 0x2d4e0848b519242 0x2d5612a85e3050a 0x2c8e54289e31645 0x23525abc94f0c8a)) (q (w 0x205c54284150312 0x85c56e81a6902f 0x235618d83190476 0x26a256eca8d119d) (w 0xa140ee81091242 0xf440844b598506 0xa0c14284d703ba 0x514481834c96b7))) (q (q (w 0x110c21c8129029e 0x70c08288e69207 0x2184481832b06ee 0x239e1e58659011e) (w 0xa2420580330699 0x2d7644084429207 0x43a472c98f11c9 0x11d40d185cd0466)) (q (w 0x2241d488610c22 0x1bec38a865d059a 0x239c0c4871b0d66 0x233c120824d04ae) (w 0x43e0c48817150a 0x1bec38a8a2b1279 0x2d6c2558b5891cf 0x147c216851c96b3)))) (q (q (q (w 0x10e2216c3c71462 0x4342168aa31182 0x1bec1d480890312 0x6245ac88e7102e) (w 0x205c086810f0e2a 0x40c5888b5c885b 0xf2c48180dd020a 0x43c2168a851183)) (q (w 0x68c26a410f8312 0xc6411e81a6885b 0x71c0e482f70636 0x239e1748a9c89ab) (w 0x135611e8b3b09a9 0x68c18d82e51499 0x13ec3604a4d91ce 0xcfc2174a9d8d76))) (q (q (w 0x2d44608b549547 0x2d6612a82849183 0x43454288c1021d 0xb9418c410f8312) (w 0x734488823f034e 0x2d7e0c48b2296b7 0x1cfa5b0c9e31659 0x11425b1c4f909f6)) (q (w 0x278c380445185d2 0x2d9e280874a96cb 0x4345ad81a316bd 0xa043f6831b01ba) (w 0x233c08780c504be 0x2014147828496bf 0x1d3c166861c96d3 0x2d7c1444b6b8d82))))) (q (q (q (q (w 0x1c4c26d851096db 0x136e38c8a2b0e2a 0x2dbe3a4855d0e89 0x11c423a83a9166d) (w 0x2245878afe966f 0x68c1128a850442 0x904134831b0632 0x253a587cb5b050a)) (q (w 0x2dbc59a4b5b8312 0x1c2a5b8c471166e 0x2dc25b9c7070aba 0x2c3c0038b5b11ce) (w 0x10341ee842f067a 0xcc26d884b0812 0x2a145b681d503c2 0x205c0878b5f16d2))) (q (q (w 0x1c2a26dc10d0312 0x2c9c1d486b1168e 0x2c3e542847108ea 0x2d1e5968089149d) (w 0x111c2b883a70f99 0x1bb4333872f0e0a 0x1c2a1d3c3810e92 0x1bfc32b86dd03fa)) (q (w 0x7f61d383a90762 0xe9e3a3893d0e11 0x4cc361855d0d7d 0x3840fe807f02ea) (w 0x2c3c23a847101be 0xe9e0c48a85074e 0x248414480331381 0x72c47583a6888f)))) (q (q (q (w 0x136c08781c91466 0x27044908406874f 0x175c03c817701ba 0x7740f68a390a46) (w 0x135420681c91466 0x136c1d3841d150a 0xe9e0878189021a 0x136e5b18b670e81)) (q (w 0x22e5398a8d0115 0x1d1a2b8cb730e11 0x15c449e8a3996de 0x233c5b2808a961f) (w 0x2a144a780dd0312 0x233a5adc3a70312 0x2c3c147c805051e 0x2d6c0878189150a))) (q (q (w 0xcec1b28952961f 0x233c12581e5093a 0x2d6e26d855a92a7 0x15c62b883a91471) (w 0xc6416b89e30f41 0x1e86542894f047a 0x1e8251cc5010e79 0x3840fe4b5f81ba)) (q (w 0x1e8423a847101be 0x94c3fe80490312 0x2d7c144828503ba 0x62440b83a7161e) (w 0x278c06e88f681bf 0x38659680890752 0x7f63a584db0fed 0x2a144a987f79666)))))) (q (q (q (q (q (w 0x10741d3810f021a 0x23ac20248f781be 0x7242068b3f0a3e 0x107447b87f70396) (w 0x2a1408783a701be 0x37459140df821a 0xe9e1e58902821f 0x340e9800714e9)) (q (w 0x1fde1738832880b 0x2352419c0dd16ad 0x62441948d585d6 0xe9c59548f781be) (w 0x12de17584b694eb 0x29d243dc87b0d79 0x23de47b88170312 0x101c205835d085d))) (q (q (w 0x10be27189e086bb 0x374206858716c1 0xe9c5154a75950a 0x23dc53a840d0b0e) (w 0x23de06f8189021a 0x248445587f704bd 0x1fde41982851206 0xbac25d84f1096d)) (q (w 0x13c63fb8b2a896f 0x784467800504bd 0x147c2768a3303da 0x384515425f8a46) (w 0x103412f840d0ec6 0x6240868a8509e2 0x38647b80df102e 0x13c64188a6109e5)))) (q (q (q (w 0x6da40bc1a302c5 0x221419689210bc6 0x95415e805d095a 0x384256c2d90a6a) (w 0x8f456e483181be 0x1f3c50e894f1067 0x53c3d848f785b2 0x2a3453981a712ba)) (q (w 0xc6c29181f1119e 0x53e16c87cf0632 0xa1414481e914e5 0x298616c87cf143a) (w 0x53c59689a1130a 0x43454288f7081a 0x20c406f80e10312 0x28d2070c92b01bf))) (q (q (w 0x28d2418c31b167a 0x37c086831b09aa 0x5ec59081990b7a 0x38606f810d01c2) (w 0x18fa47bc1a31061 0x18ec516890f0796 0x19042918629150a 0x103420a8633083a)) (q (w 0x38606f862f01c2 0x2c840cc88f70b79 0x23de43485bc8333 0x18c24c2c76b0c75) (w 0x25e43184a35927a 0x18f40cc8587081a 0x97c2068a3494e7 0x4340cc863d14e6))))) (q (q (q (q (w 0x2c820ccc0e101be 0x24aa12fc17b1162 0x37c0cc8641083a 0x386070810d04be) (w 0x25b20ccc90f0c7d 0xaf415d82850186 0x18bc12a85e3032a 0x5ec0de8b2084bf)) (q (w 0x16f41da863c8577 0x18040ca831b0346 0x243e2388475089e 0x254c0f881950631) (w 0x103420e86410a46 0x25b415d890e92db 0x190c070810d04be 0x5ec51a425f81be))) (q (q (w 0x97c31e82d90636 0x190215dc0df01c2 0xaec206841d029e 0x97c07080df021a) (w 0x386008895a81bf 0x340e9808f000e 0x8fa0a7c37905d2 0xb3430c425f842e)) (q (w 0x90443487490d7a 0xaee03c88c3050a 0x2a82461c2f7062d 0x1372487ca85154a) (w 0x176c47381a31336 0x20140a7889292b7 0x28d63a6855a92db 0x29ce57e82710631)))) (q (q (q (w 0x1d1c59a897d0bad 0x88424483a092fb 0xed42f782330ab6 0x17dc29380790bf2) (w 0x2a142f385ff0b72 0x141c02a423381be 0x174c2ec85cd0b96 0x1e744a7818d0ba2)) (q (w 0x25b418f822503e2 0x12264f28a850342 0x17c424489a308e9 0x25b40f8831e8913) (w 0x43c091496d8342 0x233c24e83ef06d2 0x148c4b689a30a3e 0x43e1198489081a))) (q (q (w 0x43c0e381f11045 0x1034291897312da 0x28ca087c2330912 0x147a244c80511d6) (w 0x29cc14789110232 0x8cc08784890392 0x904166895a821f 0x179c2ff84d5119e)) (q (w 0xa3e13488ce8467 0x8f411d814f05ee 0x8cc0d2831f0636 0x43e06f8805021e) (w 0x17dc0a7c5270ed5 0x2a142f385ff0bfa 0x3344e0423381be 0x102420382890066))))))) (q (q (q (q (q (q (w 0x1732166c10114d6 0x174c2ec85c51482 0x4044a78781031a 0x244418f81e90512) (w 0x12260878233150a 0x1d0a26ac1011205 0x1d243a7870b0032 0x6629386710dee)) (q (w 0x43c11981a10911 0xe6425180628913 0xd3c1b5834306ea 0x26bc06b815902a6) (w 0xa0c05d81270202 0x7c40f481ef0512 0xee404681cb0f32 0x6844498911063e))) (q (q (w 0x2a641198489081a 0x268c4a74063821e 0x176422785ba811b 0x2a144d182bb08e2) (w 0x29ec2db40bb80c6 0x104c580828903c2 0x2a14467824116d6 0x35e4f2840d1346)) (q (w 0x2c04120841316d5 0xc640f482890506 0x35c0e481c705ee 0x18c4d1810f0466) (w 0xcc0f040638176 0xf0c0f589388177 0x35e08084070512 0xde44888a57063d)))) (q (q (q (w 0x8cc04682bb8342 0x25f2046c063021e 0xaec4d1890f0826 0x18c046840d059a) (w 0x156a031c10f0466 0x43c119408d950a 0x23c3b5872c8467 0x8f458288cf14ba)) (q (w 0x6944738379063e 0x8f412182f68577 0x90e18d831f10c2 0x7240e3823d1185) (w 0x2a1415d824286eb 0x18c11981a5021e 0x233c5248a32821f 0x6941bc88a70577))) (q (q (w 0x233c2f682ba8733 0x694087839906ea 0x147a031c0630466 0x233c21384d51462) (w 0x18f428389de821f 0x8ce4b6879d0c66 0x8cc1bac76b0c81 0x149c06f85dd150a)) (q (w 0x18c31d86290c86 0x109c06b810e8467 0x35c463863281af 0xdd4314863b0a4e) (w 0x37c2ee8a850466 0x18ec31486430a4e 0x18a431d819900c6 0x16e2031ca8500c6))))) (q (q (q (q (w 0xc6432282250eb6 0x28c421c40d785da 0x151c0f482830942 0x235422d823f0a8a) (w 0xbb444986450632 0x2a142c9410f80c6 0x43c06f85dd163e 0xdd604485ee8467)) (q (w 0xab42178b15063d 0x4041d343998b0e 0x60c4c087088773 0x1b0430e812f0c3a) (w 0x8cc0878a850732 0xea43c5448980c6 0xb9c11e851889ab 0x69418d831f10c2))) (q (q (w 0x8f40474593929e 0x694398831f10c2 0x93423a85f10752 0x164c59180dd050a) (w 0x164e0318233021e 0x2a142c984131649 0x2a7a244c489021e 0xee424445938752)) (q (w 0x69418d44898466 0x17b611e8ad68b6f 0xc7c430861505ce 0x5ec0c18af50636) (w 0x43c03184890bfb 0xb9c0f48b488913 0x1bde18d831f10c2 0x1cfc38380890b25)))) (q (q (q (w 0x2bfc2c9475b8e8a 0x14a435e86bb0d62 0x2c2c11045938eb6 0x1bdc0d289e502ea) (w 0x374142828903aa 0x1aca37bca851646 0x1bdc119475b9582 0x1fda37bc063021e)) (q (w 0x122411982cd081a 0x2d8c04642cd80c6 0x1c1a3c5c4890dee 0x14a43a2871709aa) (w 0x13542c986b289ab 0x122437b82cd0f16 0xb3608780630bfa 0x190420983b90c65))) (q (q (w 0x8cc03183991256 0xb9c5414399859a 0x69418d831f05d6 0xe640cc863a8773) (w 0xb3431483b91346 0x2a14031810f0466 0x23043e585fa80c7 0x37c54285ff0bee)) (q (w 0x19ec2d9410f80c6 0x7b418f81190a46 0x2d445a8809050a 0x43c12a88cd0bc6) (w 0x198c21e40b580c6 0x464080851f1072 0xc7c14182890566 0x72459f88eb0632)))))) (q (q (q (q (q (w 0x18c402880912a6 0x6640fe874e8333 0x2d60878a85016a 0x6660bd81bd163d) (w 0xb4c16a8b3f15ad 0x22ec402831b063e 0x7f445d861c83fb 0x2d40bd81830332)) (q (w 0x6f403140b580c6 0x43e087817b163e 0x6945808413129d 0x95445a8285063e) (w 0x18c08788bb016a 0x18541d488d68333 0x19cc56f808f0a32 0x22c0948b0c83fb))) (q (q (w 0x22ec0fe81cf0f62 0x18c08788cf0496 0x274425f408b950a 0xc6415882b30966) (w 0x71c142828903d2 0x2c0420987a083fb 0x2d458881fd01ba 0x20240cc847b1176)) (q (w 0x43c045879900c6 0x2d629286728117 0x110a0ccc61515ad 0x1c6a0fec43f103a) (w 0x68418b42338a4a 0x22ec4d142cd85ae 0xe66031810f0116 0xc7c16982d50bd9)))) (q (q (q (w 0xee645d86150636 0x22c0bd83990306 0x4d2045c063021e 0x5dc0ed80510166) (w 0x17dc11080d702ea 0x69c2dc814700f2 0x37c54285df0bd6 0x5ec50e82250542)) (q (w 0x18c04582d90636 0x374012828881af 0x4a42388173081a 0x18b41f7893f088a) (w 0x97c3ec820d10ae 0x5ec50e8a85047e 0x35c45d82d90636 0x24fa012c0630116))) (q (q (w 0x148c4f884a31102 0x2a1453080dd0232 0x72416c831b02f6 0x7a446681f1038e) (w 0x18c50e802501ae 0xdd410f40258116 0x694546859f03ee 0x287418d8225004a)) (q (w 0xb643e780df150a 0x196a012c08b00c6 0x22ec4d18601089e 0x18c06f85dd0c86) (w 0x2bda045c0250b7a 0x18f41da89a304be 0x46453040d78b7a 0x43e16c831b0a46))))) (q (q (q (q (w 0x43c410810114c1 0x268c06b81c703e2 0x2f40458a1d1176 0x37c03180250bba) (w 0x17e420a8714804b 0x1cf4283871480c7 0x64c2328b428117 0x1f438440bd88e2)) (q (w 0x9dc40940d78bae 0x43e11e8b3881bf 0x9e209ac2e315b1 0x11a454f4193885a) (w 0xdd60e684b683b7 0x238a1ccc0c514cd 0x13fc56743ef860e 0x11a658e8b18885b))) (q (q (w 0x20a2244c4ff0ae5 0xc142b444b7860a 0xee60d283b8897f 0x278a26ac5670a29) (w 0x118c2d2446d88da 0x1456182827e88c7 0x23aa2b4c435057d 0xbc5034573900a)) (q (w 0x131e54284c68b27 0x29122d2c52511e5 0x29544c545b98a0e 0x17ae184846c8bbf) (w 0x16b22f6c4b91299 0x178400a85b30ef2 0x18b60478b308bfb 0x240a32dcafd0631)))) (q (q (q (w 0x76a37bc285145e 0x2964390871780fa 0x29b23bcc5cf0dfa 0x1e2e0128a850546) (w 0x4bc2f9879b0c25 0x16d415e47a181ca 0x1ad41de82551536 0x4a409783fb1142)) (q (w 0x173a3e5c61302e6 0x5dc3e580790346 0x5ec51585f301ca 0x18d43e4870d150a) (w 0x1ad23e4c0250f16 0xa140ba8255025e 0x1e43e5c17701ba 0x6943cd85cf0c26))) (q (q (w 0x9418586350f92 0x1e6e3c58a8502f6 0x1ac21abc3570c75 0x18d23e4c6bb0692) (w 0x89434847f7804a 0x942e78079143a 0x1a463cd8a8502f6 0x17cc07285eb0df9)) (q (w 0x5ec348879b834a 0x1a46012870d0fee 0x5ec0bb87a102e9 0x1e43cd85ce8f43) (w 0x1c3434886b50f42 0x2a140bd80250616 0x14a42e246918fee 0x14a42f3479b8baa)))))))))) (q (q (q (w 0x17ca409c5fb0fef 0x23240ec70d08d6 0x9439287290a4a 0x1c8c3bc870c811b) (w 0xaf2411c0251043 0x1ad416c8a1d151a 0x184c4028129025e 0x18d42f980e502e6)) (q (w 0x208c0d281a3150a 0x1c34348817b011a 0x4645aa408d804a 0x233414287d90f8a) (w 0x1e43d040e584aa 0x1c3418585cf0c6a 0x23407286b514aa 0x184a185c0250d22))) (q (w 0x68c31a85f30dd2 0x39435a830b034a 0x1a44046870d02f6 0x141c390408d804a) (w 0x236012870d011a 0x72c32d099d 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,41875712221756384490690626624045113403),(16,117660227911766),(18,7121267441558950232111),(23,516126),(35,1049431081818857606),(38,90067261218790183321042982),(39,6308741166),(42,170160791865559531420650877358519016087566),(49,963853890657984601),(50,118209782366355),(69,14362271856),(70,64684652616842363819245615),(71,1026919683100868776),(75,10335526995),(90,9297969755651815989363),(91,282270278373146871828672757766),(93,13356040359),(94,25923029161015141223952776464196894782),(105,64383048328715367900954771),(107,1116971880478531599),(108,1121530463943147702),(111,83568722632727),(112,4624869765682821461177757282156678),(114,134156727894211),(116,117570471175457090184601610),(123,963870386016665623),(135,869293696008462448),(154,1139514620849135674),(162,102265051635847),(167,38690238458678747047903291),(170,80273610948686),(194,79167052046361),(201,963872585375948886),(202,106115557187614),(204,810742502202245148),(206,12886081569),(213,102265051004955),(216,3800470679781707800623),(218,873790146729820294),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(222,106115422748829),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(237,463918595744325646),(239,12215189671),(240,11275657350),(241,12215181446),(242,1135044011537268916),(252,122406174417886809864421391),(254,1135019269840666778),(259,102266125508746),(261,37783101264002722010882080),(277,950361788171845811),(279,9664208945),(281,1135024762096869462),(284,105562780868657),(289,623995229164654229870152482961),(290,963817602411651087),(292,7969754632302258978961),(301,576523981135003707),(302,1089971177462849682),(303,130304007536784),(304,1089973376620322962),(309,116560246309013),(311,12483018798),(316,117660630597718),(317,391843957598208031),(327,103916131229864),(331,12282282007),(337,136355683942519),(340,64684283546847403920375894),(342,139104933011633),(343,549472143847866394),(348,7986896926),(349,1089973376687440040),(358,869297544232149145),(375,76471642491624498616574016),(380,562985691509047338),(381,4722659247085215547417),(384,1523775),(385,3468253615829677219862),(390,1090001416717254868),(394,995357646566055968),(403,23757471843),(408,122408351372412926619615298),(419,4353868498393367126038),(422,118211594076294),(423,14362927238),(427,5839052830),(430,9150553451042148909206),(439,181424519471114),(442,1139547061408506029),(444,106115020071065),(447,9298262528113656627335),(452,76473745663674070997852354),(453,62871706699349633019265160),(455,134156727894231),(456,435806883542358030672054009992),(458,66800826302568819349110920),(459,102265051283483),(460,103366643605651),(467,133605092679830),(476,869297542688546844),(477,65289410570967669760229521),(479,307039356319737415769300418588),(489,1089988771796639890),(500,977380085656101010),(502,7563885732483294199948),(503,3468235600881277681689),(514,1026919682631073959),(520,7083973097857973747734),(523,1139513522210095258),(532,133605092581515),(534,4464580493531110973495),(535,139104933011623),(544,1139547057717338269),(547,8929174500610688868502),(549,76473745672688968176206038),(552,8412584596254762442891),(553,1139536064882999490),(554,7859033637662647066764),(558,9335079443521531822237),(559,8597155608787634299030),(561,74958123619489625705545745),(562,4501537040870077489214),(563,3578947591070816616470),(564,54408192786748712834834463),(565,3210012709596625575950),(566,2914864812663677116438),(572,125903880405126),(573,1982691),(574,139104865443997),(575,139104932503720),(577,15638003879),(580,4464503913093844484121),(582,117660629778465),(584,117570471193471488694116358),(588,16644907208),(589,16644907176),(590,15638003880),(598,1139544309341053111),(600,9003105580547723968659),(602,136905574129865),(603,463901001410535438),(607,4464621008333423632416),(611,43524797705702583040163854),(616,9298276039463032750258),(618,4464643554371925901368),(621,16644980855),(622,810742502202212376),(623,1026919682631098536),(624,436879402505281550),(626,1121529913046376658),(631,1135043461982863572),(632,9150688575523980214422),(633,1117027414004367540),(634,1135041812513849524),(635,133605092352135),(638,12214788126),(648,544999334170386520),(650,4353679326865904680982),(652,98967590600782),(661,1837536825943408698),(666,1094478076094898346),(667,76473745632148872733720770),(681,4538408002222931247184),(684,100060793004071),(686,563016481593081918),(689,4612194960923368480800),(692,995407130697097386),(696,76171477310706640390594622),(697,1135044011536842919),(698,14315123789751604543522),(699,14942159955973048975366),(700,15089733908562725388294),(701,12617998475),(702,109413689245831),(703,38690090632502035968614432),(704,76169041809058652980764698),(705,1783493630414962746),(706,9150404801458388541468),(707,139104933011672),(708,11031603344631304355874),(709,100062068351030),(710,8412557571358597644445),(711,80273610948638),(712,2028448957264014187361744988487686),(713,74960116007446329566691358),(714,7379566912182498173062),(715,15052993570294320398402),(716,563016481593065532),(718,7121262966551994310710),(719,1139516821147631786),(720,103366643654795),(721,80273610948710),(722,4612217506412920291390),(723,1089951383434608754),(726,80273610948720),(727,1121529912039489715),(728,702641815480746012),(729,1116972981198831736),(730,136355885326525),(731,106115489800337),(732,3837386685927263756335),(735,391843406298734618),(736,16913014830),(740,508960089509019662),(751,436884901942657053),(752,684627416971264024),(753,133603213631623),(757,355810211233259542),(758,9335070427526318096539),(760,9664471121),(762,139104933011688),(766,614064204053791836003430572126),(769,3579024168757156331537),(770,63474287703456819140296736),(774,4464621029226963206169),(779,102265051201563),(785,463919145969926223),(786,517946946456313882),(790,76472970675220451356410024),(802,139101174210705),(803,1089992070465749194),(805,819735405792378934),(807,837749804301860922),(809,864771402066083904),(810,391843406298734606),(812,16309330130),(813,106115490029712),(814,963869287847886934),(816,80273610948704),(817,9298262516566905512115),(818,396364601467789343),(820,8412557571358731853959),(822,1089975025887764626),(823,38690090632502035968426009),(825,1135006073687965820),(827,134706416558269),(828,139101174456480),(829,133603213631627),(830,1094493471136735379),(834,1094477525197996179),(835,3579091739248066830361),(837,61056436064227560790884384),(880,8658067552),(881,12214788183),(891,8929192507862171418774),(903,4538191809097368862745),(904,1121530462466654360),(907,3800421136337515962385),(934,138554706968699),(936,133605160050886),(937,79172421287985),(938,508960089509019718),(939,1026942225639678146),(940,1491007),(941,1089988770051088470),(942,819708464401399840),(943,136347026006112),(944,136349643227225),(945,136349643309145),(946,8412692696941886718105),(947,8929066404872709161106),(948,3468280637427441385486),(949,4722915988551550877758),(950,100059182391311),(951,1026940026280878283),(952,3800308532600855978026),(953,62870046285209169762017416),(954,702623118883528763),(955,12281339927),(956,648580475191484463),(957,12886425663),(958,8412683683694915035271),(959,14362288247),(960,16644751479),(961,7084058684394580738080),(962,16644489335),(963,7969808679346547925128),(964,1094492917018550406),(965,5111781311527614657895012034658351),(966,8965991420966902775942),(967,4169256928722152669222),(968,118211527385238),(969,4464643552723060965414),(970,544997684231585830),(971,28412044404924499361996814),(972,100616656593031),(973,1089973374069727248),(974,136904768675993),(975,1139547611231568050),(977,851266649557827642),(978,963850593868234838),(979,4722659249834732945440),(980,86322065752122),(981,1134987379708313724),(982,9298028310144358809756),(983,16241836151),(984,106115422855322),(985,3210012722241076453390),(986,107214867234971),(987,1802435),(988,16980418780),(989,136351656632398),(990,1116992773347090489),(991,9335079437474352136386),(992,1117010367546597430),(993,136905573982361),(994,1121529912374952103),(995,1116998272918749241),(996,102260420436026),(997,4929078648759422300077523894247438),(998,14315123807345938333762),(999,16980418748),(1000,136353804115998),(1001,136347428249630),(1002,136351656632350),(1003,133605428256915),(1005,16309330098),(1006,1139516821147631770),(1007,118761685434515),(1008,7158160941804285935750),(1009,14430003350),(1010,626472924476817994559859818664),(1011,1116998270905163831),(1012,1139547611231748312),(1013,2031745),(1014,103916131229862),(1015,864753256096997423),(1016,507950),(1017,8412710711340798935190),(1018,1134992872366907451),(1019,837753101829955608),(1020,1572927),(1021,80273610948654),(1022,6752183951195412414550),(1023,216198623187427342),(1024,16242098295),(1025,963870386016215063),(1026,2040037),(1027,102816619348115),(1028,102816619372691),(1029,136353803870254),(1030,98967590600800),(1031,972895731307823254),(1032,770149624295243790),(1033,1089973374606598168),(1034,16616688737389691836617105506075492358),(1035,66498041368780108440174737),(1036,74961333870937287085834423),(1037,797171222059466766),(1038,64683139591960719786237966),(1039,851233660249505823),(1040,117657408634927),(1042,3800308532600788828174),(1043,95),(1045,98967590600806),(1046,864757652734271518),(1047,118211057508499),(1048,869282699550007326),(1049,8412584595156257611921),(1050,120960373448851),(1051,139104060407989),(1052,1103514963975757970),(1053,58336906516558436010918024),(1054,6973445756352802979872),(1055,15369650290),(1056,1597594),(1057,1139544860908855483),(1058,105562780344367),(1059,1089970077414260850),(1060,133605092835482),(1061,118211594215559),(1062,8412710712439907877058),(1063,7084297404314104045593),(1064,14094540954),(1065,8596714219736106721327),(1066,136903694622889),(1067,1139540462862344379),(1068,1094477526070509718),(1069,529881862313000388621442007054),(1070,1094477526070542490),(1071,869297544030929050),(1072,12953428128),(1073,139102986281117),(1074,1139547611231781084),(1075,9298226478424037605530),(1076,4169401061505165950993),(1077,133605160050838),(1078,16980222106),(1079,47152829682769916481372192),(1080,553978492321464352),(1081,4538335941879778246681),(1082,1121530462063894697),(1083,118211594494102),(1084,819734300642762767),(1085,968389930844643440),(1086,8154384215269987958920),(1087,553960348433203222),(1089,3210012709596625584153),(1090,1094498968359362743),(1091,6715119293819445829646),(1092,8006855301971831169081),(1093,4464404833902378024992),(1094,4501537040869876047934),(1095,1022428728394137754),(1096,133605428011155),(1097,106115489833113),(1098,134702725243050),(1099,43524871636807260093800474),(1100,100617260769449),(1101,1099011914909311159),(1102,3579091732100301447185),(1103,28412671625748202878320657),(1105,1094477526070411403),(1106,76171514087164425658622131),(1107,106114214789265),(1108,14765670605),(1109,8154037394664548139040),(1110,11879637126),(1111,76473745663678469782438082),(1112,139101174235293),(1113,118761685434439),(1114,133603213631665),(1115,38690238350587407785787421),(1116,4353868498943659786262),(1117,106115422724249),(1118,4722929497700561305659),(1119,5903647236803349586055),(1122,139101174407328),(1124,118761685926023),(1125,972895731106513090),(1126,133603213631654),(1127,12282380456),(1128,41875144472763757057525538908229812372),(1129,4353895520541424107599),(1132,1026942224498704541),(1133,133605830877331),(1134,1121529913046130869),(1135,115462278439051),(1136,73450582312183234219262006),(1138,9298276039463033053394),(1139,106114483200145),(1140,106114214731921),(1142,4169428084752130891850),(1143,508960090381475872),(1144,869297544366366874),(1146,4464404833902377828377),(1147,43525498907188155455373342),(1148,4464548966684519170080),(1149,3579091739248066830368),(1150,58035154348193384763744270),(1151,4722915973707069898807),(1152,1139531666299707580),(1154,118761685827607),(1155,4612231017211802476632),(1156,4612122919274195460125),(1157,105557411618831),(1158,1139547611231699126),(1160,106114147680400),(1161,58337349238422802915295372),(1162,139104932790485),(1163,1026940026146586778),(1164,139104932790453),(1165,7969754636150751019153),(1166,1139544311153000629),(1167,698105774689484831),(1168,14161469587),(1169,9335169527061367455956),(1170,139101174407344),(1171,3579091739248066830365),(1172,7084369427269700411424),(1173,4722803383716452499486),(1174,103916332474506),(1175,1094492920508293259),(1176,1094493471136735385),(1177,14765211787),(1178,14765482123),(1179,1116992771199459367),(1180,65289927314005407328051336),(1181,995407130697097394),(1182,38689795628729638756933664),(1183,1139516821147566234),(1184,103366643826845),(1185,16712106073),(1186,1094478076094898330),(1187,9335119975917305544858),(1188,972895730502123655),(1189,9187505488733838868674),(1192,9187505488733100589209),(1194,1094500068206264470),(1195,76472970796831386533118140),(1196,1139540462862344349),(1198,139102986395821),(1199,1139547609687875765),(1200,139104462938299),(1201,139103389196475),(1202,8929070911221921120426),(1203,76473598085222827482857652),(1204,136903694819497),(1205,75264044959202359117365417),(1207,133606300901577),(1208,133605092892873),(1209,136905506881717),(1210,136904768463029),(1211,139104932831445),(1212,508960090113040416),(1213,355825057190371342),(1215,837769594638655542),(1216,28412671625756449282711578),(1217,38689795484596856615723040),(1218,4722915988550946635806),(1219,122105197422654854925770786),(1220,102816485294234),(1222,139100771664029),(1223,133605831155925),(1224,1139544860908757171),(1225,14765605011),(1226,2312449737063961360003637638086690),(1227,819708462857895969),(1228,819708462119526429),(1229,106115020095645),(1230,1094478076094660755),(1231,7121294492848293650486),(1232,1139547061408456877),(1233,85771571437601),(1234,9335079437474217869466),(1235,6752183905009883537422),(1236,115462278144147),(1237,864753254150823951),(1238,508942495779250208),(1239,873796744135131270),(1240,8966135548799832473746),(1241,118207567519878),(1242,133605831139506),(1243,133605831139509),(1244,8966135551548611543186),(1245,73147133372170714242826386),(1246,138554371711148),(1247,7342335622723857211439),(1249,123314123386407213708361757),(1250,837748699420827695),(1251,1876088),(1252,4353900032386247614511),(1253,128107534688406),(1254,968385533603700886),(1255,2914864813214439620625),(1256,124258572648602),(1257,138554371571901),(1258,508942495175229454),(1259,73147908202978552159813771),(1260,1089992620221554834),(1261,100062000963623),(1262,76473524235177996792119450),(1263,563014832191422523),(1264,16712106151),(1265,28412671625756449282711574),(1266,9664061455),(1267,1139544308938367149),(1268,4169256920475211390990),(1269,98967590600734),(1270,837768498281513018),(1271,819754099772031039),(1272,9335169527061367193780),(1273,864790096045736000),(1274,950316152130297935),(1275,111063292403859),(1276,38689205319407381053177873),(1277,963875878675734592),(1278,76473487157030168680571050),(1279,65289410570967669760229511),(1280,58032903917492130325921817),(1281,117659958689855),(1282,1139547611231781052),(1284,819711762869313590),(1285,106115422920864),(1286,869297543158308894),(1287,35666890743346460969328665),(1288,4353868498392762753046),(1289,35665599340639317773172755),(1290,7969961829223346929810),(1291,616555801939071663091001532552),(1292,120959836332171),(1293,14765236363),(1294,139101174456496),(1295,1139532212565377168),(1296,1139547610761617589),(1297,120960373448861),(1298,1139544860908757149),(1299,138550948356126),(1300,1044888445837303838),(1301,136353804386393),(1302,1049457474863251650),(1304,134704335896755),(1305,1089973376687440038),(1306,76171255697593220784177214),(1307,31133418919791602168225814),(1308,7986897008),(1309,7932973744041330139274),(1310,4464548950739855573017),(1311,770151273629868046),(1313,1134992876326101023),(1315,453114466422822588161454235662),(1317,138546787311687),(1318,564558994783788007437322297478),(1319,4169401061504562282510),(1320,52779712503823),(1321,1135043453861634153),(1322,516155),(1324,79172421288017),(1325,12953550881),(1326,1116991675178483832),(1327,139104597016733),(1328,9334921798841735151766),(1329,355810761995763743),(1330,995384038738034832),(1332,80273610948671),(1334,76171255436378943362154558),(1335,995414279334748358),(1336,124806650757288),(1339,8412526040113757872262),(1340,1135041812513841332),(1341,133605160050823),(1342,123615100178952994481725446),(1343,4612194978516896579613),(1344,120959836577949),(1345,7121253957703136583710),(1346,516143),(1347,14094393483),(1348,436884901741330463),(1349,133056746307754),(1350,68915893003520062491336849),(1351,139103052218396),(1352,846779545893945483),(1353,76472675437228434505547921),(1354,53198971783200660266270860),(1355,70376932425790),(1356,138555110088899),(1358,136351925067834),(1361,1117012018358452376),(1363,576529479699775547),(1364,70376932425787),(1365,626466575550026989830371754123),(1366,102814740168782),(1367,64683139596477515096645646),(1368,106114684526745),(1369,138550948356208),(1370,3578961118364319481885),(1371,4169256928722756698144),(1372,133049161990203),(1373,576525631207751739),(1374,70376663965755),(1375,1139547611231649980),(1376,1089988765822926907),(1377,76169189401042688966115390),(1378,76472675473257231524511897),(1379,873798942822842502),(1380,3800385093794521276447),(1381,74960115971425228323938335),(1382,6235720156976914792593),(1384,1094478076094881946),(1385,1116992768381034553),(1386,14362787959),(1389,4722659249833994739744),(1391,98967590600816),(1392,76473745596113478644940969),(1393,136905507012789),(1394,7084252339176946802719),(1395,864793391291850816),(1396,58035339130936131205513280),(1397,1026919682966642856),(1398,133053121749022),(1399,12214788211),(1400,35666521691353802938302495),(1401,36574359938868021761269782),(1404,16912490593),(1405,138548935098401),(1406,12148154512),(1407,102258474082319),(1409,133049161834526),(1410,9297996781647895527547),(1411,79171347398689),(1412,702614320642777105),(1417,869297544030847121),(1419,864774698855833633),(1420,864774697848676383),(1421,83569393803297),(1424,85772108308513),(1425,56220806419595459647758358),(1427,33853391216344491855437846),(1428,26297051441430848226975769),(1431,9150422813660022513722),(1433,9298275989428407902297),(1435,623968932629672072047133130784),(1437,106114684526737),(1438,106114214764689),(1439,9298280512273448837289),(1440,83572548182049),(1442,1089975026156232870),(1443,5030413949633290516593359429427231),(1444,810746350761476216),(1445,73147133381172415805235314),(1446,623980117333627604528285425809),(1447,76473745663672971284521112),(1448,1094477526070386835),(1449,73450139590326015885500550),(1452,133603213631638),(1453,9150675002046693490750),(1454,63476058437746262311952406),(1456,41209151035780927775846870104789999638),(1457,16241336439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2e16a82d3108d 0x382348c2e5062d 0x74c5a48007001a 0x14341698b3f01c3) (w 0x792374c213100a 0x29323d0c1c903e2 0xbdc51980070022 0x84c4028911051e)) (q (w 0xc7c3d0831b0dd2 0x1ad2147c78b011a 0xbde01287251576 0xbda3c5c7b51081) (w 0xa3c151831b05b2 0x7a420242a3811a 0xc7c16c82eb1466 0x231415188050636))) (q (q (w 0x76a147c08d051e 0x35c38482a3875a 0x1d2206bc5d70e82 0x23418d42f7917a) (w 0x101603e82a2875b 0x1af42e286bb0d62 0x1e044ef47a18d66 0x1d0c202870a8f6b)) (q (w 0x1ed438d87d98bb2 0x22d404688a70f42 0x1e8452a82f7051e 0x1e0445a808d114e) (w 0x5ac1ff42f7851e 0xabc0448a47077a 0x18e439686590692 0x23c28c8b05150a)))) (q (q (q (w 0x904126819313da 0xbdc48888cf0486 0x89410988b50f02 0xeb4162828f011a) (w 0x1de20b5c08d063e 0x1c34391880d0476 0xbac4064243863a 0x944538820851f)) (q (w 0x9412142f7811a 0xbdc0b5808d118a 0x231401282f7051e 0x1704046c08d02d6) (w 0x90e12981b882d7 0xa3e35984130d69 0x18d217bc4130a21 0xeb64d185cf1612))) (q (q (w 0x196639484130e35 0x1bf431a8089148d 0x1de629287488d67 0x184a3d0c5250e9d) (w 0x136c53647b582fa 0x20862e08025150a 0x2334032867b0369 0x208412a8a990bc6)) (q (w 0xcdc40c416b82d6 0x7a415d41b58652 0x1dac39048199466 0x9418086b50a4e) (w 0x94394816b04de 0x277a410c16b04de 0x7a4406482389f6 0x1af2414c1010512))))) (q (q (q (q (w 0x1c9a0a7c73d029e 0x5ac410826f004a 0x20861e5843882d7 0x1a0a440c0dd0bd5) (w 0x374340880b146e 0x13c1ba867f14c2 0x234344816b011a 0x16842fe86608d13)) (q (w 0x4140818833034e 0xb643e78a610202 0x28740b5868906ea 0x5ac16c831b02d6) (w 0x1aca1bac16b095a 0x9bc01282250602 0x12b61ba831902f6 0x2c8c31a45fd8636))) (q (q (w 0x940bd86f701ba 0xbb41ba826f011a 0x1a260b585fd05ce 0xb9c3448819063d) (w 0x17f61ba816b0bfa 0x1f2a344c899119d 0x1bf431a86130112 0x12b4176830102f6)) (q (w 0x17f41ba826f004a 0x61444b44ad82d6 0x184c2f9823d025e 0x1ad437e8635101a) (w 0xc0443082ed1052 0x2314012831b063e 0x9bc046816b095a 0x104c406408d86ea)))) (q (q (q (w 0x18a20b5c65d14ba 0x14a442343019606 0x14a435d437593da 0x14a439244ad8e7e) (w 0x23dc31a45fd8d6a 0x1bde29486bc8d67 0x104c39147cb8e8a 0x1b02405c7470e2a)) (q (w 0x20a63a588198a52 0x20a42098ac1051d 0xa3c36048338bfa 0x225e1298064851f) (w 0x6d244cc23d062d 0x2d720dac333065a 0x2122450c3cb06ee 0x95c03248b586ee))) (q (q (w 0x134c1f3835c80cb 0xf3c33e82570206 0x22f608187de86bb 0x1784460c29f1359) (w 0x18aa461c6530b5a 0x782463cb191636 0x241c36b41eb83d6 0x2343fc48cd8db6)) (q (w 0x8744d5822291ab 0x1b4c46686d4843b 0x235e3bd8a34919b 0x23542b888c708e9) (w 0x13522b8ca2b011a 0x66c2f348e3853e 0x2d4c5ac48eb8d5a 0xa7c30648f38ae2)))))) (q (q (q (q (q (w 0x1ab435e86bb0bce 0x1a2a306c08d14aa 0x240e51588f786ee 0x240c515813d166d) (w 0x1e04479860d1586 0x18161e886049207 0x230c3028139166d 0x2341378ac31206)) (q (w 0x28ac2b888f30c1a 0x15c604688c70f02 0x1b6c36b841d120d 0xbfc2f486d30daa) (w 0x219a302c08d005e 0xddc1028a8b13a2 0x230c306c47b0286 0x15c40468897009e))) (q (q (w 0x181604688c70c0a 0x1fe4027867b1185 0x23430288c706ba 0x136c46b46058ae2) (w 0x230a46bc08d10cf 0xd7421e843900be 0x23423884450796 0x1814137857111ae)) (q (w 0x1d8a1aec08d118e 0x2cbc3b08b331046 0x1eaa1aec60506ba 0x18342d385a3120e) (w 0x24ca2b8c35d1012 0x11c430c84450276 0x63c31e4605916e 0x16b43a4860511af)))) (q (q (q (w 0x23341ae88090ae2 0x20f415e4571811a 0x1e9408087fc8c0b 0x104c1ae88090c1a) (w 0x14bc47d45718ae2 0x19ec54c8ac68c1b 0x15c61ae85711012 0x1ab23d2c08d10ce)) (q (w 0x208e36986db1046 0x2a7427d820b0e85 0x82e04688230ab6 0x208c105818f1309) (w 0x1aea105c26f011a 0x1836293860d0a22 0x234080801904f1 0x9e2433c6c30aa2))) (q (q (w 0x13040468019074e 0x111447d40198aa2 0x1b0c4338018874f 0x82c41184c10c1a) (w 0xd743d2808d0ef6 0x63c51340198ae2 0x208c10580190c1b 0x6604685710ef6)) (q (w 0x1d22105c76b0da5 0x2343bd8019029e 0x24c413c40198ae2 0x1e9400c840d0826) (w 0x66046835d0ae2 0x2aaa0a7c93d0d91 0x1a2a1aec2bf05c2 0x10740a7457180c2))))) (q (q (q (q (w 0x1e96463877b8bd2 0x11cc1c18149077d 0x1e41da8175012a 0x1b1402782390b8e) (w 0x7fc55540958d9e 0x67c49c414986ba 0xf040a480411236 0x101c3298143012a)) (q (w 0x106c36588090202 0x53c20684130832 0x256368852d0c56 0xaf412985a10371) (w 0x60c305823985c6 0x2ba21aec6c70c56 0x18ac0c1860b026e 0x2343d2809506ba))) (q (q (w 0x17ba04ac8d50032 0x26b414f85dd13c6 0x111449a435d81ba 0x18121c1c09511f6) (w 0x2341c188c304a6 0x235402780950462 0x50c0a088c28707 0x2354027808d0706)) (q (w 0x10745b085dc8707 0x2d1c2ee43bf81ba 0x28ac2048345083a 0x13c1c183bf081a) (w 0xe0e04688c711aa 0xafa1dfca3f0585 0xddc4eb4419840a 0x1816451841b8016)))) (q (q (q (w 0x13c118883d0831 0x6da20cc8d5012a 0x1e9615f82bd04a6 0x8c420c8841107a) (w 0x106646a804f012a 0x24f40aa48238286 0x208e20c88230282 0x1ff2154c1010551)) (q (w 0x10640a182a90282 0xe0e1c188230826 0x64300862f0471 0x2541c1818f032e) (w 0x106609d86008473 0x106430081370b1d 0xe0c0cb818f0472 0x11143434095812a))) (q (q (w 0xafa030c061087e 0xa7c31e8061103e 0x23436a87630bf2 0x2c9c31e4061812a) (w 0x1d9211cc04f01ba 0xd341e0893910da 0x7ac0078571131a 0x1cc45ac841b0512)) (q (w 0x9ac17185a08707 0x103420381230782 0xa240f58383050a 0x18411c8b590836) (w 0x18604a801911aa 0xb1451e88090bf1 0x1842d680130f4a 0x25404686d511aa))))))) (q (q (q (q (q (q (w 0x50c0a085ac80c3 0x235c04a80610473 0x18604680950daa 0x13c046835d0ef5) (w 0x104c47b409591aa 0x23404a810104f2 0x143c4d6409580c2 0x293c364426b8ab6)) (q (w 0x9e420483451216 0xd760a7840d0826 0x111422d89270c1d 0x11d41d48377087e) (w 0x106655c86b08707 0x101c20483cb088d 0x103420982790837 0x23404a835d0706))) (q (q (w 0x18446a804f0032 0xd7622d8932812b 0xe0e31581830c16 0x65c0c7835d0c01) (w 0x6404680950706 0xd7608087de812b 0x104c20e82790bd2 0x2343298783081a)) (q (w 0x2a4c17781628707 0x1b44020804308ba 0x182c068811d0d8e 0x67431580f90306) (w 0x194c1c1817b118e 0x2540308019011a 0xe0e0cf811c85df 0x3e40aa444781a2)))) (q (q (q (w 0xdac08d80ac88bb 0x10c0f081ed115a 0x2774143834f019e 0x21b44aa825707a2) (w 0x1c042e585290e0e 0x11743f080910d62 0xe941d488410bde 0x26b44348475053e)) (q (w 0xdd2048c04f0ed6 0x70c0e282a912aa 0x22f42f084790382 0x104c20e8279036a) (w 0x2343b58091081a 0x10f41e88b5a8123 0xd7413c411b874e 0x46c20684130ec2))) (q (q (w 0x19f413c411b811a 0x10f41d3840d0826 0x46c294873f07a2 0x23404886bb0b46) (w 0xbbc04a80610032 0x116c448409191aa 0x163c30089850602 0xbbc0488197031e)) (q (w 0x18446a8019012a 0x2561d486c88123 0x107413c89310bd1 0x1b5c0a7840d0826) (w 0x46e356820b0a52 0x1034209840704f1 0x60c09e860a829f 0x18aa0dac11b0c56))))) (q (q (q (q (w 0x194c09c81ed95ca 0x2d8a08dc11b036a 0x10e4446877f0796 0x24408d805f074e) (w 0x9ac46a808d00c2 0x184048811b009e 0x24aa0dac08d11aa 0x2aa105c0dd10fe)) (q (w 0x172c14488ad03d6 0x11d41d283a90416 0x6d402b812910d2 0x204a02bc09100b2) (w 0x37408085dd1142 0x104c20e82790836 0x1840da8057081a 0xa1202bc08d11aa))) (q (q (w 0x168c0dac0c90186 0x15c46a80910ed6 0x30c43f858e83d7 0x1ac2105c12901ba) (w 0x1edc3f0426b90de 0x82c135813908b6 0x13c11884750752 0x30c15485e08417)) (q (w 0x193c29485a684d7 0x9ac0a780cb0796 0x82c209841d04f2 0x24408d805703d6) (w 0x23400c88d500c2 0x15e09e86008033 0x15c2c781390c01 0x46c00c8197031e)))) (q (q (q (w 0x18446a808d0122 0x10fc40588aa8033 0x14a43a283771092 0x18435e88d50ed6) (w 0x1c1202bc0190e7a 0x15c094863d1302 0x13e00c88d5009e 0xf4426b84ab0885)) (q (w 0x1dac294874504ae 0x16b40da85ad0d7a 0x1cf403088d5009e 0x6436a88d70032) (w 0x67c0af4019811a 0x65c0c78600809f 0x63c2c7405783da 0x1b240c7863080c3))) (q (q (w 0x46e22d843c8123 0x53e369818f0c75 0x156a030c0610ca5 0x1a3c04686d905fa) (w 0x1e0445a84da83d7 0x22320f5c01903d6 0x23436c868f05fa 0x1e0403284da83db)) (q (w 0x1d1c0f585b303da 0x8c434740658032 0x10fc22d861d0bbe 0x1b0429383770e9e) (w 0x1a3a0f5c6d90c0a 0x1bd43d282c51306 0x1b6403281eb0aaa 0x7b600c8747011a)))))) (q (q (q (q (q (w 0x10f422288ef0e11 0x16cc0f6882907a2 0x23400c874703d6 0xc5449a41eb80ca) (w 0x22d441441ed8e12 0x255441441ed83da 0x7b42d98103112e 0x1d1c39b806503d6)) (q (w 0x7ae0a180658032 0x29540b98777055d 0x1b0430e82c90c82 0x4f40f6c08d0db2) (w 0x194094801903d6 0x7ac0a085b283d7 0x7b2105c0650032 0x7ac2d9820b0272))) (q (q (w 0x7ae03281290032 0x640a081430b65 0x2240ed41ed80ca 0x1c6438483a90d1e) (w 0x374450420b8e82 0x1efc21c83390fe6 0x17c320820b0796 0x17e3a386f50e6e)) (q (w 0x1d3c02f81b50b65 0x7b436088290a4e 0x6403281eb0aaa 0x1960c7864080bf) (w 0x23400c86d900be 0x17e13689908033 0x1f220f5c9fb0d91 0x182a0f6ca4b0a4e)))) (q (q (q (w 0x135a105c6db089e 0x1c2a065c0c90196 0x2bfc044826b8a4e 0x63c3684287944e) (w 0xdb44bd42a98c72 0xbbe0818954855f 0xd3e31e88c10bb9 0xd7610084bd1515)) (q (w 0xe9e005814313ad 0xca619683290805 0x20d2201c1031365 0x37c07b441b879a) (w 0x2b410a807281bf 0x12c434240f78152 0x1cc43778342842b 0xcb400989b088bb))) (q (q (w 0x83c5454479865e 0x1f9c34a44b18bda 0xb401484088a1f 0x62c0c085ba805b) (w 0x156e03d85d88317 0x15c638484fb0e05 0x2d042f981850c69 0x24604886fc830b)) (q (w 0x182c2f4817d0c55 0x16860c385da82fb 0x11c22ddc82713bd 0x209c4fc4471904e) (w 0x1c0c28486988b97 0x17860c488ee8bb7 0x1a92302c8ef0c69 0xc7a305c73d0a12))))) (q (q (q (q (w 0x14242e1467d90aa 0x23a41bc86728d0b 0x11ce41384728d0f 0x1682343c8e70d0d) (w 0xd2c3be45a18302 0x184c0c086348d1f 0x5ca02bc0570d9a 0x3ec08f4173904e)) (q (w 0xea431e46d181a2 0x4144a446f58c62 0x15ac2b786d48e33 0x1d863ba86d48adf) (w 0x18023b1c3a9162d 0x5f42d085dd0322 0x64617e898282fb 0x16862e881d90b85))) (q (q (w 0x5d23b5c8271139 0x1dd60948175904e 0x232a3bbc5f108e5 0x1a921efc3df07ca) (w 0x1ca23bdc73d03b2 0xfba370caf90dc2 0x2240ba43ef904e 0x1e0e41387968efb)) (q (w 0x171e2e38845139d 0x1e5e30c81970e45 0x1a72032c0650e4d 0x29c43f247a5932e) (w 0x251402e85348f93 0x13fc282874a8fbf 0x1a9c27c86a88e97 0x209c0bb474b8e96)))) (q (q (q (w 0xfe641383f882ef 0x5e223ac82708e9 0x209c2374179904e 0xff641383fc88df) (w 0xfea1ffc82707fd 0x209c1cf43fb904e 0xe8641383a0873f 0xe8a1cec8270739)) (q (w 0x209c3b443a3904e 0x1576413855c8ed3 0x23fa181c8270605 0x209c12d47e1904e) (w 0x1f96413890884b7 0x9ba3f3c82711f1 0x209c2d2426f904e 0x1ff64138aa68b4b))) (q (q (w 0x227a208c8270821 0x209c2634809904e 0x207e413888c898f 0x22da012c8270049) (w 0x209c5914823904e 0x2f641380bc907b 0x1aca046c8270119 0x209c00c46b3904e)) (q (w 0x1a2e413868a8033 0x5d2413c9150685 0xcbc0724855825e 0x200c06f862681cb) (w 0x9361268b4881bf 0x15f2197c3bd07f1 0x76428a457d8066 0x219e1a483fe9007)))))))) (q (q (q (q (q (q (q (w 0xff2434c36d073d 0x19c0b0486f8692 0x22760448768911b 0x5ca3d7c2770f5d) (w 0x374404489f8252 0x22411081d50512 0x22860d480a69013 0x1da2455c0890741)) (q (w 0x943f848b581ba 0x1a9c2ab854d0dae 0x127245bc7250f5e 0x63c31f48c39396) (w 0x235645b8725119b 0x2e61ea80b90b21 0x2c61ed80b10b21 0x1a341eac0890e0d))) (q (q (w 0x3742ab81770c7e 0x20521edc63f11aa 0x2cc028801f03ce 0x5dc0ba8221043e) (w 0x7e189831104ce 0x148c1af84830511 0xf6c40084db0812 0x7a028c7af0d4e)) (q (w 0x103423a41e78112 0x1d1438383a900a2 0x22dc46687250a9a 0x124c2dc40518e4a) (w 0x55c41d884684cf 0x211a0abc2e905ca 0x29c4738311847a 0x49a08ac11501aa)))) (q (q (q (w 0x45405481690eae 0x1c1a1afc6f30e6a 0x191427743db88ca 0x4fc130827507ce) (w 0x8f44238a17024e 0x1b403581570de6 0xd7c18b861b02a2 0xa407e802302ae)) (q (w 0x1b5c061813d0b4e 0x54630d85d50bf6 0x9d406283b904c1 0x205c1f2845b09de) (w 0xb9450b8787004a 0x1d14423856b01aa 0xc7c11e80a10d1a 0x186c379806b00da))) (q (q (w 0x211c11e8a9482af 0x4540af82e905ca 0x244a08ac61b02ae 0x26411e884701aa) (w 0x54408a88e7063e 0x60c2fd85d50c36 0x5ec31f8189031a 0x1d1208ac8cd0dae)) (q (w 0xbb452a874d07b6 0x8f416683170d7e 0x239c02880d5108e 0x57c0208b4a82a3) (w 0x5464738151023a 0x5640abc899108d 0x1a44423426181aa 0x98408e80410142))))) (q (q (q (q (w 0x175430d88e702a2 0x5ec31f818d0306 0x54608a88cd0dae 0x4740208379108d) (w 0x54c06a815684c3 0x211a0abc8e704c2 0x55c30d4261959a 0x5ec0c681830baa)) (q (w 0x54408a88cd0dae 0x62431f41158c7e 0xc7a08ac1150bf6 0x28c0b441518622) (w 0x9d6044817882af 0x5e208ac1150e49 0x25e439242cd81e6 0x103408a87450e0e))) (q (q (w 0xd7e25782c28623 0x1df21dcc3711295 0xbf440f43db8aaa 0x12e4258854687cb) (w 0x10e421f83c10686 0x119639a86f308a6 0x25ea241c1d90f25 0x4540f344b18112)) (q (w 0x19ac2a585550462 0x11d2277c7330de2 0x208a2abc3a90ada 0xe242c34591882a) (w 0x1e1e3be87f08d23 0x15bc391856d0d99 0x1e4e17082be8adf 0x1ebe2f480e70d29)))) (q (q (q (w 0x1b32287c7bd0a1d 0x5d23dec8c7030e 0x15bc54b481580f2 0x207e44f843c902f) (w 0x14dc51089690a31 0x1ac44b187010dbe 0x20ee2c387070a52 0x257417085690965)) (q (w 0x14a4358883b0402 0x147a41dc5870e0e 0x25ac28c48478a72 0x211c2a2895f09d6) (w 0x12ec4b187010dbe 0xbee0c382fa908f 0x1c1c29488470d61 0x14ec28f48478b0e))) (q (q (w 0x11ea41dc83b108e 0x1b2241dc83b0b0e 0xfdc1d1484795a6 0x1fe440b43f782f2) (w 0x18440c1870c902f 0x282c0c9c1930c66 0x229c32e461182f6 0x5ec0c98b130c22)) (q (w 0xb5c15f4193891a 0x1c340c68632891b 0x4720c9c1930b9a 0x11ca2e6c03d01fa) (w 0xb5432e43b5876a 0x15ac1da42d585a6 0xae01581e28c23 0xc6a0f1c23105f5)))))) (q (q (q (q (q (w 0xb5618f823d05aa 0x91634082450c65 0x1a6c3658231096d 0x2abc31942fb8d02) (w 0xbec16a870d034a 0x216c122869b0042 0x280c34d81d9048a 0x149454b40218d02)) (q (w 0xb56066825c848b 0x150a010c0210e25 0x135217dc2dd112a 0xa5444544d58532) (w 0x210c21984d28d03 0x94612884e9082e 0x972010c0210e29 0x208a34dc3cd0796))) (q (q (w 0xecc3e645618ac2 0x21842b743af875e 0x1c4e3f5808c8767 0x16b2411c18702ed) (w 0x2aa242dc103020a 0x1ba418f48618a0a 0x140402846e98636 0x22de20984709117)) (q (w 0x22410f82a50f4d 0xc1c01742a58a96 0xa9611882a4919b 0xa9246aca5502e9) (w 0xe141c542a594aa 0xe2e22285e0870b 0xd2c482811510fd 0x104c4bc48f38686)))) (q (q (q (w 0x23e622d8a8091ef 0x1edc1f088f31071 0x10e44c983110e6a 0x116c21f81290c7e) (w 0x1c1a188ca8b0972 0x1b5c3a2868d09de 0x18fc188854505da 0xc4622d89930b4e)) (q (w 0x116c1888863040d 0x13be01f81228623 0xa942a382ed0dad 0x45422d868d0942) (w 0x18fc3a287070d7e 0x67c1dd43118622 0x204c59788e28777 0x1cd604487f08b4f))) (q (q (w 0xdb435883a9073e 0x116c3db85550f7e 0x24041cfc6bd0d72 0xc44294845b0602) (w 0x1edc4ab48e38bfa 0x14a447186b908b6 0x128421f48e38622 0x17f247dc45b11e7)) (q (w 0x23ec1808437073e 0x37401e811e873f 0x63c441887f1026 0xf741e0875b0bfa) (w 0x534180839f0872 0x23ec09487a902a6 0x14b43d1845b0aaa 0xf842a0439f826a))))) (q (q (q (q (w 0x220e4bc86bc87c3 0x20ca47dc18f0d62 0x17f447d840d1192 0x1e8c3d4830107c2) (w 0x1edc1cf85370a5a 0x20ce19f86b908b6 0xe7c41983e10235 0xc4429488e308b6)) (q (w 0xdc41038a8a873f 0xbc41cf83430972 0x1ae422d87b711c6 0x1ac2178c3110a52) (w 0x63c2aa87f107b6 0x1e8c09483010bfa 0xe7e18885290a5a 0xf4c06380c10245))) (q (q (w 0xce402289510f3a 0x17f2022c4970676 0x61c291840d1106 0x248c24b80451026) (w 0x1edc19d85290d72 0x4d429687a305e2 0x116c1cf86b10236 0x30618083110a52)) (q (w 0x58c038819f0b4d 0x1c6414855102ce 0x48e41485510b4d 0x30622d80c10a8d) (w 0x119c3cd80dd0705 0xfc35885550c06 0x63c03881290f52 0x1ab2038c3390602)))) (q (q (q (w 0x218c2fe807106f2 0x1364188852908b6 0x13cc13980c10a76 0x1a4a038c2f10676) (w 0x48c356808d09aa 0x14a42a8854b165e 0x204c41484d90622 0xdd2038c5fd00e2)) (q (w 0x116c43184ed12d2 0xc32046c2f100e2 0x116c19d808d0846 0x1c617880c100e2) (w 0xce4347408d94be 0x48c2df875a8247 0x54c0a685cd0d26 0x4d435c81290f52))) (q (q (w 0x14b43d185fd031e 0xbc422d808d11e6 0x23618885290182 0x152c43a866f1051) (w 0xc3440981870aaa 0x14b416287a3026a 0x304178833b08b6 0x23403883110a52)) (q (w 0xc04038845b0a8a 0x15542a581e680e3 0x4841b3884c811b 0x4dc0af40c1823a) (w 0x15543ba83be829b 0x2940ab41538462 0x55e0d280ae814b 0x2a5a0b3c30902ed))))))) (q (q (q (q (q (q (w 0xd9445241e79116 0x9540f2849d0676 0x18437341e58496 0x5e4094884084e7) (w 0x163c36f80dd0112 0x94c0dc87fb14d2 0xc3615b884085e3 0x18d2188c19b08e9)) (q (w 0x15ac31a4383903a 0x6242fb439f8c7a 0xc7a1dfc63b0e42 0x1ef431a43db951a) (w 0xf6c1f0c8c70be6 0x1c421edc17b030a 0xf7428f44678cc6 0x180229dca7907a6))) (q (q (w 0x177431986430b22 0x2a1406e86e102e6 0x4a4511880507b6 0x94c125853b087a) (w 0x3f4082846704aa 0x12842a0459185e2 0x169e21e843f1072 0xf4c15f84af0885)) (q (w 0x169c4bb87110a7a 0x10d621a8a8a8a7b 0x151229cc7110a72 0xadc29c85470896) (w 0x1644159c53d0566 0x41407e825304aa 0x25c1fd42b785e2 0x14942fd409788e2)))) (q (q (q (w 0x954159444b8bfe 0x14ec40f42b384a6 0x18d41ed82b308ce 0x95454282b70e3e) (w 0x3f406e824b04a6 0x170215bc2f1020a 0xbc408280fd0566 0x1fe43f842b3856e)) (q (w 0x18aa159c2b70566 0x42215bc63d0462 0x1c8a178c94b12a2 0x100446f43db80c6) (w 0x119e2bd82b28803 0x14e63a482310db5 0xe9a29dc7ef0e09 0x147c17883870802))) (q (q (w 0x201400780030cee 0x94c1598467126a 0x22431d42b384aa 0xaa6154871e85e3) (w 0xe1e2f88a590e45 0xe9e31e83b50b79 0x184a1dac47d034d 0x149c3a144018606)) (q (w 0xab451944678d76 0x27943ff447d83d2 0x151646681788a7b 0x1ba22bdc415141d) (w 0x19fa2c8c31b05b2 0x17a017c02f0612 0xc2616c859f0ad2 0x1c8c3a987ff0c69))))) (q (q (q (q (w 0x2d14109824c8b4f 0x1434453831b063e 0x9437e424d8506 0x1272017c02f0fe2) (w 0x8ec18c45cd86ca 0x15ac37e45f185d6 0x28ca017c705005e 0xc6a2fbc00714ee)) (q (w 0x68c32d46638fda 0x1a2232dc2e51336 0xa22337c9250496 0x28f233fc2830566) (w 0xc442c4689858a 0xcb444240318066 0xe64019c1b70376 0x2d445ac46e98a6a))) (q (q (w 0x1ea646087088f47 0x1fb60a187a302a9 0x1fb442e88a30065 0x148a3f6c5e30f46) (w 0x254427747ef9396 0x1fee2aa8b2889df 0x27f240ec8150ba9 0x6a4057481f839a)) (q (w 0x20ce04481529053 0x213619d83c11349 0x15fe2aa854b0afd 0x1c661a1894b0e31) (w 0x49243ac1dd0cfd 0xec45043e987d2 0x23241e083430d1e 0x1f7c374468f805a)))) (q (q (q (w 0x62c1178ada8dd3 0x62e2aa87f10a96 0x2502117c11b00ad 0x63c39447df85c6) (w 0x133e27184ce9107 0x2262086c10d0f79 0x1420147bd834a 0x6462b681908807)) (q (w 0x21523b8c3050ee1 0x159c00c485594aa 0x1e3e17e878e8acf 0x2132126c5910499) (w 0xca446543418682 0x22161948a2c909b 0x11d22f6c3710bd9 0xcec1ef488b8ad6))) (q (q (w 0x22662b7801887bf 0x200a450c50307f9 0x141c43748038a12 0x78e2b681e290df) (w 0x145a022c1cb0089 0x1fe410e45178aca 0xc1e183846c843b 0x13ba05cc3250171)) (q (w 0x1fe420843258666 0x13be3fc85c68823 0x269a00fc2ff003d 0x14342b342fd85fa) (w 0x48e19e812285ff 0xf7a182c3051049 0xccc02243df866e 0xc9607e8324808b)))))) (q (q (q (q (q (w 0x36a2b2c42714f5 0x20b431340db8296 0x1a944bc869c8297 0x15b6173891c8acf) (w 0x18f431d83570f29 0x5e22e3c6330c82 0x1f3c316482581ba 0x75433f462d85b2)) (q (w 0x89415682210576 0x1c4c17583190fe2 0x20b60e381cd0a9e 0x22962af856b0e51) (w 0x11f4389482d905a 0x29640ed447d8392 0xe0a463c56b005e 0x153c0bd88c7034a))) (q (q (w 0x17da1c1c3f10ad6 0xc7c46282ad08fa 0x14344e383830b22 0xe0e41688a50e26) (w 0x1c4c28689c701c1 0x17de2b5872081c3 0x382416c1c908fd 0xc7c452c8c508fa)) (q (w 0xe0e1c185f6918f 0x20320d3c093034d 0x28742f8823d0cde 0x15ac0d386e10b9e) (w 0x1e740f488c2834f 0x1b843868a1d0202 0x15ac0d387130cfe 0x1ad442a8634834f)))) (q (q (q (w 0xe0c0d3817b0ad6 0x229439441a7828e 0x69c2c8831f0766 0x69e2af856b0e26) (w 0xbc31a80890d05 0x156e2ad86428707 0x190a1c1c56b0705 0xe0c0d3455f8112)) (q (w 0xbc39a863c834f 0x1a445a743838a9e 0x17dc24f88ae8bef 0x28cc2c385f506ca) (w 0x17de389850d138e 0xe0c0bd88550c79 0x1fc2348c1a70d7a 0x28740ea879d9036))) (q (q (w 0x1c4c1c186910cfe 0x1e721c1c1a70a9e 0xe0c37046918a9e 0x1e762a782208707) (w 0x1fc43ce80890c79 0x231c3d6866303aa 0x164418f83b3044a 0xbc0a381a70706)) (q (w 0x1b820a3c54f0e26 0x1c4c2c883b3118e 0xc6403d8690834f 0x191417685cf0c6a) (w 0xbc2b586e10c26 0xc621c1c1d5028e 0x1b8403d82ed0d22 0x18640d1863d0ba6))))) (q (q (q (q (w 0xbc0ea81a70706 0x97c502407b828e 0xbac2f88a330632 0x1c4c33f81cd038e) (w 0x39408c85f6834f 0x28cc07084e30b0e 0x19fc0d388c70512 0x25e430c41198e26)) (q (w 0x246432d840d0c26 0x5ec0a3802f0232 0x19fc37081a7118e 0xaea03dc71300f6) (w 0x1c4c156847d08fe 0x17f452a81e6828f 0x9421786b50e42 0x249403d826f0232))) (q (q (w 0x51c08cc713143a 0x85c21a8856828f 0x2bac070893f0a6a 0x19fc16c81e90cde) (w 0x14344e38119028e 0x141c2dd41198e26 0x51e20586b50e1a 0x236c14284ab1351)) (q (w 0x15cc33082571242 0x1c4c08c81c903ba 0x7945188146834f 0x69c46780bb0502) (w 0x1ca4391871313c2 0x4642e080250e42 0x9340c240bb80f6 0x18d407e85eb02f6)))) (q (q (q (w 0xa0c14480dd135e 0x1b9c389802f0176 0x46403d85c1004a 0x1ca429386b48177) (w 0x17043a98808828f 0xbc2e787230232 0x69e35a863514aa 0x1ec0d380250b81)) (q (w 0x27942d341a78232 0x46403d85c1004a 0x1c4c0d3867f03aa 0x15cc4408b58834f) (w 0x78401281c90c6a 0x46403d802f0b82 0x1c4c33f80bb0006 0x68c200863483cb))) (q (q (w 0x1c4c144824d01ba 0x71c5a641e78d6a 0x79c0f088ad0392 0x69c0f285c1004a) (w 0x2ec001811900f6 0x79600188ac834f 0xa8c0c284270e19 0x1c8c2e7872100fa)) (q (w 0x3842e0867d004a 0x84c0f2824d0cc6 0x69c0bd831b063e 0x46403d8713005e) (w 0x23ac35a40258176 0x41408181c2805f 0x2c843da85f280f7 0x38646881628177))))))))) (q (q (q (q (q (q (q (q (w 0x1742081c4ff152d 0x96426b41198d0a 0x6743bb41a7879e 0x79e47786c883cb) (w 0x1b620f4c0e30bd5 0x52c320406580ca 0x1b6450085e88297 0x1c8a126c6cd0da6)) (q (w 0xd3c320426f935a 0x1fe401287588503 0x1a4c28486ba869f 0x2afc10d88648707) (w 0xf3e07d84468767 0x2ada200c7650da1 0x10be31587f90296 0x18d221ac1e90be5))) (q (q (w 0x1ea42f7444794a2 0x8c4217447d8e0a 0x11fe1d483a0885f 0x14d631e80890e09) (w 0x1b0a067c0fb019d 0xb463fa860905a2 0x852274c4e91449 0x110a10ac14104b2)) (q (w 0xeb22b9c43f13b2 0x3cc31d459186f2 0x39c40945bb8d46 0x1a9a2e0c95107fa) (w 0xdd22e8c6930a52 0x17c60e881cb039e 0x10342f885510b81 0x115c32345c18de6)))) (q (q (q (w 0x17042fbc33f06e2 0x1cfa2e0c3f10e9a 0x11922e0c5c10692 0x252c211847b06e2) (w 0xea418844658de6 0x17dc4a885fd1026 0x170435380250dae 0x1bcc232875b0e8a)) (q (w 0x10342f8874d0a96 0x83c03882f28623 0x2a2c2a3883700ba 0xdc425c845710da) (w 0xbc4bc44658e9a 0x942328951081a 0x17c418885290d5e 0xc4429485fd0d7a))) (q (q (w 0x22e41a486ba805f 0x286c03844658aa2 0x252a038c74d08b6 0x1743238a8b0972) (w 0xddc21c843f07ba 0x151c4968a8a87bb 0x11922e0c3710972 0x25443ad881301ce)) (q (w 0x1abc20685f11296 0xc44294802f0ba2 0x115c1ee85c0805f 0xf7401785fc87bb) (w 0x14a435785f10e9a 0x1702017c4190622 0x2a2c22b886d00ba 0x1761b8874d0972))))) (q (q (q (q (w 0xc4635785290de5 0xf763a6802f1231 0xbc2f888270e99 0xc02232c31100ba) (w 0x86434784ef0316 0x70c162821305d6 0x221421883cd0a8e 0x17440ec88ed0042)) (q (w 0x2a2c1b683770576 0x1f2c03883110be2 0x12ec20c84ad0bfa 0x15543a683750fe2) (w 0x204c2f083008317 0x1f2c18888c31476 0x1e6a101c2030832 0x76c03a807d0156))) (q (q (w 0x151c22282030eb6 0x62c575820f0422 0x106425d83a90fe2 0xda424b84ad06ea) (w 0x15542fe846506c6 0x17401785f10e9a 0x15ea0c5c7cb07ba 0x62c29142038aa2)) (q (w 0x25fc355402f805e 0x9e401280208317 0x14344e38452841f 0x25d2108c4e301ca) (w 0x214a10cc1c9093a 0x844017427988ee 0x11c43b1846e8423 0xbce22d82f28577)))) (q (q (q (w 0x17d4188c3650b0d 0x179a108c02f0422 0x1b221bac5ff0a4e 0x66c1c388e70576) (w 0x10542a5887308de 0xcec19c844508c2 0x139c582896f041e 0xdd424b802f096a)) (q (w 0x66e10881470422 0x79215dc551091d 0xddc25941e58a96 0x3f410b8aeb0386) (w 0x67c0358125015e 0x122c23b88db03ca 0x9419e83330aa2 0x11142308147160a))) (q (q (w 0xd94249833b0672 0x7b4233849706d2 0x8444b7820f06c6 0x66c25a802f09ce) (w 0x15544e487f08337 0x7b40cd818b0aa2 0x124c4b78467041e 0x119a0cdc211005e)) (q (w 0x7962a884770916 0x1d4204ac0950da9 0xd140f6820f0846 0xddc497433d805e) (w 0x9ae13586b086d3 0x1ab41eec60d11dd 0x1b6a20cc4450d7a 0x1064293874907ba)))))) (q (q (q (q (q (w 0x66c29143dd888a 0x51c101820e8337 0x66c215842306ea 0xf720cdc211067a) (w 0x9ac0a380250422 0x66e108819b0316 0x80e36d85390bbd 0x5ec20689730f59)) (q (w 0x1fc410188ef08de 0xea401785550a96 0x2364293861f1566 0x111429386f90e76) (w 0x84413581470336 0x51c4778ab28407 0x60c51343dd84d6 0x236430483dd0833))) (q (q (w 0x51c10186af0d72 0x66e0cd8211088a 0x80e37c85270d5d 0xd140f68751041d) (w 0x72c0e78b048423 0x234c13543dd83a2 0xef4107855108ce 0x10340cd83710872)) (q (w 0xf741018951084e 0x79624981e48847 0x36627388dd01b1 0x1fc451381890ff5) (w 0x9ac1ba8555028e 0xea455944238846 0x171429385d888cb 0x83c1dc88208917)))) (q (q (q (w 0x80c0cd802f0846 0x6ec26b43b987ba 0x101c21e89af0186 0x20841e588c906ee) (w 0xfc06d81248847 0xe74232814681b7 0x36a1cec26b06da 0xe7206dc32501fa)) (q (w 0x1394192c343067a 0xbc10183dd0956 0xf1c192433d86e2 0xbc10183dd067a) (w 0xcbc21c432586e2 0x51c20a83250aa2 0x80c1dc8423041e 0xcbe1ba802f0336))) (q (q (w 0xcf630485270c3d 0xee421181ed041d 0xe76017819b0406 0xbc1dc8211065d) (w 0xcbe0e28b048423 0x155451382870599 0x36e06d818b059b 0x108c10783dd0672)) (q (w 0x264c10882030772 0x10e41e3843f0252 0x1fc4017819b064a 0x127429144158aaa) (w 0x36410381c7082a 0x1482103c02f0772 0x13241ce83b903ca 0xbc0cd83250872))))) (q (q (q (q (w 0x62a103c20703cb 0x83c3cc852304ce 0x66c10183b90846 0x119c1358211005e) (w 0x12f406d834284cf 0x1fc406c8267160a 0x155410381e50966 0xee4211820f07ba)) (q (w 0x4a44c982110406 0xc9421c83c7087e 0xcba06cc02f0336 0x80c06c81c10386) (w 0x3660cd83251326 0xb340bc82970315 0x15543f881e1050e 0x80c1dc8423041e))) (q (q (w 0x289c0018129005e 0xc940cd843f01b2 0x132c141818a81b3 0x1fc428f87c5059a) (w 0x10e409480d9038e 0x108c1078555087e 0xbc0cd82030772 0x127c5a740d9864a)) (q (w 0x1ee428f89511296 0x219425c84e301ca 0x36e0cd802f01b2 0x1f244ba83110431) (w 0xecc55f87b901b6 0xbe017819b01b2 0xfe43328a090b75 0x3661fc835707f6)))) (q (q (q (w 0x190206dc4950a2d 0x83a072c5dd053e 0x66e206841314f6 0x74a0a6c0d10299) (w 0x143c441d391d2 0x7ec040830483c3 0x7ee0768a1283cb 0x101a101c089003d)) (q (w 0x2c2103c3c30842 0x9f400d807f06b2 0x13840b981130222 0x15bc23a84710702) (w 0x194436286cf0ff2 0x1fc4071810d083a 0x1a5436c85e90ff2 0xb4c568401b8a1e))) (q (q (w 0x4361568a1c8163 0x1f9a023c1f3008d 0x23042f941118826 0x7ce27c85a48227) (w 0x84616282bf05a1 0x187210cc8e51191 0x16d415f41f383e6 0xf2c21e89b1071e)) (q (w 0x107c1e1884c84cf 0x111423742838676 0x10344a583711042 0xea4375872d0a9a) (w 0x1e1430585090e06 0x142c010850500a2 0xefc477429784ee 0x11841b485a301f6))))))) (q (q (q (q (q (q (w 0x221422283390fd2 0x21ac53d8423109a 0x1e143058703052e 0x142c01083cb0dd6) (w 0x1c84282805104ee 0x843c282830a12 0x141402882770a16 0xb94174801080a3)) (q (w 0x17cc24487268507 0x1dc24842978d3a 0x1de52a817702e6 0x1fe401288cd0d4d) (w 0x110c1b6876a859b 0x32431f87070e4a 0x5da064c5d5019a 0x7bc18f42d1859a))) (q (q (w 0x4841b3859483df 0x2c4c1304121823a 0x2c4c0a84261834a 0xb4e2f5870682a3) (w 0x1a9c2fd80e30d1a 0x9840a8817b004a 0x31412780bf0192 0x38c16940c98c7e)) (q (w 0x1a3431f831b02f6 0x94064866d0d4e 0x98608a82d082a3 0x87c0eb82290ae9) (w 0x26ec07481f70446 0x19ac1308175025a 0x1a9c16687330de2 0x1e430d8115004a)))) (q (q (q (w 0x6940d0863f0baa 0x1a340a885fb0636 0x32412e82630cda 0x16dc2fd4151804a) (w 0x1a9c166817301c6 0x207408a8129004a 0x19b431f868d059a 0x54409480250192)) (q (w 0x23a418540c9822a 0x20520a8c1a50636 0x5442ea417f82fe 0x75e34682cd02fe) (w 0x75e0eb88bb0c35 0x9435383050e7d 0xb0c0fb85d500f2 0x75c094868d02a2))) (q (q (w 0x1e0a064c63f0192 0x17ec01286a7059a 0x32608a80c90c7e 0x1a3406483d50c7d) (w 0x54609f88f08193 0xf641be83550f99 0x25e42e488ef1156 0x12443a280890752)) (q (w 0x4540bb80ef02ea 0x1bc4335863f0112 0x9435382cd0e66 0x1c9434680c90d7e) (w 0x8c410140c98e0e 0x1bc433587450e0e 0x4542b7868d0e66 0x32631f80c90dae))))) (q (q (q (q (w 0x3be3ba88690885 0x25e41d483f30741 0x75e42480c8822b 0x17ca101c90d0191) (w 0x26d406442299636 0x8a452d85e884c3 0xb9459e84dc859b 0x8a42f482cd05d2)) (q (w 0x8a62f98b21030a 0xb3632087e70c69 0xb46352856b0d39 0x207c169c20d0631) (w 0xb4a182c2d9004a 0x97c18c42d385b2 0x71e0e382d910ae 0x19042eb818d0e4d))) (q (q (w 0x16fc43c817484bf 0x18d2188c0250617 0x11143f58311074e 0x217c42b8a050252) (w 0x69450e820d042e 0x843ac867902f6 0x83618282d9004a 0x287411d8a65038d)) (q (w 0x834169885f0cf2 0x287411e8a1e838f 0xb6418d81c70c5a 0x191a106c71109da) (w 0x210c27588570952 0xb64086802512ca 0x1bf2086c20d12be 0x1a0c39085cf0e2e)))) (q (q (q (w 0x128c44a420d870e 0x94421885712ce 0xa5e4ed8296842f 0x39e2fc80e70d49) (w 0xb4e16c823d0631 0x15ca182c4a90611 0x18b412887dd049e 0x24ea128c89f038e)) (q (w 0xc1442b854304da 0x1d64128426d85b2 0x37c169862d04da 0x9460e3802502f6) (w 0x94431a86f508e9 0x4340bd8a2b0fd6 0xb6418d810d076a 0x18d451486b2821b))) (q (q (w 0x1e42d342518c7a 0x94203cc9db0b9e 0xc6c0bd80250616 0x943ac802105b2) (w 0x69411f81f10252 0x43450e82d90636 0x279410f41c7838e 0x24fc0fb82250fe2)) (q (w 0x287418d81a5038e 0x9416c810d0eb2 0x71e18c856e821b 0x32211fc1db0041) (w 0x13044f8425189ae 0x1af42b586b484db 0x11dc262825085a7 0x15ac40642d9877a)))))) (q (q (q (q (q (w 0x1dc4313430595be 0x8f418243098c76 0x1cf2185c56f0476 0x1b9a188c7210ad6) (w 0x322192c6ef0ad6 0x7c4182432f8f3e 0x12e44a589190a46 0xc9437084850976)) (q (w 0xcee2f6886c83e3 0xd56402894b15c1 0x12e419d88af08f5 0xc1440283550672) (w 0x1b842b782eb05ce 0x14f41cf42eb864a 0x7c42a184ed0616 0x76417581c7044a))) (q (q (w 0x15bc01282d10622 0x9e418841c78dc2 0xb442a6890d0bea 0x7c62b786e1004a) (w 0x153c2a68af1073d 0x7c406482470042 0x1b840e3810d05a6 0x7642b7802505a2)) (q (w 0x15bc01282d10622 0x252c48c41c78fd6 0x153c0e387f083e3 0x322123ca97038f) (w 0x71c43041e183c2 0xb4611d89e484f3 0x176a169c1c71579 0x17344b942eb804a)))) (q (q (q (w 0x943ea81c915c6 0x462182c2eb0112 0x2a0c01282eb00fa 0xb441758089060a) (w 0x1a640448aec80fb 0x9403e80c90a0a 0x18bc04486de80fb 0x282c55e8afe8233)) (q (w 0x12e40f842d1838e 0x7c60e88a21021a 0x2bfc0f88a7f0c85 0x18c431e860105a6) (w 0x111c0d1817b0232 0x9160e3824485d7 0x91438581f11079 0xbac04485ef01c6))) (q (q (w 0xb440bd81a3034a 0x943ac876d0232 0x9164f280c900fa 0x9f2081c1c70205) (w 0x17bc07182990ab2 0x943ac86310e12 0x1bd420e82cc8533 0xa6404486410bba)) (q (w 0x69422380250eda 0x2794122807d02f6 0x9161e580c880fb 0x13ca14cc4d30191) (w 0x130427a42cd8982 0xbae3c680c885a3 0xc4a182c4cd0191 0x130412e430b838e))))) (q (q (q (q (w 0xc460e3847484bb 0x322189c1c708e1 0x71c289432589c6 0xd6626083d28677) (w 0x11ca1b3c3d10191 0x71c299437d838e 0x95612a80c8870f 0x32212cc2590191)) (q (w 0x71c187425784ae 0xe760e387a6861f 0x11ea1cfc4c11071 0x228c06443a18982) (w 0xece42c80c8874f 0x3221dac1c70fc1 0x130432343898712 0xf0e26089608773))) (q (q (w 0x32212dc1c704b5 0x224406443c7931e 0xf464dc80c88797 0x3221e9c9b70191) (w 0x13044dd43d593ba 0xf7647080c887b3 0x3221f9c4c10ced 0x13044d043f9933a)) (q (w 0x107e26880c8882b 0x322232ca7b0191 0x178c064438f871e 0x11c644d80c888df) (w 0xdfa239ca990191 0x10a4064437f8982 0x11d645780c88853 0x32223dc9710191)))) (q (q (q (w 0x1304545448592aa 0x123e55f80c88913 0x1ff2248c5870191 0x1f5c0644493838e) (w 0x127e0e38592893b 0x2b6a231c1c708c5 0x13044b244ad838e 0x12f62608800896b)) (q (w 0x13c2262c4c109b5 0x13043a644c98982 0x2f60e380bc8997 0x322266c4c10bf9) (w 0x71c00c44d196b2 0x134e0e3868a8033 0x322180c4c10601 0x13041ae42ef85de))) (q (q (w 0x32e06580c886bb 0x172a26bc4c10e95 0x208406444db838e 0x13864f380c889bb) (w 0x322271c4c10cd9 0x16bc064447988f2 0xab615680c889cb 0x32200fc1c7003d)) (q (w 0x133c06444e790ba 0x13ae2608a78899f 0x22da022c4c10089 0x71c04b44ef838e) (w 0x71e3f680c8812f 0x322019c0330191 0x13043b344f18dd2 0x13d62b280c889e7)))))))) (q (q (q (q (q (q (q (w 0x322225c4c10895 0x1f6c064450d8f46 0xc601880c88a27 0x15ca28bc4c1103d) (w 0x130402e45218982 0x108e21180c880bb 0x322299c56d0191 0x13042e844e989d2)) (q (w 0x1c626080708a7b 0x3220cdc19b0191 0x69c064436986d2 0x85610a80c8834f) (w 0x3222a5c4c10be1 0x19ec06440b18162 0x153e43580c88a9b 0xb52103c2070191))) (q (q (w 0x86406442d58982 0x99e13380c88433 0x85a064c4f70191 0x130403e42178982) (w 0x13063b086bc80fb 0x91a27bc19f07d9 0x13641c345078a0e 0x13662828246870f)) (q (w 0xc4a1d2c3a506f9 0x10341894565888a 0x1a7420685648ad7 0x15be189869c8adb) (w 0x1d7219cc3391545 0x181c4cc8573881a 0xdc422b83b88af7 0x15ec34e433f867e)))) (q (q (q (w 0x15ae2b5869c8773 0x15ee0c7831b0d29 0x267c2ce804102ad 0x1a542e1815d05ca) (w 0x63c0c6857b0bca 0x1a741dc856d0312 0x1a8434b87570c4e 0x1a54458860682af)) (q (w 0x189c34e87a50306 0x60c34e415d82f6 0x1a721dcc6070c4e 0x1a722b6c6270312) (w 0x15ee2e18627031a 0x1e9434a83790b39 0x1e9434a45878772 0x165606a859d0b27))) (q (q (w 0x2b60bd85870159 0x5ec0ac83170b25 0xc7c34a41598772 0x28e051817b0f4a) (w 0x164c2c3c2e50b39 0x1a840938757014a 0x16541dc817b0d2e 0x5ec05680a3014e)) (q (w 0x23a44cf40a38772 0x27c3d28695062e 0x27e0bd83b90146 0x5ec0578587009d) (w 0x23a4141404f8772 0x1a540278099062e 0x1a8432580c30f4a 0x474014809f0772))))) (q (q (q (q (w 0x582027c0a302f6 0x13c033805902ae 0x28c1dc817b024e 0x5ec0ac80ae809f) (w 0xee202cc04f013e 0x13e02780590b2a 0x164a02cc21305e9 0x13c02083b9133e)) (q (w 0x1a8446c83b88133 0x27e34b804f0086 0x5ec06a859d062d 0x28418b40a38772) (w 0x1a54051809f02d2 0x5ec02780990f4a 0x1792027c57b0772 0x2a02027c04f0ada))) (q (q (w 0x68c0de409986e2 0x2860178246813f 0x1c22051c6550041 0x1c82052c8470676) (w 0x3c13940ad829e 0x4c200414f8012 0x19840c185b082af 0x19840c6801482b3)) (q (w 0x58607f8660802b 0x18d20dec8cd048d 0x9e435a42139642 0x940ae8183099a) (w 0x9e2139c17b0cf2 0x9cc30482838a52 0x5ec33c802502ba 0x19e418081bc84e7)))) (q (q (q (w 0x940ae850504e6 0x15920aec17b00ae 0xf5c46941bd809e 0x1212139c3a9132a) (w 0xf4413080cb018a 0x1194543864a8197 0x91434b88511296 0x1a84065826104b2)) (q (w 0xf742b5846485eb 0x1a84065804f0286 0x10340de4317888a 0x99a0dec69d08ca) (w 0xbd40de864b0852 0x1a84065826104b2 0x159c34c41bd862e 0xf74232840d04cf))) (q (q (w 0x32c0de843d0286 0x6f612286a1009e 0x37434c85eb0ce9 0x25ea17ac627009e) (w 0xd1434c86750eda 0xdb431382f50816 0x15ba17ac24509ba 0xbd4222840d009e)) (q (w 0x189c181860685eb 0x192c54383690d26 0x37425581d70186 0x6f417a84650a9e) (w 0x1a720dec04f048a 0x19d41a4808908fe 0x8435186990d4a 0x13c2b942f5837a)))))) (q (q (q (q (q (w 0x13c13343178d3a 0xf408e42678f82 0x47601289ee807b 0x18e219dc503102d) (w 0xea441581db0112 0xe3c380865d0fe2 0x72c2438481016a 0x1c7c3fc81cf03a2)) (q (w 0x2ad430a43b98e62 0x27cc3e782c5026a 0x1fe40e781d10396 0x7dc3b841358e3e) (w 0x1fc4118813487a3 0x7440e589f30542 0xee439887f9039e 0x1c04469882a826b))) (q (q (w 0x20fc32e816b077a 0x4d4017854b071e 0x7440e584870902 0x4d640b8551039e) (w 0x744289822b107d 0x1f3c17987b88457 0x271a179c1cf03a2 0x158a1c7c6a109fe)) (q (w 0xbcc33987f10552 0x7440e589f30d72 0xaa639887f9039e 0x120423885010e59) (w 0x4d41c782a9090e 0x1ae4169822a826b 0x73c09a80250c5a 0x8aa154c1cb03a2)))) (q (q (q (w 0x74431682a90a0a 0x9435081cf0396 0x14bc2a9422b826a 0x1c0441583a90a22) (w 0x139434d873702d6 0x9405a8513107e 0x72c1158673026a 0x1cc412381d1039e)) (q (w 0x72c08e8134816b 0xe3a08ec1d1039e 0x2d209ac135004a 0x2d638f8135023a) (w 0x198208ec2d70639 0x44c391406180c2 0x4d60cf888c8227 0x163a0b5c6590e9d))) (q (q (w 0x127c31541cb802a 0x7463ca86c0839f 0x1d9403481a107d9 0x45c09e80b5001e) (w 0x9400181070216 0x41c0d081ee80d3 0x114208bc0250006 0x41c08b8893016a)) (q (w 0x68409380250006 0x1a40128003020e 0xc449810680d3 0x56c50d4107804a) (w 0x91a034c069020e 0xca40e1410780e2 0x2d41a1411781fe 0x68605a876e82b7))))) (q (q (q (q (w 0x114a0e1c0b50ec9 0x2d400841ef816a 0x3605a800c8023 0x14da003c0b5000d) (w 0x2d44a5422b816a 0xbce05a83888553 0x236218ec0b50ead 0x2d44a84329816a)) (q (w 0x23e05a808e8687 0x245a1c4c0b507a9 0x2d43df438f816a 0xf5605a86688773) (w 0x11d21ebc0b50fe5 0x2d424243dd816a 0x100605a84de87db 0xbba0a4c0b50291))) (q (q (w 0x2d42c642ef816a 0x30605a80c088a3 0x55a229c0b50e31 0x2d40654157816a) (w 0x32e3e3827a816b 0x73413dc3d50cfd 0x11c62da8298839b 0x11d6194813902c5)) (q (w 0xc8c19087550dc9 0xc7a190c6dd0dda 0x8142794323834a 0xe2c22544818286) (w 0x1ca21c5c7290c86 0x112c04481670312 0x14943d580ff0c86 0x3ec1c5448581ba)))) (q (q (q (w 0x1de438584850836 0x14942aa84cb0fe2 0x121620684068717 0xd2c0ad881113a1) (w 0x1be432180890812 0x76424283c1081a 0x1d0c2aa83a10fe2 0x1eac38585250d56)) (q (w 0x14941c58485079a 0x176401b81248717 0x5d40bf85ff02f6 0x10342aa861f07de) (w 0x149438580890a4a 0x4fc09485550fe2 0x209429284cb0c86 0x1eac321870b0112))) (q (q (w 0x1fc41c581290282 0x149435584cb0aaa 0xe2e0a184f282ff 0x132c0bf800b0901) (w 0xafc4e984b282ff 0x1206102837713a2 0x1eac082857d0811 0x132c1d085250902)) (q (w 0x1216206817f117a 0x187c32181810f0d 0x1214243c129027e 0x5fc01286db0e16) (w 0x5fe29284cb0aaa 0x1b6c2658555090d 0x1216292870b004a 0xa7c16182b30f41))))))) (q (q (q (q (q (w 0x4043d5844b040a 0x149401286db020a 0xa7e2658897090a 0x81410083d5036d) (w 0x84429c84ac8567 0xa2415980250db6 0x149437c8897053e 0x1202108c4cb090a)) (q (w 0x11440ee87ab0742 0xa7c14482b30422 0x132c29286f9112e 0xf7c21e4211890a) (w 0x26b43bc429f8782 0x84429280250db6 0x149401286db1106 0x15543f885250c86))) (q (q (w 0x11460c381e88423 0x31416a83d70835 0x132c161898909e6 0x112a240c3710422) (w 0x1fc40e18afb03d2 0x1aac37c85551192 0x4fc38583710422 0xddc0a087ab086e)) (q (w 0x120429284cb0c86 0x20bc108838a886f 0x1b6a1c5c4cb086e 0x14942aa83d91046) (w 0x9d21ecc44b0996 0x190c04483d90252 0x102438580dd0fe2 0xf040ad834b0246)))) (q (q (q (w 0x15541c587ab1192 0x20bc29282110df2 0x190a13ac4cb086e 0x4a409f861f07de) (w 0x112c27984cb0a4a 0x1aac37c82750386 0x10dc41785250422 0x2bec4bc42758996)) (q (w 0x1de404c870b0e52 0x1224292817f0726 0x5fe13a84cb086e 0x1d0a13ac1890625) (w 0x1fc410886ab03b2 0x1c2a108c5250aaa 0x7dc10882230abe 0x5fc29285550fe2))) (q (q (w 0x84621883d682ff 0x14a42aa8aff0fe1 0xd2c044858e8717 0xaa411584091076) (w 0x106c17d85410992 0x8443f884af0942 0xcac1c5817f0aaa 0x1f4316421186e2)) (q (w 0x3dc05581a9047a 0x1d6039807513ca 0xa0203ec2f10ab1 0xee2055c47d0112) (w 0x1d207bc15b0782 0xec1b582a9082a 0x1e444e581230696 0xf0c07b89e50012))))) (q (q (q (q (w 0x23e42aa87f10012 0x3de0bf838b0422 0x3dc2c7808902a9 0xe2c108882f0fe2) (w 0x1cd40aa40f78aaa 0x107413a41a98b1e 0x1fdc22284cd0423 0x30c07d843d0c52)) (q (w 0xbc40c864f079a 0xd7c417422b8a52 0x4640aa8aad135e 0x3141af42758112) (w 0x9d42c78141105e 0x3dc2aa822b0fe2 0x111c1d280748457 0x23e421f844502ba))) (q (q (w 0x142798201095e 0x15543f880ff0046 0xf0c07b822b020a 0xc7450a427582fe) (w 0x151c140c43300ea 0x1410084a3056a 0x3fc01181050012 0x155407b822b0fe2)) (q (w 0x9d409f817f0786 0xa0609f8280856b 0xd8c1b085230155 0x5f44858075076e) (w 0xad428b8281042e 0x5fc1e18275027e 0x8c0828009000a 0x8ac2aa87f101fe)))) (q (q (w 0xdc4244402381ee 0x29f41f740758972 0x270c10840ab8642 0xd4405586b50642) (w 0x18241a0886d02b6 0x51429e86290fee 0x206432686b700e2 0x41407f8023005e)) (w 0x3dc1158009002e 0x11c17f0a52 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,5387097863744825597983),(12,136351723864161),(13,614076294640189573401684738079),(15,2028404388097168380447688350752782),(16,14362787926),(17,968349794442305551),(18,1581239),(21,12215181455),(22,118761685377159),(23,16711630971),(24,896319142465953906),(25,56524034345510701504708722),(30,6235720156976914792583),(34,9187428918740993122419),(35,128102769434758),(38,90067261218790183321042982),(39,12214255649),(40,974903),(42,170160791865559531420650877358519016087566),(43,12886179873),(44,9298023808194401697969),(46,112712425103475),(47,139102986346675),(48,864771402066083873),(49,963853890657984601),(50,136352327729185),(52,869281049879920779),(56,102265118482547),(58,139101979623539),(59,963137300016918435932225585169),(60,819734303461466143),(61,7932973750639742083210),(62,819711210428882959),(69,14362271856),(70,20438908871767922594345081297543888927),(71,98968060395688),(72,12885540897),(74,105559626489920),(75,46547997923662166885662742),(76,120960037904541),(79,106115422724241),(80,136901680873534),(81,7896026148918587023374),(82,74960485185551324452552782),(86,12885737505),(88,869297544567668850),(90,1017931725769457778),(91,282270278373146871828672757766),(92,2028471242300489109506482273075206),(93,85772107784223),(94,386283235939721033750814588990),(96,66800678679076634308558996),(100,118207097659506),(101,614076294639937354777303072799),(103,64987511238522682488291475),(105,64383048328715367900954771),(107,9150233644884560633903),(108,819720009273761874),(109,4464643552723061112888),(111,117659959230487),(112,5111711971772808855189187672096916),(114,1116976274834137118),(115,819738702582046743),(116,117570471175457090184601610),(119,63471557364638282770800654),(129,67078329974839),(131,837755850273480766),(134,139102583791803),(135,869293696008462448),(136,544988887064903712),(137,5608355186743536115744),(138,34155733464320174276665358),(139,65289927138348528850583690),(140,13086613519),(141,139102315061402),(142,869297544232173725),(144,58336574443642661029150854),(145,118210990121095),(154,66496713050082214595928203),(162,102265051635847),(163,138550948356192),(164,9334894775043940892811),(165,1116998272918429726),(166,56826413324833400894414988),(167,107215269806113),(168,106115422896285),(169,3793251339715486174726322009661454),(170,80273610948686),(171,64987289796530653948436616),(172,5756041752418271371295),(173,116561924391106),(174,139098690838561),(176,7932789085461021802592),(179,211686776753012750),(181,1135043459901522009),(185,279240771163602966),(186,279240771163602958),(187,279240771163570190),(188,279240221072211982),(191,138552894513267),(194,10201727009),(197,1135009372893569078),(200,508942496047685664),(201,14362001441),(202,106115557187614),(204,810742502202245148),(205,6862796847897752903769),(206,12886081569),(208,119311240405195),(211,1017931725836279922),(212,657601420891504655),(213,102265051004955),(216,3800470679781707800623),(218,12282192019),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(222,118209714733110),(223,14905419600110310195234),(224,873791246241448070),(225,977399330331181209),(226,873797843311214726),(227,102816619053134),(229,657604719695413281),(230,1121499123834855559),(231,9150449851747977658398),(232,74960263513865816224776230),(233,7195099482442398113937),(235,118211057238130),(237,463918595744325646),(239,12215189671),(240,118207567519858),(241,4169256924873861881881),(242,3800385095994014294027),(243,7084058684394849173536),(244,2914833287466285522969),(245,117660629655616),(246,1135009368933851207),(247,139103053611202),(248,9335174004269829808309),(249,74959156763271189135605788),(252,122406174417886809864421391),(253,35666521691356002297102355),(254,1135019269840666778),(257,1139547610090487922),(259,968391028141899890),(261,9298023790046486437952),(262,9664462935),(263,14362820694),(265,85772107784222),(266,134152969150578),(268,76171477238713925323776114),(270,864753254016565286),(276,10200817688),(279,1139526167331815457),(281,1135024762096869462),(284,102814740168816),(287,7896026175310087708686),(289,7158178974346951868550),(290,14430134386),(291,8188248126),(292,7969754632302258978961),(294,1116998270905221176),(296,124258908258418),(298,102816619585650),(299,100617327632498),(300,102816350888050),(301,7718363195),(302,819754100241612915),(303,136349106503713),(304,124259243802738),(307,136353804632118),(309,138550948356174),(310,9335169523759611019379),(311,432381302113951776),(313,160632719458595809547941876949767212777506),(316,67077927297079),(317,1121499123834781831),(321,7718002743),(323,1135009368933523471),(327,1117010367815032890),(331,74960116115549764865998895),(332,134154512908402),(335,14430150810),(337,4169428079254035374094),(338,304567404733485990960005644319),(340,1121515618656944322),(342,139104932470898),(343,914274159763382286),(345,7158178974346415235218),(347,105556404985886),(348,7986896926),(349,553999935684001830),(358,1117027411990839411),(360,1135041810500321395),(361,7919788091),(362,950359589014364275),(364,97863179329587),(373,7158178972145177116786),(375,968374535534567538),(377,9335174016915689980018),(378,100063208980511),(379,4464634545523806445655),(380,562985691509047338),(382,6752183906659150979086),(383,100614307520609),(384,102262836715550),(385,265729972281516054),(386,124808731189362),(387,2914833287466285522966),(388,819681523614957598),(389,292768064398032928),(390,107214934532267),(391,292768064666533920),(392,53332220182560),(393,53332488683552),(394,995357646566055968),(395,14564114486),(398,121510599205058),(400,67),(401,106114684493969),(402,139104933027954),(403,23757471843),(404,121509458231453),(407,1139547609016713330),(408,122408351372412926619615298),(412,136354006147224),(413,105561304490071),(414,1135009371148738588),(415,139102583890035),(416,1139528917520498842),(417,1121515617918664857),(419,4353868498393367126038),(422,118211594076294),(423,63),(426,9335174015815440154793),(427,5839052830),(428,963886882650996851),(430,923348986836131955),(431,111612981035162),(435,14161174642),(436,118208037216370),(439,181424519471114),(442,1135009370880303128),(444,106115020071065),(446,53332488618016),(447,9298262513267900473459),(449,102266796171322),(450,7564079388915934544008),(451,1103450636370542652),(452,9334971345585199857778),(453,102262836715535),(455,119311106113690),(456,435806883542358030672054009992),(458,66800826302568819349110920),(459,102265051283483),(460,103366643605651),(462,292766965087731744),(463,1103499570611110003),(464,1859699),(465,43435675926542),(467,842273745968128114),(470,10470162465),(471,117269494288329120636485649),(473,842273746773524594),(474,67076048273463),(476,1139526168003281090),(477,65289410557456870878118033),(479,10201382945),(481,139101979762803),(483,124259378307186),(485,120956816351346),(487,7932807100959110078600),(488,770172164820566063),(489,124259243827314),(490,842273747176317063),(491,995413729243398294),(493,117657945636953),(494,9335174027360043810930),(495,14832820437),(496,12886147105),(498,549504033309073455),(500,445706776931594768344413257864),(502,118207835979890),(503,247715023881977881),(505,134705007009907),(507,215426654961332035493298389006),(508,846779544618819698),(509,531473140380483606),(510,531473140380385302),(511,531472590289027094),(512,98967590625448),(513,14429905043),(514,4169428079254035619857),(520,105557411495958),(522,1139547057717354611),(523,1139513522210095258),(524,9297996750306779865117),(527,9298276030114096889970),(529,990910679707304050),(532,118208976740466),(534,4464580493531110973495),(535,614076294640013903875803447326),(538,45942723276032671159156767),(544,1139547057717338269),(547,6442835983),(552,2914878327861612371993),(553,75263565325837645441851527),(554,7859033637662647066764),(558,116561924391024),(559,8597155608787634299030),(561,9150021960307166150673),(562,118761685311602),(563,138550948356198),(564,54408192786748712834834463),(565,3210012709596625575950),(566,2914864812663677116438),(567,102816619225202),(568,9150580471538992431218),(569,138555109695602),(570,60453449164196759454515347),(572,107214867447922),(573,118211527385202),(574,9150269650588613861408),(575,508960089508986894),(577,36574359983907315428810799),(580,129755929460851),(581,1135009370343432208),(582,869297543829495962),(583,1139547609687883890),(584,139104932790386),(585,8389574715),(588,16644907208),(589,16644907176),(590,120958829617266),(598,292766964349526048),(600,355825057190502431),(602,6936818044912748806259),(603,463901001410535438),(606,14362271859),(607,4464621008333423632416),(608,864793393506418749),(610,16643973235),(611,5312873983303705903118),(615,1139547610090717298),(616,102816619348082),(617,909811793634459680),(618,36574359997414816983998489),(619,136351656632435),(620,67077927321655),(621,436899746691678225),(622,120960709116018),(624,1139513522344271986),(625,851280397144834163),(627,842273747041992818),(628,1139531664151781490),(629,1135041810433212531),(631,544988887400505376),(632,6936818045460558168178),(633,6899902032168378056819),(634,1121514514984001650),(635,61963241226527355190780044),(638,12214788126),(643,67077122220094),(646,102816619323506),(647,1116998272919207993),(650,4353679326865904680982),(651,9334894774494520754291),(652,98967590600782),(656,963881381267652723),(661,1837536825943408698),(665,1139531664957284466),(666,7516577807),(668,1135012667535532079),(669,105558351159343),(674,247715023680618510),(678,102816619257970),(679,118761685434482),(683,4169401058206027358240),(684,100060793004071),(685,1134986279256711183),(686,68727597850686),(688,563003285641101341),(689,4612194960923368480800),(690,121502545149984),(692,995407130697097386),(696,16643973198),(698,14315123789751604543522),(699,14942159955973048975366),(700,15089733908562725388294),(702,13356163207),(703,4538444013425616412704),(704,76169041809058652980764698),(705,1783493630414962746),(706,9150404801458388541468),(708,11031603344631304355874),(709,100062068351030),(711,80273610948638),(712,869294244153655329),(715,15052993570294320398402),(716,563016481593065532),(718,7121262966551994310710),(719,1139516821147631786),(720,819734300173066256),(721,80273610948710),(726,80273610948720),(729,1116972981198831736),(732,3837386685927263756335),(733,100062403944471),(735,391843406298734618),(739,136353803452446),(752,4169401060405050335257),(757,355810211233259542),(769,3579024168757156331537),(770,508957340729606174),(773,12214788208),(776,508960090381090833),(779,102265051201563),(785,463919145969926223),(786,517946946456313882),(807,837749804301860922),(809,864771402066083904),(810,391843406298734606),(816,80273610948704),(832,4464404833902378016800),(835,9298028294199628144764),(836,6973414248747798872089),(881,12214788183),(890,6510223390),(891,102262836715632),(903,4538191809097368862745),(904,1121530462466654360),(943,136347026006112),(948,292751570045681678),(950,100059182391311),(952,463901001410535466),(953,62870046285209169762017416),(956,138546720432240),(957,100063074705447),(958,2914864812663677116442),(959,14362288247),(960,16644751479),(962,16644489335),(965,13087752348),(967,508942495175229478),(969,1139513521673158810),(971,85769423691809),(972,100616656593031),(983,7084369463005371957271),(984,106115422855322),(985,3210012722241076453390),(987,1802435),(989,136351656632398),(990,869298093518168209),(992,1117010367546597430),(993,136905573982361),(1000,136353804115998),(1001,136347428249630),(1004,9297807599673260302383),(1006,1139516821147631770),(1007,139100771729565),(1009,14430003350),(1010,563003285641371677),(1015,1121515068901105814),(1016,507950),(1023,216198623187427342),(1025,463901001544753174),(1027,102816619348115),(1029,136353804058713),(1030,98967590600800),(1031,972895731307823254),(1035,12885901430),(1044,515041091276016255618669183112),(1045,98967590600806),(1046,16980582581),(1047,118211057508499),(1048,869282699550007326),(1049,3793251339715486237786613404139551),(1050,120960373448851),(1051,139104060407989),(1053,1139547609418915918),(1056,1597594),(1058,105562780344367),(1059,1116998272918601785),(1061,118211594215559),(1063,7084297404314104045593),(1064,14094540954),(1069,968374535333167216),(1071,869297544030929050),(1073,139102986281117),(1075,4353895519991332724758),(1078,16980222106),(1079,463919145969901590),(1080,553978492321464352),(1082,1121499123834757255),(1083,118211594494102),(1085,968389930844643440),(1086,8154384215269987958920),(1087,553960348433203222),(1088,680086977596620831),(1090,128107601912018),(1091,6715119293819445829646),(1092,8006855301971831169081),(1093,508960090113048608),(1095,1022428728394137754),(1100,1116998272986169441),(1102,2914878323462559227926),(1103,698092029250625558),(1104,517962341498273814),(1107,106114214789265),(1108,14765670605),(1109,360331405596942367),(1112,139101174235293),(1113,118761685434439),(1114,680079280008585230),(1117,106115422724249),(1119,5903647236803349586055),(1121,128107534418070),(1122,139101174407328),(1130,265729972281491470),(1131,61579161247777),(1139,106114483200145),(1140,106114214731921),(1143,508960090381475872),(1144,869297544366366874),(1146,4464404833902377828377),(1147,4464621025927757422624),(1150,58035154348193384763744270),(1157,105557411618831),(1162,139104932790485),(1165,7969754636150751019153),(1167,698105774689484831),(1168,14161469587),(1172,7084369427269700411424),(1178,14765482123),(1179,1116992771199459367),(1183,1139516821147566234),(1185,16712106073),(1187,9335119975917305544858),(1196,1139540462862344349),(1198,139102986395821),(1199,1139547609687875765),(1201,139103389196475),(1212,508960090113040416),(1219,122105197422654854925770786),(1222,139100771664029),(1229,106115020095645),(1238,508942495779250208),(1239,873796744135131270),(1246,138554371711148),(1247,7342335622723857211439),(1250,837748699420827695),(1254,968385533603700886),(1258,508942495175229454),(1261,100062000963623),(1266,9664061455),(1268,4169256920475211390990),(1269,98967590600734),(1270,837768498281513018),(1273,864790096045736000),(1274,950316152130297935),(1275,111063292403859),(1279,65289410570967669760229511),(1285,106115422920864),(1286,869297543158308894),(1288,4353868498392762753046),(1292,120959836332171),(1293,14765236363),(1294,139101174456496),(1299,138550948356126),(1301,136353804386393),(1308,7986897008),(1310,4464548950739855573017),(1313,1134992876326101023),(1321,1135043453861634153),(1329,355810761995763743),(1335,995414279334748358),(1336,124806650757288),(1342,123615100178952994481725446),(1344,120959836577949),(1347,14094393483),(1348,436884901741330463),(1351,139103052218396),(1352,846779545893945483),(1353,76472675437228434505547921),(1358,136351925067834),(1366,102814740168782),(1368,106114684526745),(1369,138550948356208),(1378,76472675473257231524511897),(1379,873798942822842502),(1380,3800385093794521276447),(1381,74960115971425228323938335),(1382,6235720156976914792593),(1386,14362787959),(1391,98967590600816),(1395,864793391291850816),(1399,12214788211),(1401,36574359938868021761269782),(1405,138548935098401),(1406,12148154512),(1407,102258474082319),(1411,79171347398689),(1424,85772108308513),(1428,26297051441430848226975769),(1431,9150422813660022513722),(1437,106114684526737),(1438,106114214764689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d4055c9470911 0xddc1c582050286 0x1172011c17f0046 0x18bc0aa80ef0752) (w 0xccc1968337066a 0x273424440f78012 0x145c25d807b0afa 0x1ee100814302fe)) (q (w 0x53a069c3c501a5 0x22445a414f8026 0x846122840a82fb 0x91a10bc34f0a0d) (w 0xf6c269422b869e 0xe9a13ac72307e2 0xe5c0b94281913e 0x1b5431e818706d2))) (q (q (w 0x216c06e8281069e 0x9436a863d030e 0x61e1a781010bf2 0xddc49a82050155) (w 0x2ae3bc86f70286 0x13440c3c85b030e 0x129434485488503 0x70c1e383e70bf2)) (q (w 0xee4391837102b6 0x1d1c2a7887703de 0xa040178ab310f6 0x61c01286d50dde) (w 0x61c1444281869e 0xacc03d87928513 0x92c14481dd011e 0x1de437782530486)))) (q (q (q (w 0xa1414086f70156 0x16fc38a407b830e 0x1af437b82788157 0x61e0da86a50282) (w 0x4a405580c303c1 0x61c0da86a50c7a 0x18f40c187228157 0x4e405580c38c32)) (q (w 0x182c51c82ee8157 0x1fc20c3c0ab0116 0x6d61a7863d08da 0x77631e81890e45) (w 0x3ec2fc8705036a 0x6d605583ed01ba 0x61c0738063012d 0x18e0da87150156))) (q (q (w 0x1de1908077075d 0x67c073c043024d 0xca406880770ba6 0xc4c0b9840f072e) (w 0x1114397866706fa 0x18f400983430d7a 0x18c31e80f3069e 0x2ac21e88510e46)) (q (w 0x1a940da871506ce 0x63407385d280c7 0x17e4391834301a2 0x18f406181dd0652) (w 0x2144009806302f6 0x18e1b380ab087a 0x68c1bc810f063d 0x3cc0ee809680ef))))) (q (q (q (q (w 0x63423140978c7a 0x25c2fc80770ba6 0x2ac21e8445030e 0x1c8c38a863d06ce) (w 0xc0a03bc1b51016 0x1af403b86190186 0x6d438a863d01e6 0xb2c08d874880ef)) (q (w 0x1b540c786810982 0x2ac31e872300ee 0xd3c3a386bd06ce 0xa64165838680ef) (w 0xd9c01282570daa 0x18c03b40978e92 0x2acc04b40638d4a 0x202c18940778d7a))) (q (q (w 0x111403b832f0e46 0x95c05582ef087a 0x1c8a03bc36700c6 0x1dc04bc63d031e) (w 0x18e03180250daa 0x14175888f04a1 0xd9c22180630026 0x91a031c00b0156)) (q (w 0xd3c03186f7030e 0x39e0c3822a80ef 0x1400989af07ad 0x3340058851106a) (w 0x1eca087c0770156 0x49e1a7863d0a6a 0x1c5412986a50fe2 0x186436a8723032e)))) (q (q (q (w 0xd0c124419f869e 0x1c3c34085f90e8e 0x12d428b82c515be 0x68e1a787790d4a) (w 0x68c15884a90a85 0x1c8c0cb844310a2 0x1de408d86190daa 0x1b540cb84db0ba6)) (q (w 0x46c08686190e46 0x1c1408780e70ef2 0x20d4129824f088a 0x2fc4d780cd00ee) (w 0x2ac0058013000a 0x14d444340bf80c6 0xd7c221410f8c7a 0x1a920cbc0bf0156))) (q (q (w 0x68e1a7868105fe 0x68c3a3804504e9 0x15020d1c2c50862 0x140d1843f0952) (w 0x56c1e6871500c6 0x2ac43680130792 0x105c1008adf0e46 0x1b5405f82c3057a)) (q (w 0x2ac0cb83cd021a 0x1b520cbc0630ef2 0x65c3ee87df0f2e 0x18c3bc80bf0156) (w 0x68e07d83d6832f 0xb44086845b033d 0x334031883507d6 0xd3205fc24f017e)))))) (q (q (q (q (q (w 0x140058013135e 0xaf405f80cd033f 0xfcc21e40bf8156 0x2fc03180e7032e) (w 0x2ca42fc40ab8156 0x1c5419f815b008a 0x18f4061834f0fe2 0xb8416e82cd15be)) (q (w 0x4c3bc819705c6 0xf3405f870500c6 0x61c12380ab0792 0xed2031c077069e) (w 0xd3c3404077869e 0x2fe1a781728157 0x882066c0fb080d 0xd3c10f40e7869e))) (q (q (w 0x61e1a7822282e7 0x5da0cbc34f0615 0xd3c0ba4177869e 0x5e61a7817882eb) (w 0xc3a0dac34f04f9 0xd3c13f421f869e 0x88e1a7855c8443 0x2123c34f0c05)) (q (w 0xc842bb40018642 0x94e19085788493 0x28f212bc3210b2d 0xd3c3f84275869e) (w 0x9f61a7846a84f3 0x15213fc32114f9 0xd3c0264055869e 0xa061908330809b)))) (q (q (q (w 0x3a20fcc32103f1 0xc8405b40e98642 0x2f61a780bc816f 0x23200fc321003d) (w 0xd3c081408d8642 0x7ee1a781fa8207 0x7ca144c34f07ed 0xd3c47a41f3869e)) (q (w 0x3be1a780ee8567 0xa5a15ac34f0ef9 0xd3c0834297869e 0x9ce1908272820f) (w 0x6a2166c34f09b1 0xd3c07b41a9869e 0x2861a780a081ef 0x9e2168c129017d))) (q (q (w 0x4fc27342eb8bd6 0xbee03185ac85e3 0xbec11c84290585 0x24fc1ef84608607) (w 0x8e4214843d10a2 0xbec12c8069048a 0x8e41f643038606 0xe52181c3030473)) (q (w 0xe1426e830b871a 0x1c8c12385d3034a 0x119406486ef0386 0x91420580270e0a) (w 0x91c1f785f8848f 0x91e18180250d4a 0x30c12380dd017d 0x18f409f81290c32))))) (q (q (q (q (w 0x1c8c0ee83128187 0x103407f84450bf2 0x91423283ed087a 0x10f2061c3030186) (w 0x119420682450aca 0x41414541dd831e 0xdc41dc424784aa 0x70c3f287490517)) (q (w 0x18641f785f90246 0x1bbc0ee8129027e 0x103439180c30daa 0x212c12386a508ca) (w 0xbaa0eec63d048a 0x374382863d012e 0x30c36a81dd0472 0x1c8c46b86d4812f))) (q (q (w 0x776012859c8187 0x84a005c00b00d1 0x142c0fd40698176 0x7ee28582208177) (w 0x362109c4fb15e5 0x135c00d40d98dc6 0x2963dd80a48037 0x8aa11cca390455)) (q (w 0x64413c42478a06 0xc3e262822a8607 0x170a190caef0455 0xcbe352869d0c22) (w 0x1e613c80790c69 0x122c513818d028d 0x5dc1cd83fc8663 0xcd6122843c8667)))) (q (q (q (w 0xe120d3c1a70169 0x1a1c36d4337806e 0x6242ff8afb031e 0x190c394818d0bb2) (w 0xd3e0948174867f 0x95423784f10509 0x24c2ad81da86a3 0x2e2049c71b0756)) (q (w 0x8aa05cc3530702 0x12f411543538f02 0x174c0c6863c86bf 0x1ab40c7862886c7) (w 0x190c0c786da86d3 0x3be1d480ee86fb 0xc3412843818112 0xc360db81bb065a))) (q (q (w 0x4640ae80f70cc1 0x1494420813f0df2 0x14040db822b04f2 0x1b9a07bc5a3061a) (w 0xbe437c84cf0032 0x94401282410ca6 0x193c19681bb08f2 0x7dc07b864f04b6)) (q (w 0x8aa07bc5a3036e 0x116c3c541b78a4a 0x13e411542518f6e 0x2cbc26a85e685f3) (w 0x2140bb430d8d82 0xe16118801e810b 0x3ec0b043878112 0xe2e0bd88b082c3))))))) (q (q (q (q (q (q (w 0x6d21c6ca270455 0x20c4590439383b2 0x8a40bd8189030a 0xe563e9822a8453) (w 0x20321cbc17b063d 0xe5c11d823d1336 0x614034822902f6 0x187c0f986188453)) (q (w 0xde447381d283e7 0x3fc00581c083a7 0xde60bd88a68383 0x22fa1cbc3230451) (w 0x23c0a8439b81fe 0x8ec1bc817b1336 0x10c23a4151872e 0x57a1d2c0d5079e))) (q (q (w 0xe940e28067027a 0x2d21cdc0d50736 0x27b4012804f0506 0x5441cd828394e2) (w 0xde40bd822903a6 0xa0a0a8c3970476 0x8ec0a882d705ca 0x20320a8c379072e)) (q (w 0x6660cc89eb0306 0x5ec0e9c23b063d 0xa0c47481988507 0xa62141c1510452) (w 0x60c0f98299848a 0x4bc312829883e7 0xe540f986130d6a 0x1f0c1628025009e)))) (q (q (q (w 0xa0c173827104d2 0x5ec18d81510452 0xcf420c814683e7 0x5440bd81f3118a) (w 0x5ec1418a0b0506 0x7ce114859102a3 0x3c00980150c5d 0xf400340158012)) (q (w 0x2c0e5403d81fe 0x5441d6822901f6 0x4f409c81ca84e3 0x9c40904283875a) (w 0x8a40bd82e9007a 0x4860f98151075a 0xfc013880f02b5 0xf403781c3023e))) (q (q (w 0x58c0b4828301fe 0xeb4114817b0242 0xf60f98151002a 0xfe21280ff13fd) (w 0x116401f82710181 0xeb4114817b0652 0xf601e8151002a 0xfe003800d0395)) (q (w 0x190a037c103009d 0x30639485d9031a 0x109c29181c108bd 0x102401380468207) (w 0x2c08b4027824a 0x148c081803f004e 0x7cc00a817b084e 0xeb4114803d01a2))))) (q (q (q (q (w 0x94037400b82a2 0x2c12f852d0662 0x8a40a883ad1176 0x3041c583ac8017) (w 0x982005c1510016 0x107a00ac1bb0372 0x8aa013c1bb0372 0xcdc0e1403d80a2)) (q (w 0x5ec26e83e1033a 0x32423280090016 0xca421283e0807f 0x2c02b8465007e) (w 0x48c194403f8012 0x2400583e100ae 0x109c17c8064808f 0x15c09f803f00e2))) (q (q (w 0x15a01fc00b07c2 0x162037c00b0132 0x59406a806f10da 0x1b4057803f09ee) (w 0x11c004817b0386 0xf840ce803700ae 0x3fc01b81250016 0x2c0bd83e1033a)) (q (w 0x11e1b486b4807f 0xf82037c00b0339 0x1be005806f006e 0xf8403780ff0249) (w 0x2a02037c17b0016 0x2418e84210342 0xf840378057007e 0x13e408340998016)))) (q (q (q (w 0x1940d0809909ba 0x1bc18e84270842 0x2401f83e100ae 0x4e421d403f8016) (w 0x2864030406f879a 0x2c02b803f00de 0x2c169804680df 0xfc030813d03ae)) (q (w 0x2b204cc00b00ae 0x4f40eb80990a02 0x2c02b803f00c2 0xca40e183ba8133) (w 0x26400980fb01a2 0x15c1f0806f08b2 0xcfa037c00b033a 0x15c1e68139045e))) (q (q (w 0xdf439440998016 0x2641bb8060815f 0x266037800b007e 0x4d40b280d500b1) (w 0x29c1ad8a6f00ce 0x70c0ad80430152 0x19c02d837308aa 0x67402b83e102f6)) (q (w 0x166296832b0016 0x1164194804302ad 0x58c13480e0814f 0x3441e680cf014e) (w 0xfc0bd805900c2 0x2c0ce805707c2 0x18202cc52d0656 0x26402c813d0272)))))) (q (q (q (q (q (w 0xfc005805700de 0x1f8c43b815a80b3 0x18240c0862880df 0x29e07d81e08133) (w 0x1c4294809915cd 0x11ec02d87728133 0x68c19480610086 0x91419a81d710a2)) (q (w 0xf8401f817b027e 0x2c0a7819d00ae 0xb6c0af405b80b2 0x4ec54840a981aa) (w 0x1ac16f814d00c2 0xf8402c803f02f6 0x1ae005819d00ae 0x192067c2bf00b1))) (q (q (w 0xf8402d84270446 0x15c02c82e3015e 0x40448d40658016 0x354166804e81ab) (w 0x33c171817f00ca 0x2a4006805b033a 0x2c1f080570276 0x814035817b00b2)) (q (w 0x1041e7405b80b2 0x18409b80a90022 0x16401f817b00b6 0x2c0ce805707c2) (w 0x93c069405b80d6 0xeec020815b0022 0x55c09b80fb01a2 0x19c03680610386)))) (q (q (q (w 0x6740a7806b00b6 0x2c0bd83e100ae 0x9a005c059007e 0x1c405a4011838a) (w 0x1034459403f8376 0x42cd836e80b3 0x1960a1814880b7 0x6c4110824105b1)) (q (w 0x6c315406783b2 0x116c309401b8d9a 0x1b6199831080d7 0xc4437f86570171) (w 0x12c00e806d0626 0xff41fd80bf02ee 0x1c643786fd003b 0x1c4381806d0e41))) (q (q (w 0x1b41ab88a080db 0x1c6180822a80db 0x2a60d781ad030d 0xbd205ccad50455) (w 0x13bc38440cf81e6 0x125405240d391de 0xf72052c7030e12 0x35621583430972)) (q (w 0xc42070c2170159 0x94c2d540fb87ea 0x1dc0c94103864e 0x1adc57f838480ef) (w 0x34c3a341078c9a 0xfb410740d389de 0x47e1288472822f 0xb4c35e810704f1))))) (q (q (q (q (w 0x16fc1074107898a 0x24e04985d88243 0x13140838ae70455 0x4d654e822a820f) (w 0x187422d833506a5 0x4de09781290e9e 0x9143a1811b0c2d 0x8ac094877f09f6)) (q (w 0x4de0838135026e 0xbfa09cc2a504f1 0x214000413b820a 0x4b409585830d62) (w 0xfb408d80dd0c12 0x1b0c3268129048a 0x182413f852a8003 0x21617f80170c9a))) (q (q (w 0x104c04289f50235 0x410786b10252 0x1b0435a86c30d76 0x1ad2042c107026e) (w 0x1a4c35e8495085a 0x1aec000820f010a 0x609b81070d82 0x1d1a042c13b07d9)) (q (w 0x1862095c7090272 0x1cf209ec1ab11ee 0xe720a4c9790c46 0xa6c14e81bf046a) (w 0x1bfc32b8249043e 0x46c1de81490e0a 0x66c00b820f027a 0x4bc09482ff010a)))) (q (q (q (w 0x1c8a099c1310266 0x4cc37e8279054a 0x9aa095c2a70256 0x4ac099c7490272) (w 0x4ae0008137020e 0x45e06e80f3022d 0x62a09cc58510e1 0x1c2209ec74f0afe)) (q (w 0x1aa40a4c0f310ce 0x3620a6c5510e82 0x15fc34e414f8826 0xef4107814d029e) (w 0x4f422d811b066a 0x4bc153812b0272 0x41c09481370002 0x4ae04482788003))) (q (q (w 0x411581750ae2 0xbfc0cd8978826f 0x1b0435886bd0d6a 0x48c145806e8273) (w 0x11f400c813b040e 0xa9446a84470e12 0x1be122807b04f2 0x7e40df82c70321)) (q (w 0xa6c14e80bf01d6 0x1bfc32b8279135a 0x5d409587090e0a 0x4e408f806f041e) (w 0x1be08381370002 0xca41a282af09b9 0x4ec0a288770816 0x4e612282ff010a)))))))) (q (q (q (q (q (q (q (w 0x4dc03781330d85 0x1034222842280df 0x70a099c97911de 0x4ac0ba41378516) (w 0x53606780be827b 0x17ba09ec0010279 0x38c2a78877026e 0x9140de80bf01ba)) (q (w 0x41c0a6413784a2 0x409e8137041e 0x137209bc10700de 0x70c39483710aca) (w 0x83c2ff854f081a 0x2fc06e80f301c6 0x1bc09b86f90d56 0x193a000c1070002))) (q (q (w 0x75c201810506ee 0xbac358406f87da 0xdec029805a826f 0x3c4029c1db0746) (w 0x7b409b80b302e2 0x14b4094806f041e 0x16e35886bb0c9a 0x16c0ba828704f1)) (q (w 0x41c000852d026a 0x1be1bb85b280b7 0x1bc04282b30be5 0xfb40eb8101020a) (w 0x41c1a9812905de 0x402d82cb0a4e 0xdb4258827880df 0x514194834509ba)))) (q (q (q (w 0xfb41a688770816 0x91408f80bf01ba 0x4ac09c40858e12 0x13ec390811f0ae2) (w 0xd4c293822b010a 0x41c02d852700de 0x29c01f405b8002 0x14c413a403f81fe)) (q (w 0x8ac01f8375061a 0x1e1429686b508c2 0xddc14f86930d82 0xfb40eb833510a2) (w 0x16c0838001048a 0xa3c00e403f8252 0xfc10780f30d6a 0x7602d86930f0a))) (q (q (w 0x1164304403f817e 0x1ad41b887e509ba 0x153c2f3840d0386 0x41c01f80dd01c6) (w 0x16c34986af0002 0x16c349801d0242 0x402d87850926 0x444099820e8003)) (q (w 0x1b2436a8095003b 0x1b3436c86c7020e 0x2c1a940018002 0x4c4029403f8002) (w 0x2c0c9834902da 0xaec07e89da80a7 0xff42068279024a 0x6741f0803702f6))))) (q (q (q (q (w 0x2c0c980ad0692 0x10e41b6828880b7 0x188c0058193077a 0x3740b7891b081a) (w 0x64c0ce83e102f6 0x1bf4029805b0016 0x197c056800b0f02 0x286c03080170d6a)) (q (w 0x2034391875f0796 0x60403584e910c6 0xfc04c814700ae 0x76a01fc001031e) (w 0x1b4c437816f012a 0x64c36c86cd0826 0xbda029c00b0d92 0x14a02dc41304e6))) (q (q (w 0x7a000c001007e 0x8dc0cb403f8152 0x186118803e80a7 0x17ba029c29100a5) (w 0x224030406b8686 0x140451c872b04f2 0x186000802f0456 0x1ac2037c11502ed)) (q (w 0x186030870304b6 0x83a042c0fb02ed 0x22041f640a9842e 0x22a059c089069e) (w 0x83c04480850752 0x9e4017822b0166 0x146a042c0610002 0x91419282f3110a)))) (q (q (q (w 0x1c2c16583028117 0x1b7c00087050116 0x21438180a90d62 0x186000802f00c2) (w 0x1bf4391838704f1 0x186030865f0e3a 0x2160de8ad50141 0x57203bc00b00ed)) (q (w 0xaac28a40a188b6 0x2c0c980f30a16 0x2ce22d89588153 0x882078caef05a5) (w 0x6cc08140fb8ab2 0x3c601280f08203 0x3c401281bd0171 0x4a408b40b9807a))) (q (q (w 0xa1c22d860e81e3 0x40e19a81770112 0x83c32a808901f5 0x4bc09485510206) (w 0x3c629480f10556 0x12940e180b30bfd 0x91419484dd1152 0x2cc0a2834c8167)) (q (w 0x2d4122854f10ee 0x1f8c0718025022e 0x14a4079820f01ba 0x3c405f80b90a4e) (w 0x2ce05c8279004a 0x83c34c80cf0bd5 0x2e429480b3037a 0x20aa059c02504f2)))))) (q (q (q (q (q (w 0xbb45498ac50f7a 0xefc30b846708b6 0x9e405488030b42 0x64c079817b031a) (w 0x4a4012804f0016 0x2a605c82ab0166 0x2a4390880304f1 0x2c0c980f30556)) (q (w 0x2e401280b3009e 0x3cc4f281788153 0x94027800b0326 0x2d605982790152) (w 0x218c3de800702a9 0xbb41e58a1b0a66 0xa1c2f7860f08b6 0x62405a81790112))) (q (q (w 0x2c0c980f30306 0x9e40548025009e 0x2d605980b90a52 0x9e405a844702f1) (w 0x64c02780f30152 0x2a601280b30016 0x2a401283830455 0x6d413280b68167)) (q (w 0xd1421381d0816b 0x88205bc40b080e 0x12c0ec8083016a 0x69402181248097) (w 0x70c1e089c502b6 0x1ac402e80ef01ce 0x1af435a86af0046 0x1aec13c81d90166)))) (q (q (q (w 0x179c079820f01ba 0x2a4012869301c6 0x1af412280b680bb 0x37435d827903b2) (w 0x38c2f380f3041e 0x2a402e80250d26 0x2fc025817680bb 0x1742f586b08097)) (q (w 0x1ac202ec0a904f2 0xbc36086bb0426 0x1a4c005819301e6 0x2a435a805d004a) (w 0x20e313805d8166 0x2a6282805d00e1 0x18c2059c3cd0199 0x17437a863d003a))) (q (q (w 0x3d403383fe803b 0x6c40f280bb0202 0x22c10781d90692 0x18c4314801d0c82) (w 0x17431d802509fa 0x9427e8635071a 0x9423c827900ba 0xbc01e401d8152)) (q (w 0x19e0058192807b 0x174033850b00e1 0x142c02d863080e3 0x190431e80670c42) (w 0x17431a80710c76 0x1dc00e405d803a 0x94041805d005e 0x17612d8628803b))))) (q (q (q (q (w 0x2ac21182c9151d 0x103420980670c66 0x14431e805d01b6 0x190431a862f0c52) (w 0x40a5862b0c76 0x1441c68277003a 0x6c2028c01d0002 0xf4028405d8202)) (q (w 0x18f42b18642807b 0x1c648f802080a3 0x7435680610c51 0x2ca023c01d008e) (w 0xa8c2ec4077884e 0xd62041c7430e16 0x46c0b183e301a2 0xc5424740a988b6))) (q (q (w 0x18f43188191058a 0x2059c62b0c6a 0xf400e8627010a 0xd14204820e807b) (w 0x22ac03780dd081a 0x1b24315841112f2 0x1b3404a801d1216 0x1be13c801d0daa)) (q (w 0x11c29482b90455 0x11e037801d00c2 0x190400c819b1115 0x21631e86310752) (w 0x18d404280b300a1 0xf403780610c52 0xf600e8279008e 0x11e34c87c112f1)))) (q (q (q (w 0x18d440b809900b5 0xf400587d100ce 0x190431d86310c42 0x431e801d0002) (w 0x740704001803a 0x4017803d00ce 0x7617f86608003 0x1bf430785610e15)) (q (w 0xf60498742805f 0x5d2028c2a10001 0x1104000405b8046 0x1be125800080c3) (w 0x2042c24f0001 0x804000409385ba 0x2d610280008133 0x205bc1430001))) (q (q (w 0x4fc00040b98282 0x2fe16b80008177 0x2066c2bf0001 0xaf400040cf8582) (w 0x386171800081a3 0x2078c2c30001 0x96400040fb84aa 0x41e15880008207)) (q (w 0x208ac1ff0001 0x217c000411785c2 0x47e1d980008237 0x2090c9350001) (w 0x1ec4000412b92c6 0x4c64ae8000825f 0x209ac95f0001 0x24fc0004137906a))))))) (q (q (q (q (q (q (w 0x4f650e80008273 0x209fc3f90001 0x26340004141882a 0x51654380008287) (w 0x20a3c3d50001 0x22ec000414d8732 0x5464fb8000829f 0x2026c0510099)) (q (w 0x167c0004157832a 0x57e24e800082bb 0x20b1caad0001 0x283400041658ad2) (w 0x5b6268800082d3 0x20b7c8070001 0x12d4000417186ba 0x606246800082f3))) (q (q (w 0x20c1c8f10001 0x21d40004189838e 0xce01980008317 0x20c6c4f30001) (w 0x20cc000415382a6 0xc601880008327 0x20cac2150001 0x1f7400040b18162)) (q (w 0x66e2a68000832f 0x2086c10d0001 0x7c4000419d9416 0x68e27080008343) (w 0x20d5c46f0001 0x47400041ad8786 0x6ce0e68000823b 0x20dac2430001)))) (q (q (q (w 0xbc400041b984f6 0x7064178000837f 0x20e2c50d0001 0xd440004097812e) (w 0x1960328000838f 0x12a000c09f0001 0x864013404b80a2 0x9e12281a707a6)) (q (w 0x36a023c0470d49 0x18ec320814b0826 0x5243a040518c7a 0x3643e084130c82) (w 0x1c2a04fc7850042 0x16ca01ec729007a 0x138c18c401d803a 0x1b54055874681b3))) (q (q (w 0x32c34e40ab8d4a 0xd9c238815e8197 0x97416a819e81b7 0x1de20a4c197021a) (w 0x5fc11985250fb2 0x40afcaef0456 0xce4016887c8003 0xe429081fd087e)) (q (w 0x2d412e80f70306 0x57c474823d095e 0x26420082790292 0x28ac2698296805b) (w 0x403481c10042 0x10040af88e9005a 0x52413c8099095e 0x2f421a802e8003))))) (q (q (q (q (w 0x147c0bf840d062e 0x10fc27584450e22 0x55c2578aef0886 0x8f4453831902f6) (w 0x10040af8b3d11d2 0x40a482790132 0x28ac034806c8003 0x2bbc47480df0302)) (q (w 0x3c4062834d0042 0x20a016c18d000a 0x4dc06b84450b32 0x8401689e500c6) (w 0x1416a80c5069a 0x634078808f058a 0x4e413c812f02f2 0x69456640058002))) (q (q (w 0x147c24b838e805b 0xbe09b83f30a3a 0x634078808f05aa 0x4002812f02f2) (w 0x148409180f68003 0x8404f80ca800b 0x23bc23e4039839e 0x14287801b04de)) (q (w 0x11140f780390382 0x12bc221843f077a 0xb140708057016a 0x275400d403984f2) (w 0x64c04488fc8037 0x6a034c021039e 0x1a401181c1000a 0x130c21f80a503de)))) (q (q (q (w 0x205c05a8039095e 0x41c070805715de 0x2ac13c81f7058a 0x1616280e100ae) (w 0x9740a884a904d9 0x16000800501a2 0x1c2a00dc9290041 0x1aac3a18a530b72)) (q (w 0x5fc11985250ef2 0x5cc3b8807c8073 0x8aa034c2310f1e 0x9e457780398072) (w 0x76410e4005800a 0x1b613c86d30d2a 0x192434f808d0d31 0x8c4190806900fb))) (q (q (w 0x403682310612 0x14d40c3406d84f2 0x1b613c806d0ef6 0x1024366834508fd) (w 0x17a401080dd0386 0x1a540f485b9060e 0x20e364849504f2 0x18ac36986d91216)) (q (w 0x1413c800100ea 0x27e25f827880eb 0x27c49b8a630e11 0x27e03a82790462) (w 0x27c34f876d003d 0x1d4118806d035e 0x403a842f04f2 0x18c0c6401f84f2)))))) (q (q (q (q (q (w 0x3c200fc005003e 0x400f822f05aa 0x9e45778039000a 0x8242c4804c800b) (w 0x3cc1aa8020803f 0x27cc485803982ce 0x18ac43680050132 0x13613c80010d2a)) (q (w 0x56c08b804513e5 0xd0c1a08407019a 0x38c07985e90042 0x17ac34a886d01ba) (w 0x9e4315804d0d92 0x9e2022c0050002 0x1ac41d404d8ffe 0x21b40f1804d0112))) (q (q (w 0xfa026c2790462 0x15640ec80890e56 0x1141188005009a 0x8c403e82790642) (w 0x13613c8321008a 0x18ec022823107a1 0x13613c804d0c4e 0x8c425682c50199)) (q (w 0x116022804d04f2 0x26456f85350071 0x21b4352863d000a 0x18c0c6804504f2) (w 0x2b243854005808a 0x1aac29c86430e86 0x9e400283210a4a 0x38405440058002)))) (q (q (q (w 0x2c0bd805707c2 0xc8429280af0073 0x8ca000c001000a 0x2ba002c17f0caa) (w 0xfc36940458a4a 0x13639582790342 0xec06e809b0069 0x3dc0b38afd0696)) (q (w 0xc6c05a831902b6 0x65c09c8341010a 0x21b40498279021a 0x1ac25f86d280d7) (w 0x7240ef804d0e82 0x1c0a026c73d04f2 0x18ec02682790112 0x8c409e86d2809b))) (q (q (w 0x1d0c02682250e7a 0x298c385404d84f2 0x9e2036c52504f2 0xd0c41d4075896e) (w 0x17bc37e8a89108e 0x43438286c903c6 0x21b403a80230112 0x1b613c81d900da)) (q (w 0x52c09a84450c09 0x434318862b135a 0x18f432180750046 0x1494026827900da) (w 0x1c2a036c0010642 0x1629280050112 0x4d422281e70d99 0x1d404186d880eb))))) (q (q (q (q (w 0x89409e886d0daa 0x17e43e180a280eb 0x9e4276870508a2 0xd404e836a80fb) (w 0x49402485ad0696 0x37407484250086 0x1c1422883070bf2 0x1954010834102b6)) (q (w 0x18c2ba807d0936 0x8b411386670e5e 0x77c13180750462 0x2114436804d0392) (w 0xd613c8225027a 0x4f401a80890a75 0x41908525000a 0x16036822504f2))) (q (q (w 0x14321813d056d 0x149413c806d044a 0x8c03540058642 0x1a7c01f4035821a) (w 0x1263b682788087 0x9e401a80430d29 0x1a5201ac5250d56 0xd41128231027a)) (q (w 0x189c35586a50092 0x77c1908525000a 0x1613c80010392 0x40ce80450641) (w 0x33a01ac00502f6 0x24c02f88370952 0x401a80a1087e 0x16043214001800a)))) (q (q (q (w 0xc84292817f0466 0x572002c0010252 0x61c11281f701b2 0x1c4000403581ce) (w 0x4190812900b6 0x8c05c80348087 0x14000810d0642 0x9e4021863b03b2)) (q (w 0x1e3c00f8190800b 0x26b4146823100a6 0x764002862b0c7a 0x10c31086370c76) (w 0x1db40ba400584f2 0x4a413c80050c4e 0x2d424440058002 0x25e4394401f86ee))) (q (q (w 0x10e0308142806b 0x9fc12980eb10fd 0x113422483b104ae 0x162022c0d30222) (w 0x17ac4bc88ab01ba 0x86c4de40498752 0x2dc05a801f019a 0x1240aa404d8242)) (q (w 0xd5403240498cc2 0xaa448a84530092 0x9e420183a10256 0xaa43f7815a80a7) (w 0x374094812b0682 0x14d43828177056a 0x9e400283a100a6 0xaa41b8817080a7))))))))) (q (q (q (q (q (q (q (w 0x4141bf88c30a36 0x1240c581b30372 0x14c13c8403009a 0x14c0bf8239000a) (w 0x17a40a3884e8093 0xf040ad8123049a 0x1b3417f813b01de 0x13601286c90db2)) (q (w 0x74029c10505f9 0x16613c82310806 0x2dc00f853f0199 0x13200fc0b50242) (w 0x8c0a081ad00b2 0x8ac0028049003e 0x205a026c049098a 0x14012804d00f6))) (q (q (w 0xc3a026c049098a 0x126024804d02fe 0x25e4490839f1285 0x1b2448586cd01de) (w 0x1222026c0250daa 0x45c25d813102ca 0x31c01740598132 0x6a428c8163029a)) (q (w 0x6d413c81530326 0xa1417d80050372 0x13402c81b9036a 0x20b40248279003e) (w 0x14e4046404d800a 0x19c439c870b0db6 0x9e41af8525009a 0x1360248005004a)))) (q (q (q (w 0x1b6436688f70d95 0x1c9a02dc6d50d92 0x1e6451585570226 0x64c03781b5011e) (w 0x17e13c801f0282 0x5c01f807f0089 0x1c2437d860f0032 0x17c37f86570dfa)) (q (w 0x16c02182790462 0xb3c10f4019804a 0x261c046403f8536 0x3ac0968249007e) (w 0xbec00b85eb02ea 0x1c143a387150c32 0x6439786670a6a 0x9e4021801f00b6))) (q (q (w 0x1340248005004a 0x5e02484bd0456 0x1de4385816b0069 0x13400b835f0a4a) (w 0x14c2c740178092 0x18ac11884030046 0xbc0684019804a 0x6d405c816f018e)) (q (w 0x1640dc89eb0b1e 0x1902011c01f105a 0x64319802311ee 0x18c413c8005003e) (w 0x140411580170c7a 0xf9200cc0170c76 0x140400c86430a4a 0x5c315863d0c76))))) (q (q (q (q (w 0x18d413c8005004a 0x22643664005802e 0x2ec02b4017804a 0x66200cc0050072) (w 0x7e0bd83ad03a6 0x61411d84691019 0x67400f814f023a 0x242c2a2402382f6)) (q (w 0x6dc521402f81e6 0x2c08680670a06 0xd600280010176 0xbc0c784470a89) (w 0x14033804f01e6 0xd4000812904f2 0x140c0db80ae8003 0x1400c802500ce))) (q (q (w 0x8a000c001004a 0x612011c17b114e 0x8c1d6802f829e 0x149400c86428047) (w 0xcec03340198002 0x7a00cc0050032 0x5ec0ce83ad114e 0xd4418802e806b)) (q (w 0x1494123402f82f6 0x19c005810d0c86 0x600c80050002 0x7ac2f487af1421) (w 0x552002c3f10d9a 0xc14078401991de 0x6540dd80b5028a 0xd600083250406)))) (q (q (q (w 0xf8405989e50ed1 0xd201cc00104f2 0xf8413c80b305a2 0xd6000808b01be) (w 0x129c2218305019d 0xfe1928543094a 0x1cc15683611051 0xfc08b80e10922)) (q (w 0x443683890076 0xe401a82d10006 0x2b5401080df000a 0xf8405982030116) (w 0x5b2002c00104f2 0x71404581b90212 0x1600280010346 0x404b89ad0499))) (q (q (w 0x9e41f080050a1e 0x9344d6810e806b 0xd401083e10a1e 0x1b2201ac00504f2) (w 0x17a4315869503d2 0x5e0d580168073 0x5b201dc9ad04f1 0x9e401d80e502fa)) (q (w 0x1c5201dc0010312 0x18f429a85f904fa 0xf8400b803b012e 0x5b200bc00104f2) (w 0x62413c85eb01ba 0x5c01a403b8002 0xa4c34c4005800a 0x26b401c40178bde)))))) (q (q (q (q (q (w 0x404b83e104f2 0x82c05d8334806b 0x1b242f485e1088a 0x404b862b0d9a) (w 0x153c0778888807f 0x417580dd048a 0x404b82790112 0xa4c3134043802e)) (q (w 0xfc02180458bba 0x161f08005006a 0x1c0a01ac3e10071 0x227434c80398096) (w 0x18ea01fc2790002 0x9e401f86270726 0x5c1758044807f 0x1406f8ad5007e))) (q (q (w 0x1613c83e1006a 0xf84002803b0c55 0xb140c8863c802f 0xf8400b803b038e) (w 0x1600282790002 0x12a00bc0810201 0xe04390403581c6 0xfe13c863b0e06)) (q (w 0x9e428480010069 0x18c40998634806b 0x17ba021c001012e 0x10c01a85f30702) (w 0x25c13c8245007e 0x17ac01c40358002 0x6f201cc2790002 0x40028025006a)))) (q (q (q (w 0x10e56a8038806b 0x18d2022c005004a 0x1262ee83571422 0x1143b6827d0bc9) (w 0x37c01082790092 0x14012803515aa 0x40258278806b 0x12608a811a808b)) (q (w 0xd2011c023005d 0x1242002c0050452 0x1400080d50002 0x5842228018805f) (w 0x25c21181450033 0x109c122854f00ee 0xd6000800509ea 0x276c22389e90e45))) (q (q (w 0xe12025c6350d9a 0x1a7c34a86a50eda 0x9e2026c6270c92 0xa04477401b8036) (w 0xd1c0d883270b52 0x18dc321863b0c62 0x9e4000804b0086 0xbc01a8ad50042)) (q (w 0x76c00b81b0805f 0x3d431a86310dea 0xbc07985bb01da 0xd401082790002) (w 0xbe0938278802f 0x13401a8021002e 0x3f4563401784f2 0x3ec142819b038a))))) (q (q (q (q (w 0x5201ac001000a 0x13d41228077028a 0x5a00ac001000a 0x642114017806a) (w 0x514002854f08ca 0x102a00cc001048a 0x4423b80ff137e 0x10941b883b9004e)) (q (w 0x51401f80190386 0x41228097014e 0x9e400b8785000a 0x211c14a8aca804f) (w 0x12c00d82311512 0x14431a401b84f2 0x9c010802f0036 0x8fa00dc0170f0a))) (q (q (w 0x1a64351876d0b16 0x9e400d869d037a 0x3cc01c401b8002 0xec10885c6804f) (w 0xc407e811f03aa 0x6c0cd81c5003a 0x5e0028001002e 0x640e184571151)) (q (w 0x41228097014e 0x3cc022401b800a 0x25448581da803b 0x5c36680670122) (w 0xbe00b80ad04f2 0x8c413c844701cd 0x5c017818f13b6 0xbe00b80c304f2)))) (q (q (q (w 0x9e407881f700d1 0x7640fd82410176 0x172018c2790c76 0x204043803101da) (w 0x19c06186f503b6 0x9e4027863b0c56 0x244000801700ae 0xbe0178635002e)) (q (w 0x407c80fd0065 0x6fc05a8285000a 0x15c017800101f6 0x2c00d4017802e) (w 0x3200dc017021a 0x5c00080b70162 0xb405f83e8801b 0x12400687bd0082))) (q (q (w 0x42c00880b70162 0x5c0d280250002 0x74415400d800a 0x5a40108ad503ba) (w 0xc8c453819d03a6 0x6940128023002a 0x22a200ec005002e 0x32401b81c30616)) (q (w 0x51404b80110032 0x40058245014e 0x1400b81a50036 0x36c09f4011803a) (w 0x1262016c0010206 0xa40fa812506ca 0x5c01280050056 0xa459d83908053))))))) (q (q (q (q (w 0xc01b8007047a 0xe0028017034a 0x2c4001802d0019 0xe00b8001025e) (w 0x190431e83570905 0x1e1413c86270c76 0x99a003c017004a 0x743c28007004e)) (q (w 0x5c01280110042 0x23a40ce801e800f 0x2ec0028017034a 0x4400e801b0006) (w 0x101431e4003800e 0x19542de86310c76 0x113c197400793ca 0x8403c80070c0e))) (q (q (w 0x53c0118015007a 0x6c00b8025000a 0x131a006c2790006 0x7640e188510252) (w 0x29c04b803f0032 0x400581bd048a 0x9e400189e5000a 0x1a000c017004a)) (q (w 0x3402382790006 0xc0008021041a 0x2ac2003c017004a 0x2c1c2098055044a) (w 0x30412f83ad06c6 0x4010820d000e 0xc4f2801b000a 0x94006878504f2)))) (q (q (w 0xe0048001802e 0x2002c32d0001 0x4c0004007801e 0x2e19580008013) (w 0x2ec373815901dd 0x2400180050886 0x4640058001000e 0x2431785ad0dbe)) (q (w 0x9e400080070006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h79 h92 h95 h109 h111 h112 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 Z1058 117),Z2200,(R Z3940 u79 79)⟩,⟨Z316,Z1381,(R u98 (R u82 Z2577 82) 98),(R Z4023 u87 87)⟩,⟨Z548,(R u63 Z1568 63),(R u63 Z3029 63),(R Z4107 u103 103)⟩,⟨Z780,(R u34 Z1916 34),Z3445,Z780⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1154 u55 55) u151 151),Z2253,(R Z3961 u79 79)⟩,⟨Z391,Z1447,(R u119 (R u117 Z2729 117) 119),Z4043⟩,⟨(R Z614 u92 92),(R u34 (R u1 Z1663 1) 34),(R (R Z3121 u92 92) u123 123),(R (R Z4135 u112 112) u115 115)⟩,⟨Z815,(R (R Z1983 u55 55) u167 167),Z3745,Z815⟩⟩,⟨⟨Z184,Z1235,(R (R u109 Z2327 109) u125 125),(R Z3979 u79 79)⟩,⟨(R u65 Z441 65),(R Z1498 u125 125),Z2912,Z4063⟩,⟨(R u109 Z663 109),(R u98 Z1742 98),(R (R Z3224 u125 125) u128 128),(R Z4156 u115 115)⟩,⟨(R u82 Z901 82),(R u109 Z2091 109),(R Z3900 u87 87),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1287,(R Z2381 u112 112),(R Z4000 u112 112)⟩,⟨Z517,Z1535,Z2990,Z4081⟩,⟨Z719,(R u98 Z1836 98),(R u63 Z3267 63),Z719⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z2151 98),Z3921,(R (R Z966 u87 87) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z3945⟩,⟨Z320,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2614,(R (R Z4028 u87 87) u115 115)⟩,⟨(R Z560 u79 79),(R u63 Z1573 63),(R u63 Z3036 63),(R Z4112 u103 103)⟩,⟨Z784,(R u98 Z1937 98),Z3517,Z784⟩⟩,⟨⟨(R u65 Z125 65),Z1185,Z2265,(R Z3965 u79 79)⟩,⟨Z401,Z1465,(R u117 Z2736 117),Z4048⟩,⟨Z618,(R u98 (R u65 Z1689 65) 98),(R u63 Z3137 63),(R Z4140 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),Z2019,Z3773,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨Z194,Z1260,Z2342,Z3983⟩,⟨(R u65 Z449 65),Z1503,Z2946,(R Z4067 u103 103)⟩,⟨Z680,Z1763,(R Z3228 u125 125),(R Z4164 u120 120)⟩,⟨(R u82 Z907 82),(R u109 Z2097 109),Z3905,(R u82 Z907 82)⟩⟩,⟨⟨Z282,(R u82 Z1319 82),(R u63 Z2399 63),(R Z4010 u120 120)⟩,⟨Z524,Z1540,Z2998,Z4090⟩,⟨Z723,(R u98 Z1841 98),(R u63 Z3271 63),Z723⟩,⟨(R u82 Z997 82),(R u98 Z2158 98),Z3925,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1108 82),Z2228,Z3950⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1399,(R (R Z2620 u55 55) u179 179),(R Z4033 u87 87)⟩,⟨(R Z588 u140 140),(R Z1630 u160 160),(R Z3092 u188 188),Z4117⟩,⟨Z789,(R u98 Z1944 98),Z3632,Z789⟩⟩,⟨⟨(R u65 Z129 65),Z1191,(R u109 Z2307 109),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u1 Z411 1),Z1478,(R u117 Z2745 117),(R Z4053 u103 103)⟩,⟨Z630,(R u34 (R Z1729 u2 2) 34),Z3184,(R Z4146 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z3854,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1268,(R Z2354 u45 45),Z3987⟩,⟨Z486,Z1516,(R (R Z2960 u123 123) u125 125),Z4072⟩,⟨Z702,Z1799,(R u63 Z3237 63),Z702⟩,⟨(R u82 Z914 82),(R u109 Z2109 109),(R Z3912 u115 115),(R u82 Z914 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),(R Z2458 u176 176),Z4015⟩,⟨Z530,Z1546,Z3013,Z4097⟩,⟨Z735,(R u117 (R u109 Z1886 109) 117),Z3317,Z735⟩,⟨(R u82 Z1009 82),Z2170,Z3929,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),Z2235,(R Z3957 u120 120)⟩,⟨Z382,Z1404,(R (R Z2694 u115 115) u120 120),(R Z4038 u103 103)⟩,⟨Z598,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3111,Z4122⟩,⟨Z795,Z1955,Z3661,Z795⟩⟩,⟨⟨Z173,Z1202,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3974 u79 79)⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),(R u117 Z2787 117),Z4058⟩,⟨(R u109 Z651 109),(R u98 Z1735 98),Z3220,Z4151⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3895,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R u109 Z2364 109),(R Z3994 u103 103)⟩,⟨(R Z509 u66 66),Z1530,Z2965,Z4077⟩,⟨Z714,(R u34 Z1812 34),(R u63 Z3246 63),Z714⟩,⟨Z935,(R u34 Z2128 34),Z3917,Z935⟩⟩,⟨⟨Z308,(R Z1363 u155 155),(R Z2513 u53 53),(R Z4019 u87 87)⟩,⟨Z541,(R u63 Z1557 63),(R u63 Z3019 63),Z4102⟩,⟨(R Z750 u143 143),Z1905,Z3327,(R Z750 u143 143)⟩,⟨Z1025,(R Z2191 u171 171),(R Z3936 u120 120),Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u117 Z1059 117),(R (R Z2217 u111 111) u123 123),Z3942⟩,⟨Z317,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R (R Z4025 u87 87) u112 112)⟩,⟨Z554,(R u63 Z1569 63),(R u63 Z3030 63),(R (R Z4108 u103 103) u115 115)⟩,⟨Z781,(R u34 Z1923 34),Z3488,Z781⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1155 u55 55) u151 151),Z2257,(R Z3962 u79 79)⟩,⟨Z395,Z1454,(R u119 (R u117 Z2730 117) 119),(R Z4044 u115 115)⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1666 1) 34),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z4137 u112 112) u120 120)⟩,⟨Z817,(R (R Z1984 u55 55) u167 167),Z3756,Z817⟩⟩,⟨⟨Z185,Z1236,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3980 u79 79)⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2919,Z4064⟩,⟨(R u109 Z664 109),(R u98 (R Z1745 u66 66) 98),(R (R Z3225 u125 125) u128 128),(R Z4157 u115 115)⟩,⟨(R u82 Z902 82),Z2093,Z3901,(R u82 Z902 82)⟩⟩,⟨⟨Z244,Z1288,(R u63 Z2388 63),Z4004⟩,⟨Z518,Z1536,Z2992,Z4082⟩,⟨Z720,(R u98 Z1837 98),(R u63 Z3268 63),Z720⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 Z2152 98),(R Z3922 u87 87),(R (R Z969 u87 87) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1087 18),(R (R Z2222 u111 111) u123 123),Z3946⟩,⟨Z321,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u179 179),(R (R Z4030 u87 87) u120 120)⟩,⟨(R Z564 u79 79),Z1606,(R u63 Z3037 63),(R Z4113 u103 103)⟩,⟨Z785,(R u98 Z1938 98),Z3525,Z785⟩⟩,⟨⟨(R u65 Z126 65),Z1186,Z2269,(R Z3966 u79 79)⟩,⟨Z402,Z1466,(R u119 (R u117 Z2738 117) 119),Z4049⟩,⟨Z619,(R u98 (R u65 Z1692 65) 98),(R (R Z3149 u45 45) u53 53),(R Z4141 u115 115)⟩,⟨(R (R Z827 u79 79) u112 112),Z2020,Z3774,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1262,Z2343,Z3984⟩,⟨(R u65 Z450 65),Z1504,Z2948,Z4068⟩,⟨Z698,Z1781,(R u63 Z3232 63),Z4165⟩,⟨(R u82 Z909 82),(R u109 Z2102 109),(R Z3906 u103 103),(R u82 Z909 82)⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R u63 Z2401 63),Z4011⟩,⟨Z525,Z1541,Z3003,(R Z4092 u115 115)⟩,⟨Z725,Z1850,(R u63 Z3272 63),Z725⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),Z3926,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1113 82),Z2229,(R Z3952 u112 112)⟩,⟨Z353,Z1400,Z2647,Z4034⟩,⟨(R Z590 u140 140),(R Z1631 u160 160),(R Z3093 u188 188),(R Z4118 u115 115)⟩,⟨Z790,(R u98 Z1948 98),Z3635,Z790⟩⟩,⟨⟨(R u65 Z130 65),Z1192,(R u109 Z2309 109),(R Z3970 u79 79)⟩,⟨(R u1 Z417 1),Z1479,(R (R u117 Z2751 117) u125 125),Z4054⟩,⟨Z632,(R u98 Z1730 98),(R Z3200 u190 190),Z4147⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z3866,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1273,(R u109 Z2361 109),Z3988⟩,⟨Z489,Z1527,(R (R Z2961 u123 123) u125 125),(R Z4073 u115 115)⟩,⟨Z703,(R u34 Z1800 34),(R u63 Z3239 63),Z703⟩,⟨(R u82 (R Z916 u66 66) 82),Z2114,(R Z3914 u120 120),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),(R Z2459 u176 176),Z4016⟩,⟨Z531,Z1547,Z3015,Z4098⟩,⟨(R Z747 u143 143),(R u109 Z1887 109),Z3318,(R Z747 u143 143)⟩,⟨(R u82 Z1012 82),Z2179,(R Z3931 u112 112),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),Z2240,Z3958⟩,⟨Z387,Z1407,(R (R Z2695 u115 115) u120 120),Z4039⟩,⟨Z604,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3118 u123 123) u128 128),Z4123⟩,⟨Z796,Z1965,Z3665,Z796⟩⟩,⟨⟨Z174,Z1222,(R (R u109 Z2324 109) u111 111),(R (R Z3975 u79 79) u115 115)⟩,⟨(R u65 Z434 65),(R (R Z1495 u95 95) u125 125),(R u117 Z2788 117),(R Z4059 u115 115)⟩,⟨Z652,(R u98 Z1736 98),Z3221,Z4152⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3896,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1282,(R u109 Z2365 109),Z3995⟩,⟨(R Z510 u66 66),Z1532,Z2966,Z4078⟩,⟨Z716,(R u98 Z1826 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z716⟩,⟨Z936,(R u34 Z2135 34),Z3918,Z936⟩⟩,⟨⟨Z309,(R Z1364 u155 155),(R Z2538 u115 115),(R Z4020 u87 87)⟩,⟨Z542,(R u63 Z1560 63),(R u63 Z3023 63),(R Z4103 u103 103)⟩,⟨Z777,(R u34 Z1906 34),Z3328,Z777⟩,⟨Z1037,(R Z2193 u171 171),Z3937,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z1069 117),(R Z2218 u111 111),(R Z3943 u87 87)⟩,⟨Z318,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z4026 u87 87)⟩,⟨Z558,(R u63 Z1571 63),(R u63 Z3031 63),(R (R Z4110 u103 103) u120 120)⟩,⟨Z782,(R u98 Z1932 98),Z3495,Z782⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2258,(R (R Z3963 u79 79) u87 87)⟩,⟨Z399,Z1456,(R u117 Z2732 117),(R Z4046 u120 120)⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1668 1) 34),(R u63 Z3125 63),(R Z4138 u112 112)⟩,⟨Z820,Z2011,Z3765,Z820⟩⟩,⟨⟨Z187,Z1247,Z2329,(R Z3981 u87 87)⟩,⟨(R u65 Z446 65),Z1500,Z2932,Z4065⟩,⟨(R Z665 u79 79),Z1746,(R (R Z3226 u125 125) u128 128),(R Z4162 u120 120)⟩,⟨(R u82 Z903 82),Z2094,Z3902,(R u82 Z903 82)⟩⟩,⟨⟨Z261,(R u18 Z1290 18),(R u63 Z2390 63),(R Z4006 u115 115)⟩,⟨Z519,Z1538,Z2994,(R Z4085 u112 112)⟩,⟨Z721,(R u98 Z1839 98),(R u63 Z3269 63),Z721⟩,⟨Z970,(R u98 Z2154 98),Z3923,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),Z2223,Z3948⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1395,(R (R Z2616 u55 55) u179 179),(R Z4031 u87 87)⟩,⟨Z565,(R Z1628 u160 160),Z3071,(R Z4115 u112 112)⟩,⟨Z786,(R u98 Z1942 98),Z3560,Z786⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R Z2271 u112 112),(R Z3967 u79 79)⟩,⟨Z404,(R Z1469 u157 157),(R u119 (R u117 Z2739 117) 119),Z4050⟩,⟨Z620,(R u98 (R u65 Z1694 65) 98),Z3177,(R Z4142 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z3823,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1265,Z2344,Z3985⟩,⟨(R u65 Z452 65),Z1510,Z2958,(R Z4070 u112 112)⟩,⟨Z700,(R (R Z1795 u103 103) u115 115),(R u63 Z3233 63),Z4166⟩,⟨(R u82 Z910 82),(R u109 Z2103 109),Z3907,(R u82 Z910 82)⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R u63 Z2402 63),Z4012⟩,⟨Z528,Z1542,Z3004,(R Z4095 u120 120)⟩,⟨Z726,Z1852,(R u63 Z3273 63),Z726⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3927,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1114 82),Z2230,Z3954⟩,⟨(R Z377 u136 136),Z1401,Z2652,Z4035⟩,⟨Z593,Z1646,(R Z3094 u188 188),(R Z4120 u120 120)⟩,⟨Z792,(R u98 Z1949 98),Z3639,Z792⟩⟩,⟨⟨Z139,Z1197,(R u109 Z2311 109),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u1 Z421 1),Z1481,Z2753,(R Z4056 u112 112)⟩,⟨(R Z643 u45 45),(R u98 Z1731 98),(R Z3201 u190 190),Z4148⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3869,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1274,(R u109 Z2362 109),Z3992⟩,⟨Z497,Z1528,(R Z2963 u125 125),(R Z4075 u120 120)⟩,⟨Z704,(R u34 Z1801 34),(R u63 Z3240 63),Z704⟩,⟨Z917,(R u34 Z2122 34),Z3915,Z917⟩⟩,⟨⟨Z300,(R Z1337 u92 92),(R Z2460 u176 176),(R Z4017 u87 87)⟩,⟨Z532,Z1548,Z3016,Z4100⟩,⟨(R Z748 u143 143),(R u117 Z1888 117),Z3321,(R Z748 u143 143)⟩,⟨(R Z1021 u92 92),Z2180,Z3933,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1151 u55 55) u151 151),Z2242,Z3959⟩,⟨Z388,Z1412,(R (R Z2696 u115 115) u120 120),(R Z4041 u112 112)⟩,⟨(R Z612 u92 92),(R (R Z1656 u95 95) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4133 u112 112)⟩,⟨Z797,(R (R Z1979 u55 55) u167 167),Z3670,Z797⟩⟩,⟨⟨Z175,Z1225,(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R u117 Z2789 117),(R Z4061 u120 120)⟩,⟨(R u109 Z653 109),(R u98 Z1737 98),Z3222,(R (R Z4154 u115 115) u120 120)⟩,⟨(R u18 Z896 18),Z2064,(R Z3897 u79 79),(R u18 Z896 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1285,Z2374,Z3996⟩,⟨Z512,Z1533,Z2968,(R Z4079 u103 103)⟩,⟨Z717,(R u98 Z1827 98),(R u63 Z3265 63),Z717⟩,⟨Z951,(R u98 Z2145 98),(R Z3919 u79 79),Z951⟩⟩,⟨⟨Z310,(R Z1366 u155 155),(R u34 (R u18 Z2551 18) 34),(R Z4021 u87 87)⟩,⟨Z546,(R u63 Z1562 63),(R u63 Z3024 63),(R (R Z4105 u103 103) u112 112)⟩,⟨Z778,(R u34 Z1910 34),Z3388,Z778⟩,⟨(R Z1048 u53 53),(R Z2195 u171 171),Z3938,(R Z1048 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1070 u87 87),(R (R Z2219 u111 111) u123 123),Z3944⟩,⟨Z319,(R (R Z1391 u92 92) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z4027 u87 87)⟩,⟨(R Z559 u79 79),(R u63 Z1572 63),(R u63 Z3035 63),(R Z4111 u103 103)⟩,⟨Z783,(R u98 Z1936 98),Z3496,Z783⟩⟩,⟨⟨(R u65 Z118 65),Z1184,Z2259,(R Z3964 u79 79)⟩,⟨Z400,Z1457,(R u117 Z2733 117),Z4047⟩,⟨(R Z617 u92 92),(R u34 (R u1 Z1669 1) 34),(R u63 Z3128 63),(R Z4139 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),Z2016,Z3771,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1248,Z2341,(R Z3982 u87 87)⟩,⟨(R u65 Z447 65),Z1502,(R Z2935 u185 185),Z4066⟩,⟨Z671,Z1751,(R (R Z3227 u125 125) u128 128),(R Z4163 u120 120)⟩,⟨(R u82 Z906 82),(R u109 Z2096 109),Z3903,(R u82 Z906 82)⟩⟩,⟨⟨Z275,(R u18 Z1299 18),(R u63 Z2392 63),(R Z4009 u120 120)⟩,⟨Z522,Z1539,Z2995,(R Z4086 u112 112)⟩,⟨Z722,(R u98 Z1840 98),(R u63 Z3270 63),Z722⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3924,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1107 82),Z2224,(R Z3949 u103 103)⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1398,(R (R Z2619 u55 55) u179 179),(R Z4032 u87 87)⟩,⟨Z574,(R Z1629 u160 160),Z3081,Z4116⟩,⟨Z787,(R u98 Z1943 98),Z3613,Z787⟩⟩,⟨⟨(R u65 Z128 65),Z1190,(R Z2275 u112 112),(R Z3968 u79 79)⟩,⟨Z405,(R Z1470 u157 157),(R u119 (R u117 Z2742 117) 119),Z4052⟩,⟨Z621,(R u98 (R u65 Z1695 65) 98),Z3183,(R Z4145 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,Z3847,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2345,Z3986⟩,⟨Z455,Z1512,(R (R Z2959 u123 123) u125 125),Z4071⟩,⟨Z701,(R (R Z1798 u103 103) u115 115),(R u63 Z3236 63),Z4167⟩,⟨(R u82 Z912 82),Z2106,(R Z3909 u112 112),(R u82 Z912 82)⟩⟩,⟨⟨Z293,(R u82 Z1331 82),(R Z2456 u176 176),Z4014⟩,⟨Z529,Z1545,Z3012,(R Z4096 u120 120)⟩,⟨Z729,(R (R Z1877 u45 45) u53 53),(R u63 Z3274 63),Z729⟩,⟨(R u82 Z1008 82),(R u98 Z2163 98),(R Z3928 u103 103),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),Z2233,(R Z3955 u115 115)⟩,⟨(R Z378 u136 136),Z1403,Z2693,Z4037⟩,⟨Z595,(R (R Z1653 u92 92) u95 95),(R Z3096 u188 188),Z4121⟩,⟨Z793,(R u98 Z1950 98),Z3641,Z793⟩⟩,⟨⟨Z172,Z1200,(R u109 Z2320 109),(R Z3973 u79 79)⟩,⟨(R u1 Z423 1),Z1490,Z2767,Z4057⟩,⟨Z650,(R u98 Z1732 98),(R Z3203 u190 190),Z4150⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3872,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R u109 Z2363 109),(R Z3993 u103 103)⟩,⟨Z498,Z1529,(R (R Z2964 u123 123) u125 125),Z4076⟩,⟨Z705,(R u34 Z1803 34),(R u63 Z3243 63),Z705⟩,⟨Z922,(R u34 Z2125 34),Z3916,Z922⟩⟩,⟨⟨Z305,Z1341,Z2488,(R Z4018 u87 87)⟩,⟨Z534,Z1551,Z3017,Z4101⟩,⟨(R Z749 u143 143),(R u117 (R u109 Z1898 109) 117),Z3325,(R Z749 u143 143)⟩,⟨Z1023,Z2185,(R Z3934 u115 115),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1153 u55 55) u151 151),Z2252,Z3960⟩,⟨Z389,Z1413,(R u119 (R u117 Z2727 117) 119),Z4042⟩,⟨Z613,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4134 u112 112)⟩,⟨Z814,(R (R Z1982 u55 55) u167 167),Z3706,Z814⟩⟩,⟨⟨Z176,(R (R Z1231 u87 87) u120 120),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3978 u79 79)⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),(R Z2805 u120 120),Z4062⟩,⟨(R u109 Z654 109),(R u98 Z1739 98),Z3223,(R Z4155 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2089 u45 45),Z3899,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1286,Z2375,(R Z3999 u112 112)⟩,⟨Z513,Z1534,Z2969,(R Z4080 u103 103)⟩,⟨Z718,(R u98 Z1828 98),(R u63 Z3266 63),Z718⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z2148 98),Z3920,(R (R Z965 u87 87) u115 115)⟩⟩,⟨⟨Z314,(R Z1367 u155 155),(R u34 (R u18 Z2561 18) 34),(R (R Z4022 u87 87) u103 103)⟩,⟨Z547,(R u63 Z1563 63),(R u63 Z3025 63),(R Z4106 u103 103)⟩,⟨Z779,(R u34 Z1912 34),Z3422,Z779⟩,⟨Z1057,(R Z2196 u171 171),Z3939,Z1057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
