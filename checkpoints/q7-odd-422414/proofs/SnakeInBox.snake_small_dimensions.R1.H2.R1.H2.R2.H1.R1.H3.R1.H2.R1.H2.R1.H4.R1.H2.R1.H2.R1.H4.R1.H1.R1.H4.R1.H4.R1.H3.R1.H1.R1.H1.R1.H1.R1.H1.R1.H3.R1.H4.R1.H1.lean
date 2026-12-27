import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688745) (lf 67626206978075) (lf 10939990040)) (node (lf 113811198697607) (lf 549472143847800858) (lf 1892455) (lf 1335386)) (node (lf 50031738740763) (lf 8486430125394151096454) (lf 16175177937) (lf 15435874368)) (node (lf 1482921) (lf 132506252353681) (lf 1139544861982818492) (lf 128658296356966))) (node (node (lf 13355835527) (lf 32439284441139) (lf 123709890928797) (lf 138548666662936)) (node (lf 5570224147) (lf 68723570860085) (lf 15638257865) (lf 113261375242286)) (node (lf 8117414157133615939732) (lf 99740291179273090748661770) (lf 134156727763122) (lf 15704342595)) (node (lf 127005875364007) (lf 14832804051) (lf 3293443) (lf 127005875364007))) (node (node (lf 10403029131) (lf 7852236853) (lf 6376087631) (lf 131951865233436)) (node (lf 954862087250813074) (lf 70373106745392) (lf 15772442795) (lf 117659958689846)) (node (lf 35736342749209) (lf 15906480269) (lf 7986798647) (lf 133054732320846)) (node (lf 58827831894059) (lf 119311441748167) (lf 3342691) (lf 58827831894059))) (node (node (lf 112711552868493) (lf 12282388631) (lf 123709555343520) (lf 15704342558)) (node (lf 118209782145171) (lf 1745091) (lf 1974507) (lf 123157785346106)) (node (lf 123705863938193) (lf 62128917192781) (lf 8255266875) (lf 16241279066)) (node (lf 15906218155) (lf 119311441764505) (lf 102264245534736) (lf 15906218155)))) (node (node (node (lf 1597575) (lf 35737416572945) (lf 4501428942383386017818) (lf 10201071640)) (node (lf 927837190347636870) (lf 103916399583387) (lf 531481937547378726) (lf 15704809578)) (node (lf 102265051635858) (lf 14564270279) (lf 132507057856721) (lf 16912449600)) (node (lf 1876149) (lf 63228026216531) (lf 1007735) (lf 131957099724906))) (node (node (lf 84122371432583) (lf 133602945179827) (lf 139103053717661) (lf 100066027552796)) (node (lf 14161191059) (lf 68723839311917) (lf 15638012073) (lf 11677769774)) (node (lf 17044242358287) (lf 927853687049044106) (lf 16980549875) (lf 16241279043)) (node (lf 8486322021408760414342) (lf 16443482325) (lf 3309861) (lf 8486322021408760414342))) (node (node (lf 11476787339) (lf 1548469) (lf 6375989279) (lf 11677319198)) (node (lf 17044108140551) (lf 1597507) (lf 110016824881924623227781164) (lf 15369420854)) (node (lf 53330676293663) (lf 423382350740144142) (lf 2007273) (lf 14362124374)) (node (lf 102815948431499) (lf 118761685926086) (lf 3309941) (lf 102815948431499))) (node (node (lf 1171471) (lf 1499317) (lf 106994141352965631956762658) (lf 11678277678)) (node (lf 1253401) (lf 1745101) (lf 1925351) (lf 128655343566906)) (node (lf 123156108083344) (lf 114912858316945) (lf 4722929499901061333084) (lf 128657893703776)) (node (lf 15906349229) (lf 14564384969) (lf 113259361976336) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 53332555816989) (lf 117657945423896)) (node (lf 6493974569610265067656) (lf 103366643761306) (lf 15638257863) (lf 16241680498)) (node (lf 103914654638235) (lf 15638077641) (lf 4501537042520553046098) (lf 14362894422)) (node (lf 56628003282983) (lf 133604958691475) (lf 8658067569) (lf 138554572243056))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 1135030266232471708) (lf 13087506460)) (node (lf 12013756563) (lf 103916399599773) (lf 549498535348551754) (lf 131953073193006)) (node (lf 423355959239426062) (lf 14832738507) (lf 139104664576181) (lf 117661569302606)) (node (lf 11879653513) (lf 65426915254355) (lf 3227973) (lf 11879653513))) (node (node (lf 13624500363) (lf 1499191) (lf 4722803383716721328160) (lf 548894)) (node (lf 30238650327059) (lf 811075) (lf 139104127639725) (lf 133053121708086)) (node (lf 53328528777233) (lf 14027448519) (lf 8389615731) (lf 131955757547606)) (node (lf 129205167055019) (lf 118211594469526) (lf 3187075) (lf 129205167055019))) (node (node (lf 25840603750411) (lf 1482905) (lf 8929278099347788546210) (lf 12483584058)) (node (lf 10805780631) (lf 1630279) (lf 1892527) (lf 548928)) (node (lf 1368227) (lf 123709085573265) (lf 139104664527069) (lf 15435874405)) (node (lf 26391433527334) (lf 123709622493337) (lf 15369109520) (lf 26391433527334)))) (node (node (node (lf 9597689991) (lf 1080961229026328744) (lf 68725987057749) (lf 126454038577176)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 1044962122311188646) (lf 102266258800686)) (node (lf 121506572181645) (lf 15638012041) (lf 134706483585203) (lf 15033983072)) (node (lf 88859811120682653817520134) (lf 1089987672217763986) (lf 8657969217) (lf 88859811120682653817520134))) (node (node (lf 2885902347) (lf 8929061901273753084066) (lf 6510338135) (lf 123155772080156)) (node (lf 86321931657363) (lf 139100905906333) (lf 15906726115) (lf 12214337590)) (node (lf 18144022470673) (lf 15906513101) (lf 7986896999) (lf 15369617486)) (node (lf 15637749897) (lf 4353854988144777773126) (lf 3277139) (lf 15637749897))) (node (node (lf 95118293049483) (lf 64874877435926) (lf 123709890896033) (lf 737310)) (node (lf 118207768879251) (lf 1859779) (lf 139104127393965) (lf 13087752250)) (node (lf 53330676293657) (lf 53331750412361) (lf 8255332459) (lf 1876058)) (node (lf 7315234859) (lf 53332287332377) (lf 9663922192) (lf 7315234859))) (node (node (lf 113809185431691) (lf 33539064422427) (lf 1876195) (lf 13825064995)) (node (lf 50029859676187) (lf 118210990497927) (lf 576522881959002192) (lf 737344)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 139104597410012) (lf 16108003440)) (node (lf 11745452199) (lf 15101272217) (lf 133050571571216) (lf 11745452199))))) (node (node (node (node (lf 1138823) (lf 35737416622097) (lf 4501428942933745877066) (lf 95667712540696)) (node (lf 783705509597364358) (lf 549471593488007194) (lf 65427989127239) (lf 15033720928)) (node (lf 102814874558611) (lf 8486466154191170060422) (lf 16175177905) (lf 15704342592)) (node (lf 1876137) (lf 8855446076609906966728) (lf 1056891) (lf 131956831289446))) (node (node (lf 11208417415) (lf 32439284424723) (lf 139103322218701) (lf 10469228572)) (node (lf 10134659219) (lf 68723570860077) (lf 15638257833) (lf 117659421818926)) (node (lf 8117414157133615939724) (lf 113813212455051) (lf 133605831098546) (lf 15705071722)) (node (lf 127005875298439) (lf 16443416787) (lf 3326211) (lf 127005875298439))) (node (node (lf 11476770955) (lf 1482931) (lf 6376087583) (lf 133051376877596)) (node (lf 954862087519248530) (lf 70373106745376) (lf 1062978719843958954) (lf 12214550582)) (node (lf 53328528793625) (lf 8707854109071898132620) (lf 7986667575) (lf 138552290541646)) (node (lf 58827026554891) (lf 119311441748119) (lf 3244397) (lf 58827026554891))) (node (node (lf 918820095555379338) (lf 12282290327) (lf 1013430876934635680) (lf 16107044894)) (node (lf 118209782145159) (lf 1679561) (lf 1974503) (lf 12483076154)) (node (lf 123705863905425) (lf 62128917192777) (lf 8255135803) (lf 16912449626)) (node (lf 12685025453) (lf 123709622509769) (lf 9664200720) (lf 12685025453)))) (node (node (node (lf 1204363) (lf 62126769446953) (lf 1810525) (lf 10201096216)) (node (lf 1187857) (lf 846779546229620890) (lf 531481387455791142) (lf 16107044899)) (node (lf 102265051635850) (lf 15638012103) (lf 1085497268139327664) (lf 13825065027)) (node (lf 1026919682631073954) (lf 102158438002440724053245970) (lf 1007711) (lf 133056611369066))) (node (node (lf 110511187370119) (lf 102816485367955) (lf 139103053652125) (lf 102265050841116)) (node (lf 10403111059) (lf 68723839311901) (lf 8855486620552901755048) (lf 15369355310)) (node (lf 52228882915351) (lf 1053954476615417994) (lf 16443662549) (lf 16241942642)) (node (lf 1384489) (lf 14832803989) (lf 3326245) (lf 1384489))) (node (node (lf 13624270987) (lf 1482901) (lf 1843297) (lf 12214255646)) (node (lf 30238650343447) (lf 581699) (lf 139104396091627) (lf 126456051843126)) (node (lf 35736342732825) (lf 423382350740111374) (lf 2007257) (lf 15369683030)) (node (lf 129205167038635) (lf 972895731106496662) (lf 3211639) (lf 129205167038635))) (node (node (lf 25840603766799) (lf 12282306713) (lf 133606435250403) (lf 12214255651)) (node (lf 88520954929301) (lf 1876173) (lf 1925327) (lf 131953878499386)) (node (lf 319523) (lf 123709085573321) (lf 4722929499901061333052) (lf 131956428636256)) (node (lf 15906218125) (lf 119311441666201) (lf 117657408552976) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 51133398294557) (lf 10201284632)) (node (lf 7674566190327676371080) (lf 846779546229620890) (lf 15504007367) (lf 16912449571)) (node (lf 121506840682651) (lf 14027399305) (lf 4501537042520552914994) (lf 737347)) (node (lf 30239724199943) (lf 133605092909203) (lf 8658067553) (lf 138554706460786))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 1135030266232406172) (lf 113260167282716)) (node (lf 14161240211) (lf 139100906021037) (lf 549498535348551722) (lf 133052584837166)) (node (lf 423355409148067854) (lf 15906480331) (lf 16980549845) (lf 13825163342)) (node (lf 15637815465) (lf 65426915254295) (lf 3293509) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 65424633258023) (lf 4722803383716452892704) (lf 1597470)) (node (lf 30238650327047) (lf 1630403) (lf 139104396091597) (lf 138550679928886)) (node (lf 53330676293661) (lf 936862535504150670) (lf 8389615723) (lf 133055269191766)) (node (lf 129205167022219) (lf 1777753) (lf 3219847) (lf 129205167022219))) (node (node (lf 25840603750407) (lf 1384601) (lf 827491) (lf 524323)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 1695919) (lf 1597504)) (node (lf 1400995) (lf 132505178595473) (lf 139104664527037) (lf 15436914790)) (node (lf 26391433527310) (lf 14564368537) (lf 126453501706256) (lf 26391433527310)))) (node (node (node (lf 10134560903) (lf 1080961229026328720) (lf 68725987057741) (lf 128653061865496)) (node (lf 7674638256168252833928) (lf 35738222026797) (lf 1908841) (lf 11677466670)) (node (lf 121508719730829) (lf 8560262142083443769480) (lf 133605898215603) (lf 1876163)) (node (lf 100617059377319) (lf 5973385299) (lf 8657838145) (lf 100617059377319))) (node (node (lf 5033385995) (lf 8929043885775664726162) (lf 6510338127) (lf 15369207836)) (node (lf 117108257235091) (lf 851282596235411612) (lf 15906726059) (lf 12214362166)) (node (lf 35736342749213) (lf 14027432077) (lf 7986896983) (lf 126457662455886)) (node (lf 1400875) (lf 4353854988144777773078) (lf 3318163) (lf 1400875))) (node (node (lf 112710479093899) (lf 64874877337622) (lf 123709823844560) (lf 15033171998)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 9298240007368016167116) (lf 113262180548666)) (node (lf 53330676293649) (lf 62128917192783) (lf 8255332443) (lf 15435874394)) (node (lf 11879686315) (lf 53332287234073) (lf 10939924496) (lf 11879686315))) (node (node (lf 96216999387271) (lf 67624059232299) (lf 1908965) (lf 13825761358)) (node (lf 50031738724379) (lf 127008023109831) (lf 576522881959002160) (lf 15033172032)) (node (lf 1384611) (lf 132506252353737) (lf 139104597409980) (lf 16242221170)) (node (lf 792729753094504590) (lf 14564270233) (lf 138548129792016) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 62126769446959) (lf 4501428942933745877018) (lf 100065759117336)) (node (lf 927837190414786698) (lf 103916399648939) (lf 65427989127207) (lf 15435874339)) (node (lf 102814874558603) (lf 5973352521) (lf 16175145169) (lf 16107044928)) (node (lf 1482925) (lf 8855378520966094717072) (lf 1056887) (lf 133056342933606))) (node (node (lf 13355901063) (lf 63225878470707) (lf 123709890863261) (lf 10940022812)) (node (lf 10403094675) (lf 68723570860061) (lf 16175145161) (lf 11677679662)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 2007157) (lf 16107044931)) (node (lf 6715398561535624495238) (lf 14832836821) (lf 3350935) (lf 6715398561535624495238))) (node (node (lf 13624254603) (lf 12685058227) (lf 6376054863) (lf 138548935098396)) (node (lf 1237015) (lf 576496490458251296) (lf 1941613) (lf 123157516910646)) (node (lf 35736342749201) (lf 1695823) (lf 13798700558169410289718) (lf 14362034262)) (node (lf 102816082665643) (lf 119311441649815) (lf 3260781) (lf 102816082665643))) (node (node (lf 918828891648401546) (lf 100617260679318) (lf 1859683) (lf 16241279006)) (node (lf 819738705199775878) (lf 1745097) (lf 1974479) (lf 15369453626)) (node (lf 88521156264080) (lf 62128917192721) (lf 2072701) (lf 15369764960)) (node (lf 15906250925) (lf 15101272279) (lf 9664225296) (lf 15906250925)))) (node (node (node (lf 1335435) (lf 62126769446929) (lf 53332555817045) (lf 13087473688)) (node (lf 97316510998665) (lf 103366643826858) (lf 15638257891) (lf 16107462768)) (node (lf 102264984453258) (lf 13490512009) (lf 1990771) (lf 13826023502)) (node (lf 1368103) (lf 133605092925651) (lf 974943) (lf 138554169589866))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 1135030266232471756) (lf 10469507100)) (node (lf 12013723795) (lf 103916399665309) (lf 1925227) (lf 126455514972206)) (node (lf 423355959239458838) (lf 7315497035) (lf 16443662517) (lf 16912449603)) (node (lf 1384615) (lf 9003002018649834406036) (lf 3326247) (lf 1384615))) (node (node (lf 11476885643) (lf 2007221) (lf 4722803383716721393744) (lf 12482723870)) (node (lf 47830836387863) (lf 614467) (lf 132507057873101) (lf 128655075131446)) (node (lf 53328528777241) (lf 423381800648753166) (lf 1908953) (lf 126458199326806)) (node (lf 129204227498123) (lf 118761685926038) (lf 3252619) (lf 129204227498123))) (node (node (lf 43432789811215) (lf 1499305) (lf 8634112179769926238370) (lf 12215148598)) (node (lf 84122774184073) (lf 1876181) (lf 1925295) (lf 133053390143546)) (node (lf 352291) (lf 114912858284177) (lf 4722929499901061201980) (lf 133055940280416)) (node (lf 8707709976289488486540) (lf 14564384921) (lf 9664413712) (lf 8707709976289488486540)))) (node (node (node (lf 873787397950750854) (lf 132503030833297) (lf 51133398229021) (lf 123155503644696)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 15504007335) (lf 16912769148)) (node (lf 121508719730843) (lf 15638143177) (lf 134706483716307) (lf 1597530)) (node (lf 56628540203047) (lf 1089988771796639938) (lf 8658067521) (lf 56628540203047))) (node (node (lf 1138699) (lf 133603213598867) (lf 1135028616360984732) (lf 117658213859356)) (node (lf 14161436819) (lf 139100906021021) (lf 549498535348355114) (lf 138550143057966)) (node (lf 1318945) (lf 13758980237) (lf 16980549813) (lf 123159127523406)) (node (lf 1384585) (lf 65426781003799) (lf 3342661) (lf 1384585))) (node (node (lf 86321394720907) (lf 65424633258007) (lf 123709890961617) (lf 13825064990)) (node (lf 47832447049751) (lf 1663171) (lf 139104396091565) (lf 12482773050)) (node (lf 35736342700049) (lf 1712209) (lf 8389615707) (lf 138552827412566)) (node (lf 8633859947400709554314) (lf 53332287348821) (lf 83572547584016) (lf 8633859947400709554314))) (node (node (lf 43433863667727) (lf 100067639099544) (lf 893029) (lf 1335360)) (node (lf 1269787) (lf 118211393167559) (lf 1080992568866095278) (lf 13825065024)) (node (lf 1466531) (lf 132506252353741) (lf 139104664395965) (lf 15705350250)) (node (lf 26391433494542) (lf 15101272265) (lf 128652524994576) (lf 26391433494542)))) (node (node (node (lf 13355786375) (lf 1080961229026295952) (lf 68725987057693) (lf 131951596797976)) (node (lf 1204243) (lf 35738222026781) (lf 62129454243881) (lf 11677491246)) (node (lf 6936696433977169445004) (lf 1663051) (lf 134156727894226) (lf 15435874371)) (node (lf 100616656707719) (lf 7852466261) (lf 3162371) (lf 100616656707719))) (node (node (lf 5033517067) (lf 8929061900174174208146) (lf 6510338079) (lf 126454307012636)) (node (lf 99516339658901) (lf 1135011022429913260) (lf 130307900334251) (lf 13087719478)) (node (lf 53328528793629) (lf 15906611405) (lf 7986896951) (lf 128656685744206)) (node (lf 32438747504683) (lf 4353854988144777674774) (lf 3195235) (lf 32438747504683))) (node (node (lf 95118293082253) (lf 531454995955236886) (lf 123709823844512) (lf 1875998)) (node (lf 118207768879239) (lf 1646787) (lf 9298240007368016167084) (lf 117660227125306)) (node (lf 88521223381137) (lf 53331750412305) (lf 8255332411) (lf 15704342618)) (node (lf 12684992683) (lf 123709622509781) (lf 95667175669776) (lf 12684992683))) (node (node (lf 113809185431687) (lf 549472143847866410) (lf 1941733) (lf 14362001443)) (node (lf 50029859659795) (lf 118211393151111) (lf 576522881958805552) (lf 827456)) (node (lf 1417379) (lf 123709085524113) (lf 139104597278908) (lf 16912449637)) (node (lf 1450033) (lf 8265118743802991411352) (lf 85772107743256) (lf 1450033))))) (node (node (node (node (lf 1335431) (lf 62125695688721) (lf 4501428942933745811482) (lf 102264782405656)) (node (lf 927837190414786694) (lf 103916399648923) (lf 531481937547378758) (lf 15436374118)) (node (lf 85772310036618) (lf 14027399367) (lf 16174948529) (lf 16241279040)) (node (lf 1876141) (lf 1728595) (lf 1056863) (lf 138553901154406))) (node (node (lf 13356032135) (lf 102816619602099) (lf 139103322218653) (lf 95667980976156)) (node (lf 12013707411) (lf 68723839311925) (lf 16175145129) (lf 123156980039726)) (node (lf 8117414157133615890572) (lf 1053955576194228418) (lf 13724904574675183108148) (lf 16107724912)) (node (lf 8486285992611741450374) (lf 16443449557) (lf 3178789) (lf 8486285992611741450374))) (node (node (lf 10403045515) (lf 16443154611) (lf 6376054815) (lf 1335326)) (node (lf 17044108140563) (lf 70373106647072) (lf 68727060930667) (lf 12214640694)) (node (lf 53328528793617) (lf 423382350740144198) (lf 16443580633) (lf 123159664394326)) (node (lf 96218878664843) (lf 118211661586583) (lf 3285391) (lf 96218878664843))) (node (node (lf 918828892453707914) (lf 12282405017) (lf 63229100089443) (lf 16912449566)) (node (lf 963853893275631750) (lf 1876169) (lf 1974447) (lf 126456320278586)) (node (lf 123156108116120) (lf 123709085573325) (lf 68727731888189) (lf 126458870415456)) (node (lf 12684992653) (lf 123709622509721) (lf 13087408144) (lf 12684992653)))) (node (node (node (lf 1597579) (lf 97318524526737) (lf 68725987057755) (lf 113259898847256)) (node (lf 114910844559497) (lf 103366643826842) (lf 128108608643271) (lf 16241279011)) (node (lf 51131384569883) (lf 14564335817) (lf 65428660183123) (lf 14362001475)) (node (lf 30239724216359) (lf 118211795902611) (lf 70376932425822) (lf 133057014022256))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 1008927826794610844) (lf 10469531676)) (node (lf 14161207443) (lf 139100906021045) (lf 67627280851019) (lf 128654538260526)) (node (lf 423355959239458830) (lf 14027432139) (lf 139104664576213) (lf 16913031292)) (node (lf 1450153) (lf 1761367) (lf 3350935) (lf 1450153))) (node (node (lf 13624369291) (lf 16443220149) (lf 4722803383716721393696) (lf 524318)) (node (lf 47832447000599) (lf 680003) (lf 139104127639757) (lf 131953610063926)) (node (lf 35736342732817) (lf 14027448523) (lf 16376463576) (lf 128657222615126)) (node (lf 102816082649227) (lf 118761685827734) (lf 3342711) (lf 102816082649227))) (node (node (lf 43433863553039) (lf 1499289) (lf 8929260084949279064226) (lf 12482723875)) (node (lf 10268893333) (lf 1026937276964864194) (lf 1892559) (lf 138550948364346)) (node (lf 811043) (lf 132506252353743) (lf 4722929499900524331068) (lf 138553498501216)) (node (lf 1433647) (lf 15101272277) (lf 123154966773776) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 68725718605853) (lf 15369175064)) (node (lf 7674638256168252850316) (lf 1548349) (lf 15503777959) (lf 100067235512366)) (node (lf 121508719763613) (lf 14564270217) (lf 134706483716275) (lf 15033172035)) (node (lf 56628003266567) (lf 963886882651390098) (lf 8657969249) (lf 56628003266567))) (node (node (lf 2885804043) (lf 6863008549520194945170) (lf 6510338139) (lf 10469720092)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 549497984988561450) (lf 102266795671606)) (node (lf 18144022470681) (lf 14832771277) (lf 9298262528114529304756) (lf 13825253454)) (node (lf 1908905) (lf 65426780905495) (lf 3244363) (lf 1908905))) (node (node (lf 95117487743115) (lf 64874877435942) (lf 123709890961569) (lf 14362001438)) (node (lf 100615582834835) (lf 1728707) (lf 132507057627309) (lf 12482797626)) (node (lf 53328528744465) (lf 53331750412365) (lf 8389615675) (lf 15033172058)) (node (lf 8633913991695749628042) (lf 53332287348761) (lf 85771570872336) (lf 8633913991695749628042))) (node (node (lf 96216999387275) (lf 1531963) (lf 958565) (lf 1597603)) (node (lf 32437673631771) (lf 127008023060679) (lf 1974385) (lf 14362001472)) (node (lf 1859747) (lf 123709085556881) (lf 139104127525053) (lf 16107044965)) (node (lf 25841342136334) (lf 123709622395033) (lf 131951059927056) (lf 25841342136334)))) (node (node (node (lf 10134610055) (lf 1466419) (lf 139103322218709) (lf 133051108442136)) (node (lf 1812127763) (lf 68723839311931) (lf 16175145191) (lf 13087653934)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 134156727894194) (lf 15436636262)) (node (lf 100617059360903) (lf 14564368595) (lf 3187075) (lf 100617059360903))) (node (node (lf 9597722763) (lf 8929061901273685835922) (lf 6376087639) (lf 128653330300956)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 15772442827) (lf 113261912113206)) (node (lf 18144022437905) (lf 14832738445) (lf 7986798679) (lf 131955220676686)) (node (lf 32438747488267) (lf 4353854987594686316566) (lf 3260771) (lf 32438747488267))) (node (node (lf 112710479126669) (lf 12282388647) (lf 123709823778976) (lf 15435874334)) (node (lf 118209782161559) (lf 1679555) (lf 8855504637150434525356) (lf 12482986042)) (node (lf 123705863938201) (lf 62127843434513) (lf 8255266907) (lf 16107044954)) (node (lf 11611234445) (lf 14564384981) (lf 100065222246416) (lf 11611234445))) (node (node (lf 113811198697611) (lf 549472143847866394) (lf 2007269) (lf 14362632278)) (node (lf 50029859659787) (lf 127008023044231) (lf 576522881690370096) (lf 1876032)) (node (lf 1417385) (lf 132505178546321) (lf 139104060407996) (lf 16913309820)) (node (lf 35737416622121) (lf 51133398212635) (lf 10200793112) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e56103820d0d35 0x1e542ee82050bc5 0xd6c21d83468f2b 0x1e6618782ee8f2f) (w 0x122a3cdc203058d 0x404096448b832a 0x1e7e07a828e8f3b 0x1b823d0c20d058d)) (q (w 0xfac17747a38202 0x52421e84528f4b 0x1d6c08086e68f4f 0x1eae2b1858e8f53) (w 0x1eb633183650bb1 0x1ebe1b4836d05dd 0xb1a3d8c34305dd 0x104432047b3840a))) (q (q (w 0x3741e747b58ebe 0x157c2b086de8f6f 0x1eee080812e8f73 0x1e401f821d03d9) (w 0x340c5804900fe 0x10dc21e86588f7b 0x1d5c221865a8f7f 0x7040f947bf8f7e)) (q (w 0x17ba3e1c64d0f83 0x523e2c149028a 0xb023e3c175046a 0x8140f847c9853e) (w 0xc1c18783ce8f97 0x1e7e14b879e8f9b 0x8da3e7c0cb0261 0x7842bd47d18486)))) (q (q (q (w 0xa7c16147d383ba 0x1f5e2c981490fab 0x1b523ecc5290a41 0x11823edc709056a) (w 0x19fc00a47dd86de 0xdec23047df8e22 0x1f8e2cd864e8fc3 0x166c30a47e58cb6)) (q (w 0x10fc32c47e78c12 0x1b7c2aa86ee8fd3 0x1b542cd86e08fd7 0x1fbe2ca876e8fdb) (w 0x1fc63ab859b0df1 0x1a0638a86810029 0x1fce36f8103020a 0x1fd634a872f0029))) (q (q (w 0x19d637986750029 0x1a0e34187190029 0x19c636c86710029 0x108c20f836b05dd) (w 0x117a3fbc45d08c2 0xfc4177842306ce 0xbba3fcc7f707ee 0x1e923fdc423083e)) (q (w 0x11143a247a587c2 0xaec2bd47fd8882 0x61c0c4847d08fe 0x42c00581088fff) (w 0x1bd4279869a8213 0x20061b382ee8217 0x1cc2401c6ff0dea 0x1ff63fe8655088e))))) (q (q (q (q (w 0x15e2402c21f04fd 0x1ae2403c47d08fe 0x195a404c6f70a86 0x52405c64b0a86) (w 0x1b4a336c6bd0cda 0x684132480d8a86 0x1d2c33f818a901f 0x11f423f857a8cff)) (q (w 0x1dfc34a818a9023 0x5e42d285aa8d2b 0x16ae23f851e8b4b 0x5d4132481388f2) (w 0xb5c1e8481582e2 0x14ec383481785a6 0x14a428f48198dee 0x198c1bd87fa9037))) (q (q (w 0x153a40ec65d0cce 0x111c351481f8a52 0xb4c18148218c92 0x1ba42b1875c8607) (w 0x112432448238f72 0x1fa432b48258d42 0x111c22187448fd3 0xa7432247e98fd2)) (q (w 0x1a7c00a4827853e 0x205400a48298cd2 0x19ec00a4815902e 0x119c330467b8e1a) (w 0x3e43ab482b8cca 0x11fc28e482d8c72 0xe3c1e6482f88f2 0x69a419c3e11063)))) (q (q (q (w 0x14e43a9483582e2 0x105c3ab48378a7e 0xb0a41cc6390ede 0x704140483b8556) (w 0x89413f483d854a 0x10c0248090907f 0x210e26384b29083 0x211636181950eb5)) (q (w 0xc6a423c4c70ad1 0x9241474849836e 0x7040fb484b8486 0x169c2e8859c909b) (w 0x22e8c1790002 0x15ba2cec59f0b3a 0x4d4161459f898e 0x214614b82c2909f))) (q (q (w 0x96a429c467096d 0x102c2b44855832a 0x5dc23c846e90af 0x21660ca825688df) (w 0x13f242dc29d0585 0x89412b485d840a 0x2186265857890bf 0x962431c19503e9)) (q (w 0x1ac2f74865844a 0x15fc127857890cf 0x21ae10f825690d3 0x17da436c36f08b5) (w 0x814437c6b10406 0x1e54437487183de 0xbd41ee82ee90df 0x1be2439c3d1079a)))))) (q (q (q (q (q (w 0xf3a43ac64f0886 0x13f243bc3e305ea 0x6b441a4879898e 0x1bcc1b5880290f7) (w 0xa9431648038dea 0x21fe1d282ee90fb 0xbba440c027079d 0xf42441c3dd07c6)) (q (w 0xfd4177488585fa 0x22262628568910f 0xbba445c1c10da9 0x93429b488d8742) (w 0x91415d488f8a9e 0x8740bf821a9123 0x87603781f28437 0x12aa449c24304e9))) (q (q (w 0x12c244ac54f036e 0x131c27c489788ca 0x20061b588009133 0x5244dc87b04c9) (w 0xf22300c60d0c02 0x13b4236435186a2 0x88c2e8489d89e2 0xe8422e42218442)) (q (w 0x5ec00a4223879a 0x227e1bd82ee82f7 0x22862a7847f111d 0x1172451c23104c9) (w 0x7d2452c461066e 0x8c414a48a7840e 0x22ae292856c9153 0xc3c22e48ad8a9e)))) (q (q (q (w 0xe9c2bc48af88be 0xdd428082ef1163 0x1a8422286a29167 0x17a410186a0916b) (w 0x15ba45bc86f09ca 0x12a42a748b9882e 0x11b623c846c9177 0x22f62c9859b0e11)) (q (w 0x10c621882e90865 0x1eda219c36508a5 0xea428e47b78f4a 0x23062c182c2917f) (w 0x162c2c183d7089d 0x12a41f4854e9187 0xe841778397118b 0x23260db854e918f))) (q (q (w 0x232e34b806b0bbd 0x1d7a466c57d0d69 0x157c3af48cf8ac6 0xcdc19f809491a3) (w 0x23562c5812c91a7 0x235e07080e30029 0x236622380cd0259 0x1daa46dc2310a45)) (q (w 0x237e2cd88dd87ca 0x238621b85930b1d 0x238e2b183890809 0x20ea472c3e50799) (w 0x5841c2483b8b2a 0xba4172845b08ba 0x23a62cc858e91cf 0x23ae2a984c70961))))) (q (q (q (q (w 0x6d400e830d0065 0x23be080840691db 0x23c61fb83f105dd 0x227a443c3ef110d) (w 0x3e4203489f86ea 0x12da479c55f063e 0x93c14648f5863e 0x1b409748f7848e)) (q (w 0x23ee07b812c91f3 0x26c04b80190065 0x155420784068033 0x23fe3ca82c691fb) (w 0x1a92480c2310a3d 0xd741a449038aaa 0xd541a3490580da 0x24260368130920f))) (q (q (w 0x1922485c0d50259 0x154029490d8286 0x24460e988a8921f 0x180a489c40f089d) (w 0x103c2b449158286 0x246615a8626922f 0x233420784110d6a 0xb6a466c40b081e)) (q (w 0x155c2c745b58b6a 0x2476295851c9237 0x153a48fc1590585 0x103c22649218a12) (w 0x1472492c6b51247 0x15542c749278972 0x249e29589269253 0xd1a495c465090d)))) (q (q (q (w 0x3e4324492d85e6 0xf2401283cc925f 0x24ce0ac844e9263 0x13e249ac2f30d41) (w 0xa3434c493786aa 0x165c44386a69273 0x1a7c35586b1112a 0x24c418083c89277)) (q (w 0x24fe2928568927b 0x12e435a85910a3a 0x155426686b1098a 0xbbc26786b5081e) (w 0x2506355869f124e 0x11324a1c35b09f9 0x2516355889507a6 0x22524a3c53f0b1d))) (q (q (w 0xf9422d494987ca 0x25364a386a29297 0x1ad42aa85911296 0x1a8435686b10882) (w 0xce44a086a709d6 0xbbc26784cd067a 0x1a9449386ab0d3e 0x14644a2492789d2)) (q (w 0x24fa4a0c6b10b2e 0x250428f49458b2e 0x1a841ad89450972 0x1ac449384c509d6) (w 0x251608084049283 0x24e614b829f1271 0x25024a7c26f0c05 0x133c35a8555081e))))))) (q (q (q (q (q (q (w 0xe8c44a4941886e 0x2504177839f12a3 0x2506493869f0d56 0x1a824a9c2910d31) (w 0x2504353495589d6 0x255e17983b89283 0x100a4a0c4e11281 0x25043524959886e)) (q (w 0xcf419c845a9283 0xe341f282ef12b7 0x116c1e983b892bb 0x1a8c1c3833d0672) (w 0x25424afc4eb116a 0x257a4a8c2ef110e 0x1a8c29f84eb126a 0x249c4a0895d12a2))) (q (q (w 0x24d635686ab0d3e 0xe8c1d0892108b5 0x24d426682ef110e 0x2504493869f0d56) (w 0x249e1ad844c899b 0x8a428f49358d42 0x253c34b49418a5a 0xb6a4afc54307ae)) (q (w 0x13a426645b18b62 0x258624f854e899b 0x25624b1c3a30a9d 0x3d42024959881e) (w 0x259e21b892292cb 0x14a42bc840b0899 0x10dc26689670d6a 0xd6c34f893d07a6)))) (q (q (q (w 0x25a627586b10d42 0x24944b5c5290af1 0x245648a8648924b 0x10ac313814d089d) (w 0x1a924b6c96b0816 0x13ac49e496992d2 0x25a435383e512df 0x40414149698d3e)) (q (w 0x25ce136818a92e3 0x25aa4bac0cb0259 0x1ad435389778ff6 0x1a7c35585910b2e) (w 0x15544a386ac92f3 0x25a427588b50d46 0x1a9426686b112f2 0x208449a86a692f7))) (q (q (w 0x102c21183d309d6 0x1ad4294896b112a 0x1aac34f82ef12f6 0x1334358897912d2) (w 0x117c0b085dc926b 0xb6a4b4c35506be 0x103c35242db8b66 0x1554221858e8b67)) (q (w 0xb0a4bec64912f7 0xf9449e497f8296 0x260e03683489303 0x1a624c2c5950b1d) (w 0x246608080f91232 0x113a49ac4e11269 0xf7c4b7498787a6 0xe94492496f8d3e))))) (q (q (q (q (w 0x24ec44a835b07a6 0x13ac27086a10d62 0x14ac17484cd0d56 0x2252492c6a71042) (w 0x25bc492888709c2 0x14ac174869f0d56 0x23ba492c6a5126a 0xbcc24348ef8ac6)) (q (w 0x158c07d8406890f 0xf761ee893c926b 0x1ad249dc41f0af1 0x25be205840f0af2) (w 0xf224c4c7fb0af1 0x13a4492498b85f6 0x22d429f8956924b 0x22544a483d30d46))) (q (q (w 0x24941c386ab0a2a 0x138427586a10d5a 0x9940d681a6916b 0x14fc4be86a4834f) (w 0x1ad24bec6ad0d46 0x1a7c355897d12ee 0xcbc4a54977899a 0x1334261897d8662)) (q (w 0x25dc1c682ef116a 0x2636355869f124a 0x11044c7c0f90809 0x264635a85550c4e) (w 0xf3c1328027034d 0xe1c4c88648834f 0xbbc21184250816 0x25dc355869f071a)))) (q (q (q (w 0x249427586a10d4a 0x1aac28c89489323 0x235c0e689729327 0x150434b852d034e) (w 0x1ab434f86ab0cd2 0x15544b586b4834f 0x1a9422081a70b1e 0x147c1f284eb0d42)) (q (w 0x25dc4c689911326 0x22d42708925099a 0x133427086b112f2 0x19a603685dc899b) (w 0x11b2237c2d908dd 0x5d411e446d82ee 0x6960b881a4847b 0x14da1cbc2d7072d))) (q (q (w 0x5dc238453788fe 0x8ee0ba823a88e3 0x7521ccc2d70731 0xb5419441d582e6) (w 0xe5616b83948653 0x8fa0d4c1710351 0xb4c180423f82ea 0x8e60ba82388603)) (q (w 0x75a11bc175046d 0xb5419541d782e6 0x137e23e84de8657 0x12aa16ac2d5064d) (w 0x11f426d432788f6 0x136e23e84dc8957 0x227226ec1750fa1 0x166446f47d182ee)))))) (q (q (q (q (q (w 0x1e9e2cd87a6913b 0x149a190c2cd0641 0x11d4264452788ee 0xe2e167838a88eb) (w 0x11a20ccc16b0331 0x364419416f82de 0x1326221879c88d3 0x2072419c43711f9)) (q (w 0x165c219481d8ca6 0x20f62ab883c8867 0x239a45ac55511c1 0x205c43948d78842) (w 0xef621c83bc90e7 0x100a21cc4551165 0x166c22748b38aaa 0x238621d845291bf))) (q (q (w 0x244a473c44911f1 0x10f409648f9886e 0x244e21b840491fb 0x231a4b9c5430b1d) (w 0x168400048c78306 0x62d180008b43 0x5e22d1c5a702f1 0x172c2a241798b52)) (q (w 0x15162e785448b4f 0x16c22d4c5d30b79 0x171c2df45b18b9a 0x16fe2e385c48b7b) (w 0xb6a2d0c5bb0b41 0x16bc2d642db8b76 0x62d780008b5b 0x520b8c1710029)))) (q (q (q (w 0x5cc00a417782ee 0x5d60ba801482e7 0x520bec17d0029 0x1a1c00a45af8c8e) (w 0x171634880148b77 0x522e3c68d0029 0x1a2400a45cb8c4a 0x562ed80148b9b)) (q (w 0x62a003c0070315 0x440c5400d801a 0x62e33b818a8023 0x5be23982d102dd) (w 0x11c2239c2d908d9 0x11e43e8447188f2 0x5de16c81768b9f 0x16ba0c5c71b0315))) (q (q (w 0x1c7c2dd45af8ca6 0x171639585c48b77 0x172a2e3c7270b8d 0x1c8c2e645cb8c62) (w 0x562f380148b9b 0x242a2e9c5950f91 0x110c47745db888e 0x10e61bd84388c4b)) (q (w 0x238a323c59311f1 0x164c4bd4677887e 0x1a2616b88c68d0f 0x1332346c33108b5) (w 0xc7c49644cd89d2 0x1a7c236891c8d23 0x157c2c7471b899a 0x1f46282854e8f93))))) (q (q (q (q (w 0xe7c1d1845b12a2 0x1aac177871b0742 0x98426e471b8d3e 0x340038174918f) (w 0x23be08088d891c7 0x1a94485c4430c91 0x254607d8626925b 0x133434f846d0a39)) (q (w 0x25e618f840292ef 0x102c2af84e50d42 0xe1c485837508b6 0x1abc38d86ab112a) (w 0x20844a3497b899a 0x25ec4a3c3e50d46 0x1a942af86ad12ee 0x26224bbc4cd0d5e))) (q (q (w 0x165434d497b89a6 0x26244c8c6b5131b 0x1a7c05a839712ba 0x147428f82e90d56) (w 0x25dc266869f08da 0x2d428f495d8e36 0xd9c27a4977872e 0x1524285499386ea)) (q (w 0x15b4155869a932b 0x157c20584250c4e 0x1ad429286af0d4a 0x1c6c266895d0a52) (w 0x110434886a2932f 0xd541b386a1127a 0x1a94356899708b6 0x133438d869f0d5e)))) (q (q (q (w 0x1a942af86ad128e 0x7524cbc4cd0d5e 0x2bc44d4999809a 0x24bc313499b800a) (w 0x7740ea492f880a 0x2cc4cec295051e 0x1e7c202499f8016 0x157c497479f8ada)) (q (w 0x102c1c386af0d4a 0x242e352890b084a 0xb1213cc2790969 0x264c22d44b5853e) (w 0x265c266871b1216 0x1a942af86ad128e 0x9fa38dc4cd0d5e 0x23cc324490b8202))) (q (q (w 0x251e21286270816 0x10224c8c5291321 0x264438d4993863e 0x3e42ed471b92ba) (w 0x22fe1d088be92bb 0x264628f83a30a45 0x23aa4cbc0d504b1 0x1a8435889a1863e)) (q (w 0x153a4d1c4ef09c6 0x124c1e449a5891a 0x1a944d186ae8927 0x1a824d1c4650d6a) (w 0x268c45f49a79316 0x221c4d249a3883e 0xd1a4d2c6ab0d3e 0x14ac4d249a985e2)))))))) (q (q (q (q (q (q (q (w 0x1c6c34f86ab05de 0x26ae27786a0934b 0x1aac17789a51239 0x33447d491d8d3e) (w 0x26b60f484de934b 0x26c649d89af8afa 0x189c35a84171165 0xc7c4b088d71362)) (q (w 0x13bc4d186af0d42 0xe1c1cf83a30d4a 0x1a7c35582ef123a 0x209248ec4cd0e36) (w 0x247638d891d09de 0x22e22d2c2a90b49 0x14ac4b048b9854a 0x26ce20b88f29347))) (q (q (w 0x19a41a449b58c4e 0x26e627186b0936f 0x260a4ddc0af072d 0x1194291498386be) (w 0xddc0b0845e937b 0x25a44db89bf884a 0x1ac44d98627084a 0xb124b4c6af063e)) (q (w 0x25a432449b78556 0x1922266c4cd123a 0x13344d54969936a 0x1c41444cd8e36) (w 0x14824dac00d0022 0x270e10f89c1870e 0x133244bc4c5112d 0x4b2266c71b09c6)))) (q (q (q (w 0x192409a80cd1232 0x116c22f83f90c06 0x14a44b5857d0672 0x133435a84230d46) (w 0xe1c4de471b923a 0xce44a54919843e 0x1ad4211871b12d6 0x2362266c91d099a)) (q (w 0x50446c471b81f2 0x26f606a8130923b 0x271607080e31051 0xf42266c4cd0d49) (w 0x24b426649c785fe 0x27261f789a2899b 0x263a4e5c13911cd 0x1aba4c7c6490712))) (q (q (w 0x11044d349cd908e 0x22524d3c6a51042 0x1aac17783a9074a 0xc7c45949cf8d3e) (w 0x13bc35786a11167 0xf224e8c38909d2 0x1ad2248c6a30922 0x273c2a7849113a2)) (q (w 0xe8420f83a50816 0x1aac17786a50752 0x124626686b30d3e 0x124441089a71291) (w 0xbbc1d483a1074a 0x263a248c69f0d56 0x13944c0498f8ab6 0x1acc4c786a3134f))))) (q (q (q (q (w 0x1a941d0840b099a 0x12444b084210c4e 0x1aac17783a9074a 0x269c410498f8d3e) (w 0xe942488961131e 0x1aac17783a90742 0x3ec20244918d3e 0x263e2ad858e9043)) (q (w 0x1aca27cc4c509f1 0x273e26689a7931e 0x1e524e8c2b50af9 0x3141e749d382c2) (w 0x275e292851093ab 0x163a4abc38912ad 0x15742c749d98ab2 0x277618f834693b7))) (q (q (w 0x273a282c50512c5 0x1acc27486ad0a72 0x4c24b1c6a5099a 0x235c4b449df819a) (w 0x1aac17783ef0d42 0x14e435649698d3e 0x133435989cf09c6 0x24844d6496992d2)) (q (w 0x1ad429985790afa 0xfbc248845b12d2 0x1abc34f86ab05de 0x163a248c6a512c6) (w 0x25a635689638a72 0x26b6359855b09de 0x124624884cd0d4a 0x14cc4d7c9af0af1)))) (q (q (q (w 0x23fe47f869a939f 0x1012248c92d0921 0x266a4f0c0f9082e 0x156c201499b816a) (w 0x279601083d093c7 0x11d24f3c91511c1 0x26d20ecc4b103b2 0x54c46f44758d56)) (q (w 0x27a61c38978936b 0xbba4f5c9270d61 0x100a4f6c4290856 0xe9445849ef870e) (w 0xbc41c383c89163 0xe623cbc7970806 0x27c61e783c9015e 0x1ab24f9c3870809))) (q (q (w 0xe3428e49f589c6 0x27d435849f78a5e 0x27e606f83ce93eb 0x8a44fdc5310a3d) (w 0x27f619a80928453 0xf224e3c0e3138d 0xd6c22949ff85ee 0xee62c483b89403)) (q (w 0xf3a501c4e113d5 0x13c14a4a0585fe 0x19a63348130940f 0x74c504c1050521) (w 0x283644f845e9417 0x267a507c1010c91 0xdd4248499f816a 0x27c2508c45b06f6)))))) (q (q (q (q (q (w 0x27c2509c2e5060e 0x1a9250ac2e505ee 0xacc23a4a179252 0x286e1ad84509433) (w 0xbe41e74a1d8d62 0x28862698578943f 0x288e13282430479 0x28961f483df05dd)) (q (w 0x28123d3c3d30f4d 0xfcc1774a2781c6 0xea444743f387f6 0xe9419b87989453) (w 0xb94252888e8f33 0x28b6250888e9457 0x8c0d682630349 0xbdc0d2c3cf0932))) (q (q (w 0x1344159857e945f 0x14d4157857c9463 0xa44058823a9467 0x13a4237423b851a) (w 0x28d627486ac88df 0xc444474a378a72 0x258c3594a3985ca 0x269e4d386a492c7)) (q (w 0x99251bc6b3146e 0x93c29b4a3b845e 0x134415c857e947b 0xb941748490947f) (w 0x263e29d898e9483 0x60619381810a6d 0x11d229bc0cf0d2d 0x133c26884910952)))) (q (q (q (w 0x290e1ad88988953 0x1a6c0ac84e31439 0x287634b826f0c06 0x269c29c853d0d5a) (w 0x1ad4352840f0d66 0xae423a4a458d4e 0xd6c27c4a47856e 0x189c523857f0d62)) (q (w 0x127c24d840b0822 0x1acc29c86ad0946 0x1ab424f86b10f2e 0x269c29d85390d46) (w 0x1abc18f86b30ab6 0x291435386a5146e 0x26a61aa89a89493 0xbbc525c4d90afd))) (q (q (w 0x9b45238475142a 0x1ab434b85330a6a 0x14e429e854f0d46 0x104431389a70a76) (w 0x1a9435986ab0816 0x292452286a70d3e 0x269c29e8a1c948b 0x25a452286a70d66)) (q (w 0x287635286b30ab6 0x1a8c4a389371295 0x1ac426389a70a76 0x223c248849b093e) (w 0x1abc35986ab145a 0x287452086a5146e 0x1acc2ad89690d6a 0x26a44f844918d4a))))) (q (q (q (q (w 0x269c29d86a31296 0x1aac34f84a10ff6 0x28dc357831f0d66 0x124450e8a410d4a) (w 0xbc4483894a926f 0x1a8c50a81a50ff6 0x1aac49b89a70a76 0xc7c34f84710d66)) (q (w 0x28743528a370d5e 0x1a942ad89690922 0x127c4f544918d66 0x24de1e988de920f) (w 0x11344a3c35b1371 0x279a4dcc40f1353 0x14ec35183ed07a6 0x124435986a7128e))) (q (q (w 0x14e44ab4947934e 0x156c4a38968934f 0x1a8a4a3c6b30d4a 0x12444a383e5131e) (w 0x147a248c6a50d66 0xf4c50149478a96 0xf224b4c6a5081e 0x100a4c7c9250616)) (q (w 0x232423a49e78b12 0x8c445481cb034e 0x1ab42a0869704d2 0x69c5078698834f) (w 0x263c1c3840501ea 0x1ad420789690b12 0x1a8a0d3c49109d2 0x13a435681a70a7e)))) (q (q (q (w 0x8c40e5828c834f 0xa5c14f869913d7 0x9b434d84750ada 0x1a5c2a08a349407) (w 0x153c292852d1406 0x124420781a70b12 0x1a9c35286b512d2 0x1a644a88912834f)) (q (w 0x25bc1c382b30856 0x249423a896b0af6 0xfa4134826d099e 0x15043518697144a) (w 0x1a7c27486ad0a7e 0x254629485890d56 0x22541c682e3085d 0x13a427082b9131e))) (q (q (w 0x11d4268896b0af6 0x23242a786ab04d2 0x1a5c29486a712a2 0x1ab429f85410d46) (w 0x12440d386a509d2 0x241e48386ac834f 0x11b44a8c9ef0a39 0x1a7c483848112d3)) (q (w 0x151c18f85890922 0x241e35783d3081e 0x237a4d4c9a90d59 0x25442484a0382b2) (w 0x8542854951881e 0x142a26bc4d7141f 0x135c23a82171112 0x248c1aa835d0bba))))))) (q (q (q (q (q (q (w 0x103c49386b10b12 0x12444a885250a5a 0x1a7c3558a250b12 0x1204236831f07a6) (w 0xf4c357869f1352 0x180a444c907081e 0x241e137869b1266 0x14fc35683d31371)) (q (w 0x69c35a88890d46 0x291c31348898d4e 0x248e20584110afa 0x13d2493c38713cd) (w 0x1474493896f09a6 0xd1434f848108da 0x1a6a4a8c6af063e 0x102c2be8297123e))) (q (q (w 0xfb430189511352 0xf4c355869f144a 0x241a4a8c4910a52 0x1a8c2a1869707a6) (w 0x1a9c0d3888912a2 0x26a60f4857c920f 0x11d4483840b12de 0x150c34b826904da)) (q (w 0x222429489510d46 0x22260d386a70922 0x1a6432481011065 0x1a5c207892711b6) (w 0x127c23686ad0a82 0x124434f8a430d62 0x241e24d86af063e 0x27d42078589108d)))) (q (q (q (w 0x1ad4483854f0a4a 0x27bc46d49278d5e 0x1a6c2b6829f0d32 0x12042a0846d0d2e) (w 0x1a7c2a78525124e 0x1abc18f85890922 0x241e35a8907081e 0x291c31381530d35)) (q (w 0x249c27c857a924f 0x126c464835b08a2 0x254624885290a9e 0x2544358849f12d1) (w 0x1abc18f85890d3e 0x124448385290a9e 0x241c29488c91246 0x69c35384911112))) (q (q (w 0x2226118828e834f 0x24a40d3c1a70d49 0x25460d3858e920f 0x1482483c9070d49) (w 0x1ad24b4c52d045a 0x25b43014907920e 0x1a7c51283ed099e 0x241c1e986a70d56)) (q (w 0x8c429b496d8922 0x249429083fb0c06 0xee434c83bd070e 0xbcc4a883d30ac6) (w 0x69c35384e90d5a 0x1a8c24889070a52 0x1f221dcc6a512da 0xee43578537834e))))) (q (q (q (q (w 0x9c448a43b98d4a 0x174048491588ea 0x15ec15a842e924b 0x13e44a8c52912d6) (w 0x13a444a82e305ca 0x157c2b186af0d32 0x153c24d86ab0d4a 0xd6c2c784f70a52)) (q (w 0x12441dc81a70d4e 0x13542bd41a7920e 0x13e61248a188773 0x138435785370d49) (w 0x19220d3c1a70d62 0x31409a81610cd2 0x252c1e78461086a 0x14de520853f0d46))) (q (q (w 0x252c23089d30869 0x241e4bb851c8cd3 0x252c23081610869 0xb8c33484fe92db) (w 0x13341fa83110936 0x253424881a71482 0x69c26684a10d5a 0x25b44a6496f8922)) (q (w 0x29044b7835f0bba 0x1ab418883f505c6 0x12440d384cd0942 0xb124b6c6b51206) (w 0x19243ca89390282 0x14644e2837d039a 0xb8c1e483cf0a6e 0x9bc30186b507ea)))) (q (q (q (w 0x1a5c13684750d36 0x133427486ad0a82 0x4d416345378a5a 0x14dc183866908c2) (w 0xfd41718a410d36 0x14de0d38491099a 0x14dc351853f1469 0x69c26683f50a9e)) (q (w 0x149435a89cd0922 0x13341fa896d0a9e 0x14de2c781a70922 0x14da334c13511fd) (w 0x163a29bc6b51206 0x240e34b88ff8a82 0xa7c34c828f0462 0x44c08b869b0ada))) (q (q (w 0x984481496d8922 0x1f844b6843492df 0x138c2a986ad1422 0x153c29284e10d5e) (w 0x290429b86b1094a 0x124426683f505c6 0x19a229bc6b5034e 0xfd422d845d06fa)) (q (w 0x12440d384cd0816 0xfd450846698a6e 0x19a4358496d899a 0x124429b840b12da) (w 0x109c4974537834e 0x153c188845b0d4a 0x13341fa85370a52 0x263c1c38491034e)))))) (q (q (q (q (q (w 0x13341fa85290a9e 0x253429b81a70922 0x14a42a784a10d5a 0x69c24884cd07ea) (w 0x12e428f46698a6e 0x13e42bd84a90486 0x232433485630d32 0xfd4294854f0d4a)) (q (w 0x14dc0d38491099a 0x1284252834509ea 0xfd429b85290a9e 0x102c24881a7099a) (w 0x14a42a7831108b6 0x69c26683f50a6e 0x14cc44a41a78922 0x26b4350449185ca))) (q (q (w 0x1e441444a9834e 0x273c17744f980fa 0x12a625486a48a6f 0x27c2334c1a712a9) (w 0x26aa34cc2e505ea 0x2ec05b4829834e 0x24be172842e8177 0xb6e16d85c90a4d)) (q (w 0x240c293c90d129d 0x69c35084ef0d5a 0x19a422786af0aa6 0x24a2e4c6a70d6a) (w 0xe4c2bd84f903d6 0x147448a89270632 0x11b42a788c9112a 0x180c27785dd07da)))) (q (q (q (w 0x4d4486835506ca 0x1aac34f844f089a 0x14a435881a70d42 0x1a9c25485c90cd2) (w 0x17263e486a489f3 0x1a8c41486ad0a7e 0x13e633486af09f2 0x906120839d05b5)) (q (w 0xe761c980e10799 0x9062b782410ad1 0x149c228830506c2 0x1a5c27586af098e) (w 0x1a7435485890a82 0x285c35686b10a1a 0x69c35086b51052 0x149e27c84a90d4e))) (q (q (w 0x147c34b8261079d 0x225423685410616 0x257c35188290d5a 0x153c35386ab0d3e) (w 0xf4c25485270a52 0x1abc2e4866909f2 0x69c35084e50cd2 0x149e198888c89f3)) (q (w 0x1ad22e4c4a10a9d 0x16ce27c86a70b66 0xadc1c9826d046d 0x248c466851d0a3e) (w 0x16cc254840b0afa 0x1a9c27c84110c4e 0x16ca2eec69f08da 0x137a334c4a90a52))))) (q (q (q (q (w 0x177415c890705d2 0x11b433485790afa 0x1a7c27584ef09ca 0x12a420581a70d42) (w 0x1a9420886270b66 0xeea27cc6a709f2 0xe4c1e445b38712 0x1f1c14745dd85ea)) (q (w 0x14ec06685b28c4f 0x13bc4b186ac8cd3 0x1a8427586af0aa6 0x24e2354c6b5034e) (w 0x12416286890a32 0x1a2634d86ab0f7a 0xc74028862512a5 0x9a44e2868906a6))) (q (q (w 0xbd42ee88770792 0x14fc2a086a30d2e 0x118409a82e30d4a 0x13341fa845b0816) (w 0x1a7c3558a411002 0x45c3ca86490b1e 0x116c21a81610226 0xb8c1fa84ab08c2)) (q (w 0x290440086a9099a 0x1ab434f86ab09f2 0x154c27286b109de 0x69c35084eb0d5e) (w 0x14a448346898d6a 0x147c4b788768d53 0x1a245208529120e 0x1ab427c84a9099a)))) (q (q (q (w 0x157c34f84ef08da 0x69c35084eb0d5e 0x166c34d41a78d4a 0x26340d3446d8d4e) (w 0x13e607d86768953 0x118422f83f50ff5 0x1a2607c88e68cef 0x15e2353c5710a9d)) (q (w 0x227c299841f0a12 0x14cc2a786ab0d3e 0x1ab6355869f113e 0x180c35986690c91) (w 0xf941fc84cd0d46 0x69c23683d307ea 0x166434d48298d4a 0x592466c1a7111b))) (q (q (w 0x85435183cd01e2 0x278c23a83870712 0x15c4359850b035e 0x153c18f85290a6a) (w 0x1ac427084a50d5e 0x1fec2058461119a 0x116c213869f0d56 0x11b425486b51052)) (q (w 0x11d635286a1034e 0x10e4357c88d0d61 0x1ad40d386ab0d3e 0x1ab435746ab8952) (w 0x11d435584a90d6a 0x1ac2236c1a708da 0x69c34d859909ca 0xd9c44341a788da))))))))) (q (q (q (q (q (q (q (q (w 0x8c057817088db 0x11d617e83ce8047 0x1b32254c5550d85 0x6ec0f946ab8abe) (w 0x1abe1f383ce8d5b 0x167a358c41d11bd 0xc7c361459f8aa6 0x20a610282c48d6b)) (q (w 0x1682446c2a70585 0xbba07ec0fd01fe 0x116c07fc4250842 0x240e20889b4919b) (w 0x19b2486c53913b5 0x24563648011001a 0x4c2491c41f0afd 0x1c48a4927828a))) (q (q (w 0xe9c1cf851c922b 0x253610184b49273 0xe5a4a7c4c90d6d 0xe7c4dd4953873e) (w 0x2456364891492ab 0xa3a4afc37108bd 0x166c2c74963846a 0x48c052812692db)) (q (w 0x6e418c8018814b 0x14b428f496f8136 0x2c41464977845a 0x14ec2d9498d8522) (w 0x263e18f84068b67 0x26ae07c8443025d 0xd4a4d6c1c10965 0x153a4dcc2fd00fa)))) (q (q (q (w 0x60444a49bb9452 0x8c1e74181911e 0x70425b40238792 0x78c12282be911f) (w 0x14741238236938b 0xc2418049cd8a46 0x9624e7c3d1079a 0x83425a49d38b1a)) (q (w 0x22141cf83ce93b7 0x21ec51149e785fa 0x65c0c885d093eb 0x15ec19e842e8323) (w 0x13bc3b941978afa 0xc5418583ce8ba3 0x232412482749423 0x28662ba8a3c942f))) (q (q (w 0x15e250ec1c104f9 0x161c1624a298a8e 0x28d60ca8766945b 0x200251bc21f04f9) (w 0xb1251ec4610842 0x80c1604a418406 0x14a449d89069487 0x291618483029277)) (q (w 0x8da523c5291201 0xcc412284c3050a 0xa1626785790af6 0xa1416b8a25120d) (w 0x14a428f851d016a 0xf9c13a4a499272 0x11f411b890712a2 0x24e452481890306))))) (q (q (q (q (w 0x147c28e80b5050a 0xacc2bd42858a52 0x90c23d88e309a2 0xa14464854f09ba) (w 0x147c28e82d7016a 0x164448d42858a52 0x1bc03a85d89493 0x195403585e8949b)) (q (w 0x20940d34a4f949a 0x1efc1f287fc904b 0x294e1af84fe94a3 0x32c52ac0750261) (w 0x196c362861514af 0x16442a0892894b3 0x28d651a86c494b7 0x280252ec5991051))) (q (q (w 0x8140fa4a018b2e 0x298649c890694bf 0x1bec32781470bc5 0x1efc1f2890694c7) (w 0x21640d34a659272 0x50c32c48598a82 0x50c3334a678c26 0x114c533840f0c42)) (q (w 0x29a62cb835b089a 0x29ae35f86cf0d8a 0x1cec3b38a690f05 0x13ac2768a6b10b2) (w 0x299448383e507da 0xf4c28f821f050a 0x3dc31948599272 0x13a442c4a658caa)))) (q (q (q (w 0x150c3a2485989c2 0x1f145314a698d86 0x1e42535c1350136 0x29ac0984a6d8b32) (w 0x150445a4a6b8f7e 0x199c32f86590cb6 0x29be5278a6b0c96 0x29aa538c04f0651)) (q (w 0x5f40238095149e 0x4ba535c825018a 0x2540938a4f026a 0x1edc00f81070182) (w 0x3d44128a6b0006 0x1962535c42d0f7e 0x192c333865f14b6 0x296e3df8a6b0cc6))) (q (q (w 0x116c23081130869 0x29ac1218a5a94d7 0x296e26e81e90522 0x2544a58a6f1049) (w 0xca4158804b086a 0xa1452d84c303da 0xb9417184eb09da 0x31418883190616)) (q (w 0x138427488951422 0x90c47184dd0396 0x147416b80b51192 0x21642a7847b0a3e) (w 0x130c538829094b7 0x29be0e581e503c6 0x7ac26180450651 0xb8c2758a6f14b6)))))) (q (q (q (q (q (w 0x72c27084e9112a 0x232412188e309ba 0x147c28e82d7016a 0x241c42c854f08f6) (w 0x1384274889505ca 0x216642c854f08f6 0x296e37a80750c9d 0x1dec00680070b89)) (q (w 0x29c632e801094df 0x1b9400680070ce1 0x34003868094e7 0x16bc32e800c94eb) (w 0x29dc32e800694ef 0x445394a7194e2 0x144e1c4851294e7 0x1c53bc0110ce9))) (q (q (w 0x29e637f81c5039e 0x1bfc003800d14ed 0x29ee18f86f894ef 0x114253ec46711e9) (w 0xe2437b4a7f86ba 0xc7c4194a818df2 0x1c0417986f69067 0x2a16124828c9507)) (q (w 0xe5a11dc2b30475 0x2a262908a878742 0x2a12015c02b01e5 0xd9439f4a858486) (w 0x10443224a8b86ba 0x173c28f4a8d881e 0xf342a5851c951f 0x2a4e27889ce9523)))) (q (q (q (w 0x99254ac393139d 0xe3c1774a97833e 0x18dc20e87629533 0x138c2394a8d951a) (w 0x10d254ec4e11537 0x15ea54fc45d114a 0xcec0334aa18a52 0xa42033c0910132)) (q (w 0xcf426f4aa383b6 0x270629289c0954b 0x10d21dec3d70779 0x20e2553c2e305ca) (w 0x11942594839951a 0x258c0598520951b 0x2aae26386609553 0x2a962bd8aa50af9))) (q (q (w 0x2ab61e6893101c9 0xbba557c07b03f5 0x227a558c37706fa 0x165432d86671246) (w 0x248e32e86530b36 0x27b419b87fb085d 0x9bc3254ab38752 0x16ba55ac6570a86)) (q (w 0x196203ec07900fa 0x1fec55bc6670aaa 0x29c255cc65d0ca6 0x3ca55dc215042e) (w 0x156c32c4abd805e 0x12942854abf8cca 0x15ec559857e9583 0x14a451b851e9567))))) (q (q (q (q (w 0x20862b18820946f 0x2b0e29a82af0af5 0x212a562c96d0c9d 0x132c2738a851332) (w 0x1efc5014ac79586 0x280c3274ac98896 0x6bc2854acb8bfe 0xfd445d8571159b)) (q (w 0x197432987fb103a 0x2b3e25384f70aca 0x156429e89230b1d 0x1994327864b0a16) (w 0x15c42ba826d035e 0x138446486610a52 0x248e56787bf094e 0x1efc20582731595))) (q (q (w 0x248c1e98acf0cb6 0x9cc15a81649247 0x227c22d4acb8afa 0x2b4e4ec866095a3) (w 0x17fc48fc59b123d 0x15f413982970c9e 0x19544ab865895ab 0xf4c27184e50cbe)) (q (w 0x134c51286570cca 0x248c2a58ad492af 0xad40b2867695ab 0x134c285857f1576) (w 0x196c44383f906ea 0x129c32e865315aa 0x14f456943759246 0x196c2cd8ad38cca)))) (q (q (q (w 0x193c3258ad10f7e 0x2324294853304da 0x29c4491837509c2 0xdd632e8653158e) (w 0x232429487e315a5 0x192c22587bf09c2 0x14cc4644ac784da 0x2b3c32e865315a2)) (q (w 0x153a563cac70cb6 0x1fec2be4acf8a6a 0x27b442d862295a7 0x196c2cd81590afa) (w 0x9c432785ff15a6 0x14d432e86530492 0x2b1c5388acf094a 0x221a563c3750c9a))) (q (q (w 0x25ee32e865312f6 0x196431189030c9d 0x2b4e2c082b71207 0x289432b853f1589) (w 0xf4c32e8ad309a6 0x12944bd865b0f7e 0x218433085610ca6 0x2b1624f865f0a8e)) (q (w 0x196c56289ed1205 0x151c538897b0f7e 0x197432984a7094a 0x2b1c1e983750c9a) (w 0x221c564865a9207 0x197420583d309a6 0x9c42ff864f0ca6 0x25ee29a82490af6))))))) (q (q (q (q (q (q (w 0x2b1c4bd892314e1 0x196c48f864e9247 0x134c1f988870bfe 0x194c2be8579052e) (w 0x255c285497b8cba 0x1394528865d0ca6 0x1994271865f0a72 0x2aec52781f292af)) (q (w 0x19240e0895703fa 0x138433084e709ca 0x19264bd85290c9a 0x199432b89a70cb1) (w 0x55c3f1845292af 0x17644ab83ed0bfe 0x197c4b582ef06f2 0x22c432a8a510cb6))) (q (q (w 0x139421c84e30a02 0x194c3248355061e 0x2b1c1e983750cba 0x15f21bac9231206) (w 0x248c1ba85350492 0x192618f865886eb 0xd423f1c37f05dd 0x1418049038746)) (q (w 0x2262491c39913e2 0xadc2be48998b22 0x25ee512895292af 0xbba528c40f0cb1) (w 0x13c0864abb8942 0x22f43f786fa958b 0x27b415c85808fdf 0x146405a823c917b)))) (q (q (q (w 0xba41c24ac7848e 0xc7c3c64ad385ca 0x205640a87de95ab 0x2b5e1e4830b1279) (w 0x2b6630f83d70ed9 0x19256dc3130061 0x23c43f040658682 0xe04527434185c6)) (q (w 0x13a432f4add86de 0x2b8610684fc95bf 0x4dc4ba4ae38b32 0xc6186803092eb) (w 0x1f142ec815b0cb5 0x1b3c1ad86be8f8b 0x2b9e2cb84fe95cb 0x9fa574c88308c1))) (q (q (w 0x1d435f4aeb81ee 0xa740a982c495db 0x11c616c847095df 0x25522e7c2d90b9d) (w 0xea450c49558786 0x298e3e28a629433 0x12d2293c2d70a4d 0xde426b44b58b2a)) (q (w 0x21e62c8887889af 0x167a471c01111c5 0x10fc2d9459f8b22 0x2a5e0718a968b67) (w 0x1a42479c44111e5 0x110c4f046918882 0x26ce22089b293c3 0x1eea509c30f1425))))) (q (q (q (q (w 0x11044d347bb8886 0x28ae1738a2a934f 0x26f238dc1370e35 0xb5c4bd49bd888e) (w 0x286e2cb8a1a92f7 0x1eda4d6c5611359 0x155c45c47b78012 0x124617684909173)) (q (w 0x276a16dc47705b5 0x54c35844778b32 0x22f60c388bc8d63 0x260a4edc5970b1d) (w 0x16542b649838892 0x10fe21f840295e3 0x2232579c43708a1 0x110c334488d8b2a))) (q (q (w 0x6460b581908cd3 0x163a223c44713bd 0xc04349df8892 0x62c4714085810a) (w 0x238e2aa89e0810f 0x2a4a4f0c3e90d31 0x10ec50d4a9389e6 0x2aa611a8aa89437)) (q (w 0x2532500c43b1401 0x16643d9494d8b2a 0x10ee21d89da95eb 0x246a4edc4410f91) (w 0x14ec4ec4af78b2a 0x2be60f084de93b3 0x29ca57dc04f0655 0x7c4f24a738dca)))) (q (q (q (w 0x2bf60cf8a2293cb 0xf3a57fc387139d 0x2cc2914b018602 0x17bc1af87349607) (w 0x20403f85ae960b 0x20618c803280ff 0x15fa18cc0ab051d 0x10944414b0789aa)) (q (w 0x2c2e1af88789613 0x7ec586c25f0519 0x2c460028106961f 0x1c006801102ed) (w 0x89c0434b1388f2 0x2c5e0088170962b 0x1e2258cc18b001a 0x1d7c39f86411366))) (q (q (w 0x41a58dc6630f22 0x2c764c68291009e 0x2ab258fc3a90301 0x105c2cf4b218a32) (w 0x2c96207859e9647 0x167a593c0c90001 0x286c3314b298556 0x11be23784c29657)) (q (w 0xa2a596c2310519 0x1ec2d7428b8206 0x205c184887e965f 0x41a184c3cd07a2) (w 0x2ac14a487f884e 0x294e1038a528157 0x15b2598c2070bb1 0x19824e0c4051382)))))) (q (q (q (q (q (w 0x9b45894b3389d2 0xabc1474b3584d2 0x340088600966f 0x2ce630b80070c2e) (w 0x4400680070b99 0x1b43dd45cd8eea 0x2cf60e2898c9677 0x2cfe008800702e5)) (q (w 0x4400680070cf5 0x65435f4b418e72 0x3dc31b4b438e76 0x2d1e09787bb168b) (w 0x7d25a4c4671359 0xc7c3ab4b4b80d6 0x15841404b4d8e6a 0x20fe2ae883e969f))) (q (q (w 0x11725a2c1011689 0xc7c3124b518ff6 0x15040ca885e96a7 0x2d5627381a690bf) (w 0x1ba25abc06f0e81 0x1e125acc55d0ab2 0x32c3084b5b8a82 0x1c3414b5d81aa)) (q (w 0x17525afc00d0022 0x188a0a8c151029a 0x19525b0c0fb0202 0x1b025b1c4410886) (w 0x2d965ae8605019a 0x2d9e09f81430bdd 0x16ea5afc76516bd 0x1dcc0068011000e)))) (q (q (q (w 0x2dae49681a696d3 0x1f02537c01114dd 0x1efc2c74b6d80d6 0x2dc6224834c96df) (w 0xb025b9c29f0b3d 0x8b44fd4b75840a 0x2de60dd81f096ef 0xb0a5bdc2f316e1)) (q (w 0x3740b94b7d8282 0x9a40724b7f81b2 0x2e06005800304e2 0x7d25c1c0750e69) (w 0x13243ab4b8580ea 0x1ac0984b878cb6 0x14f42a187529713 0x11fc23d854e9717))) (q (q (w 0x21c43ca8704971b 0x174c53682c08f2b 0x21c60d782188ba7 0x25c04981b10431) (w 0x2e3e11885208363 0x7525c8c0ad0799 0xd2a5c9c5cf0982 0x158c2034b9585e6)) (q (w 0x7ac0f28096880f 0x404035812e972f 0x169615385a49733 0x106620d84190b69) (w 0x15045c5846b0e99 0x2e7608087449737 0x2e7e14f85950585 0x2bda5d0cb7d0c21))))) (q (q (q (q (w 0x242c3a24ba38fd2 0x2194095827e974b 0x2e9e1b884608257 0x118422e84211561) (w 0x2eae4df88f11753 0x1b043a685411745 0x51423b4ba38dee 0x17ac5d58634975b)) (q (w 0x2ec618f84b0975f 0x4aa5d1c4f11745 0x1b72095c58f044a 0x2ebc3a34ba39746) (w 0x4d40a481450276 0x50430887110e96 0x2e965d28656975f 0x2ece2918991072d))) (q (q (w 0xb6e1cd830505b5 0x1182182c2a51645 0xd9c478439b9562 0x2ed626487449647) (w 0x2ed221ec43d0f39 0xae433f479d96ca 0x158c3a24bb5856e 0x2ee6294857c976f)) (q (w 0x14a43aa4bbb8eaa 0x2ef63888a8f1746 0xb1a5dfc02f0131 0x200422d4bc18b32) (w 0x2f1626988869787 0x163a577c59b15dd 0x1d4c2ae8bc79716 0x1ff40af87f89793)))) (q (q (q (w 0x2f2e388874b0f7e 0x2e96112855d1749 0x1d4a5e4cbc90d81 0x2e9636e86c1174a) (w 0x16645e6c4e70ea1 0x2f2c36e86f71792 0x2f265de8ba30eaa 0x2f3e13984d50cfd)) (q (w 0x8942ae8aeb0cad 0x1bdc14e86c10ea6 0x18d414e8aea97a3 0x157432b86f71792) (w 0x1b045de8753044a 0x9cc5da4aeb8dba 0x1d545d285290afa 0x7a44484ba59746))) (q (q (w 0x14a44b5857d1123 0x1d545d2863517a2 0x2e9636e8ba315d6 0x4942c0815d00c9) (w 0x29c0c282470242 0x8fc11c800b0162 0x5740f580648473 0x2c40538121024a)) (q (w 0x145c56389cd0016 0x18d411c857d0afe 0x2bac5d28297053a 0x1bdc5d187550dba) (w 0x8945de875280cb 0x29e36086dd043e 0x2d945d0858504b1 0x219211cc6c10cae)))))))) (q (q (q (q (q (q (q (w 0x2eea11fc7531716 0x19437b8239052e 0x2d9411f8ba3014e 0x195c36086dd00ca) (w 0x1d142b1890a80cb 0xdc14142398cae 0x4bc06880d30b3a 0xde0808563025a)) (q (w 0x1d440ae837f177d 0x168c104820b0bd6 0x1c3c097803700d2 0x7f4080867d0e92) (w 0x1d143a3859b058e 0xa6431a89ed084e 0x1d2c11c829b053a 0x195c37b86c10e22))) (q (q (w 0x29c032879d0fd2 0x195c5d187550dba 0xde37b8657175e 0x1172032c529151d) (w 0x2ac2053ca0d07de 0x34622e845f07e2 0x196032889112d5 0x9f2069c2050969)) (q (w 0x1d42104c1f104a6 0x8e63a6820b89c6 0x8e211fc07503e5 0x1b0457b854101a6) (w 0x1d5432b86f7175e 0x1fa401b86dd0d46 0xa7c2ab82088473 0x64c0c78220848f)))) (q (q (q (w 0x11820c7c1bd037e 0x10842128801110e 0x118421288868327 0x15044b641bd88be) (w 0x1bdc3a387bf176e 0x166c5b741bf8d82 0x7da110c5410e8e 0x6fc36e425380ea)) (q (w 0x9f60a48656837f 0x70410482050415 0x87c40d8b9b0e9e 0x1b045cd82848413) (w 0x82c50e874e8417 0x1d34360858f0412 0x1efc3a3859b0413 0x1b7401b86a30472))) (q (q (w 0x166c3df86c1178e 0x11ac142420b8e8e 0x15743a787530a2f 0x6fc3a6820b0ac2) (w 0x6fe37b82390dba 0x119423589ad0e9d 0x2ee42628429120e 0x2f1c3a685291542)) (q (w 0x1d1c2cd87bf0442 0x2edc14e8635052e 0x1b0436e86f7037e 0x6fe11c80370d46) (w 0xb9417488bf0a6d 0x1cc03885a08417 0x88605a823680e3 0x1d3a2cecb650cad))))) (q (q (q (q (w 0xa0e14181c109c2 0x2e9c3fe84890411 0xfe42a7849b02c6 0x290c2f58ba10a52) (w 0x109c31a44898cae 0x168614b829d1772 0x1c3c244818f0501 0x2e74360867d0e92)) (q (w 0x206c23285a10cae 0x1504104418f843e 0x1684360818f0b1a 0x2f3c2528988831f) (w 0x1d2c1fc82710a9e 0x4b2104c5290e22 0x8243088b650282 0x63c2c385990ea2))) (q (q (w 0x168413f8657173a 0x63e32b86f7173a 0x163a104cbcb0b1d 0x18d41048b6513a6) (w 0x89432b812b053a 0x2e74141412b8d82 0x195c09585990ea2 0x1d4c5c586c1044a)) (q (w 0x1a8c36086dd031e 0x1bdc0df8239006e 0x270201bc6dd176e 0x20142ab840f0202) (w 0xb6a095c5570202 0x15b42b7888d065a 0x1894202844f08a2 0x1c3c3a2840f0202)))) (q (q (q (w 0xa7c2ab859b0f7e 0x52428686dd0eaa 0x9b433f418f8e8e 0x63c32b41bf84d2) (w 0x8261bc87e2831f 0x1a8a11cc8290ea1 0x17404b428381a6 0xcb6486874c85b7)) (q (w 0x163a1bcc59b1219 0x13c41964489906e 0x1d4c3a3859b0f7e 0x138c1bc874c865b) (w 0x1d4c3a387bf0ea2 0x1b7419686a301a6 0x9f437b818f0eaa 0x15ea0c7c7470dee))) (q (q (w 0x1d4a196c24d0492 0x82c4834379921a 0x11cc1bc85290417 0x15b6388874b0e9a) (w 0x1a8c2c6c7b30ea1 0x168e2cd84ed09c2 0x2ed211cc4e30471 0x25b2308c03704da)) (q (w 0x168c36e874f0ac2 0x19f63a386f70f7e 0x1943a4c40b1435 0x1c44308867d106e) (w 0x13c427987310e9a 0x139c3a88747031e 0x1b742cd837880cb 0x1d245dc43798e9a)))))) (q (q (q (q (q (w 0x1d44398806506f2 0x1d1c27384f109e6 0x19637b818f0f7e 0x11cc2448297146d) (w 0x7042b0859b0e9a 0x1d3c36e80650d46 0x1efc3a3818f0b46 0x166c14b82390dee)) (q (w 0x1bdc3a380650d46 0x14a41dc81be8473 0xdc3a6856d0912 0xde63a786dd0ac2) (w 0x8e41bc84e30b19 0x1efc2d180650d46 0x63c37b87470b36 0x19637b874704fa))) (q (q (w 0x1cc40c7c0750f75 0x6fe26a81be8473 0x9f62708a9b1275 0x14a4388874b0415) (w 0x195c0808b4e8417 0x1384351874f0382 0x2ac21bcc29f09ce 0x26fc0de888711ae)) (q (w 0x12d410685eb02c2 0x1d3c26388b90c6a 0x1c443a584f309da 0x16361bc87510b2a) (w 0xa0a2d1c88708b9 0x1d141bc87510b1a 0x1bdc36e875500ca 0x1d342cc84888507)))) (q (q (q (w 0x13c427687510416 0x158c105c4e70b9e 0x214c3a943798e8a 0x1d3c13e831f0382) (w 0x13840df87310e9a 0x19401b84e509c6 0x1b743a285630506 0x9f62cc82c4837f)) (q (w 0x1d3413e85a10911 0x9f62cc856309d2 0x12263a885990ad9 0x13bc398823f0cad) (w 0x9f43a781c10912 0xde435181bf0ea2 0xa0c03286f70dba 0x139411c40658e8a))) (q (q (w 0x1a8c10287510cae 0x1d142b180650416 0x19614186f70dba 0x192068c16301a1) (w 0x2ebc32b40658fd2 0x108444f81bc837f 0x6fe0df86f68417 0x15543ae406580ca)) (q (w 0x15443b042398aa6 0x9f603589bc847f 0x2822141c1c51629 0x77415f4379839e) (w 0x7ca244c28f052a 0x1ac2f6456d8406 0x16862638ae28b1b 0x17ae22783b30259))))) (q (q (q (q (w 0x18ca11fc555047d 0x138c3c346118556 0x146c42c467d8f22 0x150c4cb46dd8a32) (w 0x1d8a3cec21f0e93 0x1be23f1c7930ab6 0x16344de47fd8aaa 0x26f403585d68b1b)) (q (w 0x17da2c6c58d12ba 0x201654585e906b6 0x3f211fc23f0fc5 0x154c36947e380e6) (w 0x150c29f86ca90a7 0x2236576864a90cb 0xebc5b280cf0bfd 0x62c0068b3e9123))) (q (q (w 0x1ae413e85e29173 0x44006810684fb 0x156c2af878a9217 0xacc1578b5e9277) (w 0x17ae2f5858e92db 0x1da24cbc82f0ef5 0x15643a049c18abe 0x1dec53749d38e7a)) (q (w 0x250e10289429413 0x28de399855f0e79 0x872521c40b130d 0x1bc2f14a6f8406) (w 0x10bc4034a8b8dea 0x2b1e4ed86609537 0x296a571c40f15e5 0x1d44d54aeb840a)))) (q (q (q (w 0x2bce4d5862c95db 0x1e42528ca510ccd 0x41a57bc6410556 0x3e43af4b3f808e) (w 0x276c31f4b6f8c82 0xa444c681069717 0x1d1c2cd86f69737 0x4042b185ea8e8f)) (q (w 0x2c1e15c8b068bd7 0x1eea5cec5570ec5 0x12d43a14ba180d6 0x28a62698a289747) (w 0x1cd45d2c18f0ead 0x1eec37c4baf8dc2 0x2ed636a864f14b6 0x2ede3a280d50d85))) (q (q (w 0xb6a200c40111a9 0x100422742db842a 0x235620886428803 0x24ec3ae85590ec1) (w 0x2eee02e81229277 0x2bda588c0031621 0x2cda57bc2c30f66 0xb6a5dec00d162a)) (q (w 0xa5c0f642db86e6 0x2f1e08086b6977f 0x2b125e4c05f023d 0x2db25e5c343014a) (w 0x158c5ce4bcf8406 0xee01d8320973b 0x27aa190c1951709 0xae45504b858566))))))) (q (q (q (q (q (q (w 0x1540494bd189a2 0x2f562b1875697a7 0x2b7a5e5cbcb0245 0x157c3c64adf8a82) (w 0x1e2211cc2390ec6 0x1aac36148d191a2 0x3c00985ba8d57 0x1e442aa875e97af)) (q (w 0xac41568a7097b3 0x1cf4263873e97b7 0x2036406875497bb 0x21943a685410d81) (w 0x2f7e2088a1a90cb 0x172a5f0c55f0cc1 0x2f8e00680070022 0x2f9615c82b714e5))) (q (q (w 0x20dc3a6853b0f09 0x1c00885c697cf 0x54c3194be9801a 0x2fb62b1865897d7) (w 0x147428f80b509b9 0x1f6e3ed862c97df 0xa3a5f8c55f0df1 0x2fce2918bb30166)) (q (w 0x21a3fec7fd0e11 0x156c37c4bf58566 0x2fe609e862c97ef 0x23ca4b8c1c112e1) (w 0x76c45c4bfb8822 0x199429e864a97fb 0x14f429c86ca97ff 0x30045ad86d09803)))) (q (q (q (w 0x300e5fd862896b7 0x2eca602c31f1305 0x17a2603c0870022 0x19325ccc6551732) (w 0x1d6a604c6610ac2 0x198a605c7810abe 0x26ac3194b319662 0x21c5d94c0d8caa)) (q (w 0x93e127851e981f 0xd0a2abc5570dd1 0x1bba046c08f011a 0x1e22047c5610aa6) (w 0x163a608c6eb0382 0x154c3334c138472 0xd6c43c4c158cc2 0x1b6c03a864c982f))) (q (q (w 0x306e29c87809833 0x1faa60ec9ab0dbd 0x2e762c787eb973a 0x18aa56fcadf0c95) (w 0x2fb43264c1d983a 0x307e2aa85ec97db 0x17ea610c5550eb5 0x2d8441e4c1f983e)) (q (w 0x1964330864d0c46 0x1322612c6671847 0x2f8432c4c27826a 0x12a625486d297c3) (w 0x30a630e81590e09 0x30ae2ad85630dd9 0x30b60a481430c11 0x30ac36f855d0ec1))))) (q (q (q (q (w 0x5240ac85fe9857 0x18142a08618985f 0x184c2ad861e9863 0x1b0c2b186b69867) (w 0x163c1eb8400986b 0x2c4c6074401819a 0x4453a4c0f8022 0x2fa63bc8be894eb)) (q (w 0x263a61bc075088d 0x1d6453a498f8abe 0x1be43dd86d494eb 0x17f40ab85d69873) (w 0x10743a1415182a2 0x286c3af441d8c66 0x191457687429877 0x51c0ab85fe95db))) (q (q (w 0x17640a185d482af 0x14fc3ad415782ae 0x14fc3c34c3d8e8a 0x1bc2f64c3f8eaa) (w 0x1d7c2f688a70e66 0x31065ee8742914f 0x310e3a18bdd0add 0x1bd2622ca1b0e09)) (q (w 0xeac0604c47831e 0x155a060c11d0246 0x13243994557811e 0x21c40d4c498db6) (w 0x312652a8c489897 0x1e32626c143186d 0xf42047c08f0aae 0x103c50d4497892e)))) (q (q (q (w 0x313e19880528aaf 0x314637781010ec5 0xcc4768317079d 0x17b408085e098a7) (w 0x3156098812d00d6 0xd763a0835d0bf1 0x2e6636d8b990e65 0x315e37781c10f19)) (q (w 0x266c511802713e9 0x1e0a4cdc3cd079e 0x31663c789f58a72 0x316e39d85390e81) (w 0x226a62ec2fb079d 0x2c5a62fc087000e 0x62e006818b000e 0x1f02467c8cf0dd5))) (q (q (w 0x20d258bc06b040e 0x18ec5f14c61804e 0x318e29d865697c7 0x1d42632c59f0ebd) (w 0x18d2633c7830a7e 0x2e5a31ac63d0a7e 0x2e5e26d84ab0672 0x17e2634c3871041)) (q (w 0xcc457d4b5796ae 0x2060dc808095f7 0x22420dcc1ef0f29 0xad45f2479584a2) (w 0x11162228b949123 0x23d24eec44113b9 0x2b418c4b958abe 0xd0616e83408633)))))) (q (q (q (q (q (w 0x26c250ec5611439 0xb9c51c49b1883e 0x2eae0ae8baa9473 0x2e22520c1451481) (w 0x157c4b84b89828a 0x121e29f848692e3 0x4aa5f2c44914a9 0x11ac28e412b886e)) (q (w 0xd061738340886f 0x26c2220c441131d 0xc3c51c498f8a5e 0x250e2cc89429363) (w 0x4aa09ec13d1355 0x78445c412b8b26 0x28e60ed81d48b27 0x1992635c2d70a39))) (q (q (w 0xca2636c6570a76 0x1912194c46f09d6 0x4dc3224c6f81f6 0x4dc3204c718cce) (w 0xfc45064c738cc6 0xd7c22243f188ba 0x1bbc2cf86e8941b 0x31de27681a698eb)) (q (w 0x187433189a50c81 0x31e627881a6934b 0x1baa63dc06d088d 0x18724d2c751134a) (w 0xbc44ea4c7398e6 0x9fc4e1882098fb 0x7d42428a529387 0x220c1114c7f8b1e)))) (q (q (q (w 0x88e1bb88171562 0x2f924ffc9ff05dd 0x2d1432c4c81818a 0x3ec2204c8396c2) (w 0x197c47d863c990b 0x2e965d2865a990f 0x30b66168c2f0c9d 0x2bae0f88aeb03ed)) (q (w 0x178a644c87b1145 0x38444d4c8b86ca 0x2d45114c8d845e 0x5243314c8f84ca) (w 0x21ee43d8a3a9923 0x2ef2649c4731765 0x1c0a64ac2910566 0x7245de4bf197e2))) (q (q (w 0x8bc0b94bbd992a 0x1cca64ac291051e 0x1a0264bc7410ab6 0x1be264cc6710ac6) (w 0x2fe43274c9b8ac6 0x3276276893a97f3 0x28ea64fc38d0a41 0x326c36a4a3b81c2)) (q (w 0x54c0a486229937 0x5242d74bf997f2 0x1bd40a486549943 0x1c040a4865e9947) (w 0x325615a8c94994b 0x1c0c37c89930de9 0x328665086749327 0x2fb65f681491935))))) (q (q (q (q (w 0x7d2653c02f0125 0xe7c5804ca9890a 0xe7e4e7839905ca 0x208a4e7c4e11275) (w 0x2a0c37a4b0189c2 0x2c0e0588b029507 0x32ae0ad81590ba9 0x1be43818a7d0de9)) (q (w 0x52437f4a7d8e0e 0x11dc2ec4cad8cba 0x11243994caf8cc6 0xbf4224cb630cb2) (w 0x1fa407183e5079e 0x209c51642fd8f7e 0x1d8c2218666945b 0x1974221875896c7))) (q (q (w 0x279c1cc88849963 0x133c4c44cb3800a 0x13bc224498985c6 0x16bc2218680996b) (w 0x32e6136800c996f 0x45c0b0821b03da 0x14402284ab086a 0x9b43de497d92fa)) (q (w 0x59421281170956 0x11844be835300f2 0x200440d894b04d2 0x264423f8955078e) (w 0x37c3df851f0a46 0x38465b800f0892 0x1ef623982fd0fd2 0x25563af84430cc5)))) (q (q (q (w 0x1a9436f8b170bd9 0x1ef24bec4430eba 0x112427584f304c2 0x2c5e2978c9e8f7b) (w 0x308c2218a2d0dbd 0x2522516c20516c6 0xf941ce4c238a56 0x2cc43e04c9f8f7e)) (q (w 0x25544be86610c9a 0x1a403c8c89125a 0xc8c1e0835309e6 0x21dc40b838d05de) (w 0x327c65b8cb10f7e 0x25f617e87e90f7a 0x2cc63df87fb08b5 0x13cc6448a2d1259))) (q (q (w 0x233409a887505fa 0x25541c682ef114a 0x21dc658897d1662 0x1fa43de88170f7e) (w 0x21d447287be90eb 0x21d63f487bd09d6 0xd9c400838d10e5 0x1ef440b8cb110ea)) (q (w 0x148a3dec7bf0fd2 0x11ca43ac2330726 0x1ef4224492d89d6 0x4c54c88728f7b) (w 0xd9c4a5487390ee 0x38443b87fb10e6 0x11246588cb70026 0x25f63f482fd0f7e)))))))))) (q (q (q (q (q (w 0x110e3ae84430cc1 0x21cc17483e50301 0x32c465b80e110ee 0xbf43df897d0892) (w 0x2e3217ec7e90f7a 0xf8c34c487387ca 0x12444008b3092fb 0xd444a54a2d8f7e)) (q (w 0x28b40c083a90746 0xbf400783e51292 0x1fa4224897d1962 0xf2217ec7bd0f7e) (w 0x32da169c2d705a6 0xbf21a8c00f0026 0x1124277844909ca 0x1ef61c6898a85fb))) (q (q (w 0x26c465a89031129 0x1fa41f282d31002 0x21b422487bf1962 0x1fa43df83e51296) (w 0x241a84a998892 0x1fa44a587be86a3 0x220c65a8a2c9663 0x2cc41b7836b06ce)) (q (w 0x2a6465884490fd2 0x1672516c3510f7e 0x263c400459d8f2a 0x262c611479586ce) (w 0xd9c4008883071a 0x1efc598836f06d6 0x1fa41a88cb10892 0xf941694a2d945a)))) (q (q (q (w 0x2cc617a87fa9533 0x24fa58fcb1f1129 0x255444a8c9f898e 0x161c22184e509de) (w 0xf94224840b0b16 0xd443fd8b630fd2 0x13ac3df8a2d1962 0x13ac19544438892)) (q (w 0x394001801f06a6 0x1a642ee887701e2 0x118422182e305ea 0x1efc1f2844905fa) (w 0x262c44a42fd8fd2 0xdac40083a10752 0xd441f282fd06de 0x28b43f484491962))) (q (q (w 0x2bd43bc42fd8f7e 0xf2e17c83ca86a3 0x110e46488930a3d 0x11260c4818304e9) (w 0x1ba43758b290ddd 0xe344c045878c56 0x2ee22c5c3e51346 0x16023dfc529142e)) (q (w 0x3fc22e47e99242 0x1fde44187f69127 0xe841d4898b1291 0xf224aac3e5171a) (w 0x1c9c17749a3860e 0x4c4e64a2d8ef2 0x5ca5b1c2d905ae 0xa5c1604cb183a6))))) (q (q (q (w 0x216628c88588583 0x18aa65aca130ff5 0x163a65bc6070296 0x11043b14cbb85fa) (w 0x1d8a65ec78d0e86 0xcc416a4c6f98de 0x3196632875c85ab 0x32fe17e8cbd080a)) (q (w 0x3306010801f079d 0x1c2265ecc6f1979 0x18b437c8703060a 0x293c41243058e0a) (w 0x1d0c5a987629987 0x1102662c6670f1a 0x19543308cc796c2 0x4ec2eb4cc98cb2))) (q (q (w 0x2d4c3ba4ccb828a 0x227c3ac87390cba 0x333e23b864e999b 0x2b1e32c8ac70ca9) (w 0xe1c668c2fd1289 0x1ae42a0870099a7 0x335e17e897899ab 0x336636188ff0eb5)) (q (w 0x196a66dc54113b5 0x33763b48b4d0c4a 0x2d9e30a8b670cb5 0x328c39a415782ae) (w 0x1da40a487029947 0x33860a486f899bf 0x338e37a829f1885 0xce58fde))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,515043509127709532471063355532),(17,7969961822627082592394),(21,65289410570967669760229511),(24,896308694488260742),(27,117660227911766),(29,12175328513094859710491),(50,14362820694),(51,435806883542358030672054009992),(56,122406174417886809864421391),(62,932325396946477086),(63,932341339932188702),(64,128103306305670),(66,113261375783055),(67,1026919683100868776),(70,71334740848004539675189385),(71,138554170097787),(82,8117414157133615882380),(83,8892357587952868016288),(85,842270998262898835),(93,64383048328715367900954771),(96,465519862336850895076083253388),(104,8412728728487013326993),(105,4612194960923368480800),(126,122407096840658888262115334),(127,8412728729037172129949),(132,12483526811),(133,5235015726),(149,73446855664506345412321311),(158,436899193714614286),(168,702645114417979425),(171,123155504037921),(183,194621209362531),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(192,623994928667391452267931140296),(197,1026919682631073959),(199,3357663238224448061471),(200,2089335797133173826439968242941962),(201,68917073748276362379264157),(203,9335151502765642449052),(204,10847144912192706764806),(210,70126220951342823417364654),(211,11677712430),(212,1035927981128999046),(216,594274089419844137426158207116),(220,131951059410991),(222,8412728721889943617693),(223,14362001441),(234,1053937981860438154),(235,1053944579064422538),(236,7383104141735320859482716518301739),(260,8892357580805304238225),(261,72846193360510444545245341),(269,131953275027600),(270,355810761995796497),(272,950361788171845811),(273,68917073721255861844885649),(276,1139544311555612853),(283,837769598330101906),(284,16913350779),(285,76473487157030168680571050),(286,1089973376486105234),(287,16913416315),(288,174245343525690887222909672204452575641666),(291,309520977762821076142776508458),(295,1094498966950027442),(297,355810211904405535),(316,36876222476891957244682267),(318,55011437846607210907697183),(321,68915671624574580175495336),(322,1139544312159944886),(325,6936818042713054355603),(352,103912439291952),(361,14497276099),(362,128657693196491),(365,72845418363038630533013646),(382,95),(384,1035941177416278150),(385,1035945575462789254),(386,9298240005713512890427),(388,8412710711340798935190),(396,103366643605651),(400,3800385093794521276447),(403,1080992019110232232),(404,8929287110393790283914),(405,128656552321162),(406,16980476085),(416,1085491218744606873),(424,1080989809012760608),(430,8929151952371149709393),(442,139104395558942),(444,846779546028187787),(453,12470512451469814947858),(458,133055269994707),(459,117661972979858),(460,133055135768722),(461,68917073725761113021481105),(462,1094493471136735379),(463,73148498557346151113310342),(476,1139544862318100653),(478,4353868498392762753046),(485,7969961829224621981831),(494,569520428081687583222958457026),(504,72846193360509894789431449),(505,1026940025743884441),(512,2596440612436604687426136234516505),(515,3468402267055859392538),(524,123315045737123898500644930),(526,9298086840441269624910),(536,138553499295900),(537,4169401061505165950993),(539,1099011915513651410),(540,76473450448213247966978242),(541,549504033309335631),(542,3579078210303484485654),(543,4501419935184466886730),(544,481935743771074586),(545,9003105606939023163544),(546,463918595744325646),(547,391830761847857166),(548,15369420952),(564,118211795427475),(566,8412728726838752960706),(567,1090000867967975594),(568,16242262243),(569,15705358563),(570,972895730904776839),(571,4612194960923368357905),(579,468430992672743503),(580,9298001285247925452954),(581,4353895526037841174575),(584,1139542662556877013),(585,1040456322989613266),(587,1040449725516800150),(596,138550679920694),(597,1135039063399416012),(602,562985691509030944),(612,409860003831472150),(614,1094498417932353582),(619,1085495067303846033),(621,1135039063399415980),(622,102266796662930),(623,1080994218401956012),(636,4243165518152532975645),(642,1085486271748006097),(649,36876591452328370083913778),(651,1139544312159985846),(659,1026942225236975816),(667,626470204061682465020520759490),(674,15053079155181659799606),(683,4612194978517702271008),(694,292759817121046542),(707,623994323982922518094483562554),(709,601711705175329819209747726530),(710,47153420019107173469782047),(713,1067478468093370536),(718,963870386016411671),(719,563012083009683516),(720,4612194984014522097681),(721,8412728728487684751520),(722,123617277192009961460531234),(723,14462783344822954147894),(724,3219811),(725,133606032556210),(726,3350823),(727,80273610948638),(728,14647165200672710262850),(729,517963990832963606),(730,15052993570294320398402),(733,1035908187906162790),(734,3285347),(735,3285357),(738,1089951383434608754),(739,1080944184179867760),(740,134155922505929),(741,702641815480746012),(742,1053941280395296874),(743,1859759),(744,15369625702),(745,9298239912798337851440),(749,391843406298734618),(750,8966090515553747280019),(757,2596388618048186549767325564010527),(768,684627416971264024),(776,7600761188634916823101),(786,414381198463688735),(787,73449401725068866288173190),(794,1035945572509343772),(803,563003285842886688),(804,58829174300702),(820,4243161012903637934105),(822,819735405792378934),(824,837749804301860922),(826,80273610948672),(827,9335079445721091948704),(829,927821796849270862),(830,138546787516518),(831,963869287847886934),(832,80273610948698),(833,1008886590141939808),(835,563014831117656095),(836,3357663223379967320081),(838,1013428677374484683),(840,3948067152569081397327),(842,1135006073687965820),(844,1089989871509561545),(851,1139541013423694040),(852,1139544311555866836),(853,128655075270710),(854,94011465785358),(855,1013428126947156118),(856,4612122919274195460125),(858,819713961355730998),(878,1094503916228755635),(909,409875396927135769),(931,123159664664662),(932,47832447205407),(970,5132051341127148592120926228308162),(971,35893516906349038996672578884435828810),(972,1026942225639678146),(973,576496489585704977),(974,98412129607711),(975,31074314987332292016910283405794173010),(976,576522879072731153),(977,8264979067335235330075),(978,8412692696941886718105),(979,977334450822586399),(980,1035930175721955355),(981,576525629798441019),(982,1080943081916342302),(983,8412670175645416308881),(984,4787213233618450788608549353701516),(985,576522879072854048),(986,1080949679992873053),(987,8412683683694915035271),(988,12483256427),(989,409860003831472142),(990,8966158070098450620623),(991,9335146996967260209304),(992,481917598943272974),(993,6862670706971515273230),(994,123154966519841),(995,8965991420966902775942),(996,576525630670880859),(997,508942495175229478),(998,118211527385238),(999,3468235601431167705102),(1000,134156593594577),(1001,139104596893867),(1002,576529476142719008),(1003,563003284097818655),(1004,139104530088114),(1005,851248503589388316),(1006,1085491219751624864),(1007,963850593868234838),(1008,1085491219751575712),(1009,1002758937318736161087940681743),(1010,15033442334),(1011,123155503915032),(1012,76473561187221736533926076),(1013,16912957563),(1014,123157785616442),(1015,16913268865),(1016,15033442394),(1017,707150362641645626),(1018,1134987379708313724),(1019,626466576952123673864243265696),(1020,76472970819346635487969433),(1021,9335079445721964413122),(1022,16912441408),(1023,139103590367388),(1024,8412728724089973891266),(1025,1013426478417297472),(1026,1080977169931051089),(1027,16980418780),(1028,117659958960192),(1029,117659958960158),(1030,1135024766056366199),(1031,1040432131183337622),(1032,16980418748),(1033,16309330098),(1034,6752183951195412414550),(1035,14430003350),(1036,133055269232704),(1037,139104530219186),(1038,8302030243594234626078),(1039,139104530268376),(1040,3468402267056396263453),(1041,15704998011),(1042,13825851438),(1043,1134992872366907451),(1044,4722875425365692899360),(1045,1089999759597133854),(1046,1008892084880662555),(1047,16309330130),(1048,972895731307430035),(1049,4612167956919938048026),(1050,1035923583082487942),(1051,133055269232743),(1052,138553498763357),(1053,68723839074333),(1054,4612167936026263920666),(1055,517946946456313882),(1056,6494024117452704669832),(1057,4612235519711515525162),(1058,1035927975893524519),(1059,38690238463189494776291420),(1060,7969930299079226892424),(1061,12550840474),(1062,481917598876090382),(1063,88519276503100),(1064,103912439291936),(1065,1135007169910759478),(1066,531481384569921558),(1067,8154037410059590205548),(1068,8966176089994249552051),(1069,576496490391011357),(1070,4722875449006535221295),(1071,517970585956311087),(1072,1139544862318485724),(1073,463901001410535438),(1074,126458199982199),(1075,8264789916147932979215),(1076,139104060407989),(1077,98414209982502),(1078,1085491220020134095),(1079,1080959577744744497),(1080,131953275027628),(1081,15369773271),(1082,1094498968694874259),(1083,1013428127551529110),(1084,563012083009585200),(1085,69520134534379144305860742),(1086,702630265642000443),(1087,9335065932719629418634),(1088,972895728220422279),(1089,8412728726839155589314),(1090,968389382498336903),(1091,1026944424662892738),(1092,1094478076094898330),(1093,837728358858350635),(1094,927841582420713487),(1095,4501487493026295537711),(1096,1139514620849135674),(1097,68917073725754515951714461),(1098,9003092098339969892552),(1099,1067477914444718154),(1100,563012083009781840),(1101,8486326530506415587462),(1102,1080983222009995329),(1103,8892357587952331268290),(1104,1135040162575352020),(1105,1094477526070509718),(1106,123709555318944),(1107,8855364976074700480550),(1108,1094477526070542490),(1109,9039481125597648486460),(1110,70125667107617814627450940),(1111,123709823721632),(1112,139104060383445),(1113,37782879889577884168896591),(1114,68727396376667),(1115,783705505234690097),(1116,1026919682631098536),(1117,134154915750057),(1118,76473561164692741804105885),(1119,133605831188693),(1120,67624327675936),(1121,4538335941879778246681),(1122,134154848641193),(1123,102266595106962),(1124,16376332457),(1125,6715398548333900587023),(1126,68917073725758914401157277),(1127,131953878589552),(1128,131957099815024),(1129,8154384215269987958920),(1130,8928926755895965884507),(1131,8855450584058294812829),(1132,391830761847865369),(1133,1094498968359362743),(1134,1080983222009856096),(1135,3579091739248066830368),(1136,4722803380417381130272),(1137,562999986703556637),(1138,123709488251030),(1139,355801964828901393),(1140,549504033309311041),(1141,563012083009732682),(1142,13355909257),(1143,3357699267020460384281),(1144,8412728726838417309849),(1145,3948017612972643049501),(1146,4501487493027436552234),(1147,134702725243050),(1148,4722929486155488100384),(1149,3468253615829677219862),(1150,436866758121570326),(1151,576527829425700919),(1152,1099011914909311159),(1153,9039877491848988205263),(1154,3579091732100301447185),(1155,1099011914909532372),(1156,3468343687822224572433),(1157,8412526040113757782171),(1158,576523981135003707),(1159,61057026490673648194666635),(1160,8966176068551893532811),(1161,4501442453732627988506),(1162,819754099772031030),(1163,38690238463189494440665179),(1164,133597307232307),(1165,576529479699775547),(1166,391848903789723673),(1167,53330676514841),(1168,1099010816136118481),(1169,599232500218713724553526886600),(1170,53199119357155448965939336),(1171,3468280636877081550862),(1172,576529479699775579),(1173,1022381993579307078),(1174,15436898511),(1175,1008927826257715356),(1176,118761685926023),(1177,38689205319407381657427993),(1178,3468402267055859392541),(1179,8006323828837021392928),(1180,133605831155925),(1181,16242262139),(1182,69521204589670402503540930),(1183,9039481125597648617564),(1184,133605830877365),(1185,4169450602749730758703),(1186,36875705900513246224801823),(1187,133605831155890),(1188,73753330469601033963888840),(1189,123709823836368),(1190,4611978784841914384401),(1191,56221765636780341953028118),(1192,76473524271217789732749499),(1193,119311374639250),(1194,72543851207124649225347272),(1195,1139544860908757149),(1196,4612235510914348630090),(1197,130307229155533),(1198,3357699264821437128733),(1199,1013430876330262673),(1200,134156593717464),(1201,1094478076094660755),(1202,5719040153687721467986),(1203,4722929486155488100432),(1204,133604757168309),(1205,139104530301148),(1206,9335061411529963667552),(1207,70427603630808318149271692),(1208,3948013091778883608607),(1209,576527828821663799),(1210,3468235600881277681689),(1211,133605830910133),(1212,36876185524866912287866959),(1213,1026940026213728402),(1214,1089994819311886537),(1215,576496490458095641),(1216,69521536631063729275470018),(1217,508950193568473105),(1218,563017031550222401),(1219,8006463442074871758880),(1220,76473561160204537420161218),(1221,1040450275608510671),(1222,103366643761299),(1223,76473524289237686672859340),(1224,133605831123122),(1225,70729761055505012144734234),(1226,1103514415696314544),(1227,15369650290),(1228,1053937981860438171),(1229,599232500218713710257996415126),(1230,8633918497494601515146),(1231,1053958323832209555),(1232,4612194984015730270287),(1233,972895731106586825),(1234,594275903251223355144650080288),(1235,4243215057748501389391),(1236,1139544862049927341),(1237,409845160357371918),(1238,486447590205251631),(1239,9335151511563212128460),(1240,138554707157193),(1241,4612167953620597465117),(1242,3579091739248066830365),(1243,4722929468560415916061),(1244,7933036814230610911367),(1245,9298249011818089128152),(1246,391843406298734606),(1247,123708816728209),(1248,1053965466362183771),(1249,40546382799059404216483635499561623578),(1250,1135011021960126620),(1251,1040449725516931207),(1252,1094507216106168533),(1253,355801414938869777),(1254,8966135548799832473746),(1255,16242319483),(1256,1139544860908806301),(1257,1089999766509543502),(1258,118761685827607),(1259,9039454100151123853394),(1260,576523981403439191),(1261,576525630670856271),(1262,481935193277063238),(1263,576527830432210975),(1264,133055337062601),(1265,4243174525901812154442),(1266,118211594018951),(1267,968391031765778567),(1268,63775338472162517446254671),(1269,8966176069101918019757),(1270,9335079443521531822237),(1271,7785075489943191248970),(1272,1089989871509602502),(1273,7785075489943191248922),(1274,1080990362393010288),(1275,1139544311555875029),(1276,972895730301067417),(1277,1139544311555596466),(1278,62871706699349633019265160),(1279,571997214891525551191091675330),(1280,508960090113040416),(1281,3579091739248066830361),(1282,1040450275608019079),(1283,914333540640178315),(1284,1089970077414260850),(1285,1058449279075721355),(1286,4169428079254035374094),(1287,8892393620597372199057),(1288,128107534688406),(1289,133055337078985),(1290,1089998117913944265),(1291,1098997069019267224),(1292,134706416558269),(1293,508960090381475872),(1294,481918149437308975),(1295,972895730502123655),(1296,1139544862318362829),(1297,8929061901822569136274),(1298,1026940026482163906),(1299,1040450275608289415),(1300,9335137996915099771085),(1301,1135040163179331785),(1302,1080980472493310064),(1303,70126220951342823417389230),(1304,1139539913106481325),(1305,139102986395829),(1306,8486511180284925698087),(1307,128656685883470),(1308,1053939631262097546),(1309,968376736504135827),(1310,564568668145920500156685615261),(1311,1139539913106366621),(1312,4722659249833927499793),(1313,8154438232074015719456),(1314,1035947225669755014),(1315,1139544311555645623),(1316,563014832191422523),(1317,1139531665762648237),(1318,79170139185167),(1319,113259361722383),(1320,138544975421470),(1321,4722875446807444709393),(1322,3468343696068628963350),(1323,28412671594231251891118105),(1324,554652149332885424436536533024),(1325,113253993013263),(1326,508942496047685664),(1327,508942495175196686),(1328,1099011914909556950),(1329,15033565217),(1330,927827290380263451),(1331,83569394008097),(1332,117659958960218),(1333,76170628643448889009602715),(1334,1135039056150757441),(1335,355820107844632593),(1336,98967590600734),(1337,837768498281513018),(1338,98967590600794),(1339,98967590600768),(1340,6899893027719043416128),(1341,58829174300736),(1342,73148646090720161500233770),(1343,38689205319407381053177873),(1344,117655462371392),(1345,1035945575864393792),(1346,12550840490),(1347,121510397894802),(1348,9003105604190109843602),(1349,927820692370874383),(1350,1022384192871030826),(1351,1099011912761753775),(1352,1094498968695095446),(1353,968389380350853254),(1354,73450730012249808406995078),(1355,968374537145409671),(1356,15101255875),(1357,9335083948771232022684),(1358,1974499),(1359,9298172441827256565916),(1360,139104530301116),(1361,846779546162536602),(1362,9335151511563211866284),(1363,138553297805468),(1364,1099011912359174291),(1365,1053911039865626654),(1366,7969961829223346929810),(1367,6494042137350181625991),(1368,8412728724089973784721),(1369,76473265980763713637466300),(1370,117658012803102),(1371,16912441374),(1372,1013431425616011294),(1373,8597223195221127954626),(1374,65289410570967669760229521),(1375,16241352734),(1376,1085497266528657584),(1377,139104060137653),(1378,111612913737874),(1379,1053955571093258270),(1380,436899747295928345),(1381,76473561092627999262777488),(1382,1085497268139327657),(1383,139103791939765),(1384,72846193360509896266252482),(1385,1080981022584717456),(1386,9298212923638247186507),(1387,70428415467721786926940354),(1388,8929233021562488823895),(1389,941344690761965702),(1390,1085491219280551951),(1391,129204831051806),(1392,4722875449006535221265),(1393,4722929486155488034848),(1394,8855364996965891448886),(1395,508963939007725616),(1396,68917073721255315042222240),(1397,927803648799752230),(1398,623984045235484459333763465247),(1399,436884901942657053),(1400,4612235521359776063548),(1401,5755794013749990645774),(1402,62126769430560),(1403,76171181775508933567701024),(1404,1080994218401956011),(1405,128657693171867),(1406,73146875099735434166681735),(1407,8486470661086043488339),(1408,16174760059),(1409,133605830647955),(1410,8265069165717538734161),(1411,1139543211641249949),(1412,68917073748281861346967709),(1413,4612194984014454849553),(1414,846779546565165223),(1415,56826413428426639160983694),(1416,10470252679),(1417,124806650757288),(1418,8412557571359201657000),(1419,1139544310817661106),(1420,8412526040113757872262),(1421,9298240005716869087344),(1422,914334090999971996),(1423,623994928667391452268266717384),(1424,606664069463339737252917084306),(1425,68917073730263064254103705),(1426,4612194984015663161404),(1427,1012654900665982928595003260938),(1428,4612194984015327404061),(1429,8854874055127276453918),(1430,1094478076094898346),(1431,6457018031068129869854),(1432,626466576952150699860255367362),(1433,15503015966),(1434,15235211436),(1435,1139513522210095258),(1436,810742502202212376),(1437,3357663238223441420305),(1438,846779546028318867),(1439,85772310036623),(1440,927840490828922958),(1441,8486430115490425069607),(1442,85765866643483),(1443,5755807521800093687822),(1444,4243237584543737667631),(1445,216198623187427345),(1446,1008919573410086987),(1447,481918149437243418),(1448,76472970819351583693226144),(1449,3948017612972643278879),(1450,16174006318),(1451,8929151952371149299727),(1452,128655343706227),(1453,133056343490679),(1454,963853886832238615),(1455,1008905284121591904),(1456,85768014356507),(1457,133603750527158),(1458,963870386016215063),(1459,1008889889079164961),(1460,1035926881885814886),(1461,1425454),(1462,3947868970543292342289),(1463,1080949679992332315),(1464,355825057190371342),(1465,4612194984015327404091),(1466,576522879072960559),(1467,1139544311555645621),(1468,94011465785382),(1469,3800421135787424473102),(1470,576496490458112025),(1471,7932973744041330139274),(1472,12147941515),(1473,8265069139324829949967),(1474,9335147005211651268781),(1475,1008859097048809494),(1476,3468280645673778593809),(1477,70727916408132433697431580),(1478,1876184),(1479,1099011913835569335),(1480,972895731106341011),(1481,124806113878154),(1482,481939042305957930),(1483,76171182140358783877128334),(1484,62266542547518851073302560),(1485,846779545692635274),(1486,1135009369269649502),(1487,68723839295520),(1488,3357573159633824243729),(1489,76169927045596515364372512),(1490,8264573734020775796768),(1491,1013428677307007121),(1492,68917073725751215135105169),(1493,8412728714190879137937),(1494,4612194960923368349713),(1495,67707446794699912522235935),(1496,4501492001575336108111),(1497,1094498968627724434),(1498,927843782115057696),(1499,963870381855465495),(1500,139104530170044),(1501,66497856833787026402918545),(1502,76472970648196653763477643),(1503,8707655931444491026493),(1504,62126769438752),(1505,68917073743777711762563266),(1506,76473450488747294417690818),(1507,6863008500583537827867),(1508,66498483964537087903039633),(1509,4787193422950786419182440184782988),(1510,117659489140822),(1511,3947895998188370518033),(1512,1139544312159510685),(1513,62870046285209169762017416),(1514,123153557487675),(1515,126456924520550),(1516,138554572234864),(1517,851283145185796126),(1518,8855491110951476633678),(1519,4169401059855294529565),(1520,15704481822),(1521,810742502202245148),(1522,355810211233259542),(1523,133056343752823),(1524,1080962878159519856),(1525,7600761173241754034209),(1526,102262836568097),(1527,1099011914909302966),(1528,15704481856),(1529,8966135550998989988018),(1530,76472970657206052846985384),(1531,8255332416),(1532,10469777441),(1533,3948040130970779901981),(1534,1026919682966642856),(1535,133053121749022),(1536,126456051982451),(1537,450657326354883521571874848799),(1538,4169446095851568226321),(1539,73450656274817509529845928),(1540,128655343706142),(1541,128658296496230),(1542,7600761169943218880526),(1543,8966144558197707735208),(1544,8855491099955487432747),(1545,1135035757548716126),(1546,138554169581598),(1547,4612194984015663063088),(1548,927843781712404495),(1549,1053968764628787306),(1550,6862891388849807941646),(1551,138548129783824),(1552,126452226809958),(1553,601711403128400909682379235528),(1554,9298212957727469461534),(1555,725129571745390614),(1556,1080947480969617441),(1557,16241868923),(1558,10201341985),(1559,83569393803297),(1560,1035927980054863896),(1561,133051108515864),(1562,102266796204086),(1563,3210089279036695240729),(1564,837704717210738702),(1565,8854874055128015036448),(1566,126458199466074),(1567,1135033564296872055),(1568,9298240005716868702286),(1569,5111761502068839011908662646652988),(1570,8854874055127276716064),(1571,62263037305837632534872095),(1572,62266542322313028094386198),(1573,76473524235190090077667496),(1574,3579060206901097914393),(1575,66800715464475091397607563),(1576,1135009369000501275),(1577,7932856640005456601222),(1578,56220363697737690618519574),(1579,9298212957725321977899),(1580,1090003066655006832),(1581,1089997567486255182),(1582,1040450275608486038),(1583,569521333595312034896233693334),(1584,1035937327380496551),(1585,117655731068958),(1586,8855491066419040960572),(1587,1080990368768385136),(1588,7784949388054045876253),(1589,134156727894211),(1590,133055269232670),(1591,1134992876326314011),(1592,1134992876326101017),(1593,1080949682677350433),(1594,76170960549679793349034042),(1595,15771353134),(1596,15502917678),(1597,3210089270790290874385),(1598,118761684787223),(1599,21270122666335881656947349976984461326),(1600,680086977596620831),(1601,10469466139),(1602,3948017612972643278877),(1603,69518990471411017923690518),(1604,73450729886136376067539078),(1605,648580475258544192),(1606,69521167570066619963170950),(1607,8929174493463661822102),(1608,1080925489730166817),(1609,8966171588593846730898),(1610,626456299680560257235109888134),(1611,133054732394574),(1612,837749804301860987),(1613,12483256384),(1614,16241778811),(1615,74051429380895937810751580),(1616,657601420891791393),(1617,123159127375905),(1618,126450683093025),(1619,62871558931738411075223692),(1620,4390798024131817627662),(1621,684626314707607585),(1622,15368724513),(1623,72540862402156670342135838),(1624,8670843515787013144710),(1625,1089989321216409735),(1626,626470808303217833202205466818),(1627,6862891440529069260833),(1628,1026921332435419275),(1629,8590934134),(1630,76170960639775427544186939),(1631,5111761502068838984870571536777242),(1632,118761685377159),(1633,113261375782927),(1634,9298212968720438624315),(1635,5755866086741151178811),(1636,8634004053787389943838),(1637,702640711069343775),(1638,4888640138428337844315669115142203),(1639,4612194957623021518865),(1640,4501419935184131153951),(1641,7785075488843612250143),(1642,126456051982400),(1643,4501487489728901693519),(1644,8486321999415507402842),(1645,4722848424660730241079),(1646,70730425516595134570651707),(1647,1053965465220816927),(1648,53332354015263),(1649,41875550224947929185569291693877477435),(1650,41875550224953372229449633023853707323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a673ccdd0ead 0x338432c4ce996a6 0x33ae66f866099c3 0x1b12676c0f50881) (w 0x1bfc07f4cef91fe 0x4ec31b4cf1860a 0x4dc3274cf38cb2 0x17f267ac62d0c12)) (q (w 0xbf449a4cf78282 0x1d8c637844099f3 0x292617e8a4898df 0x33ee618815919a9) (w 0x319267ec2fd089d 0x1d0a67fc6f9053e 0x33a43af4ce599ca 0xc7c13c844099d3))) (q (q (w 0x34060a48a1a84f3 0x24f2681c1410de5 0xbf44944c6998d2 0x17b40e08a6e9253) (w 0x238a682c75d0df2 0x20f44124d07870e 0x18cc532873d09ce 0x4ec5a34a658e86)) (q (w 0x331c330863f00ea 0x2d1441e4cc785fa 0x138c4f9893c907b 0x2a9c13b87eb16c2) (w 0x18da684c2fd0816 0x342432c875d107a 0x1e3241ec4e7104a 0x102c532883d18de)))) (q (q (q (w 0x22dc25a483d89c2 0x176245bc7430dea 0xc7c2038a6f0202 0x193a203c2fd0382) (w 0x17d2203c4070f76 0x293c2038703129a 0x15b42fd44079a0a 0x22dc203870918ae)) (q (w 0x209409a8161149e 0x102c66684e708c2 0x1322203c42104ee 0x138420348b78196) (w 0xb942164407907a 0x2464201483d85c6 0xc7c0e08a1d096e 0xbf453f491985fa))) (q (q (w 0x18540aa85ee929b 0x336c3c34a659956 0x102c6694a7f8e86 0x192c2a08ac698af) (w 0x24643304c6f8cbe 0x20941c38cd10caa 0x102c27184e7127a 0x101c41e82770fd6)) (q (w 0x1f5c32c4825853e 0x101e20388250eae 0x1bd43278b530e05 0x101e20584070df2) (w 0x101a3ebcce10ead 0x9dc5ce440789c2 0x85453a482585fa 0x27bc1e64919842e))))) (q (q (q (q (w 0x32ae2a086c2973b 0x101c270840b1989 0x27fe41789fe880f 0x31e2459c2fd1165) (w 0x131c13c4c79998e 0x33161be846084f3 0x8da663c4e90e01 0x81c43142378726)) (q (w 0x2e3455d854e840f 0x6f255dc421084a 0x333618887d5026a 0x31e413b87eb19c5) (w 0x102c55384e919e2 0x69263cc2fd080e 0xbdc28a81a589e2 0x2aec07f89ff0942))) (q (q (w 0x31e4669c421084a 0x9e43814c79971a 0x9e614f86f50e0a 0x1982671c59f19d1) (w 0x338c3c487031a02 0x13a413c8ce719ca 0x9dc3f5840b18f2 0x150435f4279880e)) (q (w 0x15043664c798e76 0x2b44634ce38f02 0x153a672c3cd0a46 0x33364558b8d199a) (w 0x2a9c5b089f31301 0xbf413b87eb0816 0x3fc2058ccc99cf 0x309c0de4ccd971a)))) (q (q (q (w 0x2e345088311018a 0x3fc666864f115a 0x9dc3f5840b19ce 0x14a613cb8d04f2) (w 0x12fc0b08085810a 0x6f453581cd00b2 0x3394183867509da 0xe745c683c91262)) (q (w 0x29dc220870313e6 0x3fc35c826904da 0x4042a08421084a 0x1bd432787010c5a) (w 0x2e34613829f054a 0x209413b87eb0816 0x22aa02cc2fd04f2 0x73620582770fd6))) (q (q (w 0x734220cb8d1129 0x101c02c883d04f2 0x1fac62b893c839b 0xa7c327883d04ee) (w 0x16613c8059039a 0x7362c885950e09 0x25ba02cc40700b2 0x147213cc337067e)) (q (w 0x198a25fc54f091e 0x150436748259556 0x15042ef48958f06 0x27ce25f83c892df) (w 0x33fa555c3a10752 0x164203840b09d2 0x22ae4558440984f 0x9dc3f5840b154e)))))) (q (q (q (q (q (w 0xa7c203875f0b22 0x315e02c8c270df2 0x4d40b084770bd9 0x17b410685d2999b) (w 0x108466684611562 0x101c3af875918ae 0x315e02c86f9053e 0x309c62b883d1155)) (q (w 0x1fac20586f9053e 0x1643af859104ee 0x13a465e4059880e 0x1dfc66980590816) (w 0xbf43cb48ab80b2 0x1dbc274878d063e 0x9dc3f5840b1156 0x1643c887630e86))) (q (q (w 0x31a43224407880e 0x101c3b1840b154e 0x1b4a3cbc2fd00b2 0x2cec2fd48ab91fe) (w 0x2cea613c13502c2 0x118455885fb028a 0x1e5c2108667184e 0x1c243b187430efe)) (q (w 0x2514333479780b2 0x1e5c41e893d070e 0x1d8c13b87eb0816 0x16617e840700b2) (w 0x31da203c13b19ed 0xf9402c4797840a 0x309e616844e928b 0xbf420583d319ba)))) (q (q (q (w 0x1be4501875698af 0xf4c2058c570c26 0x1641f689450fde 0x1e5c3b54c5785fa) (w 0x18540a084b509c2 0xbf41f686fb0cb6 0x1fbc1f68c57184e 0x1644a283d30816)) (q (w 0xd6c3af479785fa 0x1bc4314c578e66 0xbf4677876698d3 0x163e63c858e98ef) (w 0x30a265ec5411975 0x333617e844f0876 0x193a669cce90f11 0x32ac3ad4cdd8202))) (q (q (w 0xfb449986209957 0xf4c20587090fde 0x1644a287970ede 0x1504369405985fa) (w 0x24ce17e84048f2f 0x251639984c90ca9 0x1182202cb610809 0x17a2673c37d02c6)) (q (w 0x33a637a8655028a 0x33be17e818f034d 0x33ba678c2f90f6d 0x321431c4cf789ce) (w 0x18e45a68934990b 0x196a49ac2fd0ed2 0x2fe437d86390276 0x27340568522969b))))) (q (q (q (q (w 0x338450d40ad879a 0xbf409649cd8ebe 0x2e406c80f297f3 0x1eae17e87aa99ff) (w 0x2fe2682c5631265 0xb8c4974d09818a 0x2d865b08d04925f 0x1cca682c4e11875)) (q (w 0xd6c3314c3b9876 0x38c50f4d0b8caa 0x33462b18cd0943f 0x1da43ab8c850e69) (w 0x147c1308442990b 0x2844239867701e2 0x2e343fd84a10622 0x5f2686c5290a9e))) (q (q (w 0x289c2788279010a 0x21619f816704ea 0x13243118bdf0cc5 0x19645a288fc84f3) (w 0xf3c062894504f2 0x9bc26e881b091e 0xaec0f187d3010a 0xe8421781970492)) (q (w 0x232424f89f30726 0x14a42a78c8505aa 0x16468681090816 0x2d1c664408584ee) (w 0x69c0f18019149e 0x9bc27382bb02ce 0x13741218337067e 0x147c1c9842f032e)))) (q (q (q (w 0x11cc49e844113ee 0x14a4464840b010a 0x9dc02c8d0d125e 0x1646868b4d05fa) (w 0x147c1c988c68033 0x1284508847315ae 0x2e3413b801913da 0x6602c85290a9e)) (q (w 0x2d8431b88fb0cb1 0x284433b80c5026a 0x2e3420587fb0622 0x21617e85290a9e) (w 0x21449784e10881 0x2161c384e90a52 0x9e62cb859b0e09 0x3142648b2b1289))) (q (q (w 0xb560628b871876 0x196a2cbc5410d89 0x2c4a463c75719a2 0x9c4137828517a2) (w 0x284416a88c7185a 0x21421389ed094a 0x642748ad7070e 0x153c4648b8d0816)) (q (w 0x101200cc0590a52 0x21617e82771046 0x2fe216ac1c11729 0xf8c3fd44058196) (w 0x231e5f586f487c7 0x23ee37a8ac90c1d 0x24d23ffc7ff07c5 0xe1c042494587ca))))))) (q (q (q (q (q (q (w 0x102c27184730a3a 0x30a2042c0590a52 0x113c22688c706b6 0x1472226c2fd04f2) (w 0x11cc6718c7913d2 0x21422648c785fa 0x644a283ed07a6 0x3ec4e140858816)) (q (w 0x5343f8844e81f7 0x1d5c20583d30c6e 0x641f6861307ca 0x237c37c494585fa) (w 0x18dc0a683d30816 0x2143ab83ed0c26 0x21617e801907ca 0x1ce441789e90ee9))) (q (q (w 0x208c04289ed0eb2 0xfa402c82770816 0x18e2042c2fd0032 0xa5c29483e501f6) (w 0x113207dc2fd0ac6 0xfb41e980fb09c2 0x5362a0862881f7 0xe940cb80fb1289)) (q (w 0x102c02c80850a52 0x1bfa042c01907ca 0x27b43b286171406 0xf941f683e9010a) (w 0x102c02c801907a6 0x2a64216401985fa 0x147429482df05c2 0x6402cc2d905ae)))) (q (q (q (w 0x193434485e08033 0x1b52042c6db0c56 0x2c2c2f140fb8b0e 0x2bb433342e18372) (w 0x17fc0a586228b0f 0x18ca203ccf5080e 0x18443a1482f9716 0x251617e8c128c23)) (q (w 0x1baa4e1cb290cc5 0x1b6c37486ef1342 0xf761d083dc93d3 0x220645188811911) (w 0x280e52781b903e5 0x2b26322813b0e11 0x20be56388e3105d 0x10124bac0f912e9))) (q (q (w 0x25e43744137826e 0xbf411c86df0db6 0x2bb64b28488958f 0x29fe3c68a7f0da5) (w 0x20bc63c897919c5 0x26041c3823914fe 0xbf411c8cd905fa 0x25e617e8964905f)) (q (w 0x246446980810a15 0x594083804712f2 0x9bc244888101c6 0xcf411c882f0462) (w 0x2b1c2738977086a 0x11cc4c083870726 0x2a7c5c6889f09c6 0x102c00c83e50b16))))) (q (q (q (q (w 0xd32040caa70862 0x1c0c2f1831f00de 0x193a417c2fd0dea 0x161c2ca862d11c6) (w 0x1be24bcc387026a 0x25e4563c7630b2a 0x2a7c27384cd0102 0xf942c584e31302)) (q (w 0x1952040c431154e 0x178a4bcc63311c6 0x175a10ec1b9043a 0x175e31f86411616) (w 0x1c14595cc050bc5 0x175c4db87030c9e 0x7340dc8a4f181a 0x18445be45d78b0e))) (q (q (w 0x184637a860f0caa 0x188c3148a570bf9 0x193a4dbc2fd1076 0x26dc31687031366) (w 0x18462c381cd0c22 0x13446981e31659 0xcc083890b008e 0x8c41ce8a270912)) (q (w 0x58c308826d04d2 0x13c426680fb0bae 0x2e3455380190816 0x2aac21a81350102) (w 0x1d7a019c43107ca 0x18dc37c875d1652 0x102c01985d78ec6 0x2bb407d40338102)))) (q (q (q (w 0x26041c3823905fa 0xf9422085190a5a 0x102c01985d71302 0x2042188aa70032) (w 0x2e345558c228067 0x16442b440fb87ca 0xcc54f4569898e 0xf94553808101f6)) (q (w 0x20627080338862 0x178c3808c690d71 0xaac414866281f7 0x41c24445d791c6) (w 0x7342eb461183a6 0x1b7c31586d50dde 0x133409a80190c22 0x130c2768aa70862))) (q (q (w 0x110429685190a2a 0x10d454f833d0102 0xf741c383930a4e 0x2e3401984e91302) (w 0xce553843107ca 0x20611681c5010d 0x189a1eecb911559 0x374502443586f2)) (q (w 0x175e17e8904899b 0xa3a308c94d0bb1 0x4ba040c2910102 0x25342f1412f85fa) (w 0x1f1c4ce46278dea 0x241617e8b9c91a7 0x242e22780c507a6 0x68e0d180e31145)))))) (q (q (q (q (q (w 0x2224026810302e5 0x524326494d965a 0x2e224dbc6d50dc2 0x19342f08905018a) (w 0xf9444f81bd02c2 0x289e17e86e50816 0x19340a4890b14a9 0xc7c2ca8a270dc2)) (q (w 0x1ba437786d5034e 0xcc00c840b0db6 0x138c23988bf0472 0xa3a485c2fd09ce) (w 0x57c44489631642 0x1f84535854f022e 0x2e3407f889f094a 0x1b12513c42507ca))) (q (q (w 0x2aae3b4876719b6 0x2bb617e87ef0b1d 0x24f2201c2fd0805 0xc7c2018387130e) (w 0x2aac4a282fd19c6 0x102c3f7823915da 0xcc4858a27107a 0x25162718473117e)) (q (w 0x52466f8cdb0d71 0x328c5558ca518de 0x242c51387ef128a 0x138c23988bf0066) (w 0xac4006899c928b 0x2204071894d022a 0x2514118894704da 0x25dc513842d05d6)))) (q (q (q (w 0x22fc01984e71216 0x142a485c4e308e6 0xac42a4828d03b6 0x8c4480826d14ea) (w 0xcdc19e8cbd0d86 0x2b1c4bb8a27085a 0x22fc48586df0eb6 0xcc00c84e308e6)) (q (w 0xf9c230490b8472 0x165e2cb8766928b 0x5da4c3c965051d 0xd6c3c44a278206) (w 0x128417b81a495db 0x27fc5c6851501fe 0x108421283e51576 0x1da44d0876a834b))) (q (q (w 0x2f7425949a18ede 0x1842259c7430e7a 0x5cc1464611825e 0x10d44ffc7c70206) (w 0x6ec259443586f2 0x56457a4abb8522 0x1cd437a873f0c1e 0x4d422789a09643)) (q (w 0x5dc0828b458182 0xbf41e984650fde 0x2d84081896296c3 0x289e0828a2696c3) (w 0xd341a5831f15d9 0x2d845904aed85fa 0x25a40d2840b034e 0x11e4512833f07da))))) (q (q (q (q (w 0x18444d04b6185fa 0x44c0498a63149e 0x2d143f7840b01ea 0xf4400d81a71642) (w 0x2d8400282ff13ca 0xfb45128799067e 0x1fbc4b4849307a6 0x13c423289e908f2)) (q (w 0x644858033034a 0x2592249c2fd0816 0xa3c308c2fd0816 0x8e424983870a36) (w 0x64485846513d2 0x25963f78c428927 0x2ab41ee800b1339 0x1240d88a0287bb))) (q (q (w 0x10b414a83370376 0xe4c1d0851b02ee 0x69c00c89e907ba 0x2cd413982fd08ca) (w 0x268417e8c2687bb 0xf741e983ed1642 0x45c08d81150fde 0xac41568b13034e)) (q (w 0x69423289e90926 0x102c00c890b0066 0x189a1eec2fd09e2 0x6c40dc8a63058a) (w 0x146c49889e50f32 0xc4b2899d1342 0xac408b81a707ba 0x124c14b81150236)))) (q (q (q (w 0x102c232847913d2 0x1fbc48582390032 0xbf42788033034a 0x69c1028c1687bb) (w 0x1bbc36a86eb0dc2 0x124e17e86db0dd2 0x189e08281030cf5 0x170445c81ab0b49)) (q (w 0x2aec33d816f0392 0x143431389630522 0x1d0c33c87370902 0x25dc590859f099a) (w 0x1cfc39e86f50e86 0x68c4a641ab8d42 0x6ac14b8964899b 0x27fa0d5c1a50816))) (q (q (w 0x146422145c1820a 0x1a861398aad0cf3 0xa443e381c91172 0xbac2e08963051e) (w 0x1cde0d2849312ee 0x3743088679051d 0x1cdc4988a05070e 0x124c26681a50926)) (q (w 0xbf422844cd834a 0x17d42cf85fa88a3 0x12453781b10bee 0x1a8414a46118376) (w 0x184410e46798016 0x19e40dd80490362 0x69c4bb88d3001a 0x6c6158829705fa)))))))) (q (q (q (q (q (q (q (w 0x25dc0d88cb911a5 0x128c24c41b18562 0xc17f80070046 0x45415881170362) (w 0xcdc17581ab099a 0x6942498977067e 0x170446940238816 0x6c617e8a588357)) (q (w 0x1b3c3318a570c39 0x113c0d8421d85fa 0x170400580c1026a 0x69c59089770356) (w 0xbf41f6894d07a6 0x5040d841ab8fde 0x309c37d865b0c2a 0xf4c17fcb210363))) (q (q (w 0x6ac0d181a705fa 0xcfc0d287ef0816 0x69a0d5c2fd07da 0xfb41e987ef0362) (w 0x6c617e823912ca 0x6c4227c231128d 0x124c01181ab052e 0x13c41ee88bf085a)) (q (w 0xcc00c840b034a 0x1a92011c90b0472 0x6943ab84f11286 0x1be43ae875f098e) (w 0xcc01187330ec6 0x201422840239216 0xf944f78ce48357 0x19320d8c2fd0816)))) (q (q (q (w 0x102c36a83dd9a02 0x6c437086eb0db6 0x11cc36d86e9063e 0x124e17e858e8363) (w 0x189c27a81cf1151 0x124c50f88750cf6 0x124e2398743039a 0xe1c2218519130d)) (q (w 0x10d417c89310f6e 0x10d617e8b8d08e6 0x45c0de83111159 0x10942058435052e) (w 0x10d61f28b8d01fe 0x1e343c38cdb0da5 0x3fc24984f5086a 0x640d883e5171a))) (q (q (w 0xcc11c890b0046 0x7345368708886b 0x124e0e78172839b 0x253427a81151152) (w 0x13362398a1f10ea 0x3fc26681cd0869 0x8e40d883e5171a 0xcc48580230032)) (q (w 0xbf40e6858e886b 0x24f428c8440899b 0x24fc11c88c68b1f 0x8e465d8895098e) (w 0x338c66645c1839a 0x150421d46118ed2 0x1e443b786d30877 0xfb430885c10f0e))))) (q (q (q (q (w 0x17060e6823907a6 0x31bc66b8ce30d0d 0x24f453f83871556 0x13340e6883d0b82) (w 0x8e44858023086a 0x22ac3c344358816 0xa52266c2fd039a 0x2a5c4a681150926)) (q (w 0x21d427a85c18462 0x242c0d8843508e6 0x8c00c80330472 0x2041888a6a8363) (w 0x3194462854f052e 0xf9407f88470a4a 0x22fc11c840b084a 0x242c3af85910eba))) (q (q (w 0x8c23987590ec6 0xcc00c81b10dbe 0x10d621d86c28103 0x1d5c21a88750b81) (w 0x1ccc11c80330102 0x1b7c3ad890b0ebe 0x8c23980190362 0x8e485802309ea)) (q (w 0x1384011408189da 0x10d60a2865e8363 0x24f221dc1611989 0x2e3a2e0c3a1074a) (w 0x1b52308c3a10752 0xbf435b8541130a 0x6437787eb0dce 0x2ab233cc033034a)))) (q (q (q (w 0x258c14784c110b2 0x45c089815f0522 0x218c2ef411387ca 0x31e407d8b890be6) (w 0x293c0628cbb15be 0x6f455887cd0372 0x2e3407f84210226 0x69c17e81a507ca)) (q (w 0x19e404084e1039a 0x3ee17e80330046 0xc82089c14511cd 0x1e1c3698667040a) (w 0x15545ec87430e12 0x8c0d384e101f6 0xbf40408033034a 0x58463f85e081f7))) (q (q (w 0x249a190c2fd040a 0x2ac43e685e1018a 0x19e617e83e5171a 0x1bac33c83210379) (w 0x108436a859509c2 0x1b9c3f586ef0db6 0x69c60c864d01fe 0x6945c6802309da)) (q (w 0xbf400c83e50066 0x22a44888172834b 0x287c0d2894d022a 0x2e3407f80fb073a) (w 0x3ee011803307ca 0x1fac37388ff0d6d 0x1fbc01184e90032 0x1e7a0d2c2fd01f6)))))) (q (q (q (q (q (w 0xe1c29284cd05fa 0x1fbc49e84410b1e 0xf4c1f682fe8643 0x69c3f7840b0642) (w 0x145422042ff85fa 0x2de42614321927a 0x286a266c2050642 0xfb4266451582b2)) (q (w 0x1b4c0ca85150c42 0x1d0c38487870ede 0x138417f855517b2 0x69c198833d0816) (w 0x170421681a509da 0x8c07d883d09d2 0x232413a41a585fa 0xbfe1d083a912d2))) (q (q (w 0x1b840d883dd0dd5 0x6420586db0daa 0x32c426141b181f6 0x2204190839d01c6) (w 0x2cb408a88a88643 0xcc190844f0982 0x13b4198833d107a 0x694308842d09c2)) (q (w 0x6c401180fb09d2 0x45650d86ea81f7 0x184c2f680cb1711 0x1f840af81610cb2) (w 0x69617e875901fe 0x6540d2843b114d 0x20427486a50eb6 0x8c0198b0901fe)))) (q (q (q (w 0x3ec36186f90eb2 0x102c27089cc8103 0x3ec3ab80230e66 0x244434040818102) (w 0x3fc1ce8a1f0fe6 0x69636f87591612 0x102c1378a671a09 0xcc0d287330eae)) (q (w 0x3ec01180190102 0x181c4ba864c8047 0x2844188867701e2 0x1adc36f85290a9e) (w 0x18ac37283e30ff6 0xbf400c8023084e 0x2065fd864c8067 0x6963748cdb0dcd))) (q (q (w 0x290a040c0810db5 0xbf4370862b02a6 0x6c44b081148363 0x1b84205862b02a6) (w 0x6c629487ed0daa 0x10ac4f68a250b91 0x1fb429481a50362 0x1b6c36f86e50046)) (q (w 0x69600c80330d6e 0x19340a484e10229 0x69436d840b0daa 0xce00c80330dc2) (w 0x4ba08ac55f0be9 0xbf448441a580ea 0xc8617e87ce8363 0x1bd21eec2fd0f91))))) (q (q (q (q (w 0x32c5f243e3988a 0x18ec09d865c8877 0x188c0a785d8889f 0x2bd439f44cd9996) (w 0x1b140a4864a8b1f 0x186c2af86128b93 0x19e632486608c23 0x34322ebc31f0bad)) (q (w 0x23ec39a468187ca 0x17bc602865a8d0f 0x1a863ab87690ed6 0x26a343c687089a) (w 0x59c0d78687036a 0xcfc1e983ed010e 0x110415982eb066e 0x27dc4bb8197085e))) (q (q (w 0x139c2788473151e 0x24bc29480330816 0xbfa343c0230d02 0x5440d542ff874a) (w 0x129c56641ab84f2 0x138c239881b010e 0x26c0d586a08d4b 0x69c43881b51642)) (q (w 0x2ce20d5c2fd02ce 0x25b45f48b410a2a 0x6ac15982af14ee 0xacc19b833f0d4a) (w 0x65c2178577055e 0xcc205844905fe 0x1a1c01186810a52 0x206c5fa81968357)))) (q (q (q (w 0x14a401984730b82 0x312a17fc92f0046 0x65c15985159626 0x9c417f89f30742) (w 0x6ac1f68b8d1192 0x8c29480330d02 0x12f458882928357 0x3c450b8aa101ca)) (q (w 0x28441c986dd0cee 0x1fec2a78ad70622 0x13a4294803307ca 0x8c0d5828508f2) (w 0x227453282c485ff 0x26c22681b90df6 0x59c27081af036a 0x2c4c46483d307da))) (q (q (w 0xabc1598337067e 0x17040cb842f052e 0x13b40d382ff125e 0x13a429480330816) (w 0xbf401181ab050a 0x5d4082811c8357 0x284467880ef01e2 0x7ac40d8443046a)) (q (w 0x12842528aa508e6 0xad44088a250a9e 0x2a1458940ef8a52 0x3bc14284d1097a) (w 0x27b4294842b118a 0x109c4a882b51022 0xcc0d5842b0852 0x13459640338046))))))) (q (q (q (q (q (q (w 0x4b432a40ef9112 0x2954331412d85fa 0x20436f41ab85fa 0x1ba400c86e10c56) (w 0x20600c80230d02 0x284423982611035 0x27b4512854f0942 0x14a401980810856)) (q (w 0x20600c86e50046 0x3143268c190261 0x153c1378a11196e 0x1b9429487ff0ff6) (w 0x110217fc2fd0daa 0x13a40a984e1126e 0x18ac17f86e1125e 0x6436a85290816))) (q (q (w 0xcc04084ed034e 0x29ca0a9c2fd0046 0x2f444f688c504d2 0x2040a986e50a52) (w 0x20601180330032 0x5dc07782b31669 0x2e3c1c98a470346 0x2e1459a41538a52)) (q (w 0x204523815308e6 0x1472011c0230066 0x16401140338a52 0x11841c084cc8047) (w 0x17044914059826a 0x2852040c023127a 0x5ca0a9c0ff1612 0x69e1328a9701c2)))) (q (q (q (w 0x114a098c2fd0261 0xbf409942ff85fa 0xcfe17e83be8267 0x10221ddc2fd0775) (w 0xbf41a443bf85fa 0xd2e17e834a8693 0xd321a3c2fd068d 0xbf446f434d85fa)) (q (w 0x10a617e84328813 0x278a217c2fd12e5 0xbf4486443385fa 0x113617e86b08887) (w 0x2762229c2fd1041 0xbf44da45c185fa 0x1a1e17e8b468d03 0x17aa350c2fd1235))) (q (q (w 0xbf45c445eb85fa 0x100617e84008d4b 0x2e62358c2fd11d1 0xbf44d246dd85fa) (w 0x1d7617e8c548e6f 0x31223cfc2fd16a9 0xbf44c947b785fa 0xbf617e8c868f93)) (q (w 0xe1c4a58a131301 0x2fec1df840b0eda 0xc7c07c872b11e6 0x1e1441b87610e82) (w 0x92450447cf9976 0xbbc29988c90afa 0x1cac3bd84d309aa 0x28223ffc5330af2))))) (q (q (q (q (w 0x248445e8581056e 0x4ba410c72b1192 0xdec5a8483781ee 0x1bb221cc6770872) (w 0x33b4148483d8f82 0x76c10a8b57107a 0x142c0fe81af1412 0x153c1268a190ae2)) (q (w 0x115c22c84a50ec2 0x13943a0840b0ff6 0x139c35984e10f16 0x1c1c2ca87930872) (w 0xd3221cc77b0e56 0x1d8441ec2f3063e 0x78c504821716ae 0x252c434857f0ea6))) (q (q (w 0x13943a085070a06 0x138c3c284e10f16 0x16543c984e70d66 0x142a283c4390e0e) (w 0x1e1644f8ad1178a 0x1ffe17283ef0ffd 0x2b443c28a29110d 0x1e4c21c85070ffe)) (q (w 0x1dec39587070b2a 0x141e16c8c6a8873 0x25ac29484d305de 0x16743254785900e) (w 0x165437b459d96ca 0x33c1dd47ff8eaa 0x16741dd48478d72 0x18242ca862090b3)))) (q (q (q (w 0x1e1c2ca870090d3 0x21d654e890690e3 0x165437f488187ca 0x1654379489d8efe) (w 0x167409848a78e5e 0x22062a588809157 0x22b6483852d180d 0xdec44f8785114d)) (q (w 0x1bd2462c881171a 0x116a463c7430b2a 0x330a440c881118a 0x165432748c5842a) (w 0xfbc22d48d38cce 0xfbc29587d11102 0x22fa3e8c4391102 0x2bca440c5851256))) (q (q (w 0x234c2c380750b2a 0x139427388c716d6 0x3fc2308135158e 0x237e3e888a7113a) (w 0x2daa474c5950f19 0x139427388c7186e 0x2a9c0af88d310d2 0x1f44230813511be)) (q (w 0x52c2c348df8ffe 0x2dac56385950c8a 0x135c10b8c068297 0x151c285814b105e) (w 0x241c5b582f30a5a 0x138454e84e7118e 0x1ffc563889d09ca 0x21a419e84e310e2)))))) (q (q (q (q (q (w 0xfd41fc888701fe 0x1f4421c88df07de 0x3ea0a5c89d114e 0x1f4421c814b09ca) (w 0x21c207dcac7114e 0x14ac2a7849b1102 0x27243ff887105e6 0x115444f858b118e)) (q (w 0x10e407d837b06de 0x3ee44e88a70fa2 0x21d20a5c0c50261 0x1fea296c529083e) (w 0x2e342c3c54f094a 0x14a4283852d07ca 0x1afc3a486548a5b 0x1d24365458b8e62))) (q (q (w 0x30722cac74d0cbe 0x14b407d46458d0e 0x1652343c4390fa2 0x89636586e7044a) (w 0x2b422cac41708a5 0x2604040894b0a0a 0x1f4603581308e93 0x10fe1c4831f087d)) (q (w 0x20be12884ef16b5 0x17e443acbab0c85 0x5240a2813b0eda 0x138c3c7872b15ea) (w 0x9445ad84f10d66 0x2206332877b0e0e 0x47a46fcc7d0695 0x103c3b048fb80aa)))) (q (q (q (w 0x117465a846091ff 0x54a484c72b0ef6 0x1d02485c72b0ef6 0x504065882f17ca) (w 0x2daa417c8810c3e 0x2ffc417888189e2 0x16d2417c25116b6 0xbfa1ecc3d907b6)) (q (w 0x161416343db8b0a 0x24363ea86ec8b6b 0x246e036813f0261 0x220209bc0f9026d) (w 0x20bc383492180ea 0x23fe47f8450905f 0x13843c587cf0cc9 0x252c213864309ca))) (q (q (w 0x138c5f385890b0a 0x14cc4108164924f 0xe041bd889f08b2 0x1dec484826f124e) (w 0x138c5f383e50e56 0xd22410c82f0da2 0x14144c04909863e 0x1cac3bd836f113e)) (q (w 0x2f9c1f288211456 0x34241e6450589c6 0x199407c8d07124f 0x233409a86430ec2) (w 0x1e4c515850508c2 0x138c5f383e51042 0x2522282c72b0ef6 0x1dec1b588011206))))) (q (q (q (q (w 0x13bc1f285050e56 0x1dec3fd8b1e9043 0x252c4f088cd8e56 0x1414277882107ca) (w 0x240e07a8bf89043 0x1ac495c4f316d5 0x1a409849378262 0x251e2788be6927f)) (q (w 0x2f9a4a6c8291101 0x2086410895189de 0x30dc4b0c26f0c3d 0x20843a0882f0da2) (w 0x25b63a989658cca 0x50409d88750c3d 0x1994395877b12da 0x17e40a2896492db))) (q (q (w 0x2596332875312da 0x4ec22e890b0c85 0xf40f9490b826a 0xf3c00082f116e2) (w 0x4c406280c9018e 0x1a3c394896100ea 0x1e3c10288210e82 0x12041d785450a0a)) (q (w 0xf94485882f0da2 0x1c1c44089650cca 0x1a3e1d18398807b 0x2334172830b13e1) (w 0x141401e8be707ca 0x13b457a86b28e53 0x109c32187cf0f16 0x16143bd87291376)))) (q (q (q (w 0x2084282878f0b12 0x50401e8be707ca 0x20bc368826f0c3e 0x6c2394c7070cca) (w 0xdf43e685f9018a 0x2ac43d085f88f9f 0x1f3c4c089490746 0x187c0a087291296)) (q (w 0xf45f3870704de 0x1dec33288210e82 0x20bc36885850e56 0x1e6a01ec5050f1e) (w 0x237c098450582aa 0x1e6e07088308e53 0xa0a3d0c2050e0d 0x2a5c51181fb04da))) (q (q (w 0xa0e00280e3033e 0x7ec04a826318a5 0x9bc50481c700ae 0x20bc368828304d2) (w 0x1740b342838ef6 0x9bc36847cf812a 0xc742014821905e 0xf44108ad89063)) (q (w 0x11d607184749043 0x16143838149058d 0x233601e876d0cca 0x1712485c0750695) (w 0x2a4a4b0c0e301c2 0x14130825f191e 0x20bc3688269047a 0x25844a3423d928e))))))))) (q (q (q (q (q (q (q (q (w 0x97e41786d104ca 0x492193ca11064d 0x1894205857f03d6 0x2f7c18f86650c86) (w 0x2cc054878b0ec2 0x13cc54984ed0e82 0x5c45f384e70f1e 0x97c0d0819f04c6)) (q (w 0x9a4504872b047a 0x9bc30f815904da 0xf43b6882f0da2 0x247a054c6ed0e0e) (w 0x187c0548125852e 0x1db441786d104de 0x17e2054c707007a 0x7f41068b0f00f6))) (q (q (w 0x139c2e2878f058e 0x2a40e282b3167a 0x9b41348a090b0a 0x1b44137861f02b2) (w 0x1c1c01e876d105e 0x98c3e683828153 0xa0c0fd81ed0672 0x8342fc807700ae)) (q (w 0x139c3c782c703fa 0x9bc30f81590b0a 0x71c383803d0eda 0x9b41348a090152) (w 0x13c45f3882f0da2 0x9bc30f812509e6 0xf43b6882f0da2 0x13cc1ae40578e0e)))) (q (q (q (w 0x83c141408b8116 0x1db41aa808b0bf2 0x28242788be7007a 0x20bc368826d04d2) (w 0x5642c288fe8117 0x1e4c383803d0eda 0x1b44137861f00ae 0x302045c08b105e)) (q (w 0x20ec1618643052e 0x1db430f81590b0a 0xfc0b48707007a 0x2c0458077008e) (w 0x20bc368826f04d2 0xfe02b8793007a 0xa2a045c20d0f1d 0x22c2fc40a9845e))) (q (q (w 0x2a42e2807b09ce 0x190c3768297038a 0xb1c41d87d50586 0x9b41348a090b0a) (w 0x1b44137861f02b2 0x1c1c01e876d105e 0xfe01f80570f26 0x1c1c01e81250ed9)) (q (w 0x20bc368826f0c3e 0x7f458786ec8117 0x5642c282c70faa 0x20bc368826f0c3e) (w 0x1e4c383803d0eda 0xfe045803f00ae 0x1e4c01f81c51219 0x9a4504858500ae))))) (q (q (q (q (w 0x9bc30f815904da 0xf43b6882f0da2 0x524332403f8e0e 0x1c1c01e876d00af) (w 0x1acc57a87068117 0x1e3a054c08b007e 0x1d43a080a909ca 0x4c4332803f0d66)) (q (w 0x22e332808b018a 0x2a601e83db0ed9 0xc0400e80210129 0x1534504805d079e) (w 0xb0c087864304d2 0x1b442c284a5094e 0x2f9c0458707105e 0x266a00ec1fd09c6))) (q (q (w 0x135c0f48a250522 0x1cac3bd859318be 0x1b441348be7007e 0x142c136808b105e) (w 0x1b44271801d0043 0x33f407a81fd105e 0x2a41ae83550b0a 0x1b4200ec03d0eda)) (q (w 0x86271882f0042 0x1acc03a801d025d 0x1c1a00ec741007e 0xe400040a98b6a) (w 0x7d40f9809f002e 0x603a8be5025e 0x33f200bc01d0151 0x139400b401d8b0a)))) (q (q (q (w 0x1f3c04c40178cca 0x11c25280208073 0xe466080890602 0x9a41378a0911da) (w 0x9b4045803d079e 0x17e40fe882f0da2 0x1c1c01f86b30406 0xf4c27288210ea6)) (q (w 0x8627188cd002e 0x20843a983d30e51 0x199401f86b300ea 0x5c272874106aa) (w 0x1e8446640178042 0xfc35980170f1e 0xf43b6870700ae 0x8602b8706802f))) (q (q (w 0xe607987990135 0x118201ec0750265 0x164465d403f87f2 0x22e19c846e80af) (w 0x17e438381450cc9 0x2a603c8bd2813f 0x1c1c332813b10e9 0x1db43bd809f0e56)) (q (w 0x504332409f8042 0x27e383809f0c3e 0x15fa060c4cf0afd 0x2daa087c2910976) (w 0x694359412589da 0x27c27584ed0e82 0xad449d810f01ea 0x43e6158665047e)))))) (q (q (q (q (q (w 0x11ba099c07516e1 0xc74257878b0d5a 0x13f400b8cbb098a 0x166417f41698692) (w 0x43c46a41c786b6 0xf4c00b8cbb0812 0x843b083a50b32 0x841f7876c8043)) (q (w 0x1e3c430893a8043 0x32ec1d383a50042 0xfbc3b6859b002e 0x814270878e8043) (w 0xad4321410f9276 0x8f658e846e83d7 0x2aa12fc355068d 0x29ec1a440ab845e))) (q (q (w 0xa2e4d986f88507 0xd1e1a984eb15f5 0x100a1aec55b1975 0x3e43ed43db8816) (w 0x79c04d44af8202 0x6945b541e783c6 0x194519867e8977 0x153618f83be89af)) (q (w 0x257430e826f0d9d 0x19a446945c58e36 0xf943ff83d301f6 0x1fbc0e683f910d2) (w 0x13940e645f9958e 0x1ab647487028c4b 0x116c563835513b9 0x17e4286889d1376)))) (q (q (q (w 0x1ffc31288c705e6 0x138435684e310e2 0xbce3f781cd01f6 0x119c179849b090d) (w 0x138c27088710d5a 0x3ec3ff8625118e 0x1d22179c7ef039a 0x592243c4e509c6)) (q (w 0x9bc0b2462584e2 0xbcc51584868d5b 0x227407d850d0bf2 0x3ee3f781cd114e) (w 0x73653b859b16bd 0x17bc3b48b6d0cb5 0x1dac2cc86fa85e7 0x34344f8427984f2))) (q (q (w 0x2e34400845b09d6 0x2cc407d827905a6 0x2e3413c880108b6 0x17e616980fb09ca) (w 0x3ec368c4ef0921 0x1c1c42f86b88ddb 0x217c36247298e02 0x1ca23a4c7670eda)) (q (w 0x1bb2394c7490b36 0x7322fcc5f909ca 0x1bb60c48183030e 0x1d2638c859b0de5) (w 0x2b0c2bd82b30399 0x139413c478b81f6 0x17e62fc83e50f27 0x9e440185991459))))) (q (q (q (q (w 0x23240ee88b88f33 0x107c57c85810492 0xd9c3cc82ed0a66 0xd1407d827906d6) (w 0x1db427c86388f43 0x129c3c544f98b36 0x1d9c2cd87008f9f 0x1e8627287a08fab)) (q (w 0x1f6e3c785990e0d 0x16643a883890ebd 0x92445c47ef9502 0x149445d87d3154a) (w 0x1c043fd84670a22 0x16142c186f30e06 0x2e3413c845b01f6 0x1ffe1248be88a23))) (q (q (w 0x275c45d87d3154a 0x28b43c4878308ce 0x160c3f785110b32 0x116c211841f0b0a) (w 0x1f6a288c0fb04f2 0x107c23985110d52 0x1e84272827908b6 0x144627780fb0bf2)) (q (w 0x1e8613982711171 0x14423e9c95d0c9d 0x33e4316451189d6 0x166c38144f989f2) (w 0x166c35c48038ed2 0x166453b48218d8a 0x1894230486997d2 0x3ec13c845b084e)))) (q (q (q (w 0x1fbc19f487189ca 0x207c06782f10fb6 0x1b3c30e833f8636 0x9b413981b5036e) (w 0x1d44516887117d2 0x107c2fc85850b32 0x139413c845b0846 0xcfc304487181f6)) (q (w 0x161413981b5036e 0x1bcc3fd85f90dee 0x9e422d86ff01f6 0x189443441b789ca) (w 0x109c23086b9036e 0x9e422d887101f6 0x9b453b41b789ca 0x6de43881b704d2))) (q (q (w 0x116c21386ad08c1 0xcfe07d84e504f2 0x18b419f87d30d71 0x109c2fc86f70df2) (w 0x118409a80fb08b6 0x198a19fc4e504f2 0xa42312c6cf12ba 0x114c07a86eb0566)) (q (w 0x241c3ed87ef1266 0x107c20585f90b06 0x9e421386410ebe 0x13ac239859901f6) (w 0x6dc288854f0942 0x108c19f8599145a 0x3ec13c845b083e 0x4d431246ad89ca))))))) (q (q (q (q (q (q (w 0x1baa312c6410ebe 0x18c0208bbd08a6 0x1894279821b03da 0x15c42ba87db0fde) (w 0x1d7c32086ad0a52 0x61c19f85990ea2 0x108c21381b702fe 0x3ec22d84610816)) (q (w 0x139413c85110bf2 0xd9c368879880c7 0x139413c806306d6 0x1c1a031c34501f6) (w 0x9e20dbc76d0b36 0x18c272821b87ea 0xd9e4d68b6a867f 0x1ca413682690399))) (q (q (w 0x1bfc37982ee88a7 0x211a288ca2d0b32 0x1614124886904da 0x108c2be857909b2) (w 0x275c1c480fb04f2 0x1aa43ed838908ce 0x13ac380870308e6 0x3ec1e985850b06)) (q (w 0x1bdc19f83ef0a22 0x166430486f90bf2 0x1394031827907f2 0x19a4331433f89de) (w 0x13ac23986a90fb6 0x1d443af861d09de 0x9e41f783f9067e 0xf4c2fc80fb09ca)))) (q (q (q (w 0x1664316406380c6 0x16643af433f8c82 0x166432744d98df2 0x166430445718cc6) (w 0x3e426c46258c3a 0x1bdc2cc87508d5b 0x2362394c8d90da3 0x15c431286d10d5a)) (q (w 0x58c1f284e5067e 0x116c22f813502c2 0x9e2356c79300c6 0xdce031837306e2) (w 0x3e42fc87290c49 0x19dc67381350ae2 0x136416e82e70436 0x109c2728511067e))) (q (q (w 0x1ab43c9841f0846 0x18e1b9806301f6 0x10ac49a859b14f9 0x3ec2c18a250032) (w 0x1fc43a486ed00c6 0x6640181c10816 0x18c37a859b0e69 0x17e62cd862c86e7)) (q (w 0x269c0db852914c1 0xdcc1e980fb0fe2 0x134c51286ad8e8e 0x73413684dc8e53) (w 0x206c28e8243016a 0x2a74271845301f6 0x1fb413c84e716d6 0x114e0d7878a8487))))) (q (q (q (q (w 0x2882121c1e30485 0x3ec3568a250032 0x1f5454e87490dda 0x139c5b584e109c6) (w 0x6da26ec7ed04f2 0x1fb426e85291692 0x200c27187d501f6 0x9e42738b6b09c2)) (q (w 0x119c2c18bb089bb 0x200c1b987f10d5b 0x9e427187d509c2 0x1e2e07d8529036e) (w 0x114e13c850308a5 0x1e4e13c87cf0a15 0x13743c584530e52 0x2a743a486ed01f6))) (q (q (w 0x137613c84e30faa 0xc7c3a386a909f1 0x10ac3f687f10032 0x15e43c982ef0816) (w 0x1bb42858547062a 0x1f5454e83730e92 0x2dac270880309c6 0x1314458827909ce)) (q (w 0x15ea00cc0fb09ba 0x90e07d84530486 0x1bc545859b0bdd 0x90a18ac37300c6) (w 0x137426280190a96 0x90e10a81cc8033 0xd541b989090fe1 0x6413c84e11006)))) (q (q (q (w 0x9e4280801888a7 0x1bb400c82091162 0xc5413c80fb0e92 0x6613c879f08a6) (w 0x64031870d110d 0x182406786b8862b 0x114e09a88e6819f 0x138c38a89a717ad)) (q (w 0xc5444380090e22 0x641f2843907a6 0x1d64205843e862b 0x1ce4403874b0eea) (w 0x18c07d8583062a 0xc5600c83e50872 0xc54211854b1441 0xc56270801901f6))) (q (q (w 0x6418a850d0d0d 0x25ac44b86a8862b 0x1c042cc87828873 0x18940668570887f) (w 0x641f286d107f2 0x50461b44dd862a 0xe2426e83ba89f3 0xf9436883d30b0a)) (q (w 0x1f6a1ddc019062a 0xf942c183bb0872 0x86c1f785110846 0xc7c07d8019062a) (w 0x1cfa1ddc31509b2 0x10e603186f50b32 0x13644d384e9087d 0x1e24267896b0fb6)))))) (q (q (q (q (q (w 0xf9436883d30b32 0x86c1f785110846 0x10e41dd80fb0032 0x19a42b8443f862a) (w 0x133c4b587db0df2 0x10e41dd843f0e06 0x1b4431285110846 0x86c1f283f907de)) (q (w 0x3ec1e98019062a 0x109c0b0845c8033 0xc5638d86248437 0x1bcc37f87fb19ce) (w 0x6413c821b067e 0x34418a43bb81f6 0x3ec10d833f0776 0x1bcc37f82790032))) (q (q (w 0xeee07c89ca862b 0x189221fc3150bc6 0x10fc19f815f088e 0x9e400c845d026a) (w 0x10fe18a85e300da 0x10fc21383bb067d 0x9e407d83150bc6 0x3e42c18932862b)) (q (w 0xeec1c389268777 0xcfc33b80f9026a 0x1fec21380231426 0x6403180fb0816) (w 0x1b4437986ff04f2 0x249c36843bb862a 0xeec22e8135062a 0x10fe07c82790032)))) (q (q (q (w 0x1bfc55889cb0bc5 0x641dd845b0de6 0x1f22223c0f904f2 0x1244031858309d2) (w 0x3e421f8387088e 0x178a21fc01901f6 0x10fc19f816108a6 0x9e400c83bb08ba)) (q (w 0x15fc4ad8510888f 0x111c2578bb91426 0x116c21f833f11ae 0x159418a86d10776) (w 0x9e400c806301f6 0xeee0368348862b 0xc562b8831509b1 0x15c42fb8689067d))) (q (q (w 0x1de439380d102be 0x117409a83150b32 0x10fe26c82790032 0x117409a8c7b0ae1) (w 0x10fc31282790032 0x111e18a85990bee 0x86c2b8871b067d 0x9e400c80fb088e)) (q (w 0x86e21f862509b2 0xd2c3c4806f0249 0x9e422d835513ba 0xc542cc84d90032) (w 0x111e18a85990bee 0x14dc12484d110d1 0x232407d857d0af2 0xdf41bb8ab10a66))))) (q (q (q (q (w 0x116c3bc872701f6 0x21a2229c2790032 0x1efc134826d03d2 0xbc44f8896b1772) (w 0x1d442298ad3088e 0x18c07d843f0436 0x6422d83150b32 0x4ec2e2421b84f2)) (q (w 0xc542cc86d10ae2 0x86c213833f09b2 0xc2219fc0fb04f2 0x4d421183871a12) (w 0x18c0118a130cee 0x1c9c3bc833f0ff6 0xc542cc857116de 0x3ec13c821b084e))) (q (q (w 0x160c2b88b6f1266 0x9e421384d90816 0x3ec10d83150b32 0x9e616987108437) (w 0xe5218ac7e116a1 0xe56299833f9246 0x1e7a21fc4e10e45 0x114e10d844780ea)) (q (w 0x129428584e71189 0x19741ba87fb09aa 0x3ec22c84530ca6 0x1e7a229c21b00c6) (w 0x64229845b15ba 0x4c00a44538436 0x179c18a44af801e 0xe0440e806d0be2)))) (q (q (q (w 0x1594229846108ba 0x86c27b801901f6 0x114c22387e488a7 0x1a9c28544538436) (w 0x30b40a086fa89b3 0x14463f287e709bb 0x3e422e815f0c51 0x4bc5db859d1042)) (q (w 0x9b42298131137a 0x3ec0bf83750032 0xe0456545478436 0x2b4422d845d0a66) (w 0x3ec13c874700ca 0x151c10d81830032 0x1f9c19088208a8f 0x2324299827315a2))) (q (q (w 0x60c229854705a6 0x86c0bf837504da 0x13622a3c0fb0032 0xb4c0408a13035e) (w 0x129e27184a7103e 0x114c2b8c2731155 0x129c0bf837504da 0x18c00c821b0a8e)) (q (w 0x109c02c44a781f6 0x6407d86f30e92 0x9cc28845478436 0x151c18a45c5894e) (w 0x129c09a85c508ba 0x86c00c80fb0306 0x1d242a3845c894f 0x1bfa2a3c1350032)))))))) (q (q (q (q (q (q (w 0x117418a842700b2 0x4d410d801901f6 0x90c26c45c58a8e 0x27b4252837f04e2) (w 0x129c10d801901f6 0x2d3453186ed0a8e 0x732121c5c50a22 0x14441218b0704e2)) (q (w 0x86c07d85c5169a 0x1eec3f64243894e 0x3ec58381cd1466 0x90c25384530436) (w 0x20b2288c7f10fca 0x4bc3f880f90bf2 0x90c22985110a8f 0x642a745118fca))) (q (q (w 0x151e4f685468b8b 0x86c07d85c5094a 0x1d24376824308a6 0x151a2e2c5110fca) (w 0x1d24376824308a6 0x151e07d85110fca 0x13622f3c4e10435 0xe243a38a131546)) (q (w 0x7342ba80190866 0x12940db84a70a6a 0x1714294821b0a8e 0x1fb407a831f01f6) (w 0x179c401812f0202 0x114c288840b0486 0xb520dbc7f10fca 0x8ec112808508ce)))) (q (q (q (w 0x2dac078826f120a 0x8540ed821102ca 0x1364271840b084e 0x12941bd87e115a2) (w 0x18c2c182dd05ca 0x1a1c28682430032 0x3ec0c38185036e 0x172a042c31f0436)) (q (w 0x3c00986531356 0x73621387fb0012 0x84622d83550691 0xc7c0db84530032) (w 0x114c07d8085039a 0x2160c381b70486 0x19840e6c9ab0c7d 0x114c21384e1044b))) (q (q (w 0x86c0db80850486 0x22f4112438981f6 0x2b44172853310c2 0x1354042843f0712) (w 0x114c00c80fb030e 0x21610d81b70486 0x21842c082490b99 0x89621f8ad10a66)) (q (w 0x132c2848acf0b99 0xe245c682248713 0xcb42e6422588b6 0x132c0e6438989c2) (w 0x73611284270712 0xbbc252850309b1 0x134c23e8ad1113e 0xc7c20f8210844b))))) (q (q (q (q (w 0x6dc0428375039a 0x86c22984a70486 0x1c7a108c0fb0032 0x84411284e30d5a) (w 0x2141ba81cd098a 0x129c12181b70d0e 0x3ec00c821b08a6 0x9e45bd871e8423)) (q (w 0x2b0c373422589c6 0xdd427187bb16d2 0x114c2538243010a 0xe2607d821b0422) (w 0x90c04287bb06e9 0x10ce07d84530436 0x116c26b837b1301 0x20f418f822509c6))) (q (q (w 0x2141ba81cd0712 0x6dc03184a70486 0x3ec00c84530436 0x2f8c561862a839b) (w 0x16041bd8394844b 0x109c448845b039a 0x10cc09780f9044a 0x2141ba821109c6)) (q (w 0x114c00c806301f6 0x1a1c2868243094e 0x1fa2042c21b036e 0x161c29a845b0492) (w 0x21438a87590a6a 0x3ec00c821b036e 0x8ec42f86de839b 0x2dac0b2826f0d86)))) (q (q (q (w 0x1364273891903b6 0x109c3fd8459094a 0x1d6418a86870a1a 0x73453a84e30eb6) (w 0x86c0db8715094e 0x84604280fb0032 0x89656885330af1 0x73453a84d50422)) (q (w 0x6dc04287150eb2 0x6407d821b094e 0x1ce43868224810b 0x18c1b9801901f6) (w 0x116c28080850872 0x64042843906e6 0x2142738438836f 0x1b6c0ed823a839b))) (q (q (w 0x6bc29a885f1682 0x1afc0e68b6b0a9e 0x1fec252845909b2 0xc54343850d036e) (w 0x1ce400c83730e1a 0x21439d80fb0872 0x8540b241cd80c6 0x9b41348b4104de)) (q (w 0x116426c8427039a 0x1c343fd84a5062a 0x18c0db873906e6 0x3ec00c80850872) (w 0x66042843909c6 0x32ea031c06b025d 0x14fc65d40858032 0x1b8442d863881f7)))))) (q (q (q (q (w 0x2120dbc0190df6 0x5445b341cd9276 0x76e28285e882a3 0x1e1a108c55d1975) (w 0x40c5d942159842 0x8961598a4a8437 0x2fe211dc40b1265 0x21fc2bf4243876a)) (q (w 0xe265f38cba86e7 0xe5603d80290131 0xd061a080ff07e1 0x1b32061c3ab0185) (w 0x153a1d5c74f0a86 0x6fc16343f1891e 0x1bdc0df85b48867 0x1d4410286f68873))) (q (q (w 0x219421c8b6b09c6 0x219221cc86509e2 0x154c65d443f89e2 0x11662a9805688a7) (w 0xe5a253caf50d45 0xf743a744d38166 0xd743a243dd8e8a 0x6fc57a44d78872)) (q (w 0xdc40b1803e89b3 0x135e26b8752807f 0x1fec280c3f719cd 0x1364351450381a2) (w 0x13b41ee44d98dee 0xf7600c84d90872 0x13660c285351549 0xd02284c3a507f9)))) (q (q (w 0xf745e6434182be 0x135e00c84d68a23 0x14d6554822d1511 0x151e14789990519) (w 0xdc21c86c110d6 0x13843a6819510a2 0x6fc28886a309c6 0x641ee87510d82)) (w 0x2c0c1cb45118dee 0x2a822bac28f0a46 0x1d4428882b309aa 0xde01b84d707ba))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1012658830855564870146263875615),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,16241320050),(12,129),(14,535981688145772576),(16,9335142491718163513409),(17,133605495595214),(21,65289410570967669760229511),(24,896308694488260742),(25,139104530219218),(27,139102583701590),(28,310374242490502703344517289643383903584392),(29,12175328513094859710491),(30,355810211166109718),(31,123708950913169),(43,68727664984177),(44,8892344072201887555617),(49,211686776753045521),(50,14362820694),(51,435806883542358030672054009992),(56,122406174417886809864421391),(62,932325396946477086),(63,932341339932188702),(64,69521389061617488005497026),(66,999542),(67,1026919683100868776),(69,8929282592500579123370),(70,71334740848004539675189385),(71,138554170097787),(79,16241279009),(82,8117414157133615882380),(83,8892357587952868016288),(84,62871780292669494613074056),(85,842273747041968275),(86,73450582442805770187129014),(93,64383048328715367900954771),(96,1139539913106628796),(97,995394484165582994),(103,819738700904136727),(104,8412728728487013326993),(105,4612194960923368480800),(119,1094478076094898315),(125,70376932302935),(126,122407096840658888262115334),(127,8412728729037172129949),(132,12483526811),(133,5235015726),(135,8928778137106114813999),(137,355820106770759697),(138,1053921485897031696),(146,1925166),(149,73446855664506345412321311),(150,927784406339502102),(151,17594266632206),(152,17594266599438),(153,355825057190502431),(155,409857804741091353),(158,436899193714614286),(165,83015275634702),(166,819740902075195420),(168,1008892088639684641),(169,599232802892935526924194168989),(171,123155504037921),(180,4908660071192316483454602945355790),(183,194621209362531),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(192,623994928667391452267931140296),(197,1026919682631073959),(199,3357663238224448061471),(200,2089335797133173826439968242941962),(201,68917073748276362379264157),(203,9335151502765642449052),(204,10847144912192706764806),(209,8966158069546815512711),(210,355810211233259546),(211,532372856547274895651708911754),(212,1035927981128999046),(213,8854941601972713947158),(216,355801964828868625),(219,1008908581582143520),(220,131951059410991),(222,8412728721889943617693),(223,14362001441),(227,4169401058206027358240),(230,16242262134),(234,1053937981860438154),(235,1053944579064422538),(236,7383104141735320859482716518301739),(237,62264992948950268467601433),(243,7674696810111240904840),(245,9335142476323255894044),(259,4169428061659701846030),(260,8892357580805304238225),(261,72846193360510444545245341),(264,70376663965755),(266,138553901146214),(269,73450582433783175621877915),(270,72542264476329302072614944),(272,950361788171845811),(273,68917073721255861844885649),(274,1139531665762640045),(276,1139544311555612853),(283,73450176591902205642440883),(284,16913350779),(285,995362593965752346),(286,73148720008337135053914268),(287,16913416315),(288,174245343525690887222909672204452575641666),(289,4390716948342334808090),(291,309520977762821076142776508458),(295,1094498966950027442),(297,355810211904405535),(303,114904267309126),(316,14497112150),(318,55011437846607210907697183),(321,481929145895878670),(322,1139544312159944886),(325,4612167947022521065501),(352,103912439291952),(361,14497276099),(362,3948044634570407501871),(365,72845418363038630533013646),(368,594254744798683642616324030511),(377,70730425237371955458736175),(382,8486204891527316242454),(383,576514084523606048),(384,1035941177416278150),(385,1035945575462789254),(386,9298240005713512890427),(388,8412710711340798935190),(394,76473450448213247899746464),(396,103366643605651),(400,247715573772001294),(403,8855486620552029077654),(404,8929287110393790283914),(405,128656552321162),(406,16980476085),(415,73148498561853053369696456),(416,8892357587951122882713),(419,8154397743114857177230),(420,43985767317518),(421,43985767284750),(422,43435675926542),(424,1080989809012760608),(430,70376663965787),(435,783685715971817531),(441,76473265967241366862971018),(442,139104395558942),(444,846779546028187787),(452,1089997568023199866),(453,12470512451469814947858),(458,62870636662092568835793031),(459,117661972979858),(460,133055135768722),(461,68917073725761113021481105),(462,1094493471136735379),(463,73148498557346151113310342),(469,1053959972763656298),(476,1139544862318100653),(477,360331405865246737),(478,4353868498392762753046),(479,549489187821797402),(485,7969961829224621981831),(492,123314123386405014953541657),(493,995362593965752394),(494,117659958911062),(497,8855364950236311584800),(504,1099005317906890951),(505,1026940025743884441),(512,316948316947814207631476908057),(513,549489738181656650),(514,247715573772009497),(515,10470228001),(516,436899747295928352),(524,123315045737123898500644930),(526,9298086840441269624910),(532,508960090112655377),(535,70376932171831),(536,138553499295900),(537,963840694773358640),(538,1035883993750577169),(539,1099011915513651410),(540,117659958960214),(541,2914833287466285522969),(542,3579078210303484485654),(543,117659959418999),(544,1099010265910542536),(545,70376462540859),(546,463918595744325646),(547,132496453001231),(548,15369420952),(550,563003285641371677),(551,125904550895649),(552,576514084792041504),(553,70377133752427),(556,68727396507755),(564,118211795427475),(566,8412728726838752960706),(567,1090000867967975594),(568,16242262243),(569,15705358563),(570,972895730905047175),(571,4612194960923368357905),(579,72846193360507697175789762),(580,9298001285247925452954),(581,4353895526037841174575),(584,1139542662556877013),(585,7158178969948368552070),(587,1040449725516800150),(595,7895990152011029422112),(596,138550679920694),(597,1135039063399416012),(599,107212048482320),(601,623994323983012571395736059946),(602,562985691509030944),(605,783669768019501082),(607,9003105609687802462407),(612,409860003831472150),(614,85771571175457),(617,117661972979867),(620,1139542662825083061),(621,1135039063399415980),(622,1008889881629548569),(623,1080994218401956012),(636,3210089288933306523673),(640,123708548259985),(641,9335079445720152088721),(642,576496489585647633),(643,16376553667),(644,8265136759850902552728),(649,36876591452328370083913778),(650,9335147001362890719400),(651,1139544312159985846),(659,1026942225236975816),(662,1139544312562589917),(666,73753441109525380510212277),(667,626470204061682465020520759490),(674,15053079155181659799606),(675,8633923006042299809964),(678,4501487489178541875226),(683,4612194978517702271008),(692,4612235521361185693788),(694,292759817121046542),(696,7896026211590749806606),(698,73450582433796920188559538),(709,963883582169399346),(710,47153420019107173469782047),(711,8855364939789139042336),(713,1067478468093370536),(714,562999986703786013),(715,1035951071812313184),(718,117659959230487),(719,563012083009683516),(720,4612194984014522097681),(721,8412728728487684751520),(722,123617277192009961460531234),(723,14462783344822954147894),(724,3219811),(725,133606032556210),(726,3350823),(727,80273610948638),(728,14647165200672710262850),(729,517963990832963606),(730,65425304322080),(733,1035908187906162790),(734,3285347),(735,3285357),(736,70376462573655),(739,1080944184179867760),(740,1008906376451637281),(741,702641815480746012),(742,1053941280395296874),(743,1859759),(744,15369625702),(745,9298239912798337851440),(747,3948040130970779901969),(749,391843406298734618),(750,8966090515553747280019),(757,316941969902793790093026131999),(768,684627416971264024),(776,128653062004760),(787,7600900817820719300686),(794,1035945572509343772),(802,837755294745616398),(803,563003285842886688),(804,58829174300702),(822,819735405792378934),(824,837749804301860922),(826,80273610948672),(827,9335079445721091948704),(828,128648162664478),(829,927821796849270862),(830,138546787516518),(831,963869287847886934),(832,436899747295928349),(833,1008886590141939808),(835,132506251698290),(838,1013428677374484683),(839,134706416476306),(840,3948067152569081397327),(842,1135006073687965820),(844,1089989871509561545),(848,70377133752379),(850,292759816382890001),(852,1139544311555866836),(853,128655075270710),(855,1013428126947156118),(856,67078129066049),(858,819713961355730998),(878,7600896307069098254368),(909,409875396927135769),(923,72543445221096600969805856),(942,6862837339606965542934),(962,9335147008512400982216),(970,5132051341127148592120926228308162),(971,1135007169977966695),(973,972895731307700371),(974,98412129607711),(975,1974318),(976,125355869692057),(977,8264979067335235330075),(978,8412692696941886718105),(979,977334450822586399),(980,1035930175721955355),(981,70376663769147),(982,1080943081916342302),(983,8412670175645416308881),(984,4787213233618450788608549353701516),(985,576522879072854048),(986,1080949679992873053),(987,7600896253739697168406),(988,12483256427),(989,409860003831472142),(990,8966158070098450620623),(992,481917598943272974),(993,6862670706971515273230),(994,123154966519841),(995,8965991420966902775942),(997,508942495175229478),(998,118211527385238),(1000,211686776753012753),(1003,15033122849),(1004,139104530088114),(1006,1085491219751624864),(1007,963850593868234838),(1009,1002758937318736161087940681743),(1013,16912957563),(1017,707150362641645626),(1018,1134987379708313724),(1019,626466576952123673864243265696),(1020,76472970819346635487969433),(1021,9335079445721964413122),(1022,16912441408),(1023,1080967825961844848),(1024,8412728724089973891266),(1026,1080977169931051089),(1027,16980418780),(1028,117659958960192),(1029,117659958960158),(1030,1135024766056366199),(1031,1040432131183337622),(1032,16980418748),(1033,16309330098),(1034,6752183951195412414550),(1035,14430003350),(1036,133055269232704),(1037,139104530219186),(1039,139104530268376),(1041,15704998011),(1042,1080992561818869790),(1043,1134992872366907451),(1044,4722875425365692899360),(1045,1089999759597133854),(1047,133048893849655),(1048,914297800740266066),(1049,4612167956919938048026),(1050,1035923583082487942),(1051,265729972281516046),(1052,138553498763357),(1053,68723839074333),(1055,517946946456313882),(1056,6494024117452704669832),(1057,4612235519711515525162),(1058,1035927975893524519),(1060,7969930299079226892424),(1061,12550840474),(1062,481917598876090382),(1063,88519276503100),(1065,1135007169910759478),(1066,531481384569921558),(1067,8154037410059590205548),(1068,64684246648837511576215634),(1070,4722875449006535221295),(1072,1139544862318485724),(1073,463901001410535438),(1074,126458199982199),(1075,8264789916147932979215),(1078,1085491220020134095),(1079,1080959577744744497),(1081,15369773271),(1083,1013428127551529110),(1084,563012083009585200),(1085,69520134534379144305860742),(1086,702630265642000443),(1088,1892398),(1089,8412728726839155589314),(1090,968389382498336903),(1091,1026944424662892738),(1092,1094478076094898330),(1093,837728358858350635),(1094,927841582420713487),(1095,4501487493026295537711),(1096,1139514620849135674),(1097,68917073725754515951714461),(1098,1080990366620901488),(1099,1067477914444718154),(1100,563012083009781840),(1101,8486326530506415587462),(1103,8892357587952331268290),(1104,1135040162575352020),(1105,1094477526070509718),(1106,123709555318944),(1108,1094477526070542490),(1109,7896026202244900970510),(1110,73450656274817511677329576),(1111,123709823721632),(1113,4612167954171159003215),(1114,68727396376667),(1115,3357573164031870754841),(1116,1026919682631098536),(1119,133605831188693),(1120,67624327675936),(1121,4538335941879778246681),(1124,16376332457),(1125,6715398548333900587023),(1127,131953878589552),(1128,131957099815024),(1131,8855450584058294812829),(1132,391830761847865369),(1133,1094498968359362743),(1134,1080983222009856096),(1135,7969961757748177854478),(1136,4722803380417381130272),(1137,562999986703556637),(1138,123709488251030),(1139,355801964828901393),(1141,563012083009732682),(1143,3357699267020460384281),(1144,8412728726838417309849),(1145,3948017612972643049501),(1146,4501487493027436552234),(1147,134702725243050),(1148,4722929486155488100384),(1149,66496823744058005491163275),(1150,436866758121570326),(1152,1099011914909311159),(1153,85214298890262),(1154,65289927034748691030958154),(1155,1099011914909532372),(1156,481935193277063182),(1157,360331405596942367),(1159,61057026490673648194666635),(1160,8966176068551893532811),(1161,4501442453732627988506),(1162,819754099772031030),(1163,38690238463189494440665179),(1165,355801414670401553),(1166,391848903789723673),(1168,126998894862351),(1170,53199119357155448965939336),(1172,70377133752411),(1173,1695790),(1174,15436898511),(1175,123160135016604),(1176,118761685926023),(1177,549489738181656602),(1179,932262717132292113),(1180,133605831155925),(1181,16242262139),(1182,69521204589670402503540930),(1183,78617229123606),(1184,133605830877365),(1185,4169450602749730758703),(1186,1013428127618302105),(1188,73753330469601033963888840),(1189,123709823836368),(1190,8522972284932885807136),(1191,56221765636780341953028118),(1192,133055269953655),(1193,119311374639250),(1194,72543851207124649225347272),(1195,1139544860908757149),(1196,4612235510914348630090),(1197,130307229155533),(1198,3357699264821437128733),(1199,1013430876330262673),(1201,1094478076094660755),(1203,4722929486155488100432),(1204,133604757168309),(1205,139104530301148),(1207,819734305005428752),(1208,3948013091778883608607),(1211,133605830910133),(1212,7600761188635789377614),(1213,1026940026213728402),(1214,1089994819311886537),(1215,576496490458095641),(1217,508950193568473105),(1220,76473561160204537420161218),(1221,1040450275608510671),(1222,103366643761299),(1223,76473524289237686672859340),(1224,133605831123122),(1226,1103514415696314544),(1227,15369650290),(1230,8633918497494601515146),(1231,1053958323832209555),(1233,972895731106586825),(1236,1139544862049927341),(1237,409845160357371918),(1239,9335151511563212128460),(1240,138554707157193),(1241,4612167953620597465117),(1243,123157785034785),(1244,7933036814230610911367),(1245,9298249011818089128152),(1246,391843406298734606),(1247,123708816728209),(1248,1053965466362183771),(1249,72540161344831919896117277),(1250,1135011021960126620),(1251,1040449725516931207),(1252,1094507216106168533),(1255,16242319483),(1256,1139544860908806301),(1257,1089999766509543502),(1258,118761685827607),(1261,576525630670856271),(1262,481935193277063238),(1263,576527830432210975),(1264,133055337062601),(1267,968391031765778567),(1269,8966176069101918019757),(1270,9335079443521531822237),(1272,1089989871509602502),(1274,1080990362393010288),(1275,1139544311555875029),(1276,972895730301067417),(1277,1139544311555596466),(1278,62871706699349633019265160),(1280,508960090113040416),(1282,1040450275608019079),(1283,914333540640178315),(1285,1058449279075721355),(1286,4169428079254035374094),(1287,8892393620597372199057),(1289,133055337078985),(1290,1089998117913944265),(1293,508960090381475872),(1294,481918149437308975),(1295,972895730502393991),(1296,1139544862318362829),(1298,1026940026482163906),(1299,1022419930287661190),(1301,1135040163179331785),(1303,70126220951342823417389230),(1304,1139539913106481325),(1306,8486511180284925698087),(1307,128656685883470),(1308,1053939631262097546),(1309,968376736504135827),(1310,564568668145920500156685615261),(1311,1139539913106366621),(1312,4722659249833927499793),(1314,1035947225669755014),(1315,1139544311555645623),(1316,68727396507707),(1317,1139531665762648237),(1318,79170139185167),(1319,113259361722383),(1320,138544975421470),(1321,4722875446807444709393),(1325,113253993013263),(1326,508942496047685664),(1327,508942495175196686),(1329,15033565217),(1330,1008889889078911009),(1332,117659958960218),(1335,355820107844632593),(1336,98967590600734),(1338,98967590600794),(1339,98967590600768),(1340,6899893027719043416128),(1345,1035945575864393792),(1346,12550840490),(1347,121510397894802),(1350,1022384192871030826),(1352,1094498968695095446),(1354,73450730012249808406995078),(1355,968374537145409671),(1356,15101255875),(1357,9335083948771232022684),(1358,1974499),(1359,9298172441827256565916),(1360,139104530301116),(1362,9335151511563211866284),(1364,1099011912359174291),(1366,7969961829223346929810),(1367,6494042137350181625991),(1368,8412728724089973784721),(1369,76473265980763713637466300),(1370,117658012803102),(1371,16912441374),(1372,1013431425616011294),(1374,65289410570967669760229521),(1375,16241352734),(1376,1085497266528657584),(1378,111612913737874),(1380,1134992876326101023),(1384,72846193360509896266252482),(1386,9298212923638247186507),(1389,941344690761965702),(1391,129204831051806),(1392,4722875449006535221265),(1393,4722929486155488034848),(1394,8855364996965891448886),(1395,508963939007725616),(1396,68917073721255315042222240),(1397,927803648799752230),(1398,72544182690003443488702478),(1399,436884901942657053),(1400,4612235521359776063548),(1402,62126769430560),(1403,76171181775508933567701024),(1404,1080994218401956011),(1406,73146875099735434166681735),(1407,8486470661086043488339),(1408,16174760059),(1409,133605830647955),(1410,8265069165717538734161),(1412,68917073748281861346967709),(1413,4612194984014454849553),(1414,846779546565165223),(1415,56826413428426639160983694),(1416,10470252679),(1417,124806650757288),(1418,8412557571359201657000),(1419,1139544310817661106),(1420,8412526040113757872262),(1421,9298240005716869087344),(1422,914334090999971996),(1423,623994928667391452268266717384),(1424,8855446074957014614063),(1425,68917073730263064254103705),(1426,4612194984015663161404),(1427,1012654900665982928595003260938),(1428,4612194984015327404061),(1429,43525498952222501857919007),(1430,1094478076094898346),(1431,6457018031068129869854),(1432,626466576952150699860255367362),(1433,15503015966),(1434,15235211436),(1435,1139513522210095258),(1436,810742502202212376),(1437,3357663238223441420305),(1438,846779546028318867),(1439,85772310036623),(1440,927840490828922958),(1441,8486430115490425069607),(1445,216198623187427345),(1446,15033663521),(1447,481918149437243418),(1449,3948017612972643278879),(1452,128655343706227),(1454,963853886832238615),(1455,1008905284121591904),(1457,133603750527158),(1458,963870386016215063),(1460,1035926881885814886),(1461,1425454),(1462,3947868970543292342289),(1463,1080949679992332315),(1465,4612194984015327404091),(1466,576522879072960559),(1467,1139544311555645621),(1470,576496490458112025),(1471,7932973744041330139274),(1472,12147941515),(1473,8265069139324829949967),(1474,9335147005211651268781),(1478,1876184),(1481,124806113878154),(1482,481939042305957930),(1483,76171182140358783877128334),(1485,846779545692635274),(1487,68723839295520),(1488,3357573159633824243729),(1489,76169927045596515364372512),(1490,8264573734020775796768),(1491,1013428677307007121),(1492,68917073725751215135105169),(1493,8412728714190879137937),(1494,4612194960923368349713),(1495,67707446794699912522235935),(1497,1094498968627724434),(1498,927843782115057696),(1500,139104530170044),(1501,66497856833787026402918545),(1503,8707655931444491026493),(1504,62126769438752),(1505,68917073743777711762563266),(1507,6863008500583537827867),(1508,66498483964537087903039633),(1509,4787193422950786419182440184782988),(1511,3947895998188370518033),(1512,1139544312159510685),(1514,123153557487675),(1516,138554572234864),(1517,851283145185796126),(1520,15704481822),(1522,355810211233259542),(1523,133056343752823),(1524,1080962878159519856),(1526,102262836568097),(1527,1099011914909302966),(1528,15704481856),(1529,8966135550998989988018),(1531,8255332416),(1532,17594266632214),(1533,3948040130970779901981),(1534,1026919682966642856),(1535,133053121749022),(1536,126456051982451),(1537,450657326354883521571874848799),(1540,128655343706142),(1541,128658296496230),(1543,8966144558197707735208),(1544,8855491099955487432747),(1546,138554169581598),(1548,927843781712404495),(1549,1053968764628787306),(1551,138548129783824),(1553,601711403128400909682379235528),(1554,9298212957727469461534),(1556,1080947480969617441),(1557,16241868923),(1558,10201341985),(1559,83569393803297),(1560,1035927980054863896),(1561,133051108515864),(1562,102266796204086),(1563,3210089279036695240729),(1564,837704717210738702),(1566,126458199466074),(1567,1135033564296872055),(1568,9298240005716868702286),(1571,62263037305837632534872095),(1574,3579060206901097914393),(1575,66800715464475091397607563),(1576,1135009369000501275),(1579,1080977166776877137),(1580,1090003066655006832),(1581,1089997567486255182),(1582,1040450275608486038),(1584,1035937327380496551),(1585,117655731068958),(1587,1080990368768385136),(1590,133055269232670),(1592,1134992876326101017),(1593,1080949682677350433),(1594,76170960549679793349034042),(1595,8486511180287073796192),(1596,1035941176207663182),(1600,680086977596620831),(1601,10469466139),(1604,73450729886136376067539078),(1605,648580475258544192),(1606,69521167570066619963170950),(1608,1080925489730166817),(1609,8966171588593846730898),(1610,626456299680560257235109888134),(1611,133054732394574),(1612,837749804301860987),(1613,12483256384),(1614,16241778811),(1615,74051429380895937810751580),(1616,657601420891791393),(1617,123159127375905),(1618,126450683093025),(1619,62871558931738411075223692),(1620,4390798024131817627662),(1621,126456051982426),(1622,15368724513),(1623,72540862402156670342135838),(1625,1089989321216409735),(1629,8590934134),(1630,70376932302903),(1631,5111761502068838984870571536777242),(1632,118761685377159),(1635,15771418688),(1639,4612194957623021518865),(1640,414381199000559647),(1641,8855491059272215289915),(1642,126456051982400),(1643,4501487489728901693519),(1646,50032074514459),(1648,6510297121),(1649,1053968768856678506),(1652,113259361976353),(1653,128657893703713),(1655,6419876808651683659807),(1656,8412683683695116361863),(1657,85767947296801),(1659,8891740514528763576351),(1661,8486322012609445634081),(1662,576514084792107040),(1663,65289927079803932852248712),(1665,107204598554649),(1668,83015275634714),(1669,1080977166776803358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a269c3a109a5 0x6421c84e108a6 0xf743a880370eaa 0x2a741278546806f) (w 0x93e116818509c2 0xa021eecbf70e0d 0x136445c4281853e 0x1de458681d1038a)) (q (w 0xacc5f444398336 0x66c21c84d7855e 0x14460cd87fe8873 0x1e44331813b1075) (w 0xac432087050872 0x316465d44398a22 0x40c08285c68a23 0x10e40e28b0c8b03))) (q (q (w 0x10e41348be88873 0x13c428844398336 0x228c3c787890ab2 0x10e627684390032) (w 0x1446133826b17d1 0x2fa22acc1410261 0x2df22c3c26904da 0x9841468663052e)) (q (w 0x642c381c50872 0x10e6137861d0e0a 0x161e07080e30b8d 0x1be22e2c13b17f1) (w 0x5ec10c45e799e6 0xfe45d3417b82fa 0x1d7c08086ea8433 0x17c629e8cba8bdf)))) (q (q (q (w 0x5a2fcc5891085 0x1ac10346258a72 0x7cc13d82c4840f 0x9ee102858300ea) (w 0x2af231cc32f13f9 0x235c1c1466982ba 0x1a260ac8a008707 0x24ec03a84eb192d)) (q (w 0x109c321813b1356 0x302321c55b047e 0x8416282ef052e 0x24ec11f8583021e) (w 0x116c1ee872b0ef6 0x8fc395877b0ff6 0x13b43594021813e 0x109c0af845e8183))) (q (q (w 0x861fa80208d47 0x1d82353c4eb1275 0x1994010845b0c86 0x1d40b4402187ba) (w 0x43c64b86650b06 0x8435383550f1e 0x30449d84e107ba 0x13f43c740219276)) (q (w 0x8fc2c184c50996 0x1a9c64b40c19276 0x843b6878f06b6 0x7ac2bf4169939e) (w 0x160c22880c10822 0x43c3b0823f1856 0x19940a48c9d16d6 0xf740b480210eda))))) (q (q (q (q (w 0x160c0b484508183 0x30420580210eda 0x140c3ab4021813e 0x2c60588b3e813f) (w 0x3384619809f0bd9 0x1d6411f8141028a 0x40c08e409f8e2a 0x1d7c2c187b28183)) (q (w 0xf74010855b139e 0x2afa087cc9d16d6 0x842ad83dd013e 0xf4c5004021821e) (w 0x43e3128cba813f 0x2120b4c0211975 0x50c30c41eb97ce 0x196a11fc65f0ece))) (q (q (w 0xf76616861509ba 0x187a265c20510f1 0x5a26ec6210aa2 0x154665d84fd8a76) (w 0x168a2adc0210109 0x168e07f89bf02c2 0x77e04a81df03a9 0x11b6400846d0921)) (q (w 0x89230fc4230655 0xcbc04542258846 0xcbe27e80848117 0x190e3c786b10e0d) (w 0x8f2332c4fd02d1 0x13f4398423d83a6 0x1ab60e481ec8d4f 0x193a021c0430521)))) (q (q (q (w 0x196a359c6631052 0x41447d46c194a2 0x1b4609a8b4d14c6 0x1daa376ccad0ec9) (w 0x1d9a383c805160a 0x24243b44729821e 0x1ce438682ee8e8f 0x1caa3a4c37d06e2)) (q (w 0xe6a395c4fd06ba 0x90c471439b971a 0x159457b424381f2 0x138c331474d89c6) (w 0x1d4e1558243129a 0x14fc3a982430cbd 0x1d4c121864e8ea7 0x138c38242438032))) (q (q (w 0x13a43814753898e 0x1d4e29f87010ea6 0x17aa3b0c53f198d 0x311c5b5476d881e) (w 0x14fc38084f109de 0x29e41588b2c8f17 0x1bfc1368269181e 0x6ec5468bb28f1f)) (q (w 0x16244448b2d0206 0x1e4e27e8231075e 0x1e662a382ad14ed 0x9b43cc82b10f25) (w 0x1e2c36a82310f1e 0x193c3a987610e06 0x150c1d7862d0d72 0x1cfa3a9c24309fa)))))) (q (q (q (q (q (w 0x17e447a876189de 0x119459681bb0b12 0x40c11883af1766 0x1e222fcc4fd1112) (w 0x2dac27185f915ea 0xac44f58b2d038a 0x1d345b545f989fa 0x1d4c00c85f909e2)) (q (w 0x2224239821a8bf3 0xebc31a82b113d6 0x90c2fc84fd0462 0x131c2db803a8437) (w 0x9042d884031266 0xd841b183d50762 0x16242288cfd1436 0x150c36386bb0a76))) (q (q (w 0x138c367803b881e 0x1b1400c83af10ca 0x1172120c5430436 0x6f21b0c15f0842) (w 0xd8e35e86bf1002 0x219418f84e90755 0x4a41a643ab875e 0xd841b183ab077e)) (q (w 0x2d941da83f902be 0x192c0c38589076e 0x1afa094c543075e 0x4c4490834d89de) (w 0x18a443282410252 0x150c1d7821b0c96 0xebc21f41298486 0xebc27188648437)))) (q (q (q (w 0x4c40af8b648483 0x132c3628355037a 0x1b3412086cf0076 0x219432584fd08d6) (w 0x150c35e86c9075e 0xebc2b8864a8077 0xec4bb8c0f0a86 0xebc27e821b16d6)) (q (w 0xd3201dc5430d92 0x219410d8b6b00ea 0x18a401d8543075e 0x22b201dc5430c96) (w 0x24044c8847f04da 0xebc27e8b350462 0x6b442588b88437 0x4a410d803a8483))) (q (q (w 0xee3a982430032 0x4a629f84ef0dcd 0x1b6c61b826f0c0d 0x2dac094864d0d6e) (w 0x150c29f86e709e2 0x9bc30c403b8076 0x14fc1d7886511de 0x4a661e853f0cbe)) (q (w 0x2daa10dc21f1439 0x26521b0c5f700c6 0x147c59681e117fa 0x26521d5c23102fe) (w 0x147c1d581e903c6 0x9b45a043ab8462 0x139c12783ab0763 0x8c454e8991113e))))) (q (q (q (q (w 0xeae272870d0e72 0x13542bf80230ae9 0xed611889910566 0x2ff4285820903b5) (w 0x2dac00c8b2d03c2 0x264437a87390e1a 0x9bc307851f0a92 0x8c40bf824f153a)) (q (w 0x2bc20edc4e509ce 0x76c14b82b1083a 0x1cf41da87430aa6 0x1bd41d5873509c2) (w 0x2a7428f852509ca 0x139c12783b10462 0x3841e841db89ca 0x228a127c2fb0726))) (q (q (w 0xc6217dc027004a 0x19521d5c0ab03ba 0x2daa1dac6330b8a 0x2fe432743b79052) (w 0x2c4c2d543d58586 0x22a40ee8241083b 0x90612481ad0462 0x64161812f0c9d)) (q (w 0x5dc16b88da8843 0x2cb418c843f82e6 0x1acc617865a8633 0x236a235c0190c9e) (w 0x2ac05783ab1726 0x90444440ab8016 0x3222120c23104ca 0x90458185cf092a)))) (q (q (q (w 0x8c400280ab04ca 0x2cb410282c08157 0x13ac260873f0dea 0x173c24a8b6b08e6) (w 0x8c413281db0032 0x152c1e78bb28583 0x8c428f82fb0156 0x1ccc4bc8742892b)) (q (w 0x41427785718566 0x5c46448b1901de 0x6b412080ab092a 0x236c1c382d704ca) (w 0xb0428f824d08fe 0x189c2b841718462 0x67c2798b2d1632 0x11fc126817103f2))) (q (q (w 0xb0446d851f070e 0x8c41328241035a 0x3d41da86f482e3 0xacc11882b10912) (w 0x23f443341f9830a 0xd4c3d7880108d6 0x13c02383c70842 0x101c588817d01ce)) (q (w 0x236c4c882d704de 0x13ac2778b6b08e6 0x31405581f909e6 0x122407a8187052e) (w 0x61415982310562 0x2ecc1358b1283f3 0x5c40fc80ab01ce 0xb06118824903b6))))))) (q (q (q (q (q (q (w 0x291c23984eb0259 0x31408282bf080e 0x3d412481db03f2 0x4b60b882c101be) (w 0x18042798141076d 0x19d42e385af0cf6 0x6416080df025a 0xa5c0b880ab03b6)) (q (w 0x193c3e885e2825b 0x20040dc8157058a 0x39c1e383530f5e 0x2eca15fc0c50032) (w 0x264423f82bf01be 0x2dac27a88db0a3e 0x3c48881cf08e6 0x22a421f804900a2))) (q (q (w 0x5c414b80ab025a 0x1bd2024c23103b6 0x2dac096c73f16ea 0x6402484f109de) (w 0x4b2024c1db052e 0x13bc649412d8032 0x2dac09684eb039f 0xec2096c0ab0462)) (q (w 0x38c124812d09e6 0x76c14b81f90092 0x2474398404982e2 0x42c096c6550c1e) (w 0x222407a81ef09e6 0x3bc18c80e301b6 0x2fca085c1710092 0x3bc118817f1726)))) (q (q (q (w 0x13ac5a0417f965a 0x8c40e741db8a8e 0x1bd20e7c0e30156 0x76c4f581cf025a) (w 0x38c085817f04d2 0x3bc07a831901b6 0x8c40b880491112 0x642a887308093)) (q (w 0x42e14681cb13a6 0x42c2778be70399 0x42e024828d0396 0x4b61778a25143d) (w 0x68c11c85350af9 0x2404554847302ee 0x5c649d80ef049a 0x8e20bfc91d0cc1))) (q (q (w 0x186a0b8c171055e 0x18fc2c1826b12fe 0xacc15a87030b9a 0x73e14b81710472) (w 0x69c30d817f0e9d 0x17340cd826b0e06 0x3bc0b88723038a 0x73c44480f5165a)) (q (w 0x247438141719276 0x36c3a7861b01ea 0x222418c866101c6 0x1cf20bfc93b01de) (w 0x7dc3c4807509ca 0x6340dd87030f96 0x2dac596817f1146 0x198449d81cf02e2))))) (q (q (q (q (w 0x5fe077831882e3 0x160c37c85e70585 0x66e13b87f3052e 0x160c14b840707a9) (w 0x69c15a8238834f 0x22a407a819b01b6 0x5c42af893b165a 0x173c0ea419b818a)) (q (w 0x24ec001818513f6 0x73e2e78bb2834f 0x9b4550847d0b25 0x24ec1448239034e) (w 0x73c4ce41a78336 0xc00280e3034e 0x107445c41a79276 0x18444bf86f8839f))) (q (q (w 0x157c15a85830c6e 0x73c135829702e2 0x69c0bf824903ba 0x5fe11c893b0336) (w 0x2cb454282b314e9 0x2dac12980488337 0x66c0dd8659031a 0x5fc45181ad0472)) (q (w 0x69e0b8855f1276 0x6840e7847313f5 0x5fc45181ad038a 0x66c0d382391276) (w 0x5fc45181ad0472 0x5c649d81710abe 0x5fe36a85610e05 0x30420cdc8c3036d)))) (q (q (q (w 0x5c441141a1840a 0x193c09c85e282e3 0x1d5a09cc4cd0c5a 0x157c67541a79382) (w 0x17d20dbc44b19c2 0x5040a2861b0a06 0x1c0c39187750cc2 0xe520e7c1b7034e)) (q (w 0x17b455885470426 0x1fcc0f085930c22 0x5040a285310a5e 0x19642be828f051a) (w 0x179c15a84270afe 0x157c38a87590df2 0x24ec0db81a7039e 0x8e44118277026a))) (q (q (w 0x75629e882e839f 0x263a0edc3770e91 0x1464641f985d2 0x94e1758988849b) (w 0x2552144c00510f5 0xb8c67842bf85ca 0xc660a083208583 0x26ea190c2d31279)) (q (w 0x20445594395971a 0xed663987368763 0xd721dbc2e51845 0x50c20043d58a76) (w 0x20616980808803 0xe0a20ec5991299 0x1b241b1438385ca 0x6065c6818086c7)))))) (q (q (q (q (q (w 0x32fa210c59b1975 0x2e3458f444b8472 0x8f6505823c88d7 0x94a162c0190589) (w 0xb9c160425385be 0xb7e17683b68583 0x1b321c1c2e90705 0xb0c5f843b790a6)) (q (w 0x14be2af87808913 0x14d639085610dad 0x154638a855f0e45 0x158615982af1625) (w 0x134c19e8af90525 0x127c2b0857d1542 0x14a440f88c908e6 0xebc11c893b1036))) (q (q (w 0x2a8224fc3d31046 0x1584177857d067a 0x128e29484a30942 0xebc2be84d3051d) (w 0x24ec11c88230a52 0x15841398858851f 0xe1c24f881b051e 0x8e40b8893b0b12)) (q (w 0x24ec3ec8823075e 0x2804362428f8472 0x1e5422d449f8d9e 0x157c31b457190da) (w 0xa5c24445758c7e 0x10ac0cb44898b06 0x28941f284891772 0xb6423984a3103e)))) (q (q (q (w 0x73c411881b0a52 0xdc4098239162e 0x73e49d8171051e 0x11f43bd80230af1) (w 0x334309428f88fe 0x5c411888228913 0x1be0378a0c82e3 0x128e32f853f0cad)) (q (w 0x164e1f280811295 0x1b9a2ccc93b0e51 0x18622cdc53f0252 0x5f22d5c73b09f2) (w 0x12fa0bec0e301c2 0x155436944bf8a56 0x17162078b528b6f 0x4340848041024d))) (q (q (w 0x1536080854c8213 0x15e22e6c18f0dd5 0x15043d545f99352 0x1d5c3b386c50dc2) (w 0x189e4b785f28c23 0x18d63ad818f0dcd 0x43218dc31b0f61 0x3144202467b808e)) (q (w 0x1ace65e864a880b 0x2b543b147238cbe 0x1cde3cb87868e53 0x21a3a4c5571955) (w 0x206c5dc896b03d2 0x4d40918b4c8e9b 0x1d5c3a387348e9f 0x1adc2a086e68e8f))))) (q (q (q (q (w 0x5360a6863c8ea7 0x1dee5dc81e912d5 0x1e2e07a815d1775 0x2df218cc3190c29) (w 0x32c21e478f853e 0x2cca3c9c6f90c12 0x195432c864d05aa 0x198c10685d885ab)) (q (w 0x1e9467f47958c9e 0x199c2aa87228f2f 0xc6436247238cb2 0x1e665c1865a8633) (w 0x1cfa3d8c40f0e85 0x1dba3d9c66300ea 0x1bea3dfc7570aaa 0x2da3e4c0190f1e))) (q (q (w 0xaac37740b781b2 0x21123e7c8270c56 0x85610a81950b6e 0x482298c53112ad) (w 0x1ec439941098212 0x2b4451088828b6f 0xf944ad47b1900e 0x1f4e11c89af0af2)) (q (w 0x1f560ca84ef1815 0x179c0a78ba70229 0x2bd45f88575026a 0x2c41a3411597e2) (w 0x8c1f281148163 0xf2208ac8d1084e 0x53e1d782791662 0x154428c87b10fa5)))) (q (q (q (w 0xd1e01081cf0472 0x15d63ac855f0ee9 0x13cc5b584e50229 0x45611c80210046) (w 0x1ec611c802112d6 0xbbc19084e303f1 0x15c422d83c9060e 0x15c41c683468ae3)) (q (w 0x45422d87b10672 0x8411c855107ca 0x14bc42241158aea 0x25ac11c4347832a) (w 0x1f545b5452f8042 0x73c11886ab09ea 0x23222b8c8230042 0xacc043852f0ae6))) (q (q (w 0x840e7822d0472 0x8e45dc85751046 0x13144a140878042 0x87c2c482568a5f) (w 0x73c41182310d56 0x1f5449542578042 0x1aac043802304ae 0x208c01081cf0462)) (q (w 0x69c51b8087813e 0x21c4684573822a 0x28dc08a81a709ce 0x21e08a81a7036e) (w 0x73c11883470d55 0x23421a3c8230042 0x6dc1a384e30ae6 0x4540d3808716d6)))))))) (q (q (q (q (q (q (q (w 0x13cc2728570810f 0x21e12b808709de 0x95e3ac85630dc9 0x326c22083d30d01) (w 0x1d5c31b834789d2 0x208c580840b0ac6 0x141c12b87fb13da 0xd1a2b8c0210a52)) (q (w 0x1b8441180210a52 0x2c0420585710c56 0x141c12b87fb13da 0xa1212bc0210a52) (w 0x8441182690972 0x95c17388c90a2a 0x2a8441184d10a52 0x12e448343478042))) (q (q (w 0x2a84411834707d2 0x95c17280210a52 0x26c53288c0868f 0xaec08b811b1936) (w 0xa5c0108515035e 0x66a08bc577065a 0x46e1f4806507ea 0x54609a81e702a1)) (q (w 0x54408d82c30c11 0xfd418b81170572 0x102c2c183fb061e 0xd1c14b825705ce) (w 0x326c4278676822f 0xc4428a82b9125e 0xcb408b881f1192 0x8429485070b06)))) (q (q (q (w 0x15dc14b825705ce 0xd6c37a4117868e 0x45c3f5411b8e0a 0x5461ad86ea822f) (w 0xa5c64d83dd1181 0x232444383f31772 0x141c4b58823099e 0x45c40380210a52)) (q (w 0x92428a419b8fd6 0x2ee4403819b03cf 0x8408b87eb0ef6 0xbfc1ac8418822f) (w 0x84c538419b99fa 0x2ca43114257841e 0xb9e5ff8cba8577 0xc3e0de837d0b45))) (q (q (w 0x4d41ee86530cba 0x139c331432d880e 0x198415584170b3e 0x199a1a3c4ed0cb2) (w 0x193c32e83470a06 0xcb45a686230ca6 0xfee139832c868f 0x64113822d05cd)) (q (w 0x89c3d0828c844f 0x2f6c2768c150cba 0xcb41a3818507f6 0x139c5978b96844f) (w 0x71402e81ed167a 0xde4113825714e2 0xfec5ed84ed026a 0x2e406041ed868e))))) (q (q (q (q (w 0x89e29285688183 0x20ac0dd8649096d 0x195432f88f71276 0x13cc2788aa516ee) (w 0x13b433081850b9e 0x24920c2cbdb09ce 0x2cf42d7807b0052 0xde40c2825714e2)) (q (w 0xfec1a38bdb03da 0xe0a03dc135065a 0x220c1b88ab10702 0x32ea0c2c9bf15d2) (w 0x7042b641ed8946 0x1fc03e8b6b0bb2 0x11cc291407d80d2 0x1fe1198393049e))) (q (q (w 0x19743fd80ff1849 0x2f8441842578ca6 0xf241a983870cb2 0x1aca173c4eb0816) (w 0x95c33380490b22 0xb9c17a87fb1572 0x13ac5b586630cbe 0x197427984e509de)) (q (w 0x197440083450ca6 0x1f432642578ca6 0xd14024807f0c9e 0x13bc32f407d8cc2) (w 0x1f4325854105cf 0xafc12b407d89d6 0x1f6011807d07ca 0x207c2a78c9f0ccd)))) (q (q (q (w 0x16242c2840b0942 0xaec33342579666 0x194c32e87fb01fe 0x95a15dc64f0816) (w 0x128c59982bb07ea 0x270a03ec66300fa 0x188c3fd86670816 0x193c32e865301fe)) (q (w 0x15a12bcb3309c6 0x32ea15dc66300fa 0x86420342bf9572 0x202196c135099a) (w 0x2121a3c3e50fba 0x95c32f8ab90c4a 0x2ae424381ec86f3 0x95c22b850d0d0e))) (q (q (w 0x7b632e865306f2 0xde42868687057d 0x95c0f683470946 0x2ae433383790576) (w 0x7b6329865d0ff6 0x95e2f984450bd1 0xaee0f181e50afd 0x7945508021065d)) (q (w 0x6421942bf83c6 0xafe0fe82bf0dee 0x21431282c70e01 0x118409a80210032) (w 0x27c43fd830705ee 0x2a8415f83af04f2 0x78c0f2818703fa 0x3ca15dc2bb083e)))))) (q (q (q (q (q (w 0x1bfc3fd424b8496 0x18c43fd42bf8de6 0x1fea1a3c4270c76 0x14a446443798942) (w 0x18cc14e86f48707 0xfee0e0873c87eb 0x177a20bc04b0685 0x1b0a20cc6b9028a)) (q (w 0xe0c28a4433978e 0x1ccc2898740890f 0x190225bc0210e62 0x12ea289c6630276) (w 0x13f45f381bf09e2 0x12da0e6c1cd18da 0x13bc0f544b78d4e 0x87c49d81cd096e))) (q (q (w 0x17e4292868f11ca 0xa4407a898d1462 0x15fc0f0828d04c2 0x840f541cd8566) (w 0xf1405841eb89de 0x61c0f58309029e 0xa3420f8399044a 0x784159898d0522)) (q (w 0x1c42058c1cd084e 0x53c38a81eb8e56 0xe6405884551002 0x640c381e1131a) (w 0x2c60e6841f0566 0xa24347814f0711 0x61c00c81cd0042 0x2c42bd84f30a96)))) (q (q (q (w 0x42a144c4ef0566 0xeac130868f029e 0x2c42bd854b0512 0xd140e682b3030e) (w 0x72c11e83288163 0x42e159822509a2 0x10444382bb0d59 0xacc1128187001e)) (q (w 0x2cf40e28291020e 0x73421382b309ea 0x13d2020c0b10216 0x2e6c1488047161e) (w 0x2c402081e503c2 0xacc0e684270216 0x11e4418a148083 0x1fec02383d50e61))) (q (q (w 0x61c39987410e1a 0x641ea410b844a 0x1bdc2538750829f 0x104278814f037e) (w 0x53c00b8642829f 0xcbc3a2414f8042 0x2f920a7c021029e 0xf9c0628653080e)) (q (w 0x8f616988170d3e 0x53c11e80470ff5 0x2c402084f10216 0x109c1128019030e) (w 0x227c5604041839a 0x7aa058c41f0ff6 0xaec058871505a6 0x10426a83b90a96))))) (q (q (q (q (w 0xacc00c8187039a 0x2ac0f083728083 0x10459680ef1112 0xb8438240418566) (w 0x42e0028a948163 0x79a0a7c50d1455 0x7365dc8383171a 0x7861c683e10799)) (q (w 0x79e0e082471975 0x198a0f5c77b0399 0x89638285f7028a 0x1c0211ec4190c95) (w 0x1bdc29f824789de 0xaee0b18ba68513 0x32ea170c2890ab5 0xd1402484eb02fe))) (q (q (w 0xa2617082890032 0x77a170c101077d 0x1244a841df9472 0x1242ad4309868a) (w 0x198a184c309068a 0x82194c5f700d6 0x34c3c3417182e2 0x17bc48e861c86e7)) (q (w 0x45c04243898cc6 0x2121e2c3090757 0x152c23081350b36 0x2423f852b1002) (w 0xf56032811709de 0x13bc27584730a39 0xf86002839707aa 0xb941f784e50881)))) (q (q (q (w 0xf561ea84ef07c2 0xeaa1f0c00515f9 0xf561ea84ef17ce 0xf5420cc3e508e9) (w 0xf12184c4190612 0x166c03243d597ce 0x115600c82c68833 0x129e0f784e510de)) (q (w 0x13bc1ea80e31965 0xf1457a8c6687ab 0x2efa1e2c4ef09ca 0x12de16382c303fa) (w 0x1ebc03089b90666 0x75c1a88007144a 0x38c4f3804909d6 0x9b41ea83c508ea))) (q (q (w 0x24001834504d2 0x129c0f784e50032 0x75e5cf876e80c3 0x186279806116d5) (w 0x103c384826d0e99 0x250466e89130816 0x1b5437c84eb08e6 0xd142c486250092)) (q (w 0x1c0418486fb0dfe 0x38c442838709de 0xcce1d580610512 0x11cc19984951965) (w 0xa2407184ef09d6 0x9bc1ee406180c2 0x18618480610513 0x5c2184c7c30cc1))))))) (q (q (q (q (q (q (w 0x814573433389c2 0xf165ea86e086a3 0x9021eac4eb02e1 0x236c5d980b3015e) (w 0x155431044958462 0x4ec31d44a78c26 0x117411181ed0dfe 0x4e409a850108c2)) (q (w 0x88e5a6840707ce 0x88a227c44f0dfd 0x118225dc40701be 0xfc09c44fd826a) (w 0x172a01fc407169a 0x18fa28ec6750276 0x153c21b849b1132 0xd541d483a10882))) (q (q (w 0x3442808461153e 0x18c42818ac9026a 0x188c2668407089e 0x1665a680590c82) (w 0x18ca00ec3d30039 0x2c8c22e43a99402 0x333c331443788be 0x148e011845c899b)) (q (w 0x152e1aa894b0e0d 0x8a2b4c3e508c1 0x150c01b856d89ca 0x15c629e801704a2) (w 0x335a2b9ccd10cbd 0x2b41c38cab081e 0x1e1c2708a9d19c6 0x14f400b858903d6)))) (q (q (q (w 0x1d9c272873b04ee 0x15c42a180371296 0x2b62a084e304a2 0x1e1c655840f0039) (w 0x14f400b83df0f0a 0x252c3b380ad07d2 0x9442b88543006e 0xfb467d854109c6)) (q (w 0xdc4a58767015a 0x138c12885710a86 0x94467d401d8a82 0x15d61c68320815b) (w 0xdee1f2889f06f6 0xf7e17283df0ae9 0x1c022bac9a30641 0x103c228854102b6))) (q (q (w 0x15c42c281eb0f0e 0x189c1bd876706aa 0x5c27283df0412 0x742a180370a7a) (w 0x1504128871f0ee6 0x2b417f415b89c6 0x16140ad83d307da 0x741bd876706aa)) (q (w 0x13942a087730e3e 0xdc29e801709c6 0x138c65582510a86 0x165431e401d84a2) (w 0x197c3c78c30815b 0xe1c056815f0e02 0x16144a5845d0aea 0x8c0f587871956))))) (q (q (q (q (w 0x14f400b8543006e 0x15ca056c54104a2 0x1e1c6558767081e 0x150c01b802303d6) (w 0x14f400b8541015a 0x329421e415b84a2 0xe1c1e680c50cbe 0x150c01b8cab02b6)) (q (w 0x150412880ad0ece 0xf4c4b38caa815b 0x1cec00e889506b6 0x2b41f287670b0a) (w 0x15041288543006e 0x15041f2823e82b7 0x9442a1803707da 0x147c1248236847f))) (q (q (w 0x133c23982378066 0x1cdc4b58bb90a52 0x8c0568a2502b6 0x14f400b8543006e) (w 0x1c7c3b9825104ee 0x14a411b40ad8a82 0x8de4968bee82b7 0x5c29480ad04ee)) (q (w 0x5a21ec2510a7a 0x94413b853d046e 0x23e43b34237815a 0x8fe1e983e5047e) (w 0x16242c288571785 0x1e1c056871f0ee6 0x14ac2928541087a 0x15c629e8017046e)))) (q (q (q (w 0x32ac2b889170ecd 0x1e1c11b852504a2 0x16142c48541087a 0x131c2758ce2846f) (w 0x2b400e8895046e 0x9442a0843d0f0e 0x32ac21e8787047e 0x150c01b85410b0a)) (q (w 0x8342fd401d84a2 0x16145cf82c70f22 0x8de23b85d4815b 0x19d20adc15b1771) (w 0x8fe3fa85c701a6 0xf22163c5570df1 0x12fc1e443f187e2 0x61221eca2505de))) (q (q (w 0x5c2ad418582c2 0x142c2a483b8802f 0x645be43b989aa 0x226424d854e897f) (w 0x154c00c856b0a4a 0x1a6a285c2ab098e 0x4fc3e8452589e2 0x6142ea45498bc6)) (q (w 0x15ae26e8cba8ab7 0x116c568838d0ae9 0x15b62b6857190da 0x15c400c86250ad5) (w 0x18641f2860d0c2e 0x2040118a2a8ad7 0x138c27283e50ad6 0x185c271856c8ad7)))))) (q (q (q (q (q (w 0x17fa2b6c3e50c1a 0x139c301813517ca 0x1a643078315018a 0xf94568856d0ff6) (w 0x24142b5860d0c2e 0x183c270861b063e 0x184c3fd840b0d32 0x185c1f28ad10042)) (q (w 0x15ce2b6856b0c1a 0x17f430382b50afd 0x12c407c8101098a 0x186c233831f025e) (w 0x4d4309802109c2 0x5c3068617062a 0x17fc03686190ada 0x183c22d83810baa))) (q (q (w 0x15ac2b9841f10da 0x5a07cc4e307ca 0xde440f43158a46 0x109c22e437983d6) (w 0x101c0a9845c8703 0xf943068617026a 0x5c00c8210883f 0x12c614f841c8423)) (q (w 0x182407c861d0c42 0x84429c8619083e 0x2db43014523802e 0x187410685ff09e2) (w 0x28fc30d860901f2 0x185c0c284270baa 0x9b41348b390c1a 0x17f414e841c8ad7)))) (q (q (q (w 0x186420f85230ad6 0x84429e85390c0a 0x5c30480f90c3a 0x5142ad42118c0e) (w 0x18243068617080e 0x185c1bc441d8bfe 0x107e1f282110c1a 0x81420f84b50c41)) (q (w 0x181c30484f10c06 0x107e07c861d083a 0x148e4a5840b19a1 0x3141b883cd070e) (w 0x184c5d084c90baa 0xf9420e86070bfe 0x2ac411b455b9256 0x8c0f5845b0c42))) (q (q (w 0x183430b82df0ab6 0x187420e86070c12 0x84420f83e501f2 0x32ec2778c308423) (w 0x129c01183450092 0x186a11bc2110032 0x3e430e859f09d2 0x43c30c441d8816)) (q (w 0x13743108019083a 0x189402b410f846e 0x129c11b81530c32 0x188408782ab0bfa) (w 0x3e430e860d0c2e 0x18941ae410f8c12 0x6400b80470c32 0x185c30687fb0846))))) (q (q (q (q (w 0x187a023c10f0c26 0x59400189b909d6 0x21dc3fb804901ca 0x8c1a2836b0bba) (w 0x108c21387fb008e 0xf943068617021e 0xf940f580478422 0x287c1268600821f)) (q (w 0xe1427684e91416 0xad42bf895b09be 0x185c5e18ab102ca 0x117422d80f90c1a) (w 0x844020804707ca 0x183430b8536846f 0xba4172804701f2 0xd74309424d846e))) (q (q (w 0x934274849086d7 0x8de1f280f9046e 0x75400b801906d5 0x43e08782370c0a) (w 0x2ac41c684e90ae9 0x116c306861706e2 0xd2a0eac04707ca 0x180c30c8a530906)) (q (w 0x8de03684ed09d2 0x12440087bd1861 0xf9430686170c1e 0x75411b85d4849b) (w 0x3e430e85ff0032 0x129c042824d06aa 0xf94023845b021e 0x142c2fe41d58422)))) (q (q (q (w 0x18743068617030a 0x43c310860901f2 0xf94023845b06aa 0x1752108c1d50c36) (w 0x186c263821115c2 0x6407c861d03aa 0x116c1aa86210c12 0x7561f28047021e)) (q (w 0x6142fe82ab1299 0x13a430d85a10baa 0x2140ea86250c32 0x116c22e8355026a) (w 0x182400c860d0c2e 0x129c31080f90c3a 0x11e1f28047021e 0x3e603688df0361))) (q (q (w 0x43e19b8a130709 0x18520eac8651975 0xa1400b4211985e 0x4ae0958016846f) (w 0x9362ef806d0d7d 0x11a01ec1010079 0x11c2ce42858196 0x2e5453a42ab8196)) (q (w 0xf94190436b9682 0x107616b82dd0643 0x25aa20fc7d9002d 0xa145ae44238046) (w 0x120e4a786c2850b 0x140e787c71275 0x42c00b44a78016 0x206425d86b88217))))))))) (q (q (q (q (q (q (q (q (w 0x193c07b850d107e 0x1bcc2818709054a 0x2d342038139089e 0x9bc20342a58c5a) (w 0x2e9c01180d089bb 0x13741fc880909bf 0x4d415280170a17 0x2d342038139089e)) (q (w 0xf9c26f42a58de6 0x14de00c86a089bf 0x1bcc2818709054a 0x2d342038139089e) (w 0x194c26f8ab4854b 0x4ec02c455b826a 0x4e4227855b07f2 0x142a02ccb4d080e))) (q (q (w 0x113c09a80590de6 0x1665a684070272 0x140c56489290bcd 0x16422786f30a17) (w 0x645a68139080e 0x15ae00c89288ab7 0x156c09d86310a15 0x4e42038059089e)) (q (w 0x32ea285c019169a 0x113c3298503156e 0x2d3409c840700b2 0x188202cc50b0032) (w 0x1cf2227c61b0aa6 0x1e02285c7430aa6 0x640ea45538aa6 0x10be00c842e83ab)))) (q (q (q (w 0x1c12152c2a50da9 0x55426643898712 0x193c33385d90c9a 0x6427f44cd8bfe) (w 0x1b3c09b864089ff 0x5042ea455b8ebe 0x5142ff456d8bb2 0x243a0aac56d02aa)) (q (w 0x642f8456d80ee 0x15de43c85fa8ae7 0x5a116c22d002d 0x148400b451f8a3e) (w 0x160e3e380168a43 0x5a238c50d08e1 0x14341cc451b8a36 0xbfe00c82fe8733))) (q (q (w 0x5a2c2c01919f9 0xe3400b45298a52 0xe461c88016871b 0x5a1c9c393002d) (w 0x642b745198a32 0x13ee00c84fa8adf 0x5a228c01908a1 0x14ac00b42318462)) (q (w 0x8d611a80168a57 0xb0a119c233002d 0x143440c42c38032 0x165628688a08b23) (w 0x5a2cdc8db002d 0x6447045a39222 0x17564b580168b97 0x5a2eec8a3002d))))) (q (q (q (q (w 0x14344f841f983f2 0x17c64e480168bcf 0x277a2fcc9f7002d 0x644ed45fd8032) (w 0x180e45f80168bff 0x285230dc991002d 0x14344d8461f8a1a 0x18de2868a128c4b)) (q (w 0x5a31dc907002d 0x143434c439d873a 0x110e00c84428c7f 0x2782321c939002d) (w 0x14340c046498a1a 0x19de4bb80168303 0x5a1cac50d0729 0x258c00b46879522))) (q (q (w 0x1a6e40d80168d33 0x5a2e0c0190b81 0x2cb400b469f9202 0x1a9e55080168d43) (w 0x5a356c969002d 0x143423746b393d6 0x1bde5dc801688df 0x5a114c229002d)) (q (w 0x145c00b46ff9766 0x1c1e00c87aa8a2f 0x29022f5c0190bd5 0x64200472b8032) (w 0x1d062868be68803 0x25f23a2c50d18b5 0x322400b47858a1a 0xb7e16f80168f1f)))) (q (q (q (w 0x5a1cfc50d073d 0x68c00b40238046 0x3be07780168347 0x5a3d0cbd1002d) (w 0x2d8c00b47ab970a 0x11ae286846a8f63 0xcfa3dec8a9002d 0x1aa400b433f8a1a)) (q (w 0xce01980168d53 0x5a283c507002d 0x14b400b47c3903e 0x141600c85048a5b) (w 0x3ea3e3c50d1855 0x641ae40fb8032 0x114e00c845286bb 0x1db2197c50d065d))) (q (q (w 0x12400b476d8032 0x8628680208093 0x5a21fc43f002d 0x143404542418482) (w 0x6428685988117 0x1f4e286893a8b33 0x5a055c0ab002d 0x143434747d59026)) (q (w 0x1f664a080168d1f 0x5a127c24f002d 0x1f400b42fb85f6 0x1dee3bd801680fb) (w 0x5a0e6c1cd002d 0x121c00b45158a2a 0x14c62988016890f 0x5a3a6c74d002d)))))) (q (q (q (q (q (w 0x640cd43838706 0x6428686648337 0x1c8e00c87228ccb 0x31da308c0190c21) (w 0x1fc00b47db8032 0x56e0ad801680ff 0x32f23eec01915c5 0x10f400b47e18032)) (q (w 0xdee1bd8016887b 0x5a1f0c50d07c1 0x78400b41eb83d6 0x1f9600c885c83c3) (w 0x5a25bc019096d 0x640f347e797de 0xf7e1ef801683cf 0x5a224ac495002d))) (q (q (w 0x54a00cc0190a1a 0x15c400b41538a1a 0xde61bc801682d3 0x5a087c50d021d) (w 0x137c00b44238846 0x5e02c801689bf 0x193c36a89710e05 0x14e404240598df2)) (q (w 0x1a6424982908a1b 0x15c660080848927 0x16523f4c7e10b75 0x323f6c3cd071e) (w 0x48a109c213041e 0x1612052c0a5021a 0x564108410d8816 0x84629c870682b3)))) (q (q (q (w 0x16123f7c1bb08dd 0xc7423747f187a6 0xcbc01b446f8376 0x1b323f9c02107ca) (w 0x12a404247f58f82 0x1ae409d864a8fef 0x1b2418747ff8c52 0x17243ff81350d7a)) (q (w 0xaf60f182bc8b93 0x8f611e85c90d71 0x2ea22e4c6251125 0x584187462582c2) (w 0x11723ffc6c90d7a 0x300400c4803947a 0x1b3c1068bc0900b 0x1ae4106c23d09c6))) (q (q (w 0x204e40287ff0bbe 0x192a40bc59d0361 0x1b3c3ff85df175a 0x11b44a581d49033) (w 0x1ae440c86d3084e 0x1adc35e86c909de 0x1eec3614819822e 0x192c11e8819049a)) (q (w 0x22aa40cc7ff0d6e 0x8f435e86c90682 0x192c3ff824d1032 0x2b442f881689037) (w 0x206c40ec3e50046 0x206440986bd0d92 0x15fa40cc81909ca 0x1a8e15a86a30672))))) (q (q (q (q (w 0x21240dc3f908b9 0x64c01180370076 0x206413b8813047a 0x1b4c2aa86c90d7a) (w 0x2066361881b084e 0x64c12680231155 0x192c11e86bd0d92 0x6c41b1424d9026)) (q (w 0x11741f283ef0b3a 0x177c325823d049a 0x205a0d8c8190ffe 0x1af436486bf103a) (w 0x1ffc2ef864b047a 0x139440981b102be 0x192c11e8130849b 0x83416f8bc286c7))) (q (q (w 0x83635e86c907ca 0x177c106859d06c5 0x9340d886b902be 0x1ffc40984f31196) (w 0x27543e843638c96 0x115c277886505ea 0x1b24042836301fe 0x177c325823d0d7a)) (q (w 0x13cc34b81b10ffe 0xfbe21384a886c7 0xfbc106859d0d49 0x192c279869706c6) (w 0x1ae43ff85df1026 0x83612681b102be 0x192c11e83e501f1 0x1b3c10686bf06be)))) (q (q (q (w 0x205c3ff85df049a 0x6c40af820d0d7e 0x192c11e87ff0bbe 0x1354272842281f3) (w 0x9442a180370a7a 0x8361bf8a0e8363 0x2120d8c1b10031 0x326404241b7836e)) (q (w 0xd8e6508718849b 0xdfe004800f0026 0xbfa106c4a50419 0x320c41f43ef87a6) (w 0x14a454e87e688af 0x12a64118084894b 0x94435382b30949 0x1dea0d8c1b109aa))) (q (q (w 0x32943b344a58a5a 0x2400783628d2f 0x1e5e009879686c7 0x51e34181470029) (w 0x623f3c4eb0045 0x109c1ee47ff8a7a 0x4ec15f4813880e 0x7b44098501068e)) (q (w 0x2d3409c88130a02 0xd1e28686ca857f 0xd6c36784e30ae1 0x205e01087f30d8a) (w 0x206604284ef1801 0x205c35f84ef068d 0x8f41e982ff0042 0x1afa1a3c7f30d8a))))))) (q (q (q (q (q (q (w 0x1e4224fc23d093e 0x21f438447f38c8e 0x13c43b948178f9e 0x16cc34f86e48ee7) (w 0x33423f84790992 0x185c1e9867f0282 0x29dc1378b8d10e6 0x61c0c18a710eb2)) (q (w 0xfe45c645b38312 0x1f9c40346178892 0x842aa80870efe 0x16cc30b467f8eb2) (w 0x8433f863a8b67 0x185e176847f08f2 0x2da429c867f810a 0x60c2b586948eff))) (q (q (w 0x1f9e3ac8189030e 0x9bc1e981590c8d 0x1f9c29e86c90b2a 0x1d9453b847b05da) (w 0x61c0c186950b66 0x2da223dc7590312 0x6240c184e30fc2 0x1a7c3648617030e)) (q (w 0x11ee23f847908f6 0x1dfa10dc21b0fa9 0x86c0c48183030e 0x6240c18a77053e) (w 0x1dd45b586e5030e 0x11ec27384e109c6 0x61c0c481830d2a 0x2da4233836a8437)))) (q (q (q (w 0x60c0c484e309ca 0x13843ba81c1030e 0xa3a1b5c4e716d6 0x11e41b5863b09ca) (w 0xa3e10d82ed08fe 0x1b9440882b51535 0x16cc17682eb051e 0x334432e421b8436)) (q (w 0x11fc2bc840b0eb2 0x265c1c386e508fa 0xbae07183e0851f 0xbb65c683ed0891) (w 0x9bc39c88131435 0x14f429c86c90ba2 0x86c3bc85b30eca 0xa3c30b80850816))) (q (q (w 0x14e43b9428f900e 0x2dac10285d286d7 0x1a5414f821b0ef2 0x6240c18a77051e) (w 0xf8627686e5030e 0x16cc3b28b250eb1 0x1a5414f821b0ef2 0x6240c18a77051e)) (q (w 0xf843ba86e5030e 0xf862d986ec851f 0x6240c18af514ed 0xf8410d8779030e) (w 0x150c176874a8307 0x60c5b541878d92 0xdac34f81868307 0xa3c23f84790306))))) (q (q (q (q (w 0x128c04241838cfe 0x6266508682830f 0x21210dca6300f2 0x184073428f87aa) (w 0x81427d42ed815e 0xbb613782ec86d7 0x2144a584e500f9 0xb5c176880107aa)) (q (w 0x13bc32f850d0306 0x1e545e043e187aa 0x198c22d837102aa 0x193c1f083a110da) (w 0xf8617683c301be 0x1082173c53905cd 0xb9c32d864f07aa 0xb9e17683e1071a))) (q (q (w 0x199c210c2610d35 0x11cc2798b6b01a6 0x1394331864f09de 0x108623984208893) (w 0xe643de84490c99 0xf741928051009e 0x16bc17380df07c2 0xbb405783c308ea)) (q (w 0x12421084cc87c3 0x13bc32f84eb0a1a 0xbb427280df07aa 0x1ebc1a943d5868a) (w 0xf841ea842180f2 0x11d41e385af05ce 0x2bc16b82ed0786 0xe8c22042e78306)))) (q (q (q (w 0xd4c27787af06da 0xbb60c182d709ca 0x1e433a85590c01 0x2bc06282ed00d2) (w 0xbb606f83c308ea 0x6e406f815508a9 0xdb42a4860886db 0xbb427284f316d6)) (q (w 0xbb606f82e7018a 0x13945b58af50b0d 0x19d4300814109e6 0xf0c23a82e7015e) (w 0x12ac25b436d81be 0x1a3c22043d58d36 0x9b400683d50c7e 0x13bc23984e504d2))) (q (q (w 0x132436a43d58306 0xf5614a83d50df2 0x4d41f0c46107b9 0xc8c1a783d50893) (w 0x3140278045064a 0x37c1e182e7015e 0x144176836d04c2 0x1102027c2ed06da)) (q (w 0xb941d184e509de 0x2bc0278953072e 0xb9e0c18420809f 0xc0a176c15d11f5) (w 0x941cb82e509de 0x9602783c7015e 0x4c403585770651 0x1ae60a8084809f)))))) (q (q (q (q (q (w 0xc0e40b87cf0da9 0x1b342fa82070f01 0x8e404242078f12 0x13ac43289af064b) (w 0x2a1c01282e909de 0x139405783970746 0xd3e062875c8653 0x192c1b6c7e10cbd)) (q (w 0xca40438025072f 0x2121eac4ef09d6 0x13bc6008421810e 0x119e01284eb0652) (w 0x21427789370c4d 0x31408282ed08eb 0xca41ea84eb010e 0x2bc012800301ca))) (q (q (w 0x2143e8862688f3 0x271223dc4f316d6 0x2545038519135e 0x1141778b1d005e) (w 0x1e4173832300a2 0x11d40c182d70f5e 0x21c0628479012b 0xe3427283d509d6)) (q (w 0x39419483c708ce 0x11d605780250006 0xe3427280870129 0x11e63958626812b) (w 0x13e0dc804f040d 0x81e5b584790109 0x81c37d8c8b0e09 0x2dac14b82b5009e)))) (q (q (q (w 0x13c0218122809f 0x139404384ef09e6 0x1ebc0544043820a 0x3ac07680950086) (w 0xf1c16b80c508ea 0x119c1c683d509d6 0x9400180e50652 0x149a021c183015e)) (q (w 0xb9c02a815d194e 0x60c16b87af00f2 0x1440278290812b 0x21c277835309e6) (w 0xc443e1404f820a 0x13c19b82ef085a 0x60c16b838d09ca 0x13e1c68095127e))) (q (q (w 0x24bc27785290881 0x314021804f0862 0x13941ea84eb0786 0x39419483c708ce) (w 0x10e05780250006 0x13bc3a984c91955 0x31401283d50086 0x10e19484eb0842)) (q (w 0xc8c0228ca705dd 0x60c3d7807905ce 0x13e00e8752808b 0x10c09a804514c5) (w 0x2bc16b800301ca 0x119c1c683c7004a 0x3740ab40438652 0x2bc062847b028e))))) (q (q (q (q (w 0xf542758087004a 0x146194804309de 0xa5414681111621 0x150422084830a32) (w 0x14642204095810a 0x13243738903052a 0xb8c31c80950eb6 0x26e427981df0656)) (q (w 0x31400d801f09ca 0x13ac04383c3004a 0x1ebc02184ef07aa 0x119c1c682d700a2) (w 0x19b204ac1830652 0x9405780950fd2 0x10c27784eb010e 0x6c0bd40958652))) (q (q (w 0xcac19a8639012e 0xf1c057835309ca 0x1443d784eb0086 0xca4233838d05ae) (w 0x6e0c18095026a 0x2bc00d801f0435 0xcaa00dc4f3012a 0xe32021c3530d1a)) (q (w 0x45402188011032 0x20a021c18305ae 0x10c00f80e50576 0xf0c01280af09e6) (w 0x13ac00d8329078e 0x10e08a8084803f 0xc07280f108c1 0x6c0578025003e)))) (q (q (q (w 0x1172028c3290786 0x14440083a101e2 0x6c19483c305ae 0x9400f800301ca) (w 0x8a00dc183015e 0x313c091401f8732 0x60c0c2402580b6 0x16e174801e80a3)) (q (w 0x1fe2041c18305dd 0x60c3fd40958306 0x3ae0c187a4815f 0x227a078c1831001) (w 0x60c4a441118306 0x55e0c18886828f 0x420aec18311e1 0x60c00640118306))) (q (q (w 0x1e0c18006801b 0xfca0bdc1831449 0x60c4f641858306 0x81e0c18ab083bf) (w 0x2c5215dc18312f5 0x60c0c942e98306 0x3460c180d08327 0x2eaa0dec1830379)) (q (w 0x60c45c42ef8306 0xca60c18b088623 0x82207fc18301fd 0x60c01c42098306) (w 0xcae0c183408073 0x2ff219ac1830a05 0x60c3d743378306 0x62e0c1818a8683)))))))) (q (q (q (q (q (q (q (w 0x4b21ccc18308d9 0x60c28a412d8306 0xf1e0c184868787 0xc6a1eac1830e99) (w 0x60c187431b8306 0xfce0c1843c861f 0xdea216c1831785 0x60c21b437b8306)) (q (w 0x29e0c180a68863 0x5a21bcc18306f1 0x60c26f41698306 0x54e0c18152886f) (w 0x84a105c1830415 0x60c2e442138306 0x119e0c18624887b 0x1e5a236c1831005))) (q (q (w 0x13c41b341838306 0x5ec1d286a908ca 0x1da429487190a9e 0x1bdc353833d098a) (w 0x20c246860286cf 0x1b8438c83670942 0xd9e37b86a7067a 0xaea03dc07b0f89)) (q (w 0xf0452242bb8646 0xe962af87128647 0x2daa1e0c8eb0e59 0x14d416882cd111e) (w 0x3172232c6d7095a 0x194223ac98b0036 0x11e616682cb0266 0xb8616782cd05c1)))) (q (q (q (w 0x1c2c16682cb0265 0xb3c166895888f7 0x19442b182e088fb 0xb44165848a85c3) (w 0x1c5a23fc71d0a82 0x5140a485e5061e 0x1bc41648651002e 0xe943904483826a)) (q (w 0x1c2c277847e874b 0x11d223cc69d08f2 0x13b423c447f87ca 0x1cb21d2c085074a) (w 0x13c438e447d88fa 0xe9623c83a50a82 0x8c12fc25f1295 0x1c82165c2cd0596))) (q (q (w 0xccc042446588ca 0x1c7429f83a50d76 0x1aea23cc70f09c6 0x5ea199c3a50666) (w 0x121e29481eb1442 0xb3c16482cd07b6 0x1c4c23e84790e26 0x138423242cf8e2e)) (q (w 0x4444a543db89ce 0xd1430d802308cb 0x8c4270804908e6 0x11e419982cf07b6) (w 0xe9435d82c909c6 0xb2e1a282ca8593 0xf4c20781eb0e59 0xd6c0ac85cb08a2))))) (q (q (q (q (w 0x9bc01182cb0e2e 0xb2439287130de2 0xe9435d8049068a 0x5641eb85ca8597) (w 0x1c94378871706b6 0xf020acc60b0592 0x9bc59a81590082 0x1c84165870f092a)) (q (w 0xb2439282d1059a 0x5661d286bb0092 0x2142b085550e59 0x1a841d286bb04da) (w 0x1c3c24a853f0982 0x564274871d0e26 0x1c5a164c3a50d76 0x18bc1e983e5089a))) (q (q (w 0x1acc15883cf0e5a 0x9c0c582630f56 0x13b427486f1106a 0x9a413682c902b2) (w 0x2f92013c3a50d76 0x99406286510906 0x564276869d004e 0xe9435d82310092)) (q (w 0x566278869c804f 0x1c4c01382e10dad 0x9a131c021004f 0x9e38e82630a1a) (w 0x564328847b09de 0x9b41884027804e 0xcac1c2415984d2 0xcd404a86a308be)))) (q (q (q (w 0x154204ac427115e 0x31c593426389d2 0x81c4a542c9804e 0xb3601184868597) (w 0x562167c26d000d 0x3422168c1710396 0xebc30088150282 0x16bc33a86ff04de)) (q (w 0x41408180f5144e 0xab415882cf0462 0x83c55742e18d42 0xc460a08be4841f) (w 0x116a199c1410875 0x17e404143a5840e 0x5ca1e0c4cf097a 0x2dfc16083cd0726))) (q (q (w 0x42a0b9c2e301d6 0xf461c983d105ea 0x187439f83110e09 0x198c06584eb0cc6) (w 0x1b3c39381730c3a 0x74c01081d116d6 0x5c4d5417385a2 0x2dac33187b305a3)) (q (w 0x15fc15a864103a2 0x2f641e080230ebe 0x13ac39381730042 0x2ee1c780ba82e7) (w 0x18242f1813f0c9d 0x340c306415582aa 0x190c35441d18ca6 0x1dbc02885fa8623)))))) (q (q (q (q (q (w 0x199c6388143027e 0x13a411c413f8e5e 0xbfc2088c568783 0x1f8c5fc43d78b0a) (w 0x1aa21edc0270262 0x9a4167444d83f2 0xa3415a8106859f 0x26ac27587b2820f)) (q (w 0x190400b84ed16d6 0x5cc33182950b02 0xa5223cc0210ebe 0xc083429582e6) (w 0xa545ec8479000a 0x13ac468410782e6 0xad41688640852b 0x2f62168c6630522))) (q (q (w 0x8414a80230dee 0x11e414382d088f3 0x2dac5ec875f0f66 0x5cc14a810709da) (w 0x1c12083c8d10042 0x8720b9c297097e 0x1445b5876b0286 0x198c30e872709e2)) (q (w 0x246c09b85f70c82 0x198c30e81a30d9e 0x31406e84ef0e7e 0xfb461442878ebe) (w 0xa561e9840f0b0a 0x274461487b50b09 0x1e441e9852907da 0x1d7c1438a05052a)))) (q (q (q (w 0x281446e83450046 0x872143c761050e 0x1c141f686630292 0x33fa10ecb6b0ed6) (w 0x6d61f3815f036a 0x3fa14ac5db0ea1 0x27d404242d187ee 0x11e6275807e87ef)) (q (w 0x21223dc7070ebd 0x5cc34c447d97b2 0x1baa0b9c6630206 0x5ce3af81730e0e) (w 0x1d441f2846d0629 0xf9c1e644838a86 0x121e3a880d90726 0x1cfc03682250261))) (q (q (w 0x17dc33180d508da 0x120c0b9861d090e 0x1604375448b8026 0x117c19d811f08f6) (w 0x14245815d084a 0x120c0b9861d0172 0xcd423e415d8026 0x120c0b9861d02ba)) (q (w 0xb44218415d8026 0xe441d3852082e7 0x8cc009845f01e2 0x1d42168c15d0d9e) (w 0x4c168832911b2 0x1242f787050282 0x198c0ae86cf068a 0x17da168c01308da))))) (q (q (q (q (w 0x2ac2f7830f0226 0x198c00982d10e7e 0x18740ae86cf0e0a 0x5ce0b9846c85a3) (w 0x574367826f05a1 0xb4614b84be82bb 0xe9e375829f097d 0x1d42212c8950109)) (q (w 0x2fe439f80cd08f2 0x1874331875f1676 0x198c2f786eb0bee 0x5740b0815f026a) (w 0x6ec5378b6a819b 0x40c3de84390092 0x5842fb8705019a 0xb4424940cd82ba))) (q (q (w 0x2dac00980050206 0x17dc382861d0d4a 0x334367828502c2 0x10c6331815d02be) (w 0x1b3c21888b70dd5 0x4d40af861d019a 0x336331875f02ba 0x1c140aecb9f0dd5)) (q (w 0x5ce0af81728863 0x33222fcb3b0e7d 0xac409044798cca 0x40c05c815f0a22) (w 0xf9421e81bc8243 0x14142fb443d8026 0x48430e843d02c2 0x1d442c3889b02a6)))) (q (q (q (w 0x8bc21c8b6b08f2 0x4c00285650862 0x48638280cd0016 0x4c00281031929) (w 0xd84331422f8016 0xfdc33185ef09e2 0x1e4411780cd0042 0xe243a880510242)) (q (w 0x4843c8822f0026 0x8bc0af881a845f 0x4860908791084e 0x1874112801305dd) (w 0x1c1433181210282 0x4843ff86ce8243 0xd743af40cd819a 0xf943a841218a7a))) (q (q (w 0x8ec3af422f8cca 0x8433180cd16de 0x2c2c383cd070e 0x48436786650ea2) (w 0x8bc3cd83a50477 0x1d4409086cf0026 0x8ec22e41218cca 0x484066822f02ca)) (q (w 0x10b4473873e845f 0x8bc1f384690476 0x19943a881210bee 0x2dbc00987050a26) (w 0x117a090c663019a 0x1bac0318b6b09e6 0x3345b7875f0156 0x1b3a117c1210cc6))))))) (q (q (q (q (w 0xcd42fb822f12ba 0x198c320875f0026 0x3340908017090e 0xde43c8422f88fa) (w 0xfe41178c670486 0x19043af8013002e 0x48424383af019a 0x4de09b86ce845f)) (q (w 0x76618f81d91729 0x16e42de85bf02de 0x1b3c119841e8477 0x8ec1c580850a86) (w 0x1e442098415070e 0x2744d988f3077e 0x3343318b6f0c82 0x1e2418f88d10902))) (q (q (w 0x1cfc3af812109d2 0x1d44062810a813b 0x19043af871b17f2 0x1874090866316de) (w 0x8bc04e80cd18e6 0x319c1f2839c813b 0x272085c121112a 0x1d7c09b810b051e)) (q (w 0x198c320822f0c3a 0x93c1da410b819a 0x274085855b0156 0x198c066822f0c3a) (w 0x107c3f9409d8242 0x1c140a482330ebe 0xe4c04e876b0cc6 0x1d42066c39d07a6)))) (q (q (q (w 0x9bc30e80cd123a 0x233a066c6630e0a 0x42e0428107820e 0x16c205bc393016d) (w 0x9c07e4121804e 0x4de013819081fb 0xf62038c02700e1 0x9c0004191804e)) (q (w 0x9e013819a8003 0x19043da86810e09 0x43437b419b856a 0x43632387910336) (w 0x1ef20cdc0c50355 0x67463041ab85c2 0x320413283cf1136 0x8c43828b6b0282))) (q (w 0x198c39f84250872 0x8be44a810a833b 0x32c30e814317f1 0xbec21241438c3a) (w 0x477 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123615579857358102141861919),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,10469916705),(12,966771),(13,14161666199),(14,126451823632439),(15,8154429271061900673170),(16,1007731),(17,121510464962674),(18,507612241893141447603477659787),(19,123315045737123898165157920),(21,65289410570967669760229511),(24,896308694488260742),(25,139103389237362),(27,14362787926),(28,36723858606824665919647665611294736520),(29,4612221996816663003168),(30,3357663238224448053270),(31,13892812833),(32,1139534413333717165),(33,128657961705590),(34,524949145873950733104911097995),(35,123709487775768),(36,102816619053134),(39,1035930181091385399),(40,1013428126678753425),(43,68727664984177),(44,1053944571681456175),(45,8154429270511809306770),(48,13893034119),(49,211686776753045521),(50,14362820694),(51,435806883542358030672054009992),(53,138554169540638),(55,4169428079254035619857),(56,14942074387581001416719),(61,8264983614363827183646),(62,8855450586800764895262),(63,8634044614227690414194),(64,8486497688185728516296),(65,116561924391106),(66,999542),(67,15705235579),(69,1058460825155879027),(70,71334740848004539675189385),(71,138554170097787),(74,76472859999259607384170649),(78,131956496031856),(79,977343248056573984),(82,66497856892333821558620298),(83,1085491220019953824),(84,62871780292669494613074056),(85,102816619323506),(86,76171181721460790237028384),(87,1139534415615557826),(88,72540862402179761428758575),(91,64986330538815023928729714),(93,64987621918987124745617555),(96,56826413324833400894414988),(97,995394484165582994),(102,8855261394934149546010),(103,819738700904136727),(104,1013430875457790097),(105,4612194960923368480800),(117,977399330331181209),(119,846779546564911218),(120,1013426478418354370),(124,123707273224246),(125,8188125271),(126,14942272545964605792262),(127,1013431425616593053),(131,131955824746608),(132,66497856892333821558685842),(133,131955824705648),(134,594267740345411621161961979936),(135,72543703606147162779549811),(136,1085491219483205826),(137,355820106770759697),(138,128657961705595),(139,1523835),(141,1080977166776803392),(144,1787984033285242952),(146,1925166),(148,8486466109653431836704),(149,37783138157505163148353567),(150,7933054826979316392071),(151,17594266632206),(152,17594266599438),(153,355825057190502431),(155,255045873156951779398740230154),(156,10470162465),(158,436899193714614286),(159,1135025311919120409),(161,72541157491532646456746010),(163,9003092098339768557768),(165,83015275634702),(166,1035927980323299356),(167,1135039611745673331),(168,8855274878243026100282),(169,69823768112991732306780275),(170,10201727009),(171,123709622419650),(172,12282331307),(173,76472897009856740022730866),(174,8855274893638269149216),(180,596756620472206877527929012338),(183,194621209362531),(184,15704973435),(185,1013423728632242329),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,119311441690818),(190,7932973750639742083210),(191,128655343706176),(192,76171182108823694370996339),(193,64987289796530653948436616),(194,119310703411353),(195,126458199490590),(196,1008886590141939745),(197,98967590600871),(199,3357663238224448061471),(200,15052993577442018426905),(201,8302030242499421012125),(203,9335151502765642449052),(204,10847144912192706764806),(205,8855117260502270861344),(206,39881505362611400406301083327282413593),(208,72544183090809514660061227),(209,8523364138790316728434),(210,355810211233259546),(211,128657893843040),(212,1035927981128999046),(213,842273747042017394),(216,139104395567159),(218,8302003200008452776083),(219,128650780090401),(220,131951059410991),(222,1013424278388080797),(223,14362001441),(227,4169401058206027358240),(230,1139531666500714610),(231,15704932475),(232,13087473697),(234,126458199982202),(235,9298167872247065698336),(236,7383104141735320859482717524975692),(237,1013426478417846350),(239,1139532215182966941),(240,968391028141899890),(243,309521886006739313103517122607),(245,139102986633330),(246,123709890822174),(252,9335133493865563725938),(259,1013426478418247825),(260,1085484072456175761),(261,8892344074953217540253),(262,1085497266058666129),(263,6457139642003507781767),(264,63228831555643),(265,810745251450986635),(266,9298194941127722131495),(268,1013423726350508177),(269,8265073670418691309601),(270,594278926709736253162429218895),(272,950361788171845811),(273,118207970197537),(274,131951059927073),(275,9039467613148895076444),(276,1139534962821079154),(278,102816485367922),(279,1080990368836010096),(280,102816619585650),(281,100617327632498),(282,102816350888050),(283,1139539913509093490),(284,16913350779),(285,594280739434256761821068148848),(286,12214255649),(287,623994320736079376242646048800),(288,842273745968218226),(291,13892370496),(293,7969808679346279465096),(294,837749804301860982),(297,1139544861915750605),(299,69520835334965726346870798),(303,8302025743290121928774),(305,15503745147),(316,14497112150),(317,304567404733485990960005644319),(318,55011437846607210907697183),(320,4612235493320014774298),(321,481929145895878670),(322,1013393482733314071),(323,72544072541016537577701488),(324,15033884705),(325,4612167947022521065501),(327,13893034102),(330,72543444887774695153459226),(338,102265050890273),(341,8301854571868054609943),(349,8006837301324398346379),(350,1135011022429913265),(351,139103053250593),(352,118210990121095),(353,4362567712),(354,35738154827808),(355,4612194978516896841760),(356,15089589791725851959306),(357,8302025743299048390801),(358,9335137987018555408498),(359,12282331271),(360,103908211154969),(361,14497276099),(362,8523323605838209605662),(365,72845418363038630533013646),(367,8855473107004368265330),(371,64080706301457851414093963),(372,842273747646120104),(373,7932937721842857205875),(374,66496713050082214595928203),(375,1013416579323601041),(377,70730425237371955458736175),(382,8486204891527316242454),(383,53332220182560),(384,1035941177416278150),(385,138550948626493),(386,9298240005713512890427),(388,8633913922418194497550),(391,1013416579524960401),(392,1139534965103050866),(394,8302007728900135977074),(396,67706561197861988341112846),(397,321265106447908639050821812313487859351688),(400,8486515702034146640072),(401,1035947225468428422),(402,16913350774),(403,8855486620552029077654),(404,8302030247998388715677),(405,1085491218274820249),(406,1013423726081351713),(407,8188223575),(409,2914878327861612371993),(410,1139534413803233425),(411,98967926169768),(415,69521204576160153377243251),(416,954878033860771985),(419,119309226369078),(420,43985767317518),(421,43985767284750),(422,127005807460406),(423,6862868918131677724703),(424,4169432588351288385583),(433,123158389735457),(435,626468390562254546642597199968),(437,508966138500620335),(438,126452024926238),(441,623991297203883063285142380576),(442,139104395558942),(444,9335092956520510931058),(445,596756620472184355680897482866),(447,15033983009),(448,1139534415279685789),(449,139102717812850),(454,118211795902578),(456,117112149532786),(457,118211661160562),(458,1135034664279015539),(459,126456052006942),(460,76473413563732299265728706),(461,8302007727250063229073),(463,69521167655616869062197363),(467,72542411928684700870369305),(468,62265435603264489990127644),(469,1523830),(472,9335115465721481019580),(475,1135035761172635702),(476,9335137983169056604333),(477,360331405865246737),(478,4353868498392762753046),(479,549489187821797402),(480,16913326203),(481,1139509673315336306),(482,123157785567328),(483,1139529465061539954),(485,7969961829224621981831),(488,8486470658337264525426),(490,9335070435771178877042),(491,8855364950236042887197),(493,122407096755090495409217558),(494,15033630753),(495,1035946126091075698),(496,972891879459979297),(497,8855364950236311584800),(503,119303521828896),(504,9003051564293250801874),(505,69823399128564615303676018),(506,927827290380279867),(507,1080990362594336880),(509,8634004010904221769771),(512,4353868500592926908441),(513,549489738181656650),(514,76169189382993650471133209),(515,10470228001),(516,436899747295928352),(523,71334740861516985543000203),(524,1035945574522609696),(526,1035951623783432387),(527,139102315233394),(528,15705235574),(529,1139540462526906482),(530,1080990366620926064),(532,508960090112655377),(534,8302025743848804311234),(535,8187994167),(537,837769589873172507),(538,1035883993750577169),(539,68010010327060885093359730),(540,1080966727188471920),(541,2914833287466285522969),(543,56524034345510701504708722),(544,1099010265910542536),(545,7718363195),(546,463918595744325646),(547,132496453001231),(548,118761215688737),(549,623994323983012554901987754010),(550,76473413581747248604823666),(551,1135035759159369752),(552,53332488618016),(553,8389574763),(554,4362469408),(555,702624767815409719),(556,68727396507755),(562,8892344074404871438530),(563,1013428676434567313),(564,118211795427475),(565,76171182108826443418501235),(566,8302007724501284159645),(567,1062978712393834539),(568,15705333875),(569,15705358563),(570,127008090284239),(571,4612194960923368357905),(575,127008694264015),(580,684596627222290455),(584,1139542662556877013),(586,1017931176080760946),(587,1040449725516800150),(591,8855446074959027961910),(593,126458199466014),(594,1139543211976794226),(595,1053948977983152251),(596,15704998006),(599,107212048482320),(600,8522958774134003687456),(601,623994323983012571395736059946),(602,562985691509030944),(605,118209782186017),(607,35738154688537),(612,409860003831472150),(613,4612194984014522097711),(617,121510397894811),(619,9335133469124001595504),(620,1139542662825083061),(621,1135039063399415980),(622,12282200097),(636,3210089288933306523673),(637,62129655578672),(638,123709555343393),(639,62129386946608),(640,123708548259985),(643,16376160370),(644,8265136759850902552728),(645,1135035762783248462),(646,8188223591),(649,1080949679992610849),(651,1139539913844637810),(652,134704335839346),(653,124808731189362),(654,5756041752418271371295),(655,134155586650226),(656,134154512908402),(657,68010010390073341959954463),(658,15502671918),(660,16980549746),(661,16443416690),(662,1139543211977187442),(663,8744265651027836411951),(664,1139531664151781490),(667,8389574715),(674,15053079155181659799606),(675,8633923006042299809964),(677,8855428065509931876433),(678,36876185511350615042121759),(681,1053968765031506022),(683,4612194978517702271008),(684,292751019887214606),(688,1139535512979595432),(692,123709488234656),(693,8389574747),(694,61057211016662830317445259),(695,563017030879117372),(696,126456052007027),(697,8188223543),(698,8486475169637500330190),(705,7158178972145177116786),(709,963883582169399346),(710,47153420019107173469782047),(711,8855364939789139042336),(712,117655731068992),(713,8486515702034012422344),(715,1035951071812313184),(716,1053968771675218016),(717,1017928977057505394),(718,117659959230487),(719,563012083009683516),(720,4612194984014522097681),(721,8670811988389457387634),(722,123617277192009961460531234),(723,14462783344822954147894),(724,3219811),(725,569514683359254693258908262431),(726,3350823),(727,80273610948638),(730,65425304322080),(731,1135020362305347662),(733,1035908187906162790),(736,7718395991),(738,37782879903088132489699359),(739,1080944184179867760),(742,594267438040075155719097417759),(743,1859759),(746,139104060407922),(747,3948040130970779901969),(750,842273746773524594),(755,972895731240714355),(757,29319845736439718850330655),(759,1080966172666748955),(760,1085494518890537074),(766,67078128787487),(767,64878367432783),(769,124259646742642),(776,1035951072081264736),(781,124259109585010),(783,1040450275608436851),(787,1035927979517992976),(794,69520097276047193354272799),(795,118211527385203),(796,7564079388915934544008),(797,1099002568255373426),(801,124259378307186),(802,837755294745616398),(804,118211393167475),(818,942167),(820,65289410557456870878118033),(824,837749804301860922),(826,80273610948672),(827,124257364779122),(828,128648162664478),(829,102264984453263),(830,138546787516518),(835,1017931727379808370),(836,4169401058206027358233),(839,134704335569011),(840,3948067152569081397327),(842,1135006073687965820),(843,126458870415393),(845,139103388975218),(848,846779546565165170),(850,292759816382890001),(851,139104060145778),(852,1139534964901707890),(853,128655075270710),(854,115461271756914),(855,1013428126947156118),(856,67078129066049),(857,8670816494190054449266),(858,819713961355730998),(864,138553498247198),(872,8265132239754171080737),(878,7600896307069098254368),(891,139102986403954),(899,7919591483),(913,138553901629470),(916,1135035757279961163),(923,1135033562149388407),(928,126458199466099),(930,1035941171979771982),(931,8634085146068741914638),(932,569507428808289400993008443424),(935,8265132240304329556001),(937,1035930181091385402),(950,37782510941182860168790047),(957,139102986281074),(962,1013428127551529075),(965,66497856833785376866967579),(967,69520134534379144305754226),(969,45942760101969023727829023),(972,1008919572671488015),(974,98412129607711),(975,1974318),(976,1139539909952118898),(977,8264979067335235330075),(979,977334450822586399),(980,1035930175721955355),(981,9335110950026084720754),(982,1080943081916342302),(984,107214867447922),(985,1080977167783157775),(987,7600896253739697168406),(988,12483256427),(989,409860003831472142),(990,842273747041992818),(991,138553498493024),(992,481917598943272974),(993,139103791939698),(995,12483256435),(996,8264704347755818246169),(997,508942495175229478),(998,118211527385238),(1001,15704481907),(1003,15033122849),(1004,124257096343666),(1005,1035951071812337760),(1006,563003285842821152),(1007,963850593868234838),(1008,8188125239),(1010,508966136890007599),(1013,16912957563),(1014,76170886897867566317985907),(1015,1062978718232633387),(1016,119303521927200),(1018,70728875328040705047519246),(1019,138550679879734),(1022,16912441408),(1023,942135),(1026,15436529779),(1028,117659958960192),(1029,117659958960158),(1030,1135024766056366199),(1031,1040432131183337622),(1042,1080992561818869790),(1049,4612167956919938048026),(1051,265729972281516046),(1052,138553498763357),(1053,68723839074333),(1056,6494024117452704669832),(1060,7969930299079226892424),(1062,481917598876090382),(1066,531481384569921558),(1072,1139544862318485724),(1073,463901001410535438),(1074,126458199982199),(1083,1013428127551529110),(1084,563012083009585200),(1088,1892398),(1093,837728358858350635),(1094,927841582420713487),(1096,1139514620849135674),(1098,1080990366620901488),(1099,1067477914444718154),(1106,123709555318944),(1113,4612167954171159003215),(1114,68727396376667),(1121,4538335941879778246681),(1131,8855450584058294812829),(1138,123709488251030),(1139,355801964828901393),(1153,85214298890262),(1154,65289927034748691030958154),(1156,481935193277063182),(1157,360331405596942367),(1162,819754099772031030),(1173,1695790),(1175,123160135016604),(1176,118761685926023),(1177,549489738181656602),(1185,4169450602749730758703),(1186,1013428127618302105),(1189,123709823836368),(1193,119311374639250),(1196,4612235510914348630090),(1199,1013430876330262673),(1217,508950193568473105),(1231,1053958323832209555),(1237,409845160357371918),(1241,4612167953620597465117),(1243,123157785034785),(1246,391843406298734606),(1247,123708816728209),(1251,1040449725516931207),(1256,1139544860908806301),(1262,481935193277063238),(1274,1080990362393010288),(1276,972895730301067417),(1280,508960090113040416),(1282,1040450275608019079),(1293,508960090381475872),(1296,1139544862318362829),(1303,70126220951342823417389230),(1306,8486511180284925698087),(1307,128656685883470),(1309,968376736504135827),(1311,1139539913106366621),(1316,68727396507707),(1317,1139531665762648237),(1318,79170139185167),(1319,113259361722383),(1325,113253993013263),(1326,508942496047685664),(1327,508942495175196686),(1329,15033565217),(1332,117659958960218),(1336,98967590600734),(1345,1035945575864393792),(1347,121510397894802),(1355,968374537145409671),(1356,15101255875),(1358,1974499),(1359,9298172441827256565916),(1366,7969961829223346929810),(1371,16912441374),(1378,111612913737874),(1380,1134992876326101023),(1389,941344690761965702),(1391,129204831051806),(1394,8855364996965891448886),(1397,927803648799752230),(1398,72544182690003443488702478),(1399,436884901942657053),(1402,62126769430560),(1407,8486470661086043488339),(1413,4612194984014454849553),(1421,9298240005716869087344),(1424,8855446074957014614063),(1429,43525498952222501857919007),(1433,15503015966),(1435,1139513522210095258),(1438,846779546028318867),(1440,927840490828922958),(1441,8486430115490425069607),(1445,216198623187427345),(1446,15033663521),(1447,481918149437243418),(1449,3948017612972643278879),(1452,128655343706227),(1455,1008905284121591904),(1460,1035926881885814886),(1461,1425454),(1465,4612194984015327404091),(1472,12147941515),(1487,68723839295520),(1489,76169927045596515364372512),(1490,8264573734020775796768),(1495,67707446794699912522235935),(1498,927843782115057696),(1508,66498483964537087903039633),(1509,4787193422950786419182440184782988),(1511,3947895998188370518033),(1516,138554572234864),(1520,15704481822),(1522,355810211233259542),(1524,1080962878159519856),(1526,102262836568097),(1532,17594266632214),(1533,3948040130970779901981),(1537,450657326354883521571874848799),(1540,128655343706142),(1544,8855491099955487432747),(1546,138554169581598),(1548,927843781712404495),(1549,1053968764628787306),(1551,138548129783824),(1554,9298212957727469461534),(1562,102266796204086),(1564,837704717210738702),(1566,126458199466074),(1567,1135033564296872055),(1568,9298240005716868702286),(1574,3579060206901097914393),(1576,1135009369000501275),(1579,1080977166776877137),(1585,117655731068958),(1587,1080990368768385136),(1594,76170960549679793349034042),(1596,1035941176207663182),(1601,10469466139),(1608,1080925489730166817),(1617,123159127375905),(1620,4390798024131817627662),(1621,126456051982426),(1623,72540862402156670342135838),(1632,118761685377159),(1640,414381199000559647),(1641,8855491059272215289915),(1642,126456051982400),(1649,1053968768856678506),(1652,113259361976353),(1653,128657893703713),(1655,6419876808651683659807),(1659,8891740514528763576351),(1663,65289927079803932852248712),(1669,1080977166776803358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10920cec1070339 0x6741a282438092 0x97a127c3e5020e 0x1e2439f8023063e) (w 0x187412784e908ea 0xf941e782f10ebe 0x97e0af8b1a849f 0x20c3938379114a)) (q (w 0xf3c39384e905ee 0x93c1f283cd071a 0xc043e6894a849f 0xf941e78023049e) (w 0xd1423a8242849f 0xf94083824f0487 0x8ee143823a849f 0xf941e78107049e))) (q (q (w 0x1dac6488704849f 0x90e083824285c3 0x41c0f589590f21 0x1e2418f80230ed6) (w 0x90c39f830109d2 0x93c1e783cd070e 0x9bc44a42fb8ebe 0x18740f58791116a)) (q (w 0x1d7c17d82f7033a 0xf3c12180230ed6 0x41c1e7823b049e 0x41c1e9810c820f) (w 0x93c170876b0ebe 0xd14024822e820f 0x13c444a410d89de 0xf9410e419d8216)))) (q (q (q (w 0x8760ce810d0e7e 0x117412f809d01c9 0x27601181eb09d2 0x274170819b0e7d) (w 0x8740858895050e 0x41c086819d16d6 0x198c3d98558813b 0x10e406f8b6b0c3a)) (q (w 0x41c062810d013a 0x9dc032409d8e0a 0x13e128804e81cb 0x97200fc01f150d) (w 0x82c05341078a86 0x39609480e4814f 0xdea085c36f0731 0x13c042410d86de))) (q (q (w 0x66e19787508253 0x17820cec8370c59 0x31d4375420b86ca 0x8be23f8064843b) (w 0x21211dc32f00c9 0x1f4c04242438e82 0x9760478084849f 0x1c2212fc5730479)) (q (w 0x199c143c76f0292 0x18841f388a485f7 0x199c1438135027e 0x524233876e850f) (w 0x3ac33387091592 0x1cbc143813f0c42 0x17ec0a28708827f 0x143209fc667027e))))) (q (q (q (q (w 0x4fc20242878042 0x28141f686210cce 0x271a1aec6d30e6e 0x1a221b0c4730a36) (w 0x51c220876f07a6 0x146417184e70f22 0x9bc343812d0c42 0x1c241b084f107be)) (q (w 0x13cc3a1872f152e 0x13c439b412d86ba 0x38e276812d01c6 0xc3a096cca909fd) (w 0x5143b785fb0e5e 0x1c2409a8149002e 0xd8614b82c286bb 0xd9614b82c30e11))) (q (q (w 0x1d5429f8af50cf9 0x1c24397817d010a 0x8c40e780ef16d6 0x9a413686950d66) (w 0x1d4024417d86ca 0x5f42ee818d03ee 0x2dac1b286a10376 0x7141b0828c82fb)) (q (w 0x8c4134826d0d2a 0x5f6333817d0e12 0x5f60be835d0ccd 0x181a0ddc4190109) (w 0xd7636d864d09f2 0x18721b0c7c70109 0x5240a0876b05de 0x198c3938513044a)))) (q (q (q (w 0xe0c19341418e0a 0x222c38142258f86 0xc9e019872e85df 0xb7429f83210fbd) (w 0x17da16ec5bb05ae 0x138c39f432191ce 0xdbe143873a86cb 0xd2422883ff025d)) (q (w 0x315c1a5437b86b6 0x40436a438995da 0xa4125438b8df2 0x2adc042439981ba) (w 0xe963ff823c873b 0xaa1b0c53d06c1 0x242015c3eb01ba 0x212204cc0990676))) (q (q (w 0x174041800705f2 0x24a17cc00900be 0xed609a80291982 0x4d41da846114c5) (w 0xaa1dac13507c2 0x2423180ff0232 0x3cc05f82f88057 0xac53180290732)) (q (w 0x4d41da844901ba 0xac2308b4c8057 0x552015c3ed026a 0xf7408cc40700a2) (w 0x1172015c0090056 0x298c09c83e701fe 0xc4c004813502aa 0x14420342f98056)))))) (q (q (q (q (q (w 0x2417c802907ba 0xbe600481188053 0x117407f801f0795 0x2400280bf01e2) (w 0xf9c06e80f30056 0x3c6014813505f2 0x3cc07880c308b9 0xbe406e83e70496)) (q (w 0x30e0148005026a 0x130c28d828d0149 0x4fc43c8ceb0116 0x24c41aa80030afe) (w 0x7f419c833b0c72 0x6bc00381e3066e 0xb0404180990732 0x2fc10481411982))) (q (q (w 0xf7401480dd01e6 0x298c0158009169a 0x20c02d80c3026a 0xd0400282c11262) (w 0x4d406e80f3017e 0x298c5a683dd0052 0xe01580090186 0xa003cbed0789)) (q (w 0xe06183dd07da 0xbb409180bd0579 0x18dc07f402980aa 0xae236845d0046) (w 0x193202dc20503cd 0xcd2045c62b0276 0x115c181829d0c62 0xa9425d808b047a)))) (q (q (q (w 0xc3a045c017080e 0xf9c1694099826a 0x22c04cc09903a2 0x33fc0da8ada8117) (w 0x2961f38003026a 0x16bc00a81450ce9 0x4d43ff8314802b 0x30e045815507ce)) (q (w 0x37c3e688a50709 0x3c19580c3047a 0x4e41f380a5002a 0xc09a808b02aa) (w 0x30e2748cea8117 0x328c3eb835513ba 0xc1c001830105e2 0xadc00640dd8116))) (q (q (w 0xfb40f540f18572 0x4ee1ee853d01e7 0x4fe04583ed07b9 0x79e3ff838d0791) (w 0x6a2125cb810425 0xefc0fd831f0186 0x3b408f80f5009a 0x1dc1258091005a)) (q (w 0x15465183dd026a 0x2cca026ca63169a 0x2daa03bc6c11166 0xbec03b803d009a) (w 0x7c042804f0276 0x27e411e8ca30fae 0x26dc001818907ba 0xf241c383cf018a))))) (q (q (q (q (w 0x79c06e808b027e 0x37409f89f9047a 0xf3a01ec08b07ba 0x37409f803d01b2) (w 0x78201ec08b07ba 0x150429c823d01be 0x13623a8697010a 0x132027c52b0a41)) (q (w 0xdfc1b4834101d6 0x13601e83dd14c6 0x29400a800f02e5 0x1341b881550272) (w 0xf2201ec003007a 0x13643b82f50036 0xf3203bc03d09f9 0x74408c408b8726))) (q (q (w 0x251206ec3dd0187 0x4ee06e803d026a 0x4ee09d82870d2d 0x84c034886316d5) (w 0x3b404d809303fa 0x50209fc055017a 0xb6c17d8441044e 0xb4017800d03be)) (q (w 0x1e427580a919d6 0x298c5a683dd026a 0x22a03cc40b06fe 0x9c403c818901b2) (w 0xf741f680030046 0x11aa03cc1350ad2 0x2d3432481df09ca 0x15a41ee83ed06fe)))) (q (q (q (w 0xe92045c079026a 0xbc0c1839f01be 0x1e4045808105c6 0xfb45318b4d0006) (w 0x1e609a856907ba 0xf3404180b31791 0x20606c80b908d2 0x79405f808d0105)) (q (w 0xa40068127158a 0x25c016802f057a 0x62410d80550152 0x298c5a683dd026a) (w 0xf44040408b86fe 0x19ec04b408d81b2 0x15408482ed057a 0x37c09f823c8153))) (q (q (w 0x19ec01440df826a 0xc04186809b0126 0x15405480df079e 0x9c404681890116) (w 0xc03c813b03d6 0x1a5c1bf8a63169a 0xf42b483dd07da 0x123c3f64029826a)) (q (w 0x14f42ff8ceb0986 0x25c044880f047a 0x92400882bd03ba 0xb405980b5023a) (w 0x4d467f83cd079e 0x2c014803d0006 0x328c3eb80b901b2 0xcc4277802307da))))))) (q (q (q (q (q (q (w 0x77c041805f067a 0xa4234801301fe 0x22e1f5866880f3 0x22c03c83ed0101) (w 0x2e406c8013026a 0x1abc0188cfe80f3 0x1e453183e7036a 0x88c06c8003026a)) (q (w 0x9bc12f403181b2 0x1e601484750046 0xb40f182490019 0x42433d8093012e) (w 0x15401e8135023e 0x2d3400180310312 0x20603c807714c6 0x2dac27487c119d5))) (q (q (w 0x24c0fe821300d2 0xf409a80ed0136 0x62402a8029136e 0x2f453180030062) (w 0x22e03b8b4d0102 0x23601681af0135 0xaf40f48417012d 0x20c04680f1001a)) (q (w 0x4d404583cf05ee 0xa41d78279007a 0xc018818900aa 0x2fc05e807914c6) (w 0xa603b8b4d0102 0x3404181e51795 0x24c04b802d005e 0x2fc014874f0cf6)))) (q (q (q (w 0x15403c8081017a 0x1dc5a68a630312 0xc09a83af04f2 0x3741f68031007a) (w 0x5c1c087ea8053 0x3741f38029026a 0x1e0148021000e 0x13ac02a80230245)) (q (w 0xa60038135020a 0x160c08180b9016d 0xf7400380030312 0x1a5a017c37f169a) (w 0xbec2aa84e90fc2 0x298c3eb8029056a 0xbc08285a3047a 0x1a5a014c007169a))) (q (q (w 0x20c431831b05ee 0xd0c0fe81b301d6 0x8f41bf81350136 0x1a42b68b6b0356) (w 0x3401686d1017e 0x8c3a782b1055a 0x2c00180530436 0x2d340178055020a)) (q (w 0xc653183dd000e 0x136c01883551211 0x1a40148ceb0fae 0x1d3c15a82b11946) (w 0xc029821b0046 0xbc02a81050016 0xa65a6800714c6 0xa410482170135))))) (q (q (q (q (w 0xab405f800d005a 0x8c3a786d10562 0xc09a80530436 0x414005837f07ba) (w 0x2d340178055000e 0xab408e400b94c6 0x6bc4204029817a 0xa40e4800d005a)) (q (w 0xbc0828a6300aa 0x4d400383dd169a 0xb40d780908063 0x11417a8082807b) (w 0x4740128023017e 0xf400682b10246 0xa4018800b0096 0x4d4017810500aa))) (q (q (w 0x298c5a683dd000e 0x724148400b86fe 0xac40608189020a 0x1c001813500ba) (w 0x965318b4d07ba 0x2c010826b04bd 0x2d340828029001a 0x9409a800707ba)) (q (w 0xb40d780388017 0x2e4014811f0022 0x2c0c4810301b2 0xf740038003026a) (w 0x941bf8a63169a 0x4411580ba8017 0x2e4334802d0106 0x3ac0c1810301b2)))) (q (q (q (w 0x2c02a805f0312 0x2d34531837f004a 0x1c001813507ba 0x4d4234839a800f) (w 0x2e1f383af04f2 0x2c2d784670a39 0xf9c00183af04f2 0x294230400b800e)) (q (w 0xf9c0058139002a 0x30c0038003026a 0x3a408c4003800e 0x2e001800f000e) (w 0xe92006c099000d 0x3600680170976 0x4e41f3802b08c1 0x1c0058047001a))) (q (q (w 0xe09a8003001e 0x1d1a003c4cf0ba9 0x10a42fa400b8f32 0x563e9850c801b) (w 0x2daa012ca4f0261 0x30f40424029838a 0xb65f281248057 0x1daa017c1a70109)) (q (w 0x126c1a840318962 0xf64d986288073 0x1d5a022c3c10109 0x318c042404b8f46) (w 0x1da42a1845880a7 0x156362876b0ede 0xb1202ec42f00c9 0x3ec34b405f852e)))))) (q (q (q (q (q (w 0x1e61d982fe80ef 0x2060fb81a103e9 0x2202045c42f037d 0x106c228408d831e) (w 0x644013409186ae 0x5ac3e5868a8127 0x2665248704812f 0x4d40b9895f02a9)) (q (w 0x1b5404c87088137 0x3fc194804c8133 0x29614f812a809b 0x1cfa054c0fb00c9) (w 0x2dac57a8c570b9a 0x1e6409740b389e2 0x2cc02584f116d6 0xdec375404b89c6))) (q (q (w 0x1d7a059c18f00ea 0x1cfa059c0b306a2 0x163a059c0b306a2 0x14cc2f382f11216) (w 0x2ce059849b0a9e 0x134418e87ef03e5 0x2d7c0058349040a 0x2cc3cc87350ed6)) (q (w 0x9b413484f116d6 0x7cc267846e8167 0x5ec0058349040a 0x1c6439a876b0f32) (w 0x2cc2788b6b0f4e 0x1b3a005c1170476 0x1ada059c1170ae6 0x1d4042853d0fea)))) (q (q (q (w 0x2dc2b986be816f 0x13c45b5820509d2 0x12c00581170166 0x5743c8400b89c6) (w 0x12c43a1404b86b6 0x12c059c73f0db6 0x1b84018876e8097 0x1b7c3ee86ee8063)) (q (w 0x2e65cf8790816f 0x2e404684b10ec5 0xc402580b3016e 0x2e271800b0063) (w 0x1cfa025c1510db5 0xa5c52e40b3811a 0x8c27886f716d6 0x18cc29883c2816f))) (q (q (w 0x17ac20584110ef6 0xd6c05b80650173 0x9b462b804b0166 0x114420586f68167) (w 0x306409e862b1122 0x1e9c0f540b78dbe 0x23405c40bb8046 0x1e45f2408d84da)) (q (w 0x1940468733010a 0x2ebc05980b70176 0x45c13684f116d6 0x7ac1f6814280f3) (w 0x183a046c2950046 0x1bdc1f68297097e 0xd6c02e802303d6 0x315c0258101011a))))) (q (q (q (q (w 0x3ca046c11715ca 0x185402e80b38046 0x1b141b38297097e 0x56a05bc517022e) (w 0x45c0118423112e 0x17436f86db063e 0x17608b86b70dd2 0x8c05cc3ef03d5)) (q (w 0x17ac20580b88177 0x17602e80bb00ca 0x2cc37b82d10c25 0x29a404240b98046) (w 0x2dc046805d0172 0xc408b80790a2e 0x1b9a005c4e30016 0x143c0ec4031850e))) (q (q (w 0x103409085c30a9a 0x14e460d877116a6 0xd6404284f7022e 0x21202ec11706ae) (w 0x23608b80798e8a 0x306c18f84470691 0xc4046805d0e0e 0x1e1a02ec56509c2)) (q (w 0x1d12046c0310422 0x2343dd8537088e 0x1b9a02ec05d0062 0x11cc188408d81f6) (w 0x17ac20581eb10c2 0x141c1668065011a 0x2412046c1170a52 0x1edc05bc0c50fe2)))) (q (q (q (w 0x1ba418f84e716d6 0x103c36d811709c2 0x21404684190dde 0x33dc3a140b9822e) (w 0x2f62768cee8177 0x2e4052808d0175 0x1d6a02ec00b00ba 0x174005808d850e)) (q (w 0x45c166802a8173 0x2e7c3b140bb8e2a 0x2e436f80bb017f 0xc202ec05d0016) (w 0x1b9a018c36f017a 0x31457f4015802a 0x306c05cc4c90a9a 0x1e408b8015010a))) (q (q (w 0x1ac205dc11705d6 0x2dac0c7873f0e8a 0x45c01880150176 0x45c121805d0016) (w 0x56005808d0016 0x212018c5570ddd 0x3064046c205025a 0x12c09280bb8dd6)) (q (w 0x7aa05ec1170dce 0x2e8c060c00702f6 0x63c39f870d040a 0x30e01184ed16d6) (w 0x3663b68c3f0109 0xf4c04281c718cd 0x17ac20580d903d6 0x10040c2860e81bb)))))))) (q (q (q (q (q (q (q (w 0x1d0c29f800703d6 0x102c06e873b0e1a 0x30c032876d0bd6 0x1740058117017a) (w 0x9b41ea40bd802a 0x19401180310187 0x1bac02586e90d22 0x11cc3ec86e70db6)) (q (w 0x2e407180848063 0x286c669404b8f1a 0x45c061804b081e 0x8c01884730fb2) (w 0x2dca025c03119de 0x1cf439f87430b6e 0x1f64011804b0186 0x7aa025c03108e6))) (q (q (w 0x17ac20580d90622 0x11cc018804b00ca 0x1740058117017a 0x8140964031802a) (w 0x49403a808c8097 0x1d6c62b87330ebe 0x30c05f408d822e 0x11cc3ec86df0046)) (q (w 0x54018802b011a 0x56005811700ba 0x1cd43708ba50249 0x30c0eb402b802a) (w 0x166405487d90046 0x1b843b3802b08e6 0x560058117002a 0x2c015c1170ae1)))) (q (q (q (w 0x1d4c0424031802a 0x32ac042405d822e 0x1c1c0528736811b 0x45c0ea80230182) (w 0xc4046805d0f62 0x29600a800b022e 0x338c63c85c50e6d 0x11cc011815b0e0e)) (q (w 0x23408b81d500ba 0x2c08b80a50062 0x2c00a8611002a 0x561f48a2e8017) (w 0x18a2018c3e9029d 0xc045405d906e 0xc33281be8117 0x2963e98572811b))) (q (q (w 0x2e634d82210065 0x4a205ec1170251 0x67c5b540bf811e 0x2260f7808881b3) (w 0x2daa06ec1ef09e9 0x7bc4cf40df8b9e 0x3a659e8b6a81c7 0x151a075c1ef0f1d)) (q (w 0x10e45b540ed83de 0x1ee03d8b6a81e3 0x52079c20f16d5 0xbac5b5401583de) (w 0x3fe00181be81f7 0x40e07f85430951 0x41654c842f0e21 0x1be2084c4e30179))))) (q (q (q (q (w 0xafc22e41198ad6 0xf1a08ec1350702 0x30208fc7a104e2 0x10ac00340c18046) (w 0x101a08fc11f030a 0xfe40ab8155137e 0xfe40e84121823a 0x199a08ec121023a)) (q (w 0xc3a090c66301a6 0x64c04d412382c2 0x464384409b826a 0x49e3c986fa8233) (w 0x62a05ec4e90179 0x2bc22d4129835a 0x1b54005864c815f 0xa9209dc9b70257))) (q (q (w 0xf3a09ec6f30136 0x25a09fc3d305e2 0x91426c409782da 0x94405cc69b0172) (w 0x1ba20a0c361017a 0x50e04280bd0f72 0x9440a188810ea5 0xa5c29786a6829f)) (q (w 0x2bd40a7415194ba 0x50a0a7c6eb0daa 0x50e0a780ff0a86 0x11ca0a7c3ed08e9) (w 0x56e05e81411102 0x13bc0058a5b1871 0x50405e847302b6 0x504277847282bb)))) (q (q (q (w 0x54432a4141817a 0x586327865b0cc6 0x56c1b0815d0282 0x9740a0c1170116) (w 0x2f405f415d817a 0x50404c40bf8282 0x49e0a781268133 0x1bd437c838b1065)) (q (w 0x264404864f024e 0x1c0c0a18251017e 0x1bec0a08709017a 0xc40480848133) (w 0x2f404782510132 0xe9c30e40998282 0x264277800a824f 0x13bc05f416b817e))) (q (q (w 0x5ce3608a1a82db 0x5040b5816d0caa 0x2c0a7812682d7 0xdc0b587910cc6) (w 0x94405f815d0a86 0x185205fc0990282 0x1dbc0a1814f0f92 0x7432d800b0282)) (q (w 0x1dbc02a8459006e 0x94405f876b0ed2 0x26405e81410286 0x504047808a80ab) (w 0x21202ac055017a 0xde2045c0bd02fe 0x202400e809987ca 0x50c1b082510116)))))) (q (q (q (q (q (w 0x2caa05fc6f300aa 0x1be418286f508ce 0x74327847f07ca 0x1c0c05f808b1012) (w 0x2f412886f30e0a 0x972045c0550286 0xeea05fc0bd02b6 0x199c3a185fb0e52)) (q (w 0x50612a827e824f 0x49c0a08bf9195d 0x3440af83031906 0x2f40ad808f0116) (w 0xf9422d835508ba 0x50c00e847f0046 0x2fc2a180371532 0x23e1b0805504a2))) (q (q (w 0x50c0ad80ad017d 0x28c556408b8116 0x14ac1c683ad11ca 0x116c047808b040e) (w 0x2a6423f83e50046 0x2fc2a1801d006e 0x1540a1836104a2 0x293c3228c248117)) (q (w 0x2f404580d102be 0x8c1f2845d06f2 0x2a640a1801d08fe 0x150c01b805506c2) (w 0x1eda047c2510756 0x50c00e847f050a 0xdc02a808f0116 0x23e12883ab0a86)))) (q (q (q (w 0x198c330805b0ccd 0xf941bc8bb5011e 0x7401b8a9908fe 0x94408b83ab0a86) (w 0x22c02a814306c2 0x42405e8103017a 0x15600d8224803b 0x2ba02dc1170a19)) (q (w 0x2a641f286490216 0x1eec244408b8486 0xe44027408f8262 0x28e2708662809f) (w 0x45c23985710171 0x34c277801d0da6 0x8f435b86b909d6 0x1394495801d0d9e))) (q (q (w 0x2be2868700815b 0x45c04540b9822e 0x2f622187008117 0x24ac1d58af513e9) (w 0x190c24840bf8172 0x1a6c10f80588207 0x13ac05f84731256 0x1c4100817880b3)) (q (w 0x42609b884d03e2 0x1be436a80a119a1 0xa84084838b17f2 0x131c207856f0546) (w 0x19d401a80590e12 0x1be429f806500fe 0x1c0438182ef0df6 0x1b5433986fd0e0a))))) (q (q (q (q (w 0xeac4958061022e 0x16605684eb017e 0xaec17f82e70415 0x6c11283d30646) (w 0x1b6423980330206 0x19403f86710dd6 0x42e03086e70a7e 0x1c41ed80a11265)) (q (w 0x204038c07301fa 0x13ec242849d02f2 0x103c10e82a9054e 0x81408586ef098e) (w 0x1bac37386e10dbe 0x45c33786e30dd2 0x1da2039c3ab1256 0x1a40f9400d801a))) (q (q (w 0x24ac17f835506a6 0xbcc495800d0382 0xf4c19182bb05ce 0x6c1198175044a) (w 0x1a6c08186a90a0e 0x11cc03085290066 0x2b427580bf00e6 0x364958059040a)) (q (w 0x2fe2034c4b50f19 0x4241378621018e 0x7043be8693006a 0x314416282990536) (w 0x8fc069892b040a 0xdcc03f892b00c2 0x814006841900d2 0xeac02c80731256)))) (q (q (q (w 0x3605684eb017e 0x89419182bb05cd 0x18401981030036 0x1e4414f8b4e806b) (w 0x3342fb85c7006a 0x1e242f78c67179e 0x1cc00687271822 0x18449583ab00b2)) (q (w 0x2fc2758473015a 0xf4c3d682fe801b 0x5d43548225006a 0x1a6c081801b0466) (w 0x196c06986670066 0x193432786530cc6 0x18423980bf001a 0x13bc49584eb015a))) (q (q (w 0x254c54381ea801b 0x5dc0ba851e806b 0x22c00640598a0e 0x1ce23f823a80d3) (w 0x1a6006811700d2 0x21429d822f13e9 0x1ac203fc00d022e 0xd3c47240818e82)) (q (w 0x11044a583a306e2 0xf943c2846b0302 0x45c05c80811256 0x1cc03f8069001a) (w 0x51a034c00d022e 0xcc31d801b10ee 0x1ce29481f908e6 0xc0c2b7407f89de))))))) (q (q (q (q (q (q (w 0xb7c216840b009a 0xeac263841907ca 0x1bcc38287030e12 0x34034807f022e) (w 0xc0c52e408189d6 0xb7c54c842d009a 0x45c0dd892b07ca 0x13ac006806900fe)) (q (w 0xa043c8404d8102 0x1343758c110bde 0x1fc49581170102 0x13bc275800d00d2) (w 0x2fc23f8052809b 0x14e026800d022e 0x193c029807f0241 0x13ac006804d0c9a))) (q (q (w 0xcbc07f400d9256 0x13bc03b80fe809b 0x12ba029c00d022e 0x26c0a281d10432) (w 0x18401f8053027a 0xfe0068135015a 0x194c029809b0659 0x1394006803f0c9e)) (q (w 0x1ae4005864a801b 0x28fa01fc00d003a 0x2ed4092405383be 0x2bbc3114061801a) (w 0x187c0298a7080d3 0x194c134809f04da 0x14e4631865f00d2 0x196c32a8205010a)))) (q (q (q (w 0x2c09d855d0cc6 0xfc006812500c2 0x4ec030800b0242 0x482029c00d024a) (w 0x2c326806982c2 0x34092805300c2 0x18629280bc80a7 0x1bd200ac4a10029)) (q (w 0x296c03fc00d0506 0x1c0c08d80610103 0x34029812b0df6 0x22e5ac808480c3) (w 0x22c29c88810cbd 0x14c00680610016 0xbc401c84988117 0x2bac0c6865913ba))) (q (q (w 0x70404285390cbe 0x196c330835b0116 0x18400586550cc6 0x14c5ac84710256) (w 0x8c0614039801a 0x8a429f806500c3 0x1c0408b800d010a 0xb1c384408b8a4a)) (q (w 0x1bec29284730116 0x14c00587050dea 0x22e01c803f001a 0x37c13480610945) (w 0x302404281731102 0x22c32a86630cb6 0xe401f800d00a6 0x1c0c08d8080807f))))) (q (q (q (q (w 0x34029800b0df6 0x1a43274053807e 0xe401f80530c9a 0xfec36d4039801a) (w 0xfd4162403f801a 0x1e42029c00d0db6 0x2d401a4061896a 0x107402882fc80d3)) (q (w 0x14601c800d0dce 0xe3c19f83070a45 0x23941cf83cf070e 0x1b9c01c83e5001a) (w 0x260c2f940818eb6 0x4943c0831f00a2 0x1cec3ad8081018a 0xac07d805b0cbe))) (q (q (w 0xfdc08b8243001a 0x8c165402b822e 0x2194383405185be 0x10cc08985df00a2) (w 0x1af432586bf0d86 0xe400e86b90d6e 0x34202dc02b001a 0x206329850103da)) (q (w 0x178c381806d00fd 0x1b6006864f0dea 0x1fe2f085a10dd1 0x17d2045c4770bd1) (w 0x11dc2ec85ed0a9a 0xe1c036807f0116 0x252c2a581270aea 0x8c20e80510186)))) (q (q (q (w 0x1f6408b800d07ca 0xac01c812508e6 0x45c054805b80b6 0x1c9c028832080db) (w 0x319c1d5407f8e7e 0x1b433185ef00fe 0x1b6015800d0072 0x113407284590f0d)) (q (w 0x16c09284730f02 0xe403687830dce 0x296c0ce402b8056 0x16e00686d50c9e) (w 0x1b9c2f0835f0175 0xac00686eb0db6 0x1fe0068bb480db 0x18d43a2408b8056))) (q (q (w 0xac04fc00d0a72 0x14fc02880648143 0xe400686e700da 0x1b604583ab0b12) (w 0xe4006805101c9 0x2a61d580a100da 0x1ea4056c0630be5 0x284011854b025a)) (q (w 0x2a452781b90756 0x2b205ac00d0056 0x19461e853f0202 0x2d40f58060815b) (w 0x3401c83e50046 0xeac04580a100da 0x2b401580a90372 0xac050806d0152)))))) (q (q (q (q (q (w 0x293c09640618756 0x81401180510a96 0x197c33184a30a72 0xe41d5808b00c2) (w 0x212030c02b001a 0x194c38682dd04f6 0x4c37986d90e4e 0x340308009001e)) (q (w 0x2204015c02b0072 0x1b3c61a86b080c3 0xaa036c01d0d72 0x1b4042817109d2) (w 0x192c446805c80db 0x3400e86b701f2 0x16e091805a80bb 0x343268c190c89))) (q (q (w 0xa740d286228117 0x14c0458c8314ba 0x184091805b040a 0x43c22e40538072) (w 0x1b7202dc3e50ad2 0x1942f382f10696 0x152c0068a4f0a76 0x16c0b2815311ae)) (q (w 0x1941f2826f00a6 0x1b4015800d0a76 0x16e01c806100ba 0xb54000803f0965) (w 0x2ed40b78205012e 0x15141bc84e90b52 0x741d783e50b4e 0x16240158481001a)))) (q (q (q (w 0x16c01c806100da 0x23c006835c807f 0x9bc184800d149e 0x1fc102803f00ca) (w 0xac01c805d09d2 0x340308053149e 0x1840c7875e807f 0xfc375873f0cc6)) (q (w 0xa7c397403f801a 0x21429d8a5d0066 0x220408b8a9900ca 0xb5c37986d90e4e) (w 0xe4015803f05b2 0xe618784dc8057 0xac11e826f02a9 0x45c026403f803a))) (q (q (w 0x74144823c809b 0x4d401f80390056 0xe600e802b047a 0xac11e826f03a1) (w 0x1e7c015c039003a 0xfe006800a8073 0x1ae2029c02302d1 0x16e00e803f04de)) (q (w 0x14e44328163086d 0x3dc03180850bbe 0x7435b86cb0c52 0x9bc015832b022e) (w 0x1fa00ec03900b6 0x14a01fc039007e 0xac1f283ab013e 0xfe01f800d0072))))) (q (q (q (q (w 0xeac29f85ab0e01 0x19400e8039001a 0x2e7c333401d807e 0x19341d58539059a) (w 0x7432f800d0c9e 0x12941ba40398056 0x7401c8186807f 0x244049401d822e)) (q (w 0xac271801c8073 0x1da026c04d003b 0x13400b80a709c6 0x45c00e813501fe) (w 0x434432401d8056 0xca026c1110be2 0x2c3294053806a 0x74379800d06fe))) (q (q (w 0x2c16e824c8017 0x3400780130012 0x2e01584e3003a 0x8b4005400d84ee) (w 0xae157800a803b 0x2a02dc1cb0015 0x160c005405d83a6 0x18e146800a80c3)) (q (w 0x2a032c2910015 0xad4005406d8526 0x1fe118800a80ef 0x2a014c0290015) (w 0xacc005408b846a 0x24e158800a811f 0x2a04bc59b0015 0x38c005409f8bba)))) (q (q (q (w 0x29e33b800a8143 0x2a054c2e90015 0x1ab400540ad8d42 0x2e659b800a816b) (w 0x2a05dc0e90015 0x68c00540bd81d6 0x30e077800a817f 0x2a063ca3b0015)) (q (w 0x3b400540cd8f7a 0x34e078800a81a3 0x2a006c00d0075 0x1584005403b8092) (w 0x38e21f800a8093 0x2a072c2410015 0x274400540418082 0x3ae24a800a81d3))) (q (q (w 0x2a076c4a70015 0x1ec00540ef8f56 0x25604a800a80f7 0x2a078c1ab0015) (w 0x2ac00540f789ae 0x3ee0be800a8157 0x212005c09d0015 0x364079409d82e2)) (q (w 0xbe092802e81b3 0x3a41e983d70751 0x2c011877b039a 0x14a4019808b006a) (w 0x49423985710d36 0x3b402940f39256 0x3cc076c021010e 0x1cda079c12508e6))))))))) (q (q (q (q (q (q (q (q (w 0xc9444a8c790e92 0x3ce079892b024a 0x6da03dc07b0c9d 0x3cc0018865024a) (w 0x3cc2cb802e81e7 0x49404e402f8f3e 0xa6014815881e7 0x46008808f0175)) (q (w 0x9842f980d9073d 0xc7c04780630776 0x197c3ad8b6906b6 0x6429c87451836) (w 0x4401480d3024a 0x84121826d04d2 0x1d6c2ab87868023 0x4404285390e8a))) (q (q (w 0xbc495802101a6 0x1d042fe40118f3e 0x840018ca300f6 0x6400885988033) (w 0x112a008c1251256 0x3c407a82971072 0xe1c01480cd015a 0x494239869b012e)) (q (w 0x1e7c01d834500fe 0x8e2008c02f0022 0xbe042801981da 0x15d2031c01d0171) (w 0x51a03dc637067e 0x18dc2ba807b0746 0xc2c2f3407b87ca 0x164c4a582e5072a)))) (q (q (q (w 0x110203dc3e500f6 0x260c31340ad8a56 0x338c6558051063e 0x21444a886518f2) (w 0x49406f8019072e 0x44402879f1256 0x101c09181548173 0xa601480b88177)) (q (w 0x2da2066c07b0485 0x104134809d0a72 0x3cc05c40d384da 0x1d04495807a81b3) (w 0x2e400880d301b2 0x59454f40d3824a 0x3ac1f2826f00a2 0x1a6c30d80f11256))) (q (q (w 0x44092847301a6 0x332014c0290172 0x1fc054892b0082 0x4409281710052) (w 0x463cf80b904da 0xdc406800d14d1 0x42028c0850053 0x1ad409940119102)) (q (w 0xd1c00883cf05e2 0xdc0a586bf0d9a 0x2e63e980850a76 0x33636189ab0c51) (w 0x192c40284ef0171 0x170401b40b9814a 0x1b3405c888d08ea 0x201400880a5068e))))) (q (q (q (q (w 0x42052c80509d2 0x12f403640b997ca 0x242c062813e81a7 0x3661ad8be51402) (w 0x2bd438286f50df6 0x13a401083f70022 0x842868b6881bf 0x1ec13682690082)) (q (w 0x1ee27480a501be 0x1ec27480210485 0x37e143865e80f7 0x21203dc07b09d2) (w 0x1bd437d80d90b22 0xe842be40d98fa6 0x3ae1e485e70d1e 0x212076caf50021))) (q (q (w 0x8143e980f38b6a 0x125c06340fd8022 0x362050c0e10142 0x31e03d801101fa) (w 0x3ac0ef8a4b02f5 0xe245fd82f10c82 0x543af87890e7e 0x3dc26c8be90142)) (q (w 0x11c400880dd04da 0x1ec3e980a50336 0x31c3b580110f66 0x644137861c802b) (w 0x9e3b58777004e 0x9a050c2c30e09 0x282013c76b0122 0x1a2c3bb80270b4a)))) (q (q (q (w 0x4438281ff0f22 0x401340918e7e 0x1cfc34580110122 0x29400a80c70f22) (w 0x1d40a58264802b 0x3440158b410316 0x18b2013c0410152 0x2c438181230516)) (q (w 0x4413680270e12 0x29403d80150e06 0x126c1ca894a8123 0x286265836b06aa) (w 0x2460088af50121 0x1cc4050c3e50141 0x1cf462080850a76 0x9c04887430dea))) (q (q (w 0x1ec3e9801104da 0x2fa2013c0a5002a 0x24602080f709b2 0x48c0a9854b1211) (w 0x1d443af89b30c82 0x2443c880850a76 0x1e2439f87d304da 0x5401387b307ee)) (q (w 0x1ec3e98011014a 0x15fc0478a70802b 0x250c20584c504d2 0x198c008864f1436) (w 0x199a013c0a504da 0x196c68580270996 0x193c03d86610caa 0x9e00880150cc6)))))) (q (q (q (q (q (w 0x29c4048c02b09b1 0x28463140418082 0x1043338085098e 0x1ec33087d304da) (w 0x4400a86630c9e 0x138c00ac027014a 0x1ee3e980ae804f 0xec2050c4e1049d)) (q (w 0x23c26a83b9041a 0x17cc136826916d2 0x28429c81fd0406 0x9c00a84e100f6) (w 0x1ec22a8011014a 0x2a600a84e1004e 0xb240cc81c303ed 0x7fc01c80c90b5a))) (q (q (w 0xe2057c07517ca 0x9bc30c80af0002 0x1a143b887870ece 0x9440508c1b0a72) (w 0x1f4c03d807909c2 0x24243ad400189c2 0x14e4018859306aa 0x1d405087411836)) (q (w 0x403c801109c2 0x13843e980270152 0x600a80a50022 0x6000802701bd) (w 0x91a00ac0a5051e 0x13bc00040278a72 0x9c57a87828063 0xc400085390022)))) (q (q (q (w 0x23400084e5002a 0x101c10c81388003 0xef200ac1350136 0x1bec5418609019e) (w 0x2d0c12d4027875e 0x178c03787048063 0x19a01cc6f50e02 0xf1c0d783fd062e)) (q (w 0x65c015808f0092 0x34c2bd402b8a52 0x224027802b00ee 0x304008805900c2) (w 0xae0008529046e 0x162c36281510d9d 0x12f4036821f04b2 0x14a40b380770af6))) (q (q (w 0x9c2ce82370022 0x30443283dd006e 0x1422013c0010a2e 0x1dc2ea83c7125e) (w 0x18c03284b9011e 0x8dc060802b00ba 0x582013c0270002 0x400883dd004a)) (q (w 0x5844818026804b 0x16741ee80250022 0x1812012c0010182 0x2c8412c86c5189a) (w 0xdc2ce801102c2 0x107c10f886507ba 0x428b80c10002 0x3040128005006a))))) (q (q (q (q (w 0x39c05e40058002 0x3bc05580c1059e 0x96000801109d2 0x2d425e84d300d9) (w 0x12413a857b003a 0x8dc294838303d6 0x942708004803b 0x141298156800b)) (q (w 0x14a401280c1003a 0x10ec37a40058002 0x1824327801d8d72 0x31407a80e4804b) (w 0xec0088be5025e 0xec00880750002 0x2bd401240278002 0x400583dd0022))) (q (q (w 0x1c042a081188057 0x13e1ee8024806b 0xaa02ccadf0739 0x159c461402b89c2) (w 0x183c3a180850586 0x1860088be50e6a 0x18432588550cbd 0xdc2ce88650022)) (q (w 0x441ee804f0056 0x42015c4e9000a 0x20ec3144025804a 0x4c415586d301f2) (w 0x96a027c01100ea 0x1afc5a18c790556 0x940088005009e 0x1402c84e90056)))) (q (q (q (w 0x5c1878154800b 0xac002804f826a 0x9c32740058002 0x1661ee802b800a) (w 0x18601380ed0145 0x16600283dd00b2 0x13c00280610055 0x92002c00100b2)) (q (w 0x54418c402587ba 0x1d400082cd0016 0x2bd41b2402b8022 0x14210859d0172) (w 0x16601283dd0022 0x40088af50015 0x2234098406189c6 0xdc2ce80638a86))) (q (q (w 0xf74008805900c2 0x142c0424059804a 0x196002842080c3 0xf74032802b18f1) (w 0x212015c059004a 0x445f280cb089e 0x19c1db808480cf 0xc7c05b8be480cf)) (q (w 0x1cdc2cb8cab081e 0x44033858919c6 0x19c63c806080cf 0x1641ee80050056) (w 0x1862ce80b88057 0x219403080310d7d 0x4402c802b0b3a 0xb340b0402b87ba))))))) (q (q (q (q (q (q (w 0x2a018c0010022 0x400888251286 0xc433384e300b3 0x1403285410cbe) (w 0x192c32d865507ba 0xdd2030c02b004a 0x1ac33180658362 0x192c030880b15ea)) (q (w 0x141ee80250056 0xaac05c40258022 0xae01286b90dea 0x10e01280050085) (w 0x332030c3330021 0x4403a806101f2 0x19c04c8c7880cf 0x11c000802b0086))) (q (q (w 0x74008402b804a 0x3e401e86c2803b 0xf603086cd0da6 0xdf41bb838d07e5) (w 0x8c2f4894b03b6 0x1afc63c82ab0d4a 0xac021801d007a 0x440028001008e)) (q (w 0x28dc042401d804a 0x742ce80050172 0x7401b859d00c6 0x114c384401d8022) (w 0x13c00e402b8e06 0x198a00ec0250002 0x440008af5007e 0x1f94005403d80d6)))) (q (q (q (w 0x116c1aa804d104a 0x197c1bc80230cce 0xf4405854107ca 0x13c32580110002) (w 0x4012801d0c9e 0x1404e801d800a 0xf74013801c804b 0xf41ee8030807b)) (q (w 0x128c27181608063 0x4008803d0062 0xea018c02507ba 0x100a01fc00100b2) (w 0xe1c32c86c10cf2 0x5c401d8a9d012e 0x407d865b007e 0x20944a18662807f))) (q (q (w 0x196c01f84a309c6 0xc407d803d0c9e 0xec0028011004a 0x9a012c001003a) (w 0x1192018c01d0006 0x2a7404b861b003e 0x7e000807f0156 0x30a018c0310c9d)) (q (w 0x37405f85af00be 0x2c01382050156 0x440018001003e 0x94002801d0062) (w 0x9405d80268007 0x3432c401f803a 0x9b402080fb010a 0x61a006c00102e2))))) (q (q (q (q (w 0x5c405d800d09c6 0x195c002801d004a 0x7aa001c003003e 0x14a42968a2102ae) (w 0x13ac00140058002 0x762778002801b 0x7e35c87e10e01 0x400183450076)) (q (w 0x1044074814c804b 0x165c65584090816 0x8941e980250d62 0xcc00d8073010e) (w 0xc1a2803b0a52 0x3400e84730016 0x6e00184e50002 0x11cc34d80690065))) (q (q (w 0x6c000801d001a 0x3408e83dc801b 0x343fe8024801b 0x2f64212401b803a) (w 0xec00d801115ea 0x340008003068a 0xe00184e5003a 0xe00180bb07b9)) (q (w 0x1a9a006c5530f0d 0xe0c1e3804909a2 0x6e001800104e2 0x1daa00ec2e50159) (w 0x1bec51a879914be 0x4452d89bc804b 0xb606a802c804f 0x1cec06a88550021)))) (q (q (q (w 0xb64328037005a 0x4401384090049 0x584205849f006e 0xfb40c284eb000e) (w 0x4411b801b07a6 0x1e27480030002 0x2c0088af50069 0x1efc3ed40258002)) (q (w 0x1b2c572804a804f 0x9435c87f7111a 0x44000800b004e 0xa401687f6804b) (w 0x1c2748723004a 0x9bc001400789d6 0x1e2708007004b 0x6e000801b046d))) (q (q (w 0x2d2c60f81630735 0x400e8bd9040a 0xc1fc801b042a 0x1ff427084e90022) (w 0x7600183f90036 0x1c00e84e9003d 0x2c10280f2804f 0x1384005c0110002)) (q (w 0xc1fc801b00a2 0x760138007003a 0x1c00183f90035 0x9400e8adf073a) (w 0xc000811e800f 0x6e0038001002e 0x46200ec4e105c1 0x1c07f823d0a86)))))) (q (q (q (q (q (w 0x1efc02b40278036 0x3fc00d82fb0a86 0x1c0138149047a 0x6c1ce8007003a) (w 0x1c07f823d0a86 0x35c06d80e28037 0x4a200ec0030002 0x16c00e809f04ce)) (q (w 0xc00080f100ba 0x95c2228434803b 0x33a4526803906aa 0x54274830f037a) (w 0xcac07f81350022 0x5c001801d0036 0xda003c001000e 0xe841f8841f0f3a))) (q (q (w 0x1f0c25080830c06 0x23c353833d030a 0x14a413983c30ef6 0x5600080030122) (w 0x6e001814f07c5 0x103c00d80290231 0x6e37d86f90e12 0x8e402882390015)) (q (w 0x5400d8007002a 0x2ca00ac4e3000e 0x22c02983ed00aa 0xc000869b0066) (w 0x7666a802a8037 0x6c00e80190015 0x6400d805108e6 0x2e003801508e6)))) (q (q (q (w 0xf1c04583ed12a5 0xc0d8869b0066 0xba00ec001014e 0x9e00a800708e6) (w 0x18f42728bfb18f1 0x4bc3c586268057 0x8c63c80750bae 0x32ac00180010022)) (q (w 0xac272802d8126 0x165c655854116d2 0xc139802719c6 0x11cc0058001014e) (w 0x740288007002a 0x5423980190016 0x5441a6400b800e 0x5600886cf0002))) (q (q (w 0x250c014814f0d7d 0x5436984c7010a 0x1aac35c80030d9e 0x138c00880070d9a) (w 0x114c0388ca8802b 0xa9c154849d02f2 0x103c263859f09f6 0x1b3c00d82050da6)) (q (w 0x4436186c70cd6 0x139405940198d96 0x434d808b00a6 0xb4601401d8006) (w 0x139443286c30d7e 0x743fb8273122a 0x5423980a70032 0x1ae436286cd0d56))))) (q (q (q (q (w 0x400380030016 0x2f8440586b08017 0xc0088161029e 0x198c3278001000e) (w 0x250c32a40158016 0x214412880b029e 0x198c00a8c150cce 0x196c32780110006)) (q (w 0x5627180070016 0x1ac00384730035 0x6632f8541000e 0x150400c806500d5) (w 0x2c32580150cbe 0x1f5a005c025000e 0x2c0038ceb0abe 0x3fc11e8543010a))) (q (q (w 0xde2005c0250016 0x56001800107f2 0x66001815f0129 0x454355858d006d) (w 0xc00883350032 0x1c11c800b000e 0xda00cc00717c2 0x54005401d84fa)) (q (w 0x11cc002801a802b 0x160058007002a 0x40b1843700a1 0x2c00180050032) (w 0x53c58586f4802b 0x5400e85e30372 0x1c0c38484e30e0a 0xc00280070022)))) (q (q (q (w 0x1340dc85b48037 0x53c011894b010a 0xc00c80010022 0x14400d80150016) (w 0x7a00dc0050032 0x16d200ec01b0032 0x7404286270406 0x4400d8019002a)) (q (w 0x53c2a58878802b 0x198c042880b00fa 0x1764101800109c6 0xdb400880030102) (w 0x193c32586610cce 0x1c00c8005002a 0x150c02240058016 0xc00b8135012a))) (q (q (w 0x1407f823d0016 0x65408340158002 0x440e7800d043e 0x400b8095000e) (w 0x354001800b026a 0x5400280ff047a 0x3fc11e8543010a 0x150c04a806b000a)) (q (w 0x4d407f8017047a 0x1c0018001000a 0xb64000c0250016 0x1600480008007) (w 0x2003c2d70001 0x4c0004009801e 0x3613180008017 0x171c1b18af50de5)))))))) (q (q (q (w 0x14004800b0002 0x40068104800b 0x454c87108013 0x2435e8097065e) (w 0xc000800d000a 0x1af2002c881000e 0x1c29c8541012e 0xc9a004c0010006)) (q (w 0x438a80210aaa 0x214001c0070006 0x4002871f0012 0x1c7c0048084800b) (w 0x4001800509c6 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h79 h92 h95 h96 h109 h119 h123 h124 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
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
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1189,Z2286,Z3921⟩,⟨Z345,(R (R Z1471 u31 31) u157 157),Z2594,(R Z3998 u109 109)⟩,⟨Z634,Z1795,(R u119 Z2888 119),(R Z4073 u96 96)⟩,⟨(R u82 Z907 82),Z2057,(R Z3229 u128 128),Z4153⟩⟩,⟨⟨(R u65 Z127 65),Z1236,Z2368,Z3939⟩,⟨(R u1 Z421 1),Z1507,(R u124 Z2681 124),Z4022⟩,⟨Z720,Z1875,(R (R Z2961 u123 123) u125 125),Z4093⟩,⟨Z961,(R u98 Z2148 98),Z3325,Z961⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1306 18),(R u63 Z2396 63),Z3957⟩,⟨(R Z509 u66 66),(R (R (R Z1628 u28 28) u31 31) u160 160),(R u119 Z2739 119),Z4039⟩,⟨Z783,(R u98 Z1950 98),(R u63 Z3036 63),Z4111⟩,⟨Z1038,Z2198,Z3774,Z1038⟩⟩,⟨⟨Z289,(R u92 Z1370 92),(R (R Z2486 u111 111) u128 128),(R Z3976 u79 79)⟩,⟨Z554,(R u98 Z1732 98),(R u127 (R u119 Z2834 119) 127),Z4056⟩,⟨Z818,Z2025,(R u63 Z3139 63),(R Z4130 u109 109)⟩,⟨(R u82 Z1109 82),Z2253,Z3902,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1199,(R Z2302 u173 173),(R Z3925 u96 96)⟩,⟨(R Z352 u79 79),Z1481,(R (R Z2616 u55 55) u179 179),Z4008⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1827 98),Z2897,(R Z4078 u96 96)⟩,⟨(R u82 Z914 82),Z2076,(R u63 Z3237 63),Z4158⟩⟩,⟨⟨Z172,Z1265,Z2374,Z3944⟩,⟨(R u65 Z441 65),Z1515,(R u124 Z2693 124),Z4026⟩,⟨Z735,(R Z1900 u109 109),(R u124 Z2992 124),Z4097⟩,⟨Z967,(R u98 Z2160 98),Z3495,Z967⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1325 82) 92),(R u63 Z2402 63),(R Z3963 u79 79)⟩,⟨Z517,Z1659,Z2779,Z4043⟩,⟨Z787,(R (R Z1982 u55 55) u167 167),(R u124 (R u92 Z3112 92) 124),Z4116⟩,⟨Z1057,(R (R Z2217 u111 111) u123 123),Z3848,Z1057⟩⟩,⟨⟨Z300,(R u124 (R u92 Z1424 92) 124),Z2512,Z3982⟩,⟨Z565,(R u98 Z1739 98),(R u127 (R u119 Z2843 119) 127),Z4060⟩,⟨(R (R Z828 u79 79) u96 96),Z2041,(R Z3198 u190 190),Z4136⟩,⟨(R u82 Z1120 82),(R u124 Z2257 124),Z3906,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,Z2333,Z3929⟩,⟨Z400,(R (R Z1497 u95 95) u125 125),(R u119 Z2626 119),Z4012⟩,⟨Z700,(R u98 Z1837 98),(R Z2933 u185 185),Z4082⟩,⟨Z924,Z2100,(R u63 Z3266 63),Z4164⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R Z2378 u109 109),Z3948⟩,⟨(R u65 Z449 65),Z1534,(R (R Z2721 u55 55) u181 181),Z4030⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 Z1936 98),Z2998,Z4103⟩,⟨(R u82 Z1008 82),Z2173,Z3635,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R Z2459 u176 176),(R Z3967 u79 79)⟩,⟨Z524,(R u34 (R u1 Z1669 1) 34),Z2788,Z4047⟩,⟨Z792,(R u119 Z1990 119),(R u63 Z3125 63),Z4120⟩,⟨Z1064,(R (R Z2222 u111 111) u123 123),Z3866,Z1064⟩⟩,⟨⟨Z314,(R u124 (R u92 Z1436 92) 124),Z2539,Z3986⟩,⟨(R u92 Z597 92),Z1746,(R u127 (R u119 Z2850 119) 127),(R Z4065 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3220,Z4141⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2262,Z3911,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1230 u96 96),Z2341,Z3934⟩,⟨Z404,Z1501,(R Z2644 u123 123),Z4018⟩,⟨Z715,(R u98 Z1841 98),Z2948,Z4086⟩,⟨Z941,(R Z2115 u109 109),(R u63 Z3273 63),Z941⟩⟩,⟨⟨(R u1 Z211 1),Z1283,(R u63 Z2388 63),Z3952⟩,⟨Z486,Z1546,(R u119 Z2727 119),(R Z4035 u96 96)⟩,⟨Z779,(R u98 Z1943 98),(R u63 Z3029 63),Z4107⟩,⟨(R u82 Z1012 82),(R Z2191 u171 171),Z3703,(R u82 Z1012 82)⟩⟩,⟨⟨Z281,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2476,(R (R Z3971 u79 79) u109 109)⟩,⟨Z542,(R u98 (R u65 Z1695 65) 98),Z2799,Z4052⟩,⟨Z796,Z2016,(R u63 Z3135 63),(R Z4126 u109 109)⟩,⟨(R u18 Z1083 18),Z2236,(R Z3897 u79 79),(R u18 Z1083 18)⟩⟩,⟨⟨Z330,Z1455,(R u98 (R u82 Z2577 82) 98),Z3993⟩,⟨Z622,Z1781,(R (R Z2880 u55 55) u184 184),(R (R Z4069 u96 96) u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,(R (R Z3224 u125 125) u128 128),Z4146⟩,⟨(R u119 Z1168 119),(R u124 Z2268 124),Z3915,(R u119 Z1168 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1190,(R Z2297 u173 173),Z3922⟩,⟨(R Z347 u79 79),(R (R Z1473 u31 31) u157 157),Z2602,Z4000⟩,⟨Z650,Z1796,(R u119 Z2889 119),(R Z4074 u96 96)⟩,⟨(R u82 Z909 82),Z2058,(R u63 Z3232 63),Z4154⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2369,(R Z3940 u79 79)⟩,⟨(R u65 Z434 65),Z1509,(R u124 Z2682 124),Z4023⟩,⟨Z721,Z1882,(R (R Z2964 u123 123) u125 125),Z4094⟩,⟨Z963,(R u98 Z2151 98),Z3327,Z963⟩⟩,⟨⟨(R u65 Z226 65),(R u92 (R u82 Z1316 82) 92),(R u63 Z2398 63),Z3958⟩,⟨(R Z510 u66 66),(R (R (R Z1629 u28 28) u31 31) u160 160),(R Z2751 u125 125),(R Z4040 u109 109)⟩,⟨Z784,Z1955,(R u63 Z3037 63),Z4113⟩,⟨Z1039,Z2200,Z3813,Z1039⟩⟩,⟨⟨(R Z295 u66 66),(R u92 Z1375 92),(R Z2487 u128 128),(R Z3977 u79 79)⟩,⟨Z558,(R u98 Z1735 98),(R u127 (R u119 Z2837 119) 127),Z4057⟩,⟨Z821,Z2028,(R u63 Z3140 63),(R Z4132 u109 109)⟩,⟨(R u82 Z1113 82),Z2254,(R Z3903 u96 96),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1200,Z2329,Z3926⟩,⟨Z353,(R Z1494 u95 95),(R (R Z2620 u55 55) u179 179),Z4009⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1828 98),(R Z2911 u128 128),Z4079⟩,⟨(R u82 (R Z916 u66 66) 82),Z2088,(R u63 Z3239 63),Z4159⟩⟩,⟨⟨Z176,Z1267,Z2375,Z3945⟩,⟨(R u65 Z443 65),Z1516,Z2696,Z4027⟩,⟨Z737,(R Z1903 u109 109),(R u124 Z2994 124),Z4098⟩,⟨Z970,(R u98 Z2161 98),Z3496,Z970⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1328 82) 92),Z2435,(R Z3964 u79 79)⟩,⟨Z518,(R u34 (R u1 Z1663 1) 34),Z2781,Z4044⟩,⟨Z789,(R (R Z1983 u55 55) u167 167),(R u124 (R u92 Z3113 92) 124),Z4117⟩,⟨Z1058,(R Z2218 u111 111),Z3852,Z1058⟩⟩,⟨⟨Z308,(R u92 Z1428 92),Z2525,Z3983⟩,⟨Z592,(R u98 Z1740 98),(R u127 (R u119 Z2846 119) 127),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),Z2042,(R Z3199 u190 190),Z4137⟩,⟨(R u82 Z1121 82),Z2258,Z3907,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,Z2336,(R Z3930 u109 109)⟩,⟨Z401,(R Z1498 u125 125),(R u119 Z2632 119),Z4015⟩,⟨Z701,(R u98 Z1838 98),(R Z2935 u185 185),(R Z4083 u109 109)⟩,⟨Z934,Z2106,(R u63 Z3267 63),Z4166⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R Z2379 u109 109),Z3949⟩,⟨(R u65 Z450 65),Z1535,(R (R Z2722 u55 55) u181 181),Z4031⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 Z1937 98),(R u124 Z3003 124),(R Z4104 u109 109)⟩,⟨(R u82 Z1009 82),Z2180,Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨Z244,Z1356,(R Z2460 u176 176),(R Z3968 u79 79)⟩,⟨Z529,(R u98 (R u65 Z1689 65) 98),Z2793,Z4049⟩,⟨Z793,(R Z2006 u111 111),(R u63 Z3126 63),Z4121⟩,⟨Z1069,Z2223,Z3868,Z1069⟩⟩,⟨⟨Z317,(R u124 (R u92 Z1440 92) 124),(R u34 (R u18 Z2551 18) 34),(R Z3987 u96 96)⟩,⟨Z613,Z1763,(R u127 (R u119 Z2852 119) 127),(R Z4066 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3221,Z4142⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u124 Z2265 124),Z3912,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1232 u96 96),Z2343,Z3935⟩,⟨Z405,Z1502,Z2647,(R Z4019 u96 96)⟩,⟨Z717,Z1850,Z2958,Z4090⟩,⟨Z948,(R u34 Z2119 34),(R u63 Z3274 63),Z948⟩⟩,⟨⟨(R u1 Z212 1),Z1285,(R u63 Z2390 63),Z3954⟩,⟨Z489,(R Z1547 u96 96),(R u119 Z2730 119),Z4036⟩,⟨Z780,(R u98 Z1944 98),(R u63 Z3030 63),Z4108⟩,⟨Z1023,(R Z2193 u171 171),Z3756,Z1023⟩⟩,⟨⟨Z282,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2482 u111 111) u128 128),(R Z3972 u79 79)⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),Z2800,Z4053⟩,⟨Z797,Z2019,(R u63 Z3136 63),(R Z4127 u109 109)⟩,⟨(R u82 Z1103 82),Z2241,Z3899,(R u82 Z1103 82)⟩⟩,⟨⟨Z332,Z1456,(R u98 (R u82 Z2583 82) 98),Z3994⟩,⟨Z628,Z1789,(R (R Z2881 u55 55) u184 184),(R Z4070 u96 96)⟩,⟨(R u82 Z901 82),Z2054,(R (R Z3225 u125 125) u128 128),Z4148⟩,⟨(R Z1176 u95 95),(R u124 Z2269 124),Z3917,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1191,(R Z2299 u173 173),Z3923⟩,⟨(R Z350 u79 79),Z1478,Z2603,Z4005⟩,⟨Z652,(R u34 Z1810 34),(R u119 Z2891 119),(R Z4075 u96 96)⟩,⟨(R u82 Z910 82),Z2060,(R u63 Z3233 63),Z4155⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2370,Z3942⟩,⟨(R u65 Z437 65),Z1510,(R u124 Z2690 124),(R Z4024 u109 109)⟩,⟨Z722,Z1894,Z2965,Z4095⟩,⟨Z964,(R u98 Z2154 98),Z3328,Z964⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R u63 Z2399 63),Z3960⟩,⟨Z512,(R (R Z1630 u31 31) u160 160),Z2753,Z4041⟩,⟨Z785,Z1958,(R Z3042 u60 60),(R Z4114 u109 109)⟩,⟨Z1051,Z2205,Z3814,Z1051⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1393 u95 95) u123 123),Z2488,(R Z3978 u79 79)⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R u127 (R u119 Z2840 119) 127),Z4058⟩,⟨(R (R Z824 u79 79) u96 96),Z2031,Z3177,Z4134⟩,⟨(R u82 Z1115 82),(R u124 Z2255 124),Z3904,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1202,Z2330,Z3927⟩,⟨Z391,(R (R Z1495 u95 95) u125 125),(R u119 Z2621 119),Z4010⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1829 98),Z2912,Z4080⟩,⟨Z917,Z2093,(R u63 Z3242 63),Z4161⟩⟩,⟨⟨Z184,Z1268,(R Z2376 u109 109),(R Z3946 u96 96)⟩,⟨(R u65 Z446 65),Z1532,Z2700,Z4028⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 Z1911 34),(R u124 Z2995 124),Z4101⟩,⟨(R u92 (R u82 Z998 82) 92),Z2166,Z3506,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1329 82) 92),(R Z2456 u176 176),(R Z3965 u79 79)⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),Z2782,Z4045⟩,⟨Z790,(R (R Z1984 u55 55) u167 167),(R u124 (R u92 Z3117 92) 124),Z4118⟩,⟨Z1059,(R (R Z2219 u111 111) u123 123),Z3854,Z1059⟩⟩,⟨⟨Z309,(R u124 (R u92 Z1429 92) 124),Z2537,Z3984⟩,⟨Z593,(R u98 Z1742 98),(R u127 (R u119 Z2847 119) 127),Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),Z2044,(R Z3200 u190 190),Z4138⟩,⟨Z1126,(R u124 Z2259 124),(R Z3908 u109 109),Z1126⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1224,Z2338,Z3931⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),(R u119 Z2633 119),Z4016⟩,⟨Z707,(R u98 Z1839 98),Z2946,(R Z4084 u109 109)⟩,⟨Z935,(R Z2111 u109 109),(R u63 Z3268 63),Z935⟩⟩,⟨⟨Z194,Z1280,(R Z2380 u109 109),Z3950⟩,⟨(R u65 Z452 65),Z1536,(R (R Z2724 u55 55) u181 181),Z4033⟩,⟨Z777,(R u98 Z1938 98),(R u124 Z3004 124),Z4105⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2186,Z3641,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z275,Z1357,Z2472,(R Z3969 u79 79)⟩,⟨Z531,(R u98 (R u65 Z1692 65) 98),Z2794,(R Z4050 u96 96)⟩,⟨Z794,Z2011,(R u63 Z3127 63),Z4123⟩,⟨Z1072,Z2224,Z3895,Z1072⟩⟩,⟨⟨Z320,(R (R u92 Z1441 92) u96 96),(R u34 (R u18 Z2560 18) 34),(R Z3988 u96 96)⟩,⟨Z618,Z1777,(R u119 Z2855 119),(R Z4067 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,Z3222,Z4144⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u124 Z2266 124),Z3913,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1233 u96 96),Z2345,Z3936⟩,⟨Z406,Z1503,Z2654,Z4020⟩,⟨Z718,Z1852,(R (R Z2959 u123 123) u125 125),Z4091⟩,⟨Z951,(R u34 Z2131 34),Z3317,Z951⟩⟩,⟨⟨(R u1 Z213 1),Z1286,(R u63 Z2392 63),Z3955⟩,⟨Z497,(R Z1548 u96 96),Z2733,Z4037⟩,⟨Z781,(R u98 Z1948 98),(R u63 Z3031 63),Z4109⟩,⟨Z1025,(R Z2195 u171 171),Z3767,Z1025⟩⟩,⟨⟨Z287,(R (R Z1367 u31 31) u155 155),(R (R Z2484 u111 111) u128 128),(R Z3974 u79 79)⟩,⟨Z547,(R u98 Z1730 98),Z2801,Z4054⟩,⟨Z814,Z2020,(R u63 Z3137 63),(R Z4128 u109 109)⟩,⟨(R u82 Z1107 82),Z2250,Z3900,(R u82 Z1107 82)⟩⟩,⟨⟨Z333,(R (R Z1469 u31 31) u157 157),(R u98 (R u82 Z2586 82) 98),Z3995⟩,⟨Z631,Z1790,(R (R Z2883 u55 55) u184 184),(R Z4071 u96 96)⟩,⟨(R u82 Z902 82),Z2055,(R (R Z3226 u125 125) u128 128),Z4151⟩,⟨Z1182,Z2271,Z3918,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1192,(R Z2300 u173 173),Z3924⟩,⟨(R Z351 u79 79),Z1479,(R (R Z2615 u55 55) u179 179),Z4006⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1826 98),(R u119 Z2895 119),(R Z4076 u96 96)⟩,⟨(R u82 Z912 82),Z2064,(R u63 Z3235 63),Z4157⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2371,Z3943⟩,⟨(R u65 Z440 65),Z1513,(R u124 Z2691 124),Z4025⟩,⟨Z723,(R Z1899 u109 109),(R Z2989 u60 60),Z4096⟩,⟨Z966,(R u98 Z2157 98),Z3488,Z966⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R u63 Z2401 63),(R Z3962 u79 79)⟩,⟨Z513,(R (R (R Z1631 u28 28) u31 31) u160 160),Z2755,Z4042⟩,⟨Z786,(R (R Z1979 u55 55) u167 167),(R u124 Z3111 124),Z4115⟩,⟨Z1052,Z2211,Z3823,Z1052⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1423 92),Z2499,(R Z3980 u79 79)⟩,⟨(R Z560 u79 79),(R u98 Z1737 98),(R u127 (R u119 Z2841 119) 127),Z4059⟩,⟨(R (R Z826 u79 79) u96 96),Z2039,Z3187,Z4135⟩,⟨(R u82 Z1119 82),Z2256,Z3905,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1211,Z2332,Z3928⟩,⟨Z398,(R (R Z1496 u95 95) u125 125),Z2623,Z4011⟩,⟨Z681,(R u98 Z1836 98),Z2926,Z4081⟩,⟨Z922,Z2094,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z4162⟩⟩,⟨⟨Z185,Z1273,(R Z2377 u109 109),Z3947⟩,⟨(R u65 Z447 65),Z1533,Z2708,Z4029⟩,⟨(R (R Z748 u31 31) u143 143),(R u98 Z1932 98),Z2997,Z4102⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2170,Z3613,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R Z2458 u176 176),(R (R Z3966 u79 79) u96 96)⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),Z2787,Z4046⟩,⟨Z791,(R u119 Z1987 119),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4119⟩,⟨Z1063,(R (R Z2221 u111 111) u123 123),Z3857,Z1063⟩⟩,⟨⟨Z310,(R u124 (R u92 Z1430 92) 124),Z2538,Z3985⟩,⟨(R u92 Z594 92),(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2849 119) 127),Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,(R Z3201 u190 190),Z4140⟩,⟨Z1129,(R u124 Z2261 124),Z3909,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,Z2339,Z3933⟩,⟨Z403,Z1500,(R u119 Z2639 119),Z4017⟩,⟨Z713,(R u98 Z1840 98),Z2947,Z4085⟩,⟨Z936,(R Z2112 u109 109),(R u63 Z3272 63),Z936⟩⟩,⟨⟨(R u1 Z206 1),Z1282,(R u63 Z2385 63),(R Z3951 u109 109)⟩,⟨Z455,Z1545,(R (R Z2726 u55 55) u181 181),Z4034⟩,⟨Z778,(R u98 Z1942 98),Z3016,Z4106⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2190,Z3665,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z276,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2474,(R Z3970 u79 79)⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),Z2795,Z4051⟩,⟨Z795,Z2013,(R u63 Z3128 63),(R Z4124 u109 109)⟩,⟨Z1075,Z2230,Z3896,Z1075⟩⟩,⟨⟨Z329,Z1447,(R u34 (R u18 Z2561 18) 34),Z3992⟩,⟨Z621,Z1780,Z2859,(R Z4068 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,Z3223,Z4145⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2267,Z3914,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1235,Z2367,Z3937⟩,⟨(R u1 Z417 1),Z1504,(R u124 Z2678 124),Z4021⟩,⟨Z719,Z1866,(R (R Z2960 u123 123) u125 125),Z4092⟩,⟨Z960,(R u98 Z2145 98),Z3318,Z960⟩⟩,⟨⟨(R u65 Z221 65),Z1287,(R u63 Z2394 63),Z3956⟩,⟨Z498,(R Z1552 u96 96),(R u119 Z2738 119),Z4038⟩,⟨Z782,(R u98 Z1949 98),(R u63 Z3035 63),Z4110⟩,⟨Z1037,(R Z2196 u171 171),Z3771,Z1037⟩⟩,⟨⟨Z288,(R u92 Z1369 92),(R (R Z2485 u111 111) u128 128),(R Z3975 u79 79)⟩,⟨Z548,(R u98 Z1731 98),Z2802,(R Z4055 u109 109)⟩,⟨Z816,Z2021,(R u63 Z3138 63),(R Z4129 u109 109)⟩,⟨(R u82 Z1108 82),(R u124 Z2252 124),Z3901,(R u82 Z1108 82)⟩⟩,⟨⟨Z342,(R (R Z1470 u31 31) u157 157),(R u98 (R u82 Z2587 82) 98),Z3996⟩,⟨Z633,Z1792,(R (R Z2884 u55 55) u184 184),(R Z4072 u96 96)⟩,⟨(R u82 Z906 82),Z2056,(R (R Z3227 u125 125) u128 128),Z4152⟩,⟨Z1187,Z2285,(R Z3919 u79 79),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
