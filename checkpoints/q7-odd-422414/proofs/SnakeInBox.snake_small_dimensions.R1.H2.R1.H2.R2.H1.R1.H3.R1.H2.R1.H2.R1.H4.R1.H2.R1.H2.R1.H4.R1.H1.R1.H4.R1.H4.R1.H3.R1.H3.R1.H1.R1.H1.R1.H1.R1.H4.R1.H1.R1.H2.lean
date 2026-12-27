import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574888 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8929061901273685835922) (lf 15637995687) (lf 136352327729216)) (node (lf 6493974569610265067656) (lf 68723839311925) (lf 136905574121656) (lf 16643981418)) (node (lf 6107144219) (lf 14027432077) (lf 85771570872336) (lf 6107144219)) (node (lf 1876137) (lf 66526963769431) (lf 1335392) (lf 1876137))) (node (node (lf 10134560903) (lf 100617327796375) (lf 138554371768492) (lf 16644595832)) (node (lf 14161240211) (lf 614467) (lf 4722929499901061201980) (lf 14161240211)) (node (lf 121506572230805) (lf 62128917192777) (lf 85772107743256) (lf 121506572230805)) (node (lf 11879653513) (lf 977398781112287384) (lf 639022) (lf 11879653513))) (node (node (lf 1812062219) (lf 106115288719513) (lf 2007157) (lf 14362165334)) (node (lf 5838659603) (lf 1026937276964864194) (lf 8658034753) (lf 5838659603)) (node (lf 4362346525) (lf 6241853525) (lf 138548666662936) (lf 4362346525)) (node (lf 26391433527310) (lf 139103053717661) (lf 12214550582) (lf 26391433527310))) (node (node (lf 1171471) (lf 549472143847866394) (lf 8121147479) (lf 917600)) (node (lf 84122774184073) (lf 15638143177) (lf 3178821) (lf 84122774184073)) (node (lf 105563922071704) (lf 65426781003799) (lf 138548935098396) (lf 105563922071704)) (node (lf 63225878470707) (lf 4722803383716721393744) (lf 12483076154) (lf 63225878470707)))) (node (node (node (lf 1597575) (lf 16443154611) (lf 127558517047462) (lf 14362001475)) (node (lf 7674638256168252850312) (lf 1581121) (lf 8389615731) (lf 16912449648)) (node (lf 3959644171) (lf 44535523139599) (lf 102264245534736) (lf 3959644171)) (node (lf 1026919682631073954) (lf 53332287332377) (lf 917539) (lf 1026919682631073954))) (node (node (lf 13355835527) (lf 100617260679318) (lf 65428660183123) (lf 786510)) (node (lf 117108257235091) (lf 1728707) (lf 16980476124) (lf 117108257235091)) (node (lf 990879889489084556) (lf 63228026200147) (lf 102264782405656) (lf 990879889489084556)) (node (lf 1400875) (lf 4501428942933745877018) (lf 827438) (lf 1400875))) (node (node (lf 11476770955) (lf 106115288703129) (lf 139104664576213) (lf 138552827412566)) (node (lf 100615582834835) (lf 14430052551) (lf 3162371) (lf 100615582834835)) (node (lf 6509830169) (lf 14295916693) (lf 102265050841116) (lf 6509830169)) (node (lf 35737416622125) (lf 138553297895580) (lf 12214681654) (lf 35737416622125))) (node (node (lf 5301739535) (lf 102816283967642) (lf 7986667575) (lf 868453)) (node (lf 101715094462601) (lf 50033081294923) (lf 3162439) (lf 101715094462601)) (node (lf 811043) (lf 4353854987594686316566) (lf 12215148598) (lf 811043)) (node (lf 133602945179827) (lf 1859683) (lf 133053390143546) (lf 133602945179827)))) (node (node (node (lf 1335443) (lf 1499191) (lf 136904835670185) (lf 1597536)) (node (lf 5570224147) (lf 576496490189815840) (lf 8255332459) (lf 5570224147)) (node (lf 102814874558611) (lf 423381800648753166) (lf 117657408552976) (lf 102814874558611)) (node (lf 12282306727) (lf 136903762043093) (lf 16643981347) (lf 12282306727))) (node (node (lf 7305658333200028598407) (lf 66524279136281) (lf 134706483716307) (lf 917582)) (node (lf 954862087250813074) (lf 1679555) (lf 1007735) (lf 954862087250813074)) (node (lf 1812127759) (lf 102158438002440724053245970) (lf 117657945423896) (lf 1812127759)) (node (lf 1417261) (lf 53332555817045) (lf 16241279022) (lf 1417261))) (node (node (lf 13624369291) (lf 136902151184537) (lf 139104933028021) (lf 868442)) (node (lf 118209782161559) (lf 1646665) (lf 3326211) (lf 118209782161559)) (node (lf 53328528777241) (lf 16443482325) (lf 117658213859356) (lf 53328528777241)) (node (lf 62125695688721) (lf 6510338127) (lf 138550679928886) (lf 62125695688721))) (node (node (lf 3154239495) (lf 102816283967642) (lf 66528305946681) (lf 16241279077)) (node (lf 6789122479188201341064) (lf 99740291179273090748661770) (lf 3244369) (lf 6789122479188201341064)) (node (lf 1859747) (lf 972895731106496662) (lf 1597603) (lf 1859747)) (node (lf 102816619585683) (lf 1876195) (lf 12885540928) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 531455546046595094) (lf 549498535348355114) (lf 1597552)) (node (lf 10403111059) (lf 12953518240) (lf 8255266875) (lf 10403111059)) (node (lf 102265051635850) (lf 62128917192783) (lf 9664593936) (lf 102265051635850)) (node (lf 11879653543) (lf 136903762043033) (lf 12214255662) (lf 11879653543))) (node (node (lf 110511187435657) (lf 66524816023577) (lf 134156727894226) (lf 14362034262)) (node (lf 1677910023) (lf 1876169) (lf 8658067553) (lf 1677910023)) (node (lf 51678791516174) (lf 963886882651390098) (lf 10201415704) (lf 51678791516174)) (node (lf 11879686285) (lf 68725718605853) (lf 105565330604086) (lf 11879686285))) (node (node (lf 112710479093899) (lf 9150449853405299277976) (lf 9150688575524852891828) (lf 16912449626)) (node (lf 963853893275631750) (lf 14564270279) (lf 3326245) (lf 963853893275631750)) (node (lf 106113677893785) (lf 48934106587159) (lf 10469851164) (lf 106113677893785)) (node (lf 106114751733905) (lf 778331) (lf 12482887738) (lf 106114751733905))) (node (node (lf 9664848006) (lf 68723839311931) (lf 136905641238713) (lf 16912449637)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 3252619) (lf 7969822190145161576584)) (node (lf 1417379) (lf 118211594469526) (lf 14362632278) (lf 1417379)) (node (lf 6863008549520194945170) (lf 1908963) (lf 15369502784) (lf 6863008549520194945170))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 1859783) (lf 138551351017536)) (node (lf 7674566190327676371080) (lf 68723839311917) (lf 136905573990584) (lf 16912449642)) (node (lf 50031738724379) (lf 15906611405) (lf 10939924496) (lf 50031738724379)) (node (lf 1482925) (lf 53332287348761) (lf 1876131) (lf 1482925))) (node (node (lf 13355786375) (lf 101167352135846) (lf 130307430383788) (lf 16913031292)) (node (lf 14161436819) (lf 680003) (lf 4722929499900524331068) (lf 14161436819)) (node (lf 720662262378037388) (lf 62128917192721) (lf 10939990040) (lf 720662262378037388)) (node (lf 15637815465) (lf 1117012018828214424) (lf 14362001454) (lf 15637815465))) (node (node (lf 5033287691) (lf 136902151184567) (lf 68727597867123) (lf 14362214486)) (node (lf 3691175943) (lf 1630279) (lf 8657969249) (lf 3691175943)) (node (lf 6509830173) (lf 14564368595) (lf 10940022812) (lf 6509830173)) (node (lf 26391433494542) (lf 139103053652125) (lf 12214599734) (lf 26391433494542))) (node (node (lf 1140973579) (lf 549472143847800858) (lf 8121147447) (lf 16241279072)) (node (lf 101715094462613) (lf 14564270217) (lf 3195205) (lf 101715094462613)) (node (lf 319523) (lf 4353854988144777773126) (lf 376867) (lf 319523)) (node (lf 92487031301390908245950482) (lf 4722803383716721393696) (lf 15369453626) (lf 92487031301390908245950482)))) (node (node (node (lf 1204363) (lf 12416622741) (lf 66528037642313) (lf 14362894422)) (node (lf 7674638256168252833928) (lf 576496490458316848) (lf 8389615723) (lf 136355683172466)) (node (lf 6107127819) (lf 423382350740144198) (lf 105562780467216) (lf 6107127819)) (node (lf 1368103) (lf 66526963769417) (lf 1335408) (lf 1368103))) (node (node (lf 11208417415) (lf 1515577) (lf 4501537042520553046098) (lf 827470)) (node (lf 99516339658901) (lf 1859779) (lf 139104597410012) (lf 99516339658901)) (node (lf 990878240020267148) (lf 63228026216531) (lf 105563317338136) (lf 990878240020267148)) (node (lf 58827831894059) (lf 4501428942933745811482) (lf 1876014) (lf 58827831894059))) (node (node (lf 10403045515) (lf 136902151184565) (lf 139104664576181) (lf 786522)) (node (lf 118207768879251) (lf 118210990497927) (lf 3187075) (lf 118207768879251)) (node (lf 4362346513) (lf 14832836821) (lf 105563585773596) (lf 4362346513)) (node (lf 35737416622121) (lf 138553297830044) (lf 12214730806) (lf 35737416622121))) (node (node (lf 43433863553039) (lf 12550815914) (lf 2039929) (lf 1876074)) (node (lf 119309428007063) (lf 58829979639883) (lf 3211591) (lf 119309428007063)) (node (lf 1368227) (lf 119311441748119) (lf 12482723875) (lf 1368227)) (node (lf 102816485367955) (lf 1089996469384528034) (lf 136351925076026) (lf 102816485367955)))) (node (node (node (lf 1597587) (lf 65424767508519) (lf 1117020815994978472) (lf 1876163)) (node (lf 5570256915) (lf 106115288670369) (lf 8255332443) (lf 5570256915)) (node (lf 102814874558603) (lf 1712209) (lf 9664413712) (lf 102814874558603)) (node (lf 12282290311) (lf 119311441764505) (lf 16644333688) (lf 12282290311))) (node (node (lf 84122371432583) (lf 35737953542169) (lf 134706483716275) (lf 16241279054)) (node (lf 954862087519248530) (lf 1745091) (lf 70376932425822) (lf 954862087519248530)) (node (lf 51679194202134) (lf 133605092925651) (lf 10201284632) (lf 51679194202134)) (node (lf 4094009387) (lf 53332555817037) (lf 16643981358) (lf 4094009387))) (node (node (lf 7453250302387237781643) (lf 136901614182553) (lf 136905641074869) (lf 917594)) (node (lf 118209782145171) (lf 5436416071) (lf 3350935) (lf 118209782145171)) (node (lf 53330676293661) (lf 14832803989) (lf 10469720092) (lf 53330676293661)) (node (lf 62126769446957) (lf 794719) (lf 105565599039546) (lf 62126769446957))) (node (node (lf 5301723143) (lf 35738222026805) (lf 4722911483303528562776) (lf 16242221170)) (node (lf 7969714099905612644488) (lf 13624688778) (lf 3162451) (lf 7969714099905612644488)) (node (lf 434211) (lf 118761685926038) (lf 639011) (lf 434211)) (node (lf 133603213631667) (lf 1908965) (lf 117660629778496) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 101717107957927) (lf 1941613) (lf 16241279043)) (node (lf 12013723795) (lf 12953452704) (lf 8255135803) (lf 12013723795)) (node (lf 102264984453258) (lf 53331750412305) (lf 133050571571216) (lf 102264984453258)) (node (lf 12416524455) (lf 136903762026649) (lf 12885426222) (lf 12416524455))) (node (node (lf 900812294115631238) (lf 106115288719541) (lf 134156727894194) (lf 14362083414)) (node (lf 3691192343) (lf 1745101) (lf 8658067521) (lf 3691192343)) (node (lf 1318945) (lf 1089987672217763986) (lf 10201464856) (lf 1318945)) (node (lf 15906250925) (lf 68725987057749) (lf 13087719478) (lf 15906250925))) (node (node (lf 95118293082253) (lf 1531963) (lf 9298262528114529304756) (lf 827488)) (node (lf 963870385950048390) (lf 15638012103) (lf 3309875) (lf 963870385950048390)) (node (lf 106113677893777) (lf 48934106488855) (lf 10469900316) (lf 106113677893777)) (node (lf 105564995944616) (lf 778327) (lf 117660227125306) (lf 105564995944616))) (node (node (lf 1187857) (lf 68723570860085) (lf 136905641107641) (lf 16913309820)) (node (lf 7969822190145161560200) (lf 14832738507) (lf 3187075) (lf 7969822190145161560200)) (node (lf 1482915) (lf 1777753) (lf 737315) (lf 1482915)) (node (lf 8929061901273753084066) (lf 15638225095) (lf 12885770304) (lf 8929061901273753084066))))) (node (node (node (node (lf 1204359) (lf 12416622771) (lf 1859751) (lf 639043)) (node (lf 7674638247921714299016) (lf 68723839311901) (lf 1121530463204868280) (lf 16241279088)) (node (lf 3959644179) (lf 14832738445) (lf 9664053264) (lf 3959644179)) (node (lf 1876141) (lf 66526426882073) (lf 868387) (lf 1876141))) (node (node (lf 10134610055) (lf 101167352135830) (lf 1990771) (lf 14362001486)) (node (lf 7748434236364146507923) (lf 1630403) (lf 16980541676) (lf 7748434236364146507923)) (node (lf 8117288054694580748428) (lf 101553901283135817486237712) (lf 10200924184) (lf 8117288054694580748428)) (node (lf 15637881001) (lf 51133398278171) (lf 737326) (lf 15637881001))) (node (node (lf 2885902347) (lf 136901614297257) (lf 139104933028083) (lf 133055269191766)) (node (lf 5838659591) (lf 12027628456416746422278) (lf 8657969217) (lf 5838659591)) (node (lf 2214797329) (lf 14832804051) (lf 10469359644) (lf 2214797329)) (node (lf 25841342136334) (lf 138553297895628) (lf 12214640694) (lf 25841342136334))) (node (node (lf 1140973575) (lf 549471593488007194) (lf 7986896983) (lf 16643981408)) (node (lf 119307280507029) (lf 15638012041) (lf 3227973) (lf 119307280507029)) (node (lf 352291) (lf 4353854988144777773078) (lf 1335342) (lf 352291)) (node (lf 102816619602099) (lf 4722803383716721328160) (lf 12483117114) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 16712016073) (lf 737347)) (node (lf 1812127763) (lf 576496490458316832) (lf 8389615707) (lf 138554706460786)) (node (lf 6107389979) (lf 423382350740144142) (lf 13087408144) (lf 6107389979)) (node (lf 30239724216359) (lf 53332287234073) (lf 16241279011) (lf 30239724216359))) (node (node (lf 13355901063) (lf 35737953558553) (lf 4501537042520552914994) (lf 1876046)) (node (lf 117108525703317) (lf 11953940565911115726914) (lf 1056891) (lf 117108525703317)) (node (lf 990879889489035404) (lf 63227757748243) (lf 13087473688) (lf 990879889489035404)) (node (lf 102815948431499) (lf 4501428942383386017818) (lf 868398) (lf 102815948431499))) (node (node (lf 11476787339) (lf 106115288604825) (lf 134706483601589) (lf 827482)) (node (lf 100615582834823) (lf 14430036103) (lf 3227907) (lf 100615582834823)) (node (lf 6509830161) (lf 16443449557) (lf 13087506460) (lf 6509830161)) (node (lf 35737416622097) (lf 6510338139) (lf 133053121708086) (lf 35737416622097))) (node (node (lf 3154239499) (lf 12550815898) (lf 66528440393817) (lf 917605)) (node (lf 119307817394325) (lf 50033081278475) (lf 3342663) (lf 119307817394325)) (node (lf 1400995) (lf 119311441649815) (lf 12483584058) (lf 1400995)) (node (lf 133603213615283) (lf 827491) (lf 138550948364346) (lf 133603213615283)))) (node (node (node (lf 873787397950750854) (lf 65424633258023) (lf 549498535348551754) (lf 868419)) (node (lf 10403094675) (lf 106115221553312) (lf 8255332411) (lf 10403094675)) (node (lf 85772310036618) (lf 53331750412365) (lf 9664462864) (lf 85772310036618)) (node (lf 819747502366670982) (lf 136903762043081) (lf 16912449571) (lf 819747502366670982))) (node (node (lf 92919001325703) (lf 66524816023605) (lf 134706483585203) (lf 16643981390)) (node (lf 1237015) (lf 1679561) (lf 8658067577) (lf 1237015)) (node (lf 51679194202126) (lf 118211795902611) (lf 10201333784) (lf 51679194202126)) (node (lf 11879686315) (lf 68725987057755) (lf 16912449582) (lf 11879686315))) (node (node (lf 86321394720907) (lf 7084382990303170461848) (lf 9298276040563618513108) (lf 16241279066)) (node (lf 118209782145159) (lf 5973286983) (lf 3244315) (lf 118209782145159)) (node (lf 53330676293657) (lf 16443416725) (lf 10469769244) (lf 53330676293657)) (node (lf 62126769446929) (lf 6376087639) (lf 12482797626) (lf 62126769446929))) (node (node (lf 5301985295) (lf 35738222026797) (lf 4722911483303528431672) (lf 16643981413)) (node (lf 7969822190145161576596) (lf 1679437) (lf 3342675) (lf 7969822190145161576596)) (node (lf 10773348927599370633250) (lf 972895731106496662) (lf 1335374) (lf 10773348927599370633250)) (node (lf 133602945163411) (lf 1941733) (lf 12885639232) (lf 133602945163411)))) (node (node (node (lf 2617434119) (lf 101717107957911) (lf 68727060930667) (lf 16241942642)) (node (lf 14161207443) (lf 106115221553312) (lf 2072701) (lf 14161207443)) (node (lf 1286173) (lf 62127843434513) (lf 136349106503696) (lf 1286173)) (node (lf 15637749927) (lf 136903761928345) (lf 548910) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 136901614297269) (lf 134156727763122) (lf 14362124374)) (node (lf 5838675991) (lf 1876173) (lf 8658034801) (lf 5838675991)) (node (lf 2214830105) (lf 5973385299) (lf 133051108442136) (lf 2214830105)) (node (lf 15906218125) (lf 68725987057741) (lf 12214452278) (lf 15906218125))) (node (node (lf 112710479126669) (lf 33539064422427) (lf 9298276040562678857908) (lf 1876064)) (node (lf 1253401) (lf 13490512009) (lf 3326269) (lf 1253401)) (node (lf 106113677861009) (lf 65426915254295) (lf 133051376877596) (lf 106113677861009)) (node (lf 97318323159184) (lf 778319) (lf 12482986042) (lf 97318323159184))) (node (node (lf 97316511015053) (lf 68723570860077) (lf 136904835801273) (lf 917610)) (node (lf 1269787) (lf 14832771277) (lf 3219847) (lf 1269787)) (node (lf 1417385) (lf 53332287348821) (lf 1335386) (lf 1417385)) (node (lf 8929043885775664726162) (lf 1908935) (lf 12885819456) (lf 8929043885775664726162))))) (node (node (node (node (lf 1335431) (lf 12148170901) (lf 1630375) (lf 1597518)) (node (lf 7674638256168252850316) (lf 95509714816837451367415836) (lf 136904768684216) (lf 16643981424)) (node (lf 6107127827) (lf 8707854109071898132620) (lf 100065222246416) (lf 6107127827)) (node (lf 1876149) (lf 66526963769429) (lf 1335402) (lf 1876149))) (node (node (lf 11208351879) (lf 101167352037526) (lf 65428794531939) (lf 737358)) (node (lf 86321931657363) (lf 1663171) (lf 16980541660) (lf 86321931657363)) (node (lf 990879889489084564) (lf 1728595) (lf 100065759117336) (lf 990879889489084564)) (node (lf 15637749897) (lf 4501428942933745877066) (lf 786478) (lf 15637749897))) (node (node (lf 10403029131) (lf 136901614297241) (lf 136905641320629) (lf 136353804124246)) (node (lf 5838921751) (lf 12027664485213765386246) (lf 8657838145) (lf 5838921751)) (node (lf 4362346521) (lf 16443416787) (lf 100066027552796) (lf 4362346521)) (node (lf 1450033) (lf 121510263619740) (lf 15369420854) (lf 1450033))) (node (node (lf 3154255887) (lf 102816351084699) (lf 7986896951) (lf 16912449632)) (node (lf 119307817394327) (lf 8560262142083443769480) (lf 3342661) (lf 119307817394327)) (node (lf 417827) (lf 4353854988144777674774) (lf 12214255651) (lf 417827)) (node (lf 100617462112403) (lf 4722803383716452892704) (lf 12483166266) (lf 100617462112403)))) (node (node (node (lf 1597579) (lf 1098979476296319124) (lf 16712016041) (lf 1597530)) (node (lf 3422740499) (lf 576496490458251296) (lf 8389615675) (lf 138555109113976)) (node (lf 85232590957988797898440714) (lf 423382350740111374) (lf 9664315408) (lf 85232590957988797898440714)) (node (lf 30239724199943) (lf 66526963769369) (lf 16241680498) (lf 30239724199943))) (node (node (lf 13356032135) (lf 66524816023607) (lf 4501537041969656250418) (lf 868430)) (node (lf 954848893111279762) (lf 1646787) (lf 1056887) (lf 954848893111279762)) (node (lf 2214813711) (lf 63228026183699) (lf 10201186328) (lf 2214813711)) (node (lf 94569476931722) (lf 1810525) (lf 917550) (lf 94569476931722))) (node (node (lf 11476885643) (lf 136902151184553) (lf 139104933028053) (lf 1876058)) (node (lf 118207768879239) (lf 963880284776317062) (lf 3293443) (lf 118207768879239)) (node (lf 6510092321) (lf 14564368533) (lf 10469621788) (lf 6510092321)) (node (lf 62126769446959) (lf 6510338135) (lf 136351656640566) (lf 62126769446959))) (node (node (lf 5301723147) (lf 12550750362) (lf 66528440164409) (lf 1876080)) (node (lf 119307280490633) (lf 58829979607051) (lf 3342667) (lf 119307280490633)) (node (lf 1466531) (lf 118761685926086) (lf 12886237248) (lf 1466531)) (node (lf 133602810945683) (lf 958565) (lf 13087801408) (lf 133602810945683)))) (node (node (node (lf 1105927) (lf 531455546046693398) (lf 549498535348551722) (lf 1597546)) (node (lf 12013707411) (lf 12953518256) (lf 8255266907) (lf 12013707411)) (node (lf 102265051635858) (lf 53331750412361) (lf 9664544784) (lf 102265051635858)) (node (lf 3825541159) (lf 119311441666201) (lf 16912769148) (lf 3825541159))) (node (node (lf 92919001391241) (lf 35737953443865) (lf 133605898215603) (lf 16912449614)) (node (lf 1677910035) (lf 1745097) (lf 8658067569) (lf 1677910035)) (node (lf 51679194169358) (lf 133605092909203) (lf 15369175064) (lf 51679194169358)) (node (lf 15906218155) (lf 53332555816989) (lf 102266795671606) (lf 15906218155))) (node (node (lf 95118293049483) (lf 9150418326558640242840) (lf 9298276040563618513076) (lf 16643981402)) (node (lf 819738705199775878) (lf 5973352521) (lf 3178789) (lf 819738705199775878)) (node (lf 88521223381137) (lf 1761367) (lf 15369207836) (lf 88521223381137)) (node (lf 106114751766673) (lf 6376087631) (lf 13087752250) (lf 106114751766673))) (node (node (lf 9664848010) (lf 35738222026781) (lf 136905641238745) (lf 16644874360)) (node (lf 7969822186296669536392) (lf 5436448843) (lf 3318163) (lf 7969822186296669536392)) (node (lf 1384611) (lf 118761685827734) (lf 14362001443) (lf 1384611)) (node (lf 133603213598867) (lf 2007269) (lf 12885688384) (lf 133603213598867)))) (node (node (node (lf 4764917767) (lf 101717107859607) (lf 139104127393965) (lf 16643981379)) (node (lf 12013756563) (lf 581699) (lf 4722929499901061333084) (lf 12013756563)) (node (lf 121506840682651) (lf 62128917192781) (lf 138548129792016) (lf 121506840682651)) (node (lf 12416589993) (lf 1117012018962530504) (lf 1597486) (lf 12416589993))) (node (node (lf 1138699) (lf 106115288719529) (lf 133605831098546) (lf 15369683030)) (node (lf 3691175955) (lf 1876181) (lf 8658034785) (lf 3691175955)) (node (lf 2214830097) (lf 6241820755) (lf 136349643374616) (lf 2214830097)) (node (lf 26391433527334) (lf 68725987057693) (lf 117659958689846) (lf 26391433527334))) (node (node (lf 112711552966797) (lf 549472143847866410) (lf 8121147507) (lf 868448)) (node (lf 48932092846103) (lf 14564335817) (lf 3350935) (lf 48932092846103)) (node (lf 88521156264080) (lf 47834326425623) (lf 136349911810076) (lf 88521156264080)) (node (lf 1466419) (lf 53332555800657) (lf 12483035194) (lf 1466419))) (node (node (lf 97316510998665) (lf 68723570860061) (lf 136905574121688) (lf 16241279082)) (node (lf 3959660571) (lf 15906513101) (lf 83572547584016) (lf 3959660571)) (node (lf 1482921) (lf 53332287348809) (lf 786467) (lf 1482921)) (node (lf 8929061900174174208146) (lf 1908903) (lf 133053792796736) (lf 8929061900174174208146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a4628a81d10b4d 0x7560e881d50b35 0x75428281cf0a15 0xc641e8830a83ab) (w 0x1a5616f82c08d27 0x4ca34bc0670381 0xe3c29d4699821a 0x9b234dc6870cc2)) (q (w 0x4342ef469d81fa 0x1a861cb82c08d3f 0x53c351c3d307cd 0x53c1e981368d4b) (w 0x1aa60e782908d4f 0x11d2355c2770ab5 0x33c1bb46ad8702 0x125c24c85dc8d5f))) (q (q (w 0x1ace08681348d63 0x1ad62d984610b45 0x1ade23084690b9d 0x1adc32384630b7d) (w 0xf4c1ec864a8d73 0x1af60d581c08d77 0x1afe0a7814b0a29 0x1b060b781f70029)) (q (w 0xdda361c20d08b9 0x2ec09b46c5880e 0x1b2610281f88d8f 0x17da365c1b70949) (w 0xe6424346cd82b2 0x1b46222843c8d9f 0x52369c2490311 0x17b236ac60b0af2)))) (q (q (q (w 0x199a36bc5dd091a 0x15f400a46d98976 0x188c00a457d8c1e 0x15bc00a46238b2e) (w 0x184400a456f8bde 0x15b400a45818b02 0x6ec14d456d8bae 0x93436946db8952)) (q (w 0x1a861c986a08da7 0x45e08c800b022d 0x98208cc5830029 0x118c2de458383be) (w 0x15a400a46dd8c6a 0x11a42e845698b76 0x6760ce81888dbf 0x1992370c1a30901))) (q (q (w 0x1282371c63b08c2 0x15e40c446e58912 0x138415645798c7e 0x5b40b7826a8dcf) (w 0xfd41fb84a48dd3 0x1b4e37486d30dd7 0x165e33d85970311 0x19ee124824d0da6)) (q (w 0x1ba62ed84610bd5 0x134e0ba84d309b1 0x8a226cc4450905 0x6d413546ed8d8a) (w 0x111c0ce46ef852e 0x5ac241848707ee 0x5ac0b78228833b 0xa9415483788de3))))) (q (q (q (q (w 0x180422f85fe8de7 0x16e423186008deb 0x170c23186648def 0x1bee222843a8df3) (w 0x1bf625d84b50c01 0x199237fc44508fd 0x1992380c4b9096a 0x1802381c4bd0986)) (q (w 0x1992382c5f7097e 0x1c1638284c70982 0x1ac42f2849b0ca1 0xf6c1ec86388d63) (w 0x1c2624484b28e0f 0x15962b2859f0029 0x1bc637986f10029 0x2541a981210165))) (q (q (w 0x181c2ba80148243 0x2ce10380b28aeb 0x1c2e2aa81010c95 0x1c361f883f70871) (w 0xe4e1c9833506e5 0x1c0c33084bf0d0d 0x1c3e0f2826a8e07 0x1c461f983f70901)) (q (w 0x1c4e06481f10449 0x1c562d183810b65 0x155433383b90c95 0x9fc0d582628e2f) (w 0x5f40c1825684c7 0x1c6e13685de8e33 0x20238ec1e104c1 0xb9a38fc049009a)))) (q (q (q (w 0x71c0e042e7834a 0x1c8e102826c8e43 0x135c392c4fb0991 0x70a393c1750002) (w 0xb8c01d4729838e 0x132c26480008e57 0x132e20e84a28993 0x702396c1df042d)) (q (w 0xd3422c472f83a2 0x1cce05d82168e63 0x4c35080cb06e1 0x1cd610484a686e3) (w 0x13ca39bc3510951 0x1462279c4e109f6 0x7360ea85af039a 0x8920eac1ab037d))) (q (q (w 0xbc1bc473983be 0xd2c160473b8056 0xd3417182c08e7b 0x121c106845a85c7) (w 0x1ac0e0473f88fe 0x7860f0842c8e83 0x10523a1c20504a9 0x148c00a474587d2)) (q (w 0x1c9427045238a5a 0x48a270c2ad0002 0x5dc00a452d80ae 0xa640cf825682ef) (w 0x7cc11447258536 0x1d2611f82988e8f 0x1d2e31c81030aa1 0x1d3625c84c70c05)))))) (q (q (q (q (q (w 0xf2a167c2d9059d 0xf9a1e4c3c90576 0x1a8435743cb8646 0x1d3e1a884388d5f) (w 0x69623f81a50905 0x1d462cc80670a0d 0x2123a9c4970ca5 0x4ca3aac2fd060a)) (q (w 0x2f4099475781fa 0x7cc21f475987b6 0x1d7622f84b28eb7 0x1d7e1e684b90965) (w 0xba617482ed09c1 0x1162176c0ff0eb1 0x12ca3b0c209086a 0xc641864763898a))) (q (q (w 0x122c20e84148ecb 0x8c16e803c8ecf 0x1dae0ac82988ed3 0xeaa3b6c10d0755) (w 0x1dbe24b82eb0202 0x4ca3b8c0690269 0xed41d5477381fe 0x137c2774775891a)) (q (w 0xbc600082f109a2 0x4ca277c1f30875 0xc6c18647778202 0x1a409b477980d2) (w 0x1df606381328ef7 0xf8a3bfc31707cd 0xed41f14781871e 0x1e160ec829c8f07)))) (q (q (q (w 0x14923c3c3af07c5 0xefc1f147898292 0x139e27382ac8f17 0x3c23c6c48f0965) (w 0xed41f0478f8066 0x1e4e06381368f23 0x1e561b7802d06e5 0xf823cbc15507c5)) (q (w 0x4341d447998632 0x1e761e683a68f37 0x88a3cfc3d90965 0x7a421d47a1847e) (w 0x139415647a3888e 0x11b6236849e89cb 0xea23cec3b50f39 0xf343c847a581fa))) (q (q (w 0x1e9e08682648f23 0xdbc1bc80d10745 0x1e7e246879e8f53 0x10e421f820908b9) (w 0x1eb60a483e28f57 0xf923d7c0690619 0xdec1f147b1876a 0x13ce27982ac8f67)) (q (w 0xeaa3b6c49b0ed9 0x1e0a3dac49b0206 0xebc1f247b78292 0x1eee16186928f73) (w 0xc3a3dec4b70965 0x8b414847bf8586 0x1f061218482845b 0x7fa04bc0970165))))) (q (q (q (q (w 0x5ac0ca40b382de 0x7fe1fb8454832b 0x116219cc2a90671 0xfdc22d445587ee) (w 0xfae0b883ea88b3 0xcea0fec16f03f9 0x5b40d7433b8552 0x8060b78200835f)) (q (w 0x7ea22bc3f708ad 0x5bc0fc41fb82de 0x116e1fb86c283f3 0x108a22ec3f708b9) (w 0xa9c179442387ea 0xbce1f98412854f 0x1b22209c3f50841 0xa240e6442182de))) (q (q (w 0xb8e1fb82e2839b 0xb3a361c3f70e61 0xfdc3b042cf854a 0x1a9626386a48d93) (w 0x78a163c29f058d 0xa8c19841e382ce 0xb1614f82c48663 0x1a621c9c0cb0725)) (q (w 0xf343ba473187b2 0xf2e26183ca8ec3 0x1d7a131c48f04c5 0xa84178475f891a) (w 0xba615082e885e3 0xf8a3bac48d074d 0xf441f347c3898e 0x1dc61ee87708f8b)))) (q (q (q (w 0x4ca3e3c3cd0f05 0x130c1f047c987a6 0x1f361e683a88f97 0x23e7c4690965) (w 0x134400044cf899e 0x6266800089a3 0xab20bac4d702e9 0x13ec27442ad89c6)) (q (w 0xab627e82ac899b 0x1392000c4f90001 0x13dc26744d789f2 0x137626f84dc899f) (w 0x52268c4df09a1 0x5ec00a416b82d6 0x5c60b8801482f7 0x520b6c16d0029))) (q (q (w 0x5e400a416f82de 0x137e2c7801482f3 0x52271c58b0029 0x164c00a44e58a86) (w 0x13de2c3801489d3 0x62200ac5030029 0x340c44007800e 0x460088188801b)) (q (w 0x4620c4c5710311 0xfc41f541198c26 0x13e61a386c887d7 0x6220b8c2ab02e1) (w 0x187426f41898c26 0x138e30c84e289bf 0x13a2272c54d09c9 0x185c27b44e98c42))))))) (q (q (q (q (q (q (w 0x56286801489ef 0x1d9227dc3db0ef9 0xf643b644fd87a2 0xbb609e82ec8a07) (w 0x11b2286c4b90f8d 0xb3419c446d897a 0x12ca2a1c0a302de 0x15c62d6854d892e)) (q (w 0x161e006800702dd 0x162e19c80a30875 0x9b22c7c04f035d 0x97420c45938142) (w 0x184e13c828e84bb 0x1d3a364c10109f5 0xd1c21f474f868a 0x31c10b47658876))) (q (q (w 0x1df617587668edb 0xa323e3c40306dd 0x2f43b942398472 0xa0e14184d28fa3) (w 0xce23e9c3b90edd 0xc743d747d5813a 0x1f5e0c982268f5f 0x10f23ecc4630f3d)) (q (w 0x51c3ac47db864e 0x1f7606883728eb3 0x9b23efc2430531 0xcdc1bc47e183e6) (w 0x1f9616683788fc7 0x1dd2174c32f05d1 0xff41b7477585d6 0x1fa608183a88fcf)))) (q (q (q (w 0xdda3f5c4930965 0x1d742d947ed816a 0x124425947ef8926 0x1fce11582908fe3) (w 0x10aa3fac2eb0615 0x13b4162442b8656 0x1fcc24147f789a2 0x1fe619383728fe7)) (q (w 0xea23fdc4410905 0x1daa1dcc1010772 0xa41bc47fd8482 0x20061d784a68fff) (w 0x167c2d582c10892 0x16bc18c85b107c2 0x1ad635a85709007 0x6c15684eb058d))) (q (q (w 0x11cc349830d0816 0x90414c440b8632 0x53c0a4859b0a4a 0x1f122cdc7c508e7) (w 0x166c2cc47898f12 0x16a41d8840b08c6 0xbd42d783190b3a 0x169417583570b66)) (q (w 0x200c2d7831907c2 0x16842d286b50b5a 0xc6440083e08817 0x102c220859b8b5e) (w 0x54c3e1440b8b42 0x13ce279833082a7 0x16ba205c40b0b69 0x125c2d646b58f32))))) (q (q (q (q (w 0x1a4c00d82c68f87 0x102a163c319061a 0x102e2d285a70fde 0x10400d84d109d9) (w 0x1a4c18682c7065e 0xc6424983a70756 0xf041e182c089db 0xdd419383a68f8b)) (q (w 0x166418580d10586 0x16b417584b308c6 0x169418c838f0a4a 0x16943e185a10b5e) (w 0xb1a185c5b30e2a 0xe041c585ad05d6 0xecc15684eb0b5e 0xe2c1c3859d0b52))) (q (q (w 0x1fbe0d380f88a4b 0x169c20585250615 0xc2e2d285a10b66 0x118c2cc847307cd) (w 0x16cc2d684970966 0x16b2205c5af0632 0x102c2d3480185d6 0x1694185837b0b42)) (q (w 0xb0c193836e8617 0xcea205c693074e 0x200e1bb836f013a 0x16641f2813b08e5) (w 0xc642d984b308c6 0x14942d944738b5e 0xccc21c452588e6 0x3441bb48058892)))) (q (q (q (w 0xab427582c6900f 0xb44400859d0b52 0xf9c09d830a855b 0xed41d883b3055a) (w 0x12cc230852508e6 0xab62d783190b66 0xdda163c0d50fc9 0xb241b742d18586)) (q (w 0x11ce0a7828c8617 0x3da156c2ad0b49 0xc641f344eb812e 0xab43e185a48a4b) (w 0x16a61668376855b 0x9b22d9c11304dd 0x11c425047578eae 0x164e051859288e3))) (q (q (w 0x1f0e15b82c91005 0x88a3f2c4910eb9 0xbac186480183e6 0xab615685a69013) (w 0xa5a405c31907c9 0x814059480d8486 0x120a407c229044e 0xe44160481186f6)) (q (w 0xdec3524391872a 0x204e06a85a88d4b 0xe761ce839b0581 0x1a5239fc3510e7d) (w 0x121a34ac34b05fa 0x1004113481584a2 0x344243881786ee 0x65240dc2471033)))))) (q (q (q (q (q (w 0x1024015819b043e 0x8f4240419b86ee 0x66c243421f88a2 0x1144253419b8592) (w 0x9bc04f81fc903b 0x184042481f84d6 0x16943f585b09043 0x208e0f882288fd7)) (q (w 0x103c412c245090d 0x20a61d787a4904f 0x107424f84270ecd 0x16c424987eb0b5e) (w 0x16941da85ad05d6 0x108a213c5a70b6a 0xaec2b2812b00ae 0x200c4098349066a))) (q (q (w 0x10a41d680fd06de 0x106c34982c3082a 0x168c2d682eb0926 0x16c4233859908ca) (w 0xedc2a284a90b5e 0xb542764415875e 0xc6417586930f96 0x1fac23285af082a)) (q (w 0x16b42d885630b3a 0xb5621385a70b4a 0x16ba174c32905d1 0xed435a44158632) (w 0xe641bd8788884f 0x169c20a84650b46 0x1fac15682d50b62 0x16d41bd842685ab)))) (q (q (q (w 0xdec2cd44158b4e 0x105416a82ad088a 0x4bc1d544158b4e 0xbac18c83e5061a) (w 0x16d425885af076a 0x1d143a7412f8b5a 0x129420d83030582 0x16ac2cf840d094e)) (q (w 0x111423f82eb0962 0x4bc2d682ad05aa 0x1f5a097c5a7082a 0x4bc2d242ad819a) (w 0x111c0f6843c825f 0x1694097857085ab 0x105622284a4825f 0xd8a213c58b0871))) (q (q (w 0x7c16244298656 0x29200fc36506c6 0x110c37240a98152 0xd8e15b83c6858b) (w 0xea2221c15b0531 0x34c1b944ed8ff2 0xaec1cf4545866e 0x4bc2d0439f856a)) (q (w 0x158e206847e825f 0x10b22b8c3430675 0x94c243458b8882 0xaec2114253881e) (w 0x167e19583648b37 0x167a2d5c6c104d9 0x120a2dac465017a 0x130c2d746b588a2))))) (q (q (q (q (w 0x121a097c12f0b4e 0x6ec25246e5849e 0x1d9e0e382968e8b 0x12043c4c34d08b1) (w 0x1f5e0a183e28f97 0x1fae17081a305e5 0x276015809d02d5 0x7023fcc4970b91)) (q (w 0x1efc1bb482b8352 0xe0c1e783e68f7f 0x132e24584ca879f 0x4d2416c2eb0b81) (w 0x73c147482f80ea 0x8d4140828c9063 0x20d61db81529067 0x171c008800d0ad1))) (q (q (w 0xd0c21c4837800e 0x10c1784839869a 0xbc61a187d48087 0x20da1a1c1ed04d5) (w 0x93414e47d58b8e 0x92414c483783b2 0x20f60eb829a9077 0x1da241fc1f704d9)) (q (w 0x1da604180870342 0x210609480950259 0x210e0f684470875 0x2116137809f04d5) (w 0x98a2cfc4650b3d 0xbac1d548478206 0x92412687d49093 0x4041ec81348fab)))) (q (q (q (w 0x21360d584169097 0x11fa427c18b0385 0x8240fe473f8e7e 0x214e2b8837690a3) (w 0x10fc21c820903f1 0x6ce0d9872690ab 0x197a393c1550a65 0x6ac32f41d583aa)) (q (w 0xc0c1e348578bbe 0x142242cc4a7094a 0x1c4433b485b83a2 0x8b60e7822c90bb) (w 0xb6e17082db06ed 0x6fa42fc3a306e5 0x6ec21141bf8316 0x13ba430c297094a))) (q (q (w 0x12dc3c64863888a 0x1d4033850e90cb 0x21a6261852490cf 0x2ec435c075026d) (w 0x21be2e1853510db 0x1552438c839084d 0x5342854873850a 0x3fc2a7450b8bee)) (q (w 0x11a431c48758bb2 0x1afc28548778b82 0x1afe03a85f08a17 0x19cc006800709bd) (w 0x34003856c90f3 0x1c2be487b8bc6 0x4443d487d801a 0x21fe1a2833a90f7)))))))) (q (q (q (q (q (q (q (w 0x1c00680110add 0x1d9422d48818bf2 0xbac3b0445b8876 0x220e1a283388ec3) (w 0x1cdc22a4885887a 0x221e36581ae8e6f 0x115a444c20504d5 0xc8c31844578e6e)) (q (w 0xedc2b047378636 0xe3c290488b876a 0xe3c299488d8abe 0x93c003488f8cae) (w 0xcec42f48918496 0x196242fc2b50576 0x222e4458553077e 0xd2c253489387c6))) (q (q (w 0x225e0da826e912b 0x1ec244cc3030845 0x11043ed43238646 0x1c5e44587168f63) (w 0x105a3edc24f0539 0x28421e488b87d2 0x2264253489b907e 0x1e5406b4899894a)) (q (w 0xe4079489d86e6 0x20261eb8808913f 0xa5a3f4c49b0fd1 0xb8417948a1849e) (w 0x146028811a9147 0x1c0433384bf0d1d 0x1d3436c85f6914b 0x1d363e284aa8db3)))) (q (q (q (w 0x169a453c2430445 0x90c24347158e2a 0xe041c285349153 0x14fc1c18664870b) (w 0xe3c2984385870a 0x8fc14e48ab8c76 0x10d405180b2915b 0x22ac32348af8412)) (q (w 0xedc3f44385870a 0x22c617586829157 0x22ce29783830c49 0x2ca378c6f10da9) (w 0x22d611382230136 0xa6245bc4230955 0xb7401d48b984a2 0xddc07c802f05bb))) (q (q (w 0x172c18c85bc9177 0x22fe0a68134917b 0x982460c0ff04c5 0x16f2130c27f01fe) (w 0x1b4268427f80ea 0x2ac1d148c389ce 0xaac1f548c5869e 0x276154809c87d7)) (q (w 0x21fa178c36b05e1 0x9043ea487f8142 0x231e0ac883a8fab 0x22e2464c15d106d) (w 0x12ec30948cb82b2 0x161e00885868977 0x132a162c4b50589 0xf542cf44cb896e))))) (q (q (q (q (w 0x184e1eb876e8b3f 0xee22a1c2a90a85 0xf5c3e943b987b2 0x1ace1ec86b28edf) (w 0x4ba214c4650851 0x12d441947d38d76 0xf6e1ed87929067 0x202a3c9c3d110d1)) (q (w 0x1264426480b8986 0x1abe00486ae90d3 0x13ca3d5c70d0f55 0x6143a644f38546) (w 0x233625a875c8e9b 0x12ca467c4b7093d 0xf743d748d18986 0x8e625f82388f5f))) (q (q (w 0xf92469c3d50759 0xf642da48d5879a 0x235e25f83e68b6b 0x1e246cc3cd07c5) (w 0x161a03bc0770006 0x12341dc40798312 0xf561ea84288773 0x226a214c3d11015)) (q (w 0xf3441a41f783ee 0x8b6262822c8b0f 0x2342405c4891199 0xf5c2a6483587a2) (w 0x8e60aa82388a9b 0x1f623dec48b0f79 0x131435444b5896a 0x226e23287f08fb3)))) (q (q (q (w 0x158238cc719052d 0x21ea2b0c6670286 0x117421d487b8bc6 0x943ff48cd8eca) (w 0x236e11d82968fff 0x237631b831b0a3d 0x10fa46fc025044d 0x6240b548e18142)) (q (w 0xc7431448e3801a 0xcac469431d8a2a 0x1204104822491a7 0x3400884e891cb) (w 0x18ea473c677000e 0x23a6331864b0b3e 0x452475c34706e5 0xb9401e48ed8132))) (q (q (w 0x23c608f815e91df 0x9b2479c09904d9 0x1c3e0c1870f0b1e 0x184a47ac0d10449) (w 0x7cc22d48f7875e 0x23ee002811491f3 0x1c006801102e1 0x79403c48fd87e2)) (q (w 0x156c3b7867c91ff 0x1dbe34486530c62 0x10a2480c3b50995 0xc9c3ee4903877e) (w 0x241614284ca8fbb 0x241e0eb81d911fd 0x892484c1f304d5 0xae0f988010056)))))) (q (q (q (q (q (w 0x1292485c15b03b9 0x21fc253445788ae 0xb6439e44f989f2 0x1cf61b983790de6) (w 0x226422b859b08a9 0x237e01388de921b 0x243e48681bb08ad 0x23fa488c0d30449)) (q (w 0x244e11282270322 0x12861d487b10941 0x121a3d8c7cb1151 0x1e2620784810f12) (w 0x6dc0d747cb849e 0x245e12a8482922b 0x14dc00680110a45 0x13da29bc537000e))) (q (q (w 0x19ac008800d000e 0x44003816c89ef 0x8fc47e88cc9233 0x1c2ba491b8486) (w 0x24763168011001a 0x4d435980ff0aa5 0x24862228480923f 0x106624c81ab0831)) (q (w 0x248e31482eb0c95 0x140a38ec4950e39 0x12442f2492585d6 0x2ec2984495892a) (w 0x12fc1f24927818e 0x4400385809253 0x4042a4492b801a 0x149c05e85be925b)))) (q (q (q (w 0x52428a4927924e 0x19744954145828a 0x21e600888789257 0x22fa3c0c7810a71) (w 0x1a5a45fc10d00ce 0xf74188492f8356 0x1b9620786e48623 0x70a498c0750c51)) (q (w 0x1c2c099493380ea 0x7fe1a681fe926b 0x49c091805d0789 0x199c3848662926f) (w 0x78619581e08e13 0x24e623384690c89 0x12ca408c4411021 0xfcc23f493b8d76))) (q (q (w 0xacc3d5493d87ee 0x242249fc2ab0552 0x7cc21e4941835a 0x251604d83729287) (w 0xa2a4a3c9270265 0x8d62578273046a 0xa0a139c3af0251 0xeec27342818502)) (q (w 0xe2c3bf4283877a 0xeee21288b48517 0x9b23bfc1eb04d9 0x8ac3ec49498222) (w 0x253624686389297 0x18ea084c1090991 0x1d9419c494f829e 0x92c2414339887e))))) (q (q (q (q (w 0xe1423a4765888e 0xc8e25b832292a3 0x9824a9c0c30991 0xf4c34c4261891e) (w 0x255627983a88d33 0x18e24abc1b90245 0xd141e349598936 0x2576262829092b7)) (q (w 0x18924afc445094d 0x1c1c4a349618632 0x85412f47078276 0x1074175841884bf) (w 0x21a620d8868928f 0x192425c878d0bb5 0x123c12f81c48f1b 0x1d4312425f8c92))) (q (q (w 0x176c2d1825f12c7 0x42212fc5bf0f1a 0x5d41328105820a 0x7140c78215031a) (w 0x168c2bb863d0c12 0x9ec13e85bf091e 0x168c3c6825f12c6 0x1902084c5db0c92)) (q (w 0x168c2ed81090356 0x254a084c63b0d76 0xe2c1f04175817e 0x63e1258298831b) (w 0x24ea10ac4c708e5 0x191c25f825f8d72 0x21a420a427b8c76 0x28c0fc427d87d2)))) (q (q (q (w 0x1bec21c81830717 0x1904181827d0846 0x176c222841512be 0x42613d81090b46) (w 0x190c13dc6bb11a1 0x42449c427d8c76 0x176c4ac85bf04fa 0x9f61f584088213)) (q (w 0x123c1da810d0941 0x11ce247810d0b06 0x189403a86b30c71 0x176c31d814f0b46) (w 0x117c32244a18be6 0x191606486d48b07 0x24844af82e10f89 0x55c094478d89b2))) (q (q (w 0x23461bd879290d3 0x1aca4a9c3af0851 0x2596312895980ea 0x22d24b3c4511169) (w 0x17ca4b4c1c30316 0x1234328494f929e 0x122432a496b8916 0x1184232868a8913)) (q (w 0x1a3c1da865692db 0x25c603383da92df 0x43a4b9c4fb0b9d 0xda2000c00109aa) (w 0x4da087c29f0546 0x122226ac3e706ba 0xbd41604489891a 0x1db6234876c92eb))))))) (q (q (q (q (q (q (w 0x162c241497783be 0x124c32c458b86f6 0xb9401d49798d1a 0x143c18c851885cb) (w 0x12244bc47378e6e 0x25e6245865e8913 0x19824bdc48b0ba1 0xc6c313497d896e)) (q (w 0x25fe1f183e7076a 0x12041a582e10741 0x2f443549818906 0x62400689189307) (w 0x26161ac83a89233 0x261e008800d0229 0x262624984970cfd 0xcf417b80711185))) (q (q (w 0xea41d5884b065e 0xedc1f283e305ae 0x1614038c4930202 0x19fc2ac86690c2a) (w 0x161611786a8865f 0x18561f189850265 0xf8c09983a506c9 0x19a624b865e874b)) (q (w 0xf9a43cc67310f1 0x125c31748c38e6e 0x153432f49858c4e 0x26360b582229317) (w 0x23524c7c007001a 0xed428948d5876a 0x1d442549918a3e 0x156c14286889327)))) (q (q (q (w 0x26560258114850b 0x265e2ad81010ca5 0x9c603c891904e1 0x195a4cbc997105d) (w 0x266603a855f1096 0x266e086849b0c29 0x19624cec4650ab9 0x64445a448f891e)) (q (w 0x268635884b2933f 0xa440c5822b044d 0x256432549a38386 0x177c4d3c629134b) (w 0x151c231855e9353 0x26b60a784fa9357 0xeaa4d7c1911001 0xbde1d983e505ee))) (q (q (w 0x262432884910ca9 0x23ee00188fa8923 0x1aa614686a90509 0x14724c4c8ff04d9) (w 0x26c628f851b1016 0x26ce00180050235 0x146183884100a1 0x26324c7c079131d)) (q (w 0x126c247498d82de 0x84e1098932891f 0x16124dac45f0c65 0x7c44a445858982) (w 0x44c08885809293 0x26e624d864a936f 0x191a028c0510251 0x5c22c1c96d0b06))))) (q (q (q (q (w 0x1074467496d8326 0x63618b818c919f 0xba61d582e90751 0x25ac32c84970d05) (w 0x1d4e3a9867c92d7 0x18c23fcc7f90b81 0x19224ddc62f083a 0xedc21446df8dbe)) (q (w 0x1c00884e4937b 0x26742a844e5801a 0x1c00884e2933b 0xed432849bf801a) (w 0x262c32549c18d06 0x17d24e1c6291317 0x50c36449c5892e 0x27262198480938f))) (q (q (w 0x1e9a4e5c1430a95 0x71c49947a78356 0x27361db86129267 0x125c08582ef0759) (w 0x273e0da891885df 0x12542f484990cfd 0x19fe17587ae892b 0x154c03a8143123d)) (q (w 0x274e2ee89d18c4e 0x9343ea846311cd 0x118c2e049d58492 0x53428049d78cae) (w 0x60c44c45018286 0x1a0424b865693b3 0x1ee63dc84a893b7 0x195a4eec15d0535)))) (q (q (q (w 0x1a04347855f108e 0x212c4e948478bd6 0x130c25c868893bf 0x179c0d5867c93c3) (w 0x1744231868e93c7 0x145403586bc93cb 0x444c749e78c52 0x13ac47a498f8312)) (q (w 0x60c0ee44eb81a2 0x1d42ec49e982fe 0x216e42d85e693d7 0x1544481c9030c49) (w 0x27b606886430c92 0x27be31881d10a1d 0x264a247c48f0dad 0x50c3b946d78286))) (q (q (w 0x277e4ef85489327 0x27c62db84630bd5 0x147c4f9c48d0a25 0x25364a6864893eb) (w 0x4d407e882b04dd 0x4fe09f85549057 0x4d24fbc4610c69 0x9842a749f990ce)) (q (w 0x1d2c2ed49fb8c6e 0x1b2636485588e97 0x18564cd892d0c29 0x27f60a781490a55) (w 0x14bc29989590a51 0x14cc24d852893ff 0x172c23186869403 0xe0c05e83a49407)))))) (q (q (q (q (q (w 0x21f6008887c874b 0x52427f81d70a6d 0x23b41124a05829a 0x5240a1852091db) (w 0x26fe33789be940f 0x20ba43ac8750265 0x1494321474b8e96 0x160c2594a098c4a)) (q (w 0x14bc1c786349417 0x265e3c98996941b 0x191a424c4971091 0x21f2507c53f1306) (w 0xe3c2f5487d8c9e 0x28344ff89591423 0xe3c27f49ff911e 0xf94506831b0a3a))) (q (q (w 0x8f435a4a1387c6 0x285648c826a847b 0x1a3a50bc6eb11fe 0x277a50cc541071e) (w 0x284429449df93d6 0x286e1df855e9423 0x28762a783bf0c6d 0xf9c1f183b511b9)) (q (w 0x284c1da8a1891bb 0x15041c186489433 0x28860eb89be943f 0x237250dca1b0d1d) (w 0x11842bc48dd9432 0x7640ad87da9433 0x68c40087b09447 0x289611f817f0332)))) (q (q (q (w 0x160a513c4290ca5 0xc6434d49af935e 0x28a61f183e5141a 0x28ae0a6814909fd) (w 0x153a4fbc9f70c49 0x21e2516c52f02a2 0x5442ad4a2f9016 0x26ec25141518a76)) (q (w 0x10a42fe44a38c6e 0x28c64ac85f09377 0x48c09483530161 0x8940c980d89467) (w 0x75c14a4a358446 0x189a51cc15b146f 0x5243db8a3b9306 0x194c4cd85e68f6f))) (q (q (w 0x17b43988658947b 0x1ede05e81490f6e 0x176451fc7310c4d 0x76414b4a4190d6) (w 0x291603c86fa9487 0x260e0a489830c65 0x248426c83f910e1 0xd5c1218983088a)) (q (w 0x1ede1c187b708ca 0x1edc438ca0f13ed 0x11841ab814901ba 0x260c20789208f6f) (w 0x1e8c0084a0f88ca 0x20043778a35080a 0x260c121871103e6 0x1edc232835701ba))))) (q (q (q (q (w 0xd5c0a480dd10e2 0x2643f047a388c2 0x7cc015822501b2 0xac50787ca8057) (w 0x1e8c0bf823f135e 0x1e8e1ab80dd0f6e 0x110c3dbc86b10e9 0x1cc42f247cb9186)) (q (w 0x19f424c85e690e3 0x1e8c1d28a3a8933 0x943a343a58292 0x1d43b386bc8f47) (w 0x260e202843e90eb 0xde24d7c3f91391 0x283e11389c9880e 0x88a51ac36d0811))) (q (q (w 0xebc51449839306 0x100c41c83a29477 0x8741bc83730592 0x190c1c285249073) (w 0x74435e4a478c4a 0x57a525c0671493 0x25942ed4a4d83b2 0x56c44949658c72)) (q (w 0x29461da8428949f 0x294e14b81b90255 0x57a52ac1d7052d 0x29541e28a5394a6) (w 0xad415c80790532 0x89c01783770746 0x28a215cc9b301aa 0x56c4fc49b38e2e)))) (q (q (q (w 0x27e6095812d01fa 0xffc4544a3b9476 0x90c11288a705e2 0xdac1ff822694af) (w 0x295c45787c10902 0x1f9c454436b8486 0x1f9c23b8a348fcf 0x260c11089af0872)) (q (w 0xdae121836b141e 0x264432c888f12fd 0x56c3f3ca1311ba 0x25fe08687cc91bb) (w 0x52438b89df13a6 0x242c14c49af891e 0x1014466818311b6 0xed44bf490b8446))) (q (q (w 0x123c43e859710f6 0x47c17d805292ff 0x27e403b81b5078a 0xa6402b815b052e) (w 0x2c415c816f12fe 0x24fc06e890b03d2 0xc9c4d78333066e 0x5241d2896506d6)) (q (w 0x5e402b8a3a80a7 0x246c202822901aa 0x8ec058893f08b6 0x7a616d840880ef) (w 0x17c02b82c10a86 0x8744bf8a3b030a 0x2c403b84370436 0x24fc06e80530476))))))))) (q (q (q (q (q (q (q (q (w 0xc9c4d78333066e 0x5241d2896506d6 0x26cc46e829880a7 0xe944b2836b01ba) (w 0x1e448d40578292 0xd341b740778476 0x116c21e840308ba 0x37402b823b1072)) (q (w 0x5241d2896506d6 0x3743f3405380a6 0x1d9c0e140578292 0x2d452042b990ce) (w 0x89a17dc14905b7 0xdae11f819105b6 0x14a22dc8af0901 0x1cc2029c14906d6))) (q (q (w 0x43432c436b8292 0x264c446445d8bda 0x37438b83e31422 0x56c41e45438292) (w 0x1f9e0cc82968ecf 0x246a3d0c1910f41 0x2d43ab48398476 0x101447c475783e6)) (q (w 0x7cc11287470486 0x5c23abc757111b 0x14a46ec0d301aa 0x138a029c1490eae) (w 0x188c2be857514a2 0x60c0ee88da8c47 0x242e0a487b691f3 0xae648584430571)))) (q (q (q (w 0x2d4453818b0486 0x1f7c52788f89217 0x2cc10487c106f6 0x14c0a4890b0136) (w 0x165c51788e68413 0x242c3b387b69217 0x2d415c491b8292 0x26c215cc2230316)) (q (w 0x2d40a4813700ce 0x14c15c823b1236 0x150a15cc209016a 0x2cc14c88f902b6) (w 0x82415c809b043a 0x1ec2104c053016a 0x89c1ff824311ca 0x82402b82b98486))) (q (q (w 0x295403c405780a6 0xdcc16483a3057e 0x89405980a306f2 0x1a2440586848a87) (w 0xf9c18c8a1c91cb 0x27ec4f543e787c6 0x56c0e381c300ea 0x8940ef8299052e)) (q (w 0x286a47cc23b11f2 0xf9e1f183e711ca 0x246e319880b0c6d 0x89c0c588f90a85) (w 0x14c10482b9148e 0x23e606e8149074a 0x28a41f3838f1435 0x23e411d890b0ece))))) (q (q (q (q (w 0x3740a482090572 0x1a1a02bc05700a6 0x17ac28e86811496 0xae60bf899e8413) (w 0x15e0298057047e 0x20321f3c1e50e1d 0xffc3d8470f920e 0x224a3d8c24307ce)) (q (w 0x23e612188c30886 0xa5a3d8c7b1044d 0x1bbc471490b920e 0x18d2471c90b0446) (w 0x2394343491b9236 0x14c47c891b0a4a 0x1c3c45345258292 0x1a1a387c2430e22))) (q (q (w 0x23e634288e588be 0x190a48dc9b50c69 0x1924459863914a2 0x114c20088029167) (w 0x1c4447f800d114e 0x114e12184831152 0xd540af81130255 0x1f7c0eb81b906a2)) (q (w 0x114c0c1880d08b2 0x22cc40980d30c46 0x1ec4121837b0906 0x2d43df43558486) (w 0x283403a831910d6 0x3741aa83850d0e 0xdec02b80530292 0x14e1d28525071e)))) (q (q (q (w 0x244c05a886b0c69 0x6040be837b0dca 0x14941c78053047e 0x23ea029c14900ae) (w 0xbc421c4057823e 0x13641ff83f9044e 0x1f2a178c4451242 0x1e4c3124453816a)) (q (w 0xad443044598c86 0x283c40288af0746 0x101c202845906ee 0xbc42298225044e) (w 0x11660a48a0888a7 0xb6420188050745 0x153a292c37306f2 0x1ecc4cb8627076e))) (q (q (w 0xfdc00688c30ece 0x10140b586c50876 0x1bcc11f82290326 0x90c29283370476) (w 0xb0416481e88c47 0x61425384a50606 0x86c21b88af1132 0x1bcc29283330c46)) (q (w 0x114c12182db08b2 0x14c1d2814901ba 0x86e3a2889883d3 0xe8a16dc9990c69) (w 0xb661b9837905b2 0x89a229c787094d 0x4dc05a86238d8a 0xbc41c28a0d00ea)))))) (q (q (q (q (q (w 0x25d437342f186f6 0xddc26483330592 0x2d405b80b90a4a 0x1d40bc8137007e) (w 0x283447388130a8a 0x188430f85910cea 0x90c11f83850cee 0x52406e82f10476)) (q (w 0xe3c1c6838906f6 0xbc612189fe807f 0xfe029803f03d1 0x22a424183ff12cd) (w 0x283c1ff845a83d3 0x89c11283a508b2 0xd14255445b85f6 0x217c19d81830846))) (q (q (w 0x108e05188af0166 0xa6230fc183116d 0x1e42a1809f14a6 0xd3c1a5861f0166) (w 0xb6415f82bb069a 0x108c11282b906e6 0xfc06e822508b6 0xe94029845905f6)) (q (w 0x1b143618452857f 0x22521a6c4230452 0xd341b982d90d86 0x116415f823b0486) (w 0xfc1d2814901ba 0x7a215fc2fb00a6 0x21d434041e986f6 0x3740f48a11141a)))) (q (q (q (w 0x52406e82f1071e 0xfe01f8053057e 0x7a636188eb08a9 0x13c48a87870951) (w 0xafe48481f304da 0xe142a2881309d1 0xafc20a837b071e 0x13c0a480dd122a)) (q (w 0xafe48481f304da 0x12a414d805702d9 0x14c15f803e80af 0x230c0ec88e2857f) (w 0xbc61f380d501a6 0x89450781f10675 0x86c2278a0905e2 0xbc63758243101a))) (q (q (w 0x7a60f4873d094d 0x9bc10e84f91412 0xa5c20f81b704d6 0xbc4487890d08ae) (w 0x12a2178c3e70dd6 0x6ec17dc26f023e 0x1c3c47f815f036a 0x1b9445483ff114e)) (q (w 0xd36375880d0fbe 0x9bc10e84f906e5 0xe1414b81b704d6 0xd34487890d08ae) (w 0xbc61f382f106f6 0x894113819911fd 0xbc21a6c6eb052e 0xfc1d2814901ba))))) (q (q (q (q (w 0x15a01fc2bf00a6 0x9b40da81b70142 0x7cc4a089090eb6 0xb41b682ce80a7) (w 0x1204219840900af 0x1b942078227114e 0x4ec3ef42bf8322 0xdb645f8532859f)) (q (w 0xfc2a087830a65 0xe943b58892874b 0x6fe0d581be874b 0xe941ffc13b0531) (w 0x108e18c852e874b 0x1a32229c1bb03b9 0x110c29044558eba 0x14e452588c109fe))) (q (q (w 0x116629485410a76 0x116e34383cb0a39 0x117c47c83cb0a35 0x117c432448188b6) (w 0x150e06888ba89d3 0x3da30fc15d0fbd 0x2ce059803b040e 0xdcc07a8349012d)) (q (w 0x177204bc0d111ea 0x28f432885131496 0x1dac24787170c2a 0x3de01f82cf08b2) (w 0x19042888a4b0bb5 0x34431142cf8c86 0xd2407b82ce8693 0xe941bd803f08b2)))) (q (q (q (w 0x3de01f84590c3e 0xd2629c8a4b09fd 0x13aa30ac5290a76 0x150c16481590076) (w 0x89c1bb83330322 0xb3c068881306e6 0xdec10483810c2a 0x116601f84588077)) (q (w 0x154432488c10bb5 0x25c42383810c82 0x116404bc15d0ed6 0xe941bd803f0076) (w 0x28c059403b81ee 0x204c1bb83730592 0xe0416780d111ea 0xae41bd82090c2a))) (q (q (w 0x14fc274853c8167 0x25c29485410a76 0xdec07b803b0166 0x13fa01dc03f074a) (w 0x56c3ef409786da 0x3de0ae82988167 0x25a104c3991031 0x8ec29b85290ece)) (q (w 0xfc01d8241047e 0x3fc1318538812f 0x14a42a080970a42 0xee01f803b0482) (w 0x71c29486bd0a71 0x110c27f8067052e 0xd2204bc7fd007e 0x8ec11f85370ece))))))) (q (q (q (q (q (q (w 0x1ff4294853b012e 0x20bc2974097807e 0x25c29080ff140e 0x109a131c03f0a52) (w 0x11141fc839b0732 0xae6120892109b2 0xae42af814305b6 0xae601d8263012e)) (q (w 0x2162167c74b13ed 0x23d45078333115e 0x25c167824101a2 0x1184235803b04c6) (w 0x98c12083ff0572 0xc6426a403b9342 0x1194342863300ea 0x1dcc39885528573))) (q (q (w 0xb6e1978650859f 0x4c405a873904c9 0x4c648f82cf0356 0x15242f480710bb9) (w 0x4c42b585e10baa 0x90404b849505b6 0x9041ff803b04c6 0x1bbc29b403b84c6)) (q (w 0x90c0f982bf07ce 0x12cc232835480e3 0x56c51284ff0796 0x122c1218299052e) (w 0x14e4038853b0a7a 0x1c601f85410076 0xefc1f18811093d 0x14ec20e80710a42)))) (q (q (q (w 0xfc2a085390916 0x1c601f853f0486 0xf9c4c1800d0139 0x7cc112885d0dde) (w 0x190a04bc8010322 0x267415c86491206 0x12cc12082091196 0xdec362409d8912)) (q (w 0x23d4113890b08b6 0x90442e858301a2 0x122404e84b30076 0xec0388241012e) (w 0x4ec3ef853e80e3 0x1f7c3b5855e813b 0x4ec0a1809d0482 0x2038c03f00e2))) (q (q (w 0x202c29e4001865a 0x150401d80710eae 0x1d9c29b409d807e 0x13fc14c823b047e) (w 0x27409d814d140e 0x1014466409d807e 0x4c60f9880107ce 0x1b14485837b0901)) (q (w 0x19cc4f688f5044e 0x1dac22f84610b06 0x12cc23582410262 0x27412081310912) (w 0x1c601d807108d6 0x1392131c1ad0b65 0xffc03842658aae 0xbea038c09d0482))))) (q (q (q (q (w 0xa5c0ee8453036a 0xbc204ec29902be 0xa6409d85391136 0xfc29e803b00e2) (w 0xa5c04e81991002 0x1ee204ec03b00e2 0x4ec14b84530e6e 0x243a15cc0710532)) (q (w 0xa641a680e71152 0x20040d1817d02fe 0xa5c15c809d0332 0x14da04ec0710076) (w 0x5740eb81d907ce 0xfc14b8299013a 0x1cbc29d409d8076 0xae603389090352))) (q (q (w 0xae415fc7e50a79 0xec12185390a7e 0xae601f809d0482 0x12a41d784290a5d) (w 0xafc48481b70a76 0xae427f8767140e 0x8fc29b853f0a72 0x27411d82410486)) (q (w 0xee01d803f00e2 0xfe29d83830c85 0x28b2038c4cb0ca5 0x2761f18151106a) (w 0x1da0a8c48f0965 0x8fc121893f02f2 0x1ac31a40778232 0x69c47741198a3a)))) (q (q (q (w 0xafe12889d48573 0x1fd216dc1d91441 0xf3445542f187ae 0xcb61e9899285f7) (w 0x23ca177c3d905dd 0xf44145409b8136 0xc8e1e683228517 0x27f20c6c4bf0319)) (q (w 0x124c0f0432f940a 0xd2624b87a683c3 0x1dda1a6c4bf08e9 0xf744354355879a) (w 0xba624982e886db 0xa2a1cdc3cd08e5 0xf440c6428b897e 0xe961eb8848831b))) (q (q (w 0xd520f0c46903c1 0x50c42543558286 0xba61eb82e88797 0xa5a1cdc4b90735) (w 0xa442943cd912e 0x6dc48c43d18ffe 0xf5e03c8a1487a7 0x14421ecc9e911b5)) (q (w 0x27dc08c806b08c2 0x1444230851c8233 0xffe50c88e687bb 0x109e3208a490c85) (w 0x11843438a490d01 0x1ba408c83dd084e 0x109e0da81ae87bb 0xa6222cc1d91159)))))) (q (q (q (q (q (w 0x160c384445b8476 0x1b342aa44738076 0x11d605e80ff0a6a 0x24d4033815b0a29) (w 0x4ec29a80bd026e 0x177a240c03b0c76 0x89409a81f301fe 0x15540338137016a)) (q (w 0x9040ae86cd0a2a 0x4ec01d82890902 0x6dc486447388e6 0x192a240c45704de) (w 0x18ec1c285350b6a 0x71c415449f8cc6 0x19c24f8241052e 0x127e09d803b0a2a))) (q (q (w 0x56c29a80bd1269 0x4ec24f84d582ba 0x4d224fc03b0c76 0x11d609d813708ea) (w 0x11d403384d50a29 0x18ec24f84d58bbe 0x127e09d803b0512 0x1bbc115824112a1)) (q (w 0x13c44381af0882 0x19940f9890904da 0x127c09d828909aa 0x90601d863b08e6) (w 0x11ce284849b0a25 0x90601d86e30481 0xec33187f10cbd 0x674073802a893f)))) (q (q (q (w 0x7cc40082250dde 0x19c23a402b8486 0x18ec073c2890a2a 0x90424f802b0bbe) (w 0x1f442aa419d8076 0x6740ae815b0a6a 0x18ec09d802b0bbe 0xae01d8241093e)) (q (w 0x90c04b80e70bbd 0xbb42aa40e788d6 0x39c0ae815b0a6a 0x11ac12180970bbe) (w 0x18ec01584650cc6 0x10e2015c2410076 0x122450540978552 0x67609e855a81cf))) (q (q (w 0x39e01587df01cd 0x39c22d890f0535 0x39e01587df0056 0x20e2120c02b0e91) (w 0xbb60f98909036a 0xac14d829902a2 0x46435e415181ce 0x11d637486410233)) (q (w 0x11d423081190d01 0x5441ff81d70dd2 0xbb40e3823b0482 0x39c01582990536) (w 0x43e08786088233 0x242414d81b5142d 0x9044d0815188b6 0xbb6015811901ce))))) (q (q (q (q (w 0xbb41ff81d707b9 0x9040a8845b0536 0xae01580e70232 0x1452073c80b0cc5) (w 0x4ba08cc501027e 0x67429d413f8056 0x90609e8554833b 0xbb615282b30f51)) (q (w 0x17621eec2c30fd9 0xec33243ff8f26 0xec0734461825e 0x39e244812f08aa) (w 0x233447e894100ed 0xf9c09880d501a6 0x1de0f9888d0f42 0x15542ef88c10cbd))) (q (q (w 0x39c03b812f0076 0x74434b4131827e 0xec098866688ab 0x1dc0734131825e) (w 0x24bc32f4077827e 0x198428a869101cf 0xec098815b0bbe 0x147a23ac077025e)) (q (w 0x122634185ed1492 0x127e2ef89e70cbd 0x127a26ac30b0581 0x144a24fc12f0076) (w 0x27bc0e88517128e 0x1224097849f10b6 0x24ba244c12f10ce 0x19f428c829b038e)))) (q (q (q (w 0x122609784890bce 0x13dc48e894710f9 0x8ec43d89bf0b2e 0x122422c87670532) (w 0x4c403b812f08ea 0x2d41b6407788c2 0x11663a787aa8263 0x9ac10e84f903d1)) (q (w 0x5f414b841f07a6 0x12044868457121e 0x177a0f4c6eb07ce 0x26e42ef43ff87fe) (w 0x195c33f863488c3 0xe9223ac6810a3a 0x1e4c2d044818206 0xac2d787150b4e))) (q (q (w 0xde2015c07703d2 0x14c20188dd0862 0x4fc097803b0c22 0x9b402781af110e) (w 0x1dc01581f31212 0x4ec4d3402b8276 0x14e097803b0bbe 0x14a09fc7410a29)) (q (w 0x8fc0a8402b8056 0x116c14d8299121e 0x1af40e3829a80a7 0x197c2ef862900ea) (w 0xac029812f0076 0x2d4167402b80ee 0x1de07385de80a7 0x39e15782a905d9)))))))) (q (q (q (q (q (q (q (w 0x5462e981550a51 0x1bc20f4c05510d1 0x27142fd42ed81a2 0x9bc0d689888913) (w 0x13960688644893f 0x11be259846f0fb1 0x13a62b6849b0af9 0x13ae053815701e1)) (q (w 0xea227cc49b0be9 0xccc21e43a98fba 0x1406069882289ff 0x48a176c2ed0a45) (w 0x37412c452182ae 0xbb44c6817702f6 0x174a06ec35701ce 0x53c4e540e789f2))) (q (q (w 0xbb60a785f084b3 0x13e607a872b01e1 0x39a2a1c14f0add 0x5a421740e7829e) (w 0x434276416782ce 0x37606e86d482d3 0x2382217c04f1211 0x53c2fc44ed813e)) (q (w 0xe6e13c839a8aaf 0x13fa1e8c00507a1 0xcdc21f44ff8892 0xa941b7455f83ea) (w 0x23743f1456d8552 0x29222c1c3eb02e2 0x1d0c21d406b80d6 0x1c422d0c483034a)))) (q (q (q (w 0x16be0c3818104aa 0xaac154801310a9 0x176e44882988b67 0x19422f4c4630b91) (w 0x941bb407180e2 0x1aec16745f98052 0x18dc4928658859f 0x14c1b946158d06)) (q (w 0x187e35d879a80a7 0x1532311c0690a3d 0x248c281464588c6 0x51429a46758cbe) (w 0x1a6432f41459456 0xbb4314467f924a 0x1a5e0a785fa85db 0x53c2fa46998cbe))) (q (q (w 0x17c413c84a28d87 0x192a366c6d90947 0x275c25946d58cea 0x2192371c6bb0e02) (w 0x1c9c2fa46e98d76 0x1bc635d83e28ddf 0x1c62fa827900e1 0x1a62366c6cd0c6d)) (q (w 0x1c2603886f1124a 0x194a2f4c5e90d01 0x9741d2470f924a 0x53c214425d85d6) (w 0x1c9e3f485588e2b 0x1cc2395c8670d65 0xadc1e2472f8176 0x1bdc2a64739856a))))) (q (q (q (q (w 0xf8c23882148e7b 0x1b0c32542158d76 0x1d06492865e88e3 0x1e7a22cc3e908b1) (w 0x1c3426a47438e02 0x1c3635d877489ab 0x1b523a2c9250bd1 0x1c221cdc3af0736)) (q (w 0x18042fd841d08da 0xe6c2f885f70bfa 0x96c24783af0e86 0xe6e1d780710e02) (w 0x1aec31887bd0c5d 0x1ba6374870e88db 0x1ba432f88350cf9 0x11b612d848f08da))) (q (q (w 0x1b743a1c03b025d 0x1d2635d87010c52 0x1d2212ec41d04b9 0x1d0c32f474b924a) (w 0x11b43a487450e96 0x1aec1cd8701075e 0x1c0401586e288db 0x123c1cd846d0d76)) (q (w 0xcdc0fc439b84b6 0x14bc0a48a2888db 0x17ea371c6bb0c52 0x9e42f885fd04ba) (w 0x1c06265870e84bb 0x1c0433e87150bf5 0xebc12e86d50d9a 0x1caa12ec25b091e)))) (q (q (q (w 0x10e2366c13b02b6 0x4ba380c47f07f6 0xdaa366c6bb0d9a 0x14bc2de836b8176) (w 0x2ec33f470f8c52 0x197c29c85c90292 0x120c128870f124a 0x94451c850e8cff)) (q (w 0x18bc48e870f1496 0x524214470f8c62 0x145c0a684288e2b 0x1c5429c82511472) (w 0x249433e865f09ee 0x1f7c33f84470e1e 0x1b941d7812f0d9a 0xe6c12e86bb0792))) (q (q (w 0x10ec125846c84bb 0x11b63e084830872 0x18a431883230a1d 0x19fe380836e89ef) (w 0x1c612e83af00e1 0xa641258251065d 0x1b94214813b0536 0x192c1cd8071075e)) (q (w 0x1c612e86530c4e 0x102a12ec7150a65 0x1a0c175839b8d76 0x96c24783af0cce) (w 0x1c431b86890cb2 0x2324463859680e3 0x1a0e35d83e48817 0x12ca205c7670815)))))) (q (q (q (q (q (w 0xebc25146cd8dba 0x128e36c825b091e 0xebc25187090da9 0x128e03886d906f6) (w 0x132e33084cb0cbd 0x1c262f887970a5d 0x1be2387c9fd07c5 0x140a395c6bb0056)) (q (w 0x18a432f82eb075e 0x1e7a3a5c64b0e93 0x1d2c25c802b0dba 0x19f23abc6bb0946) (w 0x1d5c3a288350dd2 0x128c3a584b90056 0x1aec1d7825b091e 0x275c41a86528dd3))) (q (q (w 0xac37486270e8b 0x128c3a584b9091e 0x14ba247c6bb04b6 0x12e41bd83af0f5a) (w 0xdac2e546e98d76 0x1aec25c87990a76 0xdec1d786e90e86 0x1aec1cc874b0972)) (q (w 0xdac3d6853286d7 0x1d2c25c848f0732 0x128c038837b075e 0xc6432940718d76) (w 0x52429d436b8c4e 0x1aec1f18835091f 0x1c41d786148947 0x1aec2a6872680e3)))) (q (q (q (w 0x185419380528c2b 0x256409740538d76 0xb2c35746e98d76 0x26ac24085e88d5f) (w 0x96c35884b313ae 0x1e0434044818d76 0x1c9e35d854d0cbe 0x1aec325888f07c5)) (q (w 0x26ac4de86f88e87 0x248c3da474b9406 0x1d5e35d865f0aaa 0xb0c2ad86930aa9) (w 0xc9c1d2836f0206 0x153a081c2eb0c2a 0xbee314862705f6 0x185650184290df1))) (q (q (w 0x1552349c6ef0e85 0x964377c65f0c26 0x3440b4405380a6 0x12cc11c86dd0a5e) (w 0x17c431a854f04ee 0x5a635d87050c52 0x1aec1d486bb1451 0x96c358874b0e82)) (q (w 0x14e3828053021a 0x9642fb81410aa9 0x1ac402981688283 0x192a029c14104b6) (w 0x5040298627144e 0x1ac430f4053875e 0xc9c26a416984b6 0xf041e183af02d2))))) (q (q (q (q (w 0x14e029823980e2 0x192c32986c30851 0xebc02982598c4e 0x13cc048877280a7) (w 0xea635d862b0a9e 0xcf41d48309123d 0xf941f182f705ae 0x1ac433a81690756)) (q (w 0xcf635d810d04b6 0x3ca1d4c6bb0265 0xea21d5c0a70196 0xad41b143c1816a) (w 0x13ce214868686c7 0x216233ac32702d1 0x19fe33f8741868a 0x1d2e0388053088a))) (q (q (w 0x24f43a5840d0f89 0x1c4029844508fe 0x130c26385fc80a7 0xdd638083748e97) (w 0xcf2380c6bb13a1 0xcf636a8701084a 0x197c31486f90205 0x32c0fc475d8e06)) (q (w 0x281c3a08373087a 0xebc1ab86d5067a 0x4bc35d802b04b6 0x1c402989d90e06) (w 0xad426a433d8d76 0x8e419e42b5856e 0x8e442686508473 0x7e4097843b07d2)))) (q (q (q (w 0xcdc4ec87030056 0xfd420d87c5056a 0x1ac4038833d094a 0x7e635d825b00a6) (w 0x1aec2a781430f6d 0x40c19685588473 0x18540a189aa8207 0x96c3ae82390206)) (q (w 0x1c0432541038e06 0xdcc05a812f0206 0x40e35d87030056 0x40c193848105f5) (w 0x14c1d787030056 0x5a431341038d76 0x187c3a2864a8473 0xebc26a83270472))) (q (q (w 0xf0c224825b0d62 0x40e0fc80710206 0x40c0fcc7030055 0x1b72081c6bb00a6) (w 0x1be42f489ab139a 0xc640a189288473 0x195c32585530ca6 0xea215ac6bb0c4e)) (q (w 0xd141b742b78176 0xc0c20683fb0582 0x24f423f846d082a 0x96c0298103088a) (w 0x5041f1405380e2 0x1c141bd83af0eae 0x19aa081c6bb00a6 0x1a4a17dc62d0a9a))))))) (q (q (q (q (q (q (w 0xcb6327864b0d42 0x154a19ec6ab0bf9 0x40c2fa864b02a6 0x1aec029837b075e) (w 0x4bc0a389588207 0x1a8435d85350c52 0xf0c029865d0bee 0x280a0a9c0710206)) (q (w 0x10ee35d86dd0f32 0x10f635d87050e11 0x1c141d7814f07c5 0x1afc27e44498d76) (w 0x11242fd85fd05d6 0xdec1d7843d025e 0x155c1f1443d8d76 0xdec1d7843d0d42))) (q (q (w 0x40c1e1870500a6 0xcb435d815300e2 0xebc38281030786 0x156a081c05300e2) (w 0xf8c0a1854f106a 0xac11c86bb0936 0xdec1d786bb0e06 0x54e3a4810300a6)) (q (w 0x126c21d84a30dc5 0x1a84381802b0e06 0xebc0a983c30dd6 0x1c4081805306f6) (w 0x1f5a081c6bb0e92 0x192c25f837b075e 0x14c08185530cae 0x5243a141538d76)))) (q (q (q (w 0x14cc32b864b097e 0xebc0a983c30d42 0x40c03880530c9e 0x14c1a588588207) (w 0x54e0388103088a 0x1f1211cc1d90fb5 0xe540a9832d8dd6 0x14e03880530206)) (q (w 0x1c615882b30789 0x10e403884450f51 0xaa415282b30b66 0x96c02982ab055e) (w 0x1a3c260860280a7 0x15342fd41038dfa 0x1df42f341538be2 0xa962ec85e50bda))) (q (q (w 0x17942ec88f70bb9 0xada21dc0530a92 0x251444e413d827a 0x112606785a8887b) (w 0x1532236c6bb0ef1 0x4d2240c65f0df2 0x19142db41358d76 0x17ac2ec849b8bca)) (q (w 0x135635d86cc8947 0x154e02a805b035d 0x16ce0c980d50e8d 0x1f84027811102d9) (w 0x53c2ef461f9212 0x40c26a468f8ba6 0xe9e35d83a689ab 0x1c3419384590ef9))))) (q (q (q (q (w 0x17642f285ed0bce 0x16cc30f4459875e 0x40c39e85fa8d27 0x53c30a84b28d57) (w 0x120626a84810d56 0x1202259c6150e4d 0x116434986bb0206 0x25ac1e48053075e)) (q (w 0x197c3be86608207 0x5b413544598cce 0x1b02240c6c10222 0x1356135826f0226) (w 0x16f429781550459 0x55631485f10c62 0x28cc09d83e308b1 0x1b640b8811308b3))) (q (q (w 0x185635d837b07d2 0x55430a8111107d 0xb541d7861f025e 0xfc41c883050732) (w 0x219c09a46158d76 0x3f408f80830a16 0x84097815508b2 0xb342d987ff06f2)) (q (w 0x1a541828615000a 0x1f1c1bd83990722 0xa941f886d905aa 0x14c1e4810307d2) (w 0x14e222cc6bb075e 0x20a230ac67d0e2a 0x10dc13686ab8d76 0xa944b58459064e)))) (q (q (q (w 0x1852152c05307d2 0xe641cd43a5874a 0x177c175842902a2 0x10de2ec85e50bce) (w 0x116608981110ae9 0x1682240c1130901 0x94c44e85a1886a 0x9bc36081ad1232)) (q (w 0xaf4240883f04da 0x94e1d784371086 0x33c35585a104d9 0x94c3ca85a9064e) (w 0x10dc34983af086e 0x12042d54253875e 0x168635d886e857b 0x1aec2e5886d0a75))) (q (q (w 0x4ec1f185a08c2b 0xaf4240800b1466 0xdec09781551086 0x1b6435d83990c3e) (w 0x14d40a385a08d27 0xdec0aa870f0bee 0x1a4c2d9812f0d76 0xe6418286d9075e)) (q (w 0xf1421b82530d76 0xebc08182a50e9e 0x40e4b583c900a6 0x9620aac9d70f79) (w 0x128a081c3af0206 0xafc17d4253914a 0x1c8c0d68725001a 0x67c24085ab04de)))))) (q (q (q (q (q (w 0x94a12cc29b0532 0x22942ef812f0076 0x229436642538d76 0x56425942a58d76) (w 0x187c12c42bf8276 0x22941d782a5057e 0x14c4b582530c3e 0xe8a12cc3c90206)) (q (w 0x1e541bc834b019e 0xebc4b587a4854b 0x1ce416682a5064e 0x56412b42a58d76) (w 0x5f40da829b079a 0x9bc13681af03da 0x94c2d98003054a 0x96408183c900a6))) (q (q (w 0x1aec015815484a7 0x94c32c86510ca6 0x13f20aac103114a 0xbac3e985d913d6) (w 0x17642f285e70bbe 0x96627b863684a7 0x4fe3308691027d 0x4fc39b89e10d05)) (q (w 0x28cc09d815b04b2 0x9b40d4804903da 0x120415e826f107e 0x176a152c7d31196) (w 0x52412c815b107a 0x232c314862d0a5e 0x9bc0d4813e84b3 0x4d209fc11f02b6)))) (q (q (q (w 0x1d9c137814501fa 0xa6c14c8891036a 0x232c32e8075027e 0x56c39b8682827f) (w 0x9ba15ec3af0276 0xa6c1d280fd084e 0x96409f89e1057a 0x232c1d782a50006)) (q (w 0x97209fc2530fa6 0x189c329864b1196 0xebc0818155027e 0x27d2081c3c900a6) (w 0x52c3b8413f829a 0x27844be86668297 0xb540d2891682ab 0x158a129c34506a2))) (q (q (w 0xf0c3e282598722 0x17744e6854884bb 0x126a152c5d90bca 0x17742ef85eb097e) (w 0xa9215ec0530bb2 0xaf4222825d00a6 0x14c2ef85e30206 0xaf60718122854b)) (q (w 0x1dea15fc0750269 0x1aec36342d58d76 0xe1c05f895485f7 0xf8c09982f705ae) (w 0x153c08086bb1252 0x261431586270c6a 0x184c2ad41338c52 0xb5e35d83e50632))))) (q (q (q (q (w 0xdb2182c9bb0be1 0x161431843518176 0x4c41bb43a58c6a 0x19942c28660878b) (w 0x194c2a6867c8793 0xf2427984630852 0x4bc38283af074a 0x11bc3c943a58d76)) (q (w 0x170c2e484970b96 0xe942e085bd0b9e 0xe9635d8705025e 0xbb4231814f1315) (w 0xf360a786648793 0xf221f1c14f0b85 0xe941f183cd0e0a 0x17d43828152874b))) (q (q (w 0xe961d281538dee 0x261436e8a0d0139 0x27635d87030c52 0xf2644c821b0e31) (w 0xf9629c84970a65 0x4ec51486ef0c95 0x2741e4844b0e4a 0x18a204ec6bb0e06)) (q (w 0x16f221bc64b0dde 0x1b5c2ac41338266 0xd5c09982b505ae 0x4ce3818437084a) (w 0xad614c883d0da5 0x274099813b0232 0xa941d283af025e 0x102204ec6bb0206)))) (q (q (q (w 0x10f406b82e10e76 0x9b421984350a4a 0x112c392811f107e 0x1352097c2c90792) (w 0x1abc14d86d3036a 0xf0c09781590ed6 0xe9404e86eb0f8a 0x11b204ec2a50206)) (q (w 0xd2c129412f85d6 0x27422282a510b2 0x23f452241338206 0x4cc1cc867e84a7) (w 0x4ce081809d088a 0xd141ba88fb01ad 0xf4c137884510b2 0x13640d2824b04a2))) (q (q (w 0x129437583030722 0x27422282a50266 0x1bac12c41338206 0x1bac3e283c3088a) (w 0x276081809d0266 0xe6c1cb81510851 0x179417585df0bce 0x1764358843b0f8a)) (q (w 0x14c1d785e30bba 0x1aec09b41338206 0x1f820a8c867026f 0x16cc06e81a5885e) (w 0x37604e813306ae 0x2c2af84030b05 0x37604e80dd000a 0x1aec06e81f90139)))))))))) (q (q (q (q (q (w 0x111412e843a81bb 0x14c2f1810301ba 0x16cc0d281708267 0x11144a1833710c6) (w 0x40c04e80dd0266 0x13043228616813b 0x4c3ad85690bde 0xaac1548009001e)) (q (w 0x3ac3b540dd8c42 0x15b437983c70746 0x37415882b3055e 0x175c0388439088a) (w 0xaac154860f0c0e 0x1a2a029c053013a 0x173a038c46308ce 0x27603885cd08be))) (q (q (w 0xf8206ec6bb0271 0x1aec1b341038d76 0x4e635d83688267 0xeb20fcc6bb06c9) (w 0x1aec18642598d76 0xa9635d830e84bb 0x1dca157c6bb1015 0x1aec3e742b18d76)) (q (w 0x7e35d801e8567 0x235a164c6bb0f79 0x1aec44d42d78d76 0xc3635d899a85c3) (w 0x1d8a17bc6bb05ed 0x1aec01d430f8d76 0xd2e35d878a8077 0x43a1b2c6bb1481)))) (q (q (q (w 0x1aec015410f8d76 0xd9e35d846e8057 0xea21b4c4c30d09 0x3fc09a43758202) (w 0x25e15580968737 0x24b2155c2eb0b91 0x4da1d1c3a90e62 0x19c28843a580ce)) (q (w 0x9c64c38270875b 0xf1e14b824b103d 0x1c21e4c02507a1 0x1a9c33143d19172) (w 0xff41bb80b500ea 0x24e41cc8633090e 0xf442ff80710b62 0x1f640a7866287c3))) (q (q (w 0xf442ff85b10d0a 0x17fa1e8c3e10456 0xe6440a84871296 0x4ec34280711272) (w 0x1f621f0c5b107a2 0xf12217c1cf0426 0xf4409d83e107fa 0x24e41cc86330b62)) (q (w 0xf74152407180e2 0xe241c684e6878b 0xf76257829087a3 0x4da1f0c1010279) (w 0x1d43e943fd8292 0x18cc33183fd0867 0x1c6038853d0176 0xcea1fec8310fa5))))) (q (q (q (q (w 0x1f643e94347868e 0x79e0f38910886f 0x12bc01d81cf0bfd 0x10ee33180710b9a) (w 0x10f6042805b02c1 0x1a0a236c0750549 0xec3e9446f8626 0x1c42e684af0bfe)) (q (w 0x2dc26840718cc6 0xcfc04984e0816f 0x740cb81b28127 0x70c0e0808d008a) (w 0xa3c1018137026a 0x186c338801d8522 0x1d403884af0b1a 0x22621e8088808b))) (q (q (w 0x12bc046c3670d45 0x10ec02241978962 0x53c34286330b62 0x9ec022c66300e2) (w 0x28e40ec887880e3 0x38407180ab0102 0x1254038868481c3 0x92443c40718226)) (q (w 0x75c0ec80fb0367 0x20c040812d0d2a 0x20630e867301c2 0x76443c824901ed) (w 0x6ca07bc55d00b6 0x70e14a81b3849a 0x84040805b01ee 0x26403884df004a)))) (q (q (w 0x157428d853d0bfe 0x6cc221855c804b 0x48a038c55d00b6 0x1c62ae807101c2) (w 0x206092869501f5 0x21e4070c0ab0245 0x1f60e1807d03b2 0x1f402d82bd1471)) (w 0x146c2ae802500e2 0x5240a681430a7a 0x960a785ff0276 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,156544844363359427010355186348799643697158),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,2596396037224945206889814532816910),(15,98531808126558274660712520),(18,1089954130602762273),(21,136352395354240),(29,869295341987176495),(31,963853890657984601),(33,262466865186225991416331493382),(34,16241320050),(40,584374197137547169209099985036),(41,16309264599),(43,14564253847),(53,4169446089253156413457),(59,837722310470656017),(60,1026919683100868776),(64,310372248648528833011484091986929035346056),(68,515041091276092816812334497928),(70,2596450523211174891448663126958112),(73,16617236416925606785221221818539524102),(75,16376553667),(77,12550594707),(78,136355683680375),(84,64383048328715367900954771),(89,1121502422369542289),(91,123615100178949695544049670),(110,1745010702),(112,6678442016945235763340),(115,864793391291703329),(129,576514084792107088),(130,14351864159359312551942),(132,117660227911766),(135,117655663566870),(139,12483526811),(140,10470162465),(144,121508115734677),(151,481938492550144017),(152,83018429882400),(153,531473140380385302),(154,2147696654),(155,2147663886),(156,531472590289027094),(158,30238516133913),(159,1134986279189749793),(160,12886179873),(162,10201727009),(165,43435071586321),(168,79167991578646),(169,136352328237120),(170,2064513),(179,549504033443430435),(180,50583642456123),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(186,14351864157160289263626),(187,873791246241448070),(188,873793445264703622),(189,873797843311214726),(196,107214464712872),(198,544988887400439881),(199,136902151151776),(202,100066833784966),(203,299617459219596615550576746528),(205,9187523508080217874633),(206,85772108431393),(210,133603213631627),(215,11544125578),(217,8929093428119875035250),(223,752159965602775087),(230,9664208945),(234,432378003042197542),(240,4280162589091381600311),(241,11289920813158069854226),(243,968375087236817043),(244,8117274542246364061835),(251,134156727574675),(252,531473140380483606),(253,1089973376620331187),(254,1089971177462849682),(255,1135043461982863577),(256,1089973376620322962),(260,1121514517064769689),(265,4390680905253208326191),(266,2596457951153937206545746238079008),(269,16980541617),(271,1139547610493149365),(278,4169256924873861890073),(282,4464648029931456340016),(284,1121502421430042769),(286,1139547609419407541),(288,85768349687833),(297,76473745663674068514472104),(300,549489187821797402),(302,43985767317518),(303,1117010367546916986),(304,68723436568605),(305,102815948316811),(306,810742502202245148),(312,8412557569709464420508),(313,720662262377971805),(318,133056477839526),(319,100059182391311),(320,123617277192009961460531234),(321,123315045737123898500644930),(322,1134992875521056829),(325,544988886527975456),(338,43985767284750),(339,1663114),(341,819705165262708790),(342,101167351931015),(343,8389599347),(344,32437740740630),(345,70376932171831),(346,9334921798840191492241),(347,30238717460505),(348,128103306305670),(351,43433863675930),(354,563016481593065532),(355,118211594346631),(356,68727396507755),(359,85765866651670),(360,118761685434439),(362,43432856961041),(363,544988887132012576),(364,9150553451042148909206),(365,869293696008462448),(366,896308694488260742),(368,70376462573655),(369,1103501219409182857),(370,1049431081818857606),(371,65289669010057027776749704),(372,2332724720236450689190755142156294),(374,12885540897),(375,58829979664395),(376,481935193277063238),(377,136355079848104),(379,38690127670121315522838554),(381,30238717452302),(386,864744460943622176),(389,118761685926089),(390,38689205310399632579715104),(391,67078129066049),(392,43435675926542),(398,79172421288017),(401,4612194978517701885969),(406,1139532215182966941),(407,6641625096038661234721),(408,12470512451469814947858),(412,1094498968627724434),(413,133055135768722),(414,864776897878794299),(417,133603213615274),(419,134706416476306),(420,481935191867539503),(421,4722929486155286315037),(422,4464643554371925901368),(424,355814610286411801),(426,53332421091350),(433,14832705692),(434,102257735761942),(436,133049564938337),(437,6510297169),(438,43433863675926),(440,68916704763853643288092819),(442,50029926785046),(450,136353804386393),(453,950361788171845811),(456,9187505488733838868674),(457,118211795427475),(461,32437740740622),(462,9187505488733100589209),(463,136354006221005),(465,837755298705047574),(466,25840670916625),(467,549489738181656650),(468,2147696662),(469,65289927079803932852248712),(470,963849490866233359),(476,68725584314397),(477,6863017558368784269427),(480,10133700634),(482,7969961757748177854478),(483,75264561364439886183399594),(484,133055336538247),(485,53332421091342),(486,136347495440417),(487,4722803379867624931353),(488,123314123386405014953541657),(489,1067478468093370536),(490,517963990832963654),(491,1026923531458674856),(492,106115154485392),(493,47832447057934),(494,535964093543481376),(496,50031470288921),(497,100059920646177),(498,10201554968),(499,12550856885),(501,1982691),(510,576522879072960544),(511,837731659003936800),(517,9298028294199628144764),(521,16913375404),(522,139104933011692),(524,486447588594638895),(528,837771247731761298),(529,684609272277508120),(531,11879669898),(532,508960090381475872),(533,36876591452328370553708631),(535,35969712453515984687718432),(537,647183),(539,62126769504288),(545,106115221397649),(548,118761685459079),(553,130304007536784),(554,62125561430033),(555,1139547061408858292),(556,842259452384034894),(557,106115154485408),(558,138550948364315),(560,12483256416),(566,43985767284783),(567,941322697374924832),(568,12885639201),(569,102264246067216),(570,136349106503793),(580,12885909568),(583,83570400698401),(584,1982587),(588,12483256432),(591,8412557571358463312011),(592,117660630597718),(602,68727597654071),(605,562985691509030944),(612,14351864145614343323654),(613,68725919940668),(614,3187015),(615,14942159955973048975366),(616,15089733908562725388294),(617,15089887040847405711394),(619,14647165200672710262850),(620,1139547611231617208),(622,3350845),(623,1089951383434608754),(625,80273610948720),(626,6752197464743073595478),(627,15052993570294320398402),(628,837749804301860987),(629,55616380669045303061651592),(630,133605830647955),(631,1099011914909311159),(636,455612715245090992391564951686),(637,47832447057946),(638,508960089509019662),(639,1139544310817661106),(640,968376736504135827),(641,50583642390587),(645,12886081569),(646,563003285842886688),(656,5792971277609987088524),(657,684627416971264024),(662,6383294111765882896523),(667,810742502202212376),(673,7084207325725359611937),(674,1094493471136735379),(678,576525630670856271),(681,94018781454477),(683,125906967076897),(688,138548935098401),(690,80273610948654),(694,14497276099),(695,864771402066083904),(696,133055471313042),(698,80273610948686),(700,963869287847886934),(702,80273610948698),(704,80273610948704),(706,4464621008333423632416),(707,436899197540114461),(709,616549754653358691810852618290),(711,11544125595),(713,14161502355),(715,1135006073687965820),(717,15906545836),(719,517963990832963606),(724,118761685434503),(727,1121522214183026840),(729,1094492919501873287),(730,517963990832963609),(756,136351656632426),(764,118761685377159),(778,6715299451551590244384),(783,8965991420967171367046),(785,1134986279256711183),(820,8255176795),(826,116004651491387),(829,7121285487298574753916),(833,576514084792041504),(839,105565598990369),(840,79172421287985),(842,1026942225639678146),(843,105560230600737),(844,12885770273),(845,136349643309145),(846,12550815771),(847,102261024579611),(848,8412692696941886718105),(849,576514084523606048),(850,119303521828929),(852,76168082596369125576400928),(854,38690090871222505516490808),(856,1523835),(857,50031738748942),(858,1139547609419415733),(859,136351656632407),(860,136353804632183),(862,481917598943272974),(863,105557411618831),(864,8965991420966902775942),(865,105559626563617),(866,118761685573782),(868,5755861582591499362336),(869,139104596893867),(871,1121523864993988761),(872,1139547611231568050),(873,9334921798841869369497),(877,1139531664957218976),(878,136351656632398),(879,1135024766056366199),(880,1121530459983323305),(882,136903694753961),(883,14315123807345938333762),(884,50033081147424),(885,2072805),(886,972895729294393494),(888,576514084792107040),(889,14430003350),(890,1117025761380720704),(892,136351656632416),(893,1139547611231699122),(895,1139547611231748312),(897,2031745),(899,963870386621186074),(901,10469769243),(904,16711983288),(905,842274297670213779),(907,16912711773),(908,9150454355355390812312),(909,97866870423610),(910,517946946456313882),(911,6494024117452704669832),(912,97309933518862),(913,102816753819802),(914,9150454355355659141272),(916,97309933486094),(917,1116998819050872928),(918,806209208243904534),(919,409860005374984217),(920,50031738748950),(921,531455546046693401),(922,139102986346675),(923,9664471121),(927,76171514204269013838307544),(931,1094477526070509718),(933,12885958753),(934,76473561164692741804105885),(935,133605831188693),(936,100065222246415),(937,1007728),(938,8154384215269987958920),(940,47833118097433),(941,1094498968359362743),(943,68727396376667),(944,4612167956919938048026),(946,1121529912375124149),(947,106114483200145),(948,62871485144761566481203340),(949,106115221397657),(950,47832514355250),(951,16912711792),(959,102816485163155),(962,869295894494970001),(964,9298280542510085734569),(966,76473745663674069454094493),(967,55616491349509745386070151),(968,4722929486155488100432),(969,508960090113040416),(974,4612235510914348630090),(977,8965959893569615552647),(983,62127709175825),(989,896278454763905098),(993,133055404237001),(996,53328461643798),(998,4501442453732627988506),(1001,46),(1002,869296444452053046),(1004,508942495779250208),(1005,1121502421899878560),(1007,136902151168160),(1008,133603213631642),(1011,106115221495975),(1013,136355079987377),(1015,70427898814747242860322966),(1017,75264635254966529005322272),(1019,193140409413007300944476585990),(1020,12214820918),(1021,136903694680181),(1023,118211594018951),(1025,1089989871509602502),(1026,1139544311555875029),(1027,972895730301067417),(1028,481935193277063182),(1030,136902151168176),(1031,8929061901822569136274),(1033,118761685704839),(1034,1121523865061171353),(1035,8597155634078012596374),(1037,1121515068900958361),(1038,139104932823221),(1039,1089973926376145066),(1040,7674638247921580048399),(1042,1121523865061089449),(1043,136903694672041),(1046,819713961355730998),(1049,563016478237302816),(1050,549504033309335631),(1051,869287647553724561),(1053,106115020095641),(1054,106114483224721),(1056,990879889489027212),(1057,1121529913046163637),(1061,50029926785038),(1063,91812442529806),(1064,1103514961828012178),(1067,102261024219179),(1068,139104597213340),(1070,15369437304),(1075,9664061455),(1080,837727810914353174),(1081,702630267789516861),(1083,117659958960218),(1084,1089970077414260850),(1085,837768498281513018),(1086,98967590600794),(1087,133055739748507),(1088,864790096045736000),(1089,121510397894802),(1090,9003105604190109843602),(1091,139104596877450),(1092,102816753819818),(1093,1022384192871030826),(1100,16980541612),(1103,65289410570967669760229521),(1104,136902151110825),(1105,136355079987368),(1106,16913465473),(1107,1121502422369714342),(1112,1134975281925840971),(1114,8929061902373466046630),(1118,100062068351030),(1122,9150562451642387767445),(1123,106115020071065),(1124,106114214731921),(1125,136902150955161),(1126,9298276039463032750258),(1127,4612235521361185693788),(1128,977343248056573984),(1129,4501523517975896342554),(1130,4722929486155488034848),(1132,4722803382617142657056),(1135,101167351849095),(1138,136347428741232),(1139,1116991675178483832),(1140,1089988764011003926),(1142,6789226075723928920202),(1144,995384038738034832),(1145,102816283811987),(1149,10470252679),(1150,124806650757288),(1152,4612194984015663161404),(1154,4612194984015327404061),(1155,68915893003520062491336849),(1156,133603213631658),(1157,68915893003520612515602577),(1165,136355683164238),(1166,98967590600782),(1168,1139547611231748280),(1169,7181434955),(1171,117659959230487),(1173,98967590600800),(1176,6442835983),(1177,97312081043494),(1179,76170148775871153234411665),(1181,8590934134),(1182,16711983320),(1187,37783101309053013278023727),(1188,102816619405459),(1189,833228057832972320),(1190,138552827404374),(1191,117660629778465),(1193,995357646566055968),(1195,6530926612800183943316),(1196,409871000759820320),(1197,121510196510876),(1198,508942495779258400),(1199,139104933011676),(1200,963832449174519889),(1201,117653515919375),(1204,599219200853962210123991867406),(1205,2064507),(1206,1022417731935420554),(1207,1135043453593067613),(1208,391843407305375761),(1209,9150404781668655431706),(1211,98412129615927),(1212,8389615712),(1213,1135007169910759478),(1216,9187577548526832779416),(1218,1007694),(1223,8412544060560386654376),(1224,1134986277444886544),(1226,85772310036623),(1233,453131393819343972443988688910),(1234,432388998896672800),(1235,52780517941280),(1236,102261024219168),(1238,436896996973273114),(1243,842259452384034912),(1247,98967590600816),(1248,138545579434077),(1249,8590901344),(1251,436899197472923677),(1252,118211594215574),(1254,481938492550144029),(1255,1026919682966642856),(1259,136351656632410),(1261,16644006008),(1262,106114684493969),(1265,102262097961003),(1266,1135043457754038391),(1268,12148154512),(1269,102258474082319),(1272,1116994974384054330),(1273,79173226815504),(1278,105563317608481),(1280,102264782938136),(1281,136351656632432),(1283,85772108308513),(1295,9298122867041077305433),(1297,1121502421430018193),(1304,7083959587058890432544),(1307,869295894763405457),(1308,869295894763380881),(1311,42884913168406),(1313,106115221495953),(1318,7121240442505469853848),(1320,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574888,get4 s2574888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6055878510f1 0x3c401b88c710f1 0x1c60d980710366 0x1f607986950115) (w 0x146c2ae876700e1 0x17fc09d814d0286 0x1e42012c025029e 0x14f2038c37b0972)) (q (w 0x24ea012c0250292 0x1d406e40f7897a 0x9601286628367 0xd3c10380ed0161) (w 0x9b4024812b0252 0x126089800b04de 0x24ea058c0750621 0xafc3e940ed8926))) (q (q (w 0x70e17582588257 0x1d2c33084c50bed 0x81e444881e8407 0x182a13dc06904b9) (w 0x51c2fb42bd8ada 0x80c49d433f93fa 0xb3c1d185dc869f 0xd861b083a8859f)) (q (w 0x37606e835f0621 0x92429881490c75 0xa6a188c13b0532 0x20f4188857903b2) (w 0x18ea188c94f0276 0xd7e1888511029a 0x1bc21b3c24d0ed5 0x18f400e43a3875e)))) (q (q (q (w 0x10ee1af86090aee 0x10f632084690b91 0x19221fdc3fb08fd 0x120620d841d082a) (w 0xf72249c35f0fe5 0x249c1b642138426 0x12561af82be87bb 0x9bc0d480750381)) (q (w 0x18943e9849501fa 0x5741ee44958212 0x18942f985110fb6 0x1f4c32181cf03a2) (w 0x1ae424a81c706be 0x18ec1aa86388937 0x71c14b8251124e 0x17cc3b385510d72))) (q (q (w 0x12540e88511039e 0x126c2bc86430fa6 0x17cc125829683a3 0x1f4c0e88643039e) (w 0x74635c8495038e 0x6a4324848b082d 0x111c0c1826b1132 0x190424083e903da)) (q (w 0x24ea1f4c1091086 0x111444c44178916 0x19042458649088f 0x7442f9817d061e) (w 0x192416486408903 0x103c240824f1242 0x744164448183a2 0x14c409e85be892b))))) (q (q (q (q (w 0x94408f80fd0aa2 0x1b2c14b829b04de 0x1924222895f0436 0x15e40848641092a) (w 0x260209ec3e90902 0x18fc30584d9073a 0xe7412a4495888a 0x105418184950926)) (q (w 0xb24324844512be 0x80c2f981cf0c82 0x18fc30585a3027a 0x4f61f4848103a2) (w 0x18e212ac1d11275 0x190432380f7092e 0x154207bc13d03a2 0xd5209ec15b06ea))) (q (q (w 0x56c0ae8551124e 0xd7c3ec41d18532 0x1544425863886eb 0xd7c09b89270ed6) (w 0x18e21f4c5a3075a 0x7461f4863b03a2 0x17cc0e782030875 0x7f20e8c5a303a2)) (q (w 0x258c0e843e98146 0xdd42d141d18b46 0x20f21bac1d10456 0x120633d843b82ba) (w 0x15e41d480fd0e45 0xd7c14d883d03b2 0xdd42f98481124e 0x4f408481d1093a)))) (q (q (q (w 0xd7c0848481124e 0xdd42f9849d03a2 0xeb41af8136827b 0x6dc22b43ad8b46) (w 0x92433d80f7040e 0x4f41d6892704a2 0xdd42f9849d03a2 0x81a07bc6390212)) (q (w 0x4260da81bb082a 0x95209ec0f71299 0x4f407b8649096e 0x60c228889881ef) (w 0xc60198030827b 0x7460fb81ed1109 0x81e136858f04d5 0x139a07bc0f70c85))) (q (q (w 0x273a12ac37d06fe 0xdd614d8299033e 0x80a1bec289069d 0x27a414b43ad8532) (w 0x1cdc175827a8903 0x124e28c867d0c62 0x1256088811309c5 0x179a24dc7030055)) (q (w 0x24ea251c653021a 0xe0437844b388ce 0x55e0ab889e897f 0x48a260c09f1329) (w 0x13f431b44d58222 0x4ec09b44d98cce 0x13ce2a1861089c3 0x15f4195858b0b3d)))))) (q (q (q (q (q (w 0x51c29184e508ca 0x159430380b506da 0x7cc26f821d03be 0x137e0f8856f02de) (w 0x160401d84c30c31 0x7c40b7856509be 0x24ea26fc1f30922 0x47c0b044e58922)) (q (w 0x6e413784a90106 0x242c04489cf0376 0x241c14e44f783ca 0x27f419f853489fb) (w 0x4ec0a284fd067f 0x1b400081f889fb 0x12e41a581370752 0x14cc31c864b0706))) (q (q (w 0xd2e23280448003 0x1d7c32a857b0001 0x61a5810f13fa 0x1a3432c8a1f0b3d) (w 0x258432140018002 0xc4c39b84f70002 0x5c05a81f304b6 0x8406a80cd11be)) (q (w 0x87438881e5000e 0x14bc1e786248003 0x9f4207800106da 0x33438884fd0406) (w 0x88426f80d5005a 0x60f980b5043a 0x2d4000836d0c51 0x137c066871109fa)))) (q (q (q (w 0x1452000c7d3043a 0xfc2da4021874a 0xfe29d86530c86 0x8401d83690986) (w 0x2d43e98297120e 0x33427e80d503e6 0x87426f80010e22 0xe441ce80d88003)) (q (w 0x10b4195847081b3 0x124407284830882 0x154012834b0246 0x142c06881130622) (w 0x4ec14c84fd0282 0x1c4400081f303be 0xf0c0244025843a 0x44c24f882701b2))) (q (q (w 0x43e388800f0006 0xaec42c847704f9 0x3c00180d900ae 0x107c413807881b3) (w 0xc4610e871103ca 0x3c188840d0581 0x3642438483089e 0x8840008711021e)) (q (w 0x12a410e81f303e2 0x9bc07e83c08623 0x5421e7c0250707 0x10440d382c10eaa) (w 0x134133849f0346 0x121c2278311079e 0x7cc08780d90906 0x3c11080b503e2))))) (q (q (q (q (w 0x1f4c10e87110002 0x8743c440d9804a 0x3660f980d903ca 0x36403c81ad0705) (w 0x874388800103ca 0xd543294001804a 0x36643985f6804b 0x1982087c5570cb9)) (q (w 0x3b20d6c737063a 0x198c325863b0696 0x7c6404865e83cb 0x263a10ec2b10aa9) (w 0x886235824310ba 0x40608083610771 0x24240f9804f11d9 0x8ac25d85490fc2))) (q (q (w 0x12742ad86a9039e 0x17ec20e85fc84cf 0xc4651887d28563 0x4440d4888b0671) (w 0xd5c25887e11212 0xc442e9834b03e6 0x152c2dc82b10bf6 0x1d1a158c10108d2)) (q (w 0xce40b881930782 0x1f840d280fd0222 0xc461a581f306ae 0x80c18882670fa5) (w 0x4061a582b10202 0x170c133ca510b79 0xaae15587ae8623 0xed42e584290b79)))) (q (q (q (w 0x40623481010b86 0x17542b589eb0039 0x179c3e981cf0bc2 0x40615882030202) (w 0x4ec0ad821d0bbd 0xac05a803b0fbe 0xac6222821a843b 0x2d409d803b0041)) (q (w 0xac3ef87d3043a 0x71c01d81d48043 0x84113818b101a 0xec2ef802b0486) (w 0x4f40aa40218fa6 0x2032010c0210e06 0x8fc3f3402b83ae 0x24840d1829683ab))) (q (q (w 0x8fc0bf81d5116a 0x116c0ad84808347 0xec31441d58476 0x130c318421d8fa6) (w 0x87610e86290477 0x229c11fc001044d 0xb43a3431d8486 0x9c3d1402d805e)) (q (w 0x5c4154875a805f 0x242404d816d82da 0x1f8420284ec86ab 0xd860f9809b0452) (w 0xe0e0f984050451 0x64e0f981930451 0xd840c981a502d5 0xe0c3ad82a90452))))))) (q (q (q (q (q (q (w 0x1d64312416b83e6 0x33406a85f10a5e 0x1f840d280fd06aa 0x207a06ac21d02d6) (w 0x8fc111416b8306 0x7460e884a68327 0xd32111c3f507a5 0x19a432542298702)) (q (w 0x1b0c24b8698847f 0x109a1a6c23f0553 0x9ac14d826d009e 0xd56358813b069a) (w 0x1caa1b0c4450871 0x24f439f4383895e 0xf0626186a28773 0x4ca076c46501d9))) (q (q (w 0x13141fe413388ca 0x24e1518092879f 0xa3a10ac4c70429 0x2092144c2890406) (w 0x914113840900ae 0x1a0c8c40f0322 0x1722113c24d0492 0x25e4333424592f6)) (q (w 0x183c24b8616851f 0xf4e11489728547 0xd561aa812b1309 0xfd6463815906e9) (w 0xd56358869d06a9 0x9ca1ebc6eb07ad 0x9ce12c83a701fa 0xe9e25b84c30ccd)))) (q (q (q (w 0x64c14b819903b9 0x126a0eec49b0486 0x88424d41a38346 0x8840ee81a28443) (w 0x126c12182211486 0xe842cd84aa83bb 0x126c121815d1302 0x87c35a840d07b2)) (q (w 0x126c12181dd08a2 0x68c11041dd86ae 0x1f7a10fc45b0347 0x77624d83a703ba) (w 0x126c121884f0325 0x114c0e3841512d2 0x60c01582970fa6 0x126c12181dd02fa))) (q (q (w 0x77625b84c30cce 0x24aa03dc07b02bd 0xa5c01581d907ce 0x126c121807b0a2a) (w 0xe64362407b8986 0x64c31d83a181a2 0x130c03d849b0486 0x130c1cd85de80f7)) (q (w 0x4740ee807b0276 0x1ee24d8243075a 0x1ec08ec4330439 0x47409d839a80f7) (w 0x1f4a03dc07b0bce 0xa5c0c581dd8e52 0x90c08e807b0326 0x1ee24d87df0936))))) (q (q (q (q (w 0x47624d82430759 0x77614b806903b9 0x130c2aa84430a2a 0x1ec24d8243043a) (w 0x77428c439b8316 0x4741cd855b02b6 0x126c121821d0316 0x114c20a411d80f6)) (q (w 0x5f401588b5052e 0x126c18e82430306 0x126c18e81a303bb 0x15543c9855a8347) (w 0x68c35a81d506f6 0x4ec03d8243043a 0xc740aa81dd043e 0x126a03dc49b023a))) (q (q (w 0x6fc32f411d901a 0xec2ef80210346 0x4740e3807b0fa6 0x1ec01d81e48043) (w 0x21741f389cf1212 0x90c0c9819908d6 0x68e010811d0936 0x14142d6812f0b49)) (q (w 0xac10e81a30b4e 0x12a443f840706f2 0x242413782210376 0xf9c4e7826b0002) (w 0x64c0cc846b10ba 0x8424d811d0486 0x1ac05985148003 0x177c13085550cbe)))) (q (q (q (w 0x874453831d03be 0xec33386610936 0x6000807b0fa6 0x472010c92304f5) (w 0x40c587d31266 0x8428a4001843a 0x23a2010c65f0c52 0x90429a402b8d46)) (q (w 0x1cd403c403b940e 0x14cc05d85c080d7 0x45c023812c80f7 0xe3c3c940b38236) (w 0x476231893a822f 0x4be313810d0bb1 0x46a0d1c10d0385 0x22c432c404b8096))) (q (q (w 0x6fe0aa89c28237 0x18dc344811b09b1 0x4ec09481408237 0x71e1e686008387) (w 0x75632581f10c51 0x1f220eec7d90cc1 0x32c27541e58176 0x87635083aa83e3)) (q (w 0x14ba10fc3b50c6d 0x18c2110c5bd045a 0x32c052424180ea 0x2ce0598126814b) (w 0x19aa10fc21f0c4d 0x129a121c64f092e 0x12441aa896b086a 0x201213dc30b04c3)))))) (q (q (q (q (q (w 0xdbc13d82c10806 0x12444b582a304c2 0x4641b642618486 0x12241f2876b1192) (w 0x85c115822f0462 0x1e405a87d3130a 0x276c21a841f06e6 0x9844af84a70952)) (q (w 0x7b44b581df0962 0x12441aa81f30ff2 0x124402982430d62 0x1d4c2c289da845f) (w 0x2614468822e84c3 0x934392422f847e 0x129c03c84450532 0x25ac09d82a90db6))) (q (q (w 0x12441aa81f303da 0x1d4a13dc2430d62 0x1244029827b045e 0x231c08c422f847e) (w 0x128400080f6847f 0x17f418c85f084f7 0xc2e18c85e68553 0x1bc435183170505)) (q (w 0xc7605384d48507 0xe3e0688247102d 0xaae2e582ab0a0d 0xe6e07c820b01e5) (w 0x17c20c4c8c90311 0x96213bc54f04ee 0x1d424b82eb01ba 0xab612382ac81bb)))) (q (q (q (w 0x9b413781ed06e9 0x129c4ad843883db 0xeae27d85c2874f 0xa920d3c1a705c9) (w 0x10ac31e42e580d2 0xfbc1f6864d0ce2 0x19c28c43ad8922 0x14cc2468540879b)) (q (w 0xb3e05d82ce87b3 0x5a20f2c14903c9 0x29442fa43e7876a 0xfbe1fd836e87db) (w 0x4121fdc4b911a9 0x19609b83a900ca 0x9a2082c1a10539 0x11427241a187ea))) (q (q (w 0x9a60c78374808b 0x11602283690cc5 0x41c1d4809104b1 0xc641ad82a48123) (w 0x2dc1e842598f26 0x1a41e282d4816f 0xec41d986e6854b 0xda6261853a85ab)) (q (w 0x170a1e2ca230a6d 0x85c1fec5cb0986 0x124407b834b1276 0x4493826d03be) (w 0x60c0db845704a2 0x5ac0da82970456 0xda429a42178002 0xda627d83fc8697))))) (q (q (q (q (w 0x944375870706e9 0xa5c0c181b708ae 0x5ac10b80fd036a 0x111438c416b8002) (w 0x85e00086cb036a 0xa6414d81090e49 0x1c62084c1830002 0x4254895f08a6)) (q (w 0xf4c1d5440382fa 0x14740a6866487a7 0x10463b685c2880f 0x11041e984070d5a) (w 0x1ae438184a503be 0x9440dd80fd04d6 0x7b441e83750456 0x1bac07b82990536))) (q (q (w 0x7b6000816b0306 0x3da1bac7510269 0x8ac0f6813b07a6 0xf4e00082510d72) (w 0x9b40ef82290821 0x8ac07b83d301fa 0x8a600082510d72 0x9bc07e84bf0755)) (q (w 0x129c36583af0e06 0x407b82290882 0x8a612881ed0276 0x8a42e789710a39) (w 0x43e980f704a2 0x8a60f6815d0276 0xdd600084fb06e9 0xa5c0da826f01fa)))) (q (q (q (w 0x7b409d815d0452 0x100a0dac00101ee 0x42414b81d711e2 0x5ac0da821704de) (w 0xf4237808483db 0xa4c1b188fb0982 0x57c20a81bd075e 0x95c4af8369023e)) (q (w 0x9bc07e817d0306 0x9ac084813b03da 0x3dc0b581b5042e 0x4ec07e83ab0002) (w 0x6d410b810904de 0xf600080f702d6 0x2c0fe4085888e 0x114440f8207035e))) (q (q (w 0x426042803d0002 0xf5c450819f0dc1 0x26020afc03d0212 0x57e084815f040a) (w 0x2561a98095015d 0x2282057c24b041d 0x25405783d7149a 0x9b41358269023e)) (q (w 0xf4375810902be 0x2be01e8206812b 0x2bc428800b035d 0x254253881d103e) (w 0x21601e8001010a 0x170204ac44b03a1 0x42de40af81da 0x11425e80ae8213)))))))) (q (q (q (q (q (q (q (w 0x3dc39280950b96 0x25600080850b9e 0x42404a813b07b9 0x81a04ac0010b32) (w 0x76414b822b0e5a 0x9b41d1806a815f 0x1bac1d480fd0e16 0xf40428703070a)) (q (w 0x25409d8927015e 0xf400080850d72 0x249c270406b82b6 0x1ac00087d310ce) (w 0x1c8c027888680d7 0x4392820d1112 0x13e0358299010a 0x3dc14c813b06e9))) (q (q (w 0xa640ae80fd0002 0x1ae01e804f0da6 0x21628380c702a1 0xe9406384550b95) (w 0x6a43e98001010a 0x4ec0ae806b04de 0xf402786d30532 0x215a01ec00101ee)) (q (w 0x13e3e989e30986 0x6ca035c4c30cf9 0x1ac32f4085821a 0xa6c158881e80d7) (w 0x13c0aa8703027a 0x2560d482030002 0xe441d383f90dfd 0x257c04b8303023e)))) (q (q (q (w 0x1bac40f8445082a 0x1c0c01e826f027a 0x25e101800102aa 0x13e02780950352) (w 0x42e184b90ba1 0x2c21340958406 0x86c09e881f10a2 0x2be15882030002)) (q (w 0x56c09d82cf0695 0x92c4f4829902ba 0xff415880af03f6 0x55410180010e06) (w 0x28c4458360815f 0x106c11180970842 0x1ac10284ad082a 0x80c381824f0002))) (q (q (w 0x1b2c23d837280d7 0xf41e383d70136 0x1ac0fd81fd07d2 0x13c0008703049e) (w 0x80c14b82050536 0x12bc399406b815e 0x2294128834b012a 0x77c10182970456)) (q (w 0x112035c06b015e 0x13c3904095887e 0xff409d82fa809f 0xa6c1a582030002) (w 0x80c14b870304a2 0x156c2618554812f 0x13e02780968137 0x25e4df84c31255))))) (q (q (q (q (w 0x19c28a84c30799 0x75c0ec809680cf 0x3fc38d40978406 0x26c05d83a901fa) (w 0x4ec0ae815b0696 0x80c00083fd0536 0x13c033809700d6 0x8ec3818155027a)) (q (w 0x112027c04f00ea 0x13c3e940678da2 0x24ea035c25f009f 0x13c2a64097809e) (w 0x18dc245862e8137 0x2be02784b28147 0x11207fc04f0239 0x1134022410983de))) (q (q (w 0x47e2258044823b 0xfaa0a8c6c10089 0x10c40224155884a 0x5ae027829082bf) (w 0x1a8a0c1c4250675 0x13c37841a9809e 0x6f62228044836b 0x1120e8c3330089)) (q (w 0x10d402241df866e 0x7be027868283db 0x802081c04f0205 0x7cc02241fb884a) (w 0x7d60fa804483e7 0x1bd20fec04f0519 0x1d1c0224201884a 0x81602782b28407)))) (q (q (q (w 0x112103c4251005 0x1054022420d8e9e 0x86e21287c2842f 0x2362111c5450089) (w 0x10944074229809e 0x92e21283b88477 0x11212bc6fb0089 0x13c170425f919a)) (q (w 0x9ae277804484d3 0x112146c9090089 0x7dc02242919242 0xa4e4af804483ef) (w 0x11214bc78d0089 0x13c18642b18672 0xb3e02782f68567 0x112170c4251235))) (q (q (w 0x10941e442f789fe 0xcce2768044861b 0x11204ec4250139 0x16cc022405380a6) (w 0x6960d28044866f 0x7219cc61f0089 0x13c076401d809e 0x9f6212827c81db)) (q (w 0x11219dc04f1345 0x1bfc022434b86c2 0xd863b2804486a7 0x12fa1b1c04f082d) (w 0x3540224369809e 0xdd6212849081ab 0x1120ffc42503fd 0x1f84022416d82da)))))) (q (q (q (q (q (w 0xe8e2128570870b 0xd1a017c02f0089 0xb40224347884a 0x94e1298044805b) (w 0x112141c04f0505 0x13c04640458686 0xd0e21283ac811b 0xae02784250055)) (q (w 0x822027c33d0bcd 0x14342a04209848e 0xc4c0f7433d8a6a 0xe9e1ba8096874b) (w 0x821d5c39901ad 0xebc0da43ad8352 0xf1e20f874c8773 0xe9a1e4c3ff0bcd))) (q (q (w 0x20242e043cd88ca 0xf76077808287a7 0x141c14c87670fa9 0x5342dc85470a4e) (w 0x170c1f181430292 0x1af42e443e38276 0x1ae404e805287d3 0xfae15285bc813b)) (q (w 0x3da1fec6b1012d 0x4c27943ff87b6 0x2ba201c009001e 0x3c279441186ea) (w 0x4c10e44158012 0x924126800c843b 0x16040a68014882f 0x67c105800c802b)))) (q (q (q (w 0xf8a105c29b0532 0x7a20dc0010822 0xc642e5401f8656 0xdec0d485bd0b86) (w 0x170a210c5c307c6 0x1a220f0c64b03c2 0xd407844258a1a 0xcee05a833a806b)) (q (w 0xd3a213c96f0cc9 0xe642d7434f8486 0x2404327442b927a 0x165c13c866f0cba) (w 0x61c0c088810dd6 0x10b633585e3030a 0x1212218c2470d9d 0x22041f983f71296))) (q (q (w 0x19bc0c281870302 0x19dc316810f11a2 0xfdc1f8826b08be 0x43e337842d0cba) (w 0x118c31f842b0ced 0x1f4c08785c708d2 0x90c04b410f869e 0x24f418c80708487)) (q (w 0x118c33b862d0c9e 0x165c08780010b8e 0x61c0c281810dd6 0x1c632e866f0486) (w 0x1b9a087c5430b01 0x15ec32685dd00ca 0x11741da83bd0c1a 0xea40d483411322))))) (q (q (q (q (w 0x8bc04b406583de 0x14240b485128303 0x1c41fa826e82d3 0x61e02980b2830b) (w 0x1fac13e81990329 0x61c0018001052a 0x48c1cc81590226 0x39407586a100b2)) (q (w 0x56406d800f00ae 0x1c4000800301ae 0x1660c1805280af 0xc06b80e90ed5) (w 0x14b420b40e58002 0x35c0ac80e501f6 0x1c402b80010006 0x15c071876a80af))) (q (q (w 0x15e000800301ae 0x38c05983a700a5 0x15c08981590ed6 0x400180db01ae) (w 0x94404e80b281b7 0x15c089815901c6 0x36c000800301ae 0x400180d70ed6)) (q (w 0x33c2b6817880af 0x35e15d8058813b 0xb0206dc9c10451 0x1c435040e380e2) (w 0x3a6038837081cb 0x32008c0710021 0x1c4003400d80e2 0x3ae0388390800f)))) (q (q (q (w 0xe7207dc0710d29 0x1c403c417980e2 0x60e038829680f3 0x1f20c3c071093d) (w 0x1c4138407d80e2 0x2060388080832b 0x94a0ccc071044d 0x1c40d0422780e2)) (q (w 0x876038821c8343 0xa4a038c0710415 0xa7c058420b875e 0x852114c6050542) (w 0x10141014215876a 0x8a6114859c8407 0x4d208ac3330229 0xa4a085c06f0216))) (q (q (w 0xadc29a424380a6 0x7240e584d284a7 0x2a619a80a884d7 0x1960d4837f00c9) (w 0xdaa049c09303f1 0x7e60da81a9076e 0x1fda138c7930db9 0xdfc02081070036)) (q (w 0x167c09b83a90272 0x4e6114832b08ca 0xc5c085817505a9 0xa5e11481a9036a) (w 0xdd41aa81f30931 0x19840a48614853f 0x18c419b853b0fa6 0xe6424742a1819e))))))) (q (q (q (q (q (q (w 0x1d7c1da8a03036a 0x280c04d42bb86f6 0xcdc15d86890526 0x19f432982a10b52) (w 0xa86318866100a6 0x9040a78297026d 0x172c1bd866d0b12 0x1f4c33086530bfa)) (q (w 0x1a240ae82b4852f 0x198416b850d035a 0x3bc16d808a8577 0x5c17440ef918a) (w 0x4b407e849500a6 0x156c02e80ef0a42 0x63408183130286 0x162415a8689076a))) (q (q (w 0xdec33086530cda 0x1a1c30c80e5072e 0x1462077c13b0732 0x194c15d80ef029a) (w 0xe64343837b0cc2 0x40e27d864281df 0x7f20c6c2db0539 0xfc330429d8456)) (q (w 0x93412489be807f 0x9e419c85e68577 0x42fe8013000a 0xb6e47280968583) (w 0x53c0fa829d0449 0x32433080010bfa 0x194c4ac8630844b 0x198400085fd029e)))) (q (q (q (w 0x1a241608284853b 0x1f4a142c0010bfa 0x1419c85e7053a 0x80c08a429d8026) (w 0x89414e804f070a 0x13e000800b0192 0x7d432980670849 0x198400085fd029e)) (q (w 0x456111837b03be 0xbdc34482850429 0xa7c08a868705b2 0x7d432981df01a6) (w 0x198400085fd029e 0x1d643214115809e 0x17f4027853b022a 0x232c2ad404f8002))) (q (q (w 0x5240a185fd0a76 0x172c3308103029e 0x5640c64103809e 0x53427d411582fe) (w 0xe7c171417f8a32 0x24dc04c84eb01ea 0x424107811f023a 0x4c0bf8115137e)) (q (w 0x271c2ad8159014e 0x172c32986610206 0x255a081c643009e 0x28e427c82950132) (w 0x29c002810302fa 0x19844e3855b02b2 0x190c02785cb0ca6 0x53421d85188133))))) (q (q (q (q (w 0x198404c82bb09f6 0x266321804f0b96 0x40e2e589ad0bf9 0x26429d814909f5) (w 0x172c33086430206 0x18c1924099809e 0x135c0ba84f10216 0x18e11483b105aa)) (q (w 0x6a4031828b0c61 0xbd4329866d0b12 0xdcc00980e5026a 0x2ec29d81df016a) (w 0x172c33086870752 0x1982081c099009e 0x4b2081c103036a 0x280c3af41098786))) (q (q (w 0x4243448653009e 0x3940a6851900ba 0x4c0ef80cb06e6 0x52429d80a70132) (w 0x4ec33081430ab6 0x32c1b941038206 0x40c1bd869b0213 0x422081c09903be)) (q (w 0x40c0f2853b0732 0x13c2e5809903be 0x77c052404f8cc2 0x29611484ce8133) (w 0x139a081c22909a1 0x8a426441098452 0x76114801c822b 0x95208ec22907a1)))) (q (q (q (w 0x8a4141411f8452 0x5d611482d482b3 0xa4a05bc229016d 0x5f628686890772) (w 0x194c17580b10fa5 0x5fe33e86310586 0x156c05a80250cc1 0x23ca012c00b00ae)) (q (w 0x9430c84e302a2 0x54434e804e804b 0x162027c61909c6 0xddc1bc804903a2) (w 0x94027800b02fe 0x14c253876e8093 0x5fc1bc81ed0092 0xada024c26d004a))) (q (q (w 0x42e5853b033a 0x3bc0bf8376809f 0x3f424a8631009e 0x9615080250092) (w 0x126330814f0bf9 0x1d4c149879d0d11 0x19f417580530cc2 0x194c1b983270c62)) (q (w 0x280c0f986ec809f 0x194c33e804f0136 0xc2409a404f8c62 0x42c08a81070122) (w 0xb5c0da831702ea 0x1d4c2c4866d002e 0x13c1bd817d0d0e 0x9402486610ca6)))))) (q (q (q (q (q (w 0xe1414b40178c62 0x19840fc855b092a 0x13c1bd80250092 0x18c200bc0170c62) (w 0x5c3e980490262 0x2c02b4017804a 0x9605783e28017 0x180a027c7930d11)) (q (w 0x15042b0814f0816 0x199c0a6851f0292 0x180c0a7866680af 0x147c0a6866680b3) (w 0xf8c07f853e8123 0x3be22f80968137 0xba2083c1cf0c61 0xa1a039c13500e6))) (q (q (w 0x47405b84dd02e6 0x7bc05c83b50766 0x37c0b581fd03a6 0xf2c08586b3026e) (w 0x73c00e40b78632 0x174a06fc0750173 0x1ca085c5f5021a 0x18e1d4813500c6)) (q (w 0x18a039c11502e9 0x18e18a83170632 0x45606780330735 0x63a098c2c5038d) (w 0x281c0a283c50276 0x281c0a287670292 0x53c000809a829f 0x26c0a483e48137)))) (q (q (q (w 0x4ec14d409b8292 0x1540388122829f 0x1c43bf858080e3 0x75c0ec892b136e) (w 0x228c10d82f282d7 0x8640c582cd04fa 0x199411883830176 0x6bc02241738a6a)) (q (w 0x63c0b5800302e6 0x1160eb81d91256 0x63c1c18461012d 0x7640eb892b008a) (w 0x41f1813b029e 0xee0a2803b0136 0x11646387670311 0x26e067800b02ed))) (q (q (w 0x53e09d88370075 0x165a0b5c9dd0075 0xf8c43e88e7096a 0x4ec15a81d70002) (w 0x5de067878e82e7 0x5dc0bd811300e1 0x1140b982490156 0x5ac0eb814f0276)) (q (w 0x682038c03b1196 0x1c4088801103d6 0x5ac0eb814f0076 0x83c0ff805280e3) (w 0x210409183c3013e 0x3d403f839901ca 0x1fe05580cb03e2 0x14c0fd81ff041d))))) (q (q (q (q (w 0x4b41cc8397065a 0x5ec005805501ea 0x924055817700fe 0x19d404a407f8002) (w 0x1e447e8597076a 0x89c07f88e680f3 0x21f4274841b00f2 0x3400380111256)) (q (w 0x114038807f10f6 0x4ec00083e30076 0x1160b581d7029e 0x1c613281431255) (w 0x2324038813b1079 0xec41d80450076 0xec11f80458276 0x3c009801480f3))) (q (q (w 0xd4003407f8012 0x5201ac0cf0332 0x46401d80cb0016 0x6e414d4095808a) (w 0x4140784035806a 0xb74074409f849a 0x27c008805f043a 0xd404a80150142)) (q (w 0x4ec093812d008e 0x1e402281190076 0xd420d8052806b 0x1c0068014806b) (w 0x94404d87ee802b 0x69a02fc399102a 0x8e07c83770046 0x54011800b0139)))) (q (q (q (w 0xe64128881500be 0x29c03c807f0276 0x11408c803b006a 0x564c881688017) (w 0x118c04b849d027d 0x2c00083e3080e 0xb2432f4023808a 0xf8c005840708c6)) (q (w 0x11401186610002 0x61409086da8047 0x1da02fc36707ae 0x17c28a87d30d22) (w 0x1e401a80230122 0x11409d803b0232 0x11cc04b40778cc2 0x2c2038463029a))) (q (q (w 0x1dc02f800107c6 0x8c048811900f2 0xec01a813b008a 0x5c40b7825e8017) (w 0x1c16582e68047 0x2402e805b01c6 0xcc2fc8082800f 0xcfc005850b0276)) (q (w 0x2c19f40358016 0x3cc05680068077 0x142c019811501f2 0x4ec01a803b019e) (w 0x1e00581410016 0xc1c0dd84a70825 0x1fac20482a702be 0xc3ff830d01ae))))))))) (q (q (q (q (q (q (q (q (w 0xa40138399000a 0x4ec01980830116 0x50400480e500ba 0xcfc003800b0a16) (w 0x112419f40038016 0x39c23040058016 0x1a641758272800f 0x12341668379064e)) (q (w 0x33c254805708e2 0x4ec07d82ed05fe 0xc00480e50602 0x2c19f80050282) (w 0xc4c17886988007 0x2c16182ed08e2 0x107420c87d2800b 0x164238869905d6))) (q (q (w 0x12a400580490016 0xcfc07282ff01f6 0x2c176868f0016 0x11c404287d2804f) (w 0xddc05a868f05da 0x140058403004e 0x9e09d80b2800b 0xa606581df06e5)) (q (w 0x4ec1b980a10245 0x71a019c0a70196 0x14c0198399055e 0xcb4071805900ba) (w 0xce1c980130016 0x4b201ac39702ad 0xd4071803300ba 0xe4c06580130276)))) (q (q (q (w 0x504005850b014e 0x4c402c40338016 0x121c200823a806b 0xf8c0688807048e) (w 0xcc34780350e3a 0x14c10d832d075e 0x2c0a08357057a 0x1a3c13c8471021a)) (q (w 0x14c10d832d00b2 0x2c0a08357057a 0x2c1008096806b 0x92c1c780248077) (w 0x86c19680350076 0x5041ab82bd00a6 0xcc01340258016 0x9e012800b0282))) (q (q (w 0x3407181bb00a1 0x20c04380370072 0x2ac05681c30096 0x43c02a8025004e) (w 0xd5c15e81410a16 0x14001800b0276 0x12c1ee40258066 0x50409d81c3025a)) (q (w 0x3bc0e340278a16 0x9c029800b0732 0xcc0878055000a 0x9428581410006) (w 0x1c005833f0016 0x29c04c40058016 0xc08781510222 0x100c0a0833f000a))))) (q (q (q (q (w 0x14c0e140078016 0x1c02a80050226 0x1e005850b0282 0x16c18e8263021d) (w 0xcfc00280030276 0x96005850b0282 0x504089826f0009 0x86a013c0050016)) (q (w 0x70a003c00705be 0x2b400380e305fa 0x1c7c041819f0102 0x3401b8027009a) (w 0x1409d811301c2 0x100c2858141067e 0x1f2003c0250016 0x4401b81f1033e))) (q (q (w 0x32c05380e1024a 0x4ec003810f0222 0x50419f80050006 0x9400584030a16) (w 0x440f580a8800f 0x29c0ab803701c6 0x39410e81110196 0x1c02a805d021e)) (q (w 0x5042858403004a 0xc005813b067e 0x5ec0114003800a 0x1e49881d4800b) (w 0xc005c03d12d5 0x25a006c6990d62 0xc0068001087a 0xa9428b400d8d2e)))) (q (q (q (w 0x19f418c829902ba 0x17a41cc82510c5e 0x25c000800d087a 0xf406d4011845e) (w 0x8e0088651001a 0xe0434088cb0d91 0x44320800d0046 0x21c432880010b92)) (q (w 0x4432080c7001a 0x4632880010b92 0x2e117800b0d61 0x18bc3e9800d06d9) (w 0x14e400085c90176 0xf4500400d8022 0xbe4049401187b2 0x6d4169801b0082))) (q (q (w 0x192c09983a9026e 0x167c2bd864d0056 0x7c26681748037 0x6d40d483d505a6) (w 0x8e13c83ce803f 0x3432f40258cc2 0x9e1be85f6801b 0x4d2015c69f0c95)) (q (w 0xce16788d30086 0x47c06080c50205 0xbbc00f8139059e 0x5940b181c4806b) (w 0x10a41b48634806f 0xee1ae81a88073 0x1f4a020c20506bd 0x11618c8043811a)))))) (q (q (q (q (q (w 0x17642f585df0bce 0xb8404b404b86ea 0x1463e98959009b 0x195c32980450c95) (w 0x12c02883750c4e 0x3b4238404b86ea 0x12e025800306be 0x12e0258201074d)) (q (w 0x194c028c6e90bcd 0x177a02bc63100ab 0x12c42ec85eb008a 0x16e3748634808b) (w 0x136a02fc6e90089 0x8d404781e3014a 0x1f4c0e7806d0692 0x1acc39880190c5e))) (q (q (w 0x11402d805f0ae6 0x1cc44f840198422 0x13d419881a2808b 0x9741d8806f0206) (w 0x2fc34082eb0a06 0x16442e780450186 0x1be418c86b70962 0xdda022c9f10dba)) (q (w 0x1cc405a837b0f76 0x118c2e482eb0f26 0x1b7435c89f1008a 0x10a00cc0190df2) (w 0x6432b864b06d6 0x12c02b83fd0962 0x10e4f580b88033 0x1162f8810b0255)))) (q (q (q (w 0x12e34780198032 0xbb434c80dd0fa5 0x12c086800306be 0x6600c84710032) (w 0x7ba025c00300d5 0x56202dc315077a 0x16c11984d3023a 0x6a41bd82a480bf)) (q (w 0xda401c868680d7 0x1be18d806a8073 0x56203bc9310171 0x16c1458109070e) (w 0x196c2bf807680f3 0x15ac02185e680ef 0x59c03940438bc2 0xf54195806d05a6))) (q (q (w 0x1b60d481b50d66 0x38a039c3b30211 0x11941fe407d889e 0x2061f5850680ff) (w 0x202041c4930ca5 0x100404b84670776 0x1ad422786b1040e 0xdf2040c0190906)) (q (w 0x7344ae408588ce 0x1fc13d80810456 0x8ac21b40818106 0x840418081090e) (w 0x94a010c019035a 0x6b41d640818056 0x72010c02106f6 0x52c28a4037806e))))) (q (q (q (q (w 0x2642015c6290056 0x6b40f7821f00d6 0xd6c172406b8042 0x7bc032821f1322) (w 0x1ac13d40658352 0x6b4010802b00ca 0x162433680628043 0xae1b584a30c62)) (q (w 0x11e410384010775 0x2240dd874d089e 0x704144806104ee 0x176448e862f0356) (w 0x10341898319039e 0x103c40982b90fa6 0x2bc45e823d1036 0x642b686b10042))) (q (q (w 0x26943e9406380ae 0x18e03186290bbe 0xacc4ac83df003d 0xdac3e984650086) (w 0x7e13d84650686 0x18c13d8465004e 0xc6402a40278d62 0xae441081c080ab)) (q (w 0xe8c31782c70356 0x1740ed891d03ce 0x3ac2c3854f078e 0x15430385d9020e) (w 0x103c206831306d6 0xe6423e847706f6 0x1f4c4d480190fa6 0x108a010c0270042)))) (q (q (q (w 0x2041b5802b0e5e 0xe6401084210792 0x86013837b0032 0xae232806d06d5) (w 0xac02ac0770cc1 0x3041a187d30086 0x9ec232801b018a 0x1ac4013837b0042)) (q (w 0x1f4c3ec80568043 0x6401084870456 0xca41d887cc804f 0xa2413a84d30212) (w 0x14bc3ec82370466 0x18ac2ec8573025e 0xc6418f8321039e 0x26a4358836b00ae))) (q (q (w 0x6401383990fa6 0x7c1238534804f 0x1f4c1b280bd090e 0xac4d3405784f6) (w 0x314060805706f6 0xd0c3e9804306ca 0xae13d84650d62 0x7c22081e10bbd)) (q (w 0x7e015827b08fe 0xdec21080c70035 0x9ec232802b003e 0x6e00c8021004e) (w 0x179c29480b70f25 0x206c4ac80750bc2 0x193406f8652803f 0x1ca00fc01f0af6))))))) (q (q (q (q (q (q (w 0x8dc11981ef09a6 0x1f640d8838d0712 0x15cc297891d0782 0x7c313862b0c62) (w 0x1c40d823d104e 0x1a94003401f8fa6 0xca003c01f0fa6 0x59c313812f006a)) (q (w 0x6a41ad835908da 0xd9406080c50686 0x1f4c02a827b08ca 0x172a003c6b1000e) (w 0x16da00fc6b1010a 0x1d404b846707d2 0x8405785bc8043 0x1ac400f87d3039e))) (q (q (w 0x1e00c801b000e 0x18da00dc31900a1 0x7e31885d90046 0x199a00dc36b0036) (w 0x17b2010c5df004a 0x194a012c5dd07f6 0x8c32c40278dd2 0x7c01280270dd2)) (q (w 0x1c00dc0210036 0x7e18585d8800f 0x9ec010c20b0565 0x8e1b5801f0486) (w 0x189c04b803b06d9 0x10c121827b0042 0x1ac43e989a90046 0x1e00c80070036)))) (q (q (q (w 0x247200dc3950335 0x8609e84a9083e 0x15b2011c259026d 0x2400986f30756) (w 0x16f437485b6804b 0x14341b540278b82 0xdb43e9402b8352 0x7ba01aca3f0067)) (q (w 0x17b42ee83b5003e 0x7e2ef80530526 0x54128815d146d 0x192c03d887d00de) (w 0x1b941b983270346 0x2d4358800106c2 0xe6419e807a802b 0xf9c31b403b86f6))) (q (q (w 0x5419386270c52 0x2ec006803b06e6 0xa4c00f8035016a 0x9ea00ac00100a6) (w 0x563588015040a 0x1a04175843304b9 0x1b744eb8a030632 0x54000838308c6)) (q (w 0x540058096802b 0x562088001004e 0x5600a8001004d 0x20d200fc0030081) (w 0xf341af402788d2 0x11a41fe40358006 0xf8c01dc00306be 0x16f200ac001002a))))) (q (q (q (q (w 0x13a020c5c10556 0x87c21383810056 0x82c0f740398072 0x95c1c5834a8087) (w 0x146001835e809f 0x156206807d0905 0x6202bc6b1015d 0x1542434019802a)) (q (w 0xdec168405582f2 0x84409e804e80bb 0x254c149404f80ae 0x10e154804280c7) (w 0x10c032c015000d 0x10e02b8019002a 0x8ac02181dd0bed 0x15c00a83f90522))) (q (q (w 0x7c3e98019009e 0x42c3b0401f8d62 0x180c2fd85f10bea 0x19400a85f7003e) (w 0x1fc028401f8076 0x10e44182928077 0x6a027c2470305 0x54022401b881a)) (q (w 0xec003c015000e 0x1a3c4a384708077 0x16434c87d305da 0x1240a0803b009e) (w 0x6400f83e3067e 0x100a00cc007002a 0x1e00c8007002a 0x1a00ac0430695)))) (q (q (q (w 0x44c003401984b6 0xee0888006803f 0x1a021c26f000d 0x1c4c003404583e6) (w 0x13e2c980068093 0x1a02bc28d000d 0x61c003405983ee 0x1ae22c800680cb)) (q (w 0x1a036c1a5000d 0x1404003406f8672 0x1de0ca800680e7 0x1a00cc0190201) (w 0x64c003407b81aa 0x1fe0b6800680fb 0x1a040c385000d 0xb4003402f805e))) (q (q (w 0xf601e8006805b 0x1a041c2b5000d 0x5c00340859292 0x1a44f98622800f) (w 0x5e051824507b6 0x172c2e883110b81 0x1b7c00c887680d3 0x20f448e401981ee)) (q (w 0x57404140878472 0xb0c41680b08107 0x16e401e87d306ee 0x159c09b80b9016a) (w 0x172c2de87d30b8a 0x9fc20884210b92 0x1f4a044c7d30822 0x63c043408b8172)))))) (q (q (q (q (q (w 0x2242088068810f 0x11b405a805c8113 0x17618c836d0f26 0x73c03a833b06d9) (w 0x20cc1358078811f 0x17ca00ec687003a 0x17c435f85f70046 0x17c42fb805d0bfa)) (q (w 0x129a02ec0010047 0xdbc1038347068a 0x24e04787d280f3 0x22e2b9862b0115) (w 0x5841db83a50ed1 0x11c03580790a9e 0x4409857500ca 0x82023c6270c52))) (q (q (w 0xdec07581b5075e 0x6443148209008e 0x1ca010c08902aa 0x84069804f1392) (w 0x24c045806110ce 0x863e9808900ba 0x23c31282690c5d 0x1f4c044805d0042)) (q (w 0x11e047804c8043 0x22402e802106ea 0x6dc02140218fa6 0x4d419680fd0952) (w 0x6c32989cd0ab6 0x4f44df867d0c62 0x138a00dc1550322 0xab4123804900ca)))) (q (q (q (w 0x6c095803f01fa 0x9040aa80890322 0x8433086310fa6 0x6e1ba802105b6) (w 0x430183ed0bed 0x1fec4674021811e 0x8ac015821f06f6 0x17c431b83750fb2)) (q (w 0x18bc31487d30002 0x6c3e980890042 0x402380228043 0x1f4c044802106ea) (w 0x10c4200807c8043 0xdec29d8377048e 0x19843368159023a 0x8c068853a8047))) (q (q (w 0x16c3368159023a 0x19b40fe82810cc2 0x72c34486310b12 0x8e3e980010bfa) (w 0x1f41d0805f0a75 0x7240e580230456 0x18c42c4866d0fa6 0x198400085fd0d12)) (q (w 0x17f433687d3006e 0x9a432140238002 0x8c00e402b8cfa 0x1a242fe86610056) (w 0x19b42c482410c62 0x224000801b0042 0x1c200dc0350fa6 0x7609d8119107a))))) (q (q (q (q (w 0x5140eb832f1255 0x63c00e88cb0536 0x4ec11c801d8276 0x4643b581448043) (w 0x7600e8021049e 0x46a010c3bf1209 0xd442f840238592 0x202015c52b0b72)) (q (w 0x1d400d813501fa 0xd600d807b0fa6 0xae19f802b0fa5 0x18c201bc01b0485) (w 0xcc29785bd045a 0xcfc3e98181124e 0x22f40cb403f8056 0xdc21786f90b9e))) (q (q (w 0x88400d80070fa6 0x11e00d87d3000e 0x126234827f026d 0xfc02380f7124e) (w 0xfe015833f0fa6 0xf4a023c0a3012d 0x10bc2e485c3117a 0x1f4c03a801b000e)) (q (w 0x8b4003404d8302 0xac19f801b0fa6 0xcfc02685bd0a5e 0x28c1be404d8056) (w 0x249c02487d306da 0x1f4c01f804d01ee 0xd2015c02b067e 0x20201fc02b0006)))) (q (q (q (w 0x2f40d940498036 0x1ec3e9852b0be6 0xfc02480fd0036 0x4ac03d403f8056) (w 0x374299404d8036 0x13402881470a72 0x3f400d807b0fa6 0xae01f802b0092)) (q (w 0x170a01fca510a65 0x16f429385cf022e 0x1d417d853e8093 0x404b86dd08c6) (w 0x1c01b80490016 0xf400d80010fa6 0x3fc02040378056 0x2ec019404188ea))) (q (q (w 0x56c1f0854e8067 0x189c191850f010e 0xdc01586290c6e 0x14d2019c0330c62) (w 0x150429d803f807e 0x1a401b80330a5e 0xce01580370002 0x1c1a8803f0a81)) (q (w 0x1d41ff87d30036 0xac01b80010fa6 0xfc36e8046807f 0xcc01b802b0002) (w 0xac01b800100d2 0xa3c0a480108067 0x144234803d012e 0xcc000800307c6)))))))) (q (q (q (q (q (w 0x37c31b40118056 0x42015c6790b2a 0x1fa014c01b0052 0x4400d80c9019a) (w 0x73c10986288067 0x3da01bc661012e 0xd141f7806712ee 0x8ac20680e3041a)) (q (w 0xc0c0bc805506a6 0x440de8293042e 0xed4182403f8036 0x11e2fb85f50c06) (w 0x84c2a780210c5d 0x1c0e7802b061e 0x864b587d30036 0x8400cc01906f9))) (q (q (w 0x132a010c03f12d6 0x1c5c010866701b2 0x143a010c03f008e 0x189c2ba832303d2) (w 0xac04b821300d6 0x1c2248053039e 0x6c00883990052 0x25ac00c896b0fa6)) (q (w 0x11c0108037007e 0x663e9803f12d6 0x172c00d80630b79 0x8413385d08043) (w 0x642e185c10b96 0x1b72010c1530033 0x9841be8a03085e 0x863e980190042)))) (q (q (q (w 0x172c3fc88bd0119 0x842dc85c30b9e 0x6601a87d30032 0xf8c2348097069a) (w 0xc2010c01900a2 0x25b4019802f005a 0x214036806f0562 0x11428580030022)) (q (w 0x640a0802100ae 0x5e41a940198036 0x5410b83f90606 0x6f402c82430526) (w 0x10200ac01b0022 0x400a80070016 0xf400d80110106 0x5c04b400b8032))) (q (q (w 0x435c80f70016 0xd8c04840158032 0x63c41e8076802f 0x640ae88cb0472) (w 0x20ec03b40218022 0x640ae88c9107a 0x1c2c15f40298022 0x154c094402b8c52)) (q (w 0x64008815d0086 0x25c1bd8270805b 0x7c01d80050892 0x440038053005a) (w 0x6c4b580190002 0x1401c80f6800b 0x64000800b0042 0xe0c0df40058052))))) (q (q (q (w 0x640058021000a 0x25ac01080010096 0xaa002c0190016 0x7e465871703de) (w 0x279436e8a5113ad 0x5400380230706 0x3400580010036 0x143e988670032)) (q (w 0x6b40088019003e 0x1e3e9800b000a 0x1ae40068005002d 0x1c00e80010006) (w 0xb5a001c00b0032 0x24001400586f6 0x260078002800f 0xa005c0130005))) (q (q (w 0x14310400d8546 0x14430580250ada 0xc18c8211004e 0x105404785ee800b) (w 0x184400285bb0002 0xc00684e30c0e 0x1f4c00380090016 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h112 h115 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574888 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1287,(R u115 Z2630 115),Z4077⟩,⟨Z400,Z1513,(R (R Z3119 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨(R u15 Z622 15),(R u98 Z1944 98),Z3896,(R u15 Z622 15)⟩,⟨(R u82 Z909 82),Z2229,(R Z4000 u112 112),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1381,(R (R Z2801 u117 117) u120 120),Z4100⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R Z3200 u190 190),(R u65 Z450 65)⟩,⟨Z704,Z2028,Z3918,Z704⟩,⟨(R u82 Z1008 82),(R Z2271 u112 112),(R (R Z4022 u87 87) u103 103),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1426,Z2965,(R Z4119 u117 117)⟩,⟨(R u15 Z525 15),(R u98 (R Z1745 u66 66) 98),(R u63 Z3271 63),(R u15 Z525 15)⟩,⟨(R u15 Z780 15),(R u34 Z2128 34),Z3939,(R u15 Z780 15)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2374,(R Z4040 u109 109),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u157 157),(R u63 Z3024 63),(R (R Z4137 u112 112) u120 120)⟩,⟨Z593,(R u98 Z1839 98),Z3632,Z593⟩,⟨(R (R Z826 u79 79) u112 112),Z2186,Z3960,(R (R Z826 u79 79) u112 112)⟩,⟨Z1248,(R Z2456 u176 176),Z4057,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1323 82),(R (R u115 Z2644 115) u123 123),Z4081⟩,⟨Z404,Z1606,(R u63 Z3125 63),(R Z4164 u120 120)⟩,⟨(R u15 Z632 15),Z1962,Z3902,(R u15 Z632 15)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2236,(R Z4009 u120 120),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z2926,(R (R Z4105 u103 103) u112 112)⟩,⟨Z489,(R u98 (R u65 Z1694 65) 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z489⟩,⟨(R Z721 u94 94),Z2070,Z3924,(R Z721 u94 94)⟩,⟨Z1023,(R Z2299 u173 173),(R Z4026 u87 87),Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1432,Z2997,Z4123⟩,⟨Z541,(R u115 Z1780 115),Z3317,Z541⟩,⟨(R u15 Z784 15),(R u98 Z2152 98),Z3945,(R u15 Z784 15)⟩,⟨Z1184,(R (R Z2378 u109 109) u112 112),(R Z4045 u117 117),Z1184⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1494 u94 94) u95 95),(R u63 Z3037 63),(R Z4143 u117 117)⟩,⟨Z599,Z1854,Z3642,Z599⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2196 u171 171),Z3984,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1265,Z2488,Z4062,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2693,(R Z4086 u112 112)⟩,⟨(R u1 Z421 1),(R (R Z1631 u31 31) u160 160),(R u63 Z3135 63),(R u1 Z421 1)⟩,⟨Z650,(R (R Z1984 u55 55) u167 167),Z3907,Z650⟩,⟨(R u115 Z952 115),Z2252,Z4013,(R u115 Z952 115)⟩⟩,⟨⟨Z139,Z1404,Z2946,(R (R Z4110 u103 103) u120 120)⟩,⟨(R Z509 u66 66),(R u98 Z1731 98),(R u63 Z3237 63),(R Z509 u66 66)⟩,⟨(R u15 Z735 15),Z2088,Z3929,(R u15 Z735 15)⟩,⟨Z1076,Z2330,(R Z4031 u87 87),Z1076⟩⟩,⟨⟨(R u65 Z238 65),Z1439,Z3004,(R (R Z4128 u109 109) u117 117)⟩,⟨Z548,Z1799,Z3327,Z548⟩,⟨Z790,(R u98 Z2160 98),Z3950,Z790⟩,⟨Z1192,(R u63 Z2390 63),Z4049,Z1192⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),Z3087,Z4147⟩,⟨Z612,Z1875,Z3691,Z612⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2218 u111 111),Z3992,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1273,(R u98 (R u82 Z2577 82) 98),(R Z4067 u103 103),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1366 u31 31) u155 155),(R (R Z2724 u55 55) u181 181),(R Z4096 u120 120)⟩,⟨(R u65 Z443 65),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 Z3139 63),(R u65 Z443 65)⟩,⟨(R (R Z668 u79 79) u109 109),Z2019,(R Z3914 u120 120),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z997 82),Z2259,(R Z4017 u87 87),(R u82 Z997 82)⟩⟩,⟨⟨Z185,Z1413,(R (R Z2959 u123 123) u125 125),(R Z4114 u109 109)⟩,⟨(R u15 Z517 15),(R u98 Z1737 98),(R u63 Z3267 63),(R u15 Z517 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R Z2112 u109 109),(R Z3935 u117 117),(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨(R u82 Z1114 82),Z2339,Z4035,(R u82 Z1114 82)⟩⟩,⟨⟨Z282,Z1446,Z3015,(R Z4132 u109 109)⟩,⟨(R Z560 u79 79),(R u98 Z1827 98),Z3496,(R Z560 u79 79)⟩,⟨Z815,Z2174,(R Z3956 u117 117),Z815⟩,⟨Z1225,(R u63 (R u15 Z2398 15) 63),(R Z4053 u103 103),Z1225⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1504,Z3112,Z4151⟩,⟨Z616,(R u34 Z1916 34),Z3854,Z616⟩,⟨(R u82 Z902 82),(R (R Z2222 u111 111) u123 123),Z3996,(R u82 Z902 82)⟩,⟨Z1282,(R u119 (R u115 Z2621 115) 119),Z4072,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),(R u119 (R u115 Z2632 115) 119),Z4078⟩,⟨Z401,Z1515,(R (R Z3120 u123 123) u128 128),(R Z4161 u117 117)⟩,⟨Z628,(R u98 Z1948 98),Z3899,Z628⟩,⟨(R u82 Z910 82),Z2230,Z4004,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1389 u95 95) u123 123),(R (R Z2802 u117 117) u120 120),Z4102⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R Z3201 u190 190),(R u65 Z452 65)⟩,⟨(R Z718 u94 94),Z2031,Z3921,(R Z718 u94 94)⟩,⟨(R u82 Z1009 82),(R Z2275 u112 112),(R Z4023 u87 87),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1427,Z2966,(R Z4120 u120 120)⟩,⟨(R u15 Z529 15),Z1746,(R u63 Z3272 63),(R u15 Z529 15)⟩,⟨(R u15 Z781 15),(R u98 Z2145 98),Z3942,(R u15 Z781 15)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2375,(R Z4041 u112 112),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1471 u31 31) u157 157),(R u63 Z3025 63),(R Z4138 u112 112)⟩,⟨Z594,(R u98 Z1840 98),Z3633,Z594⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2191 u171 171),(R Z3981 u87 87),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1259,(R Z2458 u176 176),Z4058,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),Z2664,Z4082⟩,⟨Z405,(R (R Z1628 u31 31) u160 160),(R u63 Z3126 63),Z4165⟩,⟨(R u15 Z633 15),(R (R Z1979 u55 55) u167 167),Z3903,(R u15 Z633 15)⟩,⟨Z917,Z2240,(R Z4010 u120 120),Z917⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R Z2933 u185 185),(R Z4106 u103 103)⟩,⟨Z497,(R u98 (R u65 Z1695 65) 98),(R (R Z3229 u94 94) u128 128),Z497⟩,⟨(R Z722 u94 94),Z2076,Z3925,(R Z722 u94 94)⟩,⟨Z1038,(R Z2300 u173 173),(R Z4027 u87 87),Z1038⟩⟩,⟨⟨(R u65 Z231 65),Z1433,Z2998,(R (R Z4124 u109 109) u112 112)⟩,⟨Z542,Z1781,Z3318,Z542⟩,⟨(R u15 Z785 15),(R u98 Z2154 98),Z3946,(R u15 Z785 15)⟩,⟨Z1187,(R (R Z2379 u109 109) u112 112),(R Z4046 u120 120),Z1187⟩⟩,⟨⟨Z310,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3071,(R Z4144 u117 117)⟩,⟨Z601,Z1866,Z3644,Z601⟩,⟨(R u82 (R u65 Z859 65) 82),Z2200,Z3985,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1267,(R Z2539 u117 117),Z4063,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1350,(R Z2699 u120 120),Z4090⟩,⟨(R u1 Z424 1),Z1649,(R u63 Z3136 63),(R u1 Z424 1)⟩,⟨Z652,Z2011,(R Z3908 u109 109),Z652⟩,⟨(R u115 Z963 115),Z2253,Z4014,(R u115 Z963 115)⟩⟩,⟨⟨Z172,Z1406,Z2947,(R Z4111 u103 103)⟩,⟨(R Z510 u66 66),(R u98 Z1732 98),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),(R Z510 u66 66)⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z2093,(R Z3930 u109 109),(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R u18 Z1081 18),Z2331,(R Z4032 u87 87),(R u18 Z1081 18)⟩⟩,⟨⟨Z244,Z1440,Z3007,(R (R Z4129 u109 109) u120 120)⟩,⟨Z554,(R u34 Z1800 34),Z3328,Z554⟩,⟨Z793,(R u98 Z2161 98),(R Z3951 u109 109),Z793⟩,⟨Z1197,(R u63 (R u15 Z2392 15) 63),Z4050,Z1197⟩⟩,⟨⟨(R u15 Z318 15),Z1501,(R Z3092 u188 188),Z4148⟩,⟨Z613,(R (R (R Z1904 u103 103) u109 109) u117 117),Z3697,Z613⟩,⟨(R u18 Z887 18),(R (R Z2219 u111 111) u123 123),(R Z3993 u103 103),(R u18 Z887 18)⟩,⟨Z1274,(R u98 (R u82 Z2583 82) 98),Z4068,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1369,Z2753,Z4097⟩,⟨(R u65 Z446 65),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 Z3140 63),(R u65 Z446 65)⟩,⟨(R (R Z670 u79 79) u109 109),Z2020,Z3915,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z998 82),Z2265,(R Z4019 u87 87),(R u82 Z998 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1421,(R (R Z2960 u123 123) u125 125),(R Z4115 u112 112)⟩,⟨(R u15 Z518 15),(R u98 Z1739 98),(R u63 Z3268 63),(R u15 Z518 15)⟩,⟨Z777,(R Z2115 u109 109),(R Z3936 u120 120),Z777⟩,⟨(R u82 Z1115 82),Z2341,Z4037,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,Z1447,Z3016,(R Z4133 u112 112)⟩,⟨(R Z564 u79 79),(R u98 Z1828 98),Z3560,(R Z564 u79 79)⟩,⟨Z817,Z2179,(R Z3957 u120 120),Z817⟩,⟨(R (R Z1230 u87 87) u120 120),(R u63 (R u15 Z2401 15) 63),Z4054,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z353,Z1507,Z3113,Z4152⟩,⟨Z617,(R u98 Z1936 98),Z3866,Z617⟩,⟨(R u82 Z903 82),Z2223,(R Z3997 u109 109),(R u82 Z903 82)⟩,⟨Z1283,(R u115 Z2623 115),(R Z4074 u117 117),Z1283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1316 82),(R u119 (R u115 Z2633 115) 119),(R Z4079 u103 103)⟩,⟨Z402,Z1516,(R Z3121 u123 123),(R Z4162 u120 120)⟩,⟨(R u15 Z630 15),(R u98 Z1949 98),(R Z3900 u87 87),(R u15 Z630 15)⟩,⟨(R u82 Z912 82),Z2233,(R Z4007 u117 117),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),Z2912,(R Z4103 u103 103)⟩,⟨Z455,(R u98 (R u65 Z1689 65) 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z455⟩,⟨Z719,Z2034,(R Z3922 u87 87),Z719⟩,⟨(R u82 Z1011 82),Z2283,(R (R Z4024 u87 87) u109 109),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1429,Z2992,Z4121⟩,⟨(R u15 Z530 15),(R Z1769 u51 51),(R u63 Z3273 63),(R u15 Z530 15)⟩,⟨(R u15 Z782 15),(R u98 Z2148 98),(R Z3943 u87 87),(R u15 Z782 15)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2376 u109 109) u112 112),Z4042,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1473 u31 31) u157 157),(R u63 Z3030 63),(R Z4139 u112 112)⟩,⟨Z595,(R u98 Z1841 98),Z3635,Z595⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2193 u171 171),(R Z3982 u87 87),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1262,(R Z2459 u176 176),(R Z4060 u117 117),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),(R u115 Z2681 115),(R Z4083 u109 109)⟩,⟨(R u1 Z417 1),(R (R Z1629 u31 31) u160 160),(R u63 Z3127 63),Z4166⟩,⟨(R u15 Z634 15),(R (R Z1982 u55 55) u167 167),Z3905,(R u15 Z634 15)⟩,⟨Z922,Z2241,Z4011,Z922⟩⟩,⟨⟨(R u65 Z129 65),Z1400,(R Z2935 u185 185),(R Z4107 u103 103)⟩,⟨Z498,(R u34 (R Z1729 u2 2) 34),(R u63 Z3232 63),Z498⟩,⟨(R Z723 u94 94),Z2080,Z3927,(R Z723 u94 94)⟩,⟨Z1057,(R Z2302 u173 173),(R (R Z4029 u87 87) u117 117),Z1057⟩⟩,⟨⟨(R u65 Z232 65),Z1437,Z3001,(R Z4125 u109 109)⟩,⟨Z546,(R u115 Z1792 115),Z3321,Z546⟩,⟨(R u15 Z786 15),(R u98 Z2157 98),Z3948,(R u15 Z786 15)⟩,⟨Z1190,(R u63 Z2385 63),Z4047,Z1190⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3074,(R Z4145 u120 120)⟩,⟨Z604,Z1867,Z3651,Z604⟩,⟨(R u82 (R u65 Z862 65) 82),Z2205,Z3986,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1268,(R u34 (R u18 Z2551 18) 34),Z4064,Z1268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1356,(R (R Z2721 u55 55) u181 181),(R Z4093 u117 117)⟩,⟨(R u65 Z437 65),(R (R Z1653 u94 94) u95 95),(R u63 Z3137 63),(R u65 Z437 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2013,(R Z3909 u112 112),(R (R Z666 u79 79) u109 109)⟩,⟨(R Z964 u87 87),Z2257,Z4015,(R Z964 u87 87)⟩⟩,⟨⟨Z175,Z1407,Z2948,(R Z4112 u103 103)⟩,⟨Z512,(R u98 Z1735 98),(R u63 Z3265 63),Z512⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z2094,(R Z3931 u112 112),(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨(R u82 Z1103 82),Z2332,(R Z4033 u87 87),(R u82 Z1103 82)⟩⟩,⟨⟨Z275,Z1441,Z3012,(R Z4130 u109 109)⟩,⟨Z558,(R u34 Z1801 34),Z3445,Z558⟩,⟨Z796,(R u98 Z2163 98),(R Z3952 u112 112),Z796⟩,⟨Z1202,(R u63 Z2394 63),Z4051,Z1202⟩⟩,⟨⟨(R u15 Z320 15),Z1502,(R Z3094 u188 188),Z4149⟩,⟨Z614,Z1905,Z3706,Z614⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2220 u123 123),(R Z3994 u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1277,(R u98 (R u82 Z2586 82) 98),(R Z4069 u109 109),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1370,Z2755,Z4098⟩,⟨(R u65 Z447 65),(R (R Z1657 u95 95) u128 128),Z3177,(R u65 Z447 65)⟩,⟨Z671,Z2021,Z3916,Z671⟩,⟨(R u82 Z1000 82),Z2269,(R Z4020 u87 87),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1424,(R (R Z2961 u123 123) u125 125),Z4116⟩,⟨(R u15 Z519 15),(R u98 Z1740 98),(R u63 Z3269 63),(R u15 Z519 15)⟩,⟨(R u15 Z778 15),(R u34 Z2119 34),Z3937,(R u15 Z778 15)⟩,⟨(R u82 Z1121 82),Z2343,(R Z4038 u103 103),(R u82 Z1121 82)⟩⟩,⟨⟨Z288,Z1455,Z3017,(R Z4134 u112 112)⟩,⟨Z565,(R u98 Z1829 98),Z3604,Z565⟩,⟨Z820,Z2180,Z3958,Z820⟩,⟨(R (R Z1231 u87 87) u120 120),(R u63 (R u15 Z2402 15) 63),(R Z4055 u109 109),(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨Z382,Z1509,Z3117,(R (R Z4158 u117 117) u120 120)⟩,⟨Z618,(R u98 Z1942 98),Z3868,Z618⟩,⟨(R u82 Z906 82),Z2224,(R Z3998 u109 109),(R u82 Z906 82)⟩,⟨Z1285,(R u119 (R u115 Z2626 115) 119),(R Z4075 u120 120),Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1322 82),(R u119 (R u115 Z2639 115) 119),(R Z4080 u103 103)⟩,⟨Z403,Z1525,(R (R Z3122 u123 123) u128 128),(R Z4163 u120 120)⟩,⟨(R u15 Z631 15),Z1955,Z3901,(R u15 Z631 15)⟩,⟨(R u82 Z914 82),Z2235,(R Z4008 u117 117),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),Z2914,(R (R Z4104 u103 103) u109 109)⟩,⟨Z486,(R u98 (R u65 Z1692 65) 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z486⟩,⟨(R Z720 u94 94),Z2064,Z3923,(R Z720 u94 94)⟩,⟨(R u82 Z1012 82),(R Z2297 u173 173),(R (R Z4025 u87 87) u112 112),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1430,Z2995,Z4122⟩,⟨(R u15 Z531 15),(R Z1770 u51 51),(R u63 Z3274 63),(R u15 Z531 15)⟩,⟨(R u15 Z783 15),(R u98 Z2151 98),Z3944,(R u15 Z783 15)⟩,⟨Z1182,(R (R Z2377 u109 109) u112 112),Z4043,Z1182⟩⟩,⟨⟨(R u15 Z308 15),Z1490,(R u63 Z3031 63),(R Z4140 u112 112)⟩,⟨Z598,Z1850,Z3641,Z598⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2195 u171 171),Z3983,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1264,(R Z2460 u176 176),(R Z4061 u120 120),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1337 u94 94),(R u115 Z2682 115),(R Z4084 u109 109)⟩,⟨(R u1 Z420 1),(R (R Z1630 u31 31) u160 160),(R u63 Z3128 63),Z4167⟩,⟨Z643,(R (R Z1983 u55 55) u167 167),(R Z3906 u103 103),Z643⟩,⟨Z934,Z2242,Z4012,Z934⟩⟩,⟨⟨(R u65 Z130 65),Z1401,(R Z2938 u185 185),(R (R Z4109 u103 103) u117 117)⟩,⟨(R Z507 u66 66),(R u98 Z1730 98),(R u63 Z3233 63),(R Z507 u66 66)⟩,⟨(R u15 Z726 15),Z2083,(R Z3928 u103 103),(R u15 Z726 15)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2329,(R (R Z4030 u87 87) u120 120),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1438,Z3003,(R Z4126 u109 109)⟩,⟨Z547,(R Z1794 u103 103),Z3325,Z547⟩,⟨(R u15 Z787 15),(R u98 Z2158 98),(R Z3949 u103 103),(R u15 Z787 15)⟩,⟨Z1191,(R u63 Z2388 63),Z4048,Z1191⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3081,(R Z4146 u120 120)⟩,⟨Z606,Z1872,Z3670,Z606⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2217 u111 111) u123 123),Z3988,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1271,(R u34 (R u18 Z2561 18) 34),Z4066,Z1271⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u31 31) u155 155),(R (R Z2722 u55 55) u181 181),(R Z4094 u117 117)⟩,⟨(R u65 Z440 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 Z3138 63),(R u65 Z440 65)⟩,⟨(R (R Z667 u79 79) u109 109),Z2016,(R Z3913 u117 117),(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z972 18),Z2258,Z4016,(R u18 Z972 18)⟩⟩,⟨⟨Z184,Z1411,Z2958,(R Z4113 u103 103)⟩,⟨(R u15 Z513 15),(R u98 Z1736 98),(R u63 Z3266 63),(R u15 Z513 15)⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),Z2106,Z3933,(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨(R u82 Z1109 82),Z2333,Z4034,(R u82 Z1109 82)⟩⟩,⟨⟨Z281,Z1444,Z3013,(R Z4131 u109 109)⟩,⟨(R Z559 u79 79),(R u34 Z1810 34),Z3488,(R Z559 u79 79)⟩,⟨Z814,Z2170,Z3954,Z814⟩,⟨Z1222,(R u63 Z2396 63),Z4052,Z1222⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1503,Z3111,Z4150⟩,⟨Z615,(R u34 Z1906 34),Z3756,Z615⟩,⟨(R u82 Z901 82),(R (R Z2221 u111 111) u123 123),Z3995,(R u82 Z901 82)⟩,⟨Z1280,(R u98 (R u82 Z2587 82) 98),(R Z4070 u112 112),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1375,Z2799,Z4099⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R Z3198 u190 190),(R u65 Z449 65)⟩,⟨Z701,Z2025,Z3917,Z701⟩,⟨(R u82 Z1007 82),(R Z2270 u112 112),(R Z4021 u87 87),(R u82 Z1007 82)⟩⟩,⟨⟨Z194,Z1425,(R (R Z2964 u123 123) u125 125),Z4117⟩,⟨(R u15 Z524 15),(R u98 Z1742 98),(R u63 Z3270 63),(R u15 Z524 15)⟩,⟨(R u15 Z779 15),(R u34 Z2122 34),Z3938,(R u15 Z779 15)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2345,Z4039,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z293,(R (R Z1469 u31 31) u157 157),(R u63 Z3019 63),(R (R Z4136 u112 112) u117 117)⟩,⟨Z575,(R u98 Z1836 98),Z3613,Z575⟩,⟨(R (R Z825 u79 79) u112 112),Z2185,Z3959,(R (R Z825 u79 79) u112 112)⟩,⟨Z1235,Z2446,(R Z4056 u112 112),Z1235⟩⟩,⟨⟨Z391,Z1510,(R (R Z3118 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨(R u15 Z621 15),(R u98 Z1943 98),Z3895,(R u15 Z621 15)⟩,⟨(R u82 Z907 82),Z2228,(R Z3999 u112 112),(R u82 Z907 82)⟩,⟨Z1286,(R u119 (R u115 Z2627 115) 119),Z4076,Z1286⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
