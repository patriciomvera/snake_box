import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2457765 : Store4 := (node (node (node (node (node (lf 155655) (lf 846779546229620890) (lf 14832836817) (lf 3359055)) (node (lf 1253511) (lf 127007486173319) (lf 13355938164705535279146) (lf 3391869)) (node (lf 811043) (lf 113813078204559) (lf 133605831098546) (lf 12214255651)) (node (lf 92484965266054652776169490) (lf 118761685926086) (lf 210014103650366) (lf 15435874371))) (node (node (lf 11208351879) (lf 103916399599773) (lf 1859683) (lf 3440987)) (node (lf 101715631349897) (lf 14564335817) (lf 1941613) (lf 1425552)) (node (lf 1368103) (lf 1728595) (lf 139104664576181) (lf 15704809578)) (node (lf 3557187605) (lf 119311441666201) (lf 3383707) (lf 15369683030))) (node (node (lf 9731956871) (lf 499745) (lf 1941733) (lf 3539303)) (node (lf 120409073868947) (lf 119860593524939) (lf 7449927759) (lf 10939990040)) (node (lf 12416524425) (lf 120410953375891) (lf 136905641238745) (lf 15704899690)) (node (lf 1396149973103861798) (lf 121510733439179) (lf 3326251) (lf 15705350250))) (node (node (lf 3422724115) (lf 1630279) (lf 1071984270166769830) (lf 3391859)) (node (lf 10738679950) (lf 14832738445) (lf 1990771) (lf 11678220316)) (node (lf 15906349229) (lf 14295916693) (lf 1711436585126035516) (lf 12482797626)) (node (lf 8120639513) (lf 14832853197) (lf 3375425) (lf 138555109113976)))) (node (node (node (lf 548883) (lf 102816283967642) (lf 14832771233) (lf 3490127)) (node (lf 14429659271) (lf 1035945575462789254) (lf 131407546245291) (lf 3539325)) (node (lf 1859747) (lf 1071971074416623758) (lf 66528306159669) (lf 1335363)) (node (lf 102816485367955) (lf 66526426882121) (lf 2105597) (lf 16912449603))) (node (node (lf 13356032135) (lf 1135011022429913260) (lf 106994141370980030466244642) (lf 3211615)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 139104127639757) (lf 13825605710)) (node (lf 96218610196615) (lf 63228026216531) (lf 9150688575524852891828) (lf 16644333688)) (node (lf 7852236853) (lf 14564270233) (lf 3227941) (lf 136353804124246))) (node (node (lf 13892722831) (lf 614467) (lf 13208364209916567371846) (lf 3441003)) (node (lf 121506840682651) (lf 5436448843) (lf 16040911055) (lf 10201096216)) (node (lf 1342130965958639626) (lf 1089988771796639890) (lf 1153058410180968664) (lf 102266795671606)) (node (lf 12416639143) (lf 120960977617098) (lf 3359031) (lf 16644874360))) (node (node (lf 1220755) (lf 56630687948871) (lf 7047274569) (lf 3277173)) (node (lf 10805813401) (lf 52232238784587) (lf 63228563054643) (lf 113260167282716)) (node (lf 96218677297294) (lf 16443482325) (lf 141304224653501) (lf 12483076154)) (node (lf 1116994424494424216) (lf 139103053766861) (lf 3522881) (lf 1116994424494424216)))) (node (node (node (lf 1335443) (lf 8389107771) (lf 17248755873) (lf 3359063)) (node (lf 14429905043) (lf 7047028807) (lf 131407411962027) (lf 3441023)) (node (lf 1482915) (lf 5436465225) (lf 68727597867061) (lf 14362632278)) (node (lf 133603213631667) (lf 66526426767385) (lf 3285391) (lf 15369617486))) (node (node (lf 2885902347) (lf 516155) (lf 1089999767986790562) (lf 3228003)) (node (lf 12550643867) (lf 58829979639883) (lf 1067481769849749676) (lf 1876112)) (node (lf 127005875364007) (lf 102158438020455122562727954) (lf 66528306077785) (lf 12483674170)) (node (lf 16443154611) (lf 52233044189267) (lf 3162407) (lf 126458467762266))) (node (node (lf 113811198697607) (lf 11953940565911115726914) (lf 131407277777123) (lf 3285391)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 7449976937) (lf 15369175064)) (node (lf 129205167055019) (lf 6241820755) (lf 9445854496202495295672) (lf 119858981978166)) (node (lf 3825655861) (lf 1810525) (lf 3522871) (lf 133056342933606))) (node (node (lf 1728659) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3408249)) (node (lf 1319057) (lf 100949364581849158054887438) (lf 1666395090623021106) (lf 15369207836)) (node (lf 130853629116558) (lf 52232775721031) (lf 1153060609204256956) (lf 133053390143546)) (node (lf 11584834534455804051498) (lf 14832738461) (lf 3293509) (lf 11584834534455804051498)))) (node (node (node (lf 4764852231) (lf 8389107765) (lf 140752254075040) (lf 3490135)) (node (lf 14429905031) (lf 14027399367) (lf 1071986469458690218) (lf 10201727000)) (node (lf 1482925) (lf 14027448465) (lf 139104933028083) (lf 1876131)) (node (lf 8929043885775664726162) (lf 14564384969) (lf 3449251) (lf 136353267253326))) (node (node (lf 112710479126669) (lf 516157) (lf 893029) (lf 3408231)) (node (lf 120409073885339) (lf 120410416455883) (lf 909415) (lf 16644178040)) (node (lf 8486285992611741450374) (lf 133605361361107) (lf 1693419988130267192) (lf 14631157850)) (node (lf 16443220149) (lf 12765570287955625001034) (lf 3309863) (lf 138553095848026))) (node (node (lf 720655664502898824) (lf 1745101) (lf 131407143526599) (lf 3457393)) (node (lf 1319067) (lf 14832771277) (lf 893033) (lf 136349643374616)) (node (lf 12684992683) (lf 7852499029) (lf 68727329235005) (lf 128655075131446)) (node (lf 8120639543) (lf 68725718556701) (lf 3473723) (lf 136355146301546))) (node (node (lf 86321931657363) (lf 127008023060679) (lf 1925227) (lf 3539321)) (node (lf 10805780625) (lf 114912858300615) (lf 134156727894226) (lf 136349911810076)) (node (lf 63225610018867) (lf 1540282755446358086) (lf 9445872510601273245884) (lf 14362001475)) (node (lf 103916399648939) (lf 6376087639) (lf 3162443) (lf 103916399648939))))) (node (node (node (node (lf 548871) (lf 103366643826858) (lf 17248788697) (lf 3408207)) (node (lf 1499289) (lf 127008023044231) (lf 13355938164155175485482) (lf 3416479)) (node (lf 1368227) (lf 1071971074416656582) (lf 2007157) (lf 12215148598)) (node (lf 92487031301390908245950482) (lf 1777753) (lf 2105583) (lf 15704342595))) (node (node (lf 13355835527) (lf 139100906021037) (lf 63229100089443) (lf 3473755)) (node (lf 1269787) (lf 15638077641) (lf 8389501035) (lf 12214992950)) (node (lf 56628540137479) (lf 50033618231379) (lf 139104933028053) (lf 16241279011)) (node (lf 7852171315) (lf 16711885013) (lf 3522845) (lf 126458199326806))) (node (node (lf 96216999387271) (lf 466977) (lf 2007269) (lf 3342697)) (node (lf 981886983818403986) (lf 128656686547147) (lf 16040943847) (lf 11678187544)) (node (lf 15637881001) (lf 133605092909203) (lf 136905641107641) (lf 16241770610)) (node (lf 1396149973036711974) (lf 121510733439131) (lf 3162419) (lf 16241279077))) (node (node (lf 3422773267) (lf 47834058006599) (lf 1071983720075411622) (lf 3424627)) (node (lf 1318945) (lf 15906480269) (lf 64329148555347) (lf 100066027552796)) (node (lf 96218744414351) (lf 14832836821) (lf 141304224719085) (lf 113262180548666)) (node (lf 136901614297241) (lf 16980353243) (lf 3408193) (lf 136901614297241)))) (node (node (node (lf 9518817198302440800262) (lf 1548349) (lf 17248788641) (lf 3162451)) (node (lf 14429905049) (lf 1646665) (lf 130307900334283) (lf 3359103)) (node (lf 160535408967714) (lf 1071970524325265550) (lf 68727329415253) (lf 13825064995)) (node (lf 133603213615283) (lf 48934106505241) (lf 2105593) (lf 117661569302606))) (node (node (lf 84122371432583) (lf 1135011022429913244) (lf 133606435250403) (lf 3318163)) (node (lf 50031738707987) (lf 1663051) (lf 139104127639725) (lf 14362476630)) (node (lf 127005338443943) (lf 50033618214931) (lf 9298262528114529304756) (lf 16912449571)) (node (lf 12416622771) (lf 16711884953) (lf 3260709) (lf 138552827412566))) (node (node (lf 113811198713999) (lf 680003) (lf 13208364209916567371814) (lf 3457387)) (node (lf 121508719730843) (lf 6241755211) (lf 16040911023) (lf 113259898847256)) (node (lf 102816082665643) (lf 1089990970819895442) (lf 1153058410180968632) (lf 12214362166)) (node (lf 12282388647) (lf 120960977617050) (lf 3408183) (lf 16912449637))) (node (node (lf 14161191059) (lf 47834057990151) (lf 8121032777) (lf 3342709)) (node (lf 10805813393) (lf 52232238784583) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 130853629149350) (lf 1761367) (lf 139104664395965) (lf 15369453626)) (node (lf 1531963) (lf 16980353237) (lf 3547567) (lf 1531963)))) (node (node (node (lf 10872832134) (lf 68723570860085) (lf 17248690337) (lf 3408215)) (node (lf 1499271) (lf 5973352521) (lf 131407411765419) (lf 3473791)) (node (lf 1417385) (lf 14027448525) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 133602945163411) (lf 14564384981) (lf 3293443) (lf 126457662455886))) (node (node (lf 5033385995) (lf 516151) (lf 1876069) (lf 3309923)) (node (lf 14698127515) (lf 50033081278475) (lf 1135037413527748780) (lf 15436218470)) (node (lf 127005338427527) (lf 120410953392339) (lf 66528306077753) (lf 1425475)) (node (lf 12685090997) (lf 52233044189259) (lf 3211559) (lf 128657491050586))) (node (node (lf 13892968591) (lf 1679561) (lf 128108608643271) (lf 3375473)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 909421) (lf 126454038577176)) (node (lf 837765199746654370) (lf 7852433491) (lf 2072701) (lf 12214640694)) (node (lf 31339772813337) (lf 68725718605909) (lf 3359035) (lf 136354877866086))) (node (node (lf 12013756563) (lf 118211393167559) (lf 136904835670185) (lf 3424633)) (node (lf 88521223381137) (lf 100949364644900102929465358) (lf 134706483716307) (lf 126454307012636)) (node (lf 1071952929991475342) (lf 12617996333166656897094) (lf 1153060609204125884) (lf 136351925076026)) (node (lf 11584834534455804051482) (lf 16980353181) (lf 3342661) (lf 11584834534455804051482)))) (node (node (node (lf 4765048839) (lf 8389107741) (lf 140752254009504) (lf 3539287)) (node (lf 963870386017157254) (lf 14564270279) (lf 1071986469458493610) (lf 10470162460)) (node (lf 1876141) (lf 14027432081) (lf 136905641320661) (lf 15435874339)) (node (lf 8929061900174174208146) (lf 16711885015) (lf 3482023) (lf 138552290541646))) (node (node (lf 94568470151309) (lf 516153) (lf 958565) (lf 3424615)) (node (lf 12550627475) (lf 129206509478091) (lf 909391) (lf 16912613500)) (node (lf 8486322021408760414342) (lf 120410819158163) (lf 1693419988130136120) (lf 1425509)) (node (lf 1499191) (lf 12765570287955625000986) (lf 3162411) (lf 15435874405))) (node (node (lf 936828446616682632) (lf 1876173) (lf 1071984270166999238) (lf 3482023)) (node (lf 10805797007) (lf 15906513101) (lf 893009) (lf 138548666662936)) (node (lf 11611234445) (lf 14564368595) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 66524279136281) (lf 68725718491165) (lf 3506491) (lf 138554169589866))) (node (node (lf 954862087250813074) (lf 127007083520135) (lf 58830516477995) (lf 3187075)) (node (lf 319523) (lf 131405666967755) (lf 134156727894194) (lf 138548935098396)) (node (lf 63225878454323) (lf 119311441748167) (lf 909407) (lf 14630469699)) (node (lf 103916399648923) (lf 6376087631) (lf 3244363) (lf 103916399648923))))) (node (node (node (node (lf 155659) (lf 103366643826842) (lf 14832836769) (lf 3440975)) (node (lf 1761433) (lf 963883583378350214) (lf 131407546245347) (lf 3441021)) (node (lf 1400995) (lf 936862535504150670) (lf 68727597867123) (lf 12482723875)) (node (lf 92487031319405306755432466) (lf 66526426882133) (lf 2097390) (lf 16241279043))) (node (node (lf 1368199) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 50029725442067) (lf 15638143177) (lf 7315742797) (lf 12483428410)) (node (lf 1324087979878400006) (lf 63227757764691) (lf 139104933028021) (lf 16241680498)) (node (lf 4094107701) (lf 14564368537) (lf 3293473) (lf 128657222615126))) (node (node (lf 113809185431687) (lf 1441185969646010400) (lf 1892455) (lf 3359083)) (node (lf 1286173) (lf 128657491853515) (lf 16040943823) (lf 100065759117336)) (node (lf 1400875) (lf 133605361344659) (lf 141303956185305) (lf 16644423800)) (node (lf 101717107957927) (lf 121510733373595) (lf 3195187) (lf 16242221170))) (node (node (lf 5570256915) (lf 56630151028807) (lf 1908841) (lf 3473779)) (node (lf 2214830105) (lf 8707854109071898132620) (lf 64329148555315) (lf 102265050841116)) (node (lf 131403384971431) (lf 16443449557) (lf 141304224719069) (lf 117660227125306)) (node (lf 136901614182553) (lf 14832853149) (lf 3440961) (lf 136901614182553)))) (node (node (node (lf 1204359) (lf 4094124085) (lf 17248755921) (lf 3195219)) (node (lf 1499283) (lf 5436416071) (lf 130307900137643) (lf 3383707)) (node (lf 1384611) (lf 1712209) (lf 68727329415221) (lf 13825761358)) (node (lf 133602810945683) (lf 66526426882073) (lf 3162371) (lf 119860592590926))) (node (node (lf 2885804043) (lf 1135011022429847708) (lf 1053968771944571042) (lf 3514795)) (node (lf 50031738707979) (lf 50033081294923) (lf 130307900154029) (lf 14630912090)) (node (lf 127005875314855) (lf 63228026183699) (lf 9298276040562678857908) (lf 16912769148)) (node (lf 12685058227) (lf 9150562459341049888920) (lf 3309861) (lf 14630559834))) (node (node (lf 11745222791) (lf 811075) (lf 13208364209916567142438) (lf 3506539)) (node (lf 121508719763613) (lf 6241787981) (lf 16040714415) (lf 117657945423896)) (node (lf 129204361732267) (lf 1744981) (lf 1153058410180837560) (lf 113261912113206)) (node (lf 101167352135846) (lf 120960977551514) (lf 3424567) (lf 16913309820))) (node (node (lf 1269907) (lf 56630151012359) (lf 13282196222757368004680) (lf 3252619)) (node (lf 1319069) (lf 43435743043599) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 1071952929991475342) (lf 52232775721043) (lf 139104127525053) (lf 126456320278586)) (node (lf 33539064487963) (lf 14832803997) (lf 3178821) (lf 33539064487963)))) (node (node (node (lf 1105927) (lf 68723570860061) (lf 140752254075088) (lf 3424599)) (node (lf 1761415) (lf 7047094345) (lf 129207851638955) (lf 3506559)) (node (lf 1482921) (lf 114912858316945) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 133603213598867) (lf 136903762043093) (lf 3350935) (lf 128656685744206))) (node (node (lf 5033517067) (lf 4228341815) (lf 827491) (lf 3342691)) (node (lf 102814874558611) (lf 99739700883462732043010058) (lf 1957999) (lf 15704653930)) (node (lf 127005875298439) (lf 133605092925651) (lf 66527500640313) (lf 13825851470)) (node (lf 16443187381) (lf 51133398278219) (lf 3227943) (lf 133055537627226))) (node (node (lf 927837190414786694) (lf 1745097) (lf 128108608643239) (lf 3408241)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 909417) (lf 128653061865496)) (node (lf 1053937981860438178) (lf 6241853525) (lf 68727329366109) (lf 15369420854)) (node (lf 66524279136309) (lf 68725718605901) (lf 3391803) (lf 138553901154406))) (node (node (lf 14161240211) (lf 127007486189767) (lf 1049465172316979368) (lf 3449251)) (node (lf 10805813401) (lf 100949364644900102929432590) (lf 134706483585203) (lf 128653330300956)) (node (lf 1466419) (lf 1540282755513507922) (lf 1153060608667254972) (lf 138550948364346)) (node (lf 11584834534455803985946) (lf 139103053717661) (lf 3293511) (lf 11584834534455803985946)))) (node (node (node (lf 1122439) (lf 103916399665309) (lf 140751985574048) (lf 3359067)) (node (lf 1253401) (lf 15638012103) (lf 1062978719843958954) (lf 1179683)) (node (lf 1876149) (lf 14027399313) (lf 136905641320629) (lf 15436374118)) (node (lf 1482805) (lf 14564384921) (lf 3514795) (lf 119861129461846))) (node (node (lf 112161730035853) (lf 499769) (lf 1876195) (lf 3457383)) (node (lf 14698111123) (lf 129207314784459) (lf 7449960551) (lf 85772107743256)) (node (lf 12416524455) (lf 133604958691475) (lf 1693419987324829752) (lf 1876142)) (node (lf 11437260579666835947558) (lf 12765570287955624935450) (lf 3244331) (lf 15436914790))) (node (node (lf 936836693155233932) (lf 1876181) (lf 1071984270166999206) (lf 3539313)) (node (lf 1319055) (lf 14027432077) (lf 860241) (lf 10469269532)) (node (lf 15906218155) (lf 14832804051) (lf 1711436585663037500) (lf 136351656640566)) (node (lf 3825639449) (lf 12839352759550854397980) (lf 3522875) (lf 136355683172466))) (node (node (lf 1253523) (lf 127008023109831) (lf 13355938164705535475786) (lf 3219847)) (node (lf 352291) (lf 114912858300559) (lf 134156727763122) (lf 1425443)) (node (lf 63225878470707) (lf 14564384979) (lf 909375) (lf 827459)) (node (lf 103916399583387) (lf 6376054863) (lf 3293515) (lf 103916399583387))))) (node (node (node (node (lf 548875) (lf 103366643761306) (lf 17248788689) (lf 3457359)) (node (lf 12282175623) (lf 1035941177416278150) (lf 131407546245323) (lf 3473789)) (node (lf 1466531) (lf 1071971074416656526) (lf 66528306159701) (lf 12483584058)) (node (lf 133602945179827) (lf 48934106603545) (lf 17249050873) (lf 16643981379))) (node (node (lf 1630343) (lf 851282596235411612) (lf 106994141352965631956762658) (lf 3244381)) (node (lf 50029725442059) (lf 14564270217) (lf 8389501005) (lf 1179715)) (node (lf 1324114368157466630) (lf 63228026200147) (lf 9298276040563618513108) (lf 16643981347)) (node (lf 7852204085) (lf 16711885001) (lf 3178789) (lf 133055269191766))) (node (node (lf 11745239183) (lf 581699) (lf 57731273482279) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 1679437) (lf 16040943791) (lf 102264782405656)) (node (lf 1342104577679573002) (lf 981902380739747986) (lf 141303956185273) (lf 16912859260)) (node (lf 12416639155) (lf 120410684874907) (lf 3277107) (lf 16643981413))) (node (node (lf 5570453523) (lf 56630687899719) (lf 8121032807) (lf 3506547)) (node (lf 158331889221656) (lf 1695823) (lf 64329148424243) (lf 10469531676)) (node (lf 131403384971407) (lf 14564368533) (lf 141304224719037) (lf 119859250413626)) (node (lf 833265998702641304) (lf 139103053766869) (lf 3473729) (lf 833265998702641304)))) (node (node (node (lf 1335431) (lf 4094124061) (lf 14564335777) (lf 3342675)) (node (lf 1761427) (lf 5973286983) (lf 131407411962059) (lf 3408255)) (node (lf 1417379) (lf 5436465229) (lf 68727597867093) (lf 14362001443)) (node (lf 102816619585683) (lf 66526426865689) (lf 3187075) (lf 13825253454))) (node (node (lf 5033287691) (lf 1135011022027194524) (lf 1089997568963535010) (lf 3162467)) (node (lf 10537361555) (lf 58829979623499) (lf 139104127393965) (lf 1179749)) (node (lf 100617059360903) (lf 102157552558725185994768402) (lf 2039929) (lf 12215238710)) (node (lf 12148170901) (lf 1794139) (lf 3326245) (lf 15369715802))) (node (node (lf 13892706439) (lf 630857) (lf 13208364209366475784230) (lf 3539307)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 1076488969238724782) (lf 119856968712216)) (node (lf 129205167038635) (lf 5973385299) (lf 1153058409375531192) (lf 117659958689846)) (node (lf 1515577) (lf 120410617757850) (lf 3506487) (lf 128658296356966))) (node (node (lf 1466515) (lf 56630687883271) (lf 136904835915977) (lf 3375481)) (node (lf 1319065) (lf 100949364644900102929465414) (lf 1666395641519685682) (lf 10469810204)) (node (lf 130853629149326) (lf 48934106587207) (lf 1153060609204256988) (lf 128655343566906)) (node (lf 33539064422427) (lf 16980353229) (lf 3227973) (lf 33539064422427)))) (node (node (node (lf 2617368583) (lf 4094074909) (lf 120960776274080) (lf 3473751)) (node (lf 1761463) (lf 7047159881) (lf 1071986469458690250) (lf 3539327)) (node (lf 1876137) (lf 14027448521) (lf 112434676557187076642734132) (lf 1876003)) (node (lf 6863008549520194945170) (lf 119311441764505) (lf 3416479) (lf 133054732320846))) (node (node (lf 95118293082253) (lf 4228358201) (lf 860261) (lf 3359079)) (node (lf 120407060603027) (lf 99740291233316286277107722) (lf 909419) (lf 16241524850)) (node (lf 6715398561535624495238) (lf 118211795902611) (lf 1693419988130267224) (lf 14362722390)) (node (lf 12685058197) (lf 51133398278171) (lf 3260711) (lf 136354072559706))) (node (node (lf 114908697059469) (lf 1876169) (lf 131407277777095) (lf 3441009)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 7315726417) (lf 133051108442136)) (node (lf 1053944578930204834) (lf 7852466261) (lf 68727329366077) (lf 126456051843126)) (node (lf 3825655833) (lf 68725718605853) (lf 3440955) (lf 133056611369066))) (node (node (lf 14161436819) (lf 113812943986823) (lf 1117020815994978472) (lf 3473785)) (node (lf 10805813393) (lf 100949364644899552838074382) (lf 133605898215603) (lf 133051376877596)) (node (lf 32439284441139) (lf 1540282755513507910) (lf 1139544861982818492) (lf 13825065027)) (node (lf 11584834533905444192282) (lf 9298154428528259072156) (lf 3342663) (lf 11584834533905444192282)))) (node (node (node (lf 1171591) (lf 139100906021045) (lf 1153042465383121056) (lf 3391835)) (node (lf 12416458905) (lf 13490512009) (lf 1071985919098699946) (lf 1335440)) (node (lf 1026919682631073954) (lf 941365585509941392) (lf 139104664576213) (lf 15704342563)) (node (lf 4094074931) (lf 136903762043081) (lf 3547567) (lf 14362124374))) (node (node (lf 1171471) (lf 4094107681) (lf 1908965) (lf 3506535)) (node (lf 14698373275) (lf 129207314800843) (lf 7449960527) (lf 10200834072)) (node (lf 15637749927) (lf 133605361377491) (lf 141303956283577) (lf 15436464230)) (node (lf 1396149973103861810) (lf 12765570287405265141786) (lf 3309867) (lf 15704342629))) (node (node (lf 936836693155233928) (lf 125358554317000) (lf 1044962122311188646) (lf 3359091)) (node (lf 1269903) (lf 15906611405) (lf 1657385143260479568) (lf 10940022812)) (node (lf 12684992653) (lf 16443416787) (lf 1711436585662906428) (lf 138550679928886)) (node (lf 8120639541) (lf 14832853205) (lf 3350935) (lf 138554706460786))) (node (node (lf 12282175635) (lf 118211393151111) (lf 13355938164705535475754) (lf 3375485)) (node (lf 417827) (lf 131405666967751) (lf 1099011914909499570) (lf 1425571)) (node (lf 63225610002451) (lf 14564384967) (lf 778303) (lf 1876035)) (node (lf 102816351084699) (lf 1576312102422495310) (lf 3342667) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4a3f1c33f0701 0x11223f2c4b90976 0x112a3f3c247049a 0x97a3f4c0fb0202) (w 0xa6418347eb8542 0x12e439f47ed8616 0x1fc634686368fdf 0x12c18ac315060d)) (q (w 0x14e42cd86768fe7 0x167c2f447f58c7a 0x1fde05182048bd3 0x17943fcc6750ce5) (w 0x19cc33a86568ff7 0x1ffe04780128ffb 0x97a400c42b08b5 0x8cc39743a18742))) (q (q (w 0x201602286a09007 0x119c29b480780a2 0x168434585809013 0x19ba406c66f1017) (w 0x78429d480f8d1a 0x204e346868a9023 0x112440ac7f10cdd 0x205e25c84671012)) (q (w 0x18f22e9c68d0ba5 0x206e22788198b36 0x19ba40ec1930025 0x12e440648139026) (w 0x19bc29c481f9012 0x203e40785c89043 0x11da411c2bf0791 0xcfc1e44825827e)))) (q (q (q (w 0x20a600f8308904f 0x1faa415c01f0025 0x20be184882d85a2 0x1a2c418c68d0ca5) (w 0x20d605e83ca9067 0x80a41bc15102e5 0x203440448398322 0x20f634a85809077)) (q (w 0x20fe2c0859f0d2d 0x1be2420c0530e89 0x9841b94843841e 0x211e03680e0908b) (w 0x21260ca80bb0409 0x1d22425c05302e1 0xc2a426c2310466 0x213e2c1882f905e))) (q (q (w 0x1cc2428c1430399 0x4cc23048538462 0x65400948558b06 0xc641844857820e) (w 0x19ec2e148598b06 0x60e08581830b4e 0x14b22e1c1d90379 0x84c2ae485b836a)) (q (w 0x20c431b485d8a22 0x82c3fb485f89be 0x21860d581968fef 0x218e0ac815d0ae1) (w 0x20b2432c5d30bc1 0xf2c20c841b06b6 0x19b42f74867879a 0xf761ee82510c4e))))) (q (q (q (q (w 0x13f2313c13108b9 0xea420e48698a32 0x21b602980e090d7 0x4a437c7110025) (w 0x168433f47038e06 0x21ce32d860690e3 0x182243ac3ab0aa1 0x16642e646098c5a)) (q (w 0x1a0434185e28b9b 0x21e6346861c90ef 0x17522edc59d0bb5 0x176c312487b8d06) (w 0x1c5638a80128bb7 0x1eaa43ec8790cfd 0x4a43fc7b907f2 0x1c1c00948818e5a))) (q (q (w 0x17ca441c0af0e0f 0x22162d782510b2a 0xfac443c31704bd 0x162420c841d07de) (w 0x222e13e83029113 0x1602443c3e1110d 0x223e2cc888d8d22 0x97c1f783130835)) (q (w 0x162444483a9074a 0x20fe41f85d09123 0x224e1f783eb04bd 0x22561f482b90799) (w 0x1e321cbc3970741 0x1e721d0c73900a6 0x1e2a44bc3fb07fa 0xfe41fd87a11122)))) (q (q (q (w 0x110c11385709133 0x226e08d811d0882 0x1d4244ec31304bd 0x1eba44fc74f07f2) (w 0x4a450c7a107f2 0x228e12f87198e32 0x1e74452c0bd0025 0x229e1fd83fd0e22)) (q (w 0x14ea2e4c68d0b91 0x17242f048a98ff6 0x173a456c1c11157 0x110c2b7459d8b3a) (w 0x19d430a48af8882 0x22ce34686109163 0x22c430248b58cde 0x1ea245bc3770c0b))) (q (q (w 0x22ee3a788b983b2 0x1a0245ec3e904bd 0x16442e348bf8d06 0x47a0c2c5ab030a) (w 0x9422c8c7a10e22 0x110c2b847118bda 0x1cb408f48c18882 0x16542d7472d8f9a)) (q (w 0x16242c245958216 0x230e28c854c8b5f 0x231621e844309f5 0x231e05f80bb0e29) (w 0x1c0a464c15102d5 0x233605d88cb8466 0x1612467c1510935 0x21ec2e548d1899a)))))) (q (q (q (q (q (w 0x70c46ac1f311a7 0x236628c84fa91af 0x187a46dc42b0931 0x237e30988dd8d06) (w 0xc22470c42b0a01 0x14642a448e384fa 0x239e098817291cb 0x1f44474c3290f61)) (q (w 0x84410786fa91d7 0x1db410786f291db 0x1bdc107877091df 0x1b8410d874691e3) (w 0x23d6233844c91e7 0x4a47bc6ff0025 0x110c27c470d8e1a 0x40c09c48f9887a))) (q (q (w 0x23f6316869491f7 0x23fe21f84430a95 0x1d022cdc59b0cb1 0x1a343224901896e) (w 0x14f2482c66f1207 0xc22483c4df0ffa 0x19d433149098502 0x242e48285388cc7)) (q (w 0x1582486c68d0cbd 0x165c340890f8946 0x244e12289118bc6 0x157c43bc8770489) (w 0x19fa48bc21b122b 0x243432949199206 0x197e438865e9237 0x1a12438c66f0a79)))) (q (q (q (w 0x1666339855f0b32 0x241a3ffc0950ffd 0x241e2bd84a308ce 0x156c48ec8bf0ce1) (w 0x52c0b7491f8a72 0x248e05f80e09243 0x2496122886503e5 0x169c493c67b0b19)) (q (w 0x14ea494c10b0016 0x1a0c33045078a0e 0x165c2e581be9257 0x172e2bf85978cc2) (w 0xdb40df880f0a75 0x172e2bf85cb09de 0x198633086830c71 0x2a407c1d90fb1))) (q (q (w 0xa222c6c58f0b1a 0x234009458f8532 0x191423f492d8126 0x22fc32a46458b42) (w 0x24be01383088cab 0x13ba498c5030ab9 0x163c18349338a0a 0x128c2ae458f8616)) (q (w 0x243a49bc211126b 0x82c12249398cfe 0x75c0ec86d89277 0x91443281f4927b) (w 0x1cba432c57f0422 0x2fc1e5493f83b2 0x250e251855a9283 0x17724a2c4a308f9))))) (q (q (q (q (w 0x14142af459f8b3e 0x25260ec8798928f 0x10be084843d085d 0x7ca4a5c5d30cfd) (w 0xafc185494d8422 0x172e28285ca929f 0x119c29e495182fa 0x20c6418860092a7)) (q (w 0x24924aac02902e1 0x15ca492c57f041e 0x24924abc5030416 0x1d8c374895982fa) (w 0x234e46981bc92b7 0x22f24aec17d09e1 0x22f61e483e787ce 0x6fa4afc3650a51))) (q (q (w 0x81a4b0c2451156 0x12c42b749638786 0x259e06083ca92cb 0x1764325c65b0c95) (w 0x25a60ac816e8bb3 0x15d42b781b90a51 0x25b60be81f292d7 0x191a4b7c4a10add)) (q (w 0x176423f46478d06 0x167c0f845d983ea 0x182e33d860a92e3 0x14c4b9c0490d41) (w 0x17b433d85f892eb 0x1e6a2fcc251056a 0xf7c44349778a0a 0x25e620c841d110f)))) (q (q (q (w 0x25ee027805311ed 0x18ea4bec33f079d 0x1324445497f8cea 0x26061f0825e9117) (w 0xc1a4c1c36304bd 0x97a4c2c053099a 0xe6412f498786ca 0x3b420d49898726)) (q (w 0x26361d3825e9317 0x97a4c7c11303d1 0x6d4295499186ba 0x89a4c9c5490a9e) (w 0xf7c4c04995835a 0x26661c6853a932f 0x17624cdc4130b09 0x3822ecc57f0af6))) (q (q (w 0xbe41c0499d8816 0x73c232854e933f 0x268e0d581e69343 0x15242a6814308e9) (w 0x269e3258480934b 0x22724d4c13708b9 0x14c185489d862e 0x1b0400949ab899a)) (q (w 0x1e441fd87ae8d83 0x168433f8560935b 0x2c49385ec8b43 0x131c216492784a2) (w 0x6e429649af8996 0xfec3db49b18ad6 0x43400949b38f32 0x1c541fd870c821b))))))) (q (q (q (q (q (q (w 0x15242218992936b 0xfec3a649b78b06 0xfec36749b98ea2 0x108427d49bb8d96) (w 0x107416c8418937b 0x94c12c83ad137f 0x1e341fc878a9383 0xd944b249c3912e)) (q (w 0x1e424b2c58304be 0x10624e2c7a107fa 0x21ba4e3c41b105a 0x8224e4c70d07fa) (w 0x221408549cb8322 0x2736288850f110b 0x273e20d82a10831 0xd942b749d187c6))) (q (q (w 0x1e541fe87a493a7 0x1aac1fe86a893ab 0x1cd41fe873693af 0x1e7405486ea93b3) (w 0x1e8c1fc87b093b7 0x1cdc1fc873893bb 0x1b341fc86ce93bf 0x1cbc0eb86c293c3)) (q (w 0x27962bf81bf13c7 0x8ba4f3c0f101c1 0x10b22b5c56b0372 0x1c404d442d887a) (w 0x25f61e7897d13d3 0xf324f5c0f10d41 0xda427c49ed857a 0x27c619c83cb13df)))) (q (q (q (w 0x27ce26282bf0605 0x1cfc1348735113a 0x27d6130873d0856 0x15224fbc3e30ae5) (w 0x15324fcc473073e 0x42a4fdc5490286 0x130c46d4185830a 0xf3c16983ca91b7)) (q (w 0x27fe0c8850093fb 0x28062c088130a75 0x23743474a038a0a 0x281e2c083b9140b) (w 0x282615682b3124d 0x15ba505c42b09f1 0xb0c1e44a0d82c2 0x284610d8244941f))) (q (q (w 0xc7a454c8a90489 0x95420a841901ee 0x2fc1024a1384b2 0x285e4018580942b) (w 0x16861dc85a10c39 0x25aa30ec4b71289 0x160c4e349458b06 0xcac191892692d7)) (q (w 0xea41d2825e938f 0x26361d1898c9433 0x18b434a82390b01 0x286e1dc85a10c4a) (w 0x28760d881b90405 0x287e12f83330581 0x8ba510c4cd02dd 0x78429e4a238b12))))) (q (q (q (q (w 0xc22513c6c3144b 0xae418a4a298092 0x16b408543158b06 0xd5c0d488848b5b) (w 0x28ae33f855b0ac2 0x214c516c19109f5 0x143412287431006 0x157410c8503034e)) (q (w 0x2cc070450d8432 0x28c628d8476945f 0x186241fc83f037d 0x814398459d8b3a) (w 0x28d607c86a09467 0x1a3451bc66f12a5 0x112251cc3770c22 0x8cc0df4a3b88ce))) (q (q (w 0x28fe4298580947b 0x1a4433a863b1475 0x23f430c4a418b02 0x1a3c2c04a438b02) (w 0x1a0c3388808948b 0x1a0c3474a478d02 0x292e2c08a498d02 0x17cc1284a4d8ab6)) (q (w 0x1a3433f855c8be7 0x2946014845c949f 0x12cc0898a3108b6 0x96421584f90a3e) (w 0x2956210849e94a7 0x1b0a520c7ef1481 0x162c4d24a578116 0x296e28d839514b3)))) (q (q (q (w 0x12cc40b815d14a9 0x24fc29c4a558e7a 0x112431b868d0cde 0x119c0ae849f0842) (w 0xe0413087ef0966 0x1cf428183650a3e 0x297639f84c504b2 0x119c22488150a79)) (q (w 0x112240ac73f0fde 0x1bc009485f90be 0x1d1452e84fd14bf 0x1cf437f809714b6) (w 0x162c1d189a494bb 0x298e108873094c3 0x1d1c2ae82370b01 0x8de281851f0a72))) (q (q (w 0xc0c532c3190d41 0x29762628a5d0512 0x96439e89890701 0x1cf428d8a6094cf) (w 0x29a6316861894c3 0x29ae2c08a490ac1 0x1054536c0f1063d 0x29c62c18a6f8832)) (q (w 0x2952539c3d70dc1 0xd9428f836914e2 0x293a52ac2590a06 0x293e2c0868b0422) (w 0x196c349823b0b01 0x205423384490c7a 0x13e4210823b8e7e 0x9a41fd84c114aa)))))) (q (q (q (q (q (w 0x299c39b8a610e8a 0x1ce452e8735050e 0x3e418f48158e7e 0x29562c184150832) (w 0x19bc33f8693046d 0x18dc31e868d0cb6 0x57424f84210892 0x128439e84b308ce)) (q (w 0x295411bc51f04b2 0xfec260825906d2 0x28ac3a34a558e6a 0x3e420b83d107d6) (w 0x137c186830f0d42 0x112431b868d0ca6 0x1cec37e873308ce 0x108453ac3830982))) (q (q (w 0xe343618a5509f2 0x128440a83830712 0x1cdc530874504d2 0x297439a828714ce) (w 0xbba40ac73f0e72 0x167c34b4a5d861a 0x22920fbc58103ee 0x205640a83cf0dfe)) (q (w 0x122c37f8a5f0a01 0x1ff426f4815902a 0x1cfc3f784671012 0x22962f48a108ffb) (w 0x20fa533c5eb0ba1 0x8543704a7783b6 0x29ee18684de94f3 0xc0a53ec0270701)))) (q (q (q (w 0x8dc3fe8261061a 0x140c39f84a1098a 0x1d123fec51b0e8a 0x964538851b046e) (w 0x1cd4134836906ca 0xc2a11bc73f0ffa 0x1d1411d8261100a 0x9a439a47fd8b16)) (q (w 0x1ff43a2823b100b 0x108424285850b16 0x1cdc4ef823709f2 0x8de39f8815012a) (w 0x8ee18380230605 0x29fe26287fd94ca 0x29fc39a826914a9 0x146c3a2838d0d86))) (q (q (w 0x29d43614a558706 0x29643a2838d0712 0x12143fe873504d2 0x1cf452a84f90842) (w 0x205404a87370942 0x1ce411b83830e7e 0x8e42ae42378fde 0x19d434886850b02)) (q (w 0x1cfc3f788090ce6 0x1d1c28d87450a06 0x204c29c47fd8a3e 0x1572409c93f142e) (w 0x293a524c5811492 0x204c0c8873110a6 0x277c3f78a4f88ce 0x147c53e87450e8e))))) (q (q (q (q (w 0x140428183650a36 0x128411b848b09f2 0x7ca11bc8150e7e 0xf7c1e44a55842a) (w 0x27645274a59846e 0x130453e87450e8e 0x140c1b2851b0a3e 0xafc27c85010e6a)) (q (w 0x128411b8a590916 0x160211bc8150e7e 0x293e32d88158d26 0x54a52cc0ef0d85) (w 0x80c3984a7f83fe 0x2a0e10582151503 0x28c422e881d026d 0x12cc261842b0226))) (q (q (w 0x1cf42618a5304b2 0x13e428f85010dfe 0xe0211bc2370856 0x28fa143ca7d050e) (w 0x1a0c3478a170322 0x25cc18346818d02 0x28c61c18380903b 0x28fe181823b0511)) (q (w 0x294e37f823b0025 0x2a163168695142d 0x2a1e2c5839b1349 0x2a262c5839b0829) (w 0x186240ec4c51039 0x1b82542c377150a 0x2a361eb8a8b81da 0x1a2c346867f0ab6)))) (q (q (q (w 0x2a140c888530b02 0x106c39b838304d2 0x14b42c58a89082a 0x1d1c39e85030362) (w 0x162c2c24a8f87f6 0x24fc401883e9523 0x3ac0694a938e5e 0x1a841eb80a30dc2)) (q (w 0x19fc2ee856103e6 0x1a2c34b868d0bd6 0x8a411882110b02 0x2a4c0c381910e62) (w 0x13e42428a910e8a 0x1cfc1718175151e 0x1cd41fd87470fde 0xb7c16d84ad103a))) (q (q (w 0x1cf412f82d50952 0x204a171c4a1046e 0x23ea2eec4670a06 0x4542ee81cd004a) (w 0x2a443a2885b0a5a 0xb8c27e8501090a 0xb5440e873507f6 0x12a43f7873f05b6)) (q (w 0xb8e39e823704be 0xb5417183c90e71 0x1cf411b825f05be 0xa442b815285c7) (w 0x14b4238845b08ba 0x140424f81b1023e 0xb8c21584c309f2 0x97c16a84a9095a)))))))) (q (q (q (q (q (q (q (w 0x8de39e86ff046e 0xb8e10582111501 0x1b822eec19110a5 0xb6c20a48138166) (w 0xe6c12f881d85be 0x214a47dc58b066a 0x2a142c080751396 0x18b434a83af068e)) (q (w 0xc8439b83730c32 0x13ec54189309503 0x214c05c81910dc2 0x1cc2498ca850b02) (w 0x24c41e64a85817e 0x19fc34a8a810e72 0x184430c868d0c5a 0x1d1c20a838306e6))) (q (q (w 0x96425482df05b6 0x1cdc2c583210942 0x27642448487090a 0xd7c4d24931898a) (w 0x2a3e2c5825f131a 0x1cdc26288051261 0x162c3f78a8f0b0a 0x1cfc39e823711f6)) (q (w 0x19cc429888e900b 0x140c2968809143a 0x285a447c7450e7a 0x14f433986750d22) (w 0x289247dc72f03b6 0x1604345868d0cde 0x23ec0c888531263 0x1b0c1fd888f09f6)))) (q (q (q (w 0x119c19f839d0e72 0x223e1c182590e8a 0x223c47dca350759 0x122420d84150e6a) (w 0x8dc2c18485098a 0xb6c16f84a904b2 0x20ce4198580944b 0x784549c0f90d85)) (q (w 0x19bc29e8a958d42 0x2a6604b8a16952f 0x3dc5394a9b8fde 0x137c14986a11456) (w 0x1a2c3468653152e 0xfec1be84171536 0xcfc39c8a530e6a 0x1cec37e87330686))) (q (q (w 0xb1c39f84670fde 0x18bc33d85ec94e7 0x143c21485ed84a2 0x137c40484490622) (w 0x18b4329866f0c7e 0xdcc30886190d1a 0x105a54ec26908ce 0xe0c1c68a9f94b2)) (q (w 0x28fc39a89d9153a 0x1d1c5128a730e6e 0xb5425482df05b6 0x1cec37e8733058e) (w 0xc84250847909c2 0x20143a287ef046e 0x13145384a258e7e 0xaac5468a1a94e7))))) (q (q (q (q (w 0xcd44ef8a73147e 0x105c25083210fde 0x162419c87390e8e 0x97c1ad835d082a) (w 0x286e39e8a25046e 0x2a361b988b3152d 0xf5c54ec2ab0b41 0x108437088f3093e)) (q (w 0xe343618a7501ea 0x1cd41348a8d0712 0x1d1c259815d1436 0x119c20a84170b12) (w 0xcd44ef873714e6 0xd6c1ae83390e72 0x1d14512873d04be 0x8dc190873f100a))) (q (q (w 0xe242f64a1b8942 0x217c1b982ad0852 0x299439a826905de 0x196c34686170c02) (w 0xc3426f86590ca6 0x1ce44ef87371436 0x97c1a68339066a 0x1ccc3f78467144a)) (q (w 0x138439e873b0dfa 0x8dc19084a108f2 0x17b639f88050e8a 0x153a300c2ab093d) (w 0x1966238845d027a 0xb542568153093d 0x61c27d480584be 0x29fc1e6485f8a3a)))) (q (q (q (w 0xb5416f84ad093e 0x130c215833904be 0x17be2f78250895b 0x17b450dc4c31521) (w 0x137c32a855a944b 0x117401480128cab 0x130c089847708b6 0x1174014828494e7)) (q (w 0x119453fc45b14eb 0x2a861408462951b 0x209622d882508c5 0x2912551c46509bd) (w 0x7d42eac5d50d06 0xd0c1418012954b 0x812553c2370dfe 0x1dc27d852d0372))) (q (q (w 0xd1c40284a900ea 0xebc11b86ff04be 0x10ac2618825154e 0x201651285ed0e7a) (w 0x2a9e25d8a650e69 0xcf453985af0965 0x8dc37f880504b2 0x17b439e842b0986)) (q (w 0x11dc5284805944a 0x13ec29681150026 0xd1412f84ad0952 0x209440287390672) (w 0x8dc39e86ff144a 0x8de2f684c30856 0x15ba256c38d14b1 0x2a122f6c5870a32)))))) (q (q (q (q (q (w 0x13142c24805846a 0x162c1cd8287144b 0x227415d8a3e94a3 0x157a539c25f098a) (w 0xfc44794a8591e6 0x3b44794aa9882a 0x2aa655482d90832 0xf441eb8a8b0831)) (q (w 0x26942818aa90abe 0x154c39e83770706 0x1a3433f82690b16 0x1a4433a86150d16) (w 0x97c3f7873f0b02 0x1cd439b88030e7a 0x294439e8a7313b2 0xaf41f083c88c2b))) (q (q (w 0x1854555c73914a3 0x17b230ac73d04be 0x97c30a874707de 0x214a30ac2370e7a) (w 0x140c2af4aad817e 0x2ac607b86a0955f 0x1054559c31b0d41 0xdcc55bc383156b)) (q (w 0x2aee37f892c9573 0x2ac420f46158c2a 0x17c4128441f861a 0x2afe0f086c2957b) (w 0x13e23ffc6ff0ffd 0x11242818ac18842 0x19d4337863b1012 0x119c34586910d1a)))) (q (q (q (w 0x14040d8852c9587 0x24c09c4ac589f2 0x216c29681cd022a 0x200c429819109fa) (w 0x18f432d86930b02 0x29cc39a82690892 0x119c3f786ff07f2 0x2b14210873f0e8a)) (q (w 0x1cdc39e86150aa6 0x1cf412f8aab0ffe 0x78407282448273 0x19d43488a988d27) (w 0xfec1c185370ce6 0x140c5128735050e 0x8dc44985890ade 0x1d1423387ef0e7a))) (q (q (w 0x4e43a3873f0c2a 0x22f615e88bc9533 0x285c21089ff10a5 0x1d1456188170b02) (w 0x9a42818589156e 0x224c2c487350ade 0x2a6439b89df14e6 0x4e43a388bd0e72)) (q (w 0x1cf412f873f046e 0x91209cc6150fde 0xe6c1434615927e 0x285e3168624917b) (w 0x4e22eec5dd1005 0x293c3034a6194c2 0x293e53e8a5e8c0f 0x1cfa41dc7ef1075))))) (q (q (q (q (w 0x20ec39f4a419482 0x78447988a89077 0xc7c07c86c3071a 0x38c20a82591426) (w 0xfac2b74a5f8832 0x2aae1348a409533 0x276455bc393050d 0x1cbc49f81be9587)) (q (w 0x1a5c2f585d1125a 0x1bfc3f785dd0b02 0x1d1427e85d182ea 0xb0424b492d94c2) (w 0x129c1ea855a958f 0x2b2e04188029593 0x73c49f81210399 0x19bc31d85390896))) (q (q (w 0x1a2c348868d0cea 0x112c2dc81248c77 0x1a342f886370c56 0x19bc133826f04a2) (w 0x1ff429b8817094e 0x8cc56586c3071a 0x1404210863b0b02 0x1ccc3f784670ba2)) (q (w 0x1d141a6873b0dfa 0x1d1c281873f14c2 0x1cdc49681390a3e 0x9be2ea81f284a3) (w 0x29042dcc0971005 0x98452785010842 0x4e437f83930702 0x28ea2e8ca610e8a)))) (q (q (q (w 0x9422eac73f0fde 0x78452b42518ba2 0x28d420b45d1927e 0x27ac20b45f1861a) (w 0x18ee1ef88228c6f 0xe4c527469193be 0x1ff656186910dfe 0x140c21087f50891)) (q (w 0x13f4280846704c2 0xe4c3fe83810ba2 0x9442bd8ac30d22 0x1cfc53087450272) (w 0x94605183ba8273 0x1fd62c08a050775 0xd8c20e47fd8152 0x29043a2492d8836))) (q (q (w 0x293e449856e940b 0x29fa52bc26905dd 0x54c53e811308ee 0xf2c03981ff0026) (w 0x11dc4d44a618582 0x4c0a981930226 0x2094530828110ae 0x9641b283690a36)) (q (w 0x54a4d4c50109f2 0x26a2530c1f902b2 0x15d24d4c73d0dfe 0x150453f4ac38b12) (w 0x2b142c58a89082a 0xb4c15d82d11586 0x13e439e89a904be 0x1404261849714c2))))))) (q (q (q (q (q (q (w 0x8dc09c88db0856 0x9f41c041398dfe 0xd6c1ae8a709353 0x29c609c84c504b2) (w 0x1d4520820910a5 0x1cfc39b834704d2 0x131439a873907f6 0x189447e8a9a959b)) (q (w 0x1ce41fd80a30776 0x214c3fe46258e6a 0x1b8431282090e62 0xc8439a873907f6) (w 0x13141f883d1096a 0x29c412f83e1159a 0x108427b84910e7a 0x25400947fd8272))) (q (q (w 0x2b341a188fd8dfe 0x108427b849114e2 0x160c55a4a9b8272 0x196c30b8ab8959b) (w 0x276413485d50c7a 0x1ff454d833f0e6e 0x1cfc1908a7104be 0x4e421084c50e6a)) (q (w 0x1ce22eac73d0b06 0x13144ec84b51502 0xf3455685808c7b 0x18b434a863d07c2) (w 0x276413483730c32 0x2a3c1c1835b0e6e 0x17543a289a5150e 0x1cf4279848f0922)))) (q (q (q (w 0x12d439f81390642 0x175626287350b06 0x81230cc60705dd 0xfc4429814f0ad6) (w 0x18b603883468ad7 0xdca31ec13914e2 0x154c447465b916a 0x28c10446958e7e)) (q (w 0x22a23fec853077e 0x18843fe888f83c2 0x82c40486730cea 0x293c561850309ea) (w 0xe7436186950e8e 0x105407187450706 0xb4c168896b1512 0xc8411b849d0556))) (q (q (w 0x17542c184b50e7e 0x131439a873907f6 0x4e431e833504be 0x64430a46738e7a) (w 0xeec05487311552 0x1a3434185e10c3e 0x17742c0868b0d1e 0x160c25a841d01c6)) (q (w 0xfc437082d907a2 0x2a1c3a2837d07de 0xcd412f832109ea 0x15aa30ac7390e7a) (w 0x13ec1e883210c4a 0x1ce41fd86730c2a 0x97c2ea84c50e6a 0x1cf409c863d066a))))) (q (q (q (q (w 0x19fc554855e8ad7 0x160c345868d0c4b 0x19fc54246738e8e 0x15ac33985808ceb) (w 0x97c1f783d1096a 0x13ec281873d066a 0x1ce41fd863d0c2a 0x175409c84c50e6a)) (q (w 0x15ae09c863d06fa 0x2b3230acab30835 0xcd412f856b06fa 0x15ae09c873d0c7a) (w 0x7fc39885dd03ed 0x28c0a284b502ea 0x19ce1f08ab48c7b 0x1d142a180250399))) (q (q (w 0x1844346866f1012 0x1cbc339838306e6 0x1a2e2818269100a 0xe0c34aca4306e5) (w 0x18f427d868b0ce6 0xf8424e83cd0026 0x276412f8269057a 0xcfc19c83450e6e)) (q (w 0x8dc39e86ff0ad6 0x12d439f81390642 0x175426287350b06 0x1a3430883748ad7) (w 0x78429e85d58cde 0x119c56586c3071a 0x18462c2858b0e8a 0x4e42b5873f0642)))) (q (q (q (w 0x1b8455880d08c7b 0xee41df83d70146 0x160434786830c3e 0x29843f785770e8e) (w 0x13dc24c84970556 0x15ac19082370dfe 0xd741af83610e72 0x18f409c873d04be)) (q (w 0x187e2c48a4e86c3 0x1a0e2c2858b1409 0xc22345c73f04d2 0x29041308a651056) (w 0x1a2c39a8a8f0e8a 0x1cf44ef87370dfe 0x18f41b084fb0842 0x1cf412f833d06be))) (q (q (w 0x277c39b856b0272 0x10b6084842c86c3 0x4da0cdc1070335 0x110c29341378206) (w 0x14a622185288a4f 0x10c2295c4430a55 0x41c0cc44318212 0x54e08281528333)) (q (w 0x5520abc10502ad 0x40c09d4155820a 0x65e08381968277 0x14b231ec44310b5) (w 0x1104258452d8886 0x11d621f84748963 0x12ca23bc43f08ed 0x41c43044b38882)))))) (q (q (q (q (q (w 0x1a36221895e8d17 0x26c2347c109135d 0x41c53046ff86d2 0x52607e81488ffb) (w 0x9c228ac43b0a29 0x92415b4271848e 0xad612482b4856f 0x145a236c43708d9)) (q (w 0x10ec28945178876 0x60607f81808a27 0xcc2092c0fb0249 0x92c19743318496) (w 0x51e07e8146865f 0x109a093c0fb024d 0x40421244278202 0x10a60808428884b))) (q (q (w 0x170a3f9c4cd0fe5 0x3fc0c145c38466 0x20161f68a128307 0x2822415c23511ad) (w 0x92c4e3485b8492 0x2e2c9800a90c3 0x42a2c9c5a70215 0x16ac08545a78b52)) (q (w 0xffe31483fe8217 0x168a2c0c6970b01 0x19ec31745a38bd6 0x16ae33d85b08b53) (w 0x17122d8c67b0b75 0x19f430645bb8cfa 0x17ae33686308b8b 0x169a2dac66d0b69)))) (q (q (q (w 0x19b42f745a78cda 0x16de32885b68bdf 0x1692085c6510215 0x18ac2fa45a58c56) (w 0x17f631585fc8beb 0x2af2005c62b0015 0x177c2e0460d8c56 0x40e08180128b83)) (q (w 0x4a088c1110025 0x41400941098212 0x41e0838012820b 0x4a087c10f0025) (w 0x1c7400945df8e12 0x18ae39280128c53 0x4a317c6df0025 0x1c8400946318e52))) (q (q (w 0x4e34f80128ca3 0x47a007c00f023d 0x93421340118022 0x10961268424823f) (w 0x47a213c24d0851 0x10d4212411f886a 0x109e21a8426884b 0x1a3a214c43d0861)) (q (w 0x110c37f4431887a 0x19ee2c489f68cdb 0x97c19a833906c1 0x1cda1b0c73d0272) (w 0x16e42bf83210c22 0x15ac2c246118e7e 0xe241c2860c8cfb 0x18cc34bc3730d1f))))) (q (q (q (q (w 0x290444684271162 0x1cec33e858b0e8a 0xc8423c84e10e66 0xd842b58611058e) (w 0x1cd426082690272 0x1cf44ef873714e6 0x1a7e1b082590e7e 0xc4c15d897b060d)) (q (w 0x1ea36fc3fb0e6a 0x1b8407a80d5035e 0x1ff420b83d70146 0xb5c16983b9077e) (w 0x13dc24b84990556 0x35636f82590642 0xeec37080a510b5 0x1cec1e883f10772))) (q (q (w 0x156451541af8dfa 0x105c07182450aae 0x14f429c8357035e 0x2904132826d0ba2) (w 0x1cec06a84fb0842 0xb1c19086fd0e66 0x291446e880b08ce 0x22343fc85810bd2)) (q (w 0x1b7c30887ef1566 0x289a0d7c73f0686 0xc0a37fc383073a 0xaec520870984c2) (w 0x6bc27d87350842 0x22343fc86ff01aa 0x291446e8ab308ce 0x1b7c30887ef0e7e)))) (q (q (q (w 0x174429c40d58686 0x22343fc80d50a06 0x162c3a3874508ce 0x184439f867d0b12) (w 0xd0c36f82370fde 0x1a7c1b0856b0272 0x196c40440d58e72 0x125c2108682835f)) (q (w 0x125c4fa89d9057a 0xcfc15e873714e6 0x1cf42b5861101aa 0xd8412c8139046e) (w 0xa04548882481ab 0xce419e82c1020a 0x130c2c2436184be 0xd1a32dc0d50ad7))) (q (q (w 0x19f603b81070506 0x1d4341c0290205 0x11dc0a9820508ba 0x14b408a81190372) (w 0x162c412867d09f6 0x96415e865b0b12 0x236c09c873d06c2 0x130c11b842b092e)) (q (w 0x299426740d581aa 0x196e1588a5686c3 0xd941b483610829 0x160c06a842d09f2) (w 0x128c30f874686c3 0x1cf423384df0942 0x1a7e06a8741097a 0x1d1232dc4bd0cb5))))))))) (q (q (q (q (q (q (q (q (w 0x20542cd8a8f0d3e 0xd7c06a8741097a 0x1a7e39f873d04be 0x105427d830d0bba) (w 0xcd41ad835f13be 0x10b42c1836106ba 0xd8639e825f01aa 0x295236fc65b0e69)) (q (w 0x10b427c46ff8152 0xd842c2471d81aa 0x1c8611e853886c3 0x202c45f866f0aba) (w 0x299c4f24725948a 0x21429c872f0cf2 0x1c944ef85d1012e 0x140c2ee84670946))) (q (q (w 0x13e43a3874502ea 0xd842c4858b0a02 0x1d0439f84bd085a 0xc3434f472981aa) (w 0x105c2568a968d3f 0x1774233869f1016 0xd842c584fb0e8a 0xd6c1af873713be)) (q (w 0x10b4394835d066a 0x3543a0873f097a 0x15721b0c73d04be 0x1cc447681f31296) (w 0x128c2ee80bf0166 0x5d4281851f0e8e 0x27c428084f90146 0x1cf412f83610672)))) (q (q (q (w 0xd8606a8741085a 0x41a34fc5dd09fd 0x202c51b4729801e 0xd1c1be89be8ffb) (w 0x91245ac25900ee 0x27ac45a48d7841e 0xd8406a842d09f6 0x784508471d8e3a)) (q (w 0xc3418986de916b 0x1b841f880ed0836 0x2914439887b0dfe 0x13ea36fc4bd102a) (w 0x2ad24a5c34700ee 0x96439e8ac507de 0x25ae149888492bf 0x3541b0842d12bd))) (q (q (w 0x26be18984ce92bf 0xc4c41d83fb0e69 0x271e4f5841a9363 0x2b141f785dd1362) (w 0x964216873d0a02 0x1d1428180d506c2 0x1ce438e895f0706 0x27de00f809a92bf)) (q (w 0x202c4ef808513c9 0x1bfc39881910e5e 0x1a2433f8a670b3e 0x1d0439c873f097a) (w 0x17740ba85190e8e 0x1c744af842d0a02 0xfc4370894301aa 0x1d1c281874107a2))))) (q (q (q (q (w 0x35438e895f0a32 0x181c32d49e586c2 0x1cd414383fb0e6e 0x279420a830d0626) (w 0x1d0439c873f097a 0xd8421685010bba 0x99c442460781aa 0x20fc1bb832303a6)) (q (w 0x29a40c8872f06ea 0x1b0c36f883d0e62 0xe6c1d5873713be 0x5d42ee86070706) (w 0x1bf4399873b0a02 0xb1c39f84bd085a 0x3543a0873906c2 0x1c744af85190e8e))) (q (q (w 0xfc453c855e83a7 0x4640aa426787a2 0x224c336852d0406 0x1b7e0ac822e8c0f) (w 0x257e05189cb040a 0x257c1dd88790c49 0x224c30387470a3a 0x200c20a83d107e2)) (q (w 0x140c39c873d10a6 0x26bc2bf84f50642 0x1c740e982590c22 0x214a312c0d506c2) (w 0xeb24afc73d0c0e 0x257c20d80ef06fa 0x8140ac815492bf 0x281603a89e58412)))) (q (q (q (w 0x257c1cd834710a6 0x35430889af0c4a 0x74c27a836104b2 0x202c2f046258e3a) (w 0x282639e860692bf 0x284e2af87f70775 0x202c522867f11ba 0x28de4f589be944f)) (q (w 0xd82527c1ef0901 0x3545044a55946e 0x74c4e384f504b2 0xe0c31287451362) (w 0x1ce438e850314aa 0xdf44ef4a0986c2 0x1d1c133867f1016 0x1cc44e3873d1126))) (q (q (w 0x12f43a289b11412 0x1d0439c83610e7e 0x1c740e9850301aa 0x99e52a83830c4a) (w 0x1c7641e8a6906e9 0x99c1cd873713be 0xc843128a550706 0x1d0439f84bd03a6)) (q (w 0x174429e41d381aa 0x16541a385f30526 0x143c26f84fb00ee 0x194c33785030a22) (w 0x1ccc39d880b0e4a 0x23da133c4670dfa 0x18964bd830904fe 0x277c39a83430626)))))) (q (q (q (q (q (w 0x128c308826707f6 0x162c3a38745158a 0x1ce40e985830b12 0x1cfc25e842d0e7a) (w 0xb1c12c80d50e82 0x223c36141d386c2 0x2b142ba820b01de 0x13e4281873d0e8a)) (q (w 0x2534398426781c6 0x2764522887b017e 0x99c28c8a890e8e 0xb4420d84150706) (w 0x5d42ee82b905aa 0x13e428083c90146 0x1cfc25e842d13fa 0x99e1f082590e82))) (q (q (w 0x150c0e6802511ed 0x105440180ef075a 0x161427d89af0836 0x96406a842d0bba) (w 0xd1419f836107c2 0x3bc1d6454383a6 0x17562ea853a8c23 0xc4c39a82690d29)) (q (w 0x75c0df4695897a 0x25364bd8304911f 0x98413487350572 0x12f434a8a4306e6) (w 0x276418989c68d2b 0x150c33983830d2a 0xc8419f83450e6e 0x35439f874104ce)))) (q (q (q (w 0x99e1b081d307c2 0x2ab42ee89e510a5 0x144434785ac8a87 0x1cec4058725152e) (w 0x28fa339c6fd0e66 0xe0c1b946958572 0x20f43398a69082e 0x1a5439a89d904d2)) (q (w 0x119c39b8ab30a86 0x1d142518321067e 0x16242c58747158a 0x74c1f082670b06) (w 0x1cf41b08259058e 0x1d0439f84bd085a 0x1fe429e41d381aa 0xd861ae89ee84cf))) (q (q (w 0x26be27d835f0a01 0xef401f80a301c1 0x20f44398a1705e6 0x26c615884bf102a) (w 0x27be40a864b0c39 0xc0a504c4bf0562 0x13242c24a43858a 0x282452bc73514ab)) (q (w 0x1d0439c84210e8e 0x1cd2504c4fd0bba 0x29861fd89df1352 0xda41b087391412) (w 0xd8c1ef83eb06ba 0x13f41b28a6e9413 0x97c50482e70bba 0x29c606a81d30e7a))))) (q (q (q (q (w 0x128454c861d0e8d 0x108440a864b08fa 0x297a53cc2b1097e 0x191c30e4a5f85ce) (w 0xe0413082ef0c06 0x1d141868a5f0e6e 0x147c28d84150e8e 0x29c453c850306ca)) (q (w 0x12fc50787390562 0x97c504874105ce 0x108406a81d30e7a 0x29e60b084b094e3) (w 0x2a3e54c8a818ae6 0x27be3a0890113dd 0x29c60e98a7114ad 0x1cdc1c082610c31))) (q (q (w 0x12fc39c82b114be 0x1d142818735141e 0x177420a830d0a36 0x147c4d78a0906ca) (w 0x97c0e98a7109f2 0x299406a87410e7a 0x29c427c8365082a 0x74c39e825f1412)) (q (w 0xd6c537461981aa 0x1cf412f8a090c32 0x105453280d503a6 0x97c504861906b6) (w 0x186606a81d30e7a 0xfec19a8a0f0e71 0x277a52fc73513b2 0x297a537c339066a)))) (q (q (q (w 0x354504861914aa 0x186639e825f03a6 0xac42b089190c39 0xd8439c88f30842) (w 0x128c1e883df07da 0x2c41024a098e8e 0x140c2ae820b11e6 0x1774429868709fa)) (q (w 0x128c30e89ef0c96 0x1c92538c7410e8e 0x29fc2ee850308ca 0x29c421089af09f2) (w 0x1d1c25187451202 0x27bc3a34a998e82 0x117254dc5b90b12 0x1c9439784650396))) (q (q (w 0x13e42818175107e 0x174454d8421135e 0x1ce41588a990b72 0x1d144808583141e) (w 0x28243a384a30b16 0x97c30c85890e6a 0x3543a081d30e7a 0x1b8411081548397)) (q (w 0x28c1eb82050412 0x214c50b83bf0772 0x13dc30e89ef0c9a 0x2a6619087410842) (w 0x2a6441280270509 0xce419a87390562 0x1d1c2c585830e7a 0x1d040e985890e6a))))))) (q (q (q (q (q (q (w 0x1cf412f81cb01aa 0x1a042b041cb8c32 0xfb41b488f309fa 0xc1a340c74707a2) (w 0x299420b8a9b81ba 0x14042108a710556 0xaac54d4aa98bba 0x18d254dca650b06)) (q (w 0x47c2868ab98b2a 0x138437e873b0842 0x1436405867f0bc2 0x38c2868a9b14e1) (w 0x11145548a65082e 0x1d1c25186810b06 0x14362c489010e82 0x1cbc183819312f5))) (q (q (w 0x17745388a770556 0x13e427e842102ea 0x10341d283650d86 0x1d1448085830a1a) (w 0x422286c5890b16 0x2a64155830b0502 0x160c2ee89af12f6 0x1ce419e85890e8e)) (q (w 0x91219ec50d0672 0x19cc171855d0a66 0x2a6423f82af028a 0x1784251842109ee) (w 0x2054325880b0cfe 0x19ce07189010e82 0x209413084ad06e5 0x22c453284170ce6)))) (q (q (q (w 0x1ce439b833d111a 0xce41ae833506b6 0x74c0e5850d0642 0x24042c1873d04be) (w 0x16243a3858b0e8a 0x297a0e5c61901aa 0xcf63a087351412 0xd8c1ef89a913bd)) (q (w 0xa0453283088a1b 0x277c41a897b11ee 0x26a2339c58303a6 0xcf428686730726) (w 0x18642c481cb14de 0x1cf412f81d301aa 0xcf643c89388397 0x2a42b0887d0779))) (q (q (w 0x2092286c21507ae 0x182421082ef04c2 0x12fc39e883d13de 0x23408446198e82) (w 0x2212340c0930ce7 0x299420d493988d6 0x20ce41984de9413 0x168252fc3211581)) (q (w 0x181c47984fd0642 0x35439e83d107e2 0x29be2a981cb04b2 0xac45378ab30c6d) (w 0x128c429858b0bba 0x3543a081cb146e 0x13f4502897a94df 0x1cf41698607060e))))) (q (q (q (q (w 0x181e189825901aa 0x28141a3897b11c5 0x1cd418986071552 0x160c2c5885314de) (w 0x74c06a85dd146e 0x154c1d781cb04b2 0x240c210847c8c0f 0x1584190867f158a)) (q (w 0xf441f888f30b42 0x238e2a982590e7a 0x162c2518ab30c6e 0x72c25f82b1146e) (w 0x29aa31bc0d50e82 0x154c1e883f111e6 0x23cc1eb8a6a94df 0x105c55885530dc2))) (q (q (w 0xc4c48084a314de 0x72c30386370e6a 0x1b82303c0d50e82 0x1084546441f883e) (w 0x29be25188e28c6f 0x156c21085030d3d 0x128c32388bf0c3a 0xc4413588608d3f)) (q (w 0x1a7c30182f305ee 0x28c05380e1007e 0x1cec1dc83bd0642 0xd1a301c2b10dfa) (w 0x140c54184f900ee 0x15842ad8421028a 0x192c33f861d0902 0x180c34fc62310f2)))) (q (q (q (w 0xebc16382590e6e 0x10141e882b10946 0x238a301c3f10dc2 0x181c0e586030736) (w 0x1cd415884a31202 0x1d040e985850992 0x1084538460381aa 0xeb403e8347158a)) (q (w 0x72c12c80d50e7a 0x108428048e38aa6 0xee42ee832114e2 0xf5c3a082b10aa6) (w 0x24041d782590d3e 0x1cd415883d70396 0x128c0e985850992 0x1a7e2dc80d50e82))) (q (q (w 0x34c03481b700f5 0x2c442940d3819e 0x3b41d581b781a6 0x238c1ce81b694e3) (w 0x3b420d82dd14e2 0xac4301869f0dc2 0x1d042c284c90e6a 0xebc0e5825903a6)) (q (w 0xd1a0dbc0d50c0e 0x180e4298a050b72 0x14b408c81551439 0x214c2ee860309fa) (w 0x96406a81b70b16 0x6de2a983af0396 0xfc418d80f70835 0x180e37086a10bbb)))))) (q (q (q (q (q (w 0x278c05181451395 0x240c50883bd0902 0x1a2433f85e910f2 0x1b0c10d80e50ac2) (w 0x1cc41eb8a6f0756 0x18543a084a30a1a 0x6dc48086070396 0x1d0415889eb01aa)) (q (w 0x295c0e5860301aa 0x215c27e450d83a6 0x156c10885030e62 0xdcc19083b50ac2) (w 0x1cd4181823b04c2 0x2112301c2ab0562 0x108456288250642 0x29a4301861d0d3f))) (q (q (w 0x291441e8647117e 0x128c2a9873d0e6e 0x211604788f68c07 0x162c20687ff0c05) (w 0x9640e9850d0b06 0x240430383830396 0x6de0db80d50e82 0x1436008800f11ed)) (q (w 0x30a301c32109f9 0x2acc0e54607801a 0x72c1f789c711c7 0x6de0db87470b12) (w 0x29aa4dec1751379 0x278e3a089010946 0x23ea2a1c0d50a85 0xf8420a841b04b2)))) (q (q (q (w 0x72c0db873911c6 0x193c45286e091f7 0x1084071861d1562 0x1d0439e8747158a) (w 0x140c10588a8940b 0xb54502861f0aea 0x1b0c1e481e10556 0xe0c47d839d067e)) (q (w 0x1cf420d841501c6 0x150c1f0825901aa 0x1d140e581b70e72 0xd415a461f91c6) (w 0x47c188847d08fe 0x165431a85ff0be6 0x77c1ec853309be 0x23cc50885610aba))) (q (q (w 0x1bf4399873b0dc2 0x157215ac7470946 0x11fc0a282e3139a 0x1cd421084f704c6) (w 0xdcc1308303104a 0x1cec39e83c90642 0x128c3a286fd0e66 0xaac34f89ee8a67)) (q (w 0x191c39b873d0a66 0x20f45348a45117e 0x14ce48087410e8e 0x1b0c07180f50569) (w 0x14cc1c1838d082e 0x191c45f85e10ca6 0x138439b8a451016 0xb1c12c81d3088a))))) (q (q (q (q (w 0x6dc39c854307c2 0x160c47187450396 0x1d0430f85891202 0x2e439842b581aa) (w 0x284412286e10422 0x17fe07288128a67 0x27ba299c1e10a66 0x2b14155869f8842)) (q (w 0x1d1c15a833f0792 0x35439e861f0b12 0x1ce42a183e104b2 0xf2a06ac1cb036e) (w 0xf844e342b58642 0xf222a1c58b1566 0x150c06a461f85a2 0x3560e581b70e72))) (q (q (w 0x9f4184808f12f5 0xfec39a84c90626 0x27620dbc73913be 0xb4418983c9067e) (w 0xd144bd454387c2 0x132415c83070792 0x2f447e481393b2 0x150c409833f13fa)) (q (w 0x72c06a81b707c2 0x98417740d583a6 0x78404186c2836f 0x202c3fc88030a72) (w 0x23cc2af867f0d0a 0x14141f6874707a2 0x97c1f587470e86 0x119c3f780d50e7a)))) (q (q (q (w 0x29f442241cb8e7e 0xd8c0e581d393be 0x1cf412f83df06ba 0x150e2f482448397) (w 0x912409c87d0775 0x1d12422c5b90ba2 0x21f41dc41cb8396 0x1cd425182b10ab6)) (q (w 0x21f626184c90e82 0x1612471c67f0abd 0x12ec40548fb90fa 0x26a439a85b9139b) (w 0x23ec1948a058e6e 0xf44479855f0cfe 0x134429c4a578e8e 0xd8c2038a5694d7))) (q (q (w 0xf7c39c835d07da 0x3543a187450a0a 0x1cf412f83eb0e8e 0x211439b4a578396) (w 0x1a242f488fb0652 0x107407188f30abe 0xde2422c7470a0a 0x13ac210882504c2)) (q (w 0x2434502873d0652 0x23cc2af867f1166 0x14141e888450b06 0x1d1c06a87430e8a) (w 0xfb41ae836314ae 0x97c1f583df0e72 0x1ce2422c1cb0e7a 0x72c42288fb94c2)))))))) (q (q (q (q (q (q (q (w 0x97c1ef835d06c6 0xd8c4d241cb8e7a 0x162c39e825f06d2 0xac42d048458396) (w 0x1d0439a85a18946 0x23cc2c284c30992 0x115c2c24a058652 0x1d1a22bc7370702)) (q (w 0x162c22b858b140a 0xd8c1e888450a92 0xfb41b4835d07d6 0x1cf412f83df0e72) (w 0x72c2c580d50e86 0x277c47d8a8688af 0xd741ef836308ae 0x72c39e825f06d2))) (q (q (w 0x115e4af82448397 0x85405488130abd 0x1bfc27383ba9027 0x20c417748458abe) (w 0x13ba418c4bb09be 0x2914513892b02ea 0x574300883091f7 0x9a456384a10966)) (q (w 0x1cd439f842f08ce 0x18cc13086968c03 0x13ac2108425104a 0x291441e892b14d2) (w 0x29945364697888a 0x20c60e584150832 0x2b22502cabb1005 0x281440586970cfe)))) (q (q (q (w 0x1cf439a86010976 0x11e41d787330e76 0x1d1c28285830652 0x1d1406a87430b12) (w 0x72c20b8a65061a 0xe02300c9eb1062 0xc841da81b7836e 0x574171855c8d2f)) (q (w 0x108456384a10966 0xebc27784eb02ea 0x24e429c42e38e8e 0x156c2e88219094e) (w 0x182417186970abe 0x20f4337867f1256 0x12ec502880b148a 0x1bf4399873b0e6a))) (q (q (w 0x160c39e825f069a 0x1d0c2c487470a0a 0x72c20b830d01aa 0x24e60ae84b28d2f) (w 0x295e24b8a27893e 0x72c20b8a650d2d 0x1d1441886010e6e 0x1a5e5088a8a8c03)) (q (w 0x3e42f488b50d85 0x86c2af86a10d12 0x22d6071850507ae 0x27ac3004a619516) (w 0x29b6412873e8c03 0x1cfa537c1cb0831 0x119c5328a7194fe 0x160c502872508ca))))) (q (q (q (q (w 0x1d0c2c487470a0a 0x1862541c74501aa 0x299439f87350562 0x2a0c2dc872508ce) (w 0x10a40e58417061a 0x1d0c28285831202 0x1d1c251874501aa 0x18043a088310b12)) (q (w 0x128426f45b993d6 0x185c3a3859b0ade 0x9a40d783730a0a 0x84081460188ce) (w 0x1cfc30087348c33 0x5844b284c3098a 0x14143a385730ade 0x161418681e10baa))) (q (q (w 0xe0c0e5857d0836 0xca41d286c306ca 0x1cf412f83930e6e 0x1c72300c0d50e86) (w 0x72c20d8aa70652 0x97c1c987370706 0x180406a87430e7a 0x78428285d48c03)) (q (w 0x1d1430085890e8e 0xca41d286c30706 0x97c2dc83930e6e 0x16e606a87430e7a) (w 0x14ea2eac1db0ba9 0x14141eb821b0b32 0x180625a85848b33 0x13aa2dcc9eb0b71)))) (q (q (q (w 0x18dc29b49658a06 0x255c29d463789d6 0x22cc2f4866f048a 0x192c30b461b8c36) (w 0x9a4211837308fa 0x23da541c3290562 0xf2c19d8a878126 0x1cf412f8803155a)) (q (w 0x241430e4a8b8396 0x241628284231012 0x2a2e2dc8a8b0e71 0x23da546c95f0a65) (w 0x2a6e53e8a9980da 0x2aa61998aa78796 0x73403680870205 0x5d450181cf127e))) (q (q (w 0x108427584ed06de 0x984134873f104a 0xaac54682ef0d86 0x141439e83c90796) (w 0x20f4304888d0cc6 0x1cba556c7450976 0x1cc447b817d010e 0x125c3a04abd8172)) (q (w 0x23cc2ae84a10946 0x2af63a383c7157a 0x1cf4130826914d9 0xf3455e86c294db) (w 0xbbc1b982ab071a 0x13bc275842114da 0x182455683210676 0x20f433f88b10cc6)))))) (q (q (q (q (q (w 0x1cd425d880b111a 0x1d1c282873d04be 0x23da536c30d0e8a 0x25ec1858aad804e) (w 0x2af61e3833b0b06 0x16242c18a6514d9 0x3543a18a8b1062 0x16e439c81cb082e)) (q (w 0x1b8454a8a1094db 0x12ec40585e11562 0x2962560c0e30e8a 0xf2c4118901151a) (w 0x294e1e38a5294b3 0x1d0448084a31491 0x294c1e682bf1493 0x296419d8ab111e6))) (q (q (w 0x29b42098ac10e6a 0x1d1c2828aa90e6e 0x97c41885830b12 0x1d0c3a281cb0e7a) (w 0x2a2c2dc873901aa 0x82c2ff84569063 0x78454687470cf6 0xf2c39a84bb0bff)) (q (w 0x208c48085fe94b3 0x1b0c2ffc3cb14b2 0x20c41ad83a506ca 0x97c2dc87391516) (w 0x16e63a281cb0e7a 0x277c0e9833711f9 0x299455489d883a7 0x2a7a19bc41503a6)))) (q (q (q (w 0x1a242f4853314ca 0x1d0447984a30aba 0x15fc1e586910166 0x382418c9d90e8e) (w 0x23f619d897b157a 0x23f42098aad0611 0x1414418833b12f6 0x1624554874713b2)) (q (w 0x1d0c0e983370b06 0xcde50489d883a7 0x240c3a3896f08f9 0x22a427285e10a0a) (w 0x7841078925048a 0x1d0c3a2833701c6 0xaac2bd857f01aa 0x160c206892e866f))) (q (q (w 0x1cc44bd86e1066e 0x2f4059874111ee 0x1a4436180a3017e 0x277c4ec83c90796) (w 0xe4c1ad83a506ca 0x3542dc81d30706 0x1d140e5873d04be 0x74e1eb88128397)) (q (w 0x22a219bc4a71109 0x137a209c1e10422 0x162c53745b98946 0x1cf412f81cb0746) (w 0x204e18f84148d23 0x1a42418c3290e6d 0x2a042b7469193d6 0x295a4b7c52311fb))))) (q (q (q (q (w 0x2a44224a09857e 0x28dc348484587ae 0x295e5598690946f 0x6ba52cc1b90a51) (w 0xca443e873f04d2 0x22fc54241af8a0a 0x130c39f88090ce2 0xf441f885050aa6)) (q (w 0x21f63a187450b0a 0x156c34287f91021 0x1b0c43e87410946 0x1cd40d78737073a) (w 0x1d143a185050706 0x1ce430a83d10b0a 0x6be51b80d50d22 0x161420d82db1289))) (q (q (w 0x1cf40d7874707de 0x6be348825901aa 0x18da30ac1e11405 0x12ec44686630ff2) (w 0x15d231bc7351076 0x1432408c56f14b2 0xac4503450d8e7a 0x64138487d897e)) (q (w 0x9c628485ac8033 0xee24a2c3b509d5 0xaac1dc4a078642 0x10ac2618321092e) (w 0x51446d4a598272 0x274e1b189d294cb 0x1c41a54a6d9022 0x9e422d4a6f8702)))) (q (q (q (w 0x2a2e1298ac69503 0x66179801905dd 0x296254fc4c31001 0xebc261842b1516) (w 0x2a2e2158ac494b3 0x125a554c26b06ed 0x2af62618aad8856 0x61e0c3852109f5)) (q (w 0x2b0616682cb05dd 0x13b42758067065d 0xada565c90d1593 0xbe17a82ef005e) (w 0xade16782cb08f9 0x190a167c33f154d 0x9e41c046438b2a 0x2a2c12a8138954f))) (q (q (w 0x14144a14acd8e7a 0x57412984b2959f 0x10ac556849f046e 0xa7422e42378986) (w 0x13d41024ad188c6 0xb4c5634ad38ae6 0x66256ac42b155a 0x62c27d4ad7835a)) (q (w 0x1d41a445218a42 0xaf45288ad9879a 0x1a8256dc25907c2 0x2b7e20a8add863a) (w 0x118449f81351531 0x280429b84c308ca 0x1fe41e585051076 0x2b863a284bb111a))))))) (q (q (q (w 0x13bc212817b1571 0xbbc134836f09d6 0xe0c1c686c30be2 0x12ec28286fd0e76) (w 0x2b8413d8a9882f7 0x198c304817b1076 0xaac25d888d107a 0x141439b83cb0792)) (q (w 0xdbe0e584790e8a 0x17c62af89cd0cfd 0xf441f286e1042a 0xdd24e6c7450a0a) (w 0x22c4331860902f6 0xaac25d888d107a 0xc841a48075079a 0x72c12a89cd06de))) (q (q (w 0x1d1c3a1873715b6 0x105a0bdc4790e8a 0x160c31b83831566 0xb9c3488ab1035e) (w 0x1ce419487450a0a 0x160c171436f8e6e 0x291433188bf139e 0xdbc12984bb111a)) (q (w 0x2ac43a3850505ce 0x1d1439b87390652 0x14140e982e38dc2 0x1cdc39c83290e8e) (w 0x36f8e8a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048975366),(7,1026919682631073927),(8,1026919682631073939),(9,9799073926),(12,55501881161928667857851224503502848072),(23,55501962291568291390370549320192196678),(105,66498742218954119836795020),(106,16309092526),(129,11208376454),(130,11476811910),(131,12013682822),(132,15234908294),(133,220458792681506),(134,11342594182),(135,11611029638),(136,12147900550),(143,194621209362531),(146,161631833481222),(147,161635054706694),(155,819750800968704134),(156,1094503916161794222),(157,1035927981128999046),(163,163831125205002),(164,163834346430474),(169,102266259734699),(170,128654538801323),(171,128655344107691),(189,343045836833100325661894607677040961765435),(192,11289668611578937106450),(193,4206308038458818846738),(194,34458075469069042502090770),(195,1139544311555612853),(203,837769598330101906),(204,1089971177462849682),(205,1089973376486105234),(215,633900261558639075380627243102),(219,6774859662704140138122055929946186),(229,136353133691054),(233,37783211930970660580843549),(251,33248928306543775545901082),(283,9298253517067185111214),(285,1071971074416656519),(296,12765845008632473411666),(307,1896081970556502072),(311,33248928306544325905760282),(312,14905514211441378099234),(323,8486475169637500305608),(346,120960977158227),(347,13355938164155175641165),(359,8966108532151884112046),(369,2810231494173379132890504383766952462122467356),(394,9482612856018315649166),(407,12470404365078758055954),(408,12470512453668838203410),(411,309517956739656724067249455138),(414,1562817797355700284),(432,133605831188693),(439,2810231494173379132890504383766952462122467387),(459,1026940026482163865),(464,119856364732494),(494,247616118703174372530829410332),(499,1139536064883155144),(511,1765463286772056142),(521,309521584107429387213960642585),(527,9445723876416245342236),(530,194620672491619),(531,194621209395299),(532,16242262243),(534,15705358563),(535,16242229475),(536,16040878255),(555,4058707068669961633824),(566,1621361843598311496),(570,128108541313192),(571,136355079848104),(598,783714853969403991),(600,130307833036972),(601,138554371571884),(643,13872496542212319518776),(646,98967724851368),(649,13724918087124272185396),(650,13724936101522781667380),(651,13724936103172250435636),(656,1139544311555645621),(659,1135043461982863572),(660,1117027414004367540),(661,1135041812513849524),(662,1135043461982617780),(665,792347820251432341203518472217),(673,1950092727538876448),(693,17181794535),(704,237501894344766),(710,14351864145614343323654),(711,71939572733228475556675718),(712,963869287847886934),(713,213311967100962),(714,224856839192610),(715,1670869550373462066),(716,37783396492986990253768733),(717,3481969),(718,2810167),(719,3547451),(720,309517352055422027111600873532),(721,3547421),(722,3318049),(723,218259769425954),(724,3187043),(725,3186983),(726,222108060123170),(727,2072814),(728,3186987),(730,3252519),(731,3285287),(732,13577366648683972329552),(733,3219763),(736,3350827),(737,1396182408629731366),(738,3219795),(740,3383607),(741,309521584070567438007627341874),(742,3449143),(744,118209177919545),(745,3383611),(746,299616551824215101230518034457),(748,267427390867306544109615136794),(749,2842939),(750,140751246958737),(751,9798991939),(756,3547457),(757,3252579),(758,1139547611231781084),(759,14647165200672710262850),(760,37783211930971210135355452),(761,15052993570294320398402),(762,3318087),(764,2028463814962558657141726528421898),(766,3318091),(767,4949452703104730190868852179976217),(768,2097263),(769,134156727500883),(770,2810191),(771,981886983818403975),(772,3514703),(773,3187027),(774,14942313105852063088706),(776,9150562459341049888929),(778,309521584070634995852476137497),(780,11208376463),(781,6957500395825312273116320630243360),(782,1630371791766306890),(783,990912328639324365),(786,8781618567368733474962),(787,8781695141208057634991),(788,126453636186214),(789,133050705952882),(790,119861130461395),(791,85771705958428),(792,136349240836216),(797,1058466323251216591),(798,1135043461982617785),(801,198468560125986),(802,15237506060223909740586),(803,3416427),(805,3481963),(808,128652659441770),(810,37783212003037601944272976),(812,77380440005868694613459113),(813,826976288808761382545797021775),(815,3121523),(816,3039591),(817,3449203),(822,136355885326525),(825,15235211398),(826,124528657363032060067741788),(829,139104597270716),(830,8523377663334973759667),(832,1859767),(833,13356032146),(837,837771247731761298),(838,1117027414004408500),(839,122408203798455938494070850),(840,13691846830),(841,11806461176817912094745),(842,589328980015106640997672132808),(843,96720485761256248545050656),(847,70730536052960331804786750),(864,83572682702872),(879,1135011022027186332),(895,94905288935628472513347613),(897,100065357119542),(899,102264380375098),(900,1071971074416656455),(902,113259496652878),(904,14315123807345938333762),(906,119856566419546),(908,15369126022),(910,4058707082965424947262),(912,1693419988130267197),(914,309521584107528491697550639166),(916,8412526043962317013138),(918,1135006073687965820),(1009,1094495120471548102),(1010,15436726383),(1011,1612349146718330947),(1012,1612349146718330915),(1013,1026940026280878284),(1014,1071970524325290126),(1015,15436464239),(1016,3383655),(1017,932357836364963985),(1018,33248928441669358700707866),(1019,102816283074587),(1020,3449209),(1021,3088705),(1022,36574064790961193207971896),(1023,1761454),(1024,8966189605742343676102),(1025,12215238719),(1026,1153040266158522525),(1027,13892706439),(1028,1693419988130259032),(1029,227056533880894),(1030,207265324580926),(1031,1117021357562339383),(1032,77380587624863328548651220),(1033,77379369995619482285441168),(1034,233103847833662),(1035,4464634540025912688710),(1036,3481959),(1037,15680227915243555700774),(1038,140753394925773),(1039,4464634540025644253246),(1040,1855549574715605048),(1041,1058466873409683663),(1042,74962182506742967994745030),(1043,1094495670428688586),(1044,1071971074416623751),(1045,2213875031463086571546),(1046,1026940026280878283),(1047,71939498959765728715653262),(1048,963865985487167571),(1049,4058770142156770902078),(1050,120960977617043),(1051,8781708627814261244046),(1052,1094478076094898346),(1053,69519654639778161364762686),(1054,235302871089214),(1055,4058707068669693190194),(1056,136353334550648),(1057,1116978477548412987),(1058,517286693199630297392364062807907637878813),(1059,10738622606),(1060,133603280773267),(1061,130855776673958),(1062,12483739711),(1063,77681896602935217295507598),(1064,1049439330438029478),(1065,12483674175),(1066,9482671416007141482631),(1067,133603213598854),(1068,1157538916976435342),(1069,2028466290842674116885172300431366),(1070,14020088512500382261301),(1071,1121529913046130869),(1072,2028466291749516060052333485178886),(1073,1153060609203740843),(1074,37782437010074333683646490),(1075,9445759907415308107930),(1076,1139547611231568050),(1077,1153035867306328217),(1078,113811198836890),(1079,117657543163990),(1080,1855549573910167608),(1081,3481935),(1082,9445854496202495033497),(1083,1715905546915610656),(1084,3383643),(1085,3416379),(1086,32342234076958386819817534),(1087,1135026967227105375),(1088,138548264091772),(1089,837755852756664378),(1090,30226244885683271100694562),(1091,1026942225773895887),(1092,1139536064547512480),(1093,1040449725382910154),(1094,230904824578110),(1095,1396149973036711961),(1096,1139536063943147673),(1097,139103523545288),(1098,1139531116141191322),(1099,119861129502799),(1100,9335016359588489060443),(1101,1153060608197214364),(1102,125358554357967),(1103,981902378725531702),(1104,125908712865887),(1105,954875284611547270),(1106,15975443351874511831069),(1107,963855541401804879),(1108,36574286084318489246892064),(1109,2629943),(1110,1445689569004937254),(1111,140754468774108),(1112,3449175),(1113,3383639),(1114,430851797547782841699502899229),(1115,1508757558121914438),(1116,1117010361103884343),(1117,1117010367546572857),(1118,9187514494833246453960),(1119,3416445),(1120,140754468774076),(1121,9445872513350522044600),(1122,16309330098),(1123,102814740168794),(1124,1071985916481233062),(1125,100065357119551),(1126,842273196279382079),(1127,8781713157803979792559),(1128,17181565103),(1129,11621728020403931463718),(1130,11474154070013546741786),(1131,11806195462790361382941),(1132,1139547611231699122),(1133,1094504467595583658),(1134,3416411),(1135,2842967),(1136,1094503917571162290),(1137,1855551773738762300),(1138,9445872513350522175704),(1139,8781690611216728539278),(1140,8486484121853924925523),(1141,8929260079443331440723),(1142,138548934582331),(1143,1035930179346415677),(1144,1089973374874959933),(1145,138550143320125),(1146,13208413752811003101222),(1147,11678138502),(1148,16309330130),(1149,31073239989909714778158712970550067262),(1150,9445872510601139028172),(1151,140754200338616),(1152,15704899695),(1153,3383659),(1154,37783396492995787353686090),(1155,309521583775455566025487679544),(1156,8781690624962771140743),(1157,1634873192974450744),(1158,3383667),(1159,1711436585058926652),(1160,1445724207044067388),(1161,37782879880554190159151136),(1162,37783211921947516931080224),(1163,37783211921947516662448157),(1164,3121515),(1165,3039601),(1166,3121529),(1167,37783396497499936804012088),(1168,1071959527396843662),(1169,120409073909902),(1170,28714165183877209697525786),(1171,2028448957264014187361744988487686),(1172,30225580694789332557447174),(1173,3416435),(1174,140751784247456),(1175,1071971074416164999),(1176,36574064795464792835342361),(1177,13651153631026661179442),(1178,1711436585663029308),(1179,1711436585663029307),(1180,138554371571883),(1181,1441255788768591904),(1182,136349642858551),(1183,100067236061241),(1184,120960977617083),(1185,1711436585663029340),(1186,111829918476946138735534155),(1187,14020088512500852293692),(1188,1117005962520502327),(1189,73753441132045579415355603),(1190,936862535504150674),(1191,8781708645408595034254),(1192,309521584070567438007828676663),(1193,1693419987257720888),(1194,1071966124466356359),(1195,1153060607592669245),(1196,284754923200821343185275166746),(1197,34231393805919915317557137914024165402),(1198,13651108582383788974135),(1199,176478999003198),(1200,2287666511907643605024),(1201,8154447284909110681770),(1202,1666466560019808338),(1203,990912328639144083),(1204,1071960626908471438),(1205,247614909555980318217855205410),(1206,94904919870141509616984090),(1207,77380587629362529055711436),(1208,15975159623998677336106),(1209,13892960399),(1210,1695887),(1211,9298086821201158496334),(1212,9445759906865351352480),(1213,13892731023),(1214,73450324125320197769986182),(1215,3449191),(1216,1026942225773920456),(1217,1026942225639637192),(1218,114363102478511),(1219,1103507267595632840),(1220,125358889951436),(1221,140752254009501),(1222,136904500256972),(1223,1116994424494465176),(1224,1026942225236984008),(1225,633901471628318969762189869268),(1226,851282596168302748),(1227,125359158419656),(1228,13872496542762007986201),(1229,15973621921),(1230,141302076489870),(1231,7969961829225159319755),(1232,1153058408300879929),(1233,833265998635532440),(1234,77380440032889742756085960),(1235,15680227917992938782762),(1236,1040450275608510671),(1237,113813011087535),(1238,125908712800351),(1239,133605831123122),(1240,396173154805398646354405351486),(1241,1117012568180719711),(1242,981897978263421023),(1243,76171514204272862397399252),(1244,981897980679020598),(1245,981897978665754648),(1246,134156726853683),(1247,140751985549472),(1248,9445849976108381110424),(1249,119861130412127),(1250,125908444364895),(1251,140752254009518),(1252,963883579753939039),(1253,1094477526070542490),(1255,140752253952160),(1256,1153060607526248608),(1257,1153060608667230421),(1258,1053959974374162527),(1259,117661569777759),(1260,117661570023519),(1261,8043744272225300602907),(1262,1035947775424774239),(1263,119861130149983),(1264,981902376712265752),(1265,70728580477395094286614588),(1266,1053945129088696474),(1267,10335953038),(1268,963886330949075078),(1269,1425569),(1270,1058466873409642650),(1271,70728580477397293444186174),(1272,1094498968963555482),(1273,1058466322915647686),(1274,601709891860405387407429132359),(1275,963870386017157263),(1276,9445854496201354322089),(1277,1153058410180837545),(1278,120410617782426),(1279,1094498968359362743),(1280,36574286183415275114184760),(1281,309521584070634995852476137528),(1282,1425471),(1283,12766097210211606159434),(1284,76171108344370895697600716),(1285,1099011915513651410),(1286,9445872510600199250093),(1287,8634067138824709456076),(1288,11806479191216153165853),(1289,63145347976549743944811082590192361554),(1290,120409141239986),(1291,3514715),(1292,125358889861273),(1293,16712032487),(1294,134702725243050),(1295,68916704768358342830153928),(1296,113811198918798),(1297,1157529020164047004),(1298,17181794511),(1299,76171108353383043224404170),(1300,1071971074416623761),(1301,68457777351548898939083333834094690338),(1302,1099011914909311159),(1303,120407261945998),(1304,118211594469465),(1305,846774598158729274),(1306,11678261401),(1307,140751985508526),(1308,36573806496008466025988152),(1309,13208413752811003330630),(1310,170428060852274),(1311,71939572733229025648525512),(1312,69519654639768265759965246),(1313,71939720325196013834436806),(1314,228705801322558),(1315,1715937986267111512),(1316,70728580477407189048737852),(1317,209464347836478),(1318,37783212003037601273184318),(1319,896301837887633367096686501915),(1320,129207314825421),(1321,589325655173927773438353825938),(1322,17181761743),(1323,14027391150),(1324,57494040027610030316928122996459798619),(1325,75264598424583762018476232),(1326,100953017172291988040007750),(1327,134156726853715),(1328,52594213567844585168396350),(1329,102266259349565),(1330,1094504467595583531),(1331,3547447),(1332,3514711),(1333,13872496542763619033144),(1334,77380587624863328548651225),(1335,8929206035155875692742),(1336,589329584736270864244211564646),(1337,71032878431571747421151432),(1338,589329584920792352575284904135),(1339,36574064750411202160902169),(1340,130307833036989),(1341,1657439569220305000),(1342,118761685926023),(1343,71939646596776410226475208),(1344,8781695141208057897161),(1345,19109883771891958408508358980631453775),(1346,114857250806115026670092380),(1347,12282347666),(1348,136903963369680),(1349,623996742166823858302160109778),(1350,4442278553183874876261455194734617),(1351,77380587606844530918858956),(1352,2040046),(1353,95668317331480),(1354,95668317134905),(1355,15200900831590640058456),(1357,972895731106300059),(1358,502641438866647457640632434748),(1359,1094503917638443206),(1360,8781690634858375987335),(1361,1657452763359838288),(1362,33248928306544325905694746),(1363,1040450275608510665),(1364,12617996333166656872455),(1365,4665385048547362023869695761440830),(1366,8966189606292300816586),(1367,1711502556964552764),(1368,11678261405),(1369,14027432110),(1370,1153042465383096494),(1371,8486470664938361307336),(1372,195170025242658),(1373,1499310),(1374,1094504467595583690),(1375,95667713155129),(1376,100949364644907249755070534),(1377,139104060407996),(1378,76171477315282266889027794),(1379,71939794188743398680805580),(1380,916177787583101432530488442964),(1381,1022640630961644136171813126228),(1382,76171477315286115515252910),(1383,14020088512500852416604),(1384,1071983720075436198),(1385,633901773638313853795610091674),(1386,601710798886883559748635672782),(1387,1089975025887764626),(1388,73148129640483477639553226),(1389,1090000317138518221),(1390,14027399342),(1391,1153042465383063726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457765,get4 s2457765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc1dd81ed0abd 0x291433188dd117e 0xdbc1e884bb111a 0x1cdc0bd87390652) (w 0x1d143a387430a0a 0x1d0c282893682f7 0x12fc52288bf0e8a 0x1cc43a3817b0e82)) (q (w 0x84454a824482f7 0x116a1b7c74501c6 0xdcc215846504c2 0xe141a8883b0a6e) (w 0x15742af84a707ba 0x35414587330e76 0x119422d873e8c6f 0x9844fa893784d2))) (q (q (w 0xf741878ac109be 0x954399873b0aaa 0x12ec1d780d50516 0x155626c853887bb) (w 0xf642f9859503be 0x15742af8637094e 0xa2c37e87330e76 0xf6c442463781aa)) (q (w 0x143c19b856107ba 0x160c10886370a22 0x18242cd836f139e 0x17a445887f9117e) (w 0x2234522883d102a 0x1ccc39d84bb0b02 0xa2c39b87450dfa 0x24da1eec3af01aa)))) (q (q (q (w 0x2b0426f842104c2 0x221425f830f056e 0x8444f1855d06b2 0x128c4e7885d0b06) (w 0x22fc304859b06de 0x20f440a85e90c8e 0x1d0425f8581148a 0x1bf4399873b07ba)) (q (w 0x35414587370e8a 0xf76555873e86df 0x18de288850f066d 0x22fc49bc5610abe) (w 0x1b8410a84bb148a 0x1cec1b783d107ca 0x1d1c3a286fd0e66 0x5ec06a828b0e62))) (q (q (w 0x27361908ac486df 0x2b34503c2ab140d 0xab43474a95846e 0x2b1419083730772) (w 0x9a421084270c66 0x11e454a873f07ba 0x1d14399873b0e7a 0x35412a84e10e6e)) (q (w 0x22c41b7873902f6 0x12ec52288dd111a 0x128c52783bc9533 0x2a643a089e30562) (w 0xdbc39c87310e8e 0x12ec522864711ba 0xf741608236949f 0x1d141738479084e))))) (q (q (q (q (w 0x18cc12984e10e6e 0x1ccc39d83d30c1a 0x1ce43a38a4f07aa 0x5ec06a828b06de) (w 0x128c42e85ac9533 0x1d1437e8a990e82 0x12ec52288bf0e62 0x1ccc39d83d30c1a)) (q (w 0x1ce43a38a4f07aa 0x5ec06a828b06de 0xdbe21089cc82f7 0x10541d680f511e5) (w 0x3041a449cd8836 0x273416883c9079a 0x2b6c3a084a30aba 0x1d1c3a1850507c2))) (q (q (w 0x273634882590e8a 0x27340d78611146d 0x5ec173869104b2 0x6be25d8a45117e) (w 0x27361e883e51509 0x1b0c1ba83210bfd 0x22c420a83830752 0x291445f89cd111a)) (q (w 0x1cdc56e87470a0a 0x29843a245ff8e86 0x273c1e88a12949f 0xca42778175149e) (w 0x95429385ff0e72 0x198c0bd8737035e 0x291445f88dd111a 0x1d1c3a185050976)))) (q (q (q (w 0x119c53841af8e8a 0x10a4251872508ca 0x149e3a185050e82 0x23ec1e883d705c5) (w 0x149c56d87390652 0x5ec39b82e70d22 0x1d1c3a185050976 0x6be0d785830e8a)) (q (w 0xea4171cabf1405 0xe3430a45278706 0x185656e84168bff 0x17fc3618a350a4e) (w 0x273425d87450e6e 0x141425d8a45117e 0x6bc3a287470e86 0x23ec1e88614939b))) (q (q (w 0x28d44e687390652 0x6bc29385ff0d86 0x1d1c3a287430a0a 0x6be25d817b0e6e) (w 0x17a43a281e10d2d 0x1b0c07184bb0b02 0x1d1c4e78adf0752 0x1a4a293c1af01aa)) (q (w 0x1b0c2ffc6e111e6 0x17a43a2841d0752 0x6bc06a84bb0b02 0x35456e852707ca) (w 0x17fc5494693835e 0xf9434986978d42 0x12ec2c085e90e8a 0x16a408f46938a4e)))))) (q (q (q (q (q (w 0x1d04158859313de 0x119c288873f152a 0x1b0c0f0853d1402 0x1bf439d83830752) (w 0x22343fc87470e8a 0x138425d8a4511ba 0x2b7420e48fb81aa 0x284e06a88fb139b)) (q (w 0x284a51aca9f0e7d 0x1ce40d7852707a2 0x1a4c1fb8ab10d26 0x35412a82530a4e) (w 0x1a7c22d4527835e 0x119c155873f153e 0x784299853d079a 0xea414d82a50d86))) (q (q (w 0x352299c0d50706 0x1444442469395ba 0x23ec50083d507a6 0x14cc361873903c2) (w 0x1cec20b83830752 0x1d1c3a286fd0e66 0x22343fc85810bd2 0x14ce06a828b0976)) (q (w 0xac443e836f0c39 0xdbe25d8a450c8e 0x127c563814f0965 0x2a541ee82c10842) (w 0xf9439c836f0e82 0x1cf41e8893711e6 0xb9c37e87330e76 0x237439b87470e8a)))) (q (q (q (w 0x5ec25d8a45117e 0x354145825504a6 0x5ee2938583035e 0x14cc1eecab10d2d) (w 0x149c2c1869302f6 0x16042f48745035e 0xf04545417b8976 0x137a0d7c73d046e)) (q (w 0x1b0a293c30f094e 0x1064433839d151a 0xb6c20b45338e7a 0x1b0c210839d092e) (w 0xf341908a8d09d6 0x198c28282bd14a2 0x14ce2998583111a 0x185234bc42109d5))) (q (q (w 0xf7429981cb1312 0x1cf425d85810bd2 0x1d143a3874302f6 0xe0c1ce82e28a67) (w 0xf34155801885c7 0x1cc42d680b90bea 0x864233846b061a 0x1c9420b821111e6)) (q (w 0xb8c25183dd0aba 0x20f42f488bf0c12 0x1d0425f8581148a 0xdac37e873b0a66) (w 0x1d1c3a1850502f6 0x23cc2f845338e8a 0x141429983d107ca 0x14ce3a287470e86))))) (q (q (q (q (w 0x17c612a829914dd 0x17a41ee841714ae 0x5ec25d858105c6 0x14cc3a287470e86) (w 0x95413c8a6e8beb 0x1a7e2f8841c8c2b 0x18542178ac70b06 0x23cc25083f10396)) (q (w 0x2b3c2af855b0e82 0xb8c2f488bf07ba 0xf4425d8581148a 0x1d0c28285330bea) (w 0x5ec3a3874505ce 0x105c4af83dc8397 0xe643a284bb0d26 0x14ce0bd81cb01aa))) (q (q (w 0x98413c84211481 0x1cf419f87e3158a 0x3541cc82550e8a 0x14e42ab8a2a8beb) (w 0x119c29385d10a7a 0x1d0449b8a950e7e 0x1fe446e88bf0b36 0x291440a880b06de)) (q (w 0x1ccc39d873d111a 0x9541e8828b0dfa 0x1d1425d85f50e72 0x5ec0e5853301aa) (w 0x2ac41fb417b8e8e 0xdbe19084ee8397 0x1a4416d82591021 0x14ce2c489cf0836)))) (q (q (q (w 0xde41c2826b10b5 0xeec1dc80a506ea 0x223452288b111ba 0x1bf439d83290976) (w 0x1a7a2abc28b0e8a 0x1ce42ab87370732 0x224c1f983e30dc2 0x162439e853307a2)) (q (w 0x9c2299c74302f6 0x11ac2838a010c1a 0x1ccc39d8a9703c2 0x22343fc880b0dfa) (w 0x9c61ce86c30706 0x1d4283c2c30799 0x14ca2abca0f0692 0x16244e6453393d6))) (q (q (w 0x17460bd853301aa 0x2a7c39f826906ed 0x12ec44688b10a66 0xc3c05388608beb) (w 0x21f44d88aa9077a 0x1cdc2fa87410562 0xe0c1cc829b054a 0x291445888dd0ba2)) (q (w 0xa2c37e873b111a 0x1ce41f986e107a2 0x3542c489cf07c6 0x5ee25d817b0a66) (w 0x912299c1910399 0x5ea2e8ca0112ae 0x1654335417b93d6 0x1a4e0a281f08beb))))))) (q (q (q (q (q (q (w 0x125c24f82df1271 0x169c2de81488d3f 0x24e62c3856a91f7 0x117422d8029026d) (w 0xe7c1ca825e92af 0x257e2378a80872b 0x1fae1b182d90fd5 0x6de15583c1036d)) (q (w 0x9124d8cad90791 0x2dc1e549cd8422 0x4f40e48136816f 0x66209ec45f004a) (w 0x284e101820700e6 0x264a515c4c3085d 0x295c527c2550546 0x5ec2c584150e7a))) (q (q (w 0x29864f5841c94af 0x1a442c5873d149e 0x5ec39c8a5707c2 0x164c2d8814694af) (w 0x5ec2c58ab48b63 0x1ce452b83e314e3 0x2a0456e86909503 0xf8c0bd858b082a)) (q (w 0x13aa52bc73914ae 0x271a540c88d0cc6 0x26c4416817b0b16 0x1cf44c683e10746) (w 0x5ec52b839b0e72 0x2a160dc852a94af 0x13ac28684210cb1 0x19662c385030a4a)))) (q (q (q (w 0x1a42546c14903e9 0xde2549c25504b2 0x286c0bd4a9784d2 0x2a6454b873e9533) (w 0xca425d883d14d2 0x2a2254bca570e86 0x28da54cc2d105a6 0x295c1d78a6f053a)) (q (w 0x1cdc549873d1326 0x28de0bd858b152e 0x14ae23a81150a55 0x13ac0ac84210931) (w 0x15d42b785030cb2 0x1cf434888930952 0x2b1a54bc4c30b16 0x196427584ab0842))) (q (q (w 0x94c23785490a06 0x12ec4468663152e 0x162c1d782e70986 0x1d0c1948a3702f6) (w 0x29a41bc465994ae 0x1cfc2608269107a 0x1d0c52b83290cb2 0x224c5598a888cb3)) (q (w 0x28dc39e829d0d22 0x2a4c52b83af14de 0x2a5e0bd86590e6e 0x26fc2ba80e31275) (w 0x1cf434888930952 0x17c4530493b839e 0xebc40585e11276 0x1cdc2c5854f14ae))))) (q (q (q (q (w 0x2a5c25d817b0cb2 0x240c30e4659946e 0xf441eb841e9277 0x21f4271855a883f) (w 0x194c33f84df083e 0x12fc3a1880b13de 0x5ec2c58a570562 0x119432c87410946)) (q (w 0x5ec2c5873d1326 0x1cda20fc7471526 0x28de130826914de 0x107c4498a710d21) (w 0x29be0bd846f0e7a 0x91410581ed1465 0x28c0ba841901c6 0x21f41df84ef07a2))) (q (q (w 0x73c2a485030652 0x285c40585e10a9e 0x1d0c41e888d0cc6 0x295c158858b14de) (w 0x5ec32c8741097e 0x98452e8a8883db 0x1cdc30a813d1126 0x1cf441e860903da)) (q (w 0xac425f8429075e 0x107c52b86590e82 0x5ec2c58a6f0a9e 0x112426b847c83db) (w 0x18244bf864705de 0x28dc41e888d148a 0x2a4c0f6873f0846 0x19643a084bf0562)))) (q (q (q (w 0x7b63a18a57075e 0xca41c184bb0e39 0x7b40bd839b0e6e 0xe020f6ca570e86) (w 0x140209cc139053a 0xb541e4441f868a 0xb6412f465985be 0x28ce0c882048e3b)) (q (w 0x81a51bc8190891 0x20fc3974a57817e 0x28d252ec175038e 0x165251ac26104d2) (w 0x72c20a4a6f8432 0x72c20e4a71883a 0x13e20e5c58b1512 0x1124210894b9296))) (q (q (w 0x25fc0e5873704d2 0x94c54983af111a 0x1cfc15184650976 0x7b406a83a708de) (w 0x17845084a9782f6 0x38c1f286e11016 0x2a5c39c841d082a 0x73c15184bb0e8e)) (q (w 0x3541d3858b0a9a 0x29c254bc17b03da 0x94c549858b075e 0x7b406a82a3074e) (w 0x202c33a4aa982f6 0x2aa439c841507ca 0xe9c2c58a970a06 0x35415184bb0e8e)))))) (q (q (q (q (q (w 0x257a33ac17b03da 0x72a54bc42b0986 0x81453141cb8532 0xc8427a83bb0146) (w 0x5ec06a83a70702 0x82c41e8a170e72 0x140c405867f0abe 0x94c54981cb03da)) (q (w 0xe9c33a85490976 0x5ec2c581ed01aa 0x21841bc41cb8e8e 0x1bf439d844d002e) (w 0xbd415984d90516 0x72c39b8a3505de 0x128c3a08a590e7e 0x25fc2ad84a1094e))) (q (q (w 0x19fc3048a69142e 0x1ce4405883d111a 0x140c25d874705ce 0x3541d386750a92) (w 0x72e0bd81ed0b16 0xb3c0db8a9b079d 0x67c41f41b7867e 0x113c00b85a7024a)) (q (w 0x17ac2da873f084e 0xbc15585fb046e 0x1cdc51a82ef05ea 0x129c2518741036e) (w 0x18244bf855b0abe 0x202c41e888d0cfe 0x1bf439d81cb075e 0x140c25d874709c2)))) (q (q (q (w 0x19d42a781cf0a92 0x7b42c580d5074e 0x136c2ad401782f6 0x12ec3a3880b0cfe) (w 0xe9c33a85490a06 0x5ec0f6858b01aa 0x162c56f4017802e 0x3541d3801707a2)) (q (w 0x82200bc17b03da 0x2a439885850922 0x5d41dd84fb0146 0x1cbc41e883f142e) (w 0x12ec09c8321012e 0xfcc370854d039e 0xa8c20a83e30e72 0xe9c2c585190a92))) (q (q (w 0x5c0bd81ed01aa 0x6de55c84268273 0x25fc1228449042e 0x9a4405888d0bc2) (w 0x1bf439d81390e6e 0x73c25d846509c2 0x38c237873f0a9a 0x10541f986e1083a)) (q (w 0x162c28c85490546 0x5ec0f680d5074e 0x21f209cc479002e 0x1d0421684f90642) (w 0x10541f187390272 0x14642a4846f0546 0x3542c583a7002e 0x10541e8817b03da))))) (q (q (q (q (w 0x5c28c85490546 0x7b42c580d5074e 0xaac384401782f6 0x5ee10a88448273) (w 0x21e41b981390771 0x9644d841cb9166 0x26c20f6ca090d3e 0x116a10bc82306b6)) (q (w 0x17e211bc4c904fa 0x156c23f850b006a 0xc0c14d8a3e859f 0x17ae1ad88228b6b) (w 0x29e22fcc2b91361 0xd6c4e985731046 0x54a2fdc25906ca 0x9fc414467582ba))) (q (q (w 0x95429189a484ff 0x11602288f68a47 0x17e2384c96f04bd 0x128c167482984b2) (w 0x5c399873b13de 0x2914323880b0cfe 0xb2455142cf8e82 0x25be0378204908b)) (q (w 0x18920f6c2bf03d9 0x2042312c9a900e2 0x17aa4e9c25f0952 0x9d418145eb86c6) (w 0xf3403a8a52946b 0x208e15f84c51046 0x72a529c2a51049 0xb4c4c141cb8652)))) (q (q (q (w 0x2966281894a9307 0xf3a531c5f50a25 0xc0a54dc3450182 0xb144454aa38576) (w 0x2aae0ca82089553 0x14f24c8c2d31321 0x2a543f7480d901a 0x13ea54ac8791016)) (q (w 0xa542244ab182ea 0x2ace140830a852b 0x258219dc33b0795 0xd1405b4ab582fa) (w 0x2afe03889a8816f 0x153a529ca5308b5 0x25ea0f2c47103ca 0xb6c12f4ac1817a))) (q (q (w 0x15bc16d8a78959b 0x4942274a798ae6 0x146441d874495b3 0x9dc1844add8a06) (w 0x7ec137873095bf 0x5d425888950146 0x15cc27d820b02c2 0x2b7400b87350ade)) (q (w 0x2b8619483748e63 0xaac13e8831077d 0x1cda418c3070612 0x98413e83b706e6) (w 0x285c53483091062 0xb5e16b805c876f 0x1d02418c5051075 0x72c15d867f159e)))))))) (q (q (q (q (q (q (q (w 0x9f414d87370d22 0x2a4c44e8859060e 0x162c3a283830e7a 0x20ec1db883c95c7) (w 0x1d0c15d85051202 0xc1c14d80d50d22 0x1cd4549889d10b2 0x162c3a2873d002e)) (q (w 0x1fc36143b78706 0x22a249fc1e1127e 0xa6c3484ae58a0a 0x20ea18ac859062a) (w 0x3543a1850515c6 0x1cd442c83b70536 0xe0c2c58745002e 0x2a4c44e84170092))) (q (q (w 0x5c39a80f70e7a 0x24fc5018742876f 0xc544808045016e 0xe0c1db87391046) (w 0x1cd4549889d082e 0x3dc3a3873d002e 0xc562c2858b0e8a 0x227442c829f00bd)) (q (w 0x1cf400b87351526 0x9cc1a18380853f 0x216642b8204876f 0xa7a49fc67f126d) (w 0xc541f886910092 0x5c39a80f70b0a 0xee446f8378853f 0x222c15d8900862b)))) (q (q (q (w 0x2a4c44e898905c6 0x1d1439e80170e6a 0xa7c35042e38b16 0x20c64188744853f) (w 0xe0c17181cb0e6d 0x5c39a8a93113a 0x72e40587ef0e7a 0xb4c19486970d3d)) (q (w 0x105c31283f70e6e 0x243440587ef0396 0x22d42af89e30cfe 0x2a4c44e873907ae) (w 0x1b8439e80170e6a 0x1d14282829f11e6 0x72e3a385850b16 0x1a7c3488275085d))) (q (q (w 0x208c15f83e10606 0x23cc28281cb1492 0x13842c2858b0e8a 0x5c39a8a93113a) (w 0x72e14f87470e7a 0x282421089f51481 0x200448041af835e 0x17fc2f0880b0fde)) (q (w 0xa941d4829b0d86 0x72c3a180d5053e 0xb8e2c2858b0e8a 0x15842518a950e81) (w 0xf742f085e3117e 0x1ce41fb83d7082e 0x5c39a8a93113a 0x94c37087470e7a))))) (q (q (q (q (w 0x1d140e5874301aa 0xa7c2c288f30b16 0x9cc3f145ff85c6 0x22740d788228c4b) (w 0x1d14129873d1526 0x17fc31287370b16 0x1d0c06a858505c6 0x6be00b87350396)) (q (w 0xf442f483dd082d 0x6bc48089e30b02 0x1cd4549889d05c6 0x1d143a3873d002e) (w 0xa7c2c288f30b16 0xe6c5708736835f 0xa3444241cb8706 0x137c22481a90a16))) (q (q (w 0xf4423289e30ab6 0xabc0e58415136e 0x29a44bf88bf0b36 0x2234522881513de) (w 0x1cec3a18423107a 0x2a4c44e86fd0e66 0x1cfc2c184b50e7a 0x13143a084a30992)) (q (w 0x1d1c00b8735035e 0x94c1d38a708397 0x2a4c44e81cb01aa 0x1cd40d785830e7a) (w 0x27ba0e5c739002e 0x108c2828acf128a 0x22fc44686630e72 0x1cfc0e58745148a)))) (q (q (q (w 0x1cd426287410992 0x6bc25a8747002e 0xe6452c883a851b 0x13242168a930706) (w 0x5c39a81af098a 0x1d0c06a81cb0e8a 0x3541298a71051a 0x2a4c44e828d0e86)) (q (w 0x1cd40d785830e7a 0xf844d841cb802e 0xe0c418898d0736 0xaac0e58a930e7a) (w 0x1cfc3a1842313de 0x1d1c26287410992 0xa3600b8735035e 0xa2c4db8845059d))) (q (q (w 0xf8456786910e8a 0x166c146841507a2 0x291440a89ef117e 0x2a4c44e87430846) (w 0x1cfc2c184b50e7a 0x13143a084a30992 0x1d1c00b8735035e 0x24c2146c1cb075e)) (q (w 0xea43a286c308ce 0x1cfc25a8383074e 0x5c39a81af0992 0x278a146c28d01aa) (w 0x10541e883e511e6 0x160c26281cb051a 0x2a4c44e8747035e 0x6be39e80170e6a)))))) (q (q (q (q (q (w 0x6bc2c48893138d 0x1cd439e8a93113a 0x274a0e5c3a7002e 0x6ba146c5891126) (w 0x9c41d6429f8b5e 0x1a44163874501de 0x6bc2c488930836 0x1cd439e8a93113a)) (q (w 0x9c63a184b5002e 0x13c439781750399 0x1cdc361832903b6 0x73c13883990752) (w 0x119c225853d0242 0x25fc33187f90846 0x132444687410e7e 0x1d1414f84b5098a))) (q (q (w 0x1d0c00b87350396 0x227453083830e72 0x5c39a873d1526 0x1d120e5c1af0b12) (w 0xea436183a703c2 0x1fbc233880d01aa 0x22745218a9f0e7e 0x1cf400b87351526)) (q (w 0xa6c152838304a6 0x72c06a83a70e8a 0x10b456e894a84e3 0xe6413884c50992) (w 0x2a4c00b87350706 0x9c60e580d5035e 0x2972167c5891449 0x14642a684fb039e)))) (q (q (q (w 0x9c40e581af0b12 0x1314264842d096a 0xb8e00b8735053e 0xc841dc82ab1299) (w 0xede13983b70702 0x1cdc4a584ad15b9 0x1d1441e8a17076e 0x1314264842d05c6)) (q (w 0x10541e8829f096a 0x2a4c44e8271083a 0x162439e80170e6a 0x72c06a81af0e72) (w 0x584294867a8397 0x263440884b10232 0xc12138c3e30b12 0x26c41e4837b1582))) (q (q (w 0x105413882b9112a 0x72c1f188230b12 0x1cf4549889d035e 0x2402138c0170e6a) (w 0x10b439842e39046 0x9c4171829f0992 0xf8c20a88230706 0x22740d785890396)) (q (w 0x1cf400b87351526 0x6be292854c802f 0x224a0e5c36904bd 0x9c620e841b074e) (w 0x11fa14fc3131319 0x2a41dd42e3828a 0x14b408c84b2876f 0x1c408143dd8ac6))))) (q (q (q (q (w 0x4cc21644ad804a 0x1cba285c15102e2 0xd141e7456382e2 0x1a5e03883ce8bff) (w 0x1bf639780470d45 0x822398c1e10eb9 0x10ac24f473b82a2 0x1fbe10d875e8e83)) (q (w 0x160c2b180250e05 0xcda2b1c06d0dfa 0x3c4351480188d6 0x1bf42b180e11047) (w 0x77c10c82448ac7 0x9140d3855e8dfb 0xfb412f48318432 0x774122483b87e2))) (q (q (w 0xaec3f941dd841a 0x81c0d682088fe7 0x1d540088702908b 0xfbc3f786e2912b) (w 0x141427547ef87e2 0x22560078894916b 0x24061b2835b09f1 0x1802498c151040d)) (q (w 0x10ac48049458ac6 0x26de1ad8346929b 0x26124e3c1ad0ae5 0xafc10b49d38576) (w 0x26061b18980842f 0x278e1e680750791 0x3824f7c12b08b9 0x290605889f581da)))) (q (q (q (w 0x18b2524c0530611 0x22cc438462d86b6 0x296616882c490e3 0xeb252ec02502e1) (w 0x237c1b94a71939e 0x2ec3814a93877e 0x126416a82c0952b 0x14c5104ac1893e)) (q (w 0x99e233826695bb 0x81244ac7551129 0x12c0b84ae3832a 0x2ba609f813a95cf) (w 0x289e556842b144d 0x2ab60c5851d09f5 0x5aa52fca5f0c39 0x1cc1014aeb8256))) (q (q (w 0x4840b64aed840e 0x2bc61f383ca95df 0x2692579c17d09d9 0x137a295c9930a56) (w 0x1984275491b9236 0x264e25683808cc3 0x2bd6037801f020d 0x2bde12f83630795)) (q (w 0x25862bf81d712c1 0x258257cc1ad045d 0x5d44b04afb841e 0x2bfe037810695fb) (w 0xf3c1e6835d0e39 0x55a580c2990e3b 0x6c40cb4b038226 0xc22582c50109f2))))))) (q (q (q (q (q (q (w 0x9124d5c9ab14b2 0x22b610781d7115a 0x140252cc7f90a71 0x6c42804b07867e) (w 0x1402584c33f09f2 0x2c2e19f8b09032e 0x5c257bc9fd15ed 0x40c0b94b0d899a)) (q (w 0x4fc09b4b0f820a 0x242209bc45b08c6 0x234c0f949098992 0x127c33a849691a7) (w 0x1b3404786c08ceb 0x2c4e13e84629623 0x2c061858b01060d 0x13aa58ac32109e1))) (q (q (w 0x23fc3e44b178846 0x2c6e49584ee9633 0x1ef258ec17d0379 0x2c7e21e843f046e) (w 0x24a612684351251 0x15344fd81b303cd 0xf3416f849c9643 0x8c2314b23857a)) (q (w 0x141429c4b258042 0x24c046886e964f 0x7340498afe9653 0x2cb648e855c9657) (w 0x7c2597c07109f9 0x84e11a81770426 0xc2211ac04f1211 0x12bc56149099336)))) (q (q (q (w 0x1ed428287b89337 0x106414f841a9587 0x2cce0be8afa9663 0x1ab259ac29b0511) (w 0x2cde1fc89c30632 0x2cdc18480270e29 0xfe41d080e100da 0x270c4ef84cd112e)) (q (w 0xe8407886ac8743 0x108c27643a187f2 0x2cde28c8a2c912f 0x6b424e81f9032d) (w 0x12a42b7857105a6 0xf040fc849c8953 0x258a0fcc56f0ae2 0x121c2c2456d8ada))) (q (q (w 0x15cc0fd83cc890f 0x12242c2456d8ada 0x1a2c0fc84870ada 0xe54152894b0a96) (w 0x13e403b84a904be 0x24042c3851909f6 0x252c1ce81e6872b 0x110458c819703f2)) (q (w 0x24041ca811d022e 0x13ec27c80770a5e 0x15c20fcc5870a32 0x10fc39484ab0446) (w 0x27ec2a4868b0356 0x1dc0fc85870a9a 0x7e628c84fb09f2 0xe5624c82d5093d))))) (q (q (q (q (w 0x65c0a882a501a9 0x1dc1528475022a 0x252a244c4fb09f2 0xa9412f8b2306fa) (w 0x12a621f84f91202 0x131c2b6c803002d 0xe6c05f894a92c7 0x4540cb84890952)) (q (w 0x13e403b82a508ea 0x263223ac90109f6 0x271405f898113da 0x28941d3839b1296) (w 0xf841e644899202 0x258c2c244a9857a 0x152c345848912c7 0x13ec27c807708ea))) (q (q (w 0x1226099817088eb 0x126223ac56b08e9 0x1a2c0a7849f090e 0x27ec2a681ab0e52) (w 0x1dc23a8549087e 0xfda243c4fb09f2 0x32620a841d0192 0x15340d5808503cd)) (q (w 0x152e23a84fb13f6 0x295a4f6c3c10829 0x252c4f6849d02c2 0x269412a82a30a96) (w 0x1ca40a784870986 0x152434581ab087e 0x1dc23a854d13f6 0x16020d5c4fb09f2)))) (q (q (q (w 0x16fa23ac21112e2 0x18aa243c1470016 0x8222a5c7c5001e 0x132c09d45bf817e) (w 0x5aa345c16f02d2 0x25c600781050206 0x18660b7861902d5 0x444b849ed95da)) (q (w 0x2c8e596853892e3 0x18f252cc46714b1 0x44231ec4fb135e 0x2b441424b2d809a) (w 0x2cee21584629673 0xd1a59ec2231425 0xb7c2584b3f86ba 0x218c5a0c5730ae2))) (q (q (w 0x5742584b438b06 0x160c12c83690aea 0x12ac24c4b439686 0x1340238012968b) (w 0x20403e8702968f 0x2d2611987038106 0x16145a5c43109f5 0x165431a811e969b)) (q (w 0x2d4615882ee969f 0x14f25a9c2b105e5 0x35a5aac4190706 0x2d5e1f8841b05ba) (w 0x233607080951199 0x2d6604a80971195 0xb0a411c2331045 0x1a8a4fec3cf13fa)))))) (q (q (q (q (q (w 0x23c5ac4b5b8466 0x2d76119875896b3 0x2334465c04d1195 0x131c56048cd811e) (w 0xd6c1ae88129583 0x1182409c25504b2 0x24342774b5f8986 0x25de4bb879696c3)) (q (w 0x1aec5b1c5050d6d 0x2d9e28287b496cb 0x2da620c89bf07ed 0x2bd60708af50409) (w 0x1d5a5b5c5190ae1 0xb7401e4b6d8846 0x26aa01ec05900be 0x38202cc4cd144a))) (q (q (w 0x2b025b7c8031196 0x8cc3ab4ac182a2 0x2dce119889496e3 0x20da5bac2330dc5) (w 0x297454a4837898e 0xe0c20e4b779006 0x22c41778377061a 0xef4311862110e6)) (q (w 0x2dc43a682690562 0x15f45bb84cb099a 0x20dc5ae85630afe 0x1d3c05f8751004a) (w 0x200c54a80a3119a 0x9a445b865a8c43 0x164265874d16e2 0x106c1c1830d0b0a)))) (q (q (q (w 0x2d7431083d10832 0x1d440138025106e 0x15fc2b18a950e9e 0x8cc40188cd017e) (w 0x1665b788031196 0x180a310c151093d 0x8cc3a846038a06 0x22de119875e8cb7)) (q (w 0x16602c80bb01c1 0xfda465c07113f9 0x2d6a466c25304aa 0x1664018059008e) (w 0x5a25b7c8cd139d 0xc7412f4b718086 0x7c52e4b778636 0x694166896a94bb))) (q (q (w 0x25ae2ae855b09be 0x18161b9860505dd 0xef25bcc8930ae9 0x2e41e54b7b8562) (w 0x1986330844896fb 0x2a7a419c4a31065 0x1172152c2a50536 0x130c5134b7f88e2)) (q (w 0x2e0623b8956944f 0x2e0e2618113029a 0x2e16142800d068d 0x97a2eac38d0ba9) (w 0x12c1834b8788de 0x4641164b898632 0x206c40a422b8456 0xe34363422d8846))))) (q (q (q (q (w 0xe34362481b8ee6 0xa8c23b4b8b8eba 0x1b041c68630971b 0x106415181ca971f) (w 0xc7a0e5c41d137e 0x40a5c8c25504b2 0x197c2ae4b93817a 0xe0414e82868cbf)) (q (w 0x734037819a972b 0xfac25885788337 0x131c2c2457984b2 0x2e6609f8170972f) (w 0x1fb25cdc08f161d 0x153a5cec253058a 0x1d325cfc381053a 0x8125d0c4cd0466))) (q (q (w 0x8cc3a74ba395fe 0x2e9e2658584974b 0x10725d4c3e510cd 0xe644c04bab9312) (w 0xff44dc874f175b 0xe825d7c75505ce 0xdf431643a186d6 0x11602580448c5b)) (q (w 0x2ca2467c4c7119d 0x13345c44b29812e 0x2dae2c38b6a9713 0x2a8a34bc0bd0d2d) (w 0x443944aa3898a 0x2b861fc8ae08e53 0x2c4a575c4cb15d5 0x12ec2934b138992)))) (q (q (q (w 0x17c615085f08a4f 0x24a20eec23103b9 0xe7c5cf49298202 0x2b1647c8ac4873f) (w 0x9c2291c25d0a45 0x3f424342718b0e 0x2cce0728b32890f 0x72a57dc0e515f5)) (q (w 0x16242bc41cb887e 0x232e05e88ca8af3 0xcda34ac2530d29 0xfe454943378872) (w 0x142e218850a9527 0x200218ac3f90629 0x13140f64801886e 0x18de21c863683db))) (q (q (w 0x20ca23ac23108e9 0x12f41164833896e 0x18161fe8604845b 0x2822384c5870e11) (w 0x161c2914a09898a 0x21f61fd887c8a47 0x26aa56ac4c315a9 0x16245474b9f80a6)) (q (w 0x2a0e1fe8a82951f 0x13ea5d8c3c50589 0x239a5d9c9af0a5a 0xafc5c448e78996) (w 0x2ede48b8774976b 0x29d654f842b14e9 0x112a5dccb9912e1 0xafc5804bbb8846))))))))) (q (q (q (q (q (q (q (q (w 0x2ef600d81249603 0x2efe3cd82690fa9 0x2e7c144cb9d0511 0x11745688476973b) (w 0x15fc1348a38973f 0x1f5423387e09473 0x11b6321846c9783 0x190e595812f0205)) (q (w 0x2f0e0468093161d 0x12ca5e2c02715fd 0x1f725e3c499072a 0x1f625e4c7d108ce) (w 0x18c25e5c7cf08ce 0x2f363e4800f0022 0x1eaa59ccb3908c5 0x120a5e7c7a70a0a))) (q (q (w 0x64431e4bd18562 0x2f4e19484ea8c7b 0x12625eac3f11311 0x14143e64bd7898a) (w 0x152a5ecc7c90f8a 0x4431888810a0a 0x4225edcbd9001e 0x2f7621e800f0022)) (q (w 0x1ed25efc0110205 0x16c25f0c6f707ae 0x263420a4be3806a 0x14143ae4be58572) (w 0x2e2e5c5874e97cf 0x14e25f4c3690a55 0x1445594beb88ce 0x54426389ec9567)))) (q (q (q (w 0x2fbe19f84f897db 0x243a5f8c33f14f9 0x2abc2a64bf38436 0x126c515849c97eb) (w 0x28ae0128532893b 0x2b825fbc20b0405 0xa842a74bf9871a 0x1b41044bfb8546)) (q (w 0xf3e15583ce97fb 0x157a5ffca4b128d 0x285c33f83bb0c06 0x1862301c83d1016) (w 0xafc51f4c018182 0x238e40588e29807 0xcdc40083890a6d 0x28ec17584de980b))) (q (q (w 0x19fc34387f10b36 0x1a1e28284670aba 0x13b2603c17d037d 0x197e108817d0cbe) (w 0x118c0a18bc50399 0x1b0a096c12d08ba 0x13343614143930a 0x2f1452486c2978b)) (q (w 0x1b341fe86cb1813 0x303602986c29817 0x267420e80f10d31 0x30360a183c5181a) (w 0x97c606829b1815 0x302e1f086d107be 0x30361c083c10605 0x97c60582731312))))) (q (q (q (q (w 0x2f141f086d107be 0xe8413f8b10978b 0x27862628bc513c2 0x27840a182d30589) (w 0xc6434c4143978a 0x25458841438286 0x1b2c1fe86cd13c3 0xdac4f041438286)) (q (w 0x1b4400886c093c3 0x15ca588c6d1001e 0x161c5068bc58b0e 0x440078650941b) (w 0x3c0824c0b8f82 0x214c00b4c0f8022 0x2a0e25e8a8290a7 0x484608c14502d5))) (q (q (w 0x4400780129827 0x2c761188b1c982b 0x2d4260bc15702dd 0x2d4c3a64b51897e) (w 0x3c3144b538eb2 0x152a60cc7bd0022 0xaac240454b8022 0xa6415087e29837)) (q (w 0x307611888148fc7 0x26f2137c23104dd 0x14e42e1844b0a06 0x26f63fc85cd12fe) (w 0x2d1260fc15113d9 0x12544ff4b45829e 0x30454d83450412 0x18f429f8a2c8183)))) (q (q (q (w 0x308600f80e08a7f 0x7c40f980310291 0x2bfc5974c238462 0x72e0e5854e965f) (w 0x3096221843f0a91 0xbcc13482b10f9d 0x12440aa4c2785ea 0x3bc43541558862)) (q (w 0x21ae08c898e8923 0x6da321c08d0c85 0x1d920dbc5050a22 0x160c1058211183e) (w 0x307e423886e931f 0x307a614c081008e 0x38c0238c1f94ba 0x14e433c85e9048a))) (q (q (w 0x160c387879f036e 0x16243d54c2b8f52 0x190a615cc2b185b 0x30c645d8c2f839e) (w 0x119c39b86ab1856 0x263c6164c2b8f52 0x263e39b87a51856 0x54424c856913d9)) (q (w 0x5844f645698b06 0x544615c499178e 0x28b45e74c338b06 0x30cc39b4c358a06) (w 0x30de1188c338eca 0x1d9461b85690e6d 0x10843d2898f0462 0xf441c184168ad3)))))) (q (q (q (q (q (w 0x158429e80e3131f 0x17a445f87f9048a 0x30de2c08a45111a 0x1a4e0b7859f0d25) (w 0x1e2c48780450d12 0x30e62c1830f059a 0x1e2c33c80450d25 0x1834149831112a6)) (q (w 0x16b40ba81931872 0x140c288850f09f6 0x160c387879f0ef2 0x1e2c0228c168d27) (w 0x30e408c860d0622 0x16b40ba8077032e 0x143c34984fb09f2 0x84459185030a22))) (q (q (w 0x1c3c3cf87790eca 0x128c23384790b06 0x21bc4aa83088d27 0x248a022c583008a) (w 0x1144e180f1008e 0x2c8c28184fb032a 0xa4c3064045986e 0x143c240853d0592)) (q (w 0x2234392864b0ff2 0x215a149c4a3102a 0x27b427d81ff1842 0x2e243c542c98b06) (w 0x240c24082ab05d2 0xb2428185390cde 0x1bac0a280f70526 0x86410d89ed0b5a)))) (q (q (q (w 0xc3434980450416 0x160c387879f0ef2 0x1162518467097a 0x514149c04702dd) (w 0x160c10881f10593 0x5c402188568d27 0x30d43a785c30242 0x13ec0ba86930eca)) (q (w 0x167c3fc85390a06 0x137c32e865714ce 0x119c25e8583008a 0x55a022c7ab0946) (w 0x30c4022415782b6 0x1cdc022c7a90d56 0x15a421187a70842 0xc1c0a28c1a8caf))) (q (q (w 0x160c025865d82de 0x195e2c486569247 0x212410280bf068d 0x159c0dc8bb29093) (w 0x6444ff89af1092 0x8c43b28ba5145a 0x15a421187a70cae 0x69c53145698842)) (q (w 0x15a62c585688caf 0x14ca424c5031561 0x4645e34955895a 0x1dc0f88197028a) (w 0x160c27d84f902ea 0x5d4428874e9563 0x4ac611821308ba 0x53433c85910b3e))))) (q (q (q (q (w 0x136424c8539028a 0x1e8c21085830942 0x109431a85c10f4a 0x6760ce87370ad2) (w 0x189c61181770e9d 0x2c8c34484650b3e 0x6dc0ef819d10ba 0x160c387879f0b2a)) (q (w 0x8442e087a30842 0x109431a858b0f52 0x108461987370ad2 0x66a0cec7a50aa6) (w 0x14445a7419b89c2 0x128c2ae81b78a0a 0x21460998aa08b83 0x160c5cf8b0302d5))) (q (q (w 0x47c0bb8ab89543 0x1d3c45d8b1d0b86 0x299c55081210262 0x162c3d485c10d12) (w 0x1084387879f0e6e 0x67423c85690f46 0x2e7a550c7650422 0x4b62c18131025a)) (q (w 0x117455cc1210381 0x1d3c45d8b2308ca 0x6dc3448a67025a 0x1e7c25185c10e6e) (w 0x1e8c21085830e1e 0x6742c587a90ad2 0x1706186898e833b 0x1aac581c0471481)))) (q (q (q (w 0x2a8410d86eb0e6e 0x2e7a0cecc2d033a 0x2caa550c45d1732 0x1cdc31381310a8e) (w 0x1e8c2108583174a 0x1cda2a3c19d0ad2 0x1e8c2108ba5025a 0x6762a3819d0ad2)) (q (w 0x1d942818ab1179d 0x18745f1847e8a8f 0x15722b4c4a3096e 0x29ae45f87f914d6) (w 0xc341758a490f15 0x2bca175c2610b06 0xa4a558c7a7179e 0x63427d429382a2))) (q (q (w 0x2c8c24a8503179e 0x1ea43d582111712 0x16442c481510eca 0x4ac0a688bb10de) (w 0x5c40b781310266 0x12ec3d1878b0096 0x160c26984b909aa 0x162c3d286ab0e6e)) (q (w 0x243426c8820829b 0x1d3c45d8ab10cbe 0x2f3c3d387ab033a 0x135659484958f52) (w 0x28c410c04701c1 0x5d40df4ab181c6 0x173429c850309f6 0x12845324af38ff2))))))) (q (q (q (q (q (q (w 0x151c558855d03ea 0x17942eb8685048a 0x1d94108873715e6 0x170a532c74f0f56) (w 0x13ec2eb81750b9a 0x1d9410885030a8e 0x7022a3c74f0f56 0x15743448af394ce)) (q (w 0x136422e81210a8e 0x1d3c45d8a6508ca 0x1aac39b8583025a 0x13543d582110f52) (w 0x2ef42254a658eca 0x21ba5c4c4671476 0x48403b81710086 0x140c2a384fb09f2))) (q (q (w 0x2ac40fa45478b06 0x17a42cf8145048a 0x14e425086790932 0x2ca445d85471646) (w 0x135453287a308ce 0x1e9435587370b06 0x1d94108858b0f52 0x11c0b844d58f56)) (q (w 0x29962c181310a8f 0x60c03180051519 0x2e24320859f0d26 0x169c2c985bd0b56) (w 0x53410886ab0e6e 0x1c3c0ce858b0f52 0x30440fa40058f3e 0x9142258ab10242)))) (q (q (q (w 0x19bc2f4859f0fe2 0x1428885390cf2 0x1aac39b819d0b06 0x1ea42338211029a) (w 0x10bc2708c2f0b16 0x1cdc0dd8a650f46 0x13543d587650d56 0x17cc16684de800b)) (q (w 0xa3c2ca8637126e 0x14e429e85110a1e 0x206445f87f91476 0x3074522888d0b36) (w 0x137a031c4670422 0x254c175828f0c6e 0x1fc43fc859b1476 0x1de42f085e50bce))) (q (q (w 0xb36233819d0e1e 0x9940908ae70f15 0x6742c18a3b0896 0xbc43c542eb88ce) (w 0x5bc01a802d0096 0x254c0a28149051e 0x167c304866f03ea 0xbac320863f0fe2)) (q (w 0x16f42c184db0c6e 0x91455885110b4e 0x5340318211059a 0x1c3c0ce858b0f52) (w 0x1cdc35587790f3e 0x112c09085468293 0xbae233819d0b06 0x158426f85c112a5))))) (q (q (q (q (w 0x1fc445f86530cde 0x38c0a482eb0c72 0x1aac39b82cd048a 0x1e8c03184670422) (w 0x13543d284950856 0x1eac3b280051176 0x6742c587a9029a 0x18e3bc879f0e1e)) (q (w 0x14e433787f105d5 0x10ac3d1846700c6 0x135400288bb092a 0x1e9435587370eca) (w 0x160a6858b0f52 0x12031c5550ab9 0x1aac39b85830526 0xa12002c5890f4a))) (q (q (w 0x2b442318b250096 0x248a0a4c58302e2 0x19fc3c589030632 0x2f3c392855d0d0e) (w 0x128c10880450f4e 0x1aac39b819d0aa6 0x162c3d48467096e 0x4b43d18c2d000a)) (q (w 0x15a20a6c58b0e6e 0x2c8c33f81df1206 0x15a2142c4a30aba 0xa1410c823d1216) (w 0x1c3c3cf8553186a 0x5346168765033a 0x1cdc09687a308ce 0x5362c587a9000a)))) (q (q (q (w 0x51423f8af30c9d 0x160c251804702de 0x1d3c00284b7033a 0x4842c5814d1176) (w 0x30b439b86ab0292 0x514322866e8293 0x11c5e7816f0a72 0x160c2a984a3008a)) (q (w 0x12dc3558737033a 0x119c0a688bb000a 0x162c3d481490f46 0xb2423f4045985a) (w 0x6742c18c1d0c96 0x128c25b86ab0e6e 0x28c4f34149800a 0x11c0b781450bb2))) (q (q (w 0x160c25182110292 0x143558737033a 0x3c44234005985a 0x11c0b7850b10de) (w 0x11435587370b06 0x11fa002c0050eca 0xafc4f140458c96 0x5365928b388293)) (q (w 0x8ea0cec05102e1 0x2ca45d24285857e 0x2ec30c4005800a 0xb261a284fc8527) (w 0x2dfa166c3ab0a99 0x131c21582eb8256 0x128c0228c1c85e3 0x2d3c23f4495896e)))))) (q (q (q (q (q (w 0x155626c855c89ab 0x2dda2b4c3190839 0x169e20e841907da 0x1aaa2e0c5dd1432) (w 0x19ac28945d98632 0x28c4fa89da8bcf 0x8c42e48c068c83 0x193e1188ab48c8b)) (q (w 0x12d433cc0050b09 0x1a4e02386aa8d0f 0x24d2387c005172d 0x178c5a588bf0a06) (w 0x84411882450cf2 0x242e38787a50eca 0x21bc07280810d99 0x26bc1a38a2f0dd6))) (q (q (w 0x1a4c070806d0a02 0x1c3c216890b01c6 0x3bc1d581ca8e1f 0x1b342c280051696) (w 0x1c3c0e788bb03ae 0xd1a0e5c74f000a 0x72a1a3c501135e 0x10520e5c005174e)) (q (w 0x108c58a470f87a2 0x19142f0490b93fa 0x24d6108864e8c8b 0xb324f3c74f0f4e) (w 0x128c211865f0a06 0x19e400284c70f4a 0x73c45d81d70d9a 0x1d943a787a713ce)))) (q (q (q (w 0x75c60342cd8f46 0x175c04085cd0d9a 0x28c13781f3114e 0x1334349878b01c2) (w 0x8c416680e30cf2 0x1d3c3d3817d0422 0x235460342cd8eca 0x19e626586788cbf)) (q (w 0x72e34381cb059a 0xb360368a5d10dd 0x17e234ac3130d29 0x20aa2fcc25907c2) (w 0x4842e1482b8242 0x23560408afe914f 0x8c40df49e78396 0x17842e4817514cb))) (q (q (w 0x279c36681d7048a 0x8440e5874f0462 0x223c36649e78eca 0x7cc2eb85cd11aa) (w 0x38c34980e10146 0x5d43a7823113ce 0x72e3b282110396 0x202a2ebc02115d1)) (q (w 0xb6c50c46938462 0x145e1a98516911f 0xdba46ac1611329 0x4cc0b6436f8a06) (w 0x1f4040886e82db 0x279e28c8b4c932b 0xe0c3d189530f51 0x3b420c8ba713ce))))) (q (q (q (q (w 0x75c12285e50ff2 0x5f43d389950d9a 0x1d94118800502ea 0x2a360e587ab0e9e) (w 0x17243a78a650ec9 0x1b340eb82450bc2 0x1d941188a8d132a 0x30a43554a658e9e)) (q (w 0x147c2638a8e951b 0x1774070825f059a 0x38c00287a1139e 0x1eac53286ab008e) (w 0x190432f42cd8396 0x5f44ca86cd03ae 0x11c51782cd0f4e 0x8c453280e30d56))) (q (q (w 0x2a32166c74f0eca 0x29c420c464181d2 0x15cc28c851f01da 0x197e0e587ab000a) (w 0x342532c0eb0d55 0x13443780af00d2 0x13344e1883e80d3 0x29940348a2f183e)) (q (w 0x197c3d3817d0d0e 0x8c432086cd03ae 0x1d94166820b0e9e 0x35e1b380d680d3) (w 0x2dda166c23112d9 0x190620c841b074a 0x3841e5801f13d1 0x17b232fc0a313b6)))) (q (q (q (w 0x1aaa46ac9e711aa 0x1fe45aa496d81e2 0x22ec23382450bca 0x2e9c3d188d50f52) (w 0x72c3d58231000a 0x1d9403486eb041e 0x256413748d592da 0x2654366865f03ae)) (q (w 0x23543d3868702fa 0x1bac107874f12da 0x179232fc76500d2 0x1ea445d824514b2) (w 0x15cc3d185030a32 0x1eac1188005174e 0x1a4375820f0396 0x1b3232fc65f0eca))) (q (q (w 0x23560eb8687932a 0x1d3c32f87a70c9e 0x1d9403486eb041e 0x197e28c85728c9f) (w 0x39435586410d99 0x143d0864f01c6 0x30a034c0690dd6 0x3c4070864f80da)) (q (w 0x1a40e587ab07c6 0xfcc3d549db808e 0x1aaa034c0690396 0xb32034c06913b6) (w 0x234a0e5c5e10ba6 0x263420e48d38462 0x10741f8898c93b7 0x1a439b49e78836)))))))) (q (q (q (q (q (q (q (w 0x13b428b84f080d3 0x7e621581f88a2f 0x16b4212850909d9 0x1dc0cb49e98c66) (w 0x296628f8572832f 0x106c20c888f14d9 0x224c20c488f87c6 0x2d7c214845e94cb)) (q (w 0x73452e8afe88bf 0x108c2784a718262 0x14f41ab8514951b 0x64c20f45158a72) (w 0x22660778898883f 0x1062558c80516ed 0xc6c4c64ae7931a 0x190607c864095d3))) (q (q (w 0x1bea58acb2900d1 0x1f3a5a6c6f70a0a 0x9125a7c4b70972 0x12fc3cb4b5583b2) (w 0x7643714b5f8fae 0x81436f820896ff 0x15741ec8c048dbf 0x91c12583789713)) (q (w 0x2ef60b780169733 0x1ba2244c0510911 0x2be41044bcf8436 0x5ca57cc151040e) (w 0x13043de4be380a2 0x95c21f879114fe 0x11c42304c11887a 0x24f439886c488c3)))) (q (q (q (w 0x305e28c894a8e63 0x1a8a2a5c7c50a95 0x73260dc6b903b2 0x21f43c141cd8206) (w 0x9ba60fc24b0ef6 0x5145fb4c2382ea 0x30a6084834697ef 0x1a6a0e6c1070399)) (q (w 0x5f41374c2d841e 0x30c6134844e985f 0x33a619c4a30f29 0x2dfc37c4c358fd6) (w 0x25264a4874c96ff 0x225644a81d91799 0x30de00780110c5d 0x30e60be832909e1))) (q (q (w 0x57e114815f019d 0x2e05580ad0015 0xd1a32ac4a30ca9 0x1dca61dc7290022) (w 0xd1a61ec76d17d6 0x30fe0088bdd0e52 0x1ebc008800f0e29 0x30563588c148023)) (q (w 0x1582620cc330f35 0x2362621c79b1866 0x24045624c458e52 0x24404c8108988f) (w 0x294c25689a89893 0x2e7c222827d163e 0x313621f845a9897 0x283a5efc00f17bd))))) (q (q (q (q (w 0x15d429484af06be 0x128c52644af8ae6 0x3146082849e989f 0x2caa61bc6f1186d) (w 0x2ec209ac1cd026a 0x2e844014b2b85a6 0x278604289e09743 0x230a32fc5870cbd)) (q (w 0x130c3a048c38b0e 0x2ec625a8c108e83 0x7d20f9c23103e5 0x8c40f841f58462) (w 0x1bfe11886fe83e3 0x2d42313c4cb0c4d 0x13345f14b5187f6 0x29d62618a7497c7))) (q (q (w 0x302601c4c51805 0x3459740c1832a 0x29c62658a70801b 0x293a547c3eb151d) (w 0x10dc2364a4f84ae 0x16c607e85b088db 0x279a0dbc101036d 0x3cc2e049e78b16)) (q (w 0x7de11881f681e7 0x2a921fcc3f9184d 0x8c40bd45c18462 0x253e262894e82f7) (w 0x28ea524c4cd1491 0x8c46034a3b8972 0x2cbe1fd8b7a954b 0x293a547c51f151d)))) (q (q (q (w 0x10ec0db4a4f8542 0x223e2c4888e836f 0x4125bdc4cd1739 0x141a5cec093011a) (w 0x27f41a4835d04b2 0x30460ae8c0e980f 0xeb2613c3e30829 0xc7c629c41d125a)) (q (w 0x13141604c559382 0x1d9262bc49d0932 0xf5c37247659036 0x280c5e04c598ece) (w 0x35c20c4c5b901a 0x20b44d840d787da 0x9a43d84c5d8836 0x31861bb8ae118bf))) (q (q (w 0x2f1a5cccb990ef1 0xe3436a4c6382c2 0xf8c20d4c658f4a 0x232626388c898cf) (w 0x2f22634c18f020d 0x1b4a62dc80d18b6 0x14e2635c7a3071a 0xf5c5a64c6d92d6)) (q (w 0x15745b385610aba 0x31be263849896cf 0x30623fec4b90ff9 0x31c65ed853908ce) (w 0xcfc5288989050d 0x25ae19b896a98e7 0x8dc589813f1895 0x2a9c12f4c4b8992)))))) (q (q (q (q (q (w 0x31d625f8792954f 0x1aca63bc4b90ed9 0x1e044424c798972 0x4145e34c7b8e36) (w 0x14cc0b28a1c98fb 0x10c45a5863d1766 0x2e5c42941658322 0x98419086608a67)) (q (w 0x2d2e23385050846 0x18f6084863d0399 0x41263fc0b115e9 0x32061038205031e) (w 0x18ba641c191068d 0x19d2642c0bb0162 0x145233ac2bf098a 0x7742ca45158bea))) (q (q (w 0x321e02386b88beb 0x163e15f84c50b1d 0x18c2644c4c702dd 0x9a43cb4c8b8176) (w 0x2a361948a8c991b 0x2b841bb8c8d0fa1 0x202c2f085d0991b 0x1db426087628ba3)) (q (w 0x6c60d889c6991f 0x1e524e3cc750f9d 0x271e4e384bd0982 0x140263ac36b1651) (w 0x1a82039c07300ea 0x3c42c5807591a2 0x28341138bc49923 0x2de2506c51907c6)))) (q (q (q (w 0x162c12f852b103a 0x2f1615c898c96f3 0x2f962c58be50799 0x2c32409c8130691) (w 0x2c32649c04f025e 0xdc4330405180a2 0x2b921b6c57b06da 0x23cc57243718436)) (q (w 0x1e4a479c7430e8e 0x1ab2586c7b107f6 0xfec5614c9587f6 0x250c3284ac392ee) (w 0x2edc37249439102 0x14c5874bb78afe 0x2a1c64cc4cd192f 0x2a1e216841f0126))) (q (q (w 0x24c59483fd0e19 0x107c54389c89937 0x17fa543c093085a 0xb3c504810901be) (w 0x24c2c78093057e 0xb3e54384c50d2a 0xb3e167808d1935 0x163e5db88ed1229)) (q (w 0x2c52167c097059d 0x2894216808d1906 0x17fe1d080051386 0xe6c1c9862d1589) (w 0xb3c04b85fe8c5b 0x16244498414859f 0x64c1a185008bff 0x91461686a4950f))))) (q (q (q (q (w 0x194c33f8c6c976f 0xe3c32489030ff2 0x119c2bd89050c3a 0x1572616c4230946) (w 0xc845184c6d847a 0x28ec58b853704c2 0x1a143f8890d0ff2 0x28c623384230cfe)) (q (w 0x267e199899f0791 0x12c408c8161095d 0x162450783331022 0x1ac444e44af87c6) (w 0x2b3a64dc3191907 0x2f643e48c9d9462 0x1ef43e287c10f9a 0x1f24518855a993f))) (q (q (w 0x1f3425187c517b2 0x162c1cd8c249463 0x32762828c9c9943 0x163e2bf81e10b1d) (w 0x119c0f08b650a71 0xe0417f85849947 0x16d42cd8a7a994b 0x241440482ab0cee)) (q (w 0x119c251857b0706 0x241409c88168b6b 0x1f143e08bd90846 0x19de10886a48273) (w 0x15ec251891b162d 0x584346867a9013 0xf8c2c48a6d0232 0x19ec10b84b08cf7)))) (q (q (q (w 0x17e41f1858914da 0x25e40788074842f 0x162445782cf042e 0x2f419d407587c6) (w 0x1d604b80748677 0x148c20a82fb1361 0x17e403a898d0b0a 0xf8c45782cf012e)) (q (w 0xb544d840758b12 0x3c44eb467b84b2 0x205e04689c88d1b 0x1e6203ac09300ea) (w 0x1d248dc7a907fa 0x14142da4075812e 0x18c432886290c56 0x20c0f445b59102))) (q (q (w 0x7a6088810d039a 0x29ee05e80710795 0x291a58bc09303d2 0x156c233842306da) (w 0x18a431585050946 0x220443786310ca2 0x7b4049808d10df 0xf44167842f00ea)) (q (w 0x272203ac097162e 0x25c04680750126 0x24c46888f680eb 0x1d604680750b16) (w 0x1d4167c093102d 0x23444ef4075812e 0x205e03a83a1000a 0x1f543e888ef15c9))))))) (q (q (q (q (q (w 0x205e04b881691ef 0x2eda295c35f0a55 0x25c4e14a478afe 0xf2203ac075102e) (w 0x86c454481786f6 0x1d8c1fd8766962f 0x1ee41fd879a976f 0x294e6268a52994f)) (q (w 0x7a203aca5500e9 0x24c03a858b011a 0x3136346841a80eb 0x2c4a03ac075059d) (w 0x9f455f89930212 0x2afe1a08966859f 0x2c4e1bd84291049 0x1a8203ac09700e9))) (q (q (w 0x1ce2654c0f10996 0x1aa239ac73507f6 0x32ae0788c95992a 0xfec3764cad8836) (w 0x284434d4caf8dd2 0x104e2bf84129963 0xe6c4c482db14d9 0x275a65ac4191967)) (q (w 0x32e64e28cb796ee 0x157255ac57f1569 0x2d8243bc57f10ee 0x14ec528866f0642) (w 0x2ad25b0c3831312 0x2d8420b8cbb81c6 0x764282817d0422 0x187e30f8a0e997b)))) (q (q (q (w 0x12be408881d095d 0x15fc0be85971265 0x204615c89888b2f 0x18a43158b4b0ca1) (w 0xf2418188810c62 0x262240ec57b13c6 0xd7c6524b4b8576 0x10a46254ca5934a)) (q (w 0x23f41af8380997f 0x9fc16742ff85fe 0x10a4661c4c51983 0x1f2412f4cc59896) (w 0x327a663c39b0732 0x9cc217825f1412 0x162c2018c0d198a 0xf841f183d10b06))) (q (q (w 0x24745674c0d87be 0x1f143e487c118e2 0x47408b811b0f9a 0x2624312825e923b) (w 0x1952312c33f11f2 0x2f643de87c108ce 0x15ee2bd87cd0f92 0x286429d81db0285)) (q (w 0x5040f346558706 0x153c2a481b50142 0x1d413a846f0552 0xc12050c58b083a) (w 0x10b456241418782 0x2b144c8869e836b 0x2fa44d242a986c2 0x27c46188cc959f))))) (q (w 0x23dc3e9409f81ea 0x3c403a86a281eb 0x1bcc1b887d491ef 0x1fec52343718fa2) (w 0x3c407680e312a6 0x17d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17248731222),(5,122407096840672632358789126),(6,16376553619),(7,1026919682631073927),(8,981883686357368922),(9,9799073926),(11,11677712446),(12,55501881161928667857851224503502848072),(23,55501962291568291390370549320192196678),(30,6346400623068103950472),(34,15680227917992938979370),(40,113811198886023),(44,102816552321087),(49,114861825377949682839814200),(52,117660227911766),(57,133605830647955),(58,1499231),(79,616567589962103749681261846681),(80,75264155639664602552803423),(91,1094495670428213395),(96,8966176086144348250259),(100,633901470484503732605427482779),(105,66498742218954119836795020),(106,16309092526),(107,9445692335824752058508),(121,1153046859469758609),(122,343045836833087936285723595478578124750880),(129,11208376454),(130,11476811910),(131,12013682822),(132,15234908294),(133,220458792681506),(134,11342594182),(135,11611029638),(136,12147900550),(143,194621209362531),(146,161631833481222),(147,161635054706694),(150,9482743473603058524335),(154,127005942538386),(155,71939609680754869359984774),(156,2810231495336818752193787486374083569784774744),(157,1035927981128999046),(158,8560329705973257543854),(160,66801232157986431163744398),(161,121506236194840),(163,163831125205002),(164,1058466873409659027),(166,71939609680763667063554191),(169,102266259734699),(170,131406874640555),(171,128655344099469),(175,5111711970866114490478215791067284),(178,76171477315288311585497263),(182,8781690606818346254471),(189,7708172398800109287982643586490397),(192,11289668611578937106450),(193,4206308038458818846738),(194,34458075469069042502090770),(195,1139544311555612853),(203,950361788171845811),(204,1089971177462849682),(205,6863017558368784269427),(206,1071970522513064071),(213,77380440032896890051510454),(215,9445872513348709843125),(216,1153060607593193651),(218,76171477315285565692346578),(219,563016481727365219),(229,11843327642267988451354),(230,101167351873670),(233,37783211930970660580843549),(238,1441184319908610073),(242,9445854489054595588249),(244,136351723962502),(246,76171255918323485374070991),(248,1414163272303001642),(249,1414163272303001626),(250,1414163272302936090),(251,4058707067020022988826),(252,9335174031210683621558),(265,11585118260682304167978),(267,76473708765677376149045455),(277,138551150198940),(278,34760565381074805980643366),(282,127007553347719),(283,1044962122311327951),(285,1071971074416656519),(296,12765845008632473411666),(307,1896081970489393208),(311,4058707067570382848026),(312,1139547610224918688),(319,1071974922774503559),(322,8781708645408662216839),(323,8486475169637500305608),(324,4827792911128761491009546572906630),(326,76473708765686172980248776),(329,1071959527396819099),(330,108202919603130170362896454),(335,1121521666105155791),(338,1094503917571219657),(340,5111781311830731745690137325707464),(346,120960977158227),(347,13355938164155175641165),(356,1099011914439475347),(358,11585073225236054728730),(359,1040450275608486022),(363,7674768884197953249422),(369,13356212885382383886434),(373,9187550532427431927977),(376,9187573052624927580329),(383,348491185410483002261001010835936897523916),(394,3394610784962907553862),(407,12470404365078758055954),(408,12470512453668838203410),(411,37782953631507185939152930),(413,120960977641619),(414,1562817797355700284),(419,8966135553199758000274),(432,133605831188693),(438,287236849568908836341021352023),(439,1666466566462398514),(440,41875590779848504343523896007428866080),(458,1071985919098724522),(459,1026940026482163865),(463,9445854480258100175032),(464,14630510679),(475,104575551798932480008347677),(487,120410617364555),(494,9482743481300378353868),(499,1139536064883155144),(508,6774904233075336800979828582506510),(511,1765463286772056142),(521,309521584107460926705003397145),(527,1094498968963309715),(530,194620672491619),(531,194621209395299),(532,16242262243),(534,15705358563),(535,16242229475),(536,16040878255),(555,4058707068669961633824),(559,1089998668676251814),(560,9187550532425552830630),(566,4427691511731091570722),(570,4612181466067404996650),(571,136355079848104),(579,2435231450148756340742),(580,1071983718800154759),(584,140751448645785),(586,4612167957469895024682),(590,1090000867967975594),(596,129207314784410),(598,1728679),(599,348491185593044499965882571355700512587982),(600,130307833036972),(601,138554371571884),(618,60149879276341713127301508844763824162),(643,8634067138824441004186),(645,8375664078813198925959),(646,98967724851368),(649,13724918087124272185396),(650,7626493056676983223133020365422626),(651,921139219441970303187357696050),(656,1139544311555645621),(657,1139547610359202005),(659,1657393389329047629),(660,1117027414004367540),(661,42540407648905623353699518521550725320),(662,1135043461982617780),(665,140753260462174),(671,77682782163752040904728759),(673,1950092727538876448),(675,130853629116561),(677,1089970077414260850),(682,1711436585663012924),(683,599233709292125307270466224332),(689,17248469046),(692,1153040265755492497),(693,17181794535),(694,12215238750),(700,9335151508263267696812),(701,5111781311528352694316433182261328),(704,237501894344766),(710,14351864145614343323654),(711,41874454781686204860704915145269444633),(712,963869287847886934),(713,213311967100962),(714,224856839192610),(715,309521584070567435259049607223),(716,37783396492986990253768733),(717,3481969),(718,2810167),(719,3547451),(720,309517352055422027111600873532),(721,3547421),(722,3318049),(723,9445759905212325404817),(724,3187043),(725,3186983),(726,222108060123170),(727,2072814),(728,450391852064268298),(730,2810231495336818752194090049901950832896688223),(731,3285287),(732,13577366648683972329552),(733,3219763),(735,120409074057386),(736,4058707067570382782490),(737,1396182408629731366),(738,3219795),(740,3383607),(741,309521584070567438007627341874),(742,3449143),(744,42540427859477223155856831035442921504),(745,3383611),(746,36574286111353832382849049),(747,1049465169229701263),(748,117661771620438),(749,2842939),(750,140751246958737),(751,9798991939),(755,15053083660431359901748),(756,3547457),(757,1058466323519676623),(758,1139547611231781084),(759,14647165200672710262850),(760,1089990971021205705),(761,15052993570294320398402),(762,123624471422195407838773273),(764,1089991520709894349),(765,77380587498749893323432143),(766,3318091),(767,1139536064547520712),(768,2097263),(769,40378910950394528386575340148883947546),(770,272373408220917990300324544582),(771,981886983818403975),(772,3514703),(773,3187027),(774,14942313105852063088706),(776,9150562459341049888929),(778,8929264583050610270409),(780,130853629149330),(781,6957500395825312273116320630243360),(782,1630371791766306890),(783,8634067138824709480654),(784,8781708649256550097071),(786,8966104026352964985036),(787,1044962122311065775),(788,126453636186214),(789,133050705952882),(790,9298253512118510493911),(791,85771705958428),(792,136349240836216),(795,37783396502004084039499810),(797,1058466323251216591),(798,76171477315259724014436486),(800,1153046863697617041),(801,12349530287),(802,1445718706264408119),(803,3416427),(805,3481963),(807,119859250954395),(808,128652659441770),(810,7626750578432100552246624554573879),(811,36272091640017462015500322),(812,130306826453197),(813,119858981978175),(814,7342821598852384894694997286027371),(815,1139547611231649980),(816,287236849790274271574143680582),(817,3449203),(822,136355885326525),(825,15235211398),(826,8670987648569691291822),(827,102264246083645),(828,127007955738710),(829,8929291605748087439565),(830,8523377663334973759667),(832,1859767),(833,13356032146),(835,14362001432),(837,6715403066234830438534),(838,117661569917023),(839,122408203798455938494070850),(840,13691846830),(841,227056533880891),(842,8781686127410928017613),(843,14698496147),(847,9298230999068712870090),(864,83572682702872),(879,9298001285247925452954),(894,11806479223652149010464),(895,11585118278274758623261),(897,1253430),(899,102264380375098),(900,76473745623141674552754376),(902,113259496652878),(903,140751985573981),(904,14315123807345938333762),(906,119856566419546),(908,15369126022),(910,8412701700842472407194),(912,1693419988130267197),(914,309521584107528491697550639166),(916,1026919683100868776),(918,1135006073687965820),(920,136351656902713),(922,119860593279071),(925,1058448728716075162),(928,1094503917571096746),(946,9150548933144977547322),(1009,1094495120404390089),(1010,15436726383),(1011,1612349146718330947),(1012,1612349146718330915),(1013,125359158403281),(1014,1071970524325290126),(1015,995408229805039670),(1016,3383655),(1017,1058459725644292241),(1018,33248928441669358700707866),(1019,102816283074587),(1020,3449209),(1021,3088705),(1022,4464575988282283245624),(1023,1761454),(1024,309521583849251543470790049826),(1025,12215238719),(1026,1153040266158522525),(1027,13892706439),(1028,2535588437306138396800538095796304),(1029,227056533880894),(1030,36574064795464792835342392),(1031,1117021357562339383),(1032,8412701705241391390923),(1033,77380181643354275163816080),(1034,233103847833662),(1035,8117553800062038524103),(1036,3481959),(1037,9150422813659485626426),(1038,23021416409799219217973986595675617911937942208607),(1039,4464634540025644253246),(1040,96218006110353),(1041,12215132223),(1042,74962182506742967994745030),(1043,1094495670428688586),(1044,8929215044004330725581),(1045,6161482769035916886042),(1046,1026940026280878283),(1047,71939498959765728715653262),(1048,114859759342597480827494432),(1049,4612167960768430080062),(1050,120960977617043),(1051,1058448728514674830),(1052,1094478076094898346),(1053,125359158263965),(1054,235302871089214),(1055,4058707068669693190194),(1056,136353334550648),(1057,1116978477548412987),(1058,102816485294234),(1059,10738622606),(1060,133605830336563),(1061,130855776673958),(1062,12483739711),(1063,77681896602935217295507598),(1064,8781690634858376061063),(1065,12483674206),(1066,9482671416007141482631),(1067,133603213598854),(1068,1094478076094660742),(1069,2028466290842674116885172300431366),(1070,14020088512500382261301),(1071,1121529913046130869),(1072,2028466291749516060052333485178886),(1073,1153060609203740843),(1074,37782437010074333683646490),(1075,9445759907415308107930),(1076,1139547611231568050),(1077,136351858401432),(1078,113811198836890),(1079,41875712504040265271772694675039445084),(1080,1544801199621603384),(1081,3481935),(1082,9445854496202495033497),(1083,37783211994023252910866464),(1084,3383643),(1085,3416379),(1086,3948017612972844769342),(1087,1135026967227105375),(1088,138548264091772),(1089,837755852756664378),(1090,30226244885683271100694562),(1091,1026942225773895887),(1092,1139536064547512480),(1093,1040449725382910154),(1094,230904824578110),(1095,76473708765682324085145753),(1096,1139536063943147673),(1097,139103523545288),(1098,9150404814659709632569),(1099,13651113095330943262770),(1100,1139528363737342043),(1101,1153060608197214364),(1102,125358554357967),(1103,981902378725531702),(1104,125908712865887),(1105,954875284611547270),(1106,15975443351874511831069),(1107,1396207701826396210),(1108,36574286084318489246892064),(1109,2629943),(1110,18740527167546322309062681),(1111,140754468774108),(1112,3449175),(1113,3383639),(1114,13651153631026661310546),(1115,138550679928895),(1116,1117010361103884343),(1117,1117010367546572857),(1118,9187514494833246453960),(1119,3416445),(1120,140754468774076),(1121,1139547611231617208),(1122,16309330098),(1123,102814740168794),(1124,129205167055014),(1125,128657558978707),(1126,1135028616763613340),(1127,1062978718233223343),(1128,17181565103),(1129,18136064262251954405949466),(1130,117653516001335),(1131,11806195462790361382941),(1132,1139547611231699122),(1133,1094504467595583658),(1134,3416411),(1135,2842967),(1136,1094503917571162290),(1137,37783212003029904557326396),(1138,9445872513350522175704),(1139,1040432130981970062),(1140,8486484121853924925523),(1141,8929260079443331440723),(1142,138548934582331),(1143,1035930179346415677),(1144,1089973374874959933),(1145,5111766435693264153259062564683808),(1146,13208413752811003101222),(1147,10805305398),(1148,16309330130),(1149,3911160132179350274058),(1150,9445872510601139028172),(1151,140754200338616),(1152,133605831155925),(1153,3383659),(1154,37783396492995787353686090),(1155,309521583775455566025487679544),(1156,1071970524056526990),(1157,7505070975485792990906023131537458),(1158,3383667),(1159,1711436585058926652),(1160,1445724207044067388),(1161,37782879880554190159151136),(1162,37783211921947516931080224),(1163,37783211921947516662448157),(1164,3121515),(1165,1117010369157464159),(1166,623996742129925866005423947832),(1167,37783396497499936804012088),(1168,1071959527396843662),(1169,7342868640573877739147092720189547),(1170,28714165183877209697525786),(1171,2028448957264014187361744988487686),(1172,445884951620042758),(1173,3416435),(1174,140751784247456),(1175,1071971074416164999),(1176,1058449279075868826),(1177,13651153631026661179442),(1178,4612203964823887077408),(1179,7707625170971151912696707281289250),(1180,139104932946151),(1181,1860055372762202186),(1182,136349642858551),(1183,8356662278288005366263019322441762),(1184,120960977617083),(1185,114857251076325507358163036),(1186,12214722614),(1187,14020088512500852293692),(1188,1117005969499996217),(1189,9003105606939157643476),(1190,1094503917571219669),(1191,1058466322848465038),(1192,309521584070567438007828676663),(1193,1693419987257720888),(1194,1094490720478625975),(1195,71939646596776408078729384),(1196,284754923200821343185275166746),(1197,34231393805919915317557137914024165402),(1198,13651108582383788974135),(1199,9187550532427432255689),(1200,3505151620222382506009),(1201,140753260429406),(1202,1666466560019808338),(1203,990912328639144083),(1204,1071960626908471438),(1205,284383374490713566738237427853744478763299172619026466),(1206,14362615894),(1207,103366643630227),(1208,8781677098768579002536),(1209,13892960399),(1210,1695887),(1211,9298248997517256466510),(1212,9445759906865351352480),(1213,13892731023),(1214,73450324125320197769986182),(1215,3449191),(1216,1026942225773961416),(1217,1026942225639629000),(1218,114363102478511),(1219,1103507267595632840),(1220,125358889951436),(1221,140752254009501),(1222,136904500256972),(1223,114359947468889),(1224,1026942225236975816),(1225,118761685827751),(1226,14362550358),(1227,125359158419656),(1228,13872496542762007986201),(1229,1139531665762648237),(1230,141302076489870),(1231,66499000725604620700360911),(1232,1153058408300879929),(1233,833265998635532440),(1234,77380440032889742756085960),(1235,15680227917992938782762),(1236,1040450275608510671),(1237,71939720325195463474405518),(1238,125908712800351),(1239,133605831123122),(1240,8929215044004330766538),(1241,1117012568180719711),(1242,981897978263421023),(1243,981904030141407378),(1244,981897980679020598),(1245,981897978665754648),(1246,8539496118570510738765132255911974),(1247,140751985549472),(1248,9445849976108381110424),(1249,119861130412127),(1250,125908444364895),(1251,128658297176175),(1252,963883579753939039),(1253,1094477526070542490),(1254,11806479191216354689056),(1255,140752253952160),(1256,1153060607526248608),(1257,1058460275534569647),(1258,1053959974374162527),(1259,117661569777759),(1260,117661570023519),(1261,9445854487404791562400),(1262,1035947775424774239),(1263,119861130149983),(1264,1761304),(1265,120960977551507),(1266,1053945129088696474),(1267,1121521665500774557),(1268,8195009592078595304595242908794914),(1269,1425569),(1270,1071960077957980330),(1271,8781695141208057569449),(1272,1094498968963555482),(1273,1058466322915647686),(1274,10537353358),(1275,963870386017157263),(1276,9445854496201354322089),(1277,1153058410180837545),(1278,1053962723422486682),(1279,1094498968359362743),(1280,36574286183415275114184760),(1281,309521584070634995852476137528),(1282,1425471),(1283,12766097270135124099163),(1284,9298217483321558556876),(1285,1099011915513651410),(1286,76473745663669121114865820),(1287,8634067138824709456076),(1288,11806479191216153165853),(1289,8929070911221921120426),(1290,120409141239986),(1291,3514715),(1292,125358889861273),(1293,16712032487),(1294,134702725243050),(1295,68916704768358342830153928),(1296,113811198918798),(1297,1157529020164047004),(1298,17181794511),(1299,9298253517067185127626),(1300,1071971074416623761),(1301,1094477526137757831),(1302,1099011914909311159),(1303,120407261945998),(1304,623996742129903339752762695772),(1305,1094478076094898330),(1306,8781690624962771632329),(1307,15680227915793647288390),(1308,36573806468986317969023032),(1309,1612355193965133894),(1310,170428060852274),(1311,71939572733229025648525512),(1312,12550643854),(1313,71939720325196013834436806),(1314,228705801322558),(1315,96720928460606467012493344),(1316,114363102445743),(1317,209464347836478),(1318,37783212003037601273184318),(1319,9445868009750827507913),(1320,129207314825421),(1321,9150657044280013168838),(1322,17181761743),(1323,120409141239978),(1324,9445872510050443632828),(1325,75264598424583762018476232),(1326,15973343367),(1327,109416789780675346681192522),(1328,140751985574062),(1329,36272091640017462015459362),(1330,9445872501803837882528),(1331,3547447),(1332,3514711),(1333,1042471548207216034317949435960),(1334,77380587624863328548651225),(1335,1842040973782655010),(1336,127005942538415),(1337,71032878431571747421151432),(1338,73450914556265487358607560),(1339,36574064750411202160902169),(1340,9445872510601139028177),(1341,14765744275),(1342,118761685926023),(1343,71939646596776410226475208),(1344,35063092015411040652771390),(1345,284758853980834210783664201807),(1346,1135041812513849533),(1347,1094498968694874259),(1348,136903963369680),(1349,623996742166823858302160109778),(1350,111829881547431942942285874),(1351,1139544312092729548),(1352,2040046),(1353,27506309415048039130251290),(1354,842273196279382070),(1355,9187573052624927908041),(1356,136903627743435),(1357,1094495119531794579),(1358,502641438866647457640632434748),(1359,1094503917638443206),(1360,74962182506741865060286606),(1361,1058460275534569670),(1362,1396179110363332663),(1363,69823878770938177635631308),(1364,70730683825120790760251596),(1365,1094477525197996179),(1366,1121529913046163637),(1367,1711502556964552764),(1368,77379665143526311039574161),(1369,8781690624412680052871),(1370,34760122465543010581405728),(1371,8486470664938361307336),(1372,1396207697866981431),(1373,1499310),(1374,1094504467595583690),(1375,990912328974688403),(1376,8670987648019868377263),(1377,76171255841751290015031391),(1378,9298276039463033012434),(1379,71939794188743398680805580),(1380,916177787583101432530488442964),(1381,1022640630961644136171813126228),(1382,1067478470241165512),(1383,5192920855579188991284660489879752),(1384,1071983720075436198),(1385,633901773638313853795610091674),(1386,73450951463264434129682638),(1387,1089975025887764626),(1388,886453928234821572930602188806),(1389,1090000317138518221),(1390,13892968618),(1391,8781587041621183152263),(1392,1540294300586934359),(1393,1094478076094660755),(1394,309521584070535899066608844832),(1395,9445854487405596868768),(1396,1121521666105155729),(1397,127005338452137),(1398,103366643761299),(1399,1071952929991278631),(1400,9335079442422691332250),(1401,1950092727270432806),(1402,103366643679386),(1403,8412701705241055789210),(1404,76170997447705630625464474),(1405,3505147116622755110937),(1406,6604362253341659758617),(1407,1466502),(1408,71939757263726204840788110),(1409,102816082534545),(1410,8966135548799832473746),(1411,1094498968963571890),(1412,1094498968963571893),(1413,73450582456316567458594962),(1414,1035947774887903327),(1415,1071952928380665990),(1416,810742502202212376),(1417,41210976801786665147971782842500407496),(1418,14362820694),(1419,309521584107429387213759315997),(1420,140752857792632),(1421,1878064824006098994),(1422,11437499272096421175334),(1423,125908511481958),(1424,77380440032882043557167256),(1425,37783396497499936803749944),(1426,1071983720074961031),(1427,13872514559911175979064),(1428,1499222),(1429,128657693171867),(1430,99517547561103),(1431,12765628834750780792858),(1432,9445854487405596893344),(1433,4243179011357081313305),(1434,1035947225669755014),(1435,9335174031210079281335),(1436,71939609680763667063554182),(1437,8966189605742276296870),(1438,76473487157030168680571050),(1439,995415378779332754),(1440,9445872510601138765996),(1441,9335128990265130844331),(1442,9335124487216131694765),(1443,11745247375),(1444,1253439),(1445,8670996654669971448011),(1446,9298248970029465772060),(1447,15705358447),(1448,12322906976431257542726),(1449,55500015417953798553689371923616022542),(1450,11806461176817912307744),(1451,9445656307027733094548),(1452,1761343),(1453,12214992959),(1454,128655075131455),(1455,1089999766509469807),(1456,39050697307854865712761597436983967794),(1457,1089950283050459253),(1458,1135040156668993653),(1459,7707939644315490162489976549113916),(1460,77380550596252897046167708),(1461,1139547611231781052),(1462,8486321992267675230262),(1463,9445867992705645412508),(1464,788223404419457159),(1465,819754099772031039),(1466,100066027626524),(1467,125358554357905),(1468,616567288062735275347752321212),(1469,579425459663930110099156222086),(1470,990912328639144093),(1471,1116992773615460380),(1472,614090199095229372318837227688),(1473,614089292400864661346956189867),(1474,65894353330339971014918343),(1475,9187528014429429596364),(1476,4237653393172309381272387603001052294428246045),(1477,9150548930945954291766),(1478,136355079921832),(1479,9150269687976640061527),(1480,117112015798416),(1481,120407731691654),(1482,8597218685024632193230),(1483,17181794479),(1484,188030850416707),(1485,1071974920559378566),(1486,1499307),(1487,9150657044280012767398),(1488,131403853971519),(1489,103366643630214),(1490,117659958689855),(1491,17181761711),(1492,9445759906861592846490),(1493,9445759904665791201440),(1494,1026942225773961431),(1495,8154438261760695328822),(1496,125908444364911),(1497,9298276039463032750258),(1498,1058466322848276625),(1499,981897980947456058),(1500,71939683476728467378503822),(1501,108203104102101054196080678),(1502,1071950179332767806),(1503,9298194954321929101383),(1504,1135043460975263849),(1505,130854166061198),(1506,9187505489833484738763),(1507,9298230999068712468650),(1508,1117025763930816617),(1509,1117021365884239977),(1510,1116991675178483832),(1511,927827293534535741),(1512,109411845440759198718222378),(1513,13651113095330339184727),(1514,1026942225639727261),(1515,1062978719843999914),(1516,1135043461781430389),(1517,76171477310752275358351477),(1518,124806650757288),(1519,1026919682631073959),(1520,8929206002164486258781),(1521,932341341542989959),(1522,75264044977220606186086554),(1523,9150404784419448447030),(1524,56220991008664177236181048),(1525,1693419988130259000),(1526,129205234262191),(1527,1099011914909573335),(1528,1094495120471548039),(1529,1711436585058926621),(1530,940911810296795772580843454524),(1531,102816283074603),(1532,12618117945200271351833),(1533,1153058407831904440),(1534,102816283967635),(1535,309521584070634995852744572988),(1536,8781636570220223348891),(1537,71032878391039350506381512),(1538,62476251402708054862894843431422951458),(1539,73148646149317541103878290),(1540,936862535235338264),(1541,1053941280395296874),(1542,77682413129787528500084943),(1543,1026919682631098536),(1544,1067478468093370536),(1545,130853628108839),(1546,98967590600848),(1547,76473745663672971553325268),(1548,1035926881885814886),(1549,136351656837177),(1550,233103847833659),(1551,8634058061797673951294),(1552,10738679943),(1553,6604429826028103753754),(1554,140754200338648),(1555,1153060607526371536),(1556,8966099522201299599494),(1557,76171108344370893549854890),(1558,1393961290849892361498300701257628800432488473),(1559,34760676020988159155691546),(1560,108202919603130170765598758),(1561,1053955570891857998),(1562,564566249851307184059699069068),(1563,810742502202245148),(1564,111829881506892948957519927),(1565,601707776203323071159241900200),(1566,113648177664765879021682744),(1567,73450656238788712510881960),(1568,1135035762783133774),(1569,114857251076358489888112700),(1570,626472924476817994559859818664),(1571,9298276039463033053394),(1572,15235473591),(1573,1117019716349255887),(1574,9445723875319016439903),(1575,37783212003037051517370430),(1576,8781708649256549761158),(1577,77380403004281510008455320),(1578,633900261411065122790011240592),(1579,73148720008358027855495338),(1580,8043618171438351753274),(1581,41875712504039052324094469025546354744),(1582,5192896090430731024417472435093664),(1583,8486484108109022879815),(1584,846820508149126330986011484239),(1585,76171108353383043224281258),(1586,8634040080387332194393),(1587,1153060607526305952),(1588,102816619585670),(1589,8486466127797655748697),(1590,1711436585663037497),(1591,1062978719843737770),(1592,62478827583202574231374084364131311672),(1593,601709891971126388097375912136),(1594,1761463),(1595,126456320352314),(1596,15436218479),(1597,69516998214038361620414516),(1598,76171108344370892542984326),(1599,103366643679389),(1600,846779546565034118),(1601,116562259992720),(1602,102814740168732),(1603,136351187067000),(1604,129204361707662),(1605,1116995522328051832),(1606,846824135369716860208856891479),(1607,1035941176476033082),(1608,16711803041),(1609,113811735830663),(1610,119860593033311),(1611,1071970522512900230),(1612,113811198722182),(1613,14228791503),(1614,64984375035303529540280412),(1615,623996742129925866005424955484),(1616,16711983319),(1617,113648325292738574818271257),(1618,42540346754629952011812179985523400904),(1619,1135026966690234463),(1620,16040911009),(1621,119860593172575),(1622,9445723877518039695455),(1623,981897978934190108),(1624,96719821601908401335894048),(1625,633901773601456399394958663889),(1626,633901773601456399394824396960),(1627,8412679184494072807519),(1628,963886882517270623),(1629,48663507418500731387707447),(1630,2620647934904192379174597362920194989604954167),(1631,9150675060328125620431),(1632,8781690629361355063503),(1633,8671010164919097753807),(1635,977399330868134008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be4662c9590ee5 0x36457b4cc98fba 0x106c07886b106fa 0x329c5618b1695ef) (w 0x2bdc64a4b178afe 0x2bd257bc41b01e2 0x86c3ba8ccb817e 0x22a2666c20b11da)) (q (w 0x33462bf8ccf96ca 0x2622669c28308b5 0xa0c0814cd58d62 0xdc4232845b08ba) (w 0x17943fc89530a7a 0x3334072857f048a 0xba44824cd78706 0x4445cf8c19120e))) (q (q (w 0x4340818651021e 0x254440870d0c56 0xba621488cb0706 0x241e46580950c61) (w 0xcfc56280950211 0xe4c465890705d2 0x26d405780d285d3 0x23c4da40398072)) (q (w 0x24f417480d3812a 0x2bdc2c185890ac6 0xdc2174c39d00ea 0x12a463980bf17d2) (w 0x3b4071857f04b6 0x161426184c70d22 0xcfc52846918706 0xe4c457828d1312)))) (q (q (q (w 0x1a46348841a920f 0x28c05f8cc50fb9 0x1be452884a9067e 0x241c3488cc70eba) (w 0xe4c20d80e301da 0x1d41ce82e90e62 0xb940ad803a8d23 0x335c317403b8936)) (q (w 0x2cc04a89e10212 0x23c52884a9067e 0x2f1c04a810482b7 0x56c4c4843d0236) (w 0x16242c1839d0e62 0x56e208808f00ea 0x1dcc37c80e512b1 0x28c05f80b30fba))) (q (q (w 0x1b6452884a9067e 0x1a442b1815b198e 0xe4c1ce80750e62 0xdec54f415b85d2) (w 0xe4c1c18b171516 0xe744dd81db135a 0xb964d980751372 0x2c3224dc15b1959)) (q (w 0x14f44a9846505ca 0x39450885e50ff2 0x26ec0ed83830afe 0x26cc03a89b9073a) (w 0x25401c42e5994e 0x10441728caf192a 0x26b44c4849b0b12 0xe4c1ce82e902b6))))) (q (q (q (q (w 0x1d45d7874c8073 0x86c07288a882b7 0x15fc3e68bd90de2 0xf8c1c1898105d3) (w 0x23e44c0449b87ca 0x50c0ed849b067e 0xe4c1f08cc7073a 0x1a461fd87b28937)) (q (w 0x1dda483cc330946 0x1c7a57bc57f183e 0x143c57b8801121e 0x22fc2b088a90a22) (w 0x14f410d83d10bc6 0x39450885e50ff2 0x26241f88caf0afe 0xe0c4d68893194e))) (q (q (w 0x50c24d89b303b6 0xb9401c815b073a 0x26241f88caf1126 0xe40ad849b135a) (w 0xb9634887948073 0x76407785630839 0x3342348c0750e62 0x2bde07880e30436)) (q (w 0x1f5a586c0f10d76 0x182c25184251592 0x119c38888770b52 0x14e221bc4370a62) (w 0x1e0c21b45a996c6 0x21dc25184a7086f 0x24343fc85a90a62 0x284410d85e10bca)))) (q (q (q (w 0x1aec1d7836b0afe 0x38c586838f0722 0x141443b453181e2 0x1b5c305c4a30436) (w 0x38c29886d50db6 0x3641e5453181de 0x1a6c298833f1593 0x1a4420b80ed01e2)) (q (w 0x21436845318072 0x86c5ec891501ca 0x1f343788bef161b 0xf9412f843d0886) (w 0x14c41e883e107be 0x14c601c86910afe 0x16241f188af0bfd 0x1ae2298c0390a62))) (q (q (w 0x265c20b8b1781e2 0xe42988b638f92 0x38c5b288768a63 0xaf401d4baf81e2) (w 0x31c466987188077 0x10f408b811b087e 0x128401d825f023a 0x28442f287f9175e)) (q (w 0x160c348857f0436 0xd0407880ed01c6 0x105420b8ac90666 0x1b9201dc0390a62) (w 0x97c65e84a9017e 0x158c01d86f10dee 0x2b2419980ed00ea 0xe42988417082a)))))) (q (q (q (q (q (w 0x2fc4ac87748077 0x1bec12f84a90146 0x1a4401d87cd0fbe 0x3b407180750ac6) (w 0x105c20a8ac90666 0x2b2419f80390a62 0x1c6201dc039082e 0x2c343784c33811e)) (q (w 0x2c3612f857f0f9a 0xcfc47c8a8b050d 0xf841ef83e5161a 0x1a44298803b07a2) (w 0x1624613403b8072 0x14c401d8b628a63 0x32ac20b403b8072 0x26ea586c03b0072))) (q (q (w 0x28445b1c0e5010a 0x86c48786890bd2 0x2d8c48a4c278afe 0x309c1724b639586) (w 0x26cc03a89b903b2 0x2c3441d8caf07a2 0x26b401c85ff194e 0x32ac20e42e58076)) (q (w 0x3082613c03b0072 0xb7c46789b50186 0xcd44c8825f01aa 0xaa421582870686) (w 0x17fc61385830816 0x26b4586883b0072 0x86c5b182e50076 0x2c341e8883b195e)))) (q (q (q (w 0x26cc0ec85ff194e 0xe401d89b9135a 0x283a01cc0750afe 0x106a01dc2590672) (w 0x2044e442a98c22 0x105c46583ad05cb 0x270c4e289970d1a 0x265c62646118072)) (q (w 0x264601c89c3138a 0xeb4172c07d05c9 0x5d457d8762936b 0xf2c27e86cb017e) (w 0x26d419c83a506ca 0xff44e189c5132e 0x2dc61089c8936b 0x26d437480b3016f))) (q (q (w 0x158c1fe868d082e 0x265c03a8991000a 0x264601c89c3138a 0x283a4dac3fd0f35) (w 0x184420b825906b6 0x27144e189970d1a 0x256c3a646118072 0x1cc403483fd0f2e)) (q (w 0x3b41e580a3017e 0x106c50c835b01c6 0x270c4e28075082a 0x283e1c686ca92b7) (w 0x308407180ef1152 0x2fc10289c90416 0x25442e5876302ea 0x7643cb89770f36))))) (q (q (q (q (w 0x1624002856307fa 0x2b6c12f833b12b6 0x265c48d89910c22 0x15fc01c89c51386) (w 0x39434d403980ea 0x41c0888bb28b97 0x1aea4adc04f0c23 0x1cc4508499181e2)) (q (w 0x1d42bf80e301de 0xe446880d49393 0x128c233891e961b 0x245410d86f50de6) (w 0x1aec48fc57f16ca 0x38c21483d11896 0x3bc39880f101da 0x241435b4b6380ea))) (q (q (w 0x261415586b50d76 0xe0c65f837111e6 0x3c43988b63082a 0x15fc07180ed01de) (w 0xdc6586803900ea 0x247a02ec04900b9 0xfdc170805d0b96 0x1cc43a3814307a2)) (q (w 0x260c41d898500ea 0x24b420d839d197e 0x2c3401c8371083a 0x1d12479cb1706e3) (w 0x107420d8983130a 0xdc601c837111e6 0x2472479c0f10d61 0xe741e8814303b6)))) (q (q (q (w 0x2aa4479841d0836 0xdc412d87c90eaa 0xdc6586803900ea 0x1a8458bc37f1491) (w 0x224c2ff841b01e2 0x1cf21b8c3710072 0xdc4479841d162e 0x325c06a43718072)) (q (w 0xe413f808f0b06 0x247a39ec3710b06 0x86c34d491f87ae 0x128c5b28b2316c7) (w 0x162435984670d76 0x1f6c48f87b29647 0x247e2c48b230dea 0x9fc167873d0d72))) (q (q (w 0x3bc0788411127a 0x160c01c80e301da 0x10461b880750ac6 0x184604781090c21) (w 0x2c8e2c4858304fe 0x158c0ec85cb123d 0x2cac183491f80ea 0x247c35c4c2781c2)) (q (w 0x2140a18c270092 0x10442c184171076 0x10a41b880391896 0xdfc427473d8e7a) (w 0x2c5c4b9884f8726 0x1cf61b880390e7a 0x2c8c64f898f0271 0x1f243e68b1f1552))))))) (q (q (q (q (q (q (w 0x1624208873d04b6 0xdc601c83710b06 0x2d9435d89170d35 0x38c1e884118afe) (w 0x1d439880f101da 0x105420e80ef0e7b 0x3c435c85ff161a 0x107407886b1083a)) (q (w 0x247e51280388bff 0x1314024837f0611 0x247c1b84aa98d62 0x2c360878c7c923f) (w 0x330c308842f011e 0x2c5e262858904fe 0x2d2c427898512e5 0x247c01c8371162e))) (q (q (w 0xdc448f8b171552 0x36c18243718072 0x106c1e483cd06f6 0xdc401c88111302) (w 0x23cc20d484f8bfe 0x17fc42787550936 0x228a24dc37100ea 0xd04199881d0572)) (q (w 0x105c56482cf0c22 0x16241b88b17132e 0x126c2c1803904fe 0xd542118aca84ff) (w 0x4e43e28bd90cde 0x302c11b8c711462 0x1f34504889517de 0x96c21f87c9163e)))) (q (q (q (w 0x10f408b84430236 0xffc2e28075023a 0x8de1b582e7075e 0x9fc40888170605) (w 0x160c2c48237132e 0x8de01c83710936 0x2724133c2670bc9 0xe0c07688b90dd6)) (q (w 0x1ea403a889f0bfe 0x9fe11b89dd0742 0x1f453989b70369 0x21fc13f8c53125a) (w 0x8dc52a88a10bfe 0x99c12241b58072 0x22e428f85730416 0x226420d83ad01c6))) (q (q (w 0x29544ee81b51126 0x17fc1c180390afe 0x1ea43ce88a1113e 0x6d603a82370742) (w 0x3b445c85990dd5 0x26144ef42678f52 0xe4133841b1306 0x228444f85ff0706)) (q (w 0x6d43d380750f3a 0x106a0dac2370742 0x6d443f889312da 0x6d611b83a11142) (w 0x8dc48089970551 0x132421681b50bfe 0x99e01c8585098a 0x2fc07a8be90d71))))) (q (q (q (q (w 0xeb4398835b0796 0x3b407780f1080a 0xe0c03a857f01c6 0x3d450c8c5281eb) (w 0x161426482670bf2 0x6d42ff82370072 0x3bc2fd83ac81eb 0xe407a83e30836)) (q (w 0x3d60da85ff046e 0xeb403e80810e31 0x8dc2ff80f504ba 0xf3406d830681eb) (w 0x10b411a8108836b 0x27c405f8b0484cf 0x2e7a13fc0750672 0x8d4154c103021a))) (q (q (w 0x1944482862a86ab 0x18a45c788810c62 0xa40b886a086e3 0xd541b8804f0612) (w 0x97c19d826704fe 0x6d415582bf0572 0x265c2c480ef01e2 0x3d400283a10b06)) (q (w 0xd5215cc039046e 0x20d21aac2350212 0x9fc12f4371868a 0xd546018695085a) (w 0xe842c1899706e2 0xe411b80f5000a 0xffe027892e875b 0x17ac19d83550b6a)))) (q (q (q (w 0x105c1d685f904be 0x160c2c489970572 0x3d400283a10072 0x12b41e542b9846e) (w 0x255c5c98053133a 0x160c03a8235173e 0x3d400283a10072 0x10fc08b843d046e)) (q (w 0x23e448e43ad8572 0x1c6224dc3d10782 0xffe2c1837107fe 0x2f6409c842306d9) (w 0x119c24d83ff0f8a 0x1f041d687bd147e 0x1f243e68a09112a 0x10f408b811b04b6))) (q (q (w 0x141d082b9023a 0x8dc07a85830b12 0x1ed201cc0750072 0x270a07ac79707f6) (w 0x25430840d381a6 0x107452489ea8273 0xe4069839904e6 0xae61d0896d046f)) (q (w 0x107414d8a4913bd 0x34c01c82370572 0x9cc58b8a42846f 0x94c11b80050732) (w 0x8de06983a10072 0x34c266839914c1 0x277c01c82370b06 0x8de0698237099a)))))) (q (q (q (q (q (w 0x141a15cc4110d71 0xdb6205825301b2 0x2541d6c1091619 0x2b241a0836d07f7) (w 0x8dc29885850816 0x30621b6c0390732 0x18ac0878ad1193a 0x22040888103021a)) (q (w 0x4e421486310ca2 0xeb404783d1012a 0xdb420b808f012a 0x8dc01c83990a62) (w 0xffe4da87aa86db 0x126e37583fd0dd1 0x2842283c36d0d19 0x1cc40a180e51222))) (q (q (w 0xe403a857f0922 0x126c1e889d507fe 0x147e1b6823707ca 0x50c2b9c0810e19) (w 0x1a242f4824501ca 0x158c1fe81d9121e 0x126c666851f000a 0x1d42bf83d107ca)) (q (w 0xdb44ea83ff1236 0x147e28382371196 0x275c386804100bd 0x142ccc2a707fa) (w 0x232c28f841b082e 0x141c1b682370072 0x254c2538c7a8a3f 0x179445f87f90ac2)))) (q (q (q (w 0x10ec28785110bc6 0xe0c07288a91422 0x10742b587310286 0xa2c03a857f0922) (w 0xf44283891b0072 0xdb411b83e50936 0x1584400853c8b8b 0x178c2f288bf0ff2)) (q (w 0x22a4508850f0a22 0x17ae2bf838d01ca 0x15ce0a1807d0ae5 0x7643bb870b0bd6) (w 0x1714002856307fa 0xf441f2849b199a 0xffc283891b00ea 0x147e11b851f06da))) (q (q (w 0x105c00283710b31 0x8dc01c851f0836 0x1e5a28fc50706da 0x56a2ccc7a707fa) (w 0x56e12b82530caa 0x1407283fd0ae5 0x56c348841d122a 0x86c4a386850ff2)) (q (w 0x15fc1e883e50936 0x141428382370072 0xd220adc36d1236 0x2fc1e5834980e2) (w 0x7644a887630ae7 0x106c002856307fa 0x1d428f859902b6 0x246c11b803904aa))))) (q (q (q (q (w 0x56e1b683ff0a0e 0x141c0ad858913a1 0x1cf20adc2370072 0xe6429884150272) (w 0x8dc0ad85830922 0x275c07886b90072 0x136429e436d81e2 0x179445f87f90ac2)) (q (w 0x3946668a110bc6 0x50c48d849b07fe 0xe641e883e307ca 0xdb420e89cf0706) (w 0x56c2c184910e62 0x8dc01c80750afe 0x9cc06e830882b7 0x5021b6c03902b6))) (q (q (w 0x160c1c0841501ba 0x9cc1cc823706da 0x105a06ec03902b6 0x189406e841d181a) (w 0xe412a82530732 0x56a06ec15b046e 0x50607886a111a2 0x9ce07880ed16c5)) (q (w 0x22a21b6ca490d41 0xe3413989611092 0x158c00280e30afe 0x9dc60444d980ea) (w 0x1cc406e84d90d82 0xafc133807501de 0x8dc2058371036a 0x1ae40ad81410072)))) (q (q (q (w 0x5042c480f11322 0x8d4524813684ef 0x56c01c807504ea 0xe341398cce846b) (w 0x9ce07880e30afe 0x1af226cc21b10ed 0x9cc36a86d70c16 0x9ce07780ed01c6)) (q (w 0x2724211893b0bc1 0x1f7437c87d30fb2 0x10a411a899104e6 0x6d415582bf04ee) (w 0x5042c480050816 0x3b406e815b046e 0x50603a80ef0e62 0x1a820dac2170a61))) (q (q (w 0x56c0788141099a 0xc24024836c8283 0x56c264803904ea 0x13c1a2809a842f) (w 0x1d42168c27158a 0x3740ad803904aa 0x9ce10b82370282 0x282434b823b0211)) (q (w 0xe41298273057e 0x20ba139c15b046e 0x105c1b8829b12f6 0x56c01c825704aa) (w 0x9ca13bc2370282 0x9ce11b827707c6 0x56c216895b184d 0xeb213bc2170282)))))))) (q (q (q (q (q (q (q (w 0x105c13b82bf0476 0x9cc50c889100fa 0x56c01c825704a6 0x25f211dc2370282) (w 0xf0c1e080e1009e 0x273c21683e3158a 0x1d42c184c50922 0x5040ad803904aa)) (q (w 0x85e11d8217046e 0x9d411a89f30851 0x85c0ad82370072 0x1242e58410846b) (w 0x8d42178a09184e 0x5040ad803904a6 0x8dc1f283d1042e 0x2fc42080e08477))) (q (q (w 0x1f7437c8b330ee6 0x1d4398823b0eba 0xf9410b814102b6 0x16d211dc143046e) (w 0x8d44f9804f14f6 0x8ec20b829b105e 0x8dc01c825704aa 0x85c0a080dd02b6)) (q (w 0x3841e28304846b 0xa6c4e7815b046e 0xe40a08583083a 0x56c11a84cd12e6) (w 0x56c0da8236846b 0x21ba0dac21701ba 0x10bc5048c27009e 0x105c2c1835507a2)))) (q (q (q (w 0x8d450c849100fa 0x3740a08217036a 0x94c12b823702b6 0x2b5448340398072) (w 0x140c2b089a50942 0x23342f18915117e 0xe6c544824507a2 0x26e44e1821b03ae)) (q (w 0x26b465789bb194e 0x38c2c580750afe 0x37601c80ef01da 0x79a0a0ca8913ad) (w 0xe7c2a4851d021a 0x2fc404788bd172a 0x32a40778075067e 0x3c44eb84050b16))) (q (q (w 0x1d3c1fe874c82b7 0xff436641b580ea 0x56c0a042178d96 0x3c42c580dd0b0a) (w 0x324401c40dd8072 0x13ea06ec0dd02b7 0x8d62a689fb1346 0x47408b81e711fd)) (q (w 0x161424284b0846f 0x8d40f385710232 0xfbc46189fb1642 0x1d42c580ef080a) (w 0xe407881410a32 0x122c181414181ba 0x28414e842d098a 0x2c8411a85711126))))) (q (q (q (q (w 0x3bc11b84050a92 0xe428c80750b16 0x10b2050c14101ba 0x8ee4a58a2514aa) (w 0x99c50681ad11b1 0x2f145f289e3017e 0x197c1d1823b144a 0x5040508a89082a)) (q (w 0x1d411b80dd0a32 0x3bc07680390b16 0x86c48786b48143 0x178c45f86bb01e2) (w 0x3c434d80e3148e 0x2a1459040dd81da 0x1a8c0eb80dc8283 0x3c404a80d91746))) (q (q (w 0xf7c0a0814307a2 0x3bc2028cab07c6 0x244a06ec0750b16 0x6d44ea821b03ae) (w 0x15fc06e849b07fe 0x50c1e880ed01c6 0x3760778cab07c6 0x3c42c284c70d41)) (q (w 0xe406e858b0283 0x2ccc3b140dd8142 0x6d403a806907fa 0x16641d185730477) (w 0x10544e1849b042e 0xe42c580dd1512 0x56c05080ef01da 0x1dbc5f987748143)))) (q (q (q (w 0x17435540dd8dca 0x270c450898d05c2 0x107420d839b0742 0x17601c858b0142) (w 0x106c03a8237132d 0x28420e83ab074e 0xe602e80390b16 0x325202ec57f122d)) (q (w 0x39426c40a1863a 0x99e077841882b7 0x2541674273873a 0xa7601c840104ef) (w 0x1a6c27f821b15f9 0x20ec1ae83690b96 0x1a8c35886bb113a 0xe418b831900ea))) (q (q (w 0xa76069829d085a 0x1cc415cc5cb0571 0x34c18c807505c3 0x15ec41d809d0072) (w 0xc3414e84291896 0x34c01c83d1062e 0xa740428142853b 0xa743588888853b)) (q (w 0xe418c84090802 0xecc616429d81a6 0x1adc5b286b3193a 0x1ad435686af0d76) (w 0xc6435c869d0d4e 0x34c09c84291896 0xec440443038072 0x1b5c2338505193a)))))) (q (q (q (q (q (w 0x1b6c36986cf0daa 0x10a4625830d0db2 0x34c09c83030072 0x22bc44e4303810a) (w 0x162401c8313151e 0xc4c17f85ae86ab 0xa74181858901a6 0xc646418039081e)) (q (w 0x106217fc0d30072 0xc6418982ff19aa 0xc0c2c480d30072 0x1764069429d853a) (w 0xa7417fc0390742 0xe6c13b80d2853b 0x227418b8ca5053a 0xa741cd858b184a))) (q (q (w 0x9de17f803901a6 0x1f8c19f89970c3d 0xe0214ec2770072 0xf6421b42ff8532) (w 0x251c23584a70946 0xebc2d48af7175e 0x1a6c10d80e304ee 0x1adc35c80f101da)) (q (w 0x178c45f85e1121a 0x1a6c4e485e50ff2 0x3bc07680750e62 0x1572181c36b01e2) (w 0x14ec33888bf0cee 0x1cc435c84a30a0a 0xb840a1436d80ea 0xf7c1f28b77010a)))) (q (q (q (w 0x9dc01c807507a2 0x2cc34d42e1853a 0x1a64009815b1842 0x56e04284a30a0a) (w 0x1cc40ec856304e5 0x56c35a437180ea 0xb0a0adc37104ee 0xe41b8c3cd05a2)) (q (w 0x56c35c439f84ee 0xccc1a08b770d6e 0x9dc01c82e10c3e 0x1aea0adc29d0606) (w 0xe41ef829d96ee 0xccc14e42e184ee 0xb8413b80390c3e 0x254619415b82b6))) (q (q (w 0x32cc257415b82b6 0x22bc30f833f0666 0xe40ad858907c6 0x221c01c415b84ee) (w 0x97c4c4899e853b 0xa7401c83170626 0x1ac40ad8277053b 0x56e01c815b0632)) (q (w 0xf8c4cb87e3149d 0xe6c2c58c250072 0x75c1088ab485c3 0xb0a181c6990d4a) (w 0x106406c83cd1532 0x162c1cd8c25053a 0x56e13b815b05c2 0xa761ef80391972))))) (q (q (q (q (w 0x1ac444343b184ee 0x9dc1d883b38632 0x25443b143b18072 0x166401d8cb68783) (w 0x9dc01c81d912a2 0x1d8c0ad89c5036a 0xe7c05f806907fa 0x246c1d8827700ea)) (q (w 0x56c34643c582b6 0x10641ad8cb6880b 0xffc2c4861f080a 0x9dc01c89c5078a) (w 0x2f8a1e2c3b102b6 0xc5c0a280d5004a 0x25443b744058072 0xf1418c86b706da))) (q (q (w 0x1d40ad80690072 0x1014432441183b2 0x1a642e586a50026 0xce41e580a30166) (w 0x101601c83190676 0xc4c20286b104bd 0x76401c83170632 0x1a8c1d88277078a)) (q (w 0xe41e2831900ea 0x2c140408108880b 0x1d444e833b0672 0x9dc20286b10072) (w 0xe41e283190762 0xe41e283190d72 0x206c4a886b6880b 0xf1418c84110e62)))) (q (q (q (w 0x1d40ad80690072 0x2e2c1b687588823 0x56c03a84110d6e 0x101401c83c50632) (w 0xcec040801286db 0x1ac401c8319113a 0xec413b80390632 0xc6435c836d078a)) (q (w 0x1aea1b6c039078a 0xdb41e280390632 0xbe448480e086db 0xbee1e682fd05f6) (w 0xec413b836d017e 0x1b1a17ec039078a 0x266436286d7154a 0x33243ae436d80ea))) (q (q (w 0x17942e487f906da 0x1cc452380690bc2 0x3b407780a3017e 0xd7c20c8af101c6) (w 0x22741aa850306ca 0xbf42c488af11fa 0xf141898319062e 0x9dc01c80750762)) (q (w 0x2ba44eb42fd82b6 0x38c18143558832 0xc0e03a86b70d46 0x1dd43ef8b330df5) (w 0x3b4181875f0db6 0x265c01d430380ea 0x2ddc1ef803a86bf 0x271413b803913ae))))))) (q (q (q (q (q (q (w 0xf941cf403b82b6 0x166411d86e90166 0xff413b82170076 0xee03a815b00d2) (w 0x15244d284510b09 0x227419d851b04fe 0x162c13b8409081e 0x9fe17e8039062e)) (q (w 0x8dc13f88871661 0x162c13b803900ea 0xc64181427f85fa 0x9fe01d827f0072) (w 0x110c21f81e70aa1 0xf7c44e811d022e 0x162c13b80750802 0x79e01d803905fa))) (q (q (w 0x9fc0f386b11661 0x162c01c803b0632 0x232c4fb41e785fa 0x2fc0ad807501c2) (w 0x10241b8415b84ee 0x9dc05f803902b6 0x1004612888682b7 0x9dc17e858b0072)) (q (w 0x9fc17d803884ff 0x9dc0f380bf02b6 0xc4c18b870883cf 0xbf42c588af0072) (w 0xea13fc27707c6 0xee0f3827f02b6 0x162c1d5829d0831 0x9dc01d80ef05fa)))) (q (q (q (w 0xc64358897882b7 0xec07783ab02b6 0xe413b82fd0b16 0xda450582868077) (w 0xec5b783f706ba 0xb6420384010812 0x20ea0adc9c30072 0xe40ad80a18142)) (q (w 0x284657415b935a 0x56c561891501ca 0xf4401c857f0422 0x76c5db89ad194e) (w 0x2864d980751372 0x265c5bb87e313ad 0x27120f3c3df0072 0x79c21e844317de))) (q (q (w 0x126c11d859883cf 0xe45bb82b88477 0x1d4398814307a2 0x163a13bc3df07ca) (w 0x1f345ec86f101ca 0xf440f382770f92 0x2860a180a107ca 0x16641fe81db0781)) (q (w 0x6d41ff80691236 0x2ccc65741e780ea 0x56c07a85f11076 0x270c4d689b9176e) (w 0x17207ac03900ea 0x2fec2a481cf0a06 0x32e202ec0390546 0x28407a83df05c2))))) (q (q (q (q (w 0x270a050c0390286 0x2fc430840f58272 0xcfc15e88f91312 0x1e4a09cc03b104e) (w 0x1fe427d842b12a6 0x104c2f281750a06 0x15fc0728a1115f6 0x6d40ed83fd0076)) (q (w 0x2da0a1c91b071a 0x126a05bc0b301da 0x1d8c1ff80b70286 0x34c09c806907fa) (w 0x4e410b80750142 0xea05bc0d30142 0x165c3e841438ad6 0x17943fc80f11946))) (q (q (w 0x38c2bf8211048a 0x1ae456481430642 0x2dc05080d311ee 0x1a9403a873101e2) (w 0x56e07886bb01e2 0x1b943b88ccd15c9 0x6d62bf88650ee6 0x1bec3ba89590fbd)) (q (w 0x172c0a281b50ebe 0x20b45bb82db093a 0x2cc1c183931312 0x56c43384190146) (w 0x284069803b0072 0x1d439880b703ce 0x6d604783fa82b7 0x32ea13bc03b0b06)))) (q (q (q (w 0x9fe03a87550422 0x3441e5806b00f5 0x10641c182e90166 0x1dac3e2822904fe) (w 0x46c12e87c90f9a 0x1d4398815b023a 0x34c05b81e704ee 0xad4499406b8142)) (q (w 0x1784492890d0146 0x38c07682450d7a 0x1cc41088b610832 0x1414368803b0afe) (w 0x1d4362817d0db2 0x1b6c36386d704ee 0x34c05b806b042e 0x2b2420c406b8142))) (q (q (w 0x2de2c5833f0736 0x162c01c83550d1a 0x28403a8237016e 0x2de035858b01a6) (w 0x50c115833316f1 0x106452780ed1592 0x50e2c580390736 0x263420c80ed0475)) (q (w 0x162c01d814315b6 0x2714663854882b7 0x110c12d825d087e 0x85a0f3c58b0a5e) (w 0x2dc0f3814302b6 0x1ae05080d300d6 0x2862c284c70e69 0xe43f1833f050d)))))) (q (q (q (q (q (w 0x26c42b82c8816f 0x15ac336801f016e 0x10042038ccb01c2 0x2fc01c80750812) (w 0xce465b41438076 0x50c09c83cb138a 0x1ac01c80f5017e 0x4e6082820881eb)) (q (w 0x1520a1c07515ae 0x27141048b7702a2 0x7c0a1808f00de 0x10241ef8ccb01c2) (w 0x15601d80bf0072 0x124c04a814314ad 0xd0401d80bf0b0a 0x2fc1e683cb04ee))) (q (q (w 0x3084038814282b7 0xf2c0ad868d1996 0x3d406980bf00aa 0x162c05040f580d6) (w 0x172050c03b01ea 0x265c5bb849b0b96 0xe41e883df07ca 0x6aa02ec1e70b16)) (q (w 0x124c247820909ea 0xffc02e83cb079a 0x12a44c680b7042e 0x1d42c280a1017e) (w 0x3d42c5856b03ce 0x22f202ec03b00d6 0xe6c52789a50a56 0x15ac0f380391386)))) (q (q (q (w 0x287a050c03b0b16 0x219c07889d7149e 0x15425483cd0796 0x79c02e80a1017e) (w 0xe403580f50b16 0x13140da40558076 0x1ae02a805d8076 0x10f453983390c75)) (q (w 0xe8415f8a09144e 0xec03a806b00d2 0xe402a83170626 0xe8402e80688143) (w 0x253a02ec05500ea 0x278c1d6804f0502 0x282421e842f132e 0x1314050805d057e))) (q (q (w 0x15418b83130076 0x1ac355404f8072 0x15401c83190742 0x282421e871c80bb) (w 0x13c02e80bf057e 0xe402a8313062e 0xb94042804f8076 0x1f41d64055809e)) (q (w 0x1314027805d8102 0xe2027c0550076 0x1560278589196a 0x22bc01c87e318e5) (w 0x162401d80d307c6 0x2e5c4ec406b809e 0x1ac01d804f0b12 0x13c2c4803b0ad6))))) (q (q (q (q (w 0x22bc0a0805480d7 0x162401d80d307c6 0x82202ac06b009e 0xf2c249881300ee) (w 0x8ec5c880bf1362 0x162401c80ed01e2 0x13c06985af07c6 0x2cc11d40398076)) (q (w 0x22bc01c8867017e 0x13c2c480d307c6 0xe60358055042e 0x223c20c8adb1319) (w 0x1ac01c80ef04e6 0x162406983e3115e 0x13a01cc03b009e 0xe401d84c50b5e))) (q (q (w 0x1a6201dcbbd0073 0x394372404f8b96 0x243c3d940558d8e 0x1d60eb869880d7) (w 0x2732050c0f70d49 0xcf459740b78462 0x1b3c07286ec81a7 0x2cbc0f7890e81eb)) (q (w 0x192c50b867f0902 0x8c460e883d1016 0x1aa0a0c0390946 0x308c30141438422) (w 0xfda0adc0390462 0x2b5421582df06c2 0x6d6190887c8357 0x310a0f3c1cf17e9)))) (q (q (q (w 0x8440ad41ef8422 0x5061588140842f 0x2dc04b80850e61 0xe411885810bd2) (w 0x8ae0a086f48453 0x38c61081410ca1 0x85c051808f0452 0x8c452288bf03de)) (q (w 0x2a9a10bc03907a2 0xe42d0422991f2 0x20ec14589368477 0x9de0f080b684e7) (w 0xf4410b8a4b0285 0x1e520a1c0390462 0x50c10bc4b70976 0x854054815a8287))) (q (q (w 0x22fc13986e8842b 0x8c41e88a45042a 0x1e4438587770f1e 0x2a72139c0390422) (w 0xd84562869f0642 0x1f9456a842b0942 0x9cc01c83d1096a 0x24a2139c7990422)) (q (w 0x112422686e30246 0x2ac2888265012e 0x157c49b8467015a 0x1b9c10886f302b6) (w 0x9cc0d586ef0dba 0x22fc1e882150286 0x8c4446897f148a 0xa2c19b40ab8072))))))))) (q (q (q (q (q (q (q (q (w 0x1ef43c0871b1076 0x18d42138a3a84ff 0x1f9c49b859504ca 0xf4413f84670fd2) (w 0x14442878ad50872 0xf442b0855f0942 0x291445f847909c2 0xe4118888d12fe)) (q (w 0x2a2c5038a2684ff 0x84413f429d8072 0x2ae055814304e6 0x160c4ce801f0759) (w 0x1ae4076831d083a 0x8440ad80a3011e 0x2ac3e486f91076 0x12ec0a183d1042a))) (q (q (w 0xba055c14304e6 0x16b43d885fd04ca 0xc44250851115aa 0x24dc2b0855f049e) (w 0x291441e88bf0c12 0x1dec23c823107a2 0x1e3425d87130f5a 0x2ac3db80390422)) (q (w 0x2e1c2a4402f8286 0x162c1f683f1184a 0x8442af85030157 0x85445f81ef0456) (w 0x8c41e88217148a 0x20ea0a1c039005e 0x2b5454b81ab0882 0x2aba0a1c02f0286)))) (q (q (q (w 0xf4446689a50422 0x38c4f3415b984a 0x15240e782a3016e 0x17a42af85030a9a) (w 0x8c452288bf0b02 0x84401c858b184a 0x162c612815b1076 0x8c452288bf07a2)) (q (w 0xbc0a187e50072 0x56e5d388528287 0x30944d241ef83d6 0x152422984f8842b) (w 0x7be01c81ee8457 0xd741b4822b0701 0x132c22d422b8b16 0xbc2c581ee84cb))) (q (q (w 0x85428188e284e7 0x12ec11883d1119a 0x50c13982110f1a 0x9ce01c802f0b16) (w 0x1ab213fc0f70d59 0xfb413f841d16ee 0x1ebc017858b04e6 0xa743ed402f8286)) (q (w 0x1f34522887d11ba 0x257a0a1c0390976 0x4f62a7813d0996 0x9ce04780951101) (w 0x100c0ad402f805e 0x56e01c81eb005e 0x14ca13fc42d0c59 0x100c13f803903d6))))) (q (q (q (q (w 0x1872017c15b005e 0x6d4562415b8562 0x1bd213fc7db085a 0xe4118887d076e) (w 0x23c04b8b04856b 0x291446e82b48573 0xad635680390462 0x7bc21682b90642)) (q (w 0x16240f580f10d52 0xad435441ef842e 0x2ddc14c83810642 0x162444d81ef083a) (w 0xfac1e8821703d6 0x16241f9889b1126 0x10720f7c02f03d6 0x140214cc31d01f2))) (q (q (w 0xae658282b580de 0x7ac164c5890a65 0x7be01c802f03de 0x27c27d81c70469) (w 0x11bc151842d04e2 0x152461288c31126 0x10b204fc5870a32 0x224a11ac2b90452)) (q (w 0x6d43e042b98732 0xae20dac79111f2 0xbc0f584031136 0xbe01783f303de) (w 0x240c562842102b5 0x37411d867f0642 0x1dbc3ba86e50436 0x1cc422b40dd8ec6)))) (q (q (q (w 0x2e9c06a41ef8072 0x39436042d9919a 0xb8604780950c5e 0x2e845ae823b116d) (w 0x32c435d42e583de 0x1fbc11985810bd2 0xe41e8873105ca 0x3c42c284cf02ca)) (q (w 0x18b45b442e5842e 0xba407182e485d3 0xb642168ac50642 0xf4401780dd07ee) (w 0x321410d888085cb 0x1640f7820b15ea 0x7be0478097012a 0x7ba174cbcf0f35))) (q (q (w 0xf4401780dd042e 0x37617082e50816 0xe410b8a4b1885 0x191c2818a5e85cb) (w 0xac45228c4f10fa 0x37604280dc85f7 0x1b940ad891917e5 0xbf63b1876f0eea)) (q (w 0x7ba181c40b0b09 0xb820f7c217010a 0xc0c0f78313810a 0xa1c210845905fa) (w 0xd741b083930702 0x233401783d101ba 0x16040ec88a481bb 0x25c01c884d0e92)))))) (q (q (q (q (q (w 0x21402a41ef8dca 0x7be017877503de 0x1dca17ec35d156d 0x6ac3f2802f03de) (w 0x233c06a41ef81ba 0xb7c16981ef0607 0x3740d582fd07ee 0x196c52240dd919a)) (q (w 0x102c06a858502ca 0x16206ac039119a 0x22fc06a8a45012e 0xf443d984bf00d6) (w 0x86c01787670f1a 0xe406e87b90dda 0xb7c169830281ab 0x3540d582fd07ee))) (q (q (w 0x233401780dd0ece 0x37601c82fa81ab 0x59606a858b05b1 0x1b7a0d5c0391489) (w 0x147407886a501b2 0x162c1cd821509ea 0x23340178165117a 0x8ac52d40d981aa)) (q (w 0x5962c5839b184a 0x23340b280d916d1 0x35606a839b0b16 0x8140c5814b0e51) (w 0x24431e40d9840e 0x215c4f241658132 0x28cc05a810483df 0x6dc2ad422b9072)))) (q (q (q (w 0x21e4325867f02b6 0x128c15883b90c46 0x2f5411441b78072 0xc84169c3ed07e2) (w 0x1dbc3ba8773036e 0x11141e8876b0ec6 0x81446e825085b3 0x85c172820b148a)) (q (w 0x192c0ad42518072 0xe415883b90c46 0xeec3fb893685f7 0x1f6452288dd117e) (w 0xbec3c1871f0f7e 0x20ec14582510286 0xf44210843d09ee 0xc841f883ed042e))) (q (q (w 0x173445342fb8072 0x20ec446817515a2 0x1e443cc874d04a2 0x94601c821707a2) (w 0x20ec13c899315a1 0xbf65d384030996 0xbf43e081b70f91 0xc8417d82510286)) (q (w 0x102c20180590452 0xf442658ba702ca 0x50e1f883ed088a 0x1ffa0dbc0390ad9) (w 0xbc06a82d90286 0x11bc13c813c8287 0x8a461284f31076 0xfc42c5839b0156))))) (q (q (q (q (w 0xa0c42a40ab87da 0x132c0958460827b 0x140453e88568453 0x2d4082820284a3) (w 0xbaa05ac85910ae 0xe400b42798996 0x354055814285b3 0x11fc5fb806a8157)) (q (w 0x13dc5228647117e 0x59417e865b0842 0x1ee43d984a307a2 0x1ce401c87af05a6) (w 0x2c406c41438ece 0x1ebc05a82830452 0x5ac21082e28453 0x19fc09582791206))) (q (q (w 0x874110806b0022 0x128c26582290416 0x1d9c0a187390f66 0xbc1e880ab0f72) (w 0x21f2008c21701aa 0x1dbc3ba823b0472 0x31fa055c3d10ec6 0x18dc3ec414381da)) (q (w 0xa2c2b0855f0e3e 0x307c41d88bf10fa 0x6d452282e504fe 0x3343368a2d00b2) (w 0xc8410b83d10416 0xe42168361158a 0x2b1419080ab0286 0xbc008842d06c2)))) (q (q (q (w 0x196c40540ab81aa 0x19b40358a2d0cfe 0x50c01c83d10416 0x2ac3b387b9085a) (w 0x4410b80d5005e 0x25c42680dc8157 0x1d8c3b7821707a2 0x215c10440cd8eea)) (q (w 0x2904026816701bb 0x23740d542298162 0x162c11485848473 0x2ac01780cd0ada) (w 0x272a114c03901aa 0x8ac0658279820a 0x10b404c8a870197 0xbc06682290457))) (q (q (w 0x322066c0d50022 0x152410580d90546 0x22fc281806b13f2 0x8ac32d8a45189e) (w 0xfc42c5839b1076 0x1ecc1b0821707a2 0x4421687af0f72 0x2ac01780cd0ece)) (q (w 0x33439c803901aa 0x165429385f28023 0x1db40d4850f08ce 0x19bc14e8937187a) (w 0x202c46e88bf0ca6 0x1d2442681d9148a 0x1d843b487050ed6 0xe425d87750ee6))))))) (q (q (q (q (q (q (w 0x26404883ac80d7 0xfc441d828b00d6 0x1dac06a83d107da 0xbc3b18011098e) (w 0x372035c03910a6 0x27b2055c0b1012a 0x352064c2450416 0x2ae00881510156)) (q (w 0x7644de40cd80d6 0xe4066856c81bb 0x1a92035c06b02ca 0x309405089e716ee) (w 0xfb4017858b0736 0x2ac2b640a181aa 0x28601c806b0142 0x1ac2c585330021))) (q (q (w 0x24404c80cb0072 0x852008c0d50142 0x2ac39c406b86d2 0x46008802f0ece) (w 0x1d9c1e8884d10f9 0xfac11a83210ede 0x2663b582b907de 0xb22050c589172d)) (q (w 0x443b180990072 0x2e9c00b402f805e 0x249a04cc0390466 0xee405380a5055e) (w 0xd5c27c83210776 0x37429c81230a06 0x10b43c987fd08ce 0x29143fc88dd0132)))) (q (q (q (w 0x8cc1458217111a 0x1e544a4874d1126 0x1e443c687990dd2 0xf443c787770e16) (w 0x26601c80110b12 0x15b2052c1b50f5d 0xe40088589174e 0xc74078841c814f)) (q (w 0x1ad443e86ac8157 0x162412883210156 0x29415c8893085a 0x264017801107a2) (w 0x208c02c4099814e 0xbe0178099014b 0x2662b18ba70e5d 0xbc2c48b97002d))) (q (q (w 0x2e5c40180390022 0xfcc01780110b12 0xe43fa40178022 0x5c1cd809e805f) (w 0x2f74622409f8022 0x27c2c38962814f 0x25c01c8011002e 0x5e4bb87988023)) (q (w 0xef204fc03906e5 0xe41bb40cb8072 0x35601c8378819b 0xefa091c03906e9) (w 0xe417941658072 0x6d601c82f48353 0xbda114c03905dd 0xe4501422b8072))))) (q (q (q (q (w 0x94601c883e846b 0x202a13fc03914ed 0xe40e9429d8072 0xabe01c8a0083a7) (w 0x160215cc0390e49 0xe444642c98072 0xb8e01c883c85a7 0x62172c0391029)) (q (w 0xe42ea40198072 0x7de01c81f685d7 0x1a4a0bdc03902f5 0xe423a42ef8072) (w 0xbd601c83b685e7 0x8b217bc0391065 0xe4540422d8072 0xbf601c881e85f7))) (q (q (w 0x2932181c03916a5 0xe45ff43178072 0x9be01c826e867b 0x12521a0c0391839) (w 0xe42e043558072 0xdb601c8c2e86bb 0x1ff21b8c03918b5 0xe462743738072)) (q (w 0xdde01c8c6086eb 0x2e621bcc0391019 0xe4646439f8072 0xe601c85d08743) (w 0x3321d8c17105b1 0x147461d43b794d2 0x9a406a43b99296 0x86010813a8777)))) (q (q (q (w 0x5ba09dc5db05e9 0xfe43d242f58bae 0x3dc35b43bd8562 0xf0605b8770877f) (w 0xf160e78a7105b1 0x9121fbca710eb5 0xc7435b43c5878a 0xfee5bb86b687f3)) (q (w 0x2d021fec0f10d6d 0xf4448743ff8a4a 0x1f7c10d86f68803 0x101e02386b6880b) (w 0x1026040807d0c55 0x8c4108829d127d 0x103e12089368817 0x18aa208c8bf0355))) (q (q (w 0x104e023884714ba 0x5a425a814506b9 0x28c315802514ba 0x2c0c410806d0ee2) (w 0x1bdc35b80e3008e 0x90420486d701ca 0x16244c544278e86 0x1136036862a886f)) (q (w 0x10020c7c18f17f9 0xf9411744018416 0x114e098846288a3 0x16c222bc5051331) (w 0xca401744598346 0x11861948164805f 0x118e0788b770835 0xb6223ac17d11a5)))))) (q (q (q (q (q (w 0x3dc20c426584ca 0x2ac532448187e6 0x3b420c448581e2 0xca406a448b87e6) (w 0x97c1f3833a891f 0x125c1688ac68677 0x124633182d287cf 0x5f4128449389e2)) (q (w 0x126e53482e2892b 0x6a224ec4110ab9 0x2c6c0d543bd877a 0x12c62a182c8895f) (w 0x1cda26cc0e50d0d 0x13643758b151606 0x13ce4d382e489b3 0x17a26cc4d90d55))) (q (q (w 0x15c61a44f796ee 0x1e603c80ce80af 0x1272067c64b05c9 0x19e439b449d8946) (w 0x5bc010816a89ff 0x141e07788908043 0x146e12f827513e5 0xa6203bc0770331)) (q (w 0x190444981998752 0x147657982c88533 0x12e45d2874f039e 0x32228fc4ff0f46) (w 0x1472064c151098e 0x1c3a292c7a30972 0x119417b8375061a 0x230c2a785030f56)))) (q (q (q (w 0x1e9400283ab0a9a 0x75c3668585098e 0x12e428f85251176 0x1d3c3d384ff0f46) (w 0x13fe5d28737000a 0xa7228fc1511911 0x14ae3d28525896e 0xa7425c856b0f45)) (q (w 0x14ae5d280050a56 0x7942a68a1d0b21 0x7960028bc7085e 0x8424c84550a9d) (w 0x44c509816102d6 0x54426381e50232 0x73c0348737000a 0x1d3c0eb86cd1176))) (q (q (w 0x15342818c6c8043 0x1401087a50946 0x14ac33f88bb039e 0xeac27f84e10f56) (w 0x1d3c0eb86cd1176 0x1414c86aa8043 0x75c36680210f42 0x12dc28e40218e9e)) (q (w 0x1451241e58f4a 0x13fe0998be288ab 0xa7425d84550f15 0x79426c80c90bc2) (w 0x1cdc3a78ba50042 0x2354122402180d2 0x17843a784d90416 0x4641ff41e5974a))))) (q (q (q (q (w 0x284458186ea87ff 0x1d3c26c86cd03ae 0x26545d2873700d2 0x115635587ab0bc2) (w 0x14ae3d080050531 0x26c00e8b4309ed 0x3840b8816900da 0x1cdc3d0804701e2)) (q (w 0x1aac29580210242 0xa7423c81e508aa 0x1e9204dcba5096e 0x84090809b1192) (w 0xb8a010c0690e6e 0xac427940698c12 0x8744b8409b897e 0xac40b241e58442))) (q (q (w 0x1d443a687590652 0x8862088560843b 0x1d2222ac9970831 0x1d5a279c23100b2) (w 0x17ca27bc75d12a6 0x8e2295c311061e 0xedc1714533897e 0x150e2608269076f)) (q (w 0xc5a110c2110441 0x12dc171456d8a0a 0x1f6c1eb86f48ae3 0x33e06784828ae7) (w 0x2a922bdc1d90ee5 0x514179457f8486 0x7de0be81f68b03 0x1e0a2c7c59d1549)))) (q (q (q (w 0x165e124824d08fa 0x33406a834f0661 0x15741ac85128663 0xa7433f82110442) (w 0x8c429287d68a27 0x1b44b745258ee2 0x16762c489ce8b33 0xa622d0c0ed139d)) (q (w 0xea414642998b12 0x131c31043a9874a 0x16d62c181708b53 0x1e543c98a8d0f15) (w 0x2b9a2e0c78d0f2e 0x162c41d85dd01ee 0x123e134848e8b8b 0x1c242e5c2231335))) (q (q (w 0x11c4237800f1126 0xfbc2e5400f88be 0x172e0498c6888bf 0x17463da88970f65) (w 0x17562a188eb0245 0x13be27783290ba1 0x31ba2e8c4cd05b1 0x1b443645d782a2)) (q (w 0x28142b188d08bb3 0x2f0a2edc2330e9a 0x176c2f5c4cd00a6 0x23438645f1940a) (w 0x176e2ed85f10126 0xc221bfc37f1669 0x1662168c30b05a2 0x14fa0acc18f02b2)))))))) (q (q (q (q (q (q (w 0xc2e0c884fb0ace 0x13ee41c85990209 0x19cc4ff830b12a9 0x27fa185c09309f6) (w 0x63c038815902aa 0x5662ed82d882ab 0x25c13c80bf1851 0x16140aa81910126)) (q (w 0x46459e418f8616 0xd946598c5c84f3 0x3042185c41918ce 0x146427c43658882) (w 0x14fe2c388e489f7 0x122a2b3c259151d 0x1624240448b8b12 0x10de1f984368903))) (q (q (w 0x12220d7c587035d 0x132c4f744898992 0x17ee25c88f48be3 0x235a2fec2df0cf5) (w 0x161c1ff45ff8462 0x180e51c85da87ff 0x26aa305c4cb14b9 0x3f447d4611899a)) (q (w 0x88611882208c3f 0x2dea1d4c3ab0751 0x12fc0a0462180a6 0x169e07585a68283) (w 0x15a2311cc25159d 0x1324013858306fe 0x12418280f1060e 0x162463343058632)))) (q (q (q (w 0x189625f8bd086ff 0x1272242c5890909 0x12dc1ba449d896e 0xdc6297837086eb) (w 0x5c21d8c5830761 0x4a40b440238046 0x2b7416c4129809a 0x186e30d81228c5b)) (q (w 0x170a31ec589115d 0x2b3418345c39156 0x28c0fa43078fda 0x59427486248cab) (w 0x6d462f879c89d3 0x13bc47541b5877a 0x3421dec4af1256 0x7843b940d182be))) (q (q (w 0x76c157415f8d8e 0x2d611280b489df 0x8961a181950a01 0x17b22bdc57b0e91) (w 0x2da0b0c65f02c2 0x86c3ba466d83b2 0x27a338c8ed0dca 0xd9424f467384d2)) (q (w 0x2f843ef4365892e 0x19de01f822a893f 0x99a035c36300d5 0xc430f43638b16) (w 0x2fca0f8c1f303e2 0xc742e2461f8822 0x104448745c593ce 0x12042ce89868823))))) (q (q (q (q (w 0xc64558467987e6 0x19ee2ee8bab1312 0x13da175c32905d5 0x12dc3b746859716) (w 0x8e611c8b2e8d0f 0x28ea344c2b10351 0x224a346c2690846 0x1e32348c3f30de2)) (q (w 0x11bc44946938976 0x1a5e28c89fa88df 0x1d8a34fc4bb0d95 0x12ec3cb46a98976) (w 0x1b364bf8a3a8d57 0x1bca372c1d70d9d 0xcc2384c6f905fa 0x172c101433184d6))) (q (q (w 0x88c2ba815d0e1f 0x234416c45758b12 0x1c6617385db0b12 0x56646882e702b1) (w 0x12ac0a7842f18ad 0xf8c22f85890ad6 0x52c387414f8aea 0x88c2c48585099e)) (q (w 0x1ec2255c719029e 0x1edc3d9879d0d1a 0x18564c48614899f 0x161426584850d41) (w 0x46c255845f131a 0x15d41f581190a52 0x3c43545298b12 0x41c0e28b4904f6)))) (q (q (q (w 0x28c39b802f026a 0x218c1018aed040e 0xf4411181190a52 0x12ac2c485850996) (w 0x224c38c814f042e 0x132c3a185750236 0x1ce425585890b0a 0x16242c284cb07c6)) (q (w 0x224a007c5750956 0x46c255800f0c2a 0x3e2ba83e308be 0x2dac515808710d5) (w 0x20e40aa815d020a 0x1624111800f0b0a 0x1b6414c86b8801f 0x60a09ac7c901ca))) (q (q (w 0x168c06380610342 0x2a4107835c80c3 0x53e0f086bc818f 0x29a0aac4c51601) (w 0x230c34b8c250366 0x2962053c5870cbe 0x2cdc113418387ea 0x61e0c381610cbe)) (q (w 0x6863b784230ed9 0x262a0d9cb6d0eb1 0x130c59d41c59076 0x89e42b873a8447) (w 0x29a13dc199132d 0x13431440a782c2 0x116c2a28a5282c3 0x2534152825e87eb)))))) (q (q (q (q (w 0x117e00f8a2e854b 0x1742255c1e106e5 0x1bca294c2e70bb6 0x1e7a2a2c7d50436) (w 0x10d43d687c317a6 0xef40d545758876 0x1acc54686b4877b 0x174653481228b47)) (q (w 0xd1a142c4c50509 0x6460c889ff00e2 0x115201dc5830075 0x285c06544558332) (w 0x126e24d80d48c2b 0x12c2346c0470d35 0x122437946978972 0x159456246d98dd2))) (q (q (w 0xd144f884f90796 0x1c415a456580e6 0x1c3e6238a7c856b 0x2dd238cc09716e9) (w 0x1c7615a862f0126 0x1a6a2dac12f0b69 0x18bc2da87258086 0x37416945b5856a)) (q (w 0x12e423383b10242 0x16d439286e30df2 0xad4317871d0b16 0x16d60998aa081bb) (w 0x160c39280dd0de6 0x3762c582b50c5e 0xb6215acb250b69 0x1b8206ec71d01ba)))) (q (q (q (w 0x12c37445b5808e 0x1b84346803a8e3b 0xb94325847f028a 0x37421084b70946) (w 0x1a6c295871c8077 0x137c1d885950dc2 0x12e437386dd0dde 0xcdc2c586f908ce)) (q (w 0x2fac1ab828f0a22 0x1be437386dd06e6 0xa7433786530b16 0x21c317428f8972) (w 0xa3c0a78b7f00fe 0x25fc51d844b0242 0x1bcc25c846705a6 0x1be401d86f50856))) (q (q (w 0xee06e84210b16 0xee01d85890df5 0x21e049808d0c5d 0xee01d80dd96ea) (w 0x1ba2147c6710961 0x12e425d86f3059e 0x12c4105859886af 0x2445bf8357051e)) (w 0x162c04a862f0e32 0x123 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17248731222),(5,122407096840672632358789126),(6,16376553619),(7,139100771770541),(8,1094496220117393614),(9,9799073926),(11,9298276038911934242894),(12,6775131977774495552084508932653128),(16,14362787926),(17,1071966124466552967),(23,34760676011998004210286618),(28,5192923322690090717264379289993248),(29,141303552901148),(30,6346400623068103950472),(34,15680227917992938979370),(39,85772108693537),(40,113811198886023),(42,837755302798901281),(43,4624926718781908451817054773846159),(44,102816552321087),(46,138554438934681),(48,71946777714169203276126589839881773082),(49,114861825377949682839814200),(52,22482370622),(53,9445854488505175679176),(57,133605830647955),(58,83572547854391),(59,1089987120515678387),(60,66496823744058005826723980),(67,12282200092),(72,77682782042148801570144284),(76,15503638582),(77,3984978655114472964138),(79,1540279456911474758),(80,16980467887),(82,12550848575),(83,1139547611231650008),(85,140751985516689),(90,1139544308938154118),(91,1441220604195176480),(96,8966176086144348250259),(99,495445990749585437),(100,96722736381154319212675104),(101,1558296054712582170),(102,188022394642502),(103,4058765635257266323498),(104,623988277582909994478114914452),(105,37782879880570134352855066),(106,188022327492678),(107,9445692335824752058508),(108,73450656103665879947215002),(110,10469498908),(121,1153046859469758609),(122,981870490875019297),(129,11208376454),(130,11476811910),(131,12013682822),(132,15234908294),(133,220458792681506),(134,11342594182),(135,11611029638),(136,12147900550),(143,194621209362531),(145,188022394642514),(146,161631833481222),(147,161635054706694),(148,96218677321863),(150,9482743473603058524335),(154,1139547053219913757),(155,71939609680754869359984774),(156,842270997189116038),(157,11621863147636018077725),(158,9482671416008282333319),(160,4612167954171158978619),(161,12617998493),(163,163831125205002),(164,1058466873409659027),(166,71939609680763667063554191),(167,702645112874147868),(169,102266259734699),(170,8670996655768945770638),(171,128655344099469),(172,2097359),(173,13356005718149586182223),(175,1116994972370288697),(176,1035924131361710182),(178,1558295504352788506),(182,8781690606818346254471),(189,940939013525403965817992208413),(192,11289668611578937106450),(193,9445872510049973665949),(194,34458075469069042502090770),(195,76473745663672971687288988),(199,16308986039),(200,8966135553199758074039),(203,950361788171845811),(204,140750978490513),(205,6863017558368784269427),(206,1071970522513064071),(208,8634112156672665083962),(212,12322920481182758551566),(213,27918188606),(215,1139547609419415733),(216,1153060607593193651),(217,8634112154473641828406),(218,6774904233079321851655148395945998),(219,1491118),(226,1153046862892695709),(229,11843327642267988451354),(230,101167351873670),(233,4612208486017445355549),(238,1441184319908610073),(242,71939498833651193106202781),(243,940911810296795740143035580473),(244,136351723962502),(246,76171255918323485374070991),(247,8966171564951662182534),(248,94904587999884968685109298),(249,1414163272303001626),(250,1414163272302936090),(251,4243246565351491977242),(252,9335174031210683621558),(265,11585118260682304167978),(266,9445854496202361077960),(267,15705161839),(270,7018293144695921571928420030791706),(272,563010433809350715),(273,1094503917571063974),(274,1094498968694907027),(275,8966176068551356661894),(276,12322920481182758551622),(277,12322920480632667160590),(278,4243233078742872473638),(282,37783396492997435614281784),(283,1153058409173926040),(284,33249408057015274947723290),(285,37782879880570134554337340),(296,495430047629762610),(306,1044962122311188542),(307,140752254075033),(311,495428948319420442),(312,1139547610224918688),(313,16913195132),(315,11806479223651947511833),(316,9335142475223409205418),(317,9445759907965063864465),(319,4464607495885274103833),(322,1058466322915647623),(323,8486475169637500305608),(324,4827792911128761491009546572906630),(326,76473708765686172980248776),(327,76169189527139077130223648),(329,1071959527396819099),(330,108202919603130170362896454),(332,139103522988177),(334,27716862014),(335,1121521666105155791),(338,8966176092744169758924),(340,9150657044280012587142),(343,4464634543873532084280),(346,9150657044280012824711),(347,13355938164155175641165),(348,37783396497501036584173630),(356,28991930430),(358,11585073225236054728730),(359,1040450275608486022),(360,1071970524526592142),(361,28186624062),(363,7674768884197953249422),(364,1425470),(368,118207970213921),(369,28723494974),(370,28455059518),(372,1135020366264647741),(373,36574286205931623916429337),(375,27716862011),(376,9187573052624927580329),(377,563010430520672298),(378,71939683485736766144856231),(379,563008784273375294),(381,4280162599537480450110),(382,544999333499174974),(383,972895731106586825),(385,6774904225824438300009259652792334),(386,13893189777),(387,71939831050698651388690574),(389,633901773712199918630247030944),(393,14429683745),(394,3394610784962907553862),(395,4612208496464550920254),(407,12470404365078758055954),(408,846853145309220564802562310151),(411,37782953631507185939152930),(413,9335079442422288679059),(414,37783396492997435882717244),(416,28455059515),(419,8966135553199758000274),(420,133055269994707),(426,563008783870550058),(427,7969961799533311418396),(430,495428948319354906),(431,73450877644756344293146824),(432,133605831188693),(433,136903963377817),(434,8781708649256550039720),(438,4243246565901516333082),(439,1666466566462398514),(440,623994928297965613554579521592),(441,544992185666748472),(442,563013732277125182),(443,103371644061172647422779471),(444,4464607518977232977976),(447,139102919458976),(458,1071985919098724522),(459,1026940026482163865),(463,22952984643),(464,103372086837123639960862807),(468,9335142501614775640217),(470,1135037963752849542),(472,141298385403966),(473,121510733422799),(475,495444343361421374),(476,5050921699085469258634026959601832),(477,1540287703248683087),(478,40213893525859268454825890510642069554),(479,133051712774258),(480,96722994631040267217993760),(482,11806956639297510801440),(487,120410617364555),(494,9482743481300378353868),(499,71939794188743398680830158),(506,9482698437606785097926),(507,8929264564356160307254),(508,133054934360178),(509,1089996468378017906),(510,16241664114),(511,1139547610627408053),(512,1711489367120257131),(514,1135040157474242621),(515,133052652183666),(516,16241598578),(517,2535600815195115667607728779911202),(519,7707625170971151912696707281076257),(520,4612181473216445268028),(521,8929296084604743196786),(527,1094498968963309715),(530,194620672491619),(531,16241279009),(532,16242262243),(534,15705358563),(535,16242229475),(536,16040878255),(539,16980246685),(550,133051309932658),(552,9298154429076471185580),(553,8781690634857772146863),(554,77379665157040955125342353),(555,113643639274792352479641625),(556,4316988505100032237578),(559,120407261945991),(560,12765664862997775466522),(561,1153046863698100369),(566,4427691511731091570722),(567,9335174025712857022685),(570,34758831188952601950732314),(571,136355079848104),(576,139102717714577),(578,139103523504273),(579,2435231450148756340742),(580,127007485976711),(581,16980312221),(583,12618090917005437362255),(584,24898289726),(585,4243246586793780822066),(586,4243246567001027969079),(589,495443793270063166),(590,563013732276879420),(591,9298249004116675018845),(596,129207314784410),(597,544992185666748441),(598,1728679),(599,4280162599536406544434),(600,495430047898206240),(601,138554371571884),(615,7261716727097430492021553269260367),(618,60149879276341713127301508844763824162),(620,14362001441),(628,60154584807748857885839356254906302490),(631,36574286183411974834413593),(633,100066296062006),(635,113648177664763678119362614),(637,1139547611231699154),(639,1040445325121503367),(643,139103523430553),(645,8375664078813198925959),(646,98967724851368),(649,7545365893840223684320120078295092),(650,7626493056676983223133020365422626),(651,921139219441970303187357696050),(653,581901642342913176529570226380),(654,495430047629762598),(655,129205167054990),(656,1139544311555645621),(657,1139547610359202005),(658,1860119702715973746),(659,1657393389329047629),(660,1958095),(661,15052993570294656000066),(662,1135043461982617780),(664,139102919524560),(665,190772448714814),(671,1139547611231748312),(673,463919145969901630),(674,1135033560404377661),(675,130853629116561),(677,1089970077414260850),(682,1711436585663012924),(683,599233709292125307270466224332),(689,17248469046),(690,9482743480200128585875),(691,139104530284757),(692,1153040265755492497),(693,17181794535),(694,37783396492997436956704830),(696,28723470398),(697,9298212941231439978587),(698,1666464917665529957),(700,9335151508263267696812),(701,1116994974383554617),(703,1396179110363324449),(704,770184263139549234),(710,14351864145614343323654),(711,1544797898066559031),(712,963869287847886934),(713,213311967100962),(714,224856839192610),(715,1630431715351429187),(716,12617998483),(717,3481969),(718,139102986510496),(719,3547451),(720,140752253952157),(721,916146359717779714712833548338),(722,3318049),(723,1153046863429214353),(724,1058470170803527855),(725,3186983),(726,222108060123170),(727,2072814),(728,450391852064268298),(730,85771638923292),(731,3285287),(732,13577366648683972329552),(733,3219763),(735,120409074057386),(736,7505090787060779112545627602010162),(737,1445722004530806822),(738,1121521662279524497),(740,3383607),(741,12550856883),(742,3449143),(744,235851150450770),(745,3383611),(746,846824135369770900105581944894),(747,1062978719843836079),(748,113811198836883),(749,639039),(750,140751246958737),(751,9798991939),(755,15053083660431359901748),(756,3547457),(757,13893034159),(758,1139547611231781084),(759,14647165200672710262850),(760,1044962122311000233),(761,15052993570294320398402),(762,123624471422195407838773273),(764,1089991520709894349),(765,1612355193964904486),(766,1090001416650145997),(767,1441184320109936669),(768,2097263),(769,4464575984983681261624),(770,272373408220917990300324544582),(771,981886983818403975),(772,3514703),(773,15503581319),(774,14942313105852063088706),(776,8634058125027579388046),(778,1932094823784333338),(780,130853629149330),(781,42540427859477222344168563296296173600),(782,1630371791766306890),(783,4612181473216445267997),(784,70730646931632093517963398),(785,633901471628318968662208479432),(786,13355924648408021327914),(787,1044962122311065775),(788,126453636186214),(789,133050705952882),(790,13892927550),(791,85771705958428),(792,136349240836216),(795,37783396502004084039499810),(797,1058466323251216591),(798,16980418780),(800,1153046863697617041),(801,12349530287),(802,1445718706264408119),(803,3416427),(805,3481963),(807,119859250954395),(808,128652659441770),(810,1414215499172503594),(811,36272091640017462015500322),(812,130306826453197),(813,119858981978175),(814,7342821598852384894694997286027371),(815,1139547611231649980),(816,287236849790274271574143680582),(817,3449203),(822,11806479223651947700256),(824,138550948626493),(825,12618036865563303231567),(826,8670987648569691291822),(827,12323069116463136194630),(828,76473598022154288945668241),(829,9445759904662569590929),(830,8523377663334973759667),(832,1859767),(833,13356032146),(834,931005871429888218025383362614),(835,128655343607866),(836,100949364703452945466384398),(837,6715403066234830438534),(839,122408203798455938494070850),(840,139103053611036),(841,119860592762970),(842,8781686127410928017613),(843,463904850506612768),(847,113259899117592),(852,113262180819002),(853,133054732320879),(864,83572682702872),(870,1896081970489475142),(876,6457063061564093480988),(879,9298001285247925452954),(882,981868287690743863),(894,11806479223652149010464),(895,11585118278274758623261),(897,1253430),(899,102264380375098),(900,74961887021006234675822620),(902,113259496652878),(903,76171477315281166639186055),(904,14315123807345938333762),(906,119856566419546),(912,1693419988130267197),(918,1135006073687965820),(920,136351656902713),(925,1058448728716075162),(928,1094503917571096746),(946,9150548933144977547322),(1010,15436726383),(1011,1612349146718330947),(1013,125359158403281),(1016,3383655),(1017,1058459725644292241),(1020,3449209),(1021,3088705),(1024,309521583849251543470790049826),(1025,12215238719),(1026,1153040266158522525),(1027,13892706439),(1031,1117021357562339383),(1036,3481959),(1040,96218006110353),(1042,74962182506742967994745030),(1044,8929215044004330725581),(1045,6161482769035916886042),(1048,114859759342597480827494432),(1051,1058448728514674830),(1053,125359158263965),(1057,1116978477548412987),(1058,102816485294234),(1059,10738622606),(1061,130855776673958),(1062,12483739711),(1064,8781690634858376061063),(1067,133603213598854),(1069,2028466290842674116885172300431366),(1070,14020088512500382261301),(1071,1121529913046130869),(1072,2028466291749516060052333485178886),(1076,1139547611231568050),(1078,113811198836890),(1080,1544801199621603384),(1081,3481935),(1082,9445854496202495033497),(1085,3416379),(1086,3948017612972844769342),(1088,138548264091772),(1089,837755852756664378),(1090,30226244885683271100694562),(1093,1040449725382910154),(1096,1139536063943147673),(1097,139103523545288),(1098,9150404814659709632569),(1102,125358554357967),(1105,954875284611547270),(1108,36574286084318489246892064),(1110,18740527167546322309062681),(1111,140754468774108),(1112,3449175),(1113,3383639),(1114,13651153631026661310546),(1115,138550679928895),(1119,3416445),(1120,140754468774076),(1122,16309330098),(1123,102814740168794),(1125,128657558978707),(1128,17181565103),(1132,1139547611231699122),(1133,1094504467595583658),(1134,3416411),(1135,2842967),(1136,1094503917571162290),(1139,1040432130981970062),(1140,8486484121853924925523),(1143,1035930179346415677),(1144,1089973374874959933),(1150,9445872510601139028172),(1151,140754200338616),(1152,133605831155925),(1157,7505070975485792990906023131537458),(1158,3383667),(1159,1711436585058926652),(1168,1071959527396843662),(1169,7342868640573877739147092720189547),(1173,3416435),(1176,1058449279075868826),(1177,13651153631026661179442),(1178,4612203964823887077408),(1179,7707625170971151912696707281289250),(1180,139104932946151),(1182,136349642858551),(1184,120960977617083),(1185,114857251076325507358163036),(1186,12214722614),(1187,14020088512500852293692),(1189,9003105606939157643476),(1190,1094503917571219669),(1193,1693419987257720888),(1195,71939646596776408078729384),(1198,13651108582383788974135),(1202,1666466560019808338),(1203,990912328639144083),(1204,1071960626908471438),(1205,284383374490713566738237427853744478763299172619026466),(1210,1695887),(1215,3449191),(1218,114363102478511),(1220,125358889951436),(1222,136904500256972),(1223,114359947468889),(1225,118761685827751),(1227,125359158419656),(1228,13872496542762007986201),(1230,141302076489870),(1232,1153058408300879929),(1236,1040450275608510671),(1239,133605831123122),(1240,8929215044004330766538),(1243,981904030141407378),(1247,140751985549472),(1248,9445849976108381110424),(1251,128658297176175),(1255,140752253952160),(1257,1058460275534569647),(1261,9445854487404791562400),(1264,1761304),(1265,120960977551507),(1267,1121521665500774557),(1268,8195009592078595304595242908794914),(1274,10537353358),(1275,963870386017157263),(1277,1153058410180837545),(1278,1053962723422486682),(1284,9298217483321558556876),(1285,1099011915513651410),(1287,7600743172038122463310),(1288,11806479191216153165853),(1289,8929070911221921120426),(1290,120409141239986),(1291,3514715),(1292,125358889861273),(1293,16712032487),(1294,134702725243050),(1296,113811198918798),(1297,1157529020164047004),(1298,17181794511),(1299,9298253517067185127626),(1300,1071971074416623761),(1302,1099011914909311159),(1306,8781690624962771632329),(1307,15680227915793647288390),(1309,1612355193965133894),(1310,170428060852274),(1312,12550643854),(1316,114363102445743),(1319,9445868009750827507913),(1320,129207314825421),(1321,9150657044280013168838),(1323,120409141239978),(1326,15973343367),(1329,36272091640017462015459362),(1331,3547447),(1332,3514711),(1333,1042471548207216034317949435960),(1334,77380587624863328548651225),(1335,1842040973782655010),(1338,73450914556265487358607560),(1340,9445872510601139028177),(1343,71939646596776410226475208),(1345,284758853980834210783664201807),(1347,1094498968694874259),(1348,136903963369680),(1349,623996742166823858302160109778),(1350,111829881547431942942285874),(1352,2040046),(1353,27506309415048039130251290),(1354,842273196279382070),(1357,1094495119531794579),(1359,1094503917638443206),(1361,1058460275534569670),(1362,1396179110363332663),(1363,69823878770938177635631308),(1365,1094477525197996179),(1366,1121529913046163637),(1369,8781690624412680052871),(1372,1396207697866981431),(1373,1499310),(1374,1094504467595583690),(1375,990912328974688403),(1376,8670987648019868377263),(1378,9298276039463033012434),(1379,71939794188743398680805580),(1385,633901773638313853795610091674),(1386,73450951463264434129682638),(1388,886453928234821572930602188806),(1389,1090000317138518221),(1390,13892968618),(1391,8781587041621183152263),(1392,1540294300586934359),(1393,1094478076094660755),(1394,309521584070535899066608844832),(1396,1121521666105155729),(1397,127005338452137),(1398,103366643761299),(1399,1071952929991278631),(1402,103366643679386),(1404,76170997447705630625464474),(1407,1466502),(1409,102816082534545),(1410,8966135548799832473746),(1411,1094498968963571890),(1412,1094498968963571893),(1413,73450582456316567458594962),(1415,1071952928380665990),(1416,810742502202212376),(1417,41210976801786665147971782842500407496),(1418,14362820694),(1420,140752857792632),(1422,11437499272096421175334),(1423,125908511481958),(1424,77380440032882043557167256),(1427,13872514559911175979064),(1428,1499222),(1429,128657693171867),(1430,99517547561103),(1431,12765628834750780792858),(1436,71939609680763667063554182),(1439,995415378779332754),(1440,9445872510601138765996),(1442,9335124487216131694765),(1443,11745247375),(1444,1253439),(1445,8670996654669971448011),(1446,9298248970029465772060),(1447,15705358447),(1448,12322906976431257542726),(1450,11806461176817912307744),(1451,9445656307027733094548),(1452,1761343),(1453,12214992959),(1455,1089999766509469807),(1459,7707939644315490162489976549113916),(1460,77380550596252897046167708),(1464,788223404419457159),(1465,819754099772031039),(1467,125358554357905),(1470,990912328639144093),(1471,1116992773615460380),(1472,614090199095229372318837227688),(1473,614089292400864661346956189867),(1474,65894353330339971014918343),(1476,4237653393172309381272387603001052294428246045),(1477,9150548930945954291766),(1478,136355079921832),(1479,9150269687976640061527),(1480,117112015798416),(1482,8597218685024632193230),(1483,17181794479),(1485,1071974920559378566),(1486,1499307),(1487,9150657044280012767398),(1489,103366643630214),(1491,17181761711),(1492,9445759906861592846490),(1494,1026942225773961431),(1496,125908444364911),(1497,9298276039463032750258),(1498,1058466322848276625),(1500,71939683476728467378503822),(1501,108203104102101054196080678),(1503,9298194954321929101383),(1504,1135043460975263849),(1506,9187505489833484738763),(1508,1117025763930816617),(1509,1117021365884239977),(1510,1116991675178483832),(1515,1062978719843999914),(1516,1135043461781430389),(1517,76171477310752275358351477),(1519,1026919682631073959),(1523,9150404784419448447030),(1525,1693419988130259000),(1526,129205234262191),(1527,1099011914909573335),(1529,1711436585058926621),(1532,12618117945200271351833),(1536,8781636570220223348891),(1538,62476251402708054862894843431422951458),(1539,73148646149317541103878290),(1543,1026919682631098536),(1545,130853628108839),(1546,98967590600848),(1547,76473745663672971553325268),(1548,1035926881885814886),(1549,136351656837177),(1554,140754200338648),(1557,76171108344370893549854890),(1560,108202919603130170765598758),(1563,810742502202245148),(1564,111829881506892948957519927),(1566,113648177664765879021682744),(1567,73450656238788712510881960),(1568,1135035762783133774),(1569,114857251076358489888112700),(1572,15235473591),(1573,1117019716349255887),(1576,8781708649256549761158),(1577,77380403004281510008455320),(1578,633900261411065122790011240592),(1580,8043618171438351753274),(1585,76171108353383043224281258),(1586,8634040080387332194393),(1588,102816619585670),(1589,8486466127797655748697),(1591,1062978719843737770),(1594,1761463),(1595,126456320352314),(1596,15436218479),(1600,846779546565034118),(1602,102814740168732),(1603,136351187067000),(1604,129204361707662),(1605,1116995522328051832),(1607,1035941176476033082),(1609,113811735830663),(1612,113811198722182),(1613,14228791503),(1616,16711983319),(1632,8781690629361355063503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c2f2820b14d5 0x112e0a880c915da 0x1bac1c6807d0d79 0x1be41c185890122) (w 0xcdc2ae44df8b16 0x2d3437386dd0ce2 0xec37d858b0df2 0x10c490803c866f)) (q (w 0x1a6c37080f90056 0x1bac1c686bd0b06 0x162c37c83830122 0xae26f862f0b12) (w 0xa3c33f81df066d 0xf62c586f9053a 0xf425c84bb0db1 0x18bc5a4802b0dc2))) (q (q (w 0xe241c286bd09be 0x162404886eb071a 0xae1c1858b0df2 0x1b8424485d90c5d) (w 0x12e425d86f30dd2 0x1201ec02b01c6 0x1be435e838d05c2 0x214002c02b0b16)) (q (w 0x77c29a896a8087 0x14e412085548123 0x1bac1c483850122 0x194c337867f0086) (w 0x162437d8b4d053a 0xec37386dd0dde 0xf4015858b0df2 0xac5a480048057)))) (q (q (q (w 0x2b942258670800b 0x1224317884701c6 0x12dc37486f500a6 0x2d3411a87090976) (w 0x2dfc37085890df6 0x1be401d86f7010e 0x1606e80050b16 0x2fac400819f13d1)) (q (w 0x183404885050a72 0x194c33f8663094e 0xa74169833d0ada 0xdd437386dd0dde) (w 0x2241ab402b8a0a 0x29441cb8aa68077 0xc9c19286ed0dd6 0x18d421282fb0642))) (q (q (w 0x6944008595069a 0x1bbc378833d0ada 0xdd437a86e70dba 0xea01ec14f0a0a) (w 0x227428d403b873a 0x108427583210c76 0x10e27085f903da 0x1bac0218ae10dd9)) (q (w 0x22cc486803b0087 0x1344374855b0cfe 0x14dc0a7803d0976 0x1bd42a986f10a76) (w 0xee28282fd06ea 0x1ba437a86f10085 0xe4c44e888a807b 0x13ac19089a91696))))) (q (q (q (q (w 0x1ba401e8c4b0842 0x22cc486829d0976 0x1bc4384803b0cde 0x14141ba86f50aa6) (w 0x15ac37a403b8df2 0x12e43798005007b 0x10e37c850506ea 0x1a6a044c46b0e41)) (q (w 0x143788b6908aa 0x24407c869a8123 0xac1a6838f0d7a 0xa7419e866f0112) (w 0x154c01d83830086 0x1a6a015c6f90a0a 0xf4400286f10c82 0x64374403b8056))) (q (q (w 0x17dc2f983190596 0x1bbc37e85950d36 0x18242f086e70dba 0x2fac1c8838f05c6) (w 0x38c282829d0cde 0xe3420a830d0832 0x1401583d10d7a 0xec0a782350706)) (q (w 0x115c35e40198df2 0x318c24c402b829e 0x12dc01e86f28077 0x6600280190972) (w 0xf604a808f0c61 0xa1a021c39b0839 0x11c5cd408985fe 0x37626584528123)))) (q (q (q (w 0x2ce20a7c3d70475 0x132c09880dd004e 0x200c2b18ba6804f 0x8c59c41a58466) (w 0x132c09880dd012e 0x2aec011c5db05ce 0x2d6a0d2c1a50d02 0x166426805901d6)) (q (w 0x1c1a011c4290045 0x1c1a0f6c0e1009a 0x2134118808d0126 0x21cc33b8a408477) (w 0xac419480d50c2e 0x64413486510c56 0x24c3408b291582 0x176c173857d011a))) (q (q (w 0xa3e1d7823b012e 0xa3c520808d02c1 0x1660d2823b00b2 0x53e2ed821b029d) (w 0x53a0b0c0f11041 0x644328862b0652 0xebc3408b291582 0x23404b85db05ce)) (q (w 0x29402c80870126 0x29607886a4810f 0x180a0a7c0870462 0x2c543b9876502be) (w 0x6943b6884d012e 0x7b20afc0870462 0x2e5c3b741a5811a 0x28c2c585db01a6)))))) (q (q (q (q (q (w 0x31640af8231034a 0x53c02c8671075e 0x8c4043884d0aa6 0x166043884d0106) (w 0x164043cabb036d 0x34e265816e80b3 0x13940a7c66b0a25 0x84c23f82f30b2a)) (q (w 0x167c1a0864b0946 0x84424e84b70592 0x16540a7415f8462 0x312c58a414f8462) (w 0x138c114809f0f32 0x696534860908f6 0xed403280cd065d 0x1f4c0d284f10c3a))) (q (q (w 0x17cc148829708d2 0x15c453487c70f0e 0x6ac49583410c96 0x8c4108849d06b2) (w 0x1dcc25b84a30442 0x108c23640658c1e 0x1374032824f056e 0x165411083410c96)) (q (w 0x12dc3b984a3029e 0x1e62032c7c70e4e 0x19417b852b15ba 0x13840be82cd0852) (w 0x16540a782d9028a 0x1f1c3c3872702be 0x12741ac82c90b3e 0x128c11082310422)))) (q (q (q (w 0x1963b987d9096e 0x1940e88177037d 0x12dc11882c914ce 0x1ae2032c7730fb2) (w 0x57e3a280a302c2 0x15e20d2c0f70cf5 0x2ddc33c80d7006e 0xfcc2c4841b0bba)) (q (w 0x4840ec851c806f 0x1d0c313845d0eb6 0x10a417b84651792 0x35e25b87dd08f2) (w 0x248c287852b0f2d 0x16543a186b70572 0x1f0c3c2872309ba 0x6de18684a3096e))) (q (q (w 0x7b604a808f0c55 0x1641e9832310f9 0x17544c78b2e8427 0x8ac01f80e10146) (w 0x18cc08f844504d2 0x7b43d382130c1a 0xc3c18886b701e2 0x1f0c3c282b102b6)) (q (w 0x29a430483af061a 0xb9432582e3142e 0x47e3ef84b700b2 0x30aa0f6c01b024d) (w 0x1d6a109c151098e 0x1dc41048233173a 0x101c0b8424f8462 0x8cc2e5875a851f))))) (q (q (q (q (w 0x93e12782310ee2 0x2ec3ad80930c55 0x93c11887710466 0x1d0c2638412849f) (w 0xa5e01288368523 0x1d0a148c2910d6d 0xefc47842b79912 0x24c406d82b685c3)) (q (w 0x82c3a182e102a2 0x1fcc35b40db8522 0x1c8c11e85148523 0x1dc215bc20d0f86) (w 0x1d0c23382b717da 0x2ec39d42b78416 0x1d0c3158aff05c3 0xa5e026829685e7))) (q (q (w 0x1d0a179c74305e6 0x75c25842ff94ba 0x23436b875b061f 0x82c213824f0812) (w 0x12dc315806d1746 0xbfa179c2f30fae 0x1e5a17fc2f3096a 0x133403387d10776)) (q (w 0x67c52e81850996 0x1c8c0eb81bf0962 0xb8c53487430f86 0x1e9c12782c914ce) (w 0x24c04a86d70eb6 0xbcc17f81eb0812 0x55c02d4067884e 0xbdc18686b702d2)))) (q (q (q (w 0x7c0b884cb1792 0x1d0c1278025003a 0x18aa00ec7d70fbe 0x7640e0405b9196) (w 0x27d401f868882af 0x1ed40a0849f023e 0x16c3ef834110e6 0x1e5c00e862b00da)) (q (w 0x763eb80670ee2 0x128c1a0864b0cb9 0x16e3a184cd0fbe 0x13520b4c0530e85) (w 0x16e4233816f028a 0x13340b4805b061a 0x1f5c251885d003a 0x1f743a187c30e46))) (q (q (w 0x1f7c1a0864b0b36 0x19c3b8829d0cfe 0x76c0e0401d849e 0x55e127815680b7) (w 0x1d6c03f82770dad 0x5c4090862b02ae 0x17843ef842714ba 0x1dc41648a67053a)) (q (w 0x1d0c263824f00ce 0x1f743a1801d080e 0x73c0ec83f6803b 0x8443a1824f0962) (w 0x33203fc7710fbe 0x28643984157871a 0x127c1e289e7082e 0x2ed418c87f307a2))))))) (q (q (q (q (q (q (w 0x1f5c35b85610fa2 0x1f1425b84d30972 0x93c2a982450e86 0x178433f83fd0d56) (w 0x8440fa835d0ba6 0x1f141df8036830b 0x52c0078278833f 0x67c03388f0837f)) (q (w 0x67e10580db0d6e 0x5140a881850ee1 0x69c25841f58e86 0x9de2ca8a6f093a) (w 0x1d0c12780c90781 0x152a064c1d9084e 0x161c2a781af08e6 0x1d6c04586d6835f))) (q (q (w 0x2d42045c1d903c2 0x16245d3406980d2 0x7217fc74305e7 0x182c16787970976) (w 0x1d0c5d3858b0806 0x1e5a188c2ff0f4e 0x1e9c30584bb059e 0x286c00e42cf8e86)) (q (w 0x179a193c2cf05fe 0x22c13b83d9034e 0x86c2588bf3093a 0xc9c3eb81ab117e) (w 0x93c3e187230dee 0xbfc3ef87a7084e 0x162c20c41a7859e 0x19c03f87dd077e)))) (q (q (q (w 0xb3c18882ff084e 0x222c3cb41a7834e 0x1fc29284bb057a 0x2e9c20687c51312) (w 0x1fe429e880116ce 0x22a4288850f0bca 0x86c3c287230706 0x28442f085e3117e)) (q (w 0xe6c3ee808b0dee 0xbfc3ef824f084e 0xb3e0d387430f4e 0x4f41678abf0c55) (w 0x11944008b67174e 0x1fe428785110a7a 0x178c2f288a9117e 0x1c8c37b8a110436))) (q (q (w 0x109c3a1824f0f0a 0xe0c18882ff0fbe 0x69c1cd87dd0116 0x12a4589408b8f4e) (w 0xe6c1cc80b916fa 0x35c08f8796827b 0x93c21487d71896 0xbfc3ef87430996)) (q (w 0x47e3d381a70736 0x5445f68aeb03c9 0x132c09e87b5023e 0x69c4c483110e86) (w 0x22e04587c50f4e 0x1f5c13e889d1545 0x1fc25d84b70f2e 0xe6c1c987dd0116))))) (q (q (q (q (w 0x1e9c17f81a71312 0x1e5a045c4270f8a 0x109c03f84bb0522 0x96414687dd0e86) (w 0x71208fc7c504a6 0xb424f81a9061a 0x218405681850196 0x98c191832b10b6)) (q (w 0x1c8c1db812304d6 0x1ed421387c50f86 0x21cc16988b10fbe 0x93c0d588dd05ca) (w 0x274a056c08b0976 0x24e40568797113a 0x1f141c1811f0b16 0x96412987710e86))) (q (q (w 0x22c1b58adb058e 0x32e1488742815b 0x1f143ee828d00fd 0x47e12c8253084e) (w 0x47c2c583fd137d 0x2b406587970976 0x1e5c2b486b6815b 0x15340e784b10976)) (q (w 0x1074527825f06d2 0x93c10883fd0832 0x26342c58771084e 0x2b449c87df0f8a) (w 0x1d0c051886c815b 0x4c40b481728197 0x5ca08fc7430996 0x17842e481691572)))) (q (q (q (w 0x47c3ad80c903b2 0x1e5c1fe80cb03ea 0x93c3ef807f0976 0x1f743a184cb084e) (w 0x19c3a180a1015a 0x1bdc45686d680ff 0x113407089f501de 0x93c0b180670ee2)) (q (w 0x1d0c0998121084e 0x76454887dc8143 0x1472056c7430996 0x4840508add16be) (w 0x2b403f8743049e 0x2863a184cb051e 0x1d6c098884b004d 0xdac3a184cb0142))) (q (q (w 0x1fe03f84290116 0x1f14449883b0809 0xd340ec8a628117 0x97c418855f0962) (w 0x10644df83d10116 0x109c3e287c30e46 0x93c14e867f0bc2 0x160c2c580d68143)) (q (w 0x2ba435b40ad849e 0x1fc3e285b91792 0x1f5c05680a1061a 0x93c14e8653061a) (w 0x2f2439883788143 0x93c1d183a50fba 0x10641fd838300fe 0x2843ef85891126)))))) (q (q (q (q (q (w 0x2861fe81bb0f8a 0x20ec37b861f0fbd 0x93c3e283d11126 0xff420d40ad8fae) (w 0x28605080ad0197 0x7645f58511036d 0x1f74337864b01ae 0x162c14e82e50fbe)) (q (w 0x284056c5830b12 0x1f5c03f87d1049e 0x1f4412780ac8143 0x1dc2056c7d700fe) (w 0x284405b86f71606 0x75c258819f0fbe 0x109c3a181990dae 0xa742f080ad0142))) (q (q (w 0x276a050c6b7049e 0xadc25840ad8b16 0x178433781d90192 0x1f44213824f053a) (w 0x1f74064c07f0142 0x94c1fc83fd015a 0x3e435b40ad8f8a 0x51417a816a81af)) (q (w 0x1bdc1b480c70aa2 0x265c41d825f0f6a 0x1d0c3e28419137e 0x1dc406b858b00fe) (w 0x75c36b83ab00ce 0x28426381bb039e 0x3243ee80ad0e86 0x19c06d84b080cf)))) (q (q (q (w 0x12e40508427049e 0x1b5a033c07f0fa2 0x263450c87dd0956 0x1fc3e8824f0f8a) (w 0x162446840a18706 0x1840f940ad8e86 0x1f0c3b888f10152 0x19c164859f084e)) (q (w 0x148a030c6f7049e 0x1f1435b8b770746 0x67c25840c780fe 0xa6436b81e10193) (w 0x1f1406387dd0d6e 0x1e5c260824f084e 0x31e03f87d1015a 0x35e0f0838d0071))) (q (q (w 0x1304213824f0191 0x1fc3e880ad0f2e 0x1adc14c86d68193 0x1f7206dc7c503c2) (w 0x3240e780db035e 0xf8c3da8061001e 0x10541e8889307e6 0x1d6c06385890f8a)) (q (w 0x2b43cb84c100ce 0x118a033c07f0fa2 0x1adc050825907de 0x19e03385890f8a) (w 0x1f442c584b90039 0x32c00ec06700fe 0x1842eb87d6815b 0x19fc04587b5121e))))) (q (q (q (q (w 0x94c1f883e105be 0xf4425c80a1053a 0x1f443a1824f015a 0x19c3ef807f085e) (w 0x28418d86b680c3 0x2fcc37b406180c2 0x105420e83d101ee 0x19fc03080670fbe)) (q (w 0x1fc3e884b9053a 0x131c3eb86b7049e 0x22e3a1801d0b0a 0x1bdc2f983db17e5) (w 0xbdc1a6880508d2 0x9dc045830d16ee 0x131c26686b70fae 0xa7433f801d0b0a))) (q (q (w 0x19c3ef80610972 0x1d0c213807f0fa2 0x1e143e187c5049e 0x1004103401d8e46) (w 0x11fc1558145079a 0x1272030c4a30c3a 0x12fc03440678a0a 0x29c237853e80d3)) (q (w 0x22e121853880ff 0x28610881e7016d 0x412053c2230039 0x2c1c00e40ad815e) (w 0x1b3c1c687b6818f 0x32606680d50652 0x72065c3e30795 0xd7c00e40cd8a02)))) (q (q (q (w 0x36e56a801c81ab 0x8207cc8690039 0x47e1c1839b15c2 0x12e510804b0d71) (w 0x1a209ec4b70fb1 0x16f413685ef052a 0xac40678147090e 0x720a3c2d312fe)) (q (w 0xeac22a41699556 0x90c1bc41738b16 0x4198418588d6 0xca428282fa8003) (w 0xf5425383168333 0x5f40e881f0833f 0x6be46d801c834f 0x720dbc33f0039))) (q (q (w 0x63400e418b8316 0x79e27c801c831b 0x720f8c4fd0039 0x215c00e41f38856) (w 0x88e270842883eb 0x72127c4e10695 0xcd400e426b8a32 0x9de19c801c84db)) (q (w 0x72146c3450039 0x13d400e428f8686 0x6560ca801c8523 0x10ba0c9c1930039) (w 0x2b1400e429589c2 0xade2f6801c8557 0x72167c5670039 0x2a7c00e42f59516)))))))) (q (q (q (q (q (q (q (w 0xbfe1b0801c85ef 0x72188c9af0039 0x13842ab4317957a 0xc9e27089b08647) (w 0x72195c4e1149d 0x2a6c00e432f9296 0xcd6569801c8663 0x29b219bc4e115b5)) (q (w 0x240400e433989c2 0xd0e4a6801c867f 0x721a2cb0b0039 0x289c00e434b9612) (w 0xd5e556801c869b 0x721aecae30039 0x2ecc00e435f91b2 0xda653a801c86c3))) (q (q (w 0x2f621b5cbef0039 0x13845ed437589c2 0xe3e516801c86f3 0x721c8cb050039) (w 0x30400e43978a42 0x36006801c8183 0x721ccc85f0039 0xd1c00e43a58cbe)) (q (w 0x7e60fc801c868f 0x721dac7410039 0x138450942f185e2 0xdc627083708777) (w 0xe821dfca0b0039 0x2a1c00e43a189c2 0xf1620f801c8783 0x721ecc4e10bf9)))) (q (q (q (w 0x4400e407380e6 0x36606c801c8023 0x721f7c4e10c45 0x138400b41ef83de) (w 0xfc62708c06802f 0x721fbcc3f0039 0xee400e43f9982e 0xfee27d801c8773)) (q (w 0xd221fec53f0039 0x1384414434989c2 0x63e0c7801c8803 0xc2a201c4e10b81) (w 0x13841d4430b89c2 0x1016462801c8753 0x7213cc4e104f1 0x89400e40b5816a))) (q (q (w 0x60e0c1801c844b 0x8a152c2a50039 0x13841de402389c2 0x101e2708574877b) (w 0x1da113c2270039 0x1c3c00e407789c2 0x61e0c3801c8813 0x720c8c1910039)) (q (w 0x13840df44138aca 0x107e470801c837f 0x190200ec07f0039 0x16445b407f84f6) (w 0x108c312427b8cb6 0x10a615884e8884f 0xd761ae8105040d 0x12fc02c83d70471))))) (q (q (q (q (w 0x75c07286968473 0x25c4f08a9516e6 0x82c0868c850c52 0x25405d8111021e) (w 0x2e9c2c38b9e8857 0x2c4117842b0996 0x40c08681110212 0x80c05d8095021e)) (q (w 0x25405d8105020e 0x10ae07284b08407 0x25410181070271 0x80e10b84b08273) (w 0x1bfa09cc08f0271 0x394317413b8276 0x244009442f93c2 0x246265808f012a))) (q (q (w 0x11617284230089 0x271c2ed87930f2a 0x26e04d874c8897 0x1d1c16c80590e71) (w 0x26e04d8758889b 0x28da229c4671775 0x9a4302861709ae 0x115654182b10ce6)) (q (w 0x1d743af87310469 0x11ae09c872e88d3 0x1d643ab81b308a9 0xe0c2c28b970996) (w 0x1d4419485db128a 0x27f41ad834888ab 0x158c22a80bf172e 0x176c17382310e92)))) (q (q (q (w 0x1d2423588030042 0x4e416c44558462 0x10aa236c45508d7 0xe6c1ce89e10e62) (w 0x1b8c1078455128a 0xc9a1cec46d0e92 0xaf612c82bd07d2 0x2b821f4c2990d45)) (q (w 0xe0c215c2e314d2 0x11541ce87510042 0xd6c193446d928a 0x286436243278792) (w 0x1d7419c80d707b2 0x8422a89450eaa 0x11b41f18589073a 0x286436286e301ca))) (q (q (w 0xf8c2c4833907b2 0x35e3aa846d073a 0xedc3ab826104c9 0x15bc11185430a82) (w 0x2f141ec82bd0e9a 0xf8c19380d7131a 0xe0c3aa858908da 0xe740108455128a)) (q (w 0x25042fa874881af 0x10043a682630be6 0x17843a587010ea6 0xc9419083b7053a) (w 0x1b1407282c70246 0x1d544c683e10756 0xb8c5348ae10ea2 0x841c1894508aa)))))) (q (q (q (q (q (w 0x1a8a131c6e3073a 0x2e244a3426588c6 0x1d2c380821b03be 0xa74337867f0dc6) (w 0x8d41ce802117ce 0x35c3af82630eba 0x35e1c1894508aa 0x1a8a131c0ef0e61)) (q (w 0x158c06b875501e6 0x3b40598ba8857b 0xe4c2158020858f 0x1d4427989450706) (w 0x3b42b18755058e 0x158c3aa826501ae 0xfcc4f3846884cb 0x1d5415e82650fd6))) (q (q (w 0x3b427989450706 0x132c2a340d781ae 0x39437142658256 0xc9636283f3057b) (w 0xc941cec75507d1 0xede1b98756864b 0xaf61ce82bd0d89 0xd6c16783bf076d)) (q (w 0xe0c06b875d0e62 0x12042e284630cf2 0x13cc3aa85630bba 0xaf41ce832501c6) (w 0x1c0c36242bd8d46 0x712192c6e301ca 0x34a0e2c7550ac6 0xc0c0a282d9007e)))) (q (q (q (w 0x1d5c31b834d0136 0xb8c1b982af0c12 0xb1c1608751030a 0x13cc3a587010e62) (w 0xe0c38182bd0ebe 0xc6c18680d7128a 0x38c2e2875d0632 0x26e192840d0eaa)) (q (w 0x26c2b185a10389 0x1d4c207409b864a 0xaf43af874b0e02 0xe9c14e867f0eba) (w 0x26c1e8883b0516 0xc9407184f30eaa 0x1a8a04dc6a3128a 0x158c19287550b4e))) (q (q (w 0x2c402b409b8136 0x2ddc1b380f71482 0x13da02bc7550b4e 0x13cc14e866f0e62) (w 0x1084265882481a7 0x1a40ad82d904c2 0x1a406a875080d3 0x192c06982a50eb2)) (q (w 0x13cc3aa875f0682 0x1d243a680d7128a 0x9143fd84f680d3 0xb3c10583430e62) (w 0xc6402b80690306 0x26c18682a116ee 0x3cc5c585dd09e6 0x35c0d280f70b8a))))) (q (q (q (q (w 0x150a02bc7550b4e 0x28a2034c75709e6 0xa94034874d098a 0x34e0108b8b0eaa) (w 0xb1418281410e99 0xfcc3af80d30eb2 0x314c14d83e50ea2 0x35c02b841b07a2)) (q (w 0x6942e285dd0b4e 0x35607b875501e6 0x28c520804103dd 0x2e2c0348b2f174e) (w 0x25141718a170042 0x1d44069875909e6 0xf44629829b07ca 0x17142ee80570836))) (q (q (w 0x1d2407b80f3034a 0x1d542d380d701aa 0x1d3416283048083 0xf9414d80d30082) (w 0x35c02b841b18a6 0x6942e285dd0b4e 0x1063aa80f701e6 0xe04660826d1139)) (q (w 0x10435140578992 0x7cc10940418ac6 0x34e09a86f880d3 0x72a06ac6910aed) (w 0x1dbc05485ff041e 0x1bc2079c7b30dea 0x1b0a09ac6d101ca 0x17c02385b501ca)))) (q (q (q (w 0x12141538b7701c6 0x4d4449804f026a 0x43202fc3f307d6 0x17c60a807d0102) (w 0x56e03e81108283 0x50602f81410102 0x504040807d021d 0x1bc063414180be)) (q (w 0x2bbc0de40c7868a 0xb340fb823f028a 0x6ac43d82d30b9a 0x10fc53f41c582fa) (w 0x54411141cb84ae 0x7de41b822283df 0x5b20e5c43d0395 0xbcc043416d809a))) (q (q (w 0x1944158870c8427 0x28c05d88c708c2 0x1944299870c84db 0x326214dc0bb04da) (w 0x132c42842a18912 0x14c2658170854f 0x9141058a14855f 0x172453485e10192)) (q (w 0x38c39881c10b9e 0x414070818900fa 0x1d740258c8b179a 0x12e17385db00a6) (w 0x12c15ec4cb1521 0x48411182a704c2 0x259a025c2af0256 0x2c3c308807107be))))))) (q (q (q (q (q (q (w 0xb4421f82a304be 0xa9c025845b1492 0x147c02984cb0446 0x2e74473404b80a6) (w 0x2d52162c05304c3 0x82c168c5c90bc2 0x16142b185990382 0x176c26582af0242)) (q (w 0x14bc03e873105ce 0x8402585d901c6 0x7bc153404b858a 0x12e0258c9909fe) (w 0x5ac0a882231671 0x7be026804b0996 0xa6c1008189168d 0x13452b827b17da))) (q (q (w 0x626098802102c6 0x9ec010829b1089 0x2be2100c1ad0b7e 0x6240f282010526) (w 0x4c40b181cb17be 0x132c02681ef0256 0x1cc2095c2130096 0x82c101415b82b6)) (q (w 0x27f4071815b04f6 0x4cc0fe84ad01c2 0x132c0b8851f02de 0x6262b1858482b7) (w 0x8ba0adc04b02b5 0x40a0adc15b1482 0x132c0b881330b32 0x56e109812b02b6)))) (q (q (q (w 0x7dc01341cb857a 0x12c09581cb0262 0x2f4383404b810e 0xbc2ac84ae817b) (w 0x4ae0be832906da 0x18f20e5c4b70821 0x7544b541ef87c6 0xbf45f583850712)) (q (w 0x119c3bf87170866 0x166c0d588bf0ff2 0x32020eac2d305ca 0x7de049832308a2) (w 0x7da022c4a30089 0x97412d81ef017e 0x110c1c785db05ce 0x110421e85d7012e))) (q (q (w 0x2dcc28682310ed6 0x7de08d811d022e 0x1f3431e83d10629 0x1ebc02c83290562) (w 0x16443e0826903ee 0x189c04b85d71832 0x2dcc286876b071e 0x110c21e82310bb6)) (q (w 0x47408b8441087e 0x23445140598236 0x24c12e825b04ae 0x83c06a87cc83ef) (w 0x110c12b820b0422 0x10f419740d58882 0x23fa100c25d0886 0x4740e788950b16))))) (q (q (q (q (w 0x3092101c11b022e 0x8be2c582370756 0x12d425c845d0f79 0x228a11bc43f087a) (w 0x115c368807d0102 0x95e12e825b04ae 0x504051816105b1 0x82c1e884b1005e)) (q (w 0x1f342c488c1115e 0xb4c3fc820304ae 0x1640fb822f0f92 0x47408d85910402) (w 0x1a2a12bc7af022e 0x11c0b08095015a 0x7dc08b805905b2 0x2302056c6b104ae))) (q (q (w 0x284410587cd0b12 0xb242f482030962 0x2b4378805903ee 0x9ec042813484f7) (w 0x255a056c257015a 0x10fc25c87bd0122 0x12d408b81f7087a 0x35423a4135815a)) (q (w 0x56c436876b0146 0x38c09a82011762 0x1d54117811b0406 0x1ef44ab82370242) (w 0x7dc21e843f0972 0x4d605684b5022e 0x1dac06a82d11639 0x1d5402c820102b6)))) (q (q (q (w 0x8bc3e4811b0406 0x1ef44ab82370242 0x7dc21e843f0972 0x4d405684b5022e) (w 0x7de2e48b1c826b 0x1e4425f8ac70f81 0x12d425c8135163e 0x110412d843d015a)) (q (w 0x178409081f6815b 0x3542588b55046e 0x110c1b580590ed6 0x1f240ec843d015a) (w 0x4d602c846b1942 0x4d609a80970ea9 0x10f42eb84b70f81 0x5d420241f78882))) (q (q (w 0x17842e48b1d037a 0x7dc3b580d516aa 0x8dc3de812112ae 0x10fc21e84b50972) (w 0x1f2408b820300b2 0x12c20dec1bb045e 0x80c02c876b01aa 0x12c20fbc1bd0376)) (q (w 0x50c378420180b2 0x1cb4100820b0436 0x80c0de81f703de 0x47408d80ad0376) (w 0x2e40304143822e 0x19fc10d86470de2 0x108c14e84b10356 0x175c60c87c10972)))))) (q (q (q (q (q (w 0x164220843f0c4e 0xe3c05681ef0e5a 0x50c3aa843d0886 0xb6408d8117023a) (w 0x9741a4406180b2 0x6f61f28b7c8173 0x259c0e6c0930399 0x10f4221838f0172)) (q (w 0x175c0e587c083ef 0x86c0fb83d105b2 0x73c05c81bd0de2 0xe3c0f7872d00c2) (w 0x1642208443087a 0x47408d8135015a 0x1860a18755022e 0x2e63e4858b1631))) (q (q (w 0x1f041348bb50f21 0x305405c84530bf6 0x73c4bf819b0242 0x306425c84b105a6) (w 0x16421f843d0c4e 0x3540a18755015a 0x46c09a85910ed6 0xb640308117023a)) (q (w 0x28c0b040b980b2 0x306460a84b904de 0x10140ba82d90c4e 0x1843b580d50172) (w 0x10fc21e81430eaa 0x16408d811d022e 0x41c64982c280c3 0x28c12d83d1079a)))) (q (q (q (w 0x5d406a822104de 0xe3c1e284050ed6 0x1f042518443087a 0x46c08b81ef0e5a) (w 0x1bc205cc0ad023a 0xc8c1e883e517e6 0x234426387c10172 0x22fc12e825b0b0a)) (q (w 0x7bc39680590356 0x2b408e811b022e 0x77c1c28c0481ab 0x1c5c29c82fd0572) (w 0x16416987f90efe 0x1604637413588ce 0x101405c876b02ea 0x1f2409a8375071e))) (q (q (w 0x7bc39680d50b16 0x2b42208443087a 0x45c08e811b0b22 0x16428281d48173) (w 0x10140ba825081ab 0x1f2406a81358eaa 0x2e43aa8203045e 0x2b40f7872d00b2)) (q (w 0x45c08e811b0b22 0x2c740ad876a8173 0x8bc22e81350242 0x189c26587550406) (w 0x10fc21e80b90f7a 0x16416985cd0236 0x2fac04887bc8173 0x16416987f90406))))) (q (q (q (q (w 0x10f4221836b06f2 0x2b40f7811b023a 0x2e465087c9022e 0x3064233808a8123) (w 0xde43e480910c4e 0x1fe405c836b1942 0x10fc221843d05a6 0x16408d811d022e)) (q (w 0xb6405681ef00c2 0x28243e0405980b2 0x10f425d84b70f22 0x16405681ef04b6) (w 0x592030c29900b3 0x16241d6408b942e 0x2b634b876c8123 0x1c464c84ad0339))) (q (q (w 0xb9c2ed82d9099a 0xb9c2ed862c8173 0x176c51082d881ab 0x93c008411785ce) (w 0x47602c825e8237 0x262209ac0591121 0x1644c6414380b2 0x67602c8a188337)) (q (w 0x9c20dec05905e9 0x16414f41d580b2 0x7de02c8b7683df 0x279a100c0590c81) (w 0x164607420380b2 0x36602c80d88437 0xfda117c059132d 0x164242423780b2)))) (q (q (q (w 0x95e02c85a6849f 0xee212dc05908c5 0x16419d425d80b2 0x79602c81e484bf) (w 0x2f7a138c0590a0d 0x1645d4427b80b2 0xa6602c830a8527 0xc1a14dc0590751)) (q (w 0x1642e2429f80b2 0x55602c8154855f 0xa920d2c0590349 0x16401b42a580b2) (w 0x7602c801c806f 0x5ca03fc05900fd 0x16402b417380b2 0xae602c82c680af))) (q (q (w 0x2ee215ec0591759 0xd6432b405980b2 0x12dc24e81cb0962 0x48c19080f88587) (w 0xb8c1288a6902ea 0x92c12688b481f3 0x92c126895c858b 0x177a168c491058f)) (q (w 0x126a16cc095011e 0xb9c2ed824b048e 0x12e416c877905eb 0x8c416842fd8f02) (w 0xf44110878885a3 0xe7c1cd8a8907fa 0x1e1c232830d09ae 0x21cc51d84490452))))))))) (q (q (q (q (q (q (q (q (w 0xb4c17288b112fe 0x1ddc1268249048e 0x12e4168823105fa 0x165a110c7610f02) (w 0x48401f84d7106e 0x1124227822b0452 0xb944bf88730c96 0x934124824705a6)) (q (w 0x1ddc3c084b90e66 0x886119822105fa 0x2d14575827b173d 0x1a40a881f9072e) (w 0x14c2034c1f30996 0x9241238229061a 0x2e457f841e83f3 0x1ddc39981f3054e))) (q (q (w 0x12dc3c182210976 0x8cc1718667058e 0x13c40ba82e084f7 0x199c0dd822100d2) (w 0x12dc3c1824b049a 0x9ec3b0823305c6 0x54427f85df0e66 0x1e0c3bb827b0ec2)) (q (w 0x8cc17184b70976 0xe7a110c7330442 0x88453485df012a 0x884534839e84f7) (w 0x4b2110c27b011e 0x1d2c5d3858b1892 0xe7a13dc7330442 0x1e0c30e86491162)))) (q (q (q (w 0x2a443c4812d03e6 0x1ccc26582f3174e 0x1d2c126824904f6 0x784364412d8442) (w 0xe0c353853d00c2 0x1624468877703f2 0x191c337861d0f12 0x18fc31c87f10c12)) (q (w 0x9241238a3b08ce 0x165a0f0c4b9049a 0x1e241f182b70942 0x12e412682490c3a) (w 0x7e609687830f02 0x93412384dd0891 0x25fc30482290972 0x1ddc0fc86490c9a))) (q (q (w 0x7843c3858b11a2 0x12e412482470f06 0x18620f0c12d0f02 0xd043b081510182) (w 0x2a443c38a3b1032 0x91c25c81e1098e 0x1e04110874b049a 0x1d2a060c733025a)) (q (w 0x1cca096c221031e 0x2a437380ed10da 0x9241238a930146 0x1dec09687610496) (w 0x20c36440c18182 0x8843a580c1071a 0xc040b840c18eee 0x4c406e839906ca))))) (q (q (q (q (w 0x1ccc3c181f305e2 0x12d425c84b70f02 0x1de417a82210e96 0x1ddc3bc80c10f0e) (w 0x126c3bc40c185b2 0x8c4125824705b2 0x30425d812d0ec2 0x92c12684928183)) (q (w 0x12e43c040dd8182 0x91c36682d2825b 0xe3436441e1849a 0x199c5348083013e) (w 0x3041258247058a 0x8843a580970ef2 0x1f404085de83f3 0x16cc2dd818084f7))) (q (q (w 0x13ac27881250a12 0x184c40c892b089e 0x1b241c6809f0c2e 0x8c404b877904f6) (w 0x91c3c0812d03c2 0x92c0048003049a 0x3043c382210e96 0x3045cb8022813f)) (q (w 0x8e110874b0e66 0x27a092cba70e65 0x33a04fc733174e 0x1e0c25e822d1826) (w 0x92412384cd144a 0x1d841188733049a 0x4b606081250f02 0x11942a4839b073d)))) (q (q (q (w 0x29a4281897f0fce 0x130417182fb05a6 0x4943c0812d0eee 0x92c12687610462) (w 0x2b6204fc09f0182 0x884001824d048e 0xc13087808007 0x60401f85c70b6e)) (q (w 0x18240d1897f0456 0xb8c06e82fb05a6 0x241268249048e 0x304110874b0496) (w 0xe04f81eb0e66 0x192c11484d70b2d 0x1984275866510e6 0x92c1268249048e))) (q (q (w 0x116427840098182 0x184c325892b0906 0x1df412682490c2e 0x1e0c060824b000e) (w 0x1e045cb8009073e 0x1ccc0018023012e 0x12ec0f582210e96 0x1cca001c777013e)) (q (w 0x1e22001c00311a2 0x162c2c4878703f2 0x4cc22640038006 0x16242b54007814e) (w 0x4da003c0070013 0x1c26181f3174e 0x8c1fa89928047 0x27e26181f3014e)))))) (q (q (q (q (q (w 0xf745eb81630611 0x9541a6832f0582 0x162423b8b8d04a6 0x29c17b813f0b16) (w 0x1c26181f3026e 0xd32011c023013e 0x241b0409f84a6 0x40c0a981930232)) (q (w 0x130c52989930322 0x8c098800703e6 0x40a060ca1b014e 0x161206ec3110326) (w 0xa9402b832f07ba 0x6bc1da83950582 0x8c06e8a1b0182 0x7cc26180a7000e))) (q (q (w 0x47413a82c0800f 0x7cc2618395076a 0x1a0c5cf4023800e 0x7cc26184b30226) (w 0x1c2618395035e 0x2e0202bca1b03e6 0xc04259816f0226 0x6bc02b81930582)) (q (w 0x1c2618395076a 0x7cc011831104aa 0xf9a011c0091436 0xdec5c240579936) (w 0x9d415d811c814f 0x2a242a083688183 0x7cc05381e7037a 0x1052053c009000e)))) (q (q (q (w 0x442053c0a70b16 0x2e141b08283051e 0x94c05381bd0cfa 0x15c0608ac701b6) (w 0x2400381f30986 0x1642f84057862e 0x6345c181530436 0x7d4048858b0326)) (q (w 0xc0414082f9082a 0xcfc18882ff158e 0xc5c02b825504b2 0x8c00381f30986) (w 0x2412c834c80af 0x1660118057091a 0x2e14141828f0209 0xb7c16d80a7037a))) (q (q (w 0x15c0048007023a 0x27a053c0590046 0x8c02b848d0012 0x240b1844c813f) (w 0x130c04f80a7053e 0x1640118057091a 0x454238852c8183 0x36c12e8b9e81b7)) (q (w 0x9f4060832f08ba 0x57402c809f014e 0x1c011800900ae 0x17fa003c4c303e6) (w 0x2e5c216400981ca 0x190c55d40238b0e 0x123c46f826c80af 0x1a0446388370322))))) (q (q (q (q (w 0xb9c04981c901be 0x2fc02b8b590bb6 0x12a02ccabb0476 0x2d6439f844d001e) (w 0x3e02c823b017e 0xb9c08480270c51 0x8ec05d8b590bb6 0x3e02c800f0126)) (q (w 0x2d6400786810321 0x3e594823b017e 0x3c5ce81c70411 0x13ca007c0570476) (w 0x2d6c007823301e2 0x30c438d400f801e 0xc3a013c0fb0202 0x19142ff4059801e))) (q (q (w 0x29e0758820813f 0x22060c1d7013d 0xfb464d400983ae 0x70206dc41d0832) (w 0x3c12240dd801e 0x3ae00781c281bf 0x8d207dc00f1421 0x3c1284125801e)) (q (w 0x4de007827e825b 0xb2209fc00f0539 0x3c1694153801e 0x58e00781aa82bb) (w 0xb920c0c00f05c5 0x3c43e418d801e 0x68e001868e8327 0x1c420d5c0030c19)))) (q (q (q (w 0xc2c641af8006 0x7060018936837b 0xbea0e1c00f15c9 0x3c19e41c7801e) (w 0x2e001800a8393 0xdca0f0c00f06e1 0x3c01c41e7801e 0xbe007802e8073)) (q (w 0x150a0f5c0030815 0x3c24e41f9801e 0x8a6001852a8443 0x186a067c00f019d) (w 0x3c258422b801e 0x8c600784ee845b 0xef2119c00f0d2d 0x3c00c4235801e))) (q (q (w 0x8ee00783b08033 0x51a0cfc00f033d 0x22120a3c003001e 0x3c0cc40038006) (w 0x19e00780668333 0x2d520c2c00f0309 0x3c0224245801e 0x91e007849a808b)) (q (w 0x10aa124c00f0929 0x3c0e2424b801e 0x72e00781ca838b 0x4aa056c00f0159) (w 0x3c02d412b801e 0x93600782c280b7 0x85a007c00f01f1 0x2cfa034c7e500d2))))))) (q (q (q (q (q (q (w 0x12e402240f98236 0x2462c18090808b 0x56a08dc4cb0569 0x239c043415b8272) (w 0x95660d80de84a3 0x1d7a12cc1530bd2 0x524628425d8396 0x1e6a0a4c9e30212)) (q (w 0x6f40d742618976 0x31e11280c6835f 0x21a0a8c151010d 0x139c2e841bd8a3e) (w 0x76c118812d0302 0x14ec2738a3c844b 0x12dc3ed423183b2 0x9d65cb808684db))) (q (q (w 0x21a13dc2b10f35 0x7c0b8427d82e2 0x7e04384c7025e 0x4be3cc81db0d95) (w 0x9fe14282bf0291 0x1c32140c0251931 0x176464c42838976 0xa3e0438081050b)) (q (w 0x21a14ec5d90541 0x12ec00b429f8996 0xa8622384ec802f 0x1bea0edc1db03cd) (w 0x48407540198032 0x4240838360854b 0x1360268086854f 0x13a15ac3e50795)))) (q (q (q (w 0x106420e83df03ee 0x96c02742b781c6 0xad415b8393057a 0x39400242b7810a) (w 0xad64f082b5056e 0x25415a80b3085d 0xc1414142b5811e 0x26c1078c1506da)) (q (w 0x18bc088810f021a 0x2cc1e38c75017a 0x6dc04780950146 0x162406842b7856a) (w 0x2141f2829300f6 0xccc15b83130222 0x38c0478095056a 0xad6338836c81a3))) (q (q (w 0x1e215bcb47010d 0x23c0094079815e 0x8440e440af812a 0x9cc01e87070506) (w 0x16241e88011011e 0x38c20e84170b16 0x4941c84011812a 0x18bc21b82730506)) (q (w 0xdf4084873101ca 0x2540478097007a 0x441cd838313c2 0xb5c0a14011810a) (w 0x2cac4ce403d81c6 0x107420b88470122 0x440248305007a 0x95a008c09501c6))))) (q (q (q (q (w 0x4340728c370476 0x2540818111021e 0x11c043403d811e 0x50c4f0803d008f) (w 0x2bc06880110636 0xf603287e08023 0x1261b6823f0491 0x10a032c4c7010d)) (q (w 0x1cec04340438b16 0x25609c8086810b 0x44415340118022 0x22e158808a815f) (w 0xc60188033019d 0x21a019c14b010d 0x12ec3cc40d181b2 0x40e108805881b3))) (q (q (w 0x21a092cae10f6d 0x8440e141399262 0x52e2c78ae08287 0x21a098c131010d) (w 0x8c4091411b8236 0x70e3fc85cd1162 0x21a0e4c7310259 0x48406e416f82de)) (q (w 0x3e0eb800e8463 0x1e3211fc8b102b9 0x21a125c24b06ee 0x8f40d342738b52) (w 0x22c40e18124834f 0x140c0ba8234824b 0x17840d380b68387 0x8f60b1887b027e)))) (q (q (q (w 0x932073c5a501cd 0x1d243ac82bb8422 0xb3215ec7530e02 0xb063ae87e10422) (w 0x1cc2161c58904e9 0x12ec12c822d0402 0x104100c6e3041e 0x8bc1d98a34858b)) (q (w 0xc6455986a0858f 0xafc163827f0292 0x9fe5d380868293 0x183c2d58001024d) (w 0x60453485950b26 0xa6453c837e8003 0x1d7a093c3e30b12 0xb1e122829980ce))) (q (q (w 0x1dcc3b780670ee9 0xb360ec803c8593 0x1d5c0be81d91479 0xda168c15d0b9a) (w 0x1674629403781ee 0x1840d280f703ee 0x23f2169c3f30b12 0xe0c01c42d585aa)) (q (w 0xb5e03087308073 0xb6621d84390ab9 0xb7e3e9848f0f6d 0x4426c83890309) (w 0x77c2888062830b 0x8e01183fa80c7 0x11220efcb950a91 0x8f43ed42e19342)))))) (q (q (q (q (q (w 0xc844b2423d8f7e 0x856143821505c7 0xc8447e86590add 0xa1e27684f10a06) (w 0x40438f83550e55 0x283c3cc410181fa 0x4ee1eb813a85cb 0xc7a112c2250d8d)) (q (w 0x254a173c41b139e 0x1e4c3cc812f05ca 0x1d9c2478762825f 0x323c11fc23f0eda) (w 0x1b1c0ed877285e3 0xa040b841db8eda 0x14e26680530bb2 0x125c50482db1309))) (q (q (w 0x5c615f84c50cea 0x65e1af819707f5 0x33a015c02b0df1 0x198c2788321079e) (w 0xa8429c40cf82ba 0xa060be8505163a 0xa86142860710d9 0x1b520edc76503b5)) (q (w 0x17216dc7d902ae 0x8943b9405d898e 0xbce58a82258eca 0x2b82154c1090551) (w 0x67c21286330346 0x1dcc3b385050332 0x6660c08a690eea 0x21a099c133010d)))) (q (q (q (w 0x59c043416b82d6 0x67e218808682cf 0x21a0d1c969010d 0x186404342f58a16) (w 0xbe6560808685ef 0x21a17dca5d010d 0x188404342fd965a 0xc06600808685ff)) (q (w 0x21a181cbb5010d 0x184404343059042 0x7960f28086860f 0x21a184c86d010d) (w 0x17ac04341298252 0x89e11380868617 0x21a028c051010d 0x5840434297852e))) (q (q (w 0x6fe0df808682c3 0x21a187cc87010d 0x99404341c5838a 0x5b60b6808684cb) (w 0x21a0adc15b010d 0x29c043431396e2 0x1a60348086814f 0x21a14ec29d010d)) (q (w 0xa14043405380a6 0x8e0118086850b 0x21a150c2a1010d 0x4426c405d80ba) (w 0x38c4fb80e0810f 0xc840f843158022 0x26640ba85030246 0x19bc0108c65026e))))) (q (q (q (q (w 0x1b540c08a69027e 0x2c74090827c862f 0xa3a18cc15314ce 0x83428a40e981d2) (w 0x76409f822d0cde 0xc6e17d8284851f 0x1bea18fc5110005 0x552191c1d9013e)) (q (w 0x1952192c9750166 0x5560aa8117028a 0x79c1c1824f0d49 0x122c1f98038865f) (w 0xbec44140398b12 0xc62199c6a502c2 0x2f0435d828f008e 0xccc05b872b0f96))) (q (q (w 0xb0c0ec822d0ce2 0xc66032813f0bc2 0x1f9425a80ed0635 0xa840788c788677) (w 0x9142f085d302aa 0x1f944ba833b0ce2 0x556161831918ee 0x9a40ab838d10e1)) (q (w 0x31ac14086da8633 0x4dc3378a670cc6 0xbbc0a9815d03c2 0x1cc40ed87e502fa) (w 0x440dd805d02e2 0x4de14a82c302aa 0x28c19d804903b5 0xa1418482a10102)))) (q (q (q (w 0x5c60aa801101c6 0x54c5338aa5047d 0x21c09b81710fca 0x13a09bc1d902aa) (w 0xc7a0b8c3250606 0x10ec36d81e18a4e 0x79c5f58319070a 0x19bc32981d908ce)) (q (w 0x5744bf8027027e 0x18c00041e78fca 0x1f54369821100b6 0x61401381e70f76) (w 0x19fc533897f025e 0x4fc0a9815d0cde 0x1740ed81710fca 0x5540438011075e))) (q (q (w 0xc6a000c1370586 0x9e032815501c6 0x174097818503cd 0x19bc1618155010e) (w 0x4de01387e5027e 0x16b41e983d50355 0x84403181850382 0x1c6c3dd87d50f62)) (q (w 0x19bc33f81370eda 0x401387e5027e 0x30f2000c2c302aa 0x1ae2013c7750a0a) (w 0x82c21b818303ee 0x17842ff82330df2 0x18c209bc589027e 0x1ae40b0806d05f6)))))))) (q (q (q (q (q (q (w 0x6000815580ca 0x153c2a6836f1729 0x60e118827c82e3 0x13b20d5c15314ce) (w 0x1a920e0c43b086a 0x5c20d5c1ab008e 0x3a433841db8736 0xc2405181c483cf)) (q (w 0x3dc15741c592ea 0x106419583ee81ef 0x10e1cd858b0086 0x3b4338805913c1) (w 0xabc35240438086 0x8ce2c582748463 0x3b406d81ef0405 0x15a435240db8b16))) (q (q (w 0x162c07180550756 0x6119800083df 0x1b6c11fc67100b1 0x9f2140c0ef01da) (w 0x4ce1548133009a 0xa86261808f811e 0x1aa411683330ce1 0x2161c1bb0af6)) (q (w 0x130c0a442a18542 0x4052829c8293 0x426181ab0d52 0x2420d5c1bb0af6) (w 0x117c1e5829300e2 0x24607683e50166 0x198c0e081a70491 0x5f40a9815d0b3e)))) (q (q (q (w 0x76404f86e8834f 0x244149c0d90976 0x1f414141498292 0xfcc11542fb8102) (w 0xb940a182610b12 0xca417d84bb01b2 0x69c076829d0d26 0x304376414388f2)) (q (w 0x29a45fc40c18d9e 0x2a9404f85cf0d7a 0x24d419182710182 0x30404f86f88183) (w 0x11e40d381430526 0x2dfc09d87e0813f 0x36419480e904e2 0x27c49e81d90f6e))) (q (q (w 0x6ac0be81a70292 0xa84010800108f2 0x38c0e2409f8376 0x66414d848a8183) (w 0x111423c809105e6 0x1aa43b480870022 0x404f80e3053a 0x18405e819881d3)) (q (w 0x15404086a502c2 0x11e43b486a901d2 0x38c14e8087088a 0x4b2074c001013e) (w 0x2a09dc17d03b2 0x12407582470036 0xca461c84250c66 0x24409d87270f6e))))) (q (q (q (q (w 0x299c043844508f2 0x5f40ae866302a6 0x6e05181608017 0x4ec06986b90582) (w 0x6ec0a9859f0016 0x2e074809f0002 0x34e24583830295 0x34c00b82eb0d3d)) (q (w 0x36417d80910d26 0xa0c246816c8123 0x106412f8339064e 0x130c2c483e30b3a) (w 0x1a7a069c337053a 0x34c00c805d01ca 0x176071829d0022 0xa6c030814104cd))) (q (q (w 0x193c0b040d38b12 0x74c00c40e5809e 0x394069801704c2 0x24402e86930652) (w 0x3a400580d903b2 0x21c0718001053a 0x1f4440400b813e 0x1f431840178102)) (q (w 0x104c003405d8102 0x130c13a811b0552 0x1e005800103e6 0x7ba005c1610d49) (w 0xa34066409181b6 0x34e2c5827e813f 0x16c2000c001000e 0xa9413e400783a2)))) (q (q (q (w 0x45a7815314ce 0x3664ba852902fa 0xad206dc2d10fa5 0x122074c0a30166) (w 0x12607180e10146 0x3ae00080a5024d 0x2b20a0c2190b61 0x187401a8141000e)) (q (w 0x1dbc0758775008a 0x191c3b4876d0342 0x1e0008b4f02c6 0x2636a80090de9) (w 0x108c12481d70da5 0xa1c07780ed0012 0x178409383e30b12 0x2d3c0ae8663027e))) (q (q (w 0x26003817d0002 0x92201ac0d9000d 0x2b60008b4f059a 0x58411e890b0d65) (w 0x198c0be803501d2 0x45a7800902ba 0x2940294007800e 0xb426d81a88013)) (q (w 0x13b41a9832d028e 0x198c0c0860909e2 0x11f4252842702ba 0xd60b186470562) (w 0x5940d483510451 0x1654018802d165e 0xac401a81790b62 0x18240048763084e)))))) (q (q (q (q (q (w 0x58c3238181142e 0x6843b687690e0a 0x2d3c00387670ede 0xb606c80098002) (w 0xda018c39b03bd 0x8b407986b50416 0x3ca01ac001101e 0xe6c0b8848b039e)) (q (w 0x8201bc5890002 0x1ecc01a8037091e 0x29a40dd87950f9e 0x574331817d0302) (w 0x145a01ac001169e 0x70408586690276 0x5f40ae86630846 0x109c3854037841a))) (q (q (w 0xdb2052c0fd0e26 0x4fc2f0824502be 0x6ec06d80a5006e 0x45a781630c8e) (w 0x1b942328874806f 0x9a41248449039e 0xc40108403151a 0x13c427683210a06)) (q (w 0x198c4bf81bb0846 0x64a018c17d02ba 0xeac1b188e907a2 0x75c0ed86d30042) (w 0x9243c987b1039e 0x6ec01a80370062 0x5f45a7815d0cc6 0x2401685890aa6)))) (q (q (q (w 0x4aa01ac001000e 0x1f543d886b30036 0x162c02180310042 0xb411e81bb015a) (w 0x45a78035000e 0x4d411240078012 0x21c00880e30122 0x1ab2004c5290182)) (q (w 0x124023801b8b46 0x49c00482f102fa 0x45a7815d0cc6 0x26003808701c6) (w 0x9e3b9857b004d 0x1a940b982af00a9 0x6ec013809105e2 0x45a7813f0cde))) (q (q (w 0x24003808701c6 0x54c533857e8013 0x45a780070012 0x76402e893c800f) (w 0x76431840098492 0x7240be807d025a 0x1a013c17d0376 0x79c179402d8426)) (q (w 0x88c16482c31896 0xb4003829f0002 0x22018c00701a6 0x26003803101a6) (w 0x1a1c49a80d30599 0x1c000800904da 0xabc35d4009805a 0x2412082c88063))))) (q (q (q (w 0x1c069802d0002 0x1240268026806b 0x1c06980350012 0x28c415827c804f) (w 0x8440be89750612 0x9c10b826d0d0e 0xa7c016800901c6 0x1072003c0070002)) (q (w 0x80c2c580550756 0x6b41ff400981c6 0x40dd835f032e 0x67c2c24027800e) (w 0x1db2016c587004e 0x1dcc2bd827f065e 0x1b1a01ac1bb0b12 0xe6c1d58021001e))) (q (q (w 0x9c216801d0706 0x1a1c00381bb006a 0x26dc1c8400f8002 0x1cc05981a504ae) (w 0xccc0538583033e 0x1dcc12286710d4a 0x760dd813f0bc2 0x93433880ed0461)) (q (w 0x1c14003801d0a5e 0x3c3ba86870ed2 0x78200ec0010ede 0x15ec2338beb030a) (w 0x194c3b487050ee6 0x1ac13f0cde 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(1,3689727158896883564578),(2,17248256028),(3,12483190839),(4,1121510668907266081),(5,12483510330),(6,16375767154),(7,139100703637559),(8,1761313),(9,9799073926),(11,16912687228),(12,1135043456009134108),(13,916146359718112997029788180530),(14,102258474147872),(15,15772082311),(16,14362787926),(17,1139547610359152754),(19,1139547610090520631),(21,931005868699490840600908587036),(22,139104932544567),(23,4243246583495850123290),(24,1135044006033727612),(25,12550774955),(26,41209840848166628561205863444931624993),(28,9334759632966366199840),(29,9298230999068712607914),(30,9298276034512545579063),(32,12215099446),(34,563013182521401386),(35,1187983),(37,1040449174217523315),(38,1171591),(39,85772108693537),(40,13892894855),(41,1695904),(43,1507511),(44,495428948050837529),(45,1396182408629633049),(47,139103053217825),(48,16979796113),(49,14021218918206747934773),(50,1958123),(51,563016481593188412),(52,927844339790266479),(53,9445854488505175679176),(58,83572547854391),(59,950359589014364275),(60,8117288054694513631372),(63,140752186450065),(66,129205167079578),(67,704545),(68,8486475169637500330190),(69,15827788350436206567450),(71,136355415646423),(74,1761467),(76,15503638582),(77,12214255649),(79,1017933924255555698),(80,7708108008393217311207110629351456),(85,140751985516689),(87,1135043455338201202),(90,1139513520599122034),(91,1441220604195176480),(92,1728719),(94,986390583378493498),(99,8338914727844826472562),(100,103372308143979643743690822),(101,139102919475354),(102,124258908258418),(103,542264285094298315371699388458),(104,846779545558401138),(105,2040039),(106,1695914),(107,119309226369078),(110,170428060852262),(111,175925887434784),(114,981886983818379297),(115,222653319446552),(122,981870490875019297),(123,16711393425),(124,8154442781860782784658),(125,1441220603993653277),(128,138554169057315),(129,4612181446825682927641),(130,11476811910),(131,12013682822),(132,15234908294),(134,11342594182),(135,11611029638),(136,12147900550),(139,13892927630),(141,136354945843335),(142,14228750536),(143,12618694462033774927963),(145,188022394642514),(146,127248593081348227167084599),(147,1139539363283337331),(148,11409891463),(150,60476898074674),(151,931005871429852172731328086071),(152,15503646887),(153,136355415646354),(155,5132063684255339107415273379397664),(156,129205234262170),(158,136355146301551),(159,3383406),(166,71939609680763667063554191),(167,2535598340524331923416269078298658),(168,15772115115),(169,3539054),(170,16644923512),(171,1540297598853234713),(172,2097359),(173,9150625494890412605555),(174,3440750),(176,1261713),(178,1558295504352788506),(179,16040419471),(180,842266599142613106),(181,15973302438),(182,130857387245703),(183,15973302414),(189,940939013525403965817992208413),(192,3506286),(193,1396246735898476599),(194,66527836053537),(195,76473745587108477003858034),(196,15973400630),(197,102816485367922),(198,3473518),(199,12550856818),(200,8338910223695779127410),(202,102816350888050),(203,76473745587089785239273586),(205,16711885004),(206,14564294809),(207,1958115),(209,130854568697998),(215,247613398103517339262421909510),(216,1153060607593193651),(217,8634112154473641828406),(218,6774904233079321851655148395945998),(219,120410953375858),(222,15772115086),(223,139100771688563),(225,606661349896767947546460799063),(227,522480786076352594),(229,68726658138172),(230,12349530258),(234,139104932724896),(238,1441184319908610073),(242,1071960627713736861),(244,136351723962502),(245,309521583886122518018521522210),(246,161635054968871),(248,134154512908402),(250,102816350781554),(251,14228791441),(252,56630755123279),(256,5192910943291948573399257719423008),(257,136903157612701),(265,2072807),(266,61481987718474554718138652137135956066),(267,15705161839),(269,98967590625448),(270,7018293144695921571928420030791706),(272,68727262240828),(273,15705333875),(275,1058448727105126514),(278,60477166518304),(279,14832853192),(281,2040043),(282,579425459663488706753776508978),(283,8043744285425212391538),(284,4612167953620597448730),(285,17248338062),(287,76169189527139076660264985),(290,1441218405239021600),(291,60478978670662),(293,846820508149536170098450694231),(295,16980312209),(296,127005875323022),(298,11807033199946923212832),(300,9150404794864338698272),(301,140752254042257),(302,9297978727111842037814),(305,136351656976441),(306,15503532177),(307,140752254075033),(309,139104933027954),(310,138554169589871),(311,495428948319420442),(313,129207784521915),(314,2097387),(315,120410819158130),(316,9334894774494520754291),(317,9298086822849754652747),(318,15973269646),(319,2097383),(320,76169189549664775069687840),(322,13892845702),(324,4827792911128761491009546572906630),(327,20605488388511816136609571764663762976),(328,134704335839346),(330,15436898419),(331,15772115079),(332,76169041795563252294844470),(335,1958119),(339,9298276004823047389298),(340,1117023564974932102),(341,9298276030116244635762),(343,136899936362641),(347,1196175),(348,17181663389),(349,309521281802273096545469743136),(350,579412160151347907671460593696),(354,633900261632317898756236689440),(355,792357794184438939187734347808),(358,9298276034512545062967),(359,139103926132850),(361,1139547059394945169),(362,77380587606846181125882059),(363,1139547057381580857),(364,208915598712892),(365,103372308216037237177638982),(367,846825948758500339643409162319),(368,7261736538671013886376963400581177),(369,1666466566462398562),(370,9150512885652033036366),(371,9445723870920701116560),(372,1135020366264647741),(375,27716862011),(378,1022419931227078791),(379,15973302418),(380,1058470171877425339),(382,12147900559),(383,8634112174271495790726),(384,1071977120388169883),(386,10738679953),(387,1053962173465280654),(388,13892845722),(389,1695927),(391,16644169848),(392,124259109585010),(393,93469629620359),(394,819739804778512417),(395,38884259763020088685556393872380592183),(405,9445868009748612849779),(408,986399381619105906),(410,633901772789723081363873284210),(419,8338910223695174844530),(421,1017933926738862194),(427,1121520564580032626),(430,846779544618713202),(431,1139547610090455154),(433,136903963377817),(443,103371644061172647422779471),(447,139102919458976),(460,1121520564311597170),(464,103371644007129452095668311),(466,1139547609687883890),(477,6936818044912748806259),(480,1017931725567844466),(482,1017933924591100018),(504,70730241085243671794827379),(508,76473745587107379573063794),(509,1139547610090717298),(515,1666451723256750181),(516,76171477238713925323776114),(531,109412029908202684592807978),(532,7343088965789655503642497999257626),(534,15705358563),(539,16980246685),(549,70730646877534465519370282),(560,12765664862997775466522),(581,16980312221),(583,12618090917005437362255),(615,7261716727097430492021553269260367),(660,1958095),(674,1135033560404377661),(689,17248469046),(697,9298212941231439978587),(701,1116994974383554617),(713,213311967100962),(719,3547451),(720,140752253952157),(725,3186983),(726,222108060123170),(727,2072814),(735,120409074057386),(737,1445722004530806822),(740,3383607),(756,3547457),(767,1441184320109936669),(768,2097263),(772,3514703),(778,1932094823784333338),(788,126453636186214),(792,136349240836216),(805,3481963),(808,128652659441770),(817,3449203),(822,11806479223651947700256),(824,138550948626493),(834,931005871429888218025383362614),(835,128655343607866),(842,8781686127410928017613),(864,83572682702872),(879,9298001285247925452954),(882,981868287690743863),(902,113259496652878),(906,119856566419546),(920,136351656902713),(1010,15436726383),(1027,13892706439),(1031,1117021357562339383),(1036,3481959),(1057,1116978477548412987),(1058,102816485294234),(1088,138548264091772),(1123,102814740168794),(1125,128657558978707),(1140,8486484121853924925523),(1143,1035930179346415677),(1150,9445872510601139028172),(1177,13651153631026661179442),(1185,114857251076325507358163036),(1187,14020088512500852293692),(1210,1695887),(1230,141302076489870),(1248,9445849976108381110424),(1251,128658297176175),(1277,1153058410180837545),(1278,1053962723422486682),(1291,3514715),(1294,134702725243050),(1297,1157529020164047004),(1310,170428060852274),(1312,12550643854),(1331,3547447),(1332,3514711),(1352,2040046),(1391,8781587041621183152263),(1402,103366643679386),(1407,1466502),(1416,810742502202212376),(1418,14362820694),(1424,77380440032882043557167256),(1427,13872514559911175979064),(1428,1499222),(1440,9445872510601138765996),(1447,15705358447),(1451,9445656307027733094548),(1479,9150269687976640061527),(1480,117112015798416),(1486,1499307),(1503,9298194954321929101383),(1504,1135043460975263849),(1509,1117021365884239977),(1568,1135035762783133774),(1569,114857251076358489888112700),(1578,633900261411065122790011240592),(1588,102816619585670),(1589,8486466127797655748697),(1613,14228791503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7dc18e806b0831 0xd3c01a80090b16 0x1a940fc82470706 0x1db4029876304d2) (w 0x3c3ba80e30376 0x7404380010d0e 0x1a9402381828013 0x34c14f81bb0af6)) (q (w 0x1a1c0a98a670012 0x119c14740098002 0x1acc357869d001f 0x1f2c5e0828e803b) (w 0x1c166803d016e 0x2d3c09f85e10202 0x4a01ac0090002 0xde040806100fa))) (q (q (w 0x7416e80790c61 0x3bc2a98061033a 0x2d3c245843707e6 0x1c2c4808104fe) (w 0x962021c0010012 0x1840dd801d1086 0x9fc5a785530086 0x400385890012)) (q (w 0x10e09b87d2803b 0x23bc37786dd001d 0x8b42ff80430072 0x4fc2f0801d0e62) (w 0x154c004827f169e 0x6ec0008589000e 0x9c109842c801f 0x7b2007c001001e)))) (q (q (q (w 0x164c02d81570b56 0x1f8404786db0042 0x83439587cb002e 0x8b45338a690422) (w 0xa7c22281530302 0x3c0dd82cd006a 0x14a00ec0010012 0x25d40c1402781da)) (q (w 0x4f433685e10b92 0xb3400e821704da 0x3c0048035053e 0x1afc15d401d8002) (w 0x84408182d90daa 0xf440508016806b 0x17842c583ab06c6 0xd201cc13f0cfe))) (q (q (w 0x8fa01ac13f0cfe 0xd414086db0062 0x400780090072 0x3e003801d0a5e) (w 0x7400784b51521 0x7dc1bf80e4801f 0x76071806105a6 0x13c62a83f30b41)) (q (w 0xdc2c4801101c6 0x14c01682cf003a 0x3c0718001000e 0xb603e8650803b) (w 0x160c0cf807f068d 0x3740ba812104fa 0x1c023807d025a 0x3c0a98a670022))))) (q (q (q (q (w 0x18c07385ac8063 0x31400b821105b2 0x5e04e867f0cde 0x1a6c0c283db0005) (w 0x88403182d906b2 0x5c33886bb0396 0xb34040802d0062 0x19bc01e80090202)) (q (w 0x74007813f0cfe 0x6ec18b40178002 0xd1c1e1825a805b 0x160c0cf8311019a) (w 0x3740ba812104fa 0x584023806d025a 0x54c5338011000e 0xf440f54031801e))) (q (q (w 0x270462a82e70516 0x7c403882b6806b 0xd4110823b0a06 0x48435d821105b2) (w 0x9c09680dd02ea 0x5c0168031009e 0xb3400880e3000e 0x19fc01e80090202)) (q (w 0x3c0a98a67027e 0x85a00bc001003a 0x38c000801700a6 0x90c0184017801e) (w 0x5dc0a74027801e 0x40435a812d0946 0x4fc33f821105b2 0x2401386bb0486)))) (q (q (q (w 0x3c00380170a5e 0x162c3008001003a 0x6c40cb4001802e 0xd1c03880cc800f) (w 0x158c13a40098022 0x42b18158801f 0x5e00080988023 0x2a4200ec289060d)) (q (w 0xc2c00840278a52 0x76294801c8023 0x1a8c4a3824f0ebd 0x1b8c33f83d1041e) (w 0x1d343ae82ef058a 0x1d242b1804101ae 0xb600887e50002 0x18a43868b8f03f1))) (q (q (w 0x2c540418093011a 0xb60168011012e 0xc63c682e50741 0x9a416f8c6b06ed) (w 0x23f201ac0c90062 0x1054195808905c6 0x162c1cd821504a6 0xde3f2815d0cc6)) (q (w 0xf441f180a10ebd 0xbbc01b85e10cfe 0x25c13a87490366 0x443f280010736) (w 0x2a01bc02d0b16 0x43a48093017a 0x17fc0d982e08017 0x1d34371826904ea)))))) (q (q (q (q (q (w 0x44000804101ae 0x17a40c688190b16 0x139c123403982a6 0x2204134826f0442) (w 0x49c38686510ce2 0x24c04680a30166 0xf6008816101e2 0x24c009c08d0025)) (q (w 0x2c01c8275007a 0xb401b8b150b16 0x18a2005c0110fca 0x2c3ab8093011a) (w 0x93c351400b8002 0x1d44371817b0ebe 0x43a4804101ae 0x54c2cf813f0cfe))) (q (q (w 0x1c32016c181142e 0x2c5401bc715091e 0x29a4049808d012e 0xb400887e50302) (w 0xb600580110fca 0xe600080970ead 0xe1c1c582ad0005 0x1b4c091816503ba)) (q (w 0x1d5c0b080830146 0x1eec38d876d0002 0x54c2f480110f26 0x1acc0c08a1714d2) (w 0x1ec401c8b1511d2 0x443f2800b005a 0x2e1f181868007 0x972016c2cf07f1)))) (q (q (q (w 0x1d6410783d107c6 0x1d3400786e30402 0x43a485630082 0x23405740398022) (w 0x7e032801f0b5e 0xf1401ec09303d1 0xc01c801f085a 0xd7c1f18006803f)) (q (w 0x14bc00082bd0ebe 0x73c0e640078b16 0xae40058671045a 0x2a440cf83c50b16) (w 0x2a4413a819f000e 0x443f2801f0b16 0xf4430a40078006 0x8040c082b10152))) (q (q (w 0x3c3a887590dc6 0x1d242b180410e9a 0x1c00887e50002 0x8b40e780568017) (w 0x23401e401f8ce2 0x10e0ba83468073 0xd7a005c0390015 0xaf4137875f02ea)) (q (w 0x104371820f0a5e 0x10b405480010e92 0x10400787510dc6 0x443f280010e92) (w 0x3e00580070006 0x152404985031285 0xb9c24582a307a2 0x82c5ab819b023a))))) (q (q (q (q (w 0x73c0f1822d00f6 0x3dc10181cd1722 0x9d400880ed011a 0x10609f867f0b16) (w 0x61c01683c101f1 0x9d42168023059e 0xe64020801f0b16 0xc2c58275085a)) (q (w 0x443f2800f000e 0xe400b80038016 0x1c0698002800f 0x2ac11784188007) (w 0x8bc12d400781e2 0x162c00383a3074e 0xc01c809a800f 0x234061400b8002))) (q (q (w 0x2c157800702c2 0xc07180010136 0x7541d181f6800f 0x4c04d400b849e) (w 0x26c00380930002 0x31aa000c0030002 0xc4064837704d2 0x604534824a8007)) (q (w 0x9cc4038108800f 0x54415f81170662 0xafc13982950002 0x1143f0400f8002) (w 0x203c59340118fa6 0x1d643ec87db1796 0x4e5a7813f0cde 0x2114104807713f9)))) (q (q (q (w 0x108c3ea40178002 0x8e0c58000803f 0x2018c21f0001 0x7d4000403982a2) (w 0x11605f80008083 0x2023c1ff0001 0x2c4000404983f6 0x15605d800080a7)) (q (w 0x202bc2070001 0x824000405b840a 0xce019800080bb 0x2030c1950001) (w 0x231c000406383fa 0x1b650e800080d7 0x2039c3350001 0xbd400040779482))) (q (q (w 0x1ee0b4800080f3 0x203fc3570001 0xbe4000408395ea 0x2261808000810f) (w 0x2046c0d10001 0xeec000408f8dbe 0x25e09c80008123 0x2042c0850001)) (q (w 0x6f4000409983ca 0x2860c78000813b 0x2052c2790001 0x64400040a7844e) (w 0x2ae14b80008153 0x2056c1bf0001 0x2d400040af8b7e 0x2ce1ae80008163))))))) (q (q (q (q (q (q (w 0x204ac0950001 0x12c00040b582b6 0x2de63480008097 0x27a000c0690001) (w 0x45a034c1050082 0x1024153409f900e 0x2ee0db80c70696 0x12602483c30749)) (q (w 0x201c0288029060d 0x17404f81068053 0x109c3a6405180f6 0x1e3204fc7570ea2) (w 0xa400e40bd899e 0xa6620844a803b 0xe406a8295010d 0x764ba801c817f))) (q (q (w 0x2ac05340c1812a 0x38446582b6814f 0x29c02a82f68187 0xa12062c0650072) (w 0x2da063c0c10156 0x32604e8085009a 0x27201bc0370c51 0x2ba04ec0c112ea)) (q (w 0x2be0498b9d016e 0x34604a809305fd 0x5d40678933003d 0x44163820b00b6) (w 0x198c09f85e10026 0x16bc05d401182ba 0x326c56f811c803f 0xf7c13b83ca8177)))) (q (q (q (w 0x1a5440380ba819f 0x144216801f00d2 0x3e0678529001e 0xf8c2b782d50799) (w 0xb5c06f401f8b12 0x82c09f85e104b2 0x1a604f875880a3 0x1d62044c0650111)) (q (w 0x2d0204fc75d0532 0xea036c09100da 0x22413a80970b12 0xee01c8065052a) (w 0x1261af804907f5 0x2d3c02d81c31681 0x9ac024801e8113 0x7e548819f00ca))) (q (q (w 0x126105814500ad 0x5644fe807107e1 0xf2a032c045012a 0x1144ba899d0172) (w 0xc845a78010812f 0x25c00b89fd028a 0x11401d80650b12 0xc03e870c8023)) (q (w 0xfc187804d036a 0x25420e80e1061a 0x2b40288088802f 0x25405f8b4f0042) (w 0x3ec00c403b8022 0x3b4131803b0d76 0x5640108161002e 0x17a40c08a690c12))))) (q (q (q (q (w 0x25405f8b4f02a6 0xac416d40178022 0x4bc18681b505da 0x11841e88267082a) (w 0x5c051821d005e 0x285c53486090042 0x2f409f866f0302 0x2d3c0c6881902b2)) (q (w 0x5e04a8011017e 0x5c1c1812501ad 0x2fc0108b4f02ba 0x7200bc0950022) (w 0xc3a00cc095017e 0x38435d820b00ce 0x2fc00981610106 0xf5c13d401d8b12))) (q (q (w 0x14c0178461000a 0x3ec015403b8146 0x1aec07780ed04c6 0x2f401d8161003a) (w 0x19bc50b88190032 0x4fc0c0818d0bc2 0x5c2c48013169e 0x2540108011017e)) (q (w 0x4e02280c28023 0xf8c065805100e5 0x8b41348544802f 0xc84123812305ca) (w 0x60453480170556 0xae421689c7019e 0x29c009826301de 0x840088045001e)))) (q (q (q (w 0x3ec5df4017812a 0x140a982470bd2 0xaac07682630642 0x10b400b85890026) (w 0x3c05380cf138e 0x4404a8021008a 0x312007c09d000b 0xadc07040178022)) (q (w 0x37a00cc0ef00fa 0x28f40ba805b0416 0x19bc00c87310d0a 0x54c09f85e914ce) (w 0x3c00b89c7012a 0x4440868236803b 0x15404a8081021e 0xee021812c8057))) (q (q (w 0x4fc33787310d0a 0x1400880950056 0x3c00b89c7085a 0x22002c01d00aa) (w 0x6418a88cb0006 0x10b44e3818114d2 0xc3c0268aff010a 0x254010830901c2)) (q (w 0x422001c00501c6 0x22a004c0870156 0x194438681810652 0x84015808100d6) (w 0x244e380a3012a 0xc02280c700aa 0xea007c00501c6 0x26c01a842d0e62)))))) (q (q (q (q (q (w 0x244e3818114d2 0x1407180c700aa 0x840078003008a 0x161198003812a) (w 0x4a004c0270005 0x1a62007c00501de 0x2c84046401180b2 0xa44091838313f6)) (q (w 0x25401089fd0642 0x3b403f801f011e 0xc2c5801300ca 0x604534800f085a) (w 0x3e0028009138e 0x514105801100d1 0x634325805d00b6 0x5d400d4011938e))) (q (q (w 0x57433181610022 0x140078019138e 0x4604a80210012 0x5e4e380750259) (w 0x441a381750d46 0x24007842d0032 0x6e04a800502c2 0x1ec047816700ed)) (q (w 0x1fc016801b00c2 0x3c04a80111522 0x3e0018005085a 0x4617480590d95) (w 0x3c00280450181 0xf44017806a8037 0x28c1d583630102 0xf4401786ac803b)))) (q (q (q (w 0x2c00383830832 0x71a005c9c70b16 0x1e343ca84230652 0x6ba00fc9c70f26) (w 0xacc36a838b070e 0x118421481230596 0x7c3568329005e 0x3fc0bf800b01e2)) (q (w 0x2d0400a8503046a 0x162c0a28063020a 0x6343258a6900aa 0x28c0c08a17043a) (w 0x1140ae8663080e 0x1400d89c7003a 0x2540108003001e 0x4a4360400b815a))) (q (q (w 0x82c01880591622 0x162c056800b00da 0x60450b821d00aa 0x271c00e80450146) (w 0xc00780050036 0x15ca005c0950042 0x5601784610562 0x1ee437686e501f5)) (q (w 0x60450b8011002a 0x7400581530bd2 0x14c0518021043a 0x6c4e38181142e) (w 0xc002800f008a 0xc4c00b400b812a 0x11c0ba802b004a 0x154008c3470082))))) (q (q (q (q (w 0x114216801b0016 0x5604a8005001e 0x1b8c3a682390ebd 0xb400a87510eb2) (w 0x114029801b0016 0xc04a800f0146 0x4a005c005085a 0x2400580e3000a)) (q (w 0x310c0248028801f 0xc341e8805f036a 0x1c1c1841d0832 0x60430480e30042) (w 0x3344e3813f0cfe 0xc540378071007e 0x162c04a801901c2 0x3c004800b01c6))) (q (q (w 0x1e0018005085a 0xbc1e8811f0831 0x254010801d01ea 0x14c05180e30b16) (w 0x26c00380550022 0x3c0c08a690016 0x244e38003085a 0x2e74001c095000a)) (q (w 0xc04980b700ba 0x1e02280d0800b 0xc00280550079 0x24c01b8b288013) (w 0x1c4e3818114d2 0x10b4054800500aa 0x242c580af04ea 0x27a001c003012a)))) (q (q (q (w 0x5bc105830f048a 0x170c122400580ae 0x25d4000822c800f 0x1f4105873100ee) (w 0xcc05a81050166 0x1e408d40098006 0x88435d400b809a 0x3400083170a06)) (q (w 0x1cc403b8309061e 0x2c4004807d01c6 0x41414f8189012a 0x2d4059820b0072) (w 0x2cc51180030066 0x86c13f82650016 0x260018033016a 0x2e089809900ad))) (q (q (w 0x3e4ba81a300ad 0x5d40b58121000d 0x24404281890416 0xc004829f02aa) (w 0x4fc2f08004800f 0x3c0528007042e 0xa7c00480950096 0x1f402740058006)) (q (w 0x140718305021e 0x5b404a804b0016 0x16001829f0012 0x5b4002807b0551) (w 0x16001829f0012 0x38c070800d05f9 0x409f85e104aa 0x6e40b081f10172)))))))) (q (q (w 0x2d4011808d0416 0xc00281150232 0xcc0b6810e8003 0x1602a8003053e) (w 0xa7c00080550265 0x600180d30006 0x3244ba82230299 0x12c019800504a2)) (w 0x40988095053e 0x80a10006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h69 h75 h79 h95 h97 h111 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457765 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1494 u95 95),(R u112 Z2472 112),Z3680⟩,⟨(R u79 (R u75 Z543 75) 79),Z1791,(R Z2724 u61 61),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨Z1256,(R (R Z2217 u111 111) u123 123),(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z126 65),Z1534,Z2488,Z3737⟩,⟨Z608,(R u98 Z1836 98),Z2753,(R (R Z3900 u8 8) u23 23)⟩,⟨Z917,Z2064,Z2998,Z4008⟩,⟨(R u18 Z1296 18),Z2258,Z3341,Z4117⟩⟩,⟨⟨(R u79 Z331 79),(R u32 (R u24 Z1620 24) 32),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨Z663,(R (R Z1900 u69 69) u97 97),(R u63 Z2823 63),Z3921⟩,⟨(R u82 Z1010 82),Z2103,Z3111,(R Z4029 u23 23)⟩,⟨(R (R Z1366 u11 11) u59 59),Z2307,Z3525,Z4144⟩⟩,⟨⟨(R u1 Z414 1),Z1746,(R Z2645 u123 123),Z3835⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1949 98),Z2912,(R Z3943 u23 23)⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64),Z4051⟩,⟨(R u32 Z1413 32),(R u112 Z2357 112),Z3614,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1499 u95 95) u125 125),(R u112 Z2476 112),Z3686⟩,⟨(R u75 Z547 75),(R Z1796 u97 97),Z2730,Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2009 u111 111),Z2969,Z3991⟩,⟨Z1267,Z2231,(R u127 (R u112 Z3293 112) 127),Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R Z1548 u96 96),Z2513,Z3752⟩,⟨Z628,Z1850,Z2787,(R Z3906 u8 8)⟩,⟨Z949,Z2076,Z3015,Z4014⟩,⟨(R u18 Z1306 18),(R u112 Z2267 112),Z3491,Z4122⟩⟩,⟨⟨(R u79 Z335 79),(R u34 (R u1 Z1666 1) 34),(R Z2615 u59 59),Z3805⟩,⟨Z701,(R u34 Z1906 34),(R u127 Z2849 127),Z3926⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z2114 u97 97),(R Z3118 u123 123),Z4034⟩,⟨(R u75 Z1375 75),(R (R Z2323 u111 111) u125 125),Z3572,Z4150⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1763,(R u56 Z2653 56),Z3847⟩,⟨(R u79 Z804 79),Z1960,Z2932,Z3949⟩,⟨(R (R Z1176 u88 88) u95 95),(R u98 Z2160 98),Z3218,Z4057⟩,⟨(R Z1446 u96 96),Z2363,Z3619,(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1504 32),(R u112 Z2480 112),Z3716⟩,⟨(R u75 Z554 75),(R u34 Z1802 34),Z2739,Z3883⟩,⟨(R u82 Z903 82),(R u56 Z2017 56),Z2978,Z3996⟩,⟨Z1274,Z2243,Z3324,Z4107⟩⟩,⟨⟨(R u1 Z211 1),(R u63 (R u32 Z1557 32) 63),(R Z2539 u97 97),Z3769⟩,⟨(R u79 Z647 79),Z1866,(R Z2802 u120 120),(R Z3911 u8 8)⟩,⟨Z961,Z2089,Z3085,(R Z4018 u23 23)⟩,⟨(R u82 Z1323 82),Z2277,Z3498,Z4127⟩⟩,⟨⟨Z345,(R u34 (R Z1729 u2 2) 34),Z2621,Z3823⟩,⟨Z720,(R u98 Z1932 98),(R u56 Z2860 56),Z3933⟩,⟨Z1064,(R u34 Z2122 34),Z3123,Z4040⟩,⟨(R u32 Z1395 32),Z2329,Z3579,Z4155⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1770,Z2682,Z3859⟩,⟨(R u112 (R u79 Z812 79) 112),Z1981,(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨(R (R Z1180 u88 88) u95 95),Z2175,(R Z3225 u125 125),Z4062⟩,⟨(R Z1469 u61 61),(R u112 Z2370 112),Z3639,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1513 32),(R u112 (R Z2484 u111 111) 112),Z3722⟩,⟨(R u75 Z558 75),(R u98 Z1826 98),(R Z2748 u125 125),(R Z3895 u8 8)⟩,⟨(R u82 Z910 82),(R u112 Z2046 112),Z2992,Z4004⟩,⟨Z1285,(R u112 Z2254 112),Z3333,Z4112⟩⟩,⟨⟨Z288,(R u32 (R u24 Z1608 24) 32),(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨Z654,Z1880,(R u63 (R u56 Z2811 56) 63),(R Z3916 u8 8)⟩,⟨Z966,Z2096,(R (R Z3093 u59 59) u64 64),(R Z4024 u23 23)⟩,⟨(R u82 Z1332 82),(R Z2297 u61 61),Z3505,Z4132⟩⟩,⟨⟨(R Z400 u88 88),(R u98 Z1739 98),Z2632,Z3829⟩,⟨(R u79 (R u75 Z751 75) 79),(R u98 Z1942 98),(R u56 (R u24 Z2872 24) 56),Z3938⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3196,Z4045⟩,⟨(R u32 Z1401 32),Z2348,Z3594,Z4160⟩⟩,⟨⟨Z486,Z1780,Z2700,Z3864⟩,⟨(R u112 Z821 112),Z1985,(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z1239,(R (R Z2196 u11 11) u59 59),Z3229,Z4081⟩,⟨Z1478,(R u63 Z2394 63),Z3661,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1495 u95 95) u125 125),(R u112 Z2473 112),Z3682⟩,⟨(R u79 (R u75 Z544 75) 79),Z1792,(R Z2726 u61 61),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2005 u111 111),Z2965,Z3984⟩,⟨Z1259,Z2223,(R u127 Z3250 127),Z4093⟩⟩,⟨⟨(R u65 Z127 65),Z1535,Z2499,Z3738⟩,⟨Z618,(R u98 Z1837 98),(R u56 Z2755 56),(R Z3901 u8 8)⟩,⟨Z937,Z2065,Z3003,Z4011⟩,⟨(R u18 Z1297 18),(R u112 Z2261 112),Z3458,Z4118⟩⟩,⟨⟨Z332,(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R Z669 u69 69),(R (R Z1901 u69 69) u97 97),(R u127 Z2843 127),(R Z3922 u23 23)⟩,⟨(R u82 Z1011 82),Z2106,Z3113,(R Z4031 u23 23)⟩,⟨(R (R Z1367 u11 11) u59 59),Z2309,Z3553,Z4147⟩⟩,⟨⟨(R u1 Z423 1),Z1751,(R Z2646 u123 123),Z3837⟩,⟨Z777,(R u98 Z1950 98),Z2920,Z3944⟩,⟨Z1167,(R u98 Z2154 98),Z3214,Z4053⟩,⟨Z1430,(R u112 Z2358 112),Z3615,Z1430⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1500,(R u112 Z2477 112),Z3697⟩,⟨(R u75 Z548 75),Z1799,Z2732,Z3880⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z2010 u111 111),Z2971,Z3993⟩,⟨Z1268,Z2232,(R u127 (R u112 Z3296 112) 127),Z4103⟩⟩,⟨⟨Z172,(R Z1549 u96 96),Z2525,Z3756⟩,⟨Z637,Z1852,Z2788,(R Z3907 u8 8)⟩,⟨Z950,Z2077,Z3016,Z4015⟩,⟨(R u82 Z1316 82),(R u112 Z2268 112),Z3493,Z4123⟩⟩,⟨⟨Z336,(R u34 (R u1 Z1668 1) 34),(R Z2616 u59 59),Z3806⟩,⟨Z707,(R u34 Z1910 34),(R u127 Z2850 127),Z3928⟩,⟨Z1051,(R Z2115 u97 97),(R Z3119 u123 123),Z4036⟩,⟨(R u75 Z1381 75),(R (R Z2325 u111 111) u125 125),Z3574,Z4151⟩⟩,⟨⟨(R u65 Z441 65),Z1764,(R u56 Z2664 56),Z3849⟩,⟨(R u79 Z805 79),Z1963,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨(R (R Z1177 u88 88) u95 95),Z2170,Z3222,Z4058⟩,⟨Z1447,(R u112 Z2367 112),Z3620,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z1507,(R u112 Z2481 112),Z3718⟩,⟨(R u79 (R u75 Z555 75) 79),(R u34 Z1810 34),Z2742,Z3884⟩,⟨(R u82 Z906 82),(R u112 Z2039 112),Z2989,Z3997⟩,⟨Z1277,(R u112 Z2250 112),Z3325,Z4108⟩⟩,⟨⟨(R u1 Z212 1),(R u63 (R u32 Z1560 32) 63),Z2541,Z3773⟩,⟨(R u79 Z648 79),Z1867,(R Z2805 u120 120),(R Z3912 u8 8)⟩,⟨Z962,Z2091,Z3086,(R Z4020 u23 23)⟩,⟨(R u82 Z1325 82),Z2278,Z3500,Z4128⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1735 98),Z2623,Z3826⟩,⟨Z721,(R u98 Z1936 98),(R u56 (R u24 Z2863 24) 56),Z3934⟩,⟨(R Z1070 u69 69),(R u34 Z2125 34),Z3177,Z4042⟩,⟨Z1397,Z2335,Z3589,Z4156⟩⟩,⟨⟨(R u65 Z449 65),Z1777,Z2693,Z3860⟩,⟨Z814,Z1982,Z2946,Z3955⟩,⟨(R Z1181 u95 95),(R Z2191 u59 59),(R Z3226 u125 125),Z4063⟩,⟨(R Z1470 u61 61),(R u112 Z2371 112),Z3641,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1516 32),(R u112 (R Z2485 u111 111) 112),Z3724⟩,⟨(R u75 Z562 75),(R u98 Z1827 98),(R Z2750 u125 125),(R Z3896 u8 8)⟩,⟨(R u82 Z912 82),(R u112 Z2052 112),Z2994,Z4005⟩,⟨Z1286,(R u112 Z2255 112),Z3335,Z4113⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u32 (R u24 Z1611 24) 32),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u79 Z656 79),Z1881,(R u63 (R u56 Z2814 56) 63),(R Z3917 u8 8)⟩,⟨Z967,Z2097,(R (R Z3094 u59 59) u64 64),(R Z4026 u23 23)⟩,⟨Z1341,(R Z2299 u61 61),Z3517,Z4141⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1740 98),(R Z2641 u123 123),Z3830⟩,⟨(R u79 Z752 79),(R u98 Z1943 98),(R u56 (R u24 Z2875 24) 56),Z3939⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨Z1404,Z2349,Z3595,Z4161⟩⟩,⟨⟨(R Z509 u66 66),Z1782,Z2719,Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),Z1987,(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z1242,Z2198,(R u63 Z3244 63),Z4083⟩,⟨Z1479,(R u63 Z2396 63),Z3665,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1496 u95 95) u125 125),(R u112 Z2474 112),Z3683⟩,⟨(R u79 (R u75 Z545 75) 79),(R Z1794 u97 97),Z2727,Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),Z2966,Z3985⟩,⟨Z1260,Z2226,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4097⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1536,Z2511,Z3739⟩,⟨Z625,(R u98 Z1839 98),(R u56 Z2756 56),(R Z3902 u8 8)⟩,⟨(R (R Z938 u20 20) u23 23),Z2067,Z3004,Z4012⟩,⟨(R u18 Z1299 18),(R u112 Z2262 112),Z3473,Z4119⟩⟩,⟨⟨Z333,(R (R u32 Z1629 32) u64 64),Z2594,Z3801⟩,⟨Z671,(R (R Z1903 u69 69) u97 97),(R u127 Z2846 127),Z3923⟩,⟨Z1023,Z2109,Z3114,(R Z4032 u23 23)⟩,⟨Z1369,Z2311,Z3555,Z4148⟩⟩,⟨⟨(R u1 Z424 1),Z1752,Z2647,Z3839⟩,⟨(R u32 Z789 32),Z1955,Z2921,Z3945⟩,⟨Z1168,(R u98 Z2157 98),Z3215,Z4054⟩,⟨Z1440,(R u112 Z2359 112),Z3616,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1501 32),(R u112 Z2478 112),Z3699⟩,⟨(R u79 (R u75 Z550 75) 79),(R u34 Z1800 34),Z2736,Z3881⟩,⟨(R u82 Z901 82),Z2011,Z2972,Z3994⟩,⟨Z1271,Z2233,Z3317,Z4104⟩⟩,⟨⟨(R u1 Z206 1),(R Z1550 u96 96),(R Z2537 u97 97),Z3763⟩,⟨Z638,Z1854,Z2789,(R Z3908 u8 8)⟩,⟨Z952,Z2083,Z3017,Z4016⟩,⟨(R u82 Z1319 82),Z2273,Z3495,Z4125⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u1 Z1669 1) 34),(R Z2619 u59 59),Z3808⟩,⟨Z713,(R u34 Z1916 34),(R u127 Z2852 127),Z3929⟩,⟨Z1053,Z2117,(R Z3120 u123 123),Z4038⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3575,Z4152⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1765,(R Z2671 u20 20),Z3854⟩,⟨(R u112 (R u79 Z807 79) 112),Z1971,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R Z1178 u88 88),Z2171,Z3223,Z4059⟩,⟨Z1453,(R u112 Z2368 112),Z3632,Z1453⟩⟩⟩,⟨⟨⟨Z88,Z1510,(R u112 (R Z2482 u111 111) 112),Z3719⟩,⟨(R u79 (R u75 Z556 75) 79),(R u34 Z1811 34),Z2745,Z3885⟩,⟨(R u82 Z907 82),Z2041,Z2990,Z3998⟩,⟨Z1280,Z2252,Z3328,Z4109⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨Z650,Z1874,Z2806,(R Z3913 u8 8)⟩,⟨Z963,Z2093,Z3091,(R Z4022 u23 23)⟩,⟨(R u82 Z1329 82),Z2281,Z3501,Z4130⟩⟩,⟨⟨(R Z349 u69 69),(R u98 Z1736 98),Z2624,Z3827⟩,⟨Z722,(R u98 Z1937 98),(R u56 (R u24 Z2866 24) 56),Z3935⟩,⟨(R Z1072 u69 69),(R u34 Z2128 34),Z3194,Z4043⟩,⟨Z1398,Z2337,Z3591,Z4157⟩⟩,⟨⟨(R u65 Z450 65),Z1778,(R Z2696 u120 120),Z3861⟩,⟨(R u112 Z816 112),Z1983,Z2948,Z3956⟩,⟨Z1235,(R (R Z2193 u11 11) u59 59),(R Z3227 u125 125),Z4064⟩,⟨(R Z1471 u61 61),Z2374,Z3649,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1532,(R u112 (R Z2486 u111 111) 112),Z3733⟩,⟨Z565,(R u98 Z1828 98),(R Z2751 u125 125),(R Z3898 u8 8)⟩,⟨(R u82 Z914 82),(R u112 Z2055 112),Z2995,Z4006⟩,⟨Z1288,(R u112 Z2256 112),Z3337,Z4114⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 (R u24 Z1617 24) 32),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u79 Z657 79),Z1886,(R u63 Z2817 63),Z3918⟩,⟨(R u82 Z998 82),Z2100,(R (R Z3096 u59 59) u64 64),(R Z4027 u23 23)⟩,⟨(R Z1363 u59 59),(R Z2300 u61 61),Z3521,Z4142⟩⟩,⟨⟨(R Z403 u88 88),(R u98 Z1742 98),(R Z2642 u123 123),Z3832⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z1944 98),(R u56 (R u24 Z2878 24) 56),Z3941⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64),Z4048⟩,⟨(R u32 Z1406 32),(R Z2351 u48 48),Z3596,Z4165⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z1789,(R Z2721 u61 61),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),Z1988,(R (R Z2961 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨Z1248,(R u75 Z2200 75),(R u63 Z3245 63),Z4087⟩,⟨Z1481,(R u63 Z2399 63),Z3668,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1497 u95 95) u125 125),(R u112 Z2475 112),Z3684⟩,⟨(R u75 Z546 75),(R Z1795 u97 97),Z2729,Z3877⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2008 u111 111),Z2968,Z3986⟩,⟨Z1265,Z2227,(R u127 Z3291 127),Z4099⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R Z1547 u96 96),Z2512,Z3745⟩,⟨Z627,(R u98 Z1840 98),(R u56 Z2767 56),(R Z3904 u8 8)⟩,⟨(R (R Z940 u20 20) u23 23),Z2070,Z3012,Z4013⟩,⟨(R u18 Z1303 18),(R u112 Z2266 112),Z3488,Z4121⟩⟩,⟨⟨(R u79 Z334 79),(R u34 (R u1 Z1663 1) 34),Z2598,Z3803⟩,⟨Z694,Z1905,(R u127 Z2847 127),Z3924⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z2112 u97 97),Z3115,(R Z4033 u23 23)⟩,⟨(R u75 Z1370 75),Z2320,Z3559,Z4149⟩⟩,⟨⟨(R u1 Z426 1),Z1754,(R u56 Z2652 56),Z3840⟩,⟨(R (R (R Z799 u8 8) u15 15) u48 48),Z1958,Z2922,Z3947⟩,⟨Z1171,(R u98 Z2158 98),Z3216,Z4055⟩,⟨(R Z1441 u96 96),Z2361,Z3617,(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1503 32),(R u112 Z2479 112),Z3706⟩,⟨(R u79 (R u75 Z551 75) 79),(R u34 Z1801 34),Z2738,Z3882⟩,⟨(R u82 Z902 82),(R u56 Z2014 56),Z2977,Z3995⟩,⟨Z1273,Z2239,Z3318,Z4106⟩⟩,⟨⟨(R u1 Z207 1),(R Z1552 u96 96),(R Z2538 u97 97),Z3765⟩,⟨(R u79 Z645 79),Z1860,Z2799,(R Z3910 u8 8)⟩,⟨Z960,Z2086,Z3071,(R Z4017 u23 23)⟩,⟨(R u82 Z1322 82),Z2276,Z3496,Z4126⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1719 34),(R Z2620 u59 59),Z3809⟩,⟨Z719,(R u34 Z1922 34),(R Z2855 u120 120),Z3930⟩,⟨Z1058,(R u34 Z2119 34),(R Z3122 u123 123),Z4039⟩,⟨Z1394,(R (R Z2328 u111 111) u125 125),Z3578,Z4153⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1766,Z2681,Z3858⟩,⟨(R u112 (R u79 Z810 79) 112),Z1979,(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨(R (R Z1179 u88 88) u95 95),Z2172,(R Z3224 u125 125),Z4060⟩,⟨Z1455,(R u112 Z2369 112),Z3635,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1512 32),(R u112 (R Z2483 u111 111) 112),Z3721⟩,⟨(R u79 (R u75 Z557 75) 79),(R u34 Z1813 34),(R Z2747 u125 125),Z3886⟩,⟨(R u82 Z909 82),(R u112 Z2042 112),Z2991,Z4002⟩,⟨Z1282,Z2253,Z3331,Z4111⟩⟩,⟨⟨Z287,(R u32 Z1607 32),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨Z651,Z1877,(R u63 (R u56 Z2808 56) 63),(R Z3915 u8 8)⟩,⟨Z964,Z2094,(R (R Z3092 u59 59) u64 64),(R Z4023 u23 23)⟩,⟨(R u82 Z1331 82),Z2283,Z3503,Z4131⟩⟩,⟨⟨Z383,(R u98 Z1737 98),Z2626,Z3828⟩,⟨Z723,(R u98 Z1938 98),(R u56 Z2871 56),Z3937⟩,⟨(R Z1074 u69 69),(R u34 Z2131 34),Z3195,Z4044⟩,⟨(R u32 Z1400 32),Z2339,Z3593,Z4159⟩⟩,⟨⟨(R u65 Z452 65),Z1779,(R Z2699 u120 120),Z3862⟩,⟨(R u112 Z818 112),Z1984,Z2958,Z3958⟩,⟨Z1236,(R (R Z2195 u11 11) u59 59),(R Z3228 u125 125),Z4079⟩,⟨(R Z1473 u61 61),Z2380,Z3651,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1533,(R u112 Z2487 112),Z3735⟩,⟨(R u75 Z597 75),(R u98 Z1829 98),(R Z2752 u125 125),(R Z3899 u8 8)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2060 u120 120),Z2997,Z4007⟩,⟨(R u18 Z1293 18),Z2257,Z3339,Z4116⟩⟩,⟨⟨Z300,(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u79 Z660 79),Z1892,(R u63 Z2820 63),Z3920⟩,⟨(R u82 Z1000 82),Z2102,Z3110,(R Z4028 u23 23)⟩,⟨(R (R Z1364 u11 11) u59 59),(R Z2302 u61 61),Z3524,Z4143⟩⟩,⟨⟨(R Z404 u88 88),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),Z3833⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z1948 98),(R (R u56 Z2880 56) u64 64),Z3942⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64),Z4049⟩,⟨(R u32 Z1407 32),(R u112 Z2356 112),Z3613,Z4166⟩⟩,⟨⟨(R u75 Z541 75),Z1790,(R Z2722 u61 61),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),Z1990,(R Z2962 u123 123),(R Z3982 u23 23)⟩,⟨Z1251,(R u75 Z2205 75),(R u63 Z3246 63),Z4088⟩,⟨Z1490,(R (R Z2404 u15 15) u48 48),Z3670,Z1490⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
