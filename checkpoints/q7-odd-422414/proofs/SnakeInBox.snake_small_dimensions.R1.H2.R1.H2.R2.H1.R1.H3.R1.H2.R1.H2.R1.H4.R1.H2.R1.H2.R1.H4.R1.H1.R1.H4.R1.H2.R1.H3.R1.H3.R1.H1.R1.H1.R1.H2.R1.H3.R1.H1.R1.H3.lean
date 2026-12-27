import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119857371365406) (lf 141838208024582) (lf 141838208024582)) (lf 129204361715851) (lf 14832771277) (lf 13724936103172250435636)) (node (node (lf 96216999387275) (lf 131957099724906) (lf 96216999387275) (lf 96216999387275)) (lf 132503030800529) (lf 7852499029) (lf 3187075)) (node (lf 118208171532435) (lf 136901614297269) (lf 12839492372788570325020) (lf 3211591)) (node (lf 88521223381137) (lf 12027664488512367419398) (lf 1630361895557480490) (lf 3228021))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 113813078204559) (lf 1892567)) (node (lf 7600770206283894702214) (lf 102816619602099) (lf 48934106488855) (lf 3359007)) (node (lf 14698143901) (lf 12685107371) (lf 194621209395299) (lf 3424599)) (node (lf 56628540137479) (lf 7047094345) (lf 13429788191944845393964) (lf 3359103))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 114912858284177) (lf 16712016089)) (node (lf 10134659219) (lf 12685058227) (lf 66526426882133) (lf 3359023)) (node (lf 10478164998020239958028) (lf 8389107741) (lf 127008828350631) (lf 3260771)) (node (lf 3825541159) (lf 58829979623499) (lf 13577380161132188991536) (lf 128652524994576))) (node (node (node (lf 918820095555379338) (lf 128657491050586) (lf 918820095555379338) (lf 918820095555379338)) (lf 62125695688745) (lf 12470512451469814947858) (lf 139104127525053)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 1558297154291458122) (lf 3440955)) (node (lf 10805829775) (lf 1441222253529727008) (lf 132506789404841) (lf 3506539)) (node (lf 1400875) (lf 981897982156300426) (lf 63228563054643) (lf 100066027552796)))) (node (node (node (node (lf 9799024774) (lf 131951999451166) (lf 9799024774) (lf 9799024774)) (lf 1053937981860438154) (lf 8707854109071898132620) (lf 139104933028053)) (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 1080961229026295952) (lf 14295916693) (lf 3293443)) (node (lf 7896026202252887867526) (lf 1116994424628740264) (lf 139103053717661) (lf 3342667)) (node (lf 160532187676712) (lf 127007083520135) (lf 1062978719843958954) (lf 3252619))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 114363102445710) (lf 2039929)) (node (lf 114910844559501) (lf 133603213598867) (lf 52232641372183) (lf 3490079)) (node (lf 14698127499) (lf 4094124085) (lf 1892455) (lf 3342681)) (node (lf 100617059377319) (lf 15638012103) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 1155211) (lf 136353267253326) (lf 1155211) (lf 1155211)) (lf 96218744414351) (lf 1080978823360118984) (lf 1121530463204868280)) (node (lf 1466515) (lf 16443187381) (lf 136903762043093) (lf 3506479)) (node (lf 10537312397) (lf 139100906021037) (lf 66528037642343) (lf 3408231)) (node (lf 3825541129) (lf 58829979607051) (lf 132507057856689) (lf 138548129792016))) (node (node (node (lf 25839664226315) (lf 138553095848026) (lf 25839664226315) (lf 25839664226315)) (lf 3288702993) (lf 133605361361107) (lf 139104060407996)) (node (lf 30238650327047) (lf 1515577) (lf 14832853203) (lf 3350935)) (node (lf 18144022470681) (lf 630857) (lf 1117024664621465800) (lf 3309933)) (node (lf 32438747488267) (lf 1679437) (lf 1666395090623021106) (lf 119857237147676)))) (node (node (node (node (lf 4764852231) (lf 1425454) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 43435743043599) (lf 1117027414004367540)) (node (node (lf 96217938911371) (lf 138554706460786) (lf 96217938911371) (lf 96217938911371)) (lf 63225610018867) (lf 16443482325) (lf 3449251)) (node (lf 7969714099905612644488) (lf 1531963) (lf 6376087631) (lf 3457359)) (node (lf 12081004712) (lf 963883583378350214) (lf 68727060930667) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 128655343566906) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488486540) (lf 62127843434569) (lf 66527500640313)) (node (lf 7674638247921714299016) (lf 1089973376620322962) (lf 12617996332616565440534) (lf 3227941)) (node (lf 12550660235) (lf 33539064504349) (lf 1612345848116297766) (lf 3473755)) (node (lf 100617059360903) (lf 14027399305) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 13624270987) (lf 126458199326806) (lf 13624270987) (lf 13624270987)) (lf 96768768688270) (lf 50033618231379) (lf 68727329366077)) (node (lf 99516339658901) (lf 1499191) (lf 136903762043033) (lf 3359031)) (node (lf 8117414157133615890572) (lf 851282596235411612) (lf 66527500754985) (lf 3178857)) (node (lf 11342766217) (lf 120410416455883) (lf 132506990739632) (lf 117657945423896))) (node (node (node (lf 25840603750411) (lf 1982578) (lf 25840603750411) (lf 25840603750411)) (lf 7583703057) (lf 1089988771796639890) (lf 25636634718)) (node (lf 87421443301523) (lf 3825655833) (lf 1810525) (lf 3473729)) (node (lf 2214846489) (lf 1745101) (lf 1925227) (lf 3441009)) (node (lf 10994520702001000833034) (lf 5167996941) (lf 2007157) (lf 131951865233436)))) (node (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 12322848423038629232654) (lf 2039991)) (node (lf 113810124955783) (lf 63225878470707) (lf 52232775721043) (lf 3383707)) (node (lf 7969822190145161560200) (lf 172627352576042) (lf 6375989279) (lf 3162451)) (node (lf 56628540153895) (lf 1646665) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 756688309946753158) (lf 138550948364346) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189316623) (lf 12396716465226405969936) (lf 13872528070709319761976)) (node (lf 1204243) (lf 4094107701) (lf 14430134423) (lf 3162407)) (node (lf 14698373259) (lf 4094074909) (lf 15638257831) (lf 3244381)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 1135039063399170220) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 136353804124246) (lf 86321394720907) (lf 86321394720907)) (lf 3288719405) (lf 63228026216531) (lf 14020102025498287898684)) (node (lf 1237015) (lf 30239992635415) (lf 1794139) (lf 3506487)) (node (lf 1288081172622204950) (lf 4094042145) (lf 13282196222757367775272) (lf 3359083)) (node (lf 15637815465) (lf 129207314800843) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 43432789794823) (lf 131956831289446) (lf 43432789794823) (lf 43432789794823)) (lf 97318524493969) (lf 6241820755) (lf 8658034801)) (node (lf 118208171548823) (lf 8120639541) (lf 51133398229021) (lf 3195205)) (node (lf 2214797329) (lf 56630687899719) (lf 58830516477995) (lf 3391859)) (node (lf 129204361732267) (lf 14027432139) (lf 68727597867093) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 1294366) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 15906513101) (lf 139104933028083)) (node (node (lf 113809185431691) (lf 133056611369066) (lf 113809185431691) (lf 113809185431691)) (lf 797232803100295312) (lf 14564368595) (lf 3195139)) (node (lf 100615985488007) (lf 101717107875993) (lf 139103053766869) (lf 3342663)) (node (lf 88521290514584) (lf 118211393167559) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 11208351879) (lf 128655075131446) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 114363102478534) (lf 1892535)) (node (lf 44532435656719) (lf 133603213615283) (lf 52232641470535) (lf 3408159)) (node (lf 12550643859) (lf 12550824107) (lf 15705358563) (lf 3473751)) (node (lf 10846928735012546469894) (lf 7047159881) (lf 13429788193594314162220) (lf 3383707))) (node (node (node (lf 2885804043) (lf 128656685744206) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 132505178595473) (lf 16712016057)) (node (lf 1220755) (lf 16443154611) (lf 66526426882121) (lf 3408175)) (node (lf 10805813389) (lf 103916399665309) (lf 15503777959) (lf 3309923)) (node (lf 7046766631) (lf 58829979639883) (lf 13577380161132188794928) (lf 131951059927056))) (node (node (node (lf 918828891648401546) (lf 131956025983066) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719377) (lf 12470512453668838203410) (lf 139104597410012)) (node (lf 30238650327059) (lf 12416639143) (lf 1558296054712647754) (lf 3473723)) (node (lf 10671546511) (lf 1441222253529661472) (lf 136905372803273) (lf 3539307)) (node (lf 32438747504683) (lf 1053955576194228362) (lf 1666395641519816786) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 133051511095326) (lf 1105927) (lf 1105927)) (lf 1053944578930204810) (lf 1695823) (lf 139104933028021)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 1080961228892078224) (lf 14832836821) (lf 3326211)) (node (lf 7896026205551422750854) (lf 1116994424628740248) (lf 139103053652125) (lf 3359055)) (node (lf 1417385) (lf 127008023109831) (lf 129758144315562) (lf 3375481))) (node (node (node (lf 13356032135) (lf 113262180548666) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 113813011087502) (lf 66528306077785)) (node (lf 114910844690577) (lf 837769598330101906) (lf 12617996333166656897094) (lf 3522847)) (node (lf 14698373277) (lf 4094124077) (lf 57731273482279) (lf 3359067)) (node (lf 96218610196615) (lf 13490512009) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 941365585509941392) (lf 2072701)) (node (lf 1728659) (lf 12685058197) (lf 119311441764505) (lf 3522863)) (node (lf 12684861589) (lf 139100906021021) (lf 62129454243913) (lf 3424615)) (node (lf 7046897705) (lf 12175256455500821782538) (lf 132507057660081) (lf 86871619387416))) (node (node (node (lf 25840603766799) (lf 1884262) (lf 25840603766799) (lf 25840603766799)) (lf 7583703085) (lf 120410819158163) (lf 1139544861982818492)) (node (lf 47830836371463) (lf 3825655861) (lf 14832853195) (lf 3375425)) (node (lf 18144022470673) (lf 178126521466952) (lf 1117024664621465768) (lf 3342701)) (node (lf 58827831894059) (lf 5436448843) (lf 16443662547) (lf 1277980)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 12322848423588720623686) (lf 2040051)) (node (node (lf 113810124955787) (lf 138555109113976) (lf 113810124955787) (lf 113810124955787)) (lf 63225878454323) (lf 16443416725) (lf 3482023)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 6376087583) (lf 3490127)) (node (lf 1368103) (lf 1035941177416278150) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 131953878499386) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 44535523123217) (lf 13872528070710125199448)) (node (lf 7674638256168252850316) (lf 1482805) (lf 14564384979) (lf 3260709)) (node (lf 14698143883) (lf 68723570860085) (lf 1612345848116068390) (lf 3490139)) (node (lf 127005875364007) (lf 15638143177) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 1400971) (lf 128657222615126) (lf 1400971) (lf 1400971)) (lf 96768768655502) (lf 63227757764691) (lf 14020102025498824900700)) (node (lf 117108525703317) (lf 31339772796967) (lf 136903762026649) (lf 3408183)) (node (lf 1302559) (lf 1135011022027194524) (lf 66528037642313) (lf 3211625)) (node (lf 15637749927) (lf 129206509478091) (lf 132506990543024) (lf 119856968712216))) (node (node (node (lf 43432789794827) (lf 2031736) (lf 43432789794827) (lf 43432789794827)) (lf 91882494582086001678942224) (lf 1089990970819895442) (lf 8658067577)) (node (lf 118207768879251) (lf 8120639543) (lf 68725718605909) (lf 3522881)) (node (lf 2214846481) (lf 14228750536) (lf 59930565173323) (lf 3457393)) (node (lf 10994736874783114616842) (lf 6241787981) (lf 68727597867123) (lf 133051376877596)))) (node (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 114912858300615) (lf 1990887)) (node (lf 113811198697607) (lf 63225610002451) (lf 48934106587207) (lf 3244303)) (node (lf 10671595667) (lf 172627285393450) (lf 1859683) (lf 3342675)) (node (lf 30239724199943) (lf 5973286983) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 117661569302606) (lf 900812294115631238) (lf 900812294115631238)) (lf 25841409253391) (lf 132505178595533) (lf 16712114409)) (node (lf 3422740499) (lf 7852204085) (lf 14430036119) (lf 3162411)) (node (lf 981871590655541386) (lf 8389107765) (lf 128108608413863) (lf 3318163)) (node (lf 1035927981128999046) (lf 1663051) (lf 1974385) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 138552827412566) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688749) (lf 50033618214931) (lf 139104664527069)) (node (lf 47830433718291) (lf 1396146674501828646) (lf 51133398278219) (lf 3522871)) (node (lf 1288081172622204942) (lf 3825606689) (lf 13282196226605859799080) (lf 3391851)) (node (lf 15637881001) (lf 120410416439435) (lf 64329148555347) (lf 131951596797976))) (node (node (node (lf 43433863536647) (lf 133056342933606) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849705) (lf 7852433491) (lf 1056889)) (node (lf 100615582834823) (lf 8120639529) (lf 68725718605853) (lf 3227973)) (node (lf 88521357631641) (lf 56630687948871) (lf 1630362445917470794) (lf 3424627)) (node (lf 129205167038635) (lf 14832738507) (lf 68727597867061) (lf 102265185058846))))) (node (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 837765199746654346) (lf 15906611405) (lf 139104664576213)) (node (node (lf 87420906365063) (lf 136355146301546) (lf 87420906365063) (lf 87420906365063)) (lf 1080961229026328744) (lf 14832804051) (lf 3227907)) (node (lf 118208171532423) (lf 136901614280857) (lf 139103053766861) (lf 3162443)) (node (lf 88521290514576) (lf 113812943986823) (lf 129758144512202) (lf 3309941))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 936862535504150670) (lf 1761463)) (node (lf 44533509398543) (lf 133602810945683) (lf 52232641470487) (lf 3440927)) (node (lf 14698127507) (lf 103366643826858) (lf 16242229475) (lf 3490135)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 132505178579089) (lf 136905641238745)) (node (lf 1237139) (lf 12685090997) (lf 66526426882073) (lf 3440943)) (node (lf 12684894365) (lf 139100906021045) (lf 1044962122311188646) (lf 3342691)) (node (lf 3825606697) (lf 50033081278475) (lf 13577380161131920359472) (lf 133050571571216))) (node (node (node (lf 918828892453707914) (lf 133055537627226) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703087) (lf 120410953392339) (lf 139104597409980)) (node (lf 47830836371475) (lf 12416639127) (lf 1558297154224275530) (lf 3506491)) (node (lf 87971601760398) (lf 1441222253261226016) (lf 136905372803241) (lf 3178861)) (node (lf 58827026571307) (lf 1053962173263995018) (lf 1666395641519816754) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (lf 1053944579064422538) (lf 44535523106831) (lf 139104664330421)) (node (node (lf 113810124972175) (lf 138554572243056) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 16443449557) (lf 3350935)) (node (lf 1253401) (lf 9150418326558640242840) (lf 995415378645057692) (lf 3408207)) (node (lf 1482921) (lf 118211393151111) (lf 129207784521898) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 1523770) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 1712209) (lf 66528306077753)) (node (lf 6493974569610265067656) (lf 1089971177462849682) (lf 12617996333166656897046) (lf 3178789)) (node (lf 12550660243) (lf 4094124061) (lf 57731273252903) (lf 3391835)) (node (lf 127005338443943) (lf 14564335817) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 1171595) (lf 119861129461846) (lf 1171595) (lf 1171595)) (lf 96768768688294) (lf 1080978823225868432) (lf 70926889558077)) (node (lf 86321931657363) (lf 16443220149) (lf 136903762043081) (lf 3211569)) (node (lf 12684861581) (lf 139100905971869) (lf 62129454243881) (lf 3457383)) (node (lf 11879653543) (lf 12175328513094859710474) (lf 132506789224625) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 1917034) (lf 43432789811215) (lf 43432789811215)) (lf 3288670225) (lf 120410953375891) (lf 1139544861982818492)) (node (lf 47832447049751) (lf 66524279136309) (lf 14698569931) (lf 3408193)) (node (lf 2214846493) (lf 1679561) (lf 1117020816129196200) (lf 3285391)) (node (lf 58827026554891) (lf 6241755211) (lf 16309313747) (lf 126454307012636)))) (node (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 12322848423588720623630) (lf 2040039)) (node (lf 113811198697611) (lf 63225475784723) (lf 9003002018649834406036) (lf 3514795)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 6376054863) (lf 3244369)) (node (lf 30239724216359) (lf 1035945575462789254) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 62127843434513) (lf 13872528070710125199416)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 14564384967) (lf 3309861)) (node (lf 14698373279) (lf 68723570860077) (lf 1612345298024710182) (lf 3539291)) (node (lf 127005338427527) (lf 14564270217) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 1663115) (lf 131955757547606) (lf 1663115) (lf 1663115)) (lf 96218677297294) (lf 63228026200147) (lf 14020102025498824900668)) (node (lf 810733705035423890) (lf 31339772796951) (lf 136903761928345) (lf 3424567)) (node (lf 18144022421519) (lf 4094107697) (lf 66528037642281) (lf 3309929)) (node (lf 12416589993) (lf 129207314784459) (lf 132506722107568) (lf 1245208))) (node (node (node (lf 43433863536651) (lf 2064508) (lf 43433863536651) (lf 43433863536651)) (lf 97318524526737) (lf 1744981) (lf 8658067569)) (node (lf 87421443301511) (lf 66524279136297) (lf 51133398294557) (lf 3547567)) (node (lf 2214830105) (lf 1630279) (lf 59930565173291) (lf 3482023)) (node (lf 10994736881380184383498) (lf 7315529805) (lf 66528306159701) (lf 136349911810076)))) (node (node (node (node (lf 11208302727) (lf 119858981978166) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 114912858300559) (lf 1990871)) (node (lf 113811198828687) (lf 63225878437907) (lf 48934106587159) (lf 3490065)) (node (lf 10671595659) (lf 103916399648939) (lf 63229100089443) (lf 3359063)) (node (lf 56628540203047) (lf 7047028807) (lf 68727060930605) (lf 3473789))) (node (node (node (lf 900812294652502150) (lf 119860592590926) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417126) (lf 114912858316945) (lf 16712114393)) (node (lf 5570224147) (lf 7852236853) (lf 972895731106496662) (lf 3244331)) (node (lf 981886983818330250) (lf 4094009373) (lf 15504007367) (lf 3514795)) (node (lf 1384489) (lf 50033081294923) (lf 62129722695729) (lf 1179664))) (node (node (node (lf 95118293082253) (lf 1785946) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 63227757748243) (lf 139104664527037)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3359035)) (node (lf 10551960966121102950414) (lf 1441184869865881632) (lf 136905372803303) (lf 3441003)) (node (lf 15637749897) (lf 129206509461643) (lf 64329148555315) (lf 136349643374616))) (node (node (node (lf 43433863667727) (lf 136354877866086) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849681) (lf 6241853525) (lf 1056881)) (node (lf 118207768879239) (lf 8120639513) (lf 68725718491165) (lf 3293509)) (node (lf 88521357631633) (lf 56630151012359) (lf 1630362445917470762) (lf 3539315)) (node (lf 102816082649227) (lf 15906480331) (lf 13724918087124272185396) (lf 113260301500446))))) (node (node (node (node (node (lf 1204363) (lf 128653464518686) (lf 1204363) (lf 1204363)) (lf 1053944579064430763) (lf 15906480269) (lf 139104664576181)) (node (node (lf 96216999387271) (lf 138554169589866) (lf 96216999387271) (lf 96216999387271)) (lf 1080961229026328720) (lf 16443416787) (lf 3285391)) (node (lf 118209782210711) (lf 136901614182553) (lf 139103053766813) (lf 3244363)) (node (lf 88521156264080) (lf 118210990497927) (lf 129758144512170) (lf 3342709))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 114363102478478) (lf 1117025763931635894)) (node (lf 82209907429036952849055752) (lf 102816619585683) (lf 47834326425623) (lf 3473695)) (node (lf 12550643851) (lf 1548349) (lf 16242262243) (lf 3211609)) (node (lf 10847144912192706764806) (lf 14564270279) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 5033517067) (lf 133054732320846) (lf 5033517067) (lf 5033517067)) (lf 97318524510351) (lf 132505178546321) (lf 136905641238713)) (node (lf 12013723795) (lf 12416622741) (lf 12691760790363645214744) (lf 3457327)) (node (lf 14832378013) (lf 103916399599773) (lf 1908841) (lf 3359079)) (node (lf 7046832169) (lf 58829174300683) (lf 132507057856721) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 118211795902611) (lf 139104597278908)) (node (lf 47832446984211) (lf 828762948696850582) (lf 121510733439179) (lf 3522875)) (node (lf 1318945) (lf 11806492700915523780640) (lf 132506789159081) (lf 3244397)) (node (lf 58827831877675) (lf 1053962173398212746) (lf 1666395641519685682) (lf 117658213859356)))) (node (node (node (node (lf 2617368583) (lf 138549069316126) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 52232104534087) (lf 1135043461982863540)) (node (node (lf 113811198713999) (lf 136355683172466) (lf 113811198713999) (lf 113811198713999)) (lf 32439284441139) (lf 14564368533) (lf 3416479)) (node (lf 6789122479188201341064) (lf 1116994424628641944) (lf 6376087639) (lf 3440975)) (node (lf 1482925) (lf 127007486173319) (lf 1941613) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 126456320278586) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 62127843434573) (lf 66528305946681)) (node (lf 7674566190327676371080) (lf 1089973376486105234) (lf 12617996333166656798742) (lf 3195173)) (node (lf 14698143891) (lf 8389107771) (lf 1612345848116297798) (lf 3440987)) (node (lf 100616656707719) (lf 15638077641) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 11476787339) (lf 1753174) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 1728595) (lf 68727329366109)) (node (lf 99516071190675) (lf 9002857885867424759956) (lf 119311441666201) (lf 3277107)) (node (lf 121506572181645) (lf 139100905906333) (lf 66527500755017) (lf 3506535)) (node (lf 12416524455) (lf 12175328519691929477130) (lf 132506990739664) (lf 102264782405656))) (node (node (node (lf 43433863553039) (lf 1966192) (lf 43433863553039) (lf 43433863553039)) (lf 7583703081) (lf 133605361344659) (lf 1056863)) (node (lf 47832446984199) (lf 3825655849) (lf 120960977617098) (lf 3440961)) (node (lf 18144022437905) (lf 1745097) (lf 1117024664621220008) (lf 3375473)) (node (lf 58827831861259) (lf 7315497035) (lf 1099011914909499570) (lf 128653330300956)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 12322848423588720590862) (lf 2040023)) (node (lf 96217938911367) (lf 32439284424723) (lf 1761367) (lf 3547567)) (node (lf 7969822190145161576584) (lf 172627352576050) (lf 6376054815) (lf 3342673)) (node (lf 56628003282983) (lf 1035945575865442438) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 12396576851988690042896) (lf 13872528070710125068344)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 14430134471) (lf 3326245)) (node (lf 14698373267) (lf 68723570860061) (lf 15638257891) (lf 3178845)) (node (lf 1035927981531660455) (lf 15638012041) (lf 1135037413930401964) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 133055269191766) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 63227623530515) (lf 14020102025498824769596)) (node (lf 954862087519248530) (lf 31339772698647) (lf 1117012018962530504) (lf 3473719)) (node (lf 1288047087694561294) (lf 4094107681) (lf 13282160193960348811304) (lf 3342697)) (node (lf 11879653513) (lf 129206375243915) (lf 1085497268139327664) (lf 126454038577176))) (node (node (node (lf 25840603750407) (lf 128658296356966) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849709) (lf 5973385299) (lf 1056893)) (node (lf 100615985504407) (lf 66524279136281) (lf 68725718605901) (lf 3178821)) (node (lf 2214830097) (lf 56630151028807) (lf 59930564976683) (lf 3359091)) (node (lf 102816082665643) (lf 7315628109) (lf 66528306159669) (lf 138548935098396)))) (node (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 114912858267791) (lf 1990839)) (node (lf 6420178585566483398790) (lf 11289920815357093109778) (lf 52232775720983) (lf 3391773)) (node (lf 12550660253) (lf 12685107379) (lf 194620672491619) (lf 3408215)) (node (lf 56628003266567) (lf 5973352521) (lf 13429734148749316948012) (lf 3539325))) (node (node (node (lf 900812294652559497) (lf 1687630) (lf 900812294652559497) (lf 900812294652559497)) (lf 1360113478899417102) (lf 132505178595529) (lf 16712114361)) (node (lf 5570453523) (lf 12416622771) (lf 1777753) (lf 3309867)) (node (lf 981886983952547978) (lf 8389107757) (lf 15504007335) (lf 3162467)) (node (lf 3288670247) (lf 58829174317131) (lf 13577380161132188991568) (lf 126453501706256))) (node (node (node (lf 112710479126669) (lf 126458467762266) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 63228026183699) (lf 139104664395965)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 1558297154291458130) (lf 3391803)) (node (lf 1288081172555022350) (lf 1441222253529727024) (lf 132506789404873) (lf 3457387)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 64329148424243) (lf 86871887822876))) (node (node (node (lf 81605370723237347941498886) (lf 138553901154406) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030833297) (lf 7852466261) (lf 3162371)) (node (lf 100615985488019) (lf 101717107974297) (lf 12839352759550854397980) (lf 3342661)) (node (lf 88521357598865) (lf 56630687883271) (lf 1630362445917274154) (lf 3195253)) (node (lf 129205167055019) (lf 13758980237) (lf 13724936101522781667380) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22563de82671021 0x109a44bc3ad06e5 0x171244cc42b074a 0x1e8c350489b912a) (w 0x1b1244fc6eb113b 0x152443948a18f22 0x1e8c37548a390d6 0x229e21e8426914b)) (q (w 0x1a5c37948a9811e 0x22ae3c8878e8de7 0x1e443b848ad8dde 0x133c1b948af8f1e) (w 0x22ce3d186c09163 0x18ca45ac2710b89 0x1eac33848b78a92 0x1aa445dc6951173))) (q (q (w 0x19c245fc15d117b 0x1e2c460c6990f42 0x23163d1878a9187 0x1ad2463c7a30db9) (w 0xdac0c486fd0e76 0x232e46186369193 0x14d4466c6930e99 0x234646188b6919f)) (q (w 0x1b42469c78b0c69 0xf6427748c5918a 0x235e1fc889691ab 0x1e8c3b748d98852) (w 0x171446ec7a111b7 0xdca46fc5490ce2 0xb2470c43d0882 0x1aaa471c41d0762)))) (q (q (q (w 0x1e243b346ab8d2e 0x6242d086b111cb 0x168447286fa91cf 0x1cf434e48e586d6) (w 0x23a60ff82548d3b 0x1dba475c19d0479 0x9941b248b39166 0x1eb2477c81111db)) (q (w 0x1a9a478c6710d2e 0x10aa479c6c70eea 0xcb43f848f586ea 0x23e61ba842891ef) (w 0x217247dc0f502c9 0x10aa47ec84f0a1e 0x152444d48d991b2 0x217428988029137))) (q (q (w 0x24060f5823e91ff 0xb6a481c1730f79 0xcbc1af490585e6 0x17ec1998654920f) (w 0x22bc2e049098ce6 0x19cc2c885490c72 0x242e15f82aa915f 0x243611082250cc9)) (q (w 0x173a487c8c70dd5 0xf643f749118b4a 0x1bea489c7e90fca 0xdac39c89158f12) (w 0x161227fc4ff122f 0xc0c08749198b4a 0x24763ba87109237 0x1b24389c73d0e25))))) (q (q (q (q (w 0x247e34886d48d93 0x24863cc879b0dd9 0x248e09281290011 0x1b92492c7a30e55) (w 0x1e6c36f49278d2a 0x249e49387329253 0x1e5a495c67710e9 0x474004492d924a)) (q (w 0x19c2498c11b125f 0x23c436d47a78f4e 0x22c626588b091e3 0x904499c6930d8d) (w 0x24c41f49358de2 0x145442749378012 0x204249dc9371273 0x24fe41f893d813a))) (q (q (w 0x4bc4a0c1330011 0x25163d186d09287 0x207c31b88c505bd 0x22b431b494790e6) (w 0xb7c4a286ea9293 0x1c9c3ca86f8928b 0x1c8237cc4c706d6 0x1c9e35287218f22)) (q (w 0x1e8c38e494b895e 0x247c352494d8f16 0x2546062810a929f 0x19c436387750f51) (w 0x1b2a4a9c2410d8f 0x1c8438746cb8d2e 0x255e282837292ab 0x1aa24acc79b0f31)))) (q (q (q (w 0x229438e46958d2a 0x1c7617988728d53 0x274128495b903e 0xa7c34386ce92bb) (w 0x1bdc1b5429f8d66 0x62434686b68d0f 0x1ade28b88028d1b 0x4c4367c12d0011)) (q (w 0x25860ff858a92bf 0xd9e40f894506cd 0x1cb24b1c7a30e15 0x259e38f89658f36) (w 0x14ca4b4c94f02ad 0x2474353496b8e96 0x25ae348896a92db 0x21ca4b7c67310e5))) (q (q (w 0x19ec43949718cf2 0x228645086d492e7 0x10a42118051013d 0x25d61ed84ee813f) (w 0x217a4bbc1b304a9 0x25ee43d897988b2 0x1fde197832d0fed 0x19c41b188a50f41)) (q (w 0x1fb2452c3410f43 0x14ca4bec82f065a 0x1adc427497f8a92 0x260e28e88069303) (w 0x147443649859016 0x9424c4c871130f 0x15b24c5c09503fa 0x26362e985d1075e)))))) (q (q (q (q (q (w 0x21ba3d5c73d0f55 0xecc2ea497192e2 0x1a4c3b9498f875a 0x21d427d885c9323) (w 0x100c2dc49938fd6 0xdbc1b8844c932b 0x1e3c2f98636932f 0x1dc430d869110e2)) (q (w 0x19bc45785c310d6 0x228c2df47718b22 0x1a64438876f0c36 0xb7c4a386d10be6) (w 0x64c171881f01c2 0x13143b8825704a6 0x164443982e90cde 0x1adc28a883f013a))) (q (q (w 0x266e3d187589333 0x150c214499d8f16 0x170c2e0842d1146 0xb7c36886990ede) (w 0x19bc0c982e3103e 0x267e28a883f05d2 0x59407a80f11281 0x75410f828a9343)) (q (w 0x9c44cf825304aa 0x1f544d0817f0f7a 0x125c47e84c5093e 0x145441f809d10e6) (w 0x10a24cfc5bb0d6e 0x10b443589a3871e 0x4cc3b888af0012 0x5fc3de8271025e)))) (q (q (q (w 0x1dc647e82e91342 0x150c12981d5061d 0xac0dd49a58c46 0x95c12981cf05c6) (w 0x2694174886b115e 0x1f544cc842d0852 0x125c2c8899f0ee2 0x145441f809d10e6)) (q (w 0x9dc10547718d6e 0x424013825304aa 0xb940628133026a 0x61a457c1651342) (w 0x17524ccc27d0242 0x26342a385b70876 0x21c43c5861b0c72 0x251c36885f30d32))) (q (q (w 0xc3407082df031e 0x64c0e782e3103e 0x1f54262899904a6 0x22bc43982e90cde) (w 0x21d4436877110de 0x23f428a883f013a 0x17ba186c4970d6e 0x148c31382c909da)) (q (w 0xac0da81910856 0x9540ea827705c6 0xc5c0f0828d04a2 0x1bac34c86dd0632) (w 0xd04004882d06c2 0x1fac0978133026a 0x22bc0b3830d02f6 0x19bc04e877110de))))) (q (q (q (q (w 0x125c47e86b705d2 0x21b443a8515107e 0x1a6436e8318861b 0xd9441686eb03d6) (w 0x1fac13181350682 0x19bc0bf817b0f7a 0x1dc60b388fd05d2 0xcdc457c1eb0631)) (q (w 0x4d4090882d0fd6 0xc2a4cfc6dd1333 0x187c185c30f031a 0x1e2c31b85f310e2) (w 0x1f54262899f0d32 0x1adc174866f0ee2 0x21d4439849711fa 0xc3e186881110da))) (q (q (w 0x17cc28d85ef10e1 0x13b431b85810be2 0x10ac3c5875f0776 0xa40f586990d26) (w 0x242c36e86e3098a 0x26643ea8109105a 0x268417280c5026a 0xba4337830f02ca)) (q (w 0x21cc24b88fd0d6e 0x21b443a8515107e 0xd92084c30d1022 0x24d41b242e584c6) (w 0xc360ce866f04c6 0x264187c12f1275 0x1adc47e883f0212 0xab2084c4970a2a)))) (q (q (q (w 0x17023b8c3250192 0x1e443bd490b9166 0xc5c2f286e1126b 0x16da49dc3370532) (w 0x9344cfc403044a 0x21bc40885d50ba2 0x151c4518193033a 0x1e2c369863505b6)) (q (w 0x1ddc3bc86990d1e 0x21ac28e866f0bca 0x21cc43a85f310da 0x10ac1fc83e4934b) (w 0x21ba4d4c429134f 0x26ae2c785910ba2 0x228c2be899d0c69 0x26b6439866f0b22))) (q (q (w 0x5cc3f5811f1005 0x19bc1af83650682 0x11dc1d186f8935f 0x178c31b86350b2e) (w 0x1d643bb878f0afa 0x1bac37786990d22 0x21bc13e87bd135e 0x7840298209135a)) (q (w 0x21ac28e866f064a 0x21c42f9886d0c42 0x95c439884f0c3a 0x1bac3d18776935f) (w 0x20b414c89070bca 0x63c15f82c5135e 0x19bc12b81d50612 0x21ac28e881f05d2))))))) (q (q (q (q (q (q (w 0x21c42f9886d0c42 0xc2c08688730c3a 0x26323d1c84f0c4a 0x21bc2c789ab03b6) (w 0x26be17489ad0afa 0xd4c08f812b11fd 0xc9416283090316 0x17544cf85d09363)) (q (w 0x1a643c586350a8e 0x26b44d7886f0eb2 0xa6441689b103c2 0x17cc3d189a5051a) (w 0x207c43588710a3a 0x21b431286210c3a 0x19bc427887310ea 0xa0a084c10905d2))) (q (q (w 0xe3401647a383aa 0x26b604c8008933f 0x248632b892106c1 0x1b4a4d7c99b0f2d) (w 0xb6c4d8c7790f36 0x12f24d9c2990bca 0x76c1dc49b58916 0x26e63c58638936f)) (q (w 0x26ee08281010011 0x59406281051281 0x26f612988109283 0x23d24dfc193033a) (w 0x1d342bd85350776 0x1b5c34786930eb6 0x26ac4df82df0da6 0x270609a882c9357)))) (q (q (q (w 0x6424e1c66f120e 0xa644e049c5843e 0x272617482dd138f 0x12a42f482d90a69) (w 0x1d1c3bb89c9094a 0x270c37586990da2 0xd824e1c2e904ae 0x20b434c832f0dd6)) (q (w 0x14d409a81670e8e 0x26ac06c84a902ca 0x20fc28e89c3137e 0x21b440f886b10e2) (w 0x1864174866f10ea 0x24e432186130c2a 0x42430b898111fa 0xd8448783168c87))) (q (q (w 0x185c321884e9357 0x228416d46438212 0x228614c81eb0486 0x14d24e1c617109d) (w 0x1de43a685e90946 0x1b4c36b868f0d26 0x4bc00449c985b6 0x24c4e6c0991397)) (q (w 0x260432189cf907e 0x42430b893911fa 0x190e09a88fc8213 0x257a35bc4970d6e) (w 0x144442e49d18132 0x274409a89d3907e 0x27563c9867e93a3 0x275e0c480010d5a))))) (q (q (q (q (w 0xc324ecc1e503da 0x2404487bd02d6 0x4ac09b883f0fd6 0x274440188ff0a32) (w 0x21c4450882d009a 0xb7a4edc86d00ce 0x1b544eec637093e 0x17c434c86910f16)) (q (w 0x90c2f786c10d8a 0x20b400481eb08de 0x274429180930132 0x21b44278873107e) (w 0x184c49c88fd1302 0x19bc14689db0c3a 0x213a237c52900ce 0x269428e86171392))) (q (q (w 0x2602360c86d0a52 0x1b04438861d13a2 0x90c43681eb105a 0x1a44362824104ae) (w 0x19c23782db0daa 0x1b062f9880c88df 0x20b24d2c79b0ef1 0x25400481371366)) (q (w 0x14642f9883f0136 0x2044401887310e2 0x185c30e898910ea 0x26ce237898111fe) (w 0x24404b89cb10b9 0x24fe49f88110a22 0x20b2237c46f1366 0x248c09b87eb1276)))) (q (q (q (w 0x20fc04d80950012 0x21cc43885190be6 0x262443a88111006 0x260447f86170c3a) (w 0x11be237819d127e 0x1b4c31b849f05b9 0x1de434c868f0f16 0x18da24fc66f0eee)) (q (w 0x129424c82dd118a 0x1266337849f0bce 0x126414c86b71059 0x21c442788730be6) (w 0x21ac30d86210c2a 0xd92237c46f10ea 0x7ac121449f84ae 0xb9c0c98534894b))) (q (q (w 0x17942f1828d0946 0xb92251c7470eee 0x273c4c042e58dd6 0x189435bc93911fa) (w 0x273a237c46f103e 0xbdc3ea48c59272 0x21c430f895a9277 0x17944d882e09367)) (q (w 0x1a3c3a485349363 0x17944d887790952 0x1de43cd87489363 0x273e30b895a9393) (w 0x11bc35b89d18c4a 0xee1da803a88df 0x1ade43e862110b1 0x1adc30a861710a1)))))) (q (q (q (q (q (w 0x276e17988848d6f 0x215a360c6c1101d 0x21624efc6130c2e 0x277e4ef888f0c3a) (w 0x24f0c28d05cd 0xe5233fc6810cfe 0x3fc0044681874a 0xa421449e38206)) (q (w 0x279e2f985e693cb 0x27a637189330479 0x1a062158681084d 0x3c407a800907b6) (w 0x190e321898093d7 0x98c4cc890f06c5 0x184c43849ed8cde 0x256c4f8c51d13df))) (q (q (w 0x1bac3af83610b02 0x1b7437186990d26 0x78421583190776 0x204412982510056) (w 0x4cc097800913da 0x26840bf81670f7a 0x20fc4c088fd0cde 0x190c416832f1272)) (q (w 0x5d409087ea93db 0x1b4434c86eb06c2 0x1f5417880e105be 0x190c416832f13da) (w 0x260447e866f137e 0x82a321c81f109e 0x17c44ee49ed843e 0x184c2f7887312b6)))) (q (q (q (w 0xc5c146829910e2 0x1a4436886dd0f1e 0xd8c37586ef0d32 0x594215816709da) (w 0x19bc0c980270056 0x4cc0978009103e 0x27763cd86c28f1f 0x6740f589e91331)) (q (w 0x27b43c782551022 0x95c40f886d0266 0x20423c7c32f0622 0x64c0ce899984aa) (w 0x26043c788fc93d3 0x270449c883f109e 0x11bc29485230c86 0x21b443a898111fa))) (q (q (w 0x17cc4e384988c87 0x1854438887312b6 0x207c321886b0c36 0x213c43a898111fa) (w 0x1e3e09989e28c87 0x6340d782af05cd 0x163c2c8886f131a 0xcbc1b1865504ae)) (q (w 0x2441686eb0f2e 0x4d409781670d32 0x1e3c0b284a30266 0x21c443585f30a3a) (w 0x186430f862310e6 0x21d4436884f0c86 0x23f423781090cde 0x27b412941099302))))) (q (q (q (q (w 0xbcc3ee44a384aa 0x243c18c464385e2 0x19bc19783610f1f 0x20dc0f588148fbb) (w 0x1ddc4e385e4902b 0x59c1b086eb0d32 0x1fac4a0851d0682 0x19bc436895b10d6)) (q (w 0x17cc312881f0c42 0x1874438861710e6 0x42423788750242 0x27ce1978316938f) (w 0x17943bd86910dc2 0xe344d449f58532 0x27d4416895f0262 0x21ac438851d0be6))) (q (q (w 0x274c436881f10e6 0x189423789c710ea 0x42430e86210c2e 0x15ec2c8886e938f) (w 0x1a441b9875d087e 0x10a43bd83bb07a2 0x12dc23285e30856 0x185c43985f3089e)) (q (w 0x18da4fac61d10e2 0x24ee25f88b11276 0x55c12a806b1021 0x26624fbc0d9004e) (w 0x55c4a3806b0326 0x22c43ea80dd05ee 0x19bc4fb84bd097e 0x185c4398625103e)))) (q (q (q (w 0x55e28c883f071a 0xbdc408819d05bd 0x3f401387d504aa 0x1b5449d84bd01b2) (w 0x1a9434c86910f16 0x1ef40b581570d42 0x7842c8886f0886 0x207c33785810af6)) (q (w 0x185c43985f30c4a 0xeec214861d10e2 0x146441f838d0856 0xb7c24f89be82af) (w 0x3f43ea82f702d2 0x1b4c49d84bd01b2 0x1a6434786eb0f16 0xf440ab87590eb6))) (q (q (w 0x1fac004838d0856 0x19bc09b812b0272 0x21cc2f98625103e 0x27d430e88710c2e) (w 0x12f20abc519107e 0x4a4251838d004e 0x7ac3f588111246 0x21b418b831b066e)) (q (w 0x1874438882d0532 0x10aa24fc625103e 0x127c25a893b07a2 0x1a64348878b0dc2) (w 0xa642f287770ef6 0x20fc4fa8157105a 0x21c440185f30a32 0x21d4436881f10e6)))))))) (q (q (q (q (q (q (q (w 0x185c312846f0cde 0x21ac30e898911fe 0x4260848621138e 0x4ac491809b0409) (w 0x10fc1b94157809e 0x84062800888df 0x12d614c831a893f 0x1b9a350c19d0485)) (q (w 0x1e7c25a86978d2e 0x1e7e2f986568dcf 0x26fe41d86171091 0x14d24e3c2f31091) (w 0x98c12049f5833a 0xc5c463879693ef 0x27ee04c816493f3 0x1b5a4fec32f0ca9))) (q (q (w 0xf7421549ff8d26 0x41408089bb126e 0x1632080c40b0976 0x195a25dc05300aa) (w 0x264c3f5833713f2 0x20b414c80090236 0x23fc43a866f12be 0xa6408f882c93f3)) (q (w 0x113c27185e71326 0x1ddc3c6893b097a 0x1e6434c868f0e56 0xe3442e866f0f2e) (w 0x188429284bb13f2 0x21cc2f988ff0202 0x187443888750c2e 0xeec47e8625103e)))) (q (q (q (w 0x138e08489d307a6 0x19540f0858f0b0d 0x20b44ad832f0fba 0x5940b3866f023e) (w 0x27e41c6842b09c6 0x40431085250976 0x21cc2f9810911fe 0x187443888750c2e)) (q (w 0x274c47e8625103e 0x1fac1a086568eef 0x10ac27187771326 0x12ec4fc838d0cde) (w 0x17cc08486210a4a 0x21c443a861710e6 0x274c312881f0c3a 0x12ec4fc809911fa))) (q (q (w 0x21cc29288710be6 0x185c310861d103e 0x23f447f89d30c4a 0xb6a271c8750212) (w 0x256c33786350a56 0x185c310887310d6 0x13bc1ec883f1272 0x179c2f284f1089e)) (q (w 0x1e5c369877b0cae 0x1a6434786910f16 0xc5c36e86df0dc2 0x21d4084866f0532) (w 0x1952295c2d109c6 0x1a3c2c587990b1e 0xd843ee86ed03c2 0x2640b281670e3a))))) (q (q (q (q (w 0x184c49c883f07b2 0x19bc29588710c3a 0x14ae27188750212 0x8144ca85cb04a5) (w 0x161401586e1844a 0x26421584270b1a 0x149449c883f07b2 0x42430f86230c4a)) (q (w 0xf64215477789c6 0x4140148939107e 0x4cc004810902c6 0x16120b1c4e3025e) (w 0x21d2370c58d0dc2 0x1e723bdc1670fba 0x204432c819d119e 0x7842c582550b1e))) (q (q (w 0x13bc38e84f10ef6 0x146c29285ed0c26 0xac1c7886b0dc2 0xf64215842706ea) (w 0x4243378939107e 0x207c41684e310ea 0x17cc43846e18eee 0x1dee30b861d10e6)) (q (w 0x20fc04c86e102c9 0x58c295877b1272 0x2419b8777103e 0x484099882d0fd6) (w 0x138c43a8135025e 0x20b4373865282c7 0x24277813709e2 0x1dec337838d096e)))) (q (q (q (w 0x21c4312881f10ea 0x163c2c681e10976 0x146441f83d90b0a 0x187429284e31006) (w 0x4240b189810c42 0x11944da84ee8a57 0x100c4ca843f06e6 0x14ac2158423093e)) (q (w 0xf642c68585044a 0x1464292883f0976 0x260440186210c3a 0x426271810902c6) (w 0x17442e983af0895 0x13c028858c82c7 0x138e49c883e893f 0x24e447e83d9107d))) (q (q (w 0x1b862a489b88a57 0x21bc373c5a50b0d 0x904121889503c2 0xb6c36a86910d8a) (w 0x1a460848811033a 0x1c2a36ac5f10bc9 0x1bc2385c5c511b6 0x146440147778d26)) (q (w 0x23fc1ec877b907e 0xbdc45887d48f1b 0x25c0128691097a 0x21cc2928067010a) (w 0x26ec310886b0c2e 0x4bc00484ed07aa 0x4d4416829900aa 0x21c4312881f0f1a)))))) (q (q (q (q (q (w 0x198a3cec52b0c3a 0x78412a47dd8be2 0x1b7416d831b0326 0xac12948db8da2) (w 0x19bc19689aa9277 0x25040b3871d1357 0x20b43f582990f3a 0x207c30b81350242)) (q (w 0x14ac30e88710c4a 0x1244286479d8f1a 0x9c443749b58cd2 0x5f433487bd0b4a) (w 0xd843f58327028e 0x42433789ab06ca 0x26e637581670f1a 0x20444fcc1ff04a1))) (q (q (w 0xd9412b82631403 0x75c4cf4a038cde 0x280c3de499f839a 0x1e34375816102ce) (w 0x21bc4fc88ee9407 0x10a450184430156 0x14ac337895f071a 0x5840b3879d13a6)) (q (w 0x26e2477c6eb0f1a 0x207c477882d0532 0x14ac30e88710c4a 0xb6c0ce881091df) (w 0x236e368829911b6 0x6744dcc8e91021 0xd140c84a038326 0x161c192899f0b5a)))) (q (q (q (w 0x1dca4cfc1ff13f2 0x9942e183650eee 0x161c2c785a510de 0x19923bbc1090cde) (w 0x1ddc2c18321136a 0xb6c146899f1022 0xe34214842d1406 0x236c416895f023e)) (q (w 0x58447786990da2 0x207c292810902ce 0x21c4310886b0c4a 0x14ac02a89bb0c3a) (w 0x1e744e983d30f1a 0x236e14c882c8eef 0x23404c869112be 0x1ddc0b28067013a))) (q (q (w 0x21ac312881f0a4a 0x26ec30e88710c42 0x274c3c6852b00aa 0x185c312895b0f3a) (w 0xc9c333452b8a56 0x1dde14c89aa8d23 0x11323c6c5a50cc5 0x16141c284030b4a)) (q (w 0x24292842b084e 0x5843098615107e 0x14ac0848133025e 0x273c4c0479d9272) (w 0x5fc3ce48ef85a2 0xbc443987d50c2e 0x21ca3cec8ef05e6 0x26ae40f899f8c32))))) (q (q (q (q (w 0x1bc41b1832d1381 0x9c42e087730d26 0x1ef43f5886f1146 0x5fc0bd858f0b4a) (w 0xbf429287d50b0a 0x19bc40f861f0c46 0x18a40b3852b0212 0x207a378c79d1356)) (q (w 0x1bc44c087738c4a 0x25c00446f18f3a 0x4d409782050f3b 0x16142d68941009e) (w 0x187431085250b1a 0x26ee0968204936b 0x24c04e81350409 0x26ac17e87d51342))) (q (q (w 0x273e49c883f1302 0x26404e89bb126d 0xbc43ea89a10126 0x16342c285ad139e) (w 0x2604378852b0212 0x1492378c939107e 0x149249cc6150c26 0x256c4d0c61f0c46)) (q (w 0x1bc64e886f11272 0x1bc637889d111f9 0x26ee41687770fd5 0xe34004895f0236) (w 0x1bc40b080530856 0x14942c689d311fe 0x189440f852b0c42 0x59c47e861d10e2)))) (q (q (q (w 0x2744af8204939f 0x273c0b280530132 0x16344e988ff0202 0x187429285850b5a) (w 0x42429588fd0c42 0x2449d82048203 0x2ac0978133026a 0x16b42d285ab089a)) (q (w 0x109c1d2858d0b0a 0x140c4ab49cf8856 0x17b44e8c4ef12af 0x24e44d0853d0c4e) (w 0x10ac21383a5139e 0x17b425b89d08bdb 0x5842158427074a 0x586080852b0212))) (q (q (w 0x26ea2f6c3871285 0x189440f81670de2 0x48409a861d10e2 0x5860b084e30202) (w 0x204444a890b047d 0x55c0c246f18cde 0x16343bd85ad0202 0x14ac30e85250b0a)) (q (w 0x5844c086210212 0x242e09b800882af 0x55c0478089040a 0x4242c285ad0202) (w 0x14942c6804f0ef6 0x5844c086210c3a 0x140c1b941578a56 0x12dc1c189bb89de))))))) (q (q (q (q (q (q (w 0x16ac3bd81570856 0x188430e85250b0a 0x14ac08481611302 0x16ac4dd41578202) (w 0x10ac2c284b70706 0x1dec310861d0a4a 0x40429581091302 0x26ee014800882c3)) (q (w 0x10ac4e7c9b509c5 0x594099812f1376 0x404295810902c2 0x273c084416182ae) (w 0x26ee0ab81010a56 0x26ec04c89b5061d 0x55c080852b0212 0x228c378415782c2))) (q (q (w 0x19c044809b10de 0x16340f086170ef6 0x16142d2858f02c2 0x2604310861d0a4a) (w 0xc3e084852b02ae 0xe0c21183ad0979 0x13bc28186f186e6 0xc3c004846d018a)) (q (w 0x16342c2804f0b56 0x1dec310861d0a4a 0x4040b081571302 0x2432080c1090a56) (w 0x18420abc18f0c22 0x12f40c7890d091a 0x185c09b80c50416 0xd9a0b0c46d0c3a)))) (q (q (q (w 0x204406e8169033a 0x207c4ad88030fd6 0x242c47f430f8cde 0x3744b482dc86cf) (w 0x3cc25e452b85ee 0xa6429549699162 0x20b43f581690a57 0x207c43988711006)) (q (w 0x22860ce88a082d3 0xd9c4b481690fa9 0x18943bd83d10842 0x248c033861d0c2e) (w 0x23fc004898108da 0x140c28286f082d3 0x11b40b484ef018a 0x23fc4c081090012))) (q (q (w 0x141444b41698ef6 0xd9e27784230a06 0x199a378c4eb11fd 0x25a619287710586) (w 0x20443de8263061d 0x1dec04d8089064e 0x25a41128208861f 0x4ac18789698cd2)) (q (w 0x187430b86250202 0x1f54378862110d6 0xe341b383d11162 0x5a43bd809b0212) (w 0xc3e47f89810966 0x21cc438852b1059 0x5bc3de452b903e 0xc3c401852b0de3))))) (q (q (q (q (w 0xd9c1e888b10faa 0x189447f81090966 0xe34033861d0c2e 0x1dec0b480891302) (w 0xd9e4ee8778861f 0xa640f585e90d42 0x207c438882d1022 0x2762259c98910da)) (q (w 0xb6c12f80e305da 0x1b4c350824105c2 0x17a43bc868f0d86 0xd240c8425f833a) (w 0x6f44dac3450a57 0x26ee0f089d9064a 0x15f42f1858f0fb9 0x1b0c347875b0ef2))) (q (q (w 0xa6c27489bb0d42 0x1ef412f828d0522 0x207c43988711022 0x185c47f810910da) (w 0x12cc044800b1312 0xe3418784bd089e 0x1dec0b4809b0042 0x1874310886b00ce)) (q (w 0x200c08089810c4a 0x13b42154169809a 0x10fc2da425f896e 0xc3e30883730cc6) (w 0x12f424a80fd01a9 0x1ef40b7830c8967 0x188443588ef1006 0x1ac3de416f9302)))) (q (q (q (w 0x1f540b78803061b 0x16d422184b31162 0x10ac1e8830f0cc6 0x5a41c6842911fe) (w 0x4043bd86170c3a 0x2604312881f0212 0x77c12b835e82df 0x1bac3a685310a8e)) (q (w 0x1b4436b86990d26 0x9c00d82df0616 0x123425e80d901fa 0x13ac18788ef02de) (w 0xe34215842907a2 0xd240c881370012 0x19bc193834b068a 0x67430e89890c2e))) (q (q (w 0x21ac4088625103e 0x1dec0b4825f0c42 0x424080898111fe 0x5be1c6890a8037) (w 0x1dec47f89810852 0x3f4004425f82d2 0x26040b7842a8967 0x5be0b4877b11fe)) (q (w 0x6c0b784eb12d1 0x260447f861d0c4a 0x23fc09c81090202 0xe0c4ab89748037) (w 0x5be1ed842b096e 0x10ac277838312ad 0x1f763ba875e8d43 0x25a62c088ef8dc6)))))) (q (q (q (q (q (w 0x21c441681eb096a 0x42435083bb12eb 0x21ac4c4877b11fe 0x207c0b4861d0c42) (w 0x40443689810c4a 0xc3a00dc01b1022 0x238c0db818b031a 0x241e884e706e6)) (q (w 0x11b4232842b0852 0x40400d84b9096e 0x187431086170c4a 0x23fc3bd816902de) (w 0x198a00dc1091302 0x16d40dbc669059a 0xc3e1b9843f061e 0x1844128822b0cc5))) (q (q (w 0x10a4187818f02ae 0x12dc23284e702af 0xc3e1e8861d0c2e 0x185c1b9838302ad) (w 0x8ac12841578c3a 0x89c128446d844a 0x12e623686690442 0x9c251832104a9)) (q (w 0x123425e80c50012 0x5bc08086690cc6 0x4244c0877b02d2 0x12f24c4c8ff0036) (w 0xc840138667091a 0x94c0b0820b0012 0x26242da85cb04a2 0x55c187816f0836)))) (q (q (q (w 0x26043bd88ff07a2 0x5a400d84b90202 0x73412841578212 0x128c10581bb02c3) (w 0x55c214825f071a 0x5bc31086250972 0x23fc3bd81690036 0x6e08481011302)) (q (w 0x9540e680270375 0x13ac00d415784a2 0x12dc350401b91fe 0x5a400d816f8856) (w 0x4244c088ff0ef6 0x5a602982548037 0x27fc3a6425f8946 0x2042187c53505b6))) (q (q (w 0x64c0ce86a184be 0x1c7414c830f0e9b 0x21ac438882d0a3a 0xe344af886d103e) (w 0x188430b86250202 0x1dee00d83750c3a 0x140c28285ed06e5 0x4243bd89d309de)) (q (w 0x184225bc4b70036 0x17b63348663059a 0xf941b883fb07fa 0x187430b81010212) (w 0xac4ba86a08ef7 0x21ac43880090a3a 0x4bc09a886d103e 0x12dc1dd80550ef6))))) (q (q (q (q (w 0x1884312801b0202 0x1c743bb44b78c3a 0x20b43f5894102ce 0x185c312881f10e2) (w 0x6c09081350c3a 0x23fe14c83168eef 0x7ac2bf88ef0631 0x1543bb877a9283)) (q (w 0x1dee3cd875a8eef 0x17c433249818da6 0x1794193858f1313 0x1d6c3bc83170af6) (w 0x1b4c207868f0dbe 0xa643a682db061e 0x1c7441f882d0a3a 0x21c409a886d10d6))) (q (q (w 0x1ddc21589d3103e 0x189400d81010212 0x12dc30e86210c2e 0x140c23484ee861f) (w 0x13bc2f58662881f 0x103c1b985050806 0xc64477857c881f 0x21ac408851d03d6)) (q (w 0xe3c193858f04be 0x20b433386630056 0x4cc09a84870012 0x21c4277812f08e2) (w 0xe94436840f12ae 0x404084842b084e 0xc3c27188fd0036 0x12de1968318881f)))) (q (q (q (w 0x17ae3af86930dc6 0x103c1dd851d0b02 0x7ac09087eb10d6 0x404436825f1022) (w 0x23f400d8135105a 0xb041554777861e 0x1814155c6670bde 0x1ddc438861f0ef3)) (q (w 0x148c1b9813509da 0x424015838f070a 0x4bc00483d10202 0x23f427183db0036) (w 0xdca3bbc40f061e 0xf4447184ed0ef2 0x10a41ed812f0012 0x1d6c2bf47798c3e))) (q (q (w 0x1b4c331868f0b1e 0xbdc4a382df0be2 0x3644f587d5098a 0x20440f5819d0ef2) (w 0x6c084866f0946 0x23f427183db0776 0x187c40f877710da 0x404291861310e6)) (q (w 0x20b430d886b081e 0x187c155468f861e 0xb7c25485328557 0x1e2c34c86d10e8e) (w 0x10fc43788a30c6a 0xaac2f8860506e6 0x1a3c0c984ed0e3a 0x4bc1e881090cde))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc21488fd0036 0x187c40f830f09c6 0x404291861310e6 0x4d430d886b081e) (w 0xaae18788fd0036 0x172c12889411021 0x163c116820b0b6a 0x4243338663064e)) (q (w 0x103c1ed83d10776 0x10a4080886d11fa 0xc3c41684e30eee 0x1a3e24384708953) (w 0x20440f585eb0afd 0x16c42e5820b04a2 0xf6c1dd81090b1e 0x21b447e84e3081e))) (q (q (w 0x17ae187882d0202 0x207c4ad82990931 0x62c113898d0c46 0x20b42f5866906a2) (w 0x183409087eb0be2 0x4d4254860910e6 0x23f427187770852 0xaac438801b061e)) (q (w 0x188c45144998212 0x1dbc1af85c512b6 0xc6436e86990dd6 0x12e440881eb04ca) (w 0x40443681090cde 0x138c3bb8429085a 0x20b41a88327061e 0x228c311881e8bd7)))) (q (q (q (w 0x1dbc37185bf096a 0x1d643af86990d26 0x11b440881eb0afe 0x17ac334858f0b6a) (w 0x1834304849910de 0x10b443683bb0cde 0x4d42548121105a 0x138c1e887770852)) (q (w 0xaac43881090202 0x6c18788fd081e 0x21ac28e89748933 0x204431486151356) (w 0x16d40c7846d0c22 0x23f420783d10776 0x404436830f09c6 0x14744d844b590e2))) (q (q (w 0x26ac43582990e9a 0xb3430886290c2a 0xdcc21f84b50cd2 0x20b425485f10932) (w 0x10a41558871026a 0xf4400d81090eee 0xc3c47e84e3081e 0x2042084c10110da)) (q (w 0x10fc21442ab8946 0x23f427581088933 0x16d2084c40f061e 0x424427440f8b96) (w 0x14744ef4109861e 0x1a5c18a430f8d6e 0x12d62af85ce8953 0x1d6a271c8b3047d))))) (q (q (q (q (w 0x188443545eb93ba 0x144af882c8cdf 0x24c4d646938036 0x42400d89c113a6) (w 0x1c7445046938d26 0x185c084806710e2 0x21ac40f886d0c3a 0x213c31086250202)) (q (w 0x124433441018d26 0x1b463c987188d27 0x42400d8101127d 0x1b762a3852e8203) (w 0x422371c7930e09 0x40424b88fd118a 0x17cc425401b8036 0x42604c88fa8203))) (q (q (w 0x1c1640982630f85 0x1c1238cc23304ca 0x164432c4705912a 0x1d362c885c28e8f) (w 0x10aa3a5c7910e95 0x134213438b8716 0x1d6e24583728eb3 0x108a3afc09d084d)) (q (w 0x63c14543838706 0x174c0ec856c8eef 0xe9c1b947798b9e 0xa240c582868f23) (w 0xa261008254850f 0x170a409c7dd0afd 0x27421544e389c6 0x1a643cb8658912b)))) (q (q (q (w 0x44ea86f68d33 0xa5c4eb46f786d6 0xc9c33448a1851e 0x231624686629167) (w 0x622471c3d90845 0x37c0ac429f853e 0x150429248ef8a2e 0x23ee3cd86a28a83)) (q (w 0x1e9247ec5f31195 0x19c426e893f92ca 0x18743108524928f 0xef41e286f692eb) (w 0x26c61168662935b 0xf8e277805507c5 0x26ee33b834106c1 0x252633d894906c1))) (q (q (w 0x1a6626e86990e55 0x1752395c5910af5 0x23ec39649c18aba 0x23ee27081590e5b) (w 0x10dc1b589150e29 0x116c22886f6886f 0x95c2a385d48e2b 0x245617e83650c72)) (q (w 0x273e16182cd0649 0x27a0b0c16104a9 0x1d6204fc4290046 0x1e94338475980aa) (w 0x22ee45d87328f4b 0xf3434586e90e11 0x16ac2c249d38002 0x5924eec3d313ab)))))) (q (q (q (q (q (w 0x23c416e49df82fe 0x1ea63d4867091e3 0x1c4620c87110eea 0xb723bac8bd02b1) (w 0x252c0ac48bd929e 0x19c43d587249297 0x1e924a7c4af0f57 0x1e663cc89eb8f36)) (q (w 0x1c9237fc6ff06d5 0x3b44a747258e7a 0xc6c34b87ac929f 0x1bd436d49ff8ce2) (w 0x38417b88f08db7 0x109c01284228deb 0x281636d82e09407 0x281e2118a030729))) (q (q (w 0x19c2504c0ed02b1 0x152429748dd91ba 0x1bee37d836a9417 0xc6436fc9eb0dbd) (w 0x2836011842893d7 0x281a507c6030cc5 0x3c29a4a1187a6 0xdae37e836a9427)) (q (w 0x156a37ec21911c9 0x239629785350386 0xb72399c73d0e65 0x34c24a473d81da) (w 0x1b7e36f8316942b 0x161c2c2805707c1 0x19c449f84de942f 0x28662a385d0927f)))) (q (q (q (w 0x81250dc37b0825 0x173a50ec31d0442 0xbf44a44a1f8aba 0x2886036815a9293) (w 0x22da511c2f106c9 0x144c0ac48b78cf2 0xa260488288944b 0x2452c6771149)) (q (w 0x1a2c00046898d12 0x1a0e34180008d17 0x622000c6850001 0x1abc0c446858d5a) (w 0x1abe35881888d5b 0x622358c6b30311 0x1eb433841898d6a 0x1a7e3cd869e8ce3))) (q (q (w 0x1ae2359c7930e7d 0x1e4c35d46b58f26 0x1aee3ca877e8d73 0x1ab2341c7950d05) (w 0x1e243c046ad8f2a 0x63c480008e7f 0x1bea357c7890d5d 0x1db43a046fb8f12)) (q (w 0x1ac63b686b08e83 0xdaa344c73b0d11 0x1ba4345436b8e76 0x103e201840e8d17) (w 0x2822374c677120d 0x144c47d473b8a2e 0x1dfe33c889a8edb 0xdaa3c0c517129d))))) (q (q (q (q (w 0x108a3c4c4c30982 0x2594272479386ea 0xac00447958f4a 0x1eb61e18a1a8f37) (w 0x175244dc9650e19 0x16dc115818b0ada 0x18d247dc7790b6f 0x170432a890786aa)) (q (w 0x23044c889590f16 0xd824a7c7a90f4a 0x10142e94a09865a 0x153c2a888c89437) (w 0x28a60298208944f 0x170a515c8c10dd5 0xf445034a2d91ba 0x28c62d78778945f))) (q (q (w 0x10a4211805107c9 0x199c11685b49467 0x28de19f868c946b 0x16fa51cc02902c9) (w 0x28ac1b248dd91ba 0x28ee02782089457 0x28f61b288ad0c71 0x4f251fc68b0e35)) (q (w 0x19c0b24a41800a 0x29160f388c89487 0x1c3a516c5911459 0x291e2f1870f926a) (w 0x137a524c4c30ded 0x1ccc3a7492d925a 0xdec29784dd1497 0x24b432b4a4d8786)))) (q (q (q (w 0x15cc329492d866e 0x293e4ac84dd0bc6 0x14400183950851 0x281c529c3e514a3) (w 0x295e11285b894ab 0x2252cc5850b1a 0xdac3aa4a5b8046 0x297e345875694bb)) (q (w 0x1c8a530c5a5142d 0x1474255857b0fba 0x298e22c83c306f6 0x1caa532c08502c9) (w 0x17cc28e88b7133a 0x299e0818164933b 0x592496c4fb1259 0x166c4644a6981b2))) (q (q (w 0x28d43314a6b8b3a 0x198a536c609146b 0xeec2774a6f8c12 0xf6452c4a71889e) (w 0x29ce19787a094b3 0x19a253ac4fb09bd 0x24d439742cd859a 0x29e62a385ce94ef)) (q (w 0x16124a3c3c3128d 0x142c1b94a7b87f6 0x1a343b54a7d8a12 0x231624588c494ff) (w 0x285a540c7670b3d 0xe942e74a8386da 0xebc2e84a858752 0xaec2ff4a878ba6))))))) (q (q (q (q (q (q (w 0xf8a15dc6330c72 0x104a544c5a50b5e 0x1612545c3f307da 0x2ba546c5a707aa) (w 0xfdc37e4a8f87fe 0x1bf62a485bf0b8a 0x2a461fb83ed0af5 0x14ba549c68d0ead)) (q (w 0x10b42e74a7994f2 0xeb41d98910952b 0x2a660658470952f 0x12aa54dc0eb1359) (w 0x9bc1af4a9d86f6 0x17ec2fc8a6b05f6 0x16fa54fc6590cae 0xf8a550c42f0b36))) (q (q (w 0x10d445a4aa39532 0x46406080d6916b 0x1a343c340c1822e 0x16342028a5681af) (w 0x1af40f94a578b0a 0x16bc33141f38d5e 0x117407284b08d7b 0x2a9e2d38584954b)) (q (w 0xdca554c56306e5 0xdca555c4cd0992 0x225a556c4d509a6 0x13ba44bc48b0802) (w 0xcbc1b04a999532 0x2ac61978362955f 0x199a4eac3d513a9 0x178a559c60b068a)))) (q (q (q (w 0x19a255ac7a7126a 0xd408b4ab7869e 0x2a7622c8a9c9573 0x9fc2eb47ab8f56) (w 0x10141fe84ee9577 0x2afe02e80ac957b 0x283a560c5b10cc9 0x255c561c3730b5e)) (q (w 0xdc454c446988d2 0x281a562ca5914ae 0x2a62563c423074e 0x8941024ac987a2) (w 0x2b3628e852e9597 0x9ce13986ad0d99 0xf32366c2c506a1 0x18021e6c6870dc6))) (q (q (w 0x1b8e2f185e9056e 0x2356248848711a9 0xdca47ac06711e9 0xdc45644a6d94da) (w 0x255c53783729593 0x2b161ec8ac494df 0xe54014801f0229 0x2b460278426959f)) (q (w 0x169454b88c509ad 0x2a9e1e98aa695a7 0x1a3256ac36f0a19 0x14c256bc26b04de) (w 0xb7256cc5510332 0x3b40ae4adb8bbe 0xdac3c285fc95bb 0x1d6e1fd875a95bf))))) (q (q (q (q (w 0x229a570c3dd084d 0xf4c21148a787a6 0x11be21d846e95c7 0x28421c1c43f0705) (w 0x23141b94a1186da 0x135a572c5a5152e 0x16da573c36d06e2 0x18e22dbc77907fa)) (q (w 0xa342f448c39186 0x2bae0f7858095d3 0x2bb61b885af0bd9 0x16d2577c40306e5) (w 0x11642564af186e2 0x2bd622c84aa95e7 0x12c2370c8c10dc1 0xc6257bc4dd12ce))) (q (q (w 0x2a5c5194af9924e 0x199257dc36d074e 0x171c3314afd8c0e 0x2c06389876095ff) (w 0x2c0e1b984050b9d 0x16bc2e786450cc5 0xdcc24183e2960b 0x1e163448784960f)) (q (w 0x592584c22b0cc9 0x7842be4b0b81ee 0x2c3e4ad8634961b 0x2c4634286b903e9) (w 0x22589c2fd104d 0x15545354b1580a6 0xcec1b045558aa6 0x9743424b1785f2)))) (q (q (q (w 0x1e3c5584b1984b2 0x9740c44b1b865e 0xf4c4544b1d84b2 0x2c860438252963f) (w 0x14e629c85cd04a5 0x952591c0950855 0x199a592c1610376 0x1144e942c18582)) (q (w 0x2c9e015825493a7 0x13ba594c5d90a81 0x2742144b2b8196 0x148c2f78626965b) (w 0x269e4d38b2c8a47 0x259e27289670955 0x16342c383fd07c1 0x2cc613e898e965f))) (q (q (w 0x109c21483fb0f21 0x9942a48a3c8f23 0x2cce2a181ba947b 0x6ea59ac0c302a1) (w 0x6b41264b3783a6 0x2cee06483249673 0x56a59ec2270ba5 0x233453c4b3f8a26)) (q (w 0xe34044842894f3 0x2d0e21f84229683 0x1a325a2c9c90bc5 0x1abc3834b4783ca) (w 0x2d2e01080089693 0x2d360c582771319 0x112a5a7c72b10e9 0x1e3c1b14b5187f2)))))) (q (q (q (q (q (w 0x6ec0c5820a8f1f 0x2c9402984a3164a 0x2d562cc865496a7 0x44a5abc21313ad) (w 0x110c3de4b59819a 0x2d6e132826310de 0x1612533c09914cd 0x15fa565c58d1596)) (q (w 0x22dc4394b5d8bd6 0x67c0cb89d696bf 0x1994202850c833f 0x99c3db4b618cce) (w 0xeec2c7858a96c7 0x2d9e35c868496cb 0x8f25b4c9a50bcd 0xa6416d4b6b8d96))) (q (q (w 0x288e1328a2296db 0x12625b7c19d10d5 0x10fc1ca4499870a 0xa3c199831496e3) (w 0x2dd628e857c96e7 0xe525bbc5f310d1 0xe9c1ca4b798752 0x2df628e85e496f7)) (q (w 0x16325bfc5630b9d 0x105a5c0c58707fa 0x10d42e24b8386f6 0x1b1e3638242970b) (w 0x207a5c3c07d117d 0x3b42564b8996de 0x2e361a087ea9717 0x16a42c34b8f90ea)))) (q (q (q (w 0x59c05b89028b53 0x2e4e13285c09723 0xcbc254c4a90ce1 0x2e5e34486be972b) (w 0x25c0b241f183e2 0x296a5cdc0f51733 0x296e128824d009a 0x12142394b9d9676)) (q (w 0x1244308448589d2 0x1e72274c6690cca 0xb14192479d8122 0x7540e7824c973f) (w 0x2e8e0bf8a649743 0x18425d2c3490ee1 0x7e425146938d26 0x16c45a64ba784aa))) (q (q (w 0x7e42d685869753 0x2e7e15f8b9e9757 0x1742307c6930c1d 0xf0c20946938b4a) (w 0x2ebe029820a975b 0x220a080c101108d 0x180c33248838be6 0x2ece28e88209763)) (q (w 0x1c525dac06f0f69 0x16d25dbc3c5077a 0xd1419245b5880a 0x2eee0ff8b2e9773) (w 0x16325dec02702c9 0x186c2914bbf83fe 0x19942da86668a47 0x2f060d58b208b6b))))) (q (q (q (q (w 0x9e40d580870495 0x9ec13b81909787 0x10044ab850c978b 0x16a25e3c49114fa) (w 0xdc42254bc983f2 0x2f360ea85d09797 0x2e84129804f0415 0x2f3e0ea81cf0316)) (q (w 0x9945e8c5490b81 0x9fc140819097a7 0x1694166878c97ab 0x19945e38668859b) (w 0x2f5e2ae85d0978f 0x2f6630583450cc9 0x198a5edc5a50cc9 0x26144024bdd8c16))) (q (q (w 0x2f7e1e184e0930b 0x14ba5f0c44706e5 0x164446e4b45968a 0xd3433348dd8cea) (w 0x2f960f5857c97c7 0x4fa364c6c90481 0xf642134be780aa 0x25be4b7887497d3)) (q (w 0x2fae53e834f0cd9 0x233e28e88cf0f51 0x25c08181b10059 0x2fbe26287d497db) (w 0x27242f44bf190e6 0x2fc442749c98a5e 0x94c027824c97e7 0x7640e98252809f)))) (q (q (q (w 0xdb41f2889897eb 0x240e481880297ef 0x4625fcc0d9022d 0x18341b94bfb81a2) (w 0x2ab41828bfa8c1b 0xecc1db811897fb 0x8ac20743b78ada 0x12160658484881f)) (q (w 0x213a599c02b1665 0x19dc5584bef97de 0x2ffe28984e09563 0x2dfa3a6c6750e99) (w 0x19cc3cf4c01887e 0x1d1e33a87468f3f 0x2bca5c5c5171715 0x3d45d14af38a1e))) (q (q (w 0x1eb628887ac9747 0x288253ac51314e9 0x144454e4a218a32 0x2a9628b8aa4953b) (w 0x2c5a57dc3ad15f5 0x145c56e4b178ce6 0x2b7633c8bd28a2f 0x1e423d5c5110f55)) (q (w 0x19e446847918916 0x23f633988fc91a3 0x2482517c36d145d 0x143c4b349218cee) (w 0x2bde2878af692cf 0x1e52526c5151499 0x19cc4a747958a32 0x245633d8914929f)))))))) (q (q (q (q (q (q (q (w 0x2bd2550c6751541 0x19dc58d4af58a1e 0x2f4e44b87909637 0x251a511c67d1445) (w 0x2744d349478a22 0x29ce33b8a72934f 0x298a5cac6771729 0x19f451e4a638a2a)) (q (w 0x1bf633c86fc947b 0x1fe000869b00fd 0x1a6e02a84eb07c9 0x2902601c51d0a61) (w 0x14ec59b4a418006 0x894105453b8056 0x301e2c18057180b 0x3016126804f1809))) (q (q (w 0x14ca604c6190ad9 0x1d142904c0b86f6 0x1d7c5b88894981b 0x6cc0d4898c96e3) (w 0xe565fb83948367 0x259a607c0570d01 0x259e21383750776 0x224a608c05314b5)) (q (w 0x812609c87f0a92 0x30562c3858500ae 0x12622acca930ab1 0x10d441f4c178132) (w 0x25400444358f7a 0x279604d89e49833 0x16e62c38b810b71 0x223a60dc12f0f39)))) (q (q (q (w 0x221260ec87b0a92 0xb9a60fc8770a92 0x1a02610c1b10206 0x213a611c00307ba) (w 0x3096438885d15e6 0x1612613c3c30b01 0x7fc5ce4c298b96 0x30b6062813a9857)) (q (w 0x192617c1f90499 0x23c0584407880e 0x28602680a09863 0x174c619c41d0b09) (w 0x3140dc82e6986b 0x183c5604c37800a 0x1841184c398b62 0x30ee150819080c3))) (q (q (w 0x1fce3f984fb10c9 0x30f62448487059d 0x24ee04d893b0855 0x30fe59d80550275) (w 0x942620c5490c69 0x21c12a4c4384fa 0x13a45788610988b 0x8417346118b6a)) (q (w 0x184411584e895e3 0x293622c8a4c8c23 0x1e6633987990f3d 0x1ff23cfc13714b5) (w 0x130c3194c4786f6 0x15563398a6b0aaa 0x642624c29905b9 0x199a625cb9f1742))))) (q (q (q (q (w 0x147452649b19362 0x7ac5ae8900949b 0x15ec2f5824096bb 0x205c417851d033a) (w 0x8f241acb5d106a 0x17a21b3c5e506ce 0x2d7629a82e1094e 0x313641f83c310b9)) (q (w 0x6745f2898105b5 0x29724c0c2990a3a 0x71c2ad83ef08f6 0x16042f485e5073a) (w 0x260411e85310a6a 0x2334499851d03d6 0x1b4c4d286d70fba 0x1b4e0ce829905b6))) (q (q (w 0x1f42030c20d00c1 0x208a106c0ed01ba 0x9423e8c81703d6 0x260600180230416) (w 0x8343e680df1035 0x8fc4798b3e841b 0x2dac338481b80d6 0x209c0ce887c91e7)) (q (w 0x2dae22185d494bb 0xb7a627c6750f51 0x10c5ab4c5181da 0xd8a5abc241047a) (w 0xa5c1704c5384ca 0x315e07984b298ab 0x3166495860b12e5 0x309262dc07d107d)))) (q (q (q (w 0xf0c43b4c5d8e4a 0x317e20b841506f6 0x2404411819d10ed 0x75c1424c618482) (w 0x2012631c0b3015e 0x28aa632c7d702e2 0xc1c0c84a2b85e6 0x22c6214c67860a)) (q (w 0x31ae57c84e098d3 0x1962636c1ab04a5 0x7ac40d4c6f8cee 0x31c603587fe9037) (w 0x167a639c01b1181 0xcec51b459f8ed2 0x31d602181f4946f 0x90263bc3df0b19))) (q (q (w 0x69a63ac23d18ea 0x69e11e823f001e 0x1a320d2c0130349 0x22176c2f505da) (w 0x18b432a4c798246 0x1ad40d34c7b8b82 0x80412841a78d0a 0x31fe3ee857c98fb)) (q (w 0x1bfa640c3d91655 0x26c2514c8385da 0x321e0d88252990b 0xf645014c898136) (w 0x32361ed84269917 0x6c5ca4c8f8106 0x1abe3578a80972b 0x1952540c2991729)))))) (q (q (q (q (q (w 0x7845ca49af935e 0x324e1e9858a9923 0xd8464acc730dd5 0x32661978677192f) (w 0x93264dc01b0dbd 0x64c1254c9d8326 0x32860c98904993f 0x93a651c0e90cfd)) (q (w 0x3340854ca583c2 0x43c00e803a994f 0x32a616282cb0226 0x2cda655ca8712ad) (w 0x78464e4cad8046 0x11ee23d8600995f 0x1e92300c6b50d09 0x6c3384cb18036))) (q (q (w 0x32ce64a83648ce3 0xa6436f4cb584ae 0x310633c8c408dbf 0x156a65bc26514e5) (w 0x32e62988535073a 0x2282651c0e31945 0x78c0f4819b032a 0x12a60f584a89977)) (q (w 0x17a265ec60908dd 0x147c23dc5e508f6 0x1a1434686b30f0e 0x1dc03886888d67) (w 0x33060f1823c997f 0x174a661c6050ccd 0x8343ff4cc58b4a 0x3326029858c998f)))) (q (q (q (w 0x332e10f822b0b15 0x174c2ea85b31551 0x2aa62228be08b67 0x7ac18a45b38b66) (w 0x333613f819097c3 0x333e16482c50cc9 0x932668c51d0bd1 0x6a4027c04f0416)) (q (w 0x174c5438bc699a7 0x13c4193866c99ab 0x336622384b499af 0x18d431c847f0bfd) (w 0x29fe53f85a28bff 0x109266dc3ef0b45 0x1e1c23d4cdd8776 0x1b2c521890099bf))) (q (q (w 0x1e943bd85809487 0x1d5c65c47a58a3a 0x338e03e8b3e99c3 0x2f42672ccbf1639) (w 0x241e33d8549120e 0x2fea673cafb14a5 0x11644f34ce985fe 0x33b604d825299d7)) (q (w 0x26f250cca1910dd 0x95c03381930472 0x33c6136836499df 0x22f607688bd0e75) (w 0x3112679c37b13e9 0x89c5eb4c4583fe 0x26c12a4cf5845a 0xb9646082e499ef))))) (q (q (q (q (w 0x1752460c67510dd 0x33e622185650502 0x7dc67dc27504a1 0x190c58987cc99fb) (w 0x83407087ca8f9b 0x6a412947cb892e 0x9943d04b1384f2 0x324e2d58c9299ff)) (q (w 0x233a4a9c19d12a5 0x1ed2680c19d06f6 0xd8413187c705e6 0x159c2ea4d0386c6) (w 0xf7e1ef858a9a0b 0x341e3f883411119 0x1d92684c04d0275 0x1b245c14d0b8cfe))) (q (q (w 0x2a1c5a846c9833a 0x343e34a8b3e9a1b 0x4ea63cc12718f1 0x341a09dc003000a) (w 0x2f9a683c36111da 0x43a5f3c409166a 0x98c40d4d1181a2 0x205640a88849037)) (q (w 0x1ec255cc3031571 0xe8456f47b1865a 0x19ec1328a2a95bf 0xa042b38b6a9a27) (w 0x34562f988748acf 0x33fa68bc059015d 0x6746054cff8cfa 0x271e4e388189817)))) (q (q (q (w 0x17a268cc1eb184d 0x2ca68dc29908b2 0x1bda68ec25700ce 0x7ac18d46f788a6) (w 0x34861e484e49a3f 0x300a691c1d91389 0x7ac4424d25833a 0x7ac4404d27906e)) (q (w 0x2d8c4194d299066 0x7842c784e296c7 0x5ae0b587ea89c7 0x3052695c3d91595) (w 0x127c6114d2d8b4a 0x2c2658485b4893f 0x6e2697c2c3055d 0x16444414d318056))) (q (q (w 0xf5452b8a989107 0x40c53243d586e2 0x2cc1d8803c9a67 0xfec34d43b1815a) (w 0x8be11784068d37 0x2e0a203c2d10f95 0x14445d647cb8a2a 0x22d633e88b49707)) (q (w 0x23b2289c5131a41 0x19e45e848ed8cfa 0x2f460c68ca8975b 0x30da61cc18f1871) (w 0x143c62f4c378192 0x146628c8b868a1f 0x1c4228ac5151a01 0x19f454f47118a22))))))) (q (q (q (q (q (q (w 0x14462888bde953f 0x28b2515c67b1455 0x9fc2d94a2d8cea 0xf5654683d48b67) (w 0x218a5c3c36f1795 0x2bb43064bcb975a 0xb9a5efc9570cce 0x16444364c5f8326)) (q (w 0x25944d28a4e9953 0x34062a385d6949f 0x2012690c0d91849 0x13143d74c47988e) (w 0x99c3e047af8f8e 0x1e6269ac1eb1a52 0x21cc43888751326 0x34e61bd885e9a6f))) (q (q (w 0x2269dc22d0b71 0x5ac40142a7854e 0x254611416b8f7a 0x34fe38183809a7b) (w 0x219a6a0c247084d 0x31f25e5c85f1796 0x88c1d84c7d8102 0x28f617e8a3c8763)) (q (w 0x30726a1c2650479 0x8ac4ca4c1d95e6 0x254128858b084e 0x213a4cac20107ba) (w 0x22c4ef4d458c4a 0x351e0418c2293bf 0x43a570c08315c1 0x31da6a4c0cd0302)))) (q (q (q (w 0xec0874c778402 0xdc057403b8226 0x2b4602b8ad09a97 0x33c2668c45919a1) (w 0x28c41b94cf185f6 0x1b9c1108c389a9b 0x10ec6a64d4f9a5a 0x6a41264d4d86e2)) (q (w 0x88469641a984f6 0x19846554d518dce 0xb0616182c09957 0x1a02161c46f0845) (w 0xf826a9c055009a 0x1474613441d883a 0x23e622188f89aab 0x10a26abc08f1885))) (q (q (w 0xba462f4d598886 0x1bde22e86f698bf 0x10a405783ab14a1 0xeae22180830d02) (w 0xa2a647c443191d 0x6c46424d5b83aa 0x35763478a34990b 0xa0a01cc0390771)) (q (w 0x101c6634d5f83fe 0x331e0ce8904880f 0x2412532c10514c9 0x5e43ed4d618522) (w 0x1d641f247db8f86 0x76410f8d5e9ac7 0x357e2e985870b9e 0x1dc26b2c1fd1649))))) (q (q (q (q (w 0xba43244d678c26 0x35ae20185849ad3 0x35b63e781750fc5 0x35be33986751115) (w 0x1bc63ea86f11005 0x29ca0b8c1710fa9 0x6c45d4a738036 0x5e43de48bb8a22)) (q (w 0x67436341798faa 0x100450d46c78036 0xb7a50dc3fb1996 0x21ba17ac2f50332) (w 0x338c4014ca99952 0xcb46354ce390ba 0x21b43f58c4d03d6 0x5b44014d718036))) (q (q (w 0x9f41294d738fd6 0x33407981109aeb 0x35e62d28a869aef 0x1a1256ac36d15a9) (w 0x9941af4d7b85f2 0x35fe50588049afb 0x1ed23d0c01b0f41 0x2c826c0c7bf033a)) (q (w 0x9ec6364b21836a 0x361665488749b07 0x2b2a0fec1fd0011 0xc9c5ce4d878a36) (w 0x20926c4c36104ae 0x21d26c5c879033a 0x6c3d348c19182 0x28ae00d8a2a8f4f)))) (q (q (q (w 0x24fa6c4cd8906c9 0x2f1c3bc493f8036 0x15942e74d8d8b4a 0x40608088489b1f) (w 0x5720acc01b02b1 0x6c255415d8036 0x56e00d815a8957 0x13820afc01b02bd)) (q (w 0x6c26f44e18036 0x137600d84dc89bf 0x12c2257c01b095d 0x6c25644b18036) (w 0x139600d84e4895b 0x105a20ac01b0829 0x6c20944178036 0x106600d84188827))) (q (q (w 0x229245fc01b117d 0x6c34c48a58036 0x23f600d88fc8d33 0x1bd2478c01b11e1) (w 0x6c49646f58036 0x232e00d88ca925b 0x22e24a7c01b129d 0x6c3d448b98036)) (q (w 0x27fe00d89fe8f53 0x2a2a3bac01b0ee9 0x6c46e4a8b8036 0x233e00d88ce91bb) (w 0x234255ac01b1569 0x6c3cc48d18036 0x31ae00d8c6a8f33 0x12a2627c01b189d)))))) (q (q (q (q (q (w 0x6c51644a98036 0x32de00d8cb6945b 0x23ca3d2c01b0f49 0x6c4a948f38036) (w 0x1b2600d86c892a7 0x344a4f5c01b13d5 0x6c67f4d138036 0x1b7e00d86de99ff)) (q (w 0x34da370c01b0dc1 0x6c4614d378036 0x293e00d8a4e9187 0x237a172c01b05c9) (w 0x6c4a548df8036 0x252e68788b88037 0x6a687ca1f140d 0x1c94257401b81be))) (q (q (w 0x83420387f881bf 0x101e39384b0841b 0xee201cc3970071 0x6ea1cbc0250032) (w 0x9426c8c2510046 0x214a656c24d195a 0x1ee2287c3c30a1e 0x1b40ae4c7198e2)) (q (w 0x7fc61f858c9b27 0x365e035815c9b2b 0x105a6ccc1f70461 0x70411e496d92da) (w 0x3676355815a9b37 0x16826cfc5b11679 0x15626d0c1eb1562 0x366c0d345598396)))) (q (q (q (w 0xbac194835e9b37 0x78c0f486890312 0x90411f81950336 0x4420cdc6f30d96) (w 0x2aa46a54da3931e 0x5426a5c50914fa 0x1aac33840a98152 0x1e5c54f415182be)) (q (w 0xcbc3388c730de6 0x20c68b4da58cee 0x369e64a835e9a2f 0x30426d4c9591961) (w 0xed401e4c11800e 0xed60f589fe807b 0x12f46d5c6210725 0x36be1a08c529b5b))) (q (q (w 0x2eea20ec3f90839 0x23a26d8c9a10262 0x6c467b4db38362 0x306667b8c189b6b) (w 0x29de2f48a7709c9 0x2a726dbc1ff1649 0x24fa4aac7cb12aa 0x11145374db988b2)) (q (w 0xa6445e4dbb888e 0x36f622c84e4917b 0x22126dfc2c50ccd 0x9ec4084dc18a3a) (w 0x1cb639684e49b87 0x168a6e2c615140d 0xfec1f04d0b9a16 0x7459983b887c3))))) (q (q (q (q (w 0x29c42584dc78376 0x1b6448e87250826 0x25b46c946d78dae 0x12c11746d980da) (w 0x30c24b6c4270162 0xcb43f54c3184fa 0x372611381909b27 0x207a6e5c67d10dd)) (q (w 0x21ac43688710da6 0x19926e6c8110da7 0x14ae4958bd90a56 0x8226e7c61712e5) (w 0x87c56883e51a82 0x374666781909a83 0x11bc304864903aa 0x374e10f85cd0b96))) (q (q (w 0xdb42d783fb1a1d 0x24ac6e58dd31a82 0x375631d86bc9a1f 0x35046e585af0b9e) (w 0x374c4954dd79256 0x343c6eb8dcb1bb3 0x137a6ebc9731b9e 0x1fac22c832d15f2)) (q (w 0x18244864af990e2 0x2546074ddb9256 0x3776103820b0006 0x17446efc5650a55) (w 0x1a8c4b284de9bc3 0x240c401820d02ba 0x11641298067013a 0x378e6e7884f10ba)))) (q (q (q (w 0x82451d8003181d 0x9246338de29477 0x262c1f2893b0d02 0x184c43886491476) (w 0x37746f085c70c32 0x373c21d84f11bb6 0x375c23786150c12 0x9264b98dcb1256)) (q (w 0x19b62d882210cd9 0x1dec4f78b7510d9 0x834033815d0d46 0xc1c34089031006) (w 0xf94324893b16e2 0x6442c785c70c32 0x28ec5598de11316 0x924435866d1bba))) (q (q (w 0x10ec23786090c2a 0x25cc6e7892b1b96 0x281a124cdd703c2 0x2b442d7856307ca) (w 0x372c4e085d30baa 0x373c4b98dd70492 0x287c50842499256 0x19b6600846f06e6)) (q (w 0x20b46af8dd91bc1 0x24e42c283bb18d6 0x1994278832710ba 0x78433686090f1a) (w 0x372c2d28dcf12e6 0x2f1a124c2491256 0x19240ea8ccf1b92 0x262e495840f0b9a)))))))))) (q (q (w 0x32b440881eb15f1 0x21b442e86190c26 0x28464958a7d09e2 0x22f643888bd103d) (w 0x373c4278a110cc5 0x18246f0882d0ba2 0x262c30a82491256 0x24ac21d83730c12)) (w 0x508c973087e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(13,3247018808625517027353),(28,315820256189040086022676158314906763001990),(29,455612715245090992391564951686),(30,977373488317800582),(39,8633913992795529773222),(48,321265438430319699119964784956359499186314),(63,23575750664013640577925126),(79,62871780463815627778539664),(80,927828394321764486),(84,544756790596415182150296567953),(96,534854176828936409132123234440),(107,205062408601640),(111,1932092624492609558),(128,9298276038911934242894),(132,932333094467477639),(157,119857371906183),(168,70370824732686),(171,8486322025257252348046),(172,157232310509590),(173,157232310509582),(174,1288047087694561294),(175,157232243326990),(176,96218677321870),(177,8892393606303452627088),(180,96218408665227),(181,86871888756769),(183,9335038907826820432014),(184,10200817695),(188,10201727009),(196,222104838832168),(205,1072094761824330511264897974286),(207,31131758528153741401669642),(210,10847144907794660253719),(211,6125540256393235927987932551790632),(212,1085468127255675049),(217,74962293209700666021634215),(219,139104060407989),(248,17531121683048928624328710),(249,32038452888361113923944458),(254,842269349062525062),(262,963870386419859479),(279,130302598029450),(292,8043753307467806802049),(303,1053944579131490446),(313,33851841631294956146851856),(323,131953275027600),(324,1058442130840871051),(335,34456525915544702910005266),(339,842273747645841542),(341,8633913987295756763182),(349,7627107077052457967525339046019156),(352,139102986346675),(353,1085484072322023622),(358,1139543212648267957),(370,576491541783379985),(374,1842038771873669164),(378,11437526317883373985814),(389,136351858475160),(390,79167991570447),(391,65977879126102),(435,287236849347309189185243791398),(437,222656742391880),(449,1085485721589465289),(453,1040449725315760270),(458,4746653365566915461945481910894726),(459,8560262142083443318919),(469,4888630231583292869182582126895238),(472,3570132469184064351383507946291334),(474,576519580135342127),(475,614088687900872197106937569428),(486,32039633624114613744893962),(490,76171255918323485374070989),(495,1062978719373934731),(496,995415378242396298),(497,8634067138824709456076),(515,1292580927314640918),(519,130307833077937),(521,1504246261309063238),(522,1504246261309063182),(523,1504246261309030414),(524,1504245711217672206),(526,981899631356141706),(538,113259362263121),(539,3099417838839076028432),(564,76473745663681217957617864),(566,130303873360014),(567,132505379938511),(573,921139219441970303187357696050),(578,16242155731),(588,1085481323139809415),(591,8671005666816961405067),(593,8633913992245169733770),(594,11142315338119445266446),(596,4722848401019082522671),(597,1540279456911474758),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(601,968358042658816138),(602,1085497268072218825),(603,172627285327901),(604,1139531663749259406),(605,15772434571),(622,1558296054712647754),(623,190221686366290),(624,190221686366282),(625,586835264922934209310628372494),(626,190221619183690),(628,9335169527061367193780),(639,3431499767861029175324),(647,6774904233079173723743311811403790),(648,1558304301117038671),(649,12765628834200420605963),(650,316947410622438421332469669935),(651,10551929453568162258958),(652,4722722293080878473238),(657,614092012926716688527107997874),(661,9187577556771357917313),(668,8892380109248801398926),(669,128106460790951),(672,133056142303399),(682,62476251402708055010567876863376916520),(684,36271648864101102483046444),(691,1085481323140030609),(719,14905473674646081077292),(724,1085496717980573866),(729,1121528812594897041),(730,9335151511563211866284),(731,623996742093032377856596467912),(732,9298240006267967209642),(757,2973999),(758,9335169527061367455956),(767,7627107077052457967525339045756980),(768,162181455118376),(774,1139545409590984885),(775,9150688575525389566132),(776,626472622208523650349258932401),(801,136349642858551),(822,75264524664632913168072911),(823,1761382),(824,3539072),(831,213856219643910),(832,8486466158039661658246),(833,216055242899462),(834,213308745809960),(835,213310893555784),(836,222652312666118),(837,224851335921670),(838,224853617901608),(839,1103514963975757970),(840,139104597278781),(841,1139543212648366256),(842,3514655),(843,3547451),(844,316950432973831408656149200956),(845,15705284811),(846,3514641),(847,3416349),(848,1053944578527313966),(852,2810177),(853,3547423),(854,216057524879400),(855,33853944816841031007174696),(856,220455571390504),(857,61479310120983581885907971940762877992),(858,3186983),(859,8053899350),(860,3186987),(861,3219829),(862,1139544862318362829),(864,9298275992726473170974),(867,4722830383870988599310),(868,255041945181199821217651351566),(869,3547439),(870,851282596570955932),(871,102815008637062),(872,3187027),(873,4908922549542039583741427319242799),(874,1666466560019808306),(875,770065203435651097029996232726),(876,24181431293125797785813009),(877,3547447),(878,1612416766616289350),(879,576523978249035831),(880,4722911480553876947000),(881,921139219441970303187357958226),(883,1139543212648317098),(884,1441220604195176496),(888,86871620321313),(889,3547457),(890,4722911466257004249113),(891,34759827421229969580310534),(892,3283907800872843280408),(893,218258695880776),(894,61147003124512628533347499552801423432),(895,224306009833544),(898,131953073455153),(901,12359895052267089952816),(903,3039567),(904,4722776353871411855374),(905,3514703),(906,27506272503542194532073478),(908,131951059410991),(910,16643465271),(912,3449175),(914,3514711),(915,2810143),(917,13356005721448725102666),(918,157786026164298),(921,3514715),(925,1288077325875019807),(926,11437373169657520209951),(927,3252597),(928,3285347),(931,14020088508102268911676),(933,3449191),(934,13577366650333239574576),(940,13960339595),(941,121510599155912),(943,936862535503962271),(950,3394610777812726177814),(952,8929070911221921120426),(953,1761334),(954,70370891915286),(955,1080963428250878096),(956,9150670557827942711496),(957,3416427),(959,111227595520068409375907920),(960,4722762847470307696671),(962,205060126621702),(964,1824024375511933004),(966,1139544862318485724),(967,4722636731286102032416),(968,995414828620832910),(969,114363102478407),(970,4722776355521014874143),(972,563016481593065532),(973,109412615340170),(974,96217938935951),(975,986391134543929514),(976,70372771102752),(977,833263249520951440),(978,4722884455657577725994),(979,3440768),(980,3473536),(981,38689869442725882091987023),(982,100949254004974105169363023),(983,9150269686874108518416),(984,702640710801121296),(997,12322888959833724805134),(998,136351656902713),(1000,8633913996085943459883),(1005,1080947483117223969),(1006,3481963),(1017,8929206002164486258781),(1019,138548934582331),(1033,1914089222441615402),(1034,9150639005139001606187),(1037,32342123247850964247633937),(1050,40213812287271249763470245097743179790),(1089,73148645725928042867335277),(1098,932356186829086879),(1099,14832836817),(1100,113813011112078),(1101,2842959),(1102,3383583),(1103,2629919),(1104,17833685210871661313736710),(1105,136354877808745),(1106,68722698223645),(1107,1058459725644046478),(1108,932357836364963985),(1109,3449209),(1110,3088705),(1111,1414189110893436975),(1112,119311441690777),(1113,139104060407869),(1114,1657386792259280913),(1115,13872496542763753201752),(1116,3506304),(1117,576519582350270543),(1118,73146727093373502279122975),(1119,576478346570022926),(1120,16913399937),(1121,576527279736946744),(1122,139104060383445),(1123,3383611),(1124,3099395317540793450536),(1125,576527280542253112),(1126,3481959),(1127,4722884455657577693222),(1128,544999334170386520),(1129,15200693644017212915768),(1130,1103511116020621519),(1131,119311240405195),(1132,977397681265098894),(1133,102262299353139),(1134,563012083009781840),(1135,4722911480553876881456),(1136,116562259992721),(1137,1058466322915647686),(1138,891425031574052344718489616454),(1139,37480722275684918531293224),(1140,1058448728514674830),(1141,11142297321521979711530),(1142,1441214006924009504),(1143,1288077324331507737),(1144,576491542320398358),(1145,576487143736950822),(1146,113813010046991),(1147,1080949679992578107),(1148,1085481319381712967),(1149,623996742093032377856596476104),(1150,563016481593032760),(1151,1414193508939948087),(1152,11142315338119512449038),(1153,10604380193),(1154,1396182408629731366),(1155,931042135182645058132356423741),(1156,14020088512500382261301),(1157,120409073729670),(1158,139104596893867),(1159,2629947),(1160,1139543212648366288),(1161,7490080713748104462364),(1162,931027632500442595834974175257),(1163,191870416814152),(1164,1139543212648317130),(1165,55314591967526261657600136),(1166,3481935),(1167,3449143),(1168,4612208486565724749856),(1169,14698127494),(1170,3383643),(1171,2842939),(1172,3416379),(1173,2064513),(1174,38690238436154151035953181),(1175,87421711696006),(1176,10671595654),(1177,3481903),(1178,3449203),(1179,716152614698401870),(1180,2040035),(1181,932356185352691847),(1182,113810124955694),(1183,70374918938706),(1184,3984978645767349035055),(1185,14698143878),(1186,1445686270402805782),(1187,4722848418613416312911),(1188,4464634531777024884761),(1189,576510782230224910),(1190,3088727),(1191,4612231017761558331496),(1192,963870386419851398),(1193,4722830383871055749134),(1194,284757342233196325944519417870),(1195,139103053766856),(1196,3416445),(1197,16644489273),(1198,932341891634380959),(1199,12550660230),(1200,1062978718233223343),(1201,3383631),(1202,3416411),(1203,515045625596326953935000232018),(1204,1418692713071067178),(1205,1896072624640409638),(1206,586846450401634976841080094856),(1207,16913465473),(1208,16644964481),(1209,2031745),(1210,1859799),(1211,1040432130981970062),(1212,8486484121853924925523),(1213,8929260079443331440723),(1214,1035930179346415677),(1215,13208413754460270542886),(1216,70729023428980979902242951),(1217,8633787858466026315806),(1218,8929278100442668883998),(1219,128650578813027),(1220,139104060145781),(1221,5050924178894851882037352089395329),(1222,9150670557827942449320),(1223,132505715417264),(1224,3481969),(1225,138553096110173),(1226,9298240006266692165771),(1227,131955691233424),(1228,93469629595694),(1229,3383659),(1230,309521584070648513799190675530),(1231,1499256),(1232,1859767),(1233,1040445877024571527),(1234,3416435),(1235,70730204160225930347012234),(1236,8634058125027579117706),(1237,983094),(1238,27506161805062804009533446),(1239,13392912726992700145724),(1240,139104597278893),(1241,16643932217),(1242,139100906021032),(1243,65289669010057027776749704),(1244,1058448727910498350),(1245,1441220603993653277),(1246,96768164479022),(1247,113257751429198),(1248,1121528813870252208),(1249,2039894),(1250,98967926169768),(1251,1117005969499996217),(1252,34760454700612563551961138),(1253,120407194681478),(1254,986402128519094410),(1255,134702725243050),(1256,1139531116342493384),(1257,32039412254177976394047494),(1258,1139539913509396685),(1259,1918659564040838266886),(1260,32340684347767820887670790),(1261,1117021357562339383),(1262,1139539913509298381),(1263,788217356233130129),(1264,828762947891413043),(1265,100615985488010),(1266,936862533691826311),(1267,13651153631026661179442),(1268,765690008891220007),(1269,70372771192874),(1270,1053944579265749130),(1271,2039922),(1272,136896379150435),(1273,172631714652210),(1274,13208332681418425950255),(1275,1360112928539418638),(1276,1058448728581857422),(1277,932333094467453063),(1278,14020102025498824900667),(1279,70372704010282),(1280,1058448728581586990),(1281,114363102478471),(1282,1950088878576943126),(1283,8486466158589753508040),(1284,11806492700365767835677),(1285,13208413754460270772294),(1286,936862535235461255),(1287,1139547611231781084),(1288,4888645092908799472425416401223809),(1289,13208332681418425622535),(1290,73752592536779443454320793),(1291,8707921672962785788108),(1292,129754184155241),(1293,1085496717645291693),(1294,851278747542053002),(1295,1121528814205984976),(1296,1288072926284996625),(1297,11806425144171730042905),(1298,1288079523354763286),(1299,36573880323514957748928556),(1300,128654538801323),(1301,66524144861216),(1302,563012083009585200),(1303,8486488679886492393677),(1304,76473708761179823231574216),(1305,8634058125577939419334),(1306,9335151511563212128460),(1307,224858516987944),(1308,896304297448423559),(1309,70730646913613844503167147),(1310,36574175471422334178689049),(1311,186368428949510),(1312,119859250954375),(1313,1072104436920664117441204715567),(1314,264944558653512676857186967592),(1315,1508769654561849426),(1316,299608391316660265001536274438),(1317,2941275),(1318,284758551638698843234070356047),(1319,8458081755156015649691427482067026),(1320,69521130771167260804972683),(1321,4746653365566915466453483746058440),(1322,579425459663930110651060027592),(1323,9298240006267967611082),(1324,76171182131347190535807180),(1325,96768768688274),(1326,9150620988537844391975),(1327,198463056855046),(1328,76473450479738995181469900),(1329,284758853980834210783664201807),(1330,968361891486376071),(1331,932345738918355079),(1332,87971601694743),(1333,37783101318056363772248104),(1334,76473745650166570851860680),(1335,9335174027361318961352),(1336,120960976576587),(1337,68723436552224),(1338,12765709898993713274909),(1339,4243192539749961777202),(1340,128457260727661745998151750),(1341,1062978719844114637),(1342,139103053611165),(1343,37480832969660159670714408),(1344,563013179299782698),(1345,8707921672962785788105),(1346,132506990485703),(1347,132506990485680),(1348,76473450488742895968469198),(1349,1504253408134668358),(1350,1085496717980950733),(1351,62871706699349633019265160),(1352,1630361895557636173),(1353,198465338834984),(1354,132506990739537),(1355,1139543212648243401),(1356,8929215044004330766538),(1357,1845914700889494800027447644577810),(1358,103367400792108542938767439),(1359,940931148534689195368192213052),(1360,13577366650333038239821),(1361,599233709292125307270466224332),(1362,12618090908207934595091),(1363,1085496717980852429),(1364,132505379938449),(1365,136903762043084),(1366,136903761952921),(1367,11806492736649853075488),(1368,1441220604195110944),(1369,1139547609687875765),(1370,576524531696156754),(1371,1139540462862180509),(1372,65288746528717261354746001),(1373,8892393620597372199057),(1374,130306826453197),(1375,53199119357155448965939336),(1376,1139544862318100653),(1377,76473745663681218024734920),(1378,623994928667413969166757707983),(1379,8486479672687237652682),(1380,8929215044004330725581),(1381,8670987639222433071242),(1382,13208386729564038815814),(1383,569517707961641409315949715604),(1385,9335169526511544508630),(1386,121510666248348),(1387,224857711607857),(1388,13208413748962376736809),(1389,93696068076206599713513494),(1390,13577348635934797389871),(1391,297140974715045566830726447156),(1392,1058460275534078091),(1393,1058460275534569670),(1394,1139543212648243404),(1395,136354006221005),(1396,1666430276136091730),(1397,13355924648406880313355),(1398,9335169527061703000269),(1399,130306356682952),(1400,6789226075724599910535),(1401,12618090910408166268950),(1402,12618090910408166268998),(1403,27808651550416138681237526),(1405,9335137988668561154249),(1406,1139544312226742453),(1407,9335151512112900833489),(1408,2974031),(1409,8892375600151817486536),(1410,76473745654662473696542925),(1411,70730278001255868154872008),(1412,9335151511563211866289),(1413,824246703410585742),(1414,1630397080600928354),(1415,113648177448561211406712936),(1416,32038674276311596202786826),(1417,824254950418817166),(1418,11476811910),(1419,1441220608355901472),(1420,213308745850927),(1421,562982392235900960),(1422,222104838873135),(1423,1058459725644292241),(1424,1040428282691068039),(1425,932356186829086859),(1426,8486322025257252274310),(1427,896312544523829383),(1428,124807925784691),(1429,120960977551507),(1430,936862535235526815),(1431,8670987648019868237962),(1432,1085486820698218641),(1433,109413622153383),(1434,8117414157133615882380),(1435,1049465169229701254),(1436,1040428282691272873),(1437,103366643761299),(1438,1085497266528559277),(1439,1288079523354763278),(1440,968388282986668167),(1441,1085481323207401670),(1442,35063091988392191936053318),(1443,15089918566044998656040),(1444,181972664418344),(1445,83022926962826),(1446,9150670557827942441133),(1447,13356577678601401155658),(1448,941365585442832528),(1449,70730646787499311108309126),(1450,114852675792886373519163437),(1451,6125438744705404038538038238920710),(1452,65288783381671362860073107),(1453,114912857038895),(1454,61484056675248051194533220460253298726),(1455,13873068499916429254744),(1456,9335151499467107565724),(1457,8855274904080005603375),(1458,129204025663563),(1459,164380478373928),(1460,1878064824006098994),(1461,1085495067438088337),(1462,11437499272096421175334),(1463,126447528566823),(1464,596756620066319953411897024646),(1465,11585118260682304167978),(1467,9298140864396686942298),(1468,1049465171377447046),(1469,1035947225669755014),(1470,13651113095330943262770),(1471,1121528814205796553),(1472,129207784546474),(1473,12322906976431257542726),(1474,111225898279992691517685777),(1475,117112015798416),(1476,126456051392551),(1477,12617969311018801094687),(1478,10470006845),(1479,16912711741),(1480,7674638245172531699743),(1481,13577380161132188991535),(1482,68723436568618),(1483,164378196393990),(1484,788217906391597191),(1485,788217906391621767),(1486,846779546095444138),(1487,102816753819818),(1488,101716571013289),(1489,87421443252359),(1490,76473487157030168680571050),(1491,6862977020473640075402),(1492,9335169526511208620205),(1493,1139539913509036205),(1494,13577348635934797389872),(1495,128655344107691),(1496,1139547611231781052),(1497,8486321992267675230262),(1498,6715263404610951700495),(1499,27506272503543844001349638),(1500,1139513522210095274),(1501,71032730812578761746538634),(1502,752189109372567687),(1503,1058470170803527855),(1504,792729753027223687),(1505,788223404620783751),(1506,132503232192687),(1507,1139540462124204220),(1508,1085496717980590253),(1509,911198831170329092483483123760),(1510,1085497268139139241),(1511,1053944579802652841),(1512,57128423450335020332531856),(1513,121510599188622),(1514,132503232192657),(1515,1121528814205984944),(1516,1139547610761617589),(1517,1139544862318485692),(1518,1139547610761887925),(1519,626472622208528145703354466485),(1520,11585037196439035723823),(1521,1139544860908757149),(1522,13355929156955920621615),(1523,321263112565330333312722423503567937839244),(1524,1058466322915647630),(1525,9335151509361906786461),(1526,7305734908138730094727),(1527,117657945710681),(1528,136349643120727),(1529,136353804386393),(1530,128104850071694),(1531,8634058125027780444298),(1532,7969822190145161461783),(1533,65288783476248604570755208),(1534,75263159357832243644145800),(1535,1558296054712582175),(1536,1121528814205788361),(1537,13208386729564038815782),(1538,8744810635517526139046),(1539,130305752514731),(1540,1049465170437791912),(1541,108202698242195238399959087),(1542,224308023345251),(1544,11812593803),(1545,9298276032309361516649),(1546,8707921672960638042284),(1547,1085481323139948679),(1548,7637740269920173834383),(1549,120408268595343),(1550,56829527456619355599091873626943315990),(1551,9150639029324163661929),(1552,6789226075725204021383),(1553,8671005660219421343883),(1554,12618662937388286410774),(1555,13355924648408021327914),(1556,8892389113699277291697),(1557,1058449279075877039),(1558,981871590655582346),(1559,1058442681200779430),(1560,72845455409657410814574728),(1561,8707921672962181816463),(1562,72846488553454369823391887),(1563,8486331036854822174867),(1564,9335169527061702738093),(1565,842273747646120104),(1566,7859263338288086687922),(1567,65893947393870761792094364),(1568,13872496542763753201720),(1569,1085463728873414798),(1570,8670811983992216232071),(1571,8486430102296889712670),(1572,11437499272096421175318),(1573,842274846889312426),(1574,119860592730187),(1575,28455182449),(1576,11437373169657520111647),(1577,11806492730052850343968),(1578,11437247068317056942099),(1579,118207768879242),(1580,16443154561),(1581,113252852031503),(1582,15828396406213748391958),(1583,824256598410469415),(1584,747786514375139103323181146126),(1585,594274089419844137426158207116),(1586,1035914785915191329),(1588,1085463728873529489),(1589,3394610777814605455402),(1590,792729753027199111),(1591,1711436585126035516),(1592,7895918111459421577231),(1593,3383424),(1594,747805852612901954708832616486),(1595,1058470171944280203),(1596,12550643846),(1597,63145794043468081231188187460934246448),(1598,1058442681200550027),(1599,1914089222441812010),(1600,1058466873409659027),(1601,36573105438660073663946796),(1602,70729798237272470224715911),(1603,824255500577259655),(1604,932345739992227975),(1605,1058466322915647623),(1606,986402681496125579),(1607,1085487920612253835),(1608,94016633266226),(1609,1139539912234213546),(1610,2629760),(1611,70372771168288),(1612,68723436617760),(1613,70372771192882),(1614,96768768688167),(1615,792729753094307879),(1616,1396207701826396210),(1617,1751930493697449994),(1618,792729752825872427),(1619,529893348768813499840763961478),(1620,131957099831405),(1621,9335137990317962666160),(1622,8597218666330316988586),(1623,96768767647783),(1624,3408000),(1625,70372502667296),(1626,97315369451552),(1627,563012079788089376),(1628,891425031574052344718489354278),(1629,2176963526717933445159),(1630,9335174032310597722319),(1631,1823983689688825871),(1632,11142099159290017587238),(1633,1139544311153205436),(1634,1139543212648169648),(1635,11437526317883374059567),(1636,129207784521867),(1637,129206173704365),(1638,1085466478122434705),(1639,139104060121269),(1640,111829881547431942942285874),(1641,70729023460506727251017897),(1642,1139543212715114672),(1643,1139544861981777981),(1644,1085497268072161425),(1645,13429788193594314154028),(1646,936862535235256395),(1647,1010270902270517682980094640178),(1648,1010267275345448851108805279782),(1649,10552519481747350872096),(1650,1918682085888138297359),(1651,344405803064016111182632503848714100113611),(1652,65288746582760457151651976),(1653,111830250545370408986271794),(1654,932341891634348167),(1655,3288653839),(1656,11806492734449621663761),(1657,108202661326189092844003375),(1658,1121528813870096557),(1659,932341341542989959),(1660,1121528812259319953),(1661,788225053955334286),(1662,842269349196734606),(1663,62126433886240),(1664,1085497266528452713),(1665,792356585258722914493660520480),(1666,1085481872895901865),(1667,792357796324418884868403224608),(1668,981871590655541391),(1669,307042983687456023622700843014),(1670,72846488436349784127045776),(1671,41376967999888152826274601177577775233),(1672,55617266144289887205113992),(1673,544997681010171936),(1674,138546586230899),(1675,62871780292669494613074056),(1676,109411734719758510718410799),(1677,111829881506892948957519927),(1678,7674566190327541407759),(1679,1414189110826254383),(1680,12618662937388286926936),(1681,128105185681579),(1682,108203104088588605979025455),(1683,9150639005135377129515),(1684,8855491099955487432747),(1685,71032730817082911062605962),(1686,76473450479738993033724076),(1687,1103514962096447634),(1688,1035937327380496551),(1689,824246703410520199),(1690,594281947880267333963476230187),(1691,9298276038912739868732),(1692,8486484108109022879815),(1693,76171182140359338062487722),(1694,8671005660219421614219),(1695,15052930516600733884422),(1696,70730204164734479723012267),(1697,1360149213027319846),(1698,1499222),(1699,8671005660219421368459),(1700,55616380669045303061651592),(1701,5132046383621863369512268780912780),(1702,76473708761179823164465352),(1703,626472622208528154501192302766),(1704,76473450479738993235148974),(1705,1035945575932059782),(1706,109412029908202684592807978),(1707,1085481321395208337),(1708,1085481322938507406),(1709,1080965627274166416),(1710,5132048865247069985325532231336082),(1711,72846488553454369890590864),(1712,11437526324480443850790),(1713,8634058125577939419339),(1714,69520134529876093897367686),(1715,9187325328253854843050),(1716,1121530463204868153),(1717,1058470171273437386),(1718,837755302798901281),(1719,136355549028477),(1720,579421832443488136436658954287),(1721,10604478497),(1722,1085463728604979342),(1723,65289927079803932852248712),(1724,1139543212648112304),(1725,1747463179698798632),(1726,11806492730052850417711),(1727,886434587192676242981432901662),(1728,8486322008206566809616),(1729,1085463728806281351),(1730,138554573144173),(1731,8670879544034477555811),(1732,96720965439677303217389600),(1733,8855473083357954695207),(1734,76473708761182573486997692),(1735,1121528814205796521),(1736,69519950035413760916914343),(1737,10469482555),(1738,581900130816564151434351984796),(1739,10551749296938616537105),(1740,71333560175304735186067596),(1741,6125540257300004097690147737665578),(1742,238046415151118),(1743,1139543210836074669),(1744,60486364449180741083376461566812971040),(1745,596747853951963501626255376520),(1746,4612231016110881308731),(1747,70372771168304),(1748,3121280),(1749,968387183005720710),(1750,65289927305010855409795206),(1751,96718788498665282604367901),(1752,71032435610619941236367519),(1753,8670811988390866698375),(1754,932345739925078151),(1755,71032878246906568029356166),(1756,576523980396781655),(1757,76473745654671269923790993),(1758,1558308699096408138),(1759,1139544860908789941),(1760,9150638968851158327395),(1761,132503030800430),(1762,9187442433390716469448),(1763,574473699432974587808892387495),(1765,1966209),(1766,4908922549542039826940208800555064),(1767,1761409),(1768,1139540460513362088),(1769,626472924402976965725456310443),(1770,9335174030111037685965),(1774,70730646913613845308473515),(1775,75264635367615904592912513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd740ce80e11289 0x5e45ad89ab0faa 0x6445d083071022 0x171c32482e9058a) (w 0x18a41938a110b62 0x18246e7884f0492 0x10ec1b9861510d6 0x25164958973087e)) (q (w 0x20b4508cb9f0ee1 0x18a430c86130da6 0x171c5e34ad185d2 0x36441264af98c92) (w 0x2b444088ba116eb 0x2be4607c5bb0c32 0x1824124898b128a 0x10fc21d83730c2a))) (q (q (w 0x1b9a4a2c92b12e6 0x25cc49589451272 0x7542ea49458492 0x158c52a498b8aca) (w 0x174c4e085d50b5e 0xb140c84c67998a 0x19926c8c92b1b3e 0x191e63385c90c8e)) (q (w 0x27448188bd1005 0x2ccc1928255105a 0x6445198619057e 0x184c2d885af0506) (w 0x364432389110b9e 0x373c6338249109e 0x25144c582e91256 0x147443842bf92e6)))) (q (q (q (w 0x7ac435857d0c8f 0x207a6e4c82d10da 0x1d8c365823d033a 0x9ec40881eb1b92) (w 0x20b40c8886d10d6 0x1854305865d0ee2 0x16942e486490c32 0x184c12b858f0b62)) (q (w 0x367c0c84dd79256 0x37664958669036e 0x294437383e507f6 0x173c50385250aca) (w 0x184c6eb8c01143e 0x24ac4a28c67057e 0x372c12489731b9e 0xadc5a387868493))) (q (q (w 0x178c37185e90afa 0x1dec4d288710a3a 0x83440881590d46 0x4d43cf89031006) (w 0xafe495864b0642 0xba44168bcf1b99 0x274422782be928b 0x35424a42bf9256)) (q (w 0x4ac15f813709da 0x6440de8307128a 0x171c2e58649058a 0x16ec30986190c52) (w 0x11d46e7861510d6 0x29bc2c789b10cce 0x1e34436837106de 0x9246e589730c12))))) (q (q (q (q (w 0x262c32440d59256 0x83425842bf8aca 0x200c106815c943f 0x13b424a4b479206) (w 0xafc0c884ed8596 0x199c4d880d5140e 0x373c30a836f0c12 0x24ac1248dcb12e6)) (q (w 0x3164182864881ab 0x375c17488bc979f 0x20b44f689031006 0x12624f6c137025e) (w 0x27b40048dcd872e 0xdcc60085630baa 0x11bc1e883db07b2 0x184c30c80d51532))) (q (q (w 0x9246e5884f12e6 0x22f441640d59b9e 0x1d7c09b89031006 0xba4309884f0c32) (w 0xa0c3ac80090c92 0x196c15f8dcf0baa 0x158c6e68c010b62 0x3544ab843f12e6)) (q (w 0x13ac6e5892b0492 0x364206ac24901aa 0x20d2124c9731316 0x2d1c04e8811026a) (w 0x14742bd87630d56 0x184c30a887110d6 0x25cc43684d50c32 0x263c12b8dcf0776)))) (q (q (q (w 0x19c1d985cf0b1e 0x238c1b78dcb11b2 0x2bec06a83a7075a 0xdbc1d38dcb0586) (w 0x2d1a1d9c0d51256 0x373c2148067139a 0x3541e88aad07b6 0x22f652d8810906b)) (q (w 0x4d44168ddd1282 0xf6443683bb025e 0x200c106815891c7 0x20d42e588e31206) (w 0x16c42c78dcf0c32 0x2ab43338327118a 0x123449589570c2a 0x3541d983d106e6))) (q (q (w 0x238e0ad8802906b 0x27c42bd498b9206 0x21ac41a86a30ef6 0xf641dd861510da) (w 0xf441b988c50b1e 0x25cc49580d50766 0x82c4a08998906b 0x27364368135105a)) (q (w 0x240c401801b0fa9 0x18545bd802b139a 0x10844b98aad109e 0x16c4193883506ea) (w 0x123446286670b1e 0x12fc6e7895706e6 0xeec49583b301aa 0x372c1ec83db07a2)))))) (q (q (q (q (q (w 0x120c23484708037 0x373c4ab89d11656 0x6c49583b301aa 0x25ca00dc9731b96) (w 0x11c66e783b31b8a 0xd723c2c0150f09 0x38417884ad0d52 0x5e45ad89ab0faa)) (q (w 0x21c422c80d5097e 0x6c42e8dcf109e 0x1c9c256435d864e 0x2dc4033820d168e) (w 0xd74408893b0d02 0x186433388c50b96 0x2ab444b8629097e 0x1854237848d0876))) (q (q (w 0x213c438845908e2 0x373c06a897310ba 0x25cc309801b1256 0x2b946e5435d9b96) (w 0xd7406a892b07a6 0x294458283e487a7 0x1b8c06d878488e3 0x1c8449a8af315ea)) (q (w 0x163c46240db88b2 0x147406d875d0af6 0x1f54020861310e2 0x10ec23a84d307ca) (w 0x12fc495864b11ae 0x372c4b9867b0776 0x6c42e8dcf109e 0x21b406a835d10d6)))) (q (q (q (w 0x1d6c1e9847107a6 0x373c49589731b96 0xd7400d83b301aa 0x35630a89728037) (w 0x30c4408401b8036 0x13bc11783bb1282 0x93a06dc58f191e 0xf400e808f04fa)) (q (w 0x163c4a080db1022 0x1864046820c807b 0x12ac256837511b2 0x36e25f844f0906) (w 0x1c8406d803d19cd 0x37741dd857b0eba 0x2ab4555884f158e 0x2acc41685af0b1e))) (q (q (w 0x21c428e834d064e 0x21ac2d2886d0c26 0x64462c86670c2a 0x33e44958dd90b62) (w 0xf64b9801b1b96 0x2244b6801f0851 0x1254528846b0012 0x185c1b98a0718ce)) (q (w 0xf432485630b92 0x9241a682cb0c2a 0x16bc0c88c590cce 0x372c67c8dd90b62) (w 0xf6495801b12e6 0x36e00d84431b95 0x19244088a3b15a1 0x2444330865b04fa))))) (q (q (q (q (w 0x30042d986150baa 0x24ac4ab85030ac6 0x16ec4b980db0036 0x2b4432442499b96) (w 0x169433085c91a1e 0x185413e88110b76 0x319c13f819118b2 0x33e449580db0492)) (q (w 0x93e4b98dcb0036 0x14941f282050dcd 0x281c3098a5107f6 0x18541278c0117b2) (w 0x319c13f827d0322 0x36c01e892b0492 0x25cc00d8dcb19f2 0xb0a00dc9730c2e))) (q (q (w 0xdcc1d38afb09d6 0x6c245892b0b5e 0xf66e580db007a 0x6c01e86410b9d) (w 0x6e06d89731b96 0x29e4391403d907e 0xdec5318a9d0b1e 0x10cc3de40db8a3a)) (q (w 0x144427284790df6 0x168c408876704fa 0x2e0c61381e703d6 0x1d2438987330ef6) (w 0x24ac325852f0e9e 0xf41e18dcb0b76 0xa7453b42058a3a 0x79c685424988be)))) (q (q (q (w 0x335c288424f83de 0x1a5c39982c38632 0x93c61387630ec2 0xdf41e1864b0492) (w 0x372c2dd892b040a 0xb0a102c51d007a 0x115427242c383de 0xb0c124868b0dfe)) (q (w 0x14c4297801706ee 0x1d8434b874b0e66 0x8142bd87630eba 0x174c2e785470c8a) (w 0x213c55583e90b5e 0x12fc495851d01b6 0xf41e189731b96 0x36e4b9885d13de))) (q (q (w 0x8164ab8b05160d 0x1d2c4808cf31769 0x37243b1875d0d96 0x372c140827b1022) (w 0x21c428e8311007a 0x92612b886d10d6 0x1d4007845d14bd 0x240411e84ab11ca)) (q (w 0x1d7436587210e96 0x18a40f58dc90ec6 0xc446e585bb12e6 0xdec43688710a3a) (w 0x592161c03d10d6 0xc6606c820d1836 0x70c3a981e70d59 0x14bc29a88e50afa))))))) (q (q (q (q (q (q (w 0x12bc39188cd0fba 0xacc59881870632 0x18a430c82490322 0x21c428e8dcb0b76) (w 0x21ac1bd84d510da 0x6c5518507007a 0x2044495836f06da 0x25cc266884f0586)) (q (w 0x16c425f839904ae 0x8144c78b7f0b1e 0x24ac43680db0c26 0x21ac6e589730036) (w 0x36c320891081b7 0x36e6e589731256 0x24446c786450a55 0x372c4b9892b0b4a))) (q (q (w 0x173c3228dde8493 0x27ba161cdcb12e6 0x25cc25f885d14c6 0x1ab21aec84f007a) (w 0x15f40e1875303ca 0x1f74297853511ca 0x4d410641c3919a 0x20440e18723095e)) (q (w 0xc94146847a8387 0x15f43a981e10d76 0x23343ee89a511ca 0xc6425787230e3e) (w 0xacc0e18b31030e 0x16ec31484bf0c96 0xf4427837b1b96 0x24ac09586190732)))) (q (q (q (w 0x25cc30988710a3a 0x4e4104418790da 0x6443b8827b0387 0x184c5518661030e) (w 0x16c42c7801b0c32 0x372c2d78aab155a 0x61e1b789731256 0x826301865b1545)) (q (w 0xd741028187131d 0xb0c2c785af1556 0x36c416824910da 0x25cc00d892b10d6) (w 0x36e4b986151b96 0xd9a0c3c61312e5 0x1ef2102c19d0532 0x198a124c03d00de))) (q (q (w 0x24ac44b85cb0c7a 0xb0e06d89731b96 0x21ac438895510b9 0x24ac5eb8a0f1b76) (w 0x10b401e8dcb12e6 0xd9e30a886a8633 0x1114572886d06ba 0x213c18c858f1256)) (q (w 0xb0c4b98aa90992 0x36c6e584bf112e 0x11142418ae507c6 0x372c00d892b1552) (w 0x20b218cc0db112e 0x1a5c4c58135115e 0x14742f1877d0d56 0x21b422783270be2))))) (q (q (q (q (w 0x2a342778bc70cc6 0x21c4225840316a2 0x372c00d8b871586 0x16021aec9731256) (w 0xf0c0f584151602 0x20b46a8886d0a3a 0x8cc01e8dcb1256 0x29fc1488772874f)) (q (w 0x16042bd85e503ca 0x1054386877b134a 0x1a4c436851d0786 0x6442f88645037a) (w 0xe9c1a283490cc6 0x21744aa884f0cd2 0x2f5c435852506ba 0x2b0c1f4840310e2))) (q (q (w 0xb0c18c8b870896 0x12fc00d892b0c96 0xf46e585bb12e6 0x36c1d68897085a) (w 0x163c53183668587 0x1324427803d097e 0x2b941f1885d10da 0x21c400d8897088a)) (q (w 0x36c55484830c26 0x231449589731b96 0x372c49580db1552 0xb0e16182490633) (w 0x9dc13d8bdd0321 0xd766e589731256 0xd742e886450d79 0x204418c844b0806)))) (q (q (q (w 0x36c44b83ad0586 0x6c49589731b96 0x17bc4d0852281b7 0x1eb428e8a468587) (w 0x226c26e431988b2 0xd761bd84590826 0x213a1b3c0ed0db1 0xeb622c83a79b9e)) (q (w 0xeb61d689ef12e5 0x367c11385b31a19 0x6dc334860906a2 0x2a2400d892b0cc6) (w 0x6c27781350242 0x92436443b39256 0x3164667864887a7 0x21aa1f4c0db1256))) (q (q (w 0x185c30a884f07a6 0x95c6e5827b1022 0x21ac28e820487a7 0x21c4436861503d6) (w 0x1c3c20a42059022 0x162c28d83bb0bca 0x9242f882050dce 0x89c10f88110cca)) (q (w 0xa641e9819104ee 0x207c216844704ae 0x20b430c8b7f150e 0x158c1f4861310e2) (w 0x24ac42e83b312ae 0x372c22783ad12e6 0x9261d6885d026a 0x9520abc1571021)))))) (q (q (q (q (q (w 0x20443ce85cb1b8e 0x251410586d3181e 0x4bc09a8133105a 0x1854324861905d2) (w 0x16c42d286610cb6 0x255c2b186130492 0x25cc314885d0766 0x36c495844f075a)) (q (w 0x128a124cdcb0b76 0x20442e58dc70f3a 0x2b446078619128a 0x196c10586150c92) (w 0x18a42dd85b10cc2 0x25cc06d85630c26 0x17c410243ad9256 0x64411382770cca))) (q (q (w 0x10b4223825707a6 0x18645bf8a87103e 0x158c30983ad07d2 0x25cc6e583b312ae) (w 0x20b4099812f1256 0x24e42c243ad826a 0x372c1d685a507a7 0xeca1d6c92b12e6)) (q (w 0x20421d9c97309d6 0xecc6e54403978a 0x1b3432443ad875a 0x255c30481350cce) (w 0x4844b980db06e6 0x121455143b39256 0x184c2d2801b0c2e 0x16bc1d9836f12e6)))) (q (q (q (w 0x27221d9c92b0b62 0x213c416837b0532 0x21c4559851d103e 0x644435861908ca) (w 0x15741b9895708d2 0xecc2a385630aca 0x16c42d785a510da 0x24ac4b982491b96)) (q (w 0x255c6ea43b3875a 0x24ac4b9856314de 0x117e11385d08867 0x24ac28284698cd2) (w 0x11a6234892a88e3 0x95c13b8ccb0409 0x17c430c8a87103e 0x11a4273845f0cca))) (q (q (w 0x25cc309847114de 0x81222fc82d1256 0x17c412b827b07a6 0x141c1a88665150e) (w 0x207c416895709ce 0x184c22f81910c32 0x8164b9892b07d2 0x814334812106a1)) (q (w 0xecc21983e908be 0x24ac4b98dcb075a 0x1ccc2724205826a 0xf0c28e857b0ec2) (w 0xd464b9861310e2 0xfe41fd8d8f1bb1 0x6c495858514c2 0x34045a243ad92e6))))) (q (q (q (q (w 0x17c40c8837b044e 0x19a433181b7109e 0x1474124892b0c2e 0x176429283ad10da) (w 0x25cc4f780d510d6 0xc621d9cdcb040a 0x185c331884f0be2 0x24ac1d9842d0633)) (q (w 0xeb4436886b10ba 0x27bc2ec80d50a4a 0xece6e5820512e6 0x21ac42e83191255) (w 0x35429283ad10da 0x8144b989ef0bb2 0xecc2b28a951b96 0x26aa18ccdcb12e6))) (q (q (w 0x24d429a85e905b2 0x1cbc1bd8af7119a 0x185c26e884f0e62 0xf0c28e831909e2) (w 0x18a412483ad10da 0x354292886b10ba 0x8144b989ef0bb2 0xd4443642d99b96)) (q (w 0x21ac16c858f0b4a 0x24ac102885d01aa 0x139206ac2491b96 0x2dfa102c52f1496) (w 0x259427242498b62 0xb661e187ad0e1a 0x21c218cc93914c1 0x21b41e1861306ba)))) (q (q (q (w 0x100430a886b0632 0x25cc00d892b085a 0xc662788dcb10ba 0x21b43098a4d10e1) (w 0x1754662886b0a8e 0x24ac27883191382 0x372c13e885d12e6 0x116428e82048633)) (q (w 0xdec1e1818710e2 0x3314435854710da 0x372c49589c10baa 0x11644f7418792e6) (w 0x21ac43682d9040b 0x2aa430486150f1a 0x9f418c8187085a 0x1f403688110f7a))) (q (q (w 0x372c495880310ba 0x61e1d3897301aa 0x171c3048d6918a1 0x10b46dd8aa90dae) (w 0x2acc4c042d981da 0x33142b28b370322 0x64c1bd82d90baa 0x94c40f886b109e)) (q (w 0x186430a86170972 0x1b43de827d00ce 0x61c401807d1022 0x35449580db12e6) (w 0x158c2ea42d99b96 0xb6428189571552 0x1b440887bd04fa 0x24ac0c3880300fa)))))))) (q (q (q (q (q (q (q (w 0x61e4b980d51b96 0x198456881c3040d 0x64462c83e90c92 0x9fc14088110c2a) (w 0x175448885bb04fa 0x141428183730ac6 0x24ac06d8dcb12e6 0x185c1048a848387)) (q (w 0x1e8c0eb86490772 0x1754488801b0506 0x141428183730ac6 0x24ac06d8dcb12e6) (w 0x140c1b982490386 0x24ac6e589730a0a 0x9543bd8b0c840f 0xe45a383970d46))) (q (q (w 0x371c43586170a3a 0x163c5e786190c2a 0x9ec13b8b7f0322 0x21b42ea81c3040e) (w 0x61c06a801b1222 0xdcc2b1861310e2 0x36c6e585050a06 0xd9a00dc92b12e6)) (q (w 0x207c435884f06f6 0x25cc30c86150c2e 0x111c3de80d51006 0x35cc1b9801b085a) (w 0x372c28285070a06 0x25ca00dc92b01aa 0x29c420c40398c32 0x1a9c390891d0962)))) (q (q (q (w 0x70e28b80ed0d4a 0xdec0e18039103d 0x61c4b9861510d6 0x270c06a88030036) (w 0x16c455b403992e6 0x81e0b888028387 0x46408b8027194d 0xc1c01a861703be)) (q (w 0x77e2b286190502 0x8260c88c5917c5 0x35cc0e1820703be 0x36c01c81671206) (w 0x24ac4b980d51b96 0x145c40f401b8036 0x3544018619030e 0xf0c436403992e6))) (q (q (w 0x1064216891110ba 0xe4353891d0f96 0x6c0c3892b06f6 0x21ac4b98dcb0aca) (w 0x185c4b98615109e 0x77c103403992e6 0x372c06d89031ae6 0xe40b3897301aa)) (q (w 0x2f3c66685d48073 0x24ac53e8563088e 0xe44b98dcb01b6 0x3541038d731206) (w 0x36c0e1820881b7 0x3546e5892b1ae6 0xdec20340398072 0x213c28b80ed08b2))))) (q (q (q (q (w 0x21c430c8617103e 0x200c01c81870c26 0x21ac00d885d01aa 0x2cfa00dc9730c2a) (w 0x2bfc32440398e5a 0x6e00d803c81ab 0x205a01ec06b02b5 0x36e630882f12a6)) (q (w 0x22fa0c3c45909bd 0x255c33341df80ce 0x10a45208b788413 0x6445ec8d51048e) (w 0x29f46cf83e50dce 0x198c3328a5107f6 0x159431d85c9140e 0x185c63389390ac6))) (q (q (w 0xeac0b38cb2848f 0xc02582550506 0x95c00d83e50842 0xb6600d88be8097) (w 0xb64033804b084d 0x16c4401820d02e2 0xba4519818d1666 0x16bc6a08619060a)) (q (w 0x185c63389110b9e 0x12e30582470c92 0xa0a18cc69b084d 0x12c18c809d011a) (w 0x182c32482c50cce 0x244430b8c67031a 0x12e12385cf0b62 0x197459d893301b5)))) (q (q (q (w 0x1e8c32480090f52 0x24c04c808d1022 0x95c00d8067013a 0xd466b184268633) (w 0x36a1aec4590961 0x9ec32e88110ee2 0x1ea44998191057e 0x184c12b861900ce)) (q (w 0x185c6338d410b62 0x16bc00d83510b5e 0x91c48885cf0096 0x182415f404b8c2a) (w 0x2424c819106e6 0x28bc21383db025e 0xc642ea42478c2e 0x27451d81910aca))) (q (q (w 0x185430b8619048e 0x12a123c5a50096 0x24c64643199396 0x255c276820886a3) (w 0xc6460b8a0306e6 0x185c51782470c16 0x82630a804b06a2 0x287a123cc0114dd)) (q (w 0x1ed218cc375159e 0x10a403380890a2e 0x1a543d082630632 0x20443d388b90e42) (w 0x12542e4844f195a 0xb2c10586491ae6 0x64455982c5069a 0xc9c40185a50036)))))) (q (q (q (q (q (w 0x182415f884f0cce 0x11ac24a43198b62 0xc640c882cb0012 0xf6c3048667057e) (w 0x1864503837312ae 0x185c51782470b62 0x197415f81908597 0x8343ba42bf8b62)) (q (w 0x240c09281850182 0x240c88cf903ae 0x1d6415f86670c7e 0x200c30c86170036) (w 0x32ca060c5d50b62 0x196c6b9864905d2 0x95c00d80c10a0e 0x19c16c40c18baa))) (q (q (w 0x2215fc69b084e 0x5c415f43198eb2 0xb141828667041a 0x3734060860b0c92) (w 0x200c165836f0ac6 0x91c2d885a50412 0x186430b804b145e 0x1b7c4d5404b8c2a)) (q (w 0x184c4da882d10e2 0x306314801b064e 0x6c4168a090fd5 0x82600d8c7282e3) (w 0x64421f85b1178d 0x29f43048666848f 0x91a15fc43f08de 0x5c2060c04b0182)))) (q (q (q (w 0x91e174801b192a 0x1dc451d81df04a5 0x240c00d82bf048e 0x184c0c588030886) (w 0x8340ea8693039e 0x185c2b28649060e 0x77e30c846f0c12 0xc9c123c01b192d)) (q (w 0x192417481df057f 0x3042b2846f0c12 0x185402584431206 0x32b45ad88108183) (w 0x173464a8ddd06c6 0x8343b6885c83bf 0x94c59b802717a2 0x161461a8d510776))) (q (q (w 0x17342e38a6f03be 0x61429286190c2e 0xd341a286130c92 0x10fc00d8327058a) (w 0x182c22189030876 0x832165c18f1006 0xc1418087750c2e 0x182c40182cb15f2)) (q (w 0x240c21f801b0182 0x30602586150886 0xc9c2218903048d 0x32f433380d505d2) (w 0x30602580c109e2 0xb2e2b28bcd0c91 0x16140f083bb18d5 0x5dc0ef885d0dce))))) (q (q (q (q (w 0x1ef43f5882d12ae 0x184c32485250c2e 0x644162834d068a 0x110c30c843f0036) (w 0x198432f82cb064e 0x184c36f887083bf 0xd2400d881f105a 0x77e30c832703be)) (q (w 0x2459d8b5b01b5 0x1b2c03380930132 0x354a165c01b0ce2 0x1434043018006) (w 0x284418083e5027a 0x29f457c86170596 0x10fc4088cbd12ae 0x149437386190876))) (q (q (w 0x2f1a09ec1df0c26 0x4f421f895d0b96 0x16945e3413d83be 0x73c59989a88597) (w 0x374c57c82530602 0x27430b8cbd12ae 0x73e21f82cb0c32 0x32f456086171475)) (q (w 0x77c09e82cb039e 0x32f4333413d887e 0x6441838178839f 0xb1419382e9048e) (w 0x198c2d881cf01aa 0x4f422180d5997a 0x4f427880d4827b 0x185402580c10886)))) (q (q (q (w 0x16141fc8a168097 0x286c11086688183 0x20fa06ac5b10dce 0x31cc3b7404b8096) (w 0x7fc6c4413d8b8a 0x77e1328844839f 0x15aa162c3790a5d 0xd34167430583b2)) (q (w 0x6c4ff42cf81a2 0xd4600d8cb0860f 0x26941a8436792ca 0xe9e00d88b8872f) (w 0xa641d5c01b11e1 0xece0fc8cfa875b 0x19521e9c7250961 0x6c55a43e99b52))) (q (q (w 0x10ce39283a68843 0x32ca22fc0ed0ee9 0x143c20a446984ca 0x11ae5b48cb0882b) (w 0x12c2238c07d02bd 0x1256272815f0822 0x1ea225cc01b0f41 0x110c2e944c9923a)) (q (w 0x134e40987a8899b 0xc601880fb1235 0x13560ac8695074d 0x175226ecd9d0ce1) (w 0x111405b44e78ac2 0xa41dc44ed80be 0x14ae12b8a2a8a1f 0x1ea21c8c0250721))))))) (q (q (q (q (q (q (w 0x19d41f4455d8fba 0x8ac61543e98b22 0x17c42da4565845a 0x6c4a9458b864e) (w 0x11a633e84688bdf 0x139214fc2b5053d 0x180e1e18c270bc2 0x16d231dc1b519ed)) (q (w 0x94a2dac18f0c16 0xc9c25c460b8116 0x175420f85448c7f 0x306412a441f84a6) (w 0xd144e786648cbb 0x19d60ff86e68cc3 0xe42353c5430855 0x139c1298545074a))) (q (q (w 0x234a1c8c561035a 0xb4c65c44e798e6 0x1ab604684288d53 0xc92269c3c309a5) (w 0x6c33846bb9452 0x1b4e1e184e48d9b 0x206441186d788b2 0x1b5c40546d9903a)) (q (w 0x1b8e3fe8801100e 0x294a32ccda90cb1 0x2d8a386ca0707f6 0x1c3e12082431a6a) (w 0x1eb238fc3eb0795 0x1e2c48a47238992 0x10bc37f47278dd6 0x149c2a2472f8862)))) (q (q (q (w 0x265c5b047318c36 0x1d3e055828a8e93 0x1d4e00d82710f41 0x24b23adc32d0971) (w 0x37c45c47618be6 0x6c3d3476d86f6 0x196619786588f0b 0x35ea409c5a512c1)) (q (w 0xd8c1b0826904da 0x226e0b68a08906b 0x22921cbc3970bc9 0x15742c048bf82da) (w 0x231617988368abb 0x1962469c01b1965 0xfdc35748d789e2 0x23c4146852291b3))) (q (q (w 0x1b8431a849d0be2 0xff43bc886f1146 0xf94227836d07f2 0x1ccc3c5805509ca) (w 0x6c4ad88b918e6 0x184c43983bb10ba 0x1874427861f103e 0x117a291c61b10d6)) (q (w 0x4d409588031ae6 0x148c30e884f103e 0x19c222fc61f0036 0x130c6414523940a) (w 0x17c446886350982 0x15fc6c285930cca 0x31cc3d4878b0fba 0x263443789711146))))) (q (q (q (q (w 0x784110821f044a 0x184c439820f0316 0x1874427861f103e 0x2456436861b10d6) (w 0x2eb431a89891b09 0x184c439886f1146 0x23ca48dc61b10d6 0x2d3440881eb033a)) (q (w 0x207c12b822b1236 0x1dbc309861f12b6 0x186c4358c730f16 0x5fc030491b90da) (w 0x1f5402483ff0286 0x364070823102ca 0xb7c033858f1006 0x674363857f18a2))) (q (q (w 0x246c5ba881103d6 0x19c43d486db0fba 0xeec48a881f0316 0x186c435882d12b6) (w 0x187c30e884f10da 0x7ac4f540498c26 0x89c5ba881100c3 0x20b448a8049064e)) (q (w 0x186c30f83bb0316 0x12622f801b10da 0x1bac09a8d7306c1 0x188c4ad8c731a6e) (w 0x1caa0a1c01b0c2a 0x17cc4378d85135e 0x147443a8873131a 0x28621ffc86d10d6)))) (q (q (q (w 0x1d2c3ee8d250e56 0x2dd440887a70f52 0xffc31486191356 0x21d40a1886b0a3a) (w 0x62c1a383490036 0x21b402488710776 0x8841168227064e 0x7ac4b48be088bf)) (q (w 0x26ac5ba82991022 0x21ac28e86290c32 0xffe4b783fe9257 0x7ac2988c9d1021) (w 0x228c3d3855d0e96 0x24ac4c6886f12e2 0x9323d3c86b0a3a 0x12a436d88111942))) (q (q (w 0x6c495c2990ce2 0x18543118873103e 0x88422f882d0f4e 0x62c1938227045a) (w 0x12443883bb10da 0x21cc495886c88bf 0x1dc441686150036 0x188c40f818f08be)) (q (w 0x13a23d3c04910e2 0x20440f5857f0b1e 0x1f745b68193049a 0x256c33887a90db6) (w 0x20b43d3832f10ea 0x21c41dd818f0ee2 0x188c40f845f10da 0x1e9e02486150036)))))) (q (q (q (q (q (w 0x32a42e88547161d 0x1ea43c587dd0afe 0x784439886d18e6 0x243443a85f3125b) (w 0x6c3d382250c1e 0x63c30a862310e6 0x117c02488710776 0x36142f989068f4f)) (q (w 0x21bc486887507fe 0x63c439898d0c1e 0x22ac112845f0316 0x16044cd876f0eba) (w 0x1e9c435851d03c2 0x21b402488710776 0x151c2e888c087ff 0x1d2c4088d250aba))) (q (q (w 0x230628e85810eba 0x157418a864d0bc9 0x23046cc882d0532 0x24d43b1869710ea) (w 0x193628e85810eba 0x26ac326869b0cd1 0x89411183ff0c52 0x21ac22f83bb03c2)) (q (w 0x21b402488710f4e 0x193600d855c87ff 0x359c408882d03d6 0x62c0c7861916ea) (w 0x36123aec86b0a3a 0x163c0d9860f0cca 0x20442bd8b75049a 0x157465881eb0ef6)))) (q (q (q (w 0x21ac28e818b031e 0x1e9c1ff875d0036 0x21b41dd887108be 0x13a443a47638092) (w 0x15ec2f2858f0be6 0xa34658877b134a 0x6c3b1882d064a 0x14741ff875d10e6)) (q (w 0xeec0c787a710d6 0x117c436804910e2 0x17944d28cb087ff 0x188c146886b0a3a) (w 0x1d764388771064a 0x36143b1c2771021 0x21b42ae857b03d6 0x279a3d3ccb10ef6))) (q (q (w 0x230647e88f1093a 0x213c40f895b0532 0x147443586210c46 0xeec65889a50f4e) (w 0x21d42f9875d105a 0x21c4115860f0cca 0xffc10f801b10e6 0x63c436804908be)) (q (w 0x2c244d286d48ebb 0x9dc00d87a71962 0x1854435851d0776 0x359c416829910da) (w 0x117c10f818f0c32 0xffc3ae86291356 0x23aa36ac04910e2 0x20440f585810bd6))))) (q (q (q (q (w 0x21ac416851d0daa 0x186430a89ab1ace 0x95c10f875d0c52 0x124438845f07fe) (w 0x126436818f0776 0x21d44d285f30bc9 0x26ac00d84e91962 0xc941688619051a)) (q (w 0xffe2ec818f0ee2 0xa4c0cf8d9b0dd1 0x2ad42f280bf0532 0x21d448085f3008a) (w 0x199437589a51266 0x31cc65887a911e6 0x63c439801b0c1e 0x20b40f5864d041e))) (q (q (w 0x89c115821f07fe 0x117e43682570bb2 0x269448f874b16b9 0x23ac0ce86c30d8a) (w 0x26ac435884f0532 0x117c31486150c2e 0x21b41ff882d03d6 0x87c115822704ae)) (q (w 0xdd4215883e88bf 0x2334033853519e6 0x213c3d48953033a 0x187400d886b103e) (w 0x117c438861b0c3e 0x21aa22fc2570092 0x17ae311861f0c8e 0x19944ad88c110e9)))) (q (q (q (w 0xa64439860f109e 0x21ac41686150c42 0x63c2ec851d0ee2 0x32c44d285eb103e) (w 0xa344ad82da8c8f 0x21ac416819d064a 0x21c4309861b1236 0x89c33886db0c8e)) (q (w 0x17ac40f821f0456 0x6c436881108be 0x240c08f87ea88bf 0x207c4168a2b02ee) (w 0x184c30f891b10e6 0x9d43de801b04ae 0xffa361c22708be 0x87c0c787710bd6))) (q (q (w 0x21c443682270456 0xcbc1f446c58d86 0x183c33288750be6 0x235a36ac87110e6) (w 0x199427788751b0a 0x17a442e85f1089e 0x213c14c8d1b0bca 0x1b5431486171356)) (q (w 0x20b46588647134a 0x6c36188710d8a 0x87c22f827710de 0x21b40c782270456) (w 0x7ac540445f8092 0xe5e2f883968d87 0x1b0c4088c9116e9 0xa6430c866510ea))))))))) (q (q (q (q (q (q (q (q (w 0x1b0e30a86291356 0x20445f2877b06a1 0x1b0c2c7822516ea 0x21ac14c851d072e) (w 0x18a430c86151356 0x2f9440843978316 0x1994126858f0d87 0x17c42f98875121a)) (q (w 0x1b164d2877b0bca 0x117c60283b51021 0xa6448281930622 0x6c33886db10e6) (w 0x324443a475d90da 0x1d7430786650c8e 0xa6448281930d8a 0x1b6c6588873031e))) (q (q (w 0x117c1cb801b0ce2 0x21ba323c5d910da 0x21d42988c390a92 0x179436285f30326) (w 0x233465889a510e6 0x1b162ec801b0f52 0x19fc2c781ef0af9 0x15444378685131a)) (q (w 0x233c298837f0a92 0x1dec439820f0316 0x21ac3d488cd1962 0x163c2f989fc8ebb) (w 0x62c61c898d10ea 0x1e9e2ec801b10e6 0x1b542c78c050d85 0x1d740c987a710de)))) (q (q (q (w 0x21ac3628293053a 0x189431185eb109e 0xc440c78647103e 0x32c43bd8c730f2e) (w 0x21b422f83970036 0x24ac40f43978bb2 0x20422f5c86d0c46 0x14c40c9824d115e)) (q (w 0x1ea44518929119a 0x263428e886f1962 0x21cc00d85eb10d6 0xc9c22f886d0316) (w 0x17ae1cb8221045a 0x2044254c01b0951 0x18544d58b750532 0x8842f586290c32))) (q (q (w 0x21b40c58397064e 0x23d441f439788be 0x67428a86c7119e 0x17ae0f081f71022) (w 0x10ac5ad806712a5 0x233c41f83750846 0x2dd4408819d0a2a 0x21ac427801b0bd6)) (q (w 0x186430a86171356 0x2b7228ac18b0c52 0xd244c6886f1b0a 0x21cc22f818b045a) (w 0x30e443a45eb90d6 0x179456e85f310de 0xc941ff828d0b1e 0x1ea44d289910bd6))))) (q (q (q (q (w 0x6c43988111962 0x117c1cb882d0a2a 0x21ac28e85d90092 0x1e7c69b43ff90da) (w 0x2e7419383470692 0x20b428a85d907fe 0x21b4024845f072e 0xc9c1a3814287ff)) (q (w 0xffc3118771174a 0xe5c41685d9031e 0x1164277885c8287 0x13c42b98ab5089e) (w 0x25642f987990caa 0x29245c543ff9962 0x47c63c88030016 0x279c4c984f30536))) (q (q (w 0x11641e083c9149e 0x269443a85f310ba 0x15cc0958b8c8ae7 0x213c40f892d07fe) (w 0x32c443686210c46 0x176427488750be6 0xffe45c872510e6 0x263428e8d850af9)) (q (w 0x32c43bd83ff10d6 0x784110822509d2 0x20b428a801b0286 0x62c0c785d9072e) (w 0x50e22f804910da 0x20440ce826511e5 0xbd4250897e872f 0x1e245b981890332)))) (q (q (q (w 0x233437089290db6 0x32c433888dd07d6 0x20b448a8c4f12b6 0x83c0f0839703ee) (w 0x187c40f88730036 0x21b4435861d109e 0x21c430d86131146 0x1e4c41f43978286)) (q (w 0x23342168c0b12fe 0x20440ce87a911ba 0x1240c5839716ea 0x207c439801b08be) (w 0x21ac30e884f0c3e 0x186c30988a310da 0x90a1cbc14310e2 0x10b403385bf0aea))) (q (q (w 0x20fc1ba84230856 0x2334605853112fe 0x6743d489911266 0x256c27343ff9022) (w 0xffc5ba890d0be2 0x62c451839710ea 0x21cc00d845f0092 0x213c30f881f0c26)) (q (w 0x21c430d886b0c3a 0x1ef21cbc86d0286 0x10ac221806713ee 0x14cc41f83750846) (w 0x24121ffc19d1816 0x19fa273c325051a 0x1a1405d80ef008a 0xb7c16d86c70afe)))))) (q (q (q (q (q (w 0x20b44ad81eb1212 0x1b6c1ff855109ce 0x1e5c3bd8933119a 0x31cc65887a90ce2) (w 0x21d45ba8811033a 0x16c42c7822d044a 0x213c1cb886f131a 0x6c439886b103e)) (q (w 0x184c30d861f0c3a 0x83c0c5814310e2 0x12622f804910da 0x50e0c585b11319) (w 0x1512112c29913fd 0x9ec59c422d8712 0xe5e572804a8713 0x118a1ffc01b11e5))) (q (q (w 0x117e25784b108ee 0x17f2231c5a70cd9 0xcbc32c86550902 0x137223bcc730f2e) (w 0xca434244e78036 0x22843ba8ca3062e 0x145600d86710d2e 0x14ce1ee82010b19)) (q (w 0xd822a8c21911b1 0x6fc0e282db0626 0x23543c645738036 0x15d621f846f12ae) (w 0x2a3a2f5c3d91991 0x76448845fd87f2 0xf6444c4613998a 0x9440e688e88c8f)))) (q (q (q (w 0x324684425183fe 0x1076028841c8193 0x365a054c0ab0151 0x2e143d9466d82e6) (w 0x334441d46c39012 0x20f442388431082 0x1b5600d876c8d8b 0x21aa28cc01b0a31)) (q (w 0x9943a6475d930e 0xd761bd835c8e9b 0x1db64328b7d10c1 0x22923c9cb7d0fdd) (w 0x36145c947a784c6 0xe9a423c01b10de 0x11643b640df81be 0x1c143d0476d8bce))) (q (q (w 0x1f6e00d87db10c3 0x240a21ac43510dd 0x200a457c167015a 0x7fc2c348c18eea) (w 0x23b40ac880891af 0x1562478c6f30d56 0x38425745598742 0x274062816491eb)) (q (w 0x241e01589a891fb 0x278c69e820112ed 0xa2a083c09d020e 0x25dc6a9428b8b96) (w 0x334c0c8490980a6 0x10ac1fc8428922b 0x6e46988a0c87f3 0x1ac3d78c708373))))) (q (q (q (q (w 0x246e17287bc8f5f 0x369a3bfc77f1019 0x1414564492b8036 0x2506190879e925b) (w 0xb9a4a2c18f1749 0x254e07d81af0606 0x2cc058802f0305 0x60e04484988163)) (q (w 0x20424aac2651a51 0x7ec2d4495d91da 0x16a62828aec83f7 0x314a4b0c677155d) (w 0x19f46d749698cfa 0x19ee33d8cf08cfb 0x1d822b2c56511ad 0x27541ea46738ce6))) (q (q (w 0x1d86026890887ab 0x237a3d7c1530f5d 0x3e46d648df8cf2 0xe4613d83909213) (w 0x2172224c36f0891 0x6046a5496f9ae2 0x25de10a8da092e7 0x1bac1b1c01b06c5)) (q (w 0x1b824c3c15d113a 0x19dc32c46798cf2 0x19de00187608cb3 0xdca224c3710891) (w 0x26c63646e1870a 0x262617987f88ec3 0x262e44c8aef084d 0x213219ac33516a9)))) (q (q (q (w 0x105620a84171a72 0x105e4008ceb1019 0x1e84426c2630f79 0x1db44bd498f82f2) (w 0x173a3b6c46b134a 0x169c06085d31a46 0x7e45ba40c19702 0x169e026813e83f3)) (q (w 0x2c3a028c05107cd 0x25c443788731146 0x174e4c4880c87cf 0x222a462c8c5102d) (w 0x29824b8c82505e6 0xbcc4b040c18182 0x202413887b2932f 0x26be0798d489337))) (q (q (w 0x200a4e0c8b11aed 0xbf465949c998b6 0x202403e8844939b 0x1f8c1a08838939f) (w 0x181c5f147f78fee 0x27b61bd84aa93cf 0xa6427289270635 0x6c112492788b2)) (q (w 0x23a4096879a93e3 0x27de20d8c288f37 0x20123f9c7f31121 0x2c0a448c82101da) (w 0x1ef24fec48b112e 0xbc4ffc7eb02ee 0x283613a8902940b 0x29f41b985af0cd1))))))) (q (q (q (q (q (q (w 0x9d413c8190941f 0x28660da82549423 0x2bca063c0c70561 0x1c2c3e542b18866) (w 0x99c36444338a92 0x1b43d8426780de 0x1c2e00189a88d93 0x36e23d8c01b128d)) (q (w 0x6c3d44a1b8036 0x282a514c8cd143f 0x442517c37b0a3a 0xc92163c117058e) (w 0xcb43f240c98192 0x206451087b4948f 0x1dd445c80ed0d2a 0x1cc03c87149493))) (q (q (w 0x1f4e17887d29497 0x3672526c1730f75 0x25c2527c7c302e6 0x294600d836112d2) (w 0x20244068c471afd 0x20240b687f094a7 0x2204668887894b7 0x218e42a888910c6)) (q (w 0xa1a52fc2650b85 0x23ca114c229015e 0xb246df428783c2 0x2c6466086848593) (w 0x3152531c2eb05de 0x7042984a6f81ce 0xdc42314a718396 0x118e2848cc286e3)))) (q (q (q (w 0x29de3ea81750fd5 0x29e6418851d105d 0x1c2a540cbb31045 0x27412a8b250056) (w 0x2a360f588ea8e17 0x2c52547c9750b19 0x277c6348b9b01e2 0x2a763898418952b)) (q (w 0xa0a264c01b0991 0x2982557ccc50c26 0xb7a53dc5a514f6 0x1d1417688c30942) (w 0x1ea446685310a42 0x2aba176c6710db6 0x1632250c5a51866 0x2022271c58509c6))) (q (q (w 0x94a55bc7c302e6 0x299c1034ac38366 0x26c6d94ac782ce 0x4ac0b58cb29593) (w 0x94c12b801b05d2 0x21ac3d2886c959f 0xb9c014842b0776 0x33dc0f0801b0542)) (q (w 0x6c456486230136 0xc8c01482e695a3 0x33dc04d842b15df 0x164443f4af78362) (w 0x15522bfc57f0f4a 0x2eb40b98883162e 0x21dc3e08807110e 0xdcc23a857f110a))))) (q (q (q (q (w 0xb418e83850c22 0x95c0f0801b05ce 0x27322bfc6230c32 0x1e9443e87d718ca) (w 0x279421685c5183e 0x1e2c3ee857f01f6 0x31cc3d486f30ede 0x9ec0eb886f0ce2)) (q (w 0x6c5688191037a 0x95c67b81f703c2 0x2b24311809b04a6 0x21c40d886190c3e) (w 0x2b3c57b83bb07a2 0x187c04d81b1026a 0x2d241e5457f909e 0x1fb2441c3ef0436))) (q (q (w 0x15f428e8d9b067a 0x23cc02281c11106 0x1f7433886cb047e 0x29a0e0c2b90f52) (w 0x1c7c1e587bf07e2 0x27643848a710392 0xa342f4845d0d16 0x7842bc81ed064a)) (q (w 0x26943d488cd0382 0xc9c65982b91962 0x1ac6ce40a78f42 0x72640587c50383) (w 0x29e0b58671014e 0x2764192845d15d1 0x14743d28a7103c2 0x32c44d287a9119a)))) (q (q (q (w 0xfc40e0880487e3 0xc9c65982b90ce2 0xfc43df445d8f42 0x213c33881c908ba) (w 0x1e841938cb30572 0x4d4427816b014e 0x6c16884d90256 0x188c1d3869d0016)) (q (w 0x102c30f857f1022 0x29e2bf8811109a 0x1f0440381730381 0x4d400d8671014e) (w 0x56a053c57f1022 0x20441d38695061a 0x1132186c12b02d6 0x138c03383f18c8e))) (q (q (w 0x229440785751012 0xc343d987df04c6 0x5ac311852507aa 0xf64501812b085a) (w 0x6c2bf8811014e 0x199a053c1350c3e 0x262c190895711aa 0x110c2c2858d158a)) (q (w 0x188c5f486470a4a 0xc36044861f07b2 0x255c30f8d5d13a1 0x110c21e8a3487ab) (w 0x1e2c5af886a889b 0x6c44ae445d98e6 0xbc08a802d05d2 0x21bc22e8bf301f6)))))) (q (q (q (q (q (w 0x1234249812b1ae6 0x22409a844d0be2 0x6c31186710de6 0x10f44ab8a6d11c2) (w 0x456220830d0886 0xc3408a841b07a9 0x45621e84410886 0x15f440881e11b69)) (q (w 0x21bc436875d14be 0x188c00d8d8510e2 0x10f6241811087ab 0x1dbc3ee811507a9) (w 0x10b42218c730f52 0x45630f830d0036 0x21bc436875d169d 0x4d40958d7287ab))) (q (q (w 0x18642db8426889b 0x117631180890306 0x120e43f83410fd9 0x21c43d487dd07a9) (w 0x187c186801b11f6 0x280c1c283d11346 0x140538089022a 0x18444b643d18c32)) (q (w 0xc7e2dd831f09d2 0x1e9417d82f913b1 0x2154440888b154a 0x1236444880910f2) (w 0x124e3bc8bd512d9 0x22e4392831f0919 0x94c18e8610863f 0x124c18f881119ee)))) (q (q (q (w 0xb9c15083d10256 0xac00f80290c32 0x2c00d8375070a 0x268c186861f026a) (w 0x29c044811505d2 0x280c1dd8429000a 0x140538089022a 0x341c6438810863b)) (q (w 0x19c465986f304ae 0x6c226812b08ba 0xc3408a831d0112 0xce4672430d800a) (w 0x21543f880e502b6 0x204447688f11012 0x2c4032822319ee 0x35cc6598c9704ae))) (q (q (w 0x45418e8089026a 0x1a54186892d0006 0x6c33886f31172 0x196095861f000a) (w 0x8bc6b98cb50161 0x60c30c87790256 0x22409a801b00ca 0xc3118115063a)) (q (w 0x6bc0dc4065800a 0x188c08a80650362 0x2dda032c0a7000a 0x29e2f485e508b2) (w 0x357c0c88583173d 0x10fc5a183e503f6 0x3024001836d070a 0x76c30f852500ca))))) (q (q (q (q (w 0x18642b540b18c46 0x2c631181db0162 0x163c2e08a4f1011 0x1dbc11f81e10b0e) (w 0x31cc03380990d96 0x1c142148a330ce2 0xdb41c283af1022 0x15ac2b483050ec2)) (q (w 0x187c292801b0c32 0x7043de41158a8e 0x6c33889031006 0x21ec4bd85e88307) (w 0x1d7443841db8a5e 0x2b3442941db83b6 0xa340ed885110ae 0x40c01682e706ea))) (q (q (w 0x32c446689a50306 0x7745fa88110f52 0x6c5fb856d03a6 0x188c30c85470c3e) (w 0x76e03280b10006 0x26404d81831021 0x13743ff418383b6 0x1f1c67587c883b7)) (q (w 0x203a111c7c50f76 0x88c0e081c9082e 0x7263388cb1134a 0xc9c50e8953131d) (w 0x2abc24c82cb0ada 0xc00d86e70942 0x2fcc69043059022 0x74c0ee8953005a)))) (q (q (q (w 0xebc2e68c350ada 0xc3629280650b8e 0xc34214809f15e1 0x1c9418281c9051a) (w 0x7ec30c801b1172 0x149403280b1022a 0x2b24408861f0c46 0x76a04fc9030306)) (q (w 0x240c04f81db98e2 0x60c56488110036 0x74c0ee802c813f 0x2640818c170ada) (w 0x188c08a8619013e 0x1e9c42d409f80ca 0x1fa20e9c7b90fce 0x7766de8869114a))) (q (q (w 0x77443287f309c1 0x1ccc4d2822304c6 0xeec0e988b91962 0x47c19186e70b1a) (w 0x19400d8a6702ce 0x204430f86230a4a 0x36320e9c28d1592 0x88e00186e7143a)) (q (w 0x22bc0e4c1c903b5 0x76414681d30446 0x7c014856d05ce 0x27c1c280250056) (w 0x2a9c0fd881100c6 0x45430c81831592 0x149403280030036 0x18e058861f0c46)))))))) (q (q (q (q (q (w 0x27e0b38a671205 0x32ca058ca4d1001 0xba400d8719013e 0x94c0fb8d5a822b) (w 0x204404d81b119ee 0x1db46584115822a 0x2b2457789a88307 0xc04d81b119ee)) (q (w 0x280a0ecc11500ca 0xc9c333869b0e92 0x299c08f816719fe 0x297c2168a0283b7) (w 0x1994202858f07ca 0x88e001801b0cce 0xc9c1a5816b12d1 0x19c437981db0446))) (q (q (w 0x76e00d8c730ede 0x88e3df8cd10f81 0x17a411181731309 0x201a058c0b108b2) (w 0xc16402880119a2 0x1eea111c1c10445 0x2c418282230382 0x194430c88928163)) (q (w 0x280c21685c311be 0x33fc0ee84830776 0x2c4533811f02ce 0x213c0c185f103b6) (w 0x1ccc33887051022 0x218c639876f1172 0x6c0ec8cb1134a 0x21c430f80650c46)))) (q (q (q (w 0xa1c19240b18c3e 0x60e00d82e70326 0xc01080291351 0xb9c011890683b7) (w 0xc058828d03b6 0x2ada011c11500ca 0x161c533858f14be 0x10b43d081e102ce)) (q (w 0x6bc0dc832711e6 0x149417381830326 0x1dbc38288110c3e 0x36f2058c01b18e6) (w 0x223a0dcc58d0776 0x76e43d888915ba 0x214442a8add10b1 0x163c5e581db0372))) (q (q (w 0x204429283230b0e 0x1dbc45c87330e0a 0x6c31181d918e6 0x8c30c80650c3e) (w 0xc9419387da8373 0x6c2c785830b86 0x1f0c035880883b7 0x88e3bf880483bb)) (q (w 0x19b43d78c1d0f75 0x31c40ee813d0446 0x76c2c381e1047e 0xa4214842b085a) (w 0x364010810301f6 0x8c30c81b90162 0x1a5439286cb0ede 0x1c1445c867118e6))))) (q (q (w 0x6c08a81d91022 0x187c311852500ca 0x2c662e88b88047 0x36407d861917e6) (w 0x45630f80650036 0x10ac0c181d307c9 0xba41ba83270132 0xb9457a87a11006)) (q (w 0x21744388b5b0382 0x10ec08a80030f7a 0x27c45c87250ce2 0x19430f801b0046) (w 0x373 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(13,129),(17,72543445315689237655453831),(24,6752269527285920596103),(28,3357676757268660740110),(29,455612715245090992391564951686),(30,1288055334098952209),(36,1917101),(37,1139547611097399374),(39,8633913992795529773222),(40,1053962173398212751),(48,576519580202524719),(49,70427825131363636599718023),(50,8080637788417045225607),(63,23575750664013640577925126),(79,932345737844416545),(80,927828394321764486),(83,916151799441142539984130727986),(84,66498631664601462463430801),(88,8929206034050524577814),(96,76473450479738995181469876),(99,1089973376620322967),(100,65893393987035604224016527),(106,9335137998015013953709),(107,205062408601640),(109,6125867125761287662362824324538382),(111,48384350666774),(128,9298276038911934242894),(131,8670902060383414247575),(132,932333094467477639),(138,7896138811487173140615),(157,119857371906183),(158,576522881690370096),(161,9335169526511208628397),(168,70370824732686),(171,8486322022507198136366),(172,157232310509590),(173,157232310509582),(174,1288047087694561294),(175,157232243326990),(176,96218677321870),(177,8892393606303452627088),(180,96218408665227),(181,86871888756769),(183,9335038907826820432014),(184,1441254145809383456),(188,10201727009),(193,465521978842596042999513612335),(195,1558308699163549783),(196,222104838832168),(205,1072094761824330511264897974286),(207,31131758528153741401669642),(210,10847144907794660253719),(211,6125540256393235927987932551790632),(212,1085468127255675049),(217,74962293209700666021634215),(219,139104060407989),(220,337595669073994373118765277357421217112111),(224,1950084479322415121),(225,1139543211641249949),(228,343045836833058234187335459803853383655456),(231,96722736381154323641860128),(233,337600155745840134110106601743041822851207),(239,1080977165501472815),(248,17531121683048928624328710),(249,32038452888361113923944458),(252,71032878224385271357874344),(253,1085496717980688557),(254,842269349062525062),(258,136895305277523),(259,10604445729),(260,413),(262,963870386419859479),(274,576523978181894186),(276,594274089530533616215502471304),(278,8560329705973458714759),(279,130302598029450),(291,4026990624),(292,9335174030109359808685),(295,2515296122368783587787465577086982),(296,1058448728514699406),(303,1053944579131490446),(307,279805581928444819058503049233),(313,33851841631294956146851856),(324,1058442130840871051),(325,8744698040578771058832),(335,34456636623030742931537938),(339,842273747645841542),(341,8633913987295756763182),(344,517963990832963606),(349,7627107077052457967525339046019156),(351,12684034080),(352,139102986346675),(353,74962403921718345767469234),(354,13208337187768711700553),(355,7969808679346279465096),(356,139102986379445),(357,9335137998013873062076),(358,1139543212648267957),(359,76473560930495114746503321),(364,17594266599438),(370,576491541783379985),(374,174244678749413909686316129146863970779174),(378,11437526317883373985814),(384,126458200187019),(387,3959832618),(389,136351858475160),(391,65977879126102),(396,114363102019718),(410,114852675792886373519155245),(424,416),(430,103367400792108542871592982),(433,175925887369248),(435,347),(437,222656742391880),(440,9187564045424532250829),(449,1085485721589465289),(452,1085494515534741673),(453,1040449725315760270),(456,72846304045474638944657577),(458,4746653365566915461945481910894726),(459,9335174030111171772494),(467,428),(469,30790016974870),(470,517946396499173398),(472,3570132469184064351383507946291334),(473,1058442131310518414),(474,576519580135342127),(475,614088687900872197106937569428),(486,32039633624114613744893962),(489,1932092074401251350),(490,109417084915129658790273098),(495,1062978719373934731),(496,995415378242396298),(497,8634067138824709456076),(499,13873068568094002561140),(500,563013732679901244),(504,594282251329500161835642519694),(508,113813212414094),(511,26391433527334),(513,132503232192558),(515,1292580927314640918),(519,130307833077937),(521,1504246261309063238),(522,827014676889565655717609332750),(524,1504245711217672206),(526,119860794843279),(527,596757225156504630374375481510),(528,63779392733266),(537,2596448044912875701541385454092302),(538,131955220938833),(539,3099417838839076028432),(542,64383085141138172070232200),(548,131955691233486),(559,846853145309220564801958363154),(561,1139544310683238557),(564,62126165450784),(565,576524531696025650),(566,130303873360014),(567,132505379938511),(568,1288072927291629590),(571,921066079466777105720622407732),(573,921139219441970303187357696050),(577,1135033560404377661),(578,16242155731),(586,7018560560291902968519433935642646),(588,1085481323139809415),(591,8671005666816961405067),(593,8633913992245169733770),(594,11142315338119445266446),(596,481918149437308975),(597,1540279456911474758),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(601,968358042658816138),(602,1085497268072218825),(603,172627285327901),(604,4026925088),(605,15772434571),(612,335),(614,1085497266461343889),(617,4722852930459380867114),(618,2147737622),(622,70370891915278),(623,190221686366290),(624,190221686366282),(626,190221619183690),(627,2147737614),(628,9335169527061367193780),(630,72845344589573134576918664),(639,3431499767861029175324),(647,70125667467947568205463687),(648,1558304301117038671),(649,12765628834200420605963),(650,146093548989188213655050731526),(651,10551929453568162258958),(652,355810211233259542),(657,576490992228941846),(661,97314899681312),(665,1058470171138973835),(668,8892380109248801398926),(669,128106460790951),(672,133056142303399),(680,33853944816850376856051752),(682,62476251402708055010567876863376916520),(684,36271648864106050285371436),(686,576519582752784426),(690,1058470169796796589),(691,1085481323140030609),(697,792375319070627035314632597536),(709,9335133493862006169661),(719,14905473674646081077292),(723,981886983952547983),(724,9335169527061702992077),(729,1121528812594897041),(730,9335174029561348718773),(732,9298240006267967209642),(745,1116992773749678110),(757,1058470171944542347),(758,9335169527061367455956),(759,463901001410535438),(766,7564079388915934544008),(767,7627107077052457967525339045756980),(768,162181455118376),(769,896373164769245056596984619050),(773,792729752826011793),(774,1139545409590984885),(775,9150688575525389566132),(777,1139543212648169641),(797,1040445325121503367),(799,12683968544),(801,136349642858551),(806,58830449360938),(812,68726725247035),(814,932341341542989970),(816,1139540460647653546),(823,1761382),(824,3539072),(825,37783396492986989851140125),(826,9335137998015013806255),(827,963884131993116811),(828,544997684231733304),(829,1441218403963764753),(830,11806479219253095694365),(831,213856219643910),(832,8486466158039661658246),(833,216055242899462),(834,213308745809960),(835,213310893555784),(836,222652312666118),(837,224851335921670),(838,224853617901608),(839,1103514963975757970),(840,139104597278781),(841,1139543212648366256),(842,3514655),(843,3547451),(844,316950432973831408656149200956),(847,3416349),(848,1053944578527313966),(851,1040445326933418126),(852,59822521210098784730594229708680224808),(853,3547423),(854,936862535235395729),(855,33853944816841031007174696),(856,220455571390504),(857,61479310120983581885907971940762877992),(858,3186983),(859,8053899350),(860,3186987),(861,8633923006042299809964),(862,1139544862318362829),(864,9298275992726473170974),(865,7464520993120554812133553014702110),(866,7505090787060779112545627602010162),(867,4722830383870988599310),(868,47153419983081675790999567),(869,3547439),(870,432),(871,102815008637062),(872,3187027),(873,1558304301049856079),(874,463919145969901590),(875,12765664871794137030735),(876,856725237389638863760793460790),(877,3547447),(878,1612416766616289350),(879,576523978249035831),(880,954876934147858567),(881,856727655831627959770402185246),(883,1139543212648317098),(884,1441220604195176496),(888,86871620321313),(889,3547457),(890,4722911466257004249113),(891,34759827421229969580310534),(892,3283907800872843280408),(893,218258695880776),(894,61147003124512628533347499552801423432),(895,224306009833544),(898,131953073455153),(901,579425459663898571157869510815),(902,579425459774628592790428836040),(903,747788327911460538984306098190),(904,4722776353871411855374),(905,3514703),(906,27506272503542194532073478),(908,131951059410991),(910,16643465271),(912,3449175),(913,38689574294820702671994959),(914,3514711),(915,124528251687765581851000857),(917,13356005721448725102666),(918,157786026164298),(919,1837530776011939919),(920,1053969871657287846),(921,3514715),(925,1288077325875019807),(926,11437373169657520209951),(927,3252597),(928,3285347),(931,14020088508102268911676),(933,3449191),(934,13577366650333239574575),(935,8855378505021028368545),(937,62126433763345),(940,13960339595),(941,32438814507037),(942,128658296430691),(943,936862535503962271),(944,932341891634372743),(945,132503030833198),(952,8929070911221921120426),(953,1761334),(954,70370891915286),(955,1080963428250878096),(956,9150670557827942711496),(957,3416427),(960,4722762847470307696671),(962,420),(964,1824024375511933004),(966,1139544862318485724),(967,4722636731286102032416),(968,995414828620832910),(969,916146356987535491015058538524),(970,4722776355521014874143),(972,563016481593065532),(973,71031734548770148672716938),(974,96217938935951),(975,986391134543929514),(976,70372771102752),(977,833263249520951440),(978,4722884455657577725994),(980,3473536),(981,38689869442725882091987023),(982,100949254004974105169363023),(984,481935743771099215),(997,12322888959833724805134),(998,136351656902713),(1000,8633913996085943459883),(1001,981868287690743863),(1006,3481963),(1019,138550948626493),(1033,9335137998013403193519),(1034,9150639005139001606187),(1037,32342123247850964247633937),(1050,117277610995353480843231249),(1059,13577938677313427013679),(1062,9664077871),(1072,8855220860889174868000),(1089,269898132273184108093777444874),(1096,8486322015906839584791),(1098,932356186829086879),(1099,14832836817),(1100,113813011112078),(1101,11806492700365767827485),(1102,3383583),(1103,2629919),(1104,17833685210871661313736710),(1105,136354877808745),(1107,1058459725644046478),(1108,932357836364963985),(1109,3449209),(1110,3088705),(1112,119311441690777),(1113,139104060407869),(1114,1657386792259280913),(1115,13872496542763753201752),(1116,3506304),(1117,576519582350270543),(1118,96768432947246),(1119,68722698215453),(1120,86870008791062),(1121,576527279736946744),(1122,1116994974383554617),(1123,3383611),(1124,3099395317540793450536),(1125,576527280542253112),(1126,3481959),(1127,4722884455657577693222),(1128,544999334170386520),(1129,3758489632),(1131,1062978719843836079),(1132,33853944816850376856010792),(1133,102262299353139),(1134,563012083009781840),(1135,544997684231667760),(1136,116562259992721),(1137,157240766234638),(1138,891425031574052344718489616454),(1139,37480722275684918531293224),(1140,1058448728514674830),(1141,11142297321521979711530),(1142,1441214006924009504),(1143,1288077324331507737),(1145,576487143736950822),(1146,12617969311017995788313),(1147,1080949679992578107),(1148,1085481319381712967),(1150,932341340871843987),(1151,1414193508939948087),(1152,11142315338119512449038),(1153,10604380193),(1154,1396182408629731366),(1155,70730204160208885702017159),(1156,534855084482648927517646463110),(1157,120409073729670),(1158,139104596893867),(1159,2629947),(1160,1139543212648366288),(1161,7490080713748104462364),(1162,70729023460508926341406892),(1163,191870416814152),(1164,1139543212648317130),(1165,648588718844010528),(1166,3481935),(1167,3449143),(1168,4612208486565724749856),(1169,14698127494),(1170,3383643),(1171,34759975013195857382531114),(1172,3416379),(1173,4026990640),(1175,87421711696006),(1176,10671595654),(1177,3481903),(1178,3449203),(1179,716152614698401870),(1180,2040035),(1181,932356185352691847),(1182,113810124955694),(1183,70374918938706),(1184,986392234793762991),(1185,14698143878),(1186,9335142475223409205418),(1187,4722848418613416312911),(1188,4464634531777024884761),(1189,576510782230224910),(1190,3088727),(1191,4612231017761558331496),(1192,963870386419851398),(1194,8855491099951259574315),(1195,139103053766856),(1196,3416445),(1197,16644489273),(1199,12550660230),(1200,1441220604195176480),(1201,3383631),(1202,3416411),(1203,515045625596326953935000232018),(1204,1441214007192444960),(1205,1896072624640409638),(1207,70730204155699235404603439),(1208,1117024661197946937),(1209,626470505813202230350223360140),(1210,1859799),(1211,7383589410300383433029353218596896),(1212,8486484121853924925523),(1214,1035930179346415677),(1215,13208413754460270542886),(1216,70729023428980979902242951),(1217,8633787858466026315806),(1219,2213825479221526577166),(1220,819742001720664094),(1222,9150670557827942449320),(1224,3481969),(1225,138553096110173),(1226,9298240006266692165771),(1227,11806479223651947700256),(1228,93469629595694),(1229,1080950781651591198),(1230,309521584070648513799190675530),(1231,1499256),(1232,1859767),(1233,1040445877024571527),(1234,3416435),(1235,70730204160225930347012234),(1236,8634058125027579117706),(1237,983094),(1238,27506161805062804009533446),(1239,64986551913254707258335368),(1240,139104597278893),(1241,16643932217),(1242,139100906021032),(1243,65289669010057027776749704),(1244,1058448727910498350),(1245,1441220603993653277),(1246,96768164479022),(1247,113257751429198),(1248,64987289796530653948436616),(1249,2039894),(1250,98967926169768),(1251,1117005969499996217),(1252,113260301246479),(1253,120407194681478),(1255,8855364983772758269967),(1256,1139531116342493384),(1257,32039412254177976394047494),(1258,1139539913509396685),(1259,1918659564040838266886),(1260,32340684347767820887670790),(1261,1117021357562339383),(1262,1139539913509298381),(1263,788217356233130129),(1264,828762947891413043),(1265,100615985488010),(1267,1139544311152943261),(1268,765690008891220007),(1269,70372771192874),(1270,12618036865563303231567),(1271,2039922),(1272,63225878470698),(1273,172631714652210),(1274,13208332681418425950255),(1275,72846451619424479909306545),(1276,1058448728581857422),(1277,932333094467453063),(1278,1085495068377948360),(1279,10470162465),(1280,1058448728581586990),(1281,114363102478471),(1282,702645663704342561),(1283,8486466158589753508040),(1284,11806492700365767835677),(1285,13208413754460270772294),(1286,797233352923136033),(1287,9335137985368885264541),(1288,98967926202513),(1289,13208332681418425622535),(1290,73752592536779443454320793),(1291,8707921672962785788108),(1292,1040427732599685255),(1293,63228093358167),(1295,424),(1296,1288072926284996625),(1297,11806425144171730042905),(1298,1288079523354763286),(1299,36573880323514957748928556),(1300,359),(1301,66524144861216),(1302,563012083009585200),(1303,886401642377635721902182555727),(1304,76473708761179823231574216),(1306,9335151511563212128460),(1307,224858516987944),(1308,896304297448423559),(1309,70730646913613844503167147),(1310,36574175471422334178689049),(1311,186368428949510),(1312,119859250954375),(1313,1072104436920664117441204715567),(1314,264944558653512676857186967592),(1315,927827290380279867),(1316,62266394973584953698418719),(1317,225331384349031170608812253199),(1320,96723216235194864068059168),(1321,7261716728910819167369514036420638),(1322,579425459663930110651060027592),(1323,9298240006267967611082),(1324,76171182131347190535807180),(1325,1080950782457413665),(1326,9150620988537844391975),(1327,13577380161132188794927),(1328,76473450479738995181469900),(1329,117276946601783268303298598),(1330,968361891486376071),(1331,932345738918355079),(1332,87971601694743),(1333,37783101318056363772248104),(1335,11437373171306787553299),(1337,68723436552224),(1338,12765709898993713274909),(1339,10470228001),(1340,8634112156672665083962),(1341,76473450479738995382894798),(1342,139103053611165),(1343,37480832969660159670714408),(1344,8634112154473641828406),(1345,8707921672962785788105),(1346,132506990485703),(1347,132506990485680),(1348,76473450488742895968469198),(1349,1504253408134668358),(1350,91277847448039477437923375),(1351,129207046324394),(1352,1630361895557636173),(1353,198465338834984),(1354,8892118861434395500689),(1355,1139543212648243401),(1356,8929215044004330766538),(1357,1845914700889494800027447644577810),(1358,1932087675817869326),(1359,940931148534689195368192213052),(1360,13577366650333038239821),(1361,599233709292125307270466224332),(1362,12618090908207934595091),(1363,1085496717980852429),(1364,132505379938449),(1365,136903762043084),(1366,136903761952921),(1368,1441220604195110944),(1369,1139547609687875765),(1370,576524531696156754),(1372,65288746528717261354746001),(1373,8892393620597372199057),(1374,130306826453197),(1375,53199119357155448965939336),(1376,1139544862318100653),(1377,74962293209700666021634190),(1379,932345738381287457),(1380,8670902062582974505095),(1381,8670987639222433071242),(1385,9335169526511544508630),(1386,121510666248348),(1387,224857711607857),(1388,13208413748962376736809),(1389,93696068076206599713513494),(1390,13577348635934797389871),(1391,297140974715045566830726447156),(1392,1058460275534078091),(1393,1058460275534569670),(1394,1139543212648243404),(1395,136354006221005),(1397,13355924648406880313355),(1398,9335169527061703000269),(1401,12618090910408166268950),(1405,9335137988668561154249),(1406,1139544312226742453),(1413,824246703410585742),(1416,32038674276311596202786826),(1417,824254950418817166),(1419,1441220608355901472),(1420,213308745850927),(1421,562982392235900960),(1422,222104838873135),(1423,1058459725644292241),(1424,1040428282691068039),(1425,932356186829086859),(1426,8486322025257252274310),(1427,896312544523829383),(1428,124807925784691),(1429,120960977551507),(1430,936862535235526815),(1431,8670987648019868237962),(1434,8117414157133615882380),(1435,1049465169229701254),(1436,1040428282691272873),(1437,103366643761299),(1438,1085497266528559277),(1440,968388282986668167),(1445,83022926962826),(1446,9150670557827942441133),(1449,70730646787499311108309126),(1451,6125438744705404038538038238920710),(1452,65288783381671362860073107),(1453,114912857038895),(1458,129204025663563),(1459,164380478373928),(1461,1085495067438088337),(1462,11437499272096421175334),(1463,126447528566823),(1464,596756620066319953411897024646),(1465,11585118260682304167978),(1466,8486322025807343861928),(1468,1049465171377447046),(1472,129207784546474),(1473,12322906976431257542726),(1476,126456051392551),(1478,10470006845),(1479,16912711741),(1480,7674638245172531699743),(1482,68723436568618),(1483,164378196393990),(1484,788217906391597191),(1485,788217906391621767),(1486,846779546095444138),(1487,102816753819818),(1488,101716571013289),(1489,87421443252359),(1491,6862977020473640075402),(1492,9335169526511208620205),(1493,1139539913509036205),(1494,13577348635934797389872),(1495,128655344107691),(1496,1139547611231781052),(1499,27506272503543844001349638),(1500,1139513522210095274),(1501,71032730812578761746538634),(1502,752189109372567687),(1503,1058470170803527855),(1504,792729753027223687),(1505,788223404620783751),(1507,1139540462124204220),(1508,1085496717980590253),(1509,911198831170329092483483123760),(1513,121510599188622),(1517,1139544862318485692),(1519,626472622208528145703354466485),(1522,13355929156955920621615),(1523,321263112565330333312722423503567937839244),(1524,1058466322915647630),(1525,9335151509361906786461),(1526,7305734908138730094727),(1527,117657945710681),(1528,136349643120727),(1529,136353804386393),(1530,128104850071694),(1531,8634058125027780444298),(1532,7969822190145161461783),(1533,65288783476248604570755208),(1534,75263159357832243644145800),(1535,1558296054712582175),(1536,1121528814205788361),(1537,13208386729564038815782),(1539,130305752514731),(1542,224308023345251),(1544,11812593803),(1545,9298276032309361516649),(1546,8707921672960638042284),(1547,1085481323139948679),(1551,9150639029324163661929),(1552,6789226075725204021383),(1553,8671005660219421343883),(1554,12618662937388286410774),(1555,13355924648408021327914),(1558,981871590655582346),(1559,1058442681200779430),(1563,8486331036854822174867),(1564,9335169527061702738093),(1565,842273747646120104),(1566,7859263338288086687922),(1567,65893947393870761792094364),(1568,13872496542763753201720),(1569,1085463728873414798),(1570,8670811983992216232071),(1571,8486430102296889712670),(1572,11437499272096421175318),(1573,842274846889312426),(1574,119860592730187),(1575,28455182449),(1576,11437373169657520111647),(1579,118207768879242),(1583,824256598410469415),(1585,594274089419844137426158207116),(1588,1085463728873529489),(1591,1711436585126035516),(1593,3383424),(1594,747805852612901954708832616486),(1595,1058470171944280203),(1596,12550643846),(1597,63145794043468081231188187460934246448),(1598,1058442681200550027),(1599,1914089222441812010),(1600,1058466873409659027),(1602,70729798237272470224715911),(1604,932345739992227975),(1605,1058466322915647623),(1607,1085487920612253835),(1609,1139539912234213546),(1612,68723436617760),(1613,70372771192882),(1615,792729753094307879),(1617,1751930493697449994),(1618,792729752825872427),(1621,9335137990317962666160),(1623,96768767647783),(1624,3408000),(1625,70372502667296),(1626,97315369451552),(1627,563012079788089376),(1628,891425031574052344718489354278),(1629,2176963526717933445159),(1631,1823983689688825871),(1634,1139543212648169648),(1635,11437526317883374059567),(1636,129207784521867),(1639,139104060121269),(1640,111829881547431942942285874),(1642,1139543212715114672),(1644,1085497268072161425),(1645,13429788193594314154028),(1646,936862535235256395),(1647,1010270902270517682980094640178),(1648,1010267275345448851108805279782),(1649,10552519481747350872096),(1652,65288746582760457151651976),(1654,932341891634348167),(1655,3288653839),(1657,108202661326189092844003375),(1658,1121528813870096557),(1659,932341341542989959),(1660,1121528812259319953),(1662,842269349196734606),(1663,62126433886240),(1665,792356585258722914493660520480),(1666,1085481872895901865),(1672,55617266144289887205113992),(1673,544997681010171936),(1674,138546586230899),(1675,62871780292669494613074056),(1676,109411734719758510718410799),(1677,111829881506892948957519927),(1678,7674566190327541407759),(1679,1414189110826254383),(1682,108203104088588605979025455),(1683,9150639005135377129515),(1685,71032730817082911062605962),(1686,76473450479738993033724076),(1687,1103514962096447634),(1689,824246703410520199),(1691,9298276038912739868732),(1693,76171182140359338062487722),(1695,15052930516600733884422),(1697,1360149213027319846),(1698,1499222),(1699,8671005660219421368459),(1700,55616380669045303061651592),(1702,76473708761179823164465352),(1703,626472622208528154501192302766),(1704,76473450479738993235148974),(1706,109412029908202684592807978),(1707,1085481321395208337),(1708,1085481322938507406),(1712,11437526324480443850790),(1714,69520134529876093897367686),(1717,1058470171273437386),(1718,837755302798901281),(1719,136355549028477),(1721,10604478497),(1722,1085463728604979342),(1724,1139543212648112304),(1726,11806492730052850417711),(1728,8486322008206566809616),(1729,1085463728806281351),(1730,138554573144173),(1731,8670879544034477555811),(1732,96720965439677303217389600),(1733,8855473083357954695207),(1734,76473708761182573486997692),(1737,10469482555),(1738,581900130816564151434351984796),(1742,238046415151118),(1745,596747853951963501626255376520),(1746,4612231016110881308731),(1749,968387183005720710),(1752,71032435610619941236367519),(1755,71032878246906568029356166),(1758,1558308699096408138),(1760,9150638968851158327395),(1761,132503030800430),(1768,1139540460513362088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac193828d0305 0x116431787a105d2 0x21c44398b5b05ca 0x6e400d87bd10ba) (w 0x19430f809f022a 0x7220c1c619109e 0x74c04f861f0036 0x73430982e7051a)) (q (w 0x1e8c14183e50c32 0x17542e7822b07fa 0x204408a81831406 0x8c03180650006) (w 0xba461d82e680c7 0x7dc08ac01b1966 0x94c13d825719ee 0xc4d480290362))) (q (q (w 0x2b2404f809b00ca 0x32ca011c02300c6 0x28f43ea40638e0a 0x2fcc437886b10e6) (w 0x8c2218183958e 0x60c40841b99022 0x2fcc63987268307 0x21cc3ea801b158e)) (q (w 0x21c20c1c1b90306 0xeec1d387331b7a 0x217401184431406 0x6e630f884f00ca) (w 0xb4573848f0dc1 0xa140e680311572 0xbc07d80b50452 0x60409d41c98112)))) (q (q (q (w 0x6e45d180650392 0x4f20c0c1830046 0x21bc00d82651146 0x6e40c0842d0307) (w 0x4520c0c6231022 0x94c12b8cfd158e 0xc4d480291626 0x6040d88c4500ca)) (q (w 0xb9a032c0230112 0x3ec4e28c3b05fe 0x2c4c1298cfd00ca 0x2240c081b119ee) (w 0x19c2011c6190046 0xbfc68840658382 0x44424580a8822b 0x89c05788e101a6))) (q (q (w 0xaba054cabf00ba 0xe1426b41818c3e 0xc455c802d01a6 0x4540548191035e) (w 0xbc3128a671ae6 0x18640b3809f0112 0x122421e403181f6 0x2a60c082e6813f)) (q (w 0xee207dc0031909 0x2b1a019c3850066 0x2fbc4a440318062 0xc04a8d64822b) (w 0x6360c687768303 0x16e20d7cd3b0b0d 0x22ec41f41b98aca 0x1e1c23b41c990da))))) (q (q (q (q (w 0x2e5456b85dd039b 0x1f742c88b730afa 0xfa43388697189e 0x2b5c0e641d3865e) (w 0x7661478c9a839b 0x74c2ee8adf0b81 0x26445b9857d172a 0x19c434b8c4f0fba)) (q (w 0xfcc19783e90902 0x29120e9c5910cb2 0xbbc1f981d30742 0x26443748a2d0b82) (w 0x120433886f3189e 0x164432c832f07d2 0x76e310884e83a7 0x1a5c0e988ff0399))) (q (q (w 0xcbc2dd8d6f0ce2 0x76441b88850b22 0x20dc19785bb1ade 0x6e60ff81b8839b) (w 0x19a20e9c5eb1a55 0xb920ecc3490b62 0x2f427241dd8036 0x88e45c87330eea)) (q (w 0x107a114c3f511cd 0x8ae2b081ad04f6 0x86013802111d1 0x23d2013c2f705bd) (w 0x35e41654283898a 0xa1e00d89ea850b 0xabe22d80e50929 0x15e21580571351)))) (q (q (q (w 0xb2e129853b0851 0x10aa172c2851989 0xbde1ec838d0136 0xbfe44a85410b19) (w 0x3112165c2cb0ba9 0x13245c14305836a 0xc7638d845e861b 0x230a18fc36d1461)) (q (w 0x131406f43238036 0xe1638c890081bf 0x1bec14a84570bd1 0x29fc3b287670cfe) (w 0x8640e385bd0b46 0x23cc1ce80450022 0x19c43658c030486 0x32c44d287a9119a))) (q (q (w 0xa5628e855d07de 0xfa21dcc3370f31 0x187443843d18be6 0x1712202c5f307d3) (w 0xc5220bc63506b6 0x1b6c34b8b6d195e 0x186c438441f8532 0x2db411a8314887b)) (q (w 0x1b440c444d8532 0x1b442444578f6a 0x99c41f406d8f8e 0x21ac40f87bd10de) (w 0x3092133c4351022 0x213a22ec7d501c2 0xa444ec447788b2 0xdd466e448b8536)))))) (q (q (q (q (q (w 0x123e49a86b2891b 0xcc61988293062d 0x1b32249c0ed109d 0x193c55a44958db6) (w 0x1ea43ee857b128e 0x234a250c01b0786 0x230a262c5d31336 0x154c21885c506b6)) (q (w 0x132600d8c730ede 0xbe417d8a6b18f5 0x1bfc56b801b06be 0x6c03e84dc89af) (w 0x138e07087d489bb 0x4f229dc01b1af9 0x307c440413d8036 0x11642f98ab48a83))) (q (q (w 0x9dc61745538036 0xa6411d85228abb 0x21c2112c01b044a 0xa8c43845238c3e) (w 0xa9615288708547 0x149a2b0c60710e1 0x6c1b245278bb2 0xd7e00d835e86cb)) (q (w 0x11ca156c5d90559 0x181443844738bb2 0x15a600d86368acb 0x18ca2b5c01b0c71) (w 0x6c31a456d8036 0x15fe00d85c28aeb 0x194a2c1c01b0b7d 0x6c2e045b78036)))) (q (q (q (w 0x16f600d86548b73 0x189a2dfc01b0cad 0xaa443845c18bb2 0xd8600d83608553) (w 0x1a3a2e1c01b0b89 0x176429245c58bb2 0x171e00d86988a4b 0x1e022e6c01b0de9)) (q (w 0x17642f645d58036 0x17b600d87948bbb 0xaea302c01b1195 0x176455142bb8036) (w 0x18462ec8a988c0f 0x2bb230dc01b0f55 0x1764307461d8bb2 0x12162ec84848c1f))) (q (q (w 0x30e230fc01b119d 0x2ec443846278bb2 0x13a62ec84e88c5f 0x1c42319c01b1935) (w 0x6c2ff46358036 0x18de00d87a48bff 0x34da31cc01b0dbd 0x17645ef46478bb2)) (q (w 0x194e2ec8d4e8ca3 0x1b1a2d4c5d90b51 0x6c6c446558036 0x196600d893e8caf) (w 0x1dc2080c5d90201 0x6c0cd466d8bb2 0x36e00d80da8337 0x226a161c2c310e1))))) (q (q (q (q (w 0x6c50446718036 0x1a6600d8d028d1f 0x252a34dc01b1069 0x6c269469d8036) (w 0x73e00d81ce89a7 0x1c8a363c5d90dc5 0x6c0a846df8036 0x1b8600d88c082a3)) (q (w 0x1b0a362c5d90d89 0x6c23546c38036 0xcd600d833488d7 0x2922371c5d91289) (w 0x176406346e98036 0x1bd64f38870818f 0x10ca37fc01b10c1 0x6c1da44338036))) (q (q (w 0x1c1600d8cb4876b 0x192231c46310e1 0x6c03040658036 0x1c4600d891a80c3) (w 0x18a0e4c01b0391 0x6c52f40638036 0x1c7e2ec8d2e8e37 0x2c600d85d90161)) (q (w 0xbb2111c01b0445 0x6c3c742ed8036 0xbfe2ec82fe8e47 0x105a14ac01b0529) (w 0x176422e401b8036 0x117657e8870882f 0x22d22ecc8f71065 0x46c4ff47279146)))) (q (q (q (w 0x59c0b2808d0e93 0x31341b384e48ecf 0x1db609a885d10da 0x269a3b8ca2b10e5) (w 0x1dc23bac003071a 0x5940b3825304ae 0x207c30b8097020a 0xc3c61347718c4a)) (q (w 0x289a187c867137e 0x1f9460184f909ea 0x15f227ac6031082 0x9c41368a9114fe) (w 0x217c3dd83410a3a 0x13d610b84f50fd2 0x16042be83bf14fd 0xd0428e827104da))) (q (q (w 0x1fa442f883d0f76 0x289c2ba44f9842e 0x11542ef88410782 0x13e432c860309c2) (w 0x8243c5830f09ea 0x1f7446683a70e66 0x64227ac217143e 0x1db227cc473187a)) (q (w 0x12f425f85690bbe 0x13d44ef830b09f2 0xc8418788d3048e 0x125c32b81e103ee) (w 0x1e2c37581ab0c42 0xa3450f87dd0412 0x1dd44ad82db0522 0x5940b386170056))))))) (q (q (q (q (q (q (w 0x14082811f012e 0x64c09a8785123e 0xfa4312881f0ee2 0x2ac145430b90da) (w 0x2eec46b8b2d08da 0xac0d5830b13f2 0x4d400189750ee2 0x6ae04b810502ca)) (q (w 0x257a145cc4d07a9 0x1c7412341ab8356 0xc3e2f985748617 0x2c921eac2f1048d) (w 0x24600180910402 0x19a433385af0c19 0x287c28e8c7e88db 0x13e619785bc89eb))) (q (q (w 0x20ba2efc6cb0d99 0x4fa301c8310c3e 0x1524601413f966a 0x15fc2ac85b88c1b) (w 0x1db656b8cde8ab3 0x20c44178d25102d 0x1dd6532892e8ee3 0xed23bbc78308f5)) (q (w 0x12141f4477f8532 0x1e40af4485897a 0x1e3e0e788108f03 0x6b60d682790c15) (w 0x22305c0cd0011 0xc9c34c47959746 0x1bb44ac85bc8f43 0x4d4032880c8f47)))) (q (q (q (w 0x1fd43e3875b106e 0x9dc4ff88111456 0x2a1c283825704fe 0x50a3d2c9570b62) (w 0x1ea611387a7887a 0x27bc2d887a50cd2 0x2b041138caa8f4b 0x204403785ee8f57)) (q (w 0x3354037c25704ee 0x21ac1248aa90f7a 0x255c32f85030096 0x1c12281c5b10f56) (w 0x2ab42eb87d505e2 0x158c2828503112e 0x2aea281c5b112ae 0x27fc2814505888e))) (q (q (w 0x16c44ab85630a0a 0x1792281c6150a0e 0x29e4601824705a6 0x24d43a5882f1062) (w 0x16cc31c89ff0f0a 0x1b9c2a385f10386 0xc9c67a82210a4a 0x1e940ec85b10cd2)) (q (w 0x174428189b10c12 0x16c42818669044e 0x2054663887683b3 0x20b414c83150952) (w 0x204436686db0d2e 0xc9c2928ba90ca6 0x1e940ec86270692 0xbcc226835e8a07))))) (q (q (q (q (w 0x1b6c3798811102a 0xd7e14c8697062a 0x189c1938227083d 0x1c743d286cd03b2) (w 0xd2419386cd06be 0x20b43d281d90c4e 0x1e940ec86270692 0x107e29b858686bf)) (q (w 0x88428185d106be 0x1e940ec8627044e 0x236c1d541d98b62 0x17741a78ad486bf) (w 0x11361b785b10c4e 0x20b424e829908d5 0x213c439860506be 0x140e4b7882c86bf))) (q (q (w 0x31a4590808b0761 0x140c4088b4d152a 0x9fc26689b109e2 0x62c5f589ff1ae6) (w 0x17c40b381d90b62 0xd7e0ec844d06be 0x13a21d8c34f0c4d 0x50a226c18f0692)) (q (w 0x89c1108693083e 0x16c4226835f0c4e 0x1bc21e886a8287 0x19c2f7435f8f7a) (w 0x12d4542842910d6 0xd7c41f837308de 0x50c2d886650aca 0x142c13b881104ae)))) (q (q (q (w 0x50c3d385b10cd2 0x9fc3d3435f93fe 0x50c3d4814306be 0x122450289088287) (w 0x59c4588113022e 0x111c53b8aa901f2 0x35cc2668b3d088a 0x89c1a785b113fe)) (q (w 0xb440c5818f0612 0x3e431383e881f3 0x14c11840f98286 0x16e2d8827f00b6) (w 0x27ba07cc71d01f1 0xd24193882d0c72 0x4b43ca414381f2 0x19a4278896e8463))) (q (q (w 0x16c4088231105a 0x29dc6b98167152a 0x27fc13f82e5099a 0x16e2d881d90286) (w 0x70a118c5630a09 0x8c62d8823114fa 0x11da1afcc0102c5 0x1bc435846b0c42)) (q (w 0x12c33285f106be 0x70c2858a7d155a 0x217441681790532 0x8c4481811f0f7a) (w 0x16c40a1862f00b6 0x29f202dc1d901f2 0x270a07cc1c30492 0x2174436886b0f5a)))))) (q (q (q (q (q (w 0x149453d8a1f123a 0x102c1a785b10c5e 0x3e421686150096 0x105a07cc1c303b2) (w 0x2ab442787850e42 0x142c07c84bf1556 0x7642d8862f0386 0x116423540f9869e)) (q (w 0x8c607c83b08287 0x2a1a124c3e9109d 0x16c4398a0f0a56 0xd3c118846301f2) (w 0x28a429840f98b62 0xd3e07684d48463 0x11ea1afc32d0c71 0x1a343c187570d52))) (q (q (w 0xec617582ef0d62 0x1c14123832719a9 0x83c32585bb0762 0x24d43a5805b0b62) (w 0x7dc5ba441f8f0a 0x102c1cb44458316 0x27f206ac0d514c2 0x210c223c6451802)) (q (w 0x1f02244c5b10096 0x16c466a85b300de 0x19a433286090912 0x107c28e8a790692) (w 0x149406a86290b62 0x231415f406f83b2 0xafe2d88627089a 0x18a43d889790d6d)))) (q (q (q (w 0x111c420441f90be 0x1994278841f0096 0x20bc43b83490cd2 0xb4415f80d500de) (w 0x14940ec805b0b62 0xafe1af87ec80df 0x1ba1a4c32d11fd 0x14743f7441f86be)) (q (w 0x17c406a8792888f 0x3562d886650c4e 0x1b9c17984470761 0x3541938221048e) (w 0x1d2c49a82bf083e 0x149403782990f0a 0x16c107864b0b76 0x189a037c1d901f2))) (q (q (w 0x256c0b840d58c2a 0xc9c67a830a841f 0x16e037805b01aa 0xbcc2ba88ad06c1) (w 0x27bc02d87a680df 0x10f43bc40d580b6 0x16c56a862f0802 0x76433284910a1a)) (q (w 0x16c406a82270cd2 0x69416d405b81f2 0x36415840d585ba 0x2fec6a4884f097e) (w 0x59c667845d135e 0x21b207cc34d006e 0xb0a0d2c83f0f62 0x6942278459054a))))) (q (q (q (q (w 0x13c407c85a50cb6 0x2704427850710ba 0x240c53e803717fa 0x3e6285820702ce) (w 0x64457d80c5058d 0x159c01b85070b62 0x37441db41a594fa 0x13342e78c0104fe)) (q (w 0x59c2b381a519b2 0x14244818aa914fa 0x3e607c8207019a 0x69613f805d016d) (w 0x6940c882811a09 0x29f4554803701f2 0x14240b38903040e 0x12cc08840f99ae6))) (q (q (w 0x169a0ecc14f00b2 0x64416380fd18f2 0x7645c889730502 0x81c01b81a50a0e) (w 0xdcc4818aa902ce 0x35cc284850b01f2 0x42c2e4850e83b3 0x33a41638bfb199e)) (q (w 0x69407c82810322 0x42e0b38d73006e 0x53c02c8b4b0221 0x7640858b91016a) (w 0x2aa4103803702ce 0x142c07c83731206 0x72207ccd730a12 0xdcc07c8a9715f6)))) (q (q (q (w 0x141c28484f110ba 0x3e64018d730a16 0x902085c22502a1 0x328c342819504c2) (w 0x1204210414f82aa 0xe8416241a588a6 0x20b40708c4883b3 0xcac3594225903e)) (q (w 0xac604b8a18854b 0x257a15fc3050011 0xac436742c3836a 0xd82158c13103fe) (w 0x25c4af42c585e6 0x25c2958252812f 0xb0e31182c3103e 0x47c4af80f514ed))) (q (q (w 0x219a1d0c16702ca 0xd444b281350dae 0xe841618849110a 0x213c30a82b1012e) (w 0x257c1c789a6812f 0xac404b8131026a 0xf4c1d340979022 0xb0e12b84b88563)) (q (w 0xe863a3895906a1 0x7d21dbc59109e9 0x20c00443d3842a 0x25342b540839206) (w 0x107e3968a248803 0x10aa223c4691065 0x15c12a444d87ca 0x114e4ad871080af)))))))) (q (q (q (q (q (q (q (w 0x9a22ecd150ae9 0x256c39e402781c2 0x12ce16b88d28913 0xb9225ac32f11fd) (w 0xd941628257064e 0x84c588450385e6 0x6c463b890a8a0b 0x142e039815a8a13)) (q (w 0x1f5440180dd09a9 0x56444f836081bb 0xf646b58c8a8a1b 0x13ac0db450f94b2) (w 0x5be1ec816e8a57 0x11961b9846513a1 0x19a2160c2c10559 0x110c5a0453789d6))) (q (q (w 0x7e60c581f88ac7 0x164643a8c791719 0x864132825d14fd 0x5d60ba868e8433) (w 0x209444589971065 0x1bac52845a7911a 0x271c23445b18412 0x256c23445b3908a)) (q (w 0x1ec03a867e8b93 0xc4c192883280eb 0x2c6403a824303c2 0x28ac14680bb056a) (w 0x222c4b882df05b6 0x16cc2e488251b16 0x287c4998785123e 0x15b203dc5b1064e)))) (q (q (q (w 0x16ce2a7852f0736 0x1b9a2e7ca7b0599 0x2941b242038406 0xf0c18684190146) (w 0x1b343798a1f123a 0x2964d684e48147 0x181622c84c30982 0x2ee2060c5cf0181)) (q (w 0x167a2e7c1911876 0xfbc022821d0d12 0x50463780bd001a 0x25640ac8a7509c2) (w 0x1bb444e89250d3e 0x91a0a0c4fb0dd6 0x1d5c2ab421d8bb2 0x167e2ef89008aaf))) (q (q (w 0x27b22ecc51d1101 0x227c28b45df89b6 0x1b6c16f4517858a 0x20944088d8b0d9a) (w 0x191610486ea8c5f 0x213a32dc981009d 0x6ac04b4417882e 0x197e1748364812f)) (q (w 0x188c6a284970601 0x25d42f58b528d1f 0xf6c001838b0302 0x5a234fc0950d1e) (w 0x1a7c3408b230a86 0x2561ed8003012a 0x5a607684070e75 0x14c1ed8a8f1845))))) (q (q (q (q (w 0x187c3df4407809a 0x200c01e87c11b02 0xdd41f483a70d2a 0x323c215816b0d02) (w 0x4a434783db0006 0x20442038133009a 0xfa4180416b812a 0x1c242c983ca8a87)) (q (w 0x205c3458be50c9a 0x2a0441188250fa2 0xd443bd80ed01ca 0x1f8425b88168d3f) (w 0x1b3434b81290fa2 0x2044203868f0272 0x34fc30f44b7812a 0x1dc40ce868b0a96))) (q (q (w 0x1aa63bf8833105e 0x1aa4418835f0fdd 0x3434f84b701c6 0x135434a874b02b6) (w 0x102c2a183a70f0a 0x2044094804109b2 0x4e4203816b012a 0x3422f435f8d1e)) (q (w 0x1a1445086d106fe 0x85c3928261109e 0xffc1f482b5052e 0xc1c03083a70caa) (w 0x20240f5819d0efe 0x1fe440388050ff6 0x4a46b9426189b2 0x1aa414d82e0856b)))) (q (q (q (w 0x20bc4188077033a 0x1b3436d810b02a2 0x53a085c7850e96 0x20c43f7825b0662) (w 0x3a40aa86a901b6 0xc0424b810b01c6 0x1e1436586970e96 0x207c52d85430d9a)) (q (w 0x101c0b5826106be 0x204434780410816 0x4cc09c8129012a 0x36e09982b48083) (w 0x102085c1331005 0x1a44143414f887a 0x17140b487d1102e 0x1c4e88957089e))) (q (q (w 0xdd444c80951022 0x213c08580db0856 0x1341ed80410716 0x1e09c814f0d1e) (w 0x205c4148337050d 0xd3c40887d10fc2 0x4e40948095000e 0xe2c427810b01b6)) (q (w 0x1a3c02683db0082 0x1c29e85ea800f 0xf6c02680410856 0x1c6408008800f) (w 0x15ec10a81f08083 0x300a04ac3c3184e 0x2b6c2b440db9452 0xbec342410b85e6)))))) (q (q (q (q (q (w 0x2c5c25c88d3067e 0x35d20a7c2090dd6 0x56c623416b810e 0x56c3fe42618832) (w 0xba44f0426184c2 0x64215ac361062e 0x2a612980a903aa 0x22129c3c715d5)) (q (w 0xb5426a4307805e 0x10c0f942d58c66 0xcde64580408663 0x221afcbbd0011) (w 0xe2e08e810911fa 0x42400480f10ecd 0x27fc4818167023a 0x3346d18372878f))) (q (q (w 0xa5427a440781e2 0xdec54e83a6852b 0xf7e10083de8833 0x1c8a22fc04300fd) (w 0x243c16244b7864e 0x29f4236453d91fe 0x1f4c40e446d869a 0xece1d988108a87)) (q (w 0xca419581bf04e5 0x9ce1628a2b120a 0x171607e802f058d 0x257a2f5c11b0ee9) (w 0x7a4450468f94ca 0x1a5c18b828703c6 0x2e2416f41e98d9a 0x1a0e34187008d23)))) (q (q (q (w 0x20b234fcb8907fd 0x19ba2cfc86d0b3e 0x1aa6312881f0bde 0x204403387bd04c6) (w 0x5940b380851736 0x5e2131c10502ce 0x59c0b28263010a 0xe1c4db4105820a)) (q (w 0x17c02e83730322 0x754312830880bb 0x171408b80b70c2e 0x240c07e8167005e) (w 0x98e0828207020a 0x1721c3c105040d 0x171408b811101a6 0xe1c07e8903005e))) (q (q (w 0x35cc082816704c6 0x1aa4408405d820a 0x2dc033808704ae 0x240c017805f015e) (w 0x4140b388b11ae6 0x176082820700ba 0x81a05bc1051205 0x2de08280b7005e)) (q (w 0x7545e081831021 0x10b431286170612 0x2aa431081170b8a 0x59c07e811101a6) (w 0x240c6b98207016e 0x4f205bc05d020a 0x19bc2a4867906b6 0x134443984bf085a))))) (q (q (q (q (w 0x240c2658aa910de 0x81c05b805d01a7 0x35cc491805d820a 0x18e205bc05d1286) (w 0x18e43b940fd8fee 0x20b43f5832d07d2 0x17408d8008820b 0x24da082c105023a)) (q (w 0x102c0b381650ece 0x45e63488108223 0xeb20e6c1cd1125 0x36aa131c63906ae) (w 0x11ca184c3a500ba 0x34c10343878196 0x2046ba40d3820a 0x24140c9819d1022))) (q (q (w 0x188430b886b10e6 0xfa414c86cd0db6 0x2064818625103e 0xbcc25e80d90759) (w 0x185c224887308e6 0x189440f80b707d2 0x34c02e80090102 0x206082882d0612)) (q (w 0x12f41f48467070d 0xc24069808101e6 0x2060828207016e 0x64c263839b12fd) (w 0x78456b824b0e52 0x18cc1438323056e 0x23c12b835906b6 0x228c40885c30036)))) (q (q (q (w 0x1d2c30b88730306 0x8243c2876f0f16 0x11d4310886b10de 0x20b4086844311c2) (w 0x41424b82071206 0x256a040c081085a 0x23c40840d38c4a 0x1de46038c428307)) (q (w 0x27c440f424b811e 0x9540f083e90c4a 0x414481808f105a 0x92c437897f0326) (w 0x23c213842906ea 0x20448187850e96 0x92e082886b10e6 0x207c0ce8b6d07d1))) (q (q (w 0x33408982e90c4a 0x59c04180cd81e6 0x1b3436d8d7300ba 0x332041c81110d6) (w 0x1dca066c81102ce 0x2cc4368257151a 0x334004805915c2 0x1b6c12588110106)) (q (w 0x1740b386cd0d96 0x20b46b980811206 0x2202cc10510d6 0xdb401b8d171382) (w 0x1740b38d7300b2 0x16608280811206 0x14d40f0851b1701 0x2b8c03383750caa))))))) (q (q (q (q (q (q (w 0x6743c2874b114e 0x2a3468e84a48107 0x207c0ce808310da 0x204436686cb0c4a) (w 0x17c435882d02ce 0x240c26784cb06e6 0x41402c8d730102 0x21d44ce886e8107)) (q (w 0x4fc0c8834d07d2 0xeec01a827d141a 0x2bc059879110da 0x20c0478b1f1152) (w 0x12fc05b81670eb2 0xdcc02f887310d6 0x20448184cf0996 0x81c08280591ae6))) (q (q (w 0x4141034059820a 0x2be2f9894e8107 0xf5c0048c5716b1 0x2bc2c78585142e) (w 0x59c2a48c4105d2 0x35cc292808300ba 0x21ac05b82090f16 0x41443985f300b2)) (q (w 0x3365418778815f 0x21ba079c5f309f1 0x149404080af019a 0x1e5c43a80f30b1e) (w 0x2dc43980590412 0x34c2ba40af905a 0x179422a8293144e 0x14742cb85990942)))) (q (q (q (w 0x17cc1a889a510da 0x9fc60a40cd90e6 0x151c43785d704fa 0x2bc25f856d11a2) (w 0x17cc48185250102 0x1e5c07980cd0b1e 0x8243c5887510e6 0x217402c883f10d6)) (q (w 0x2be082882d016e 0x17942fb85f51191 0x189440f829915b2 0x164c2ca8a0b06ee) (w 0x3363c2874b0a3a 0x315c1c980cb0979 0x285c1eb836d0012 0x15ea065c05d0b0a))) (q (q (w 0x33628e83c3019a 0x19e42ba847f0df1 0x160c1ad842f0862 0x21b4065858f175a) (w 0x43424b8549019a 0x1dbc439885d0a4a 0x26943bd82090f16 0x20b441f886b06a2)) (q (w 0x21bc05b80590106 0x17741b787788197 0x14741e1857b0b1e 0x3e430e8a6110da) (w 0xd443bd885d0a4a 0x2ca066c83f10d6 0x10241a680511422 0x7ac2c7881117ce))))) (q (q (q (q (w 0x14741e18d550af6 0x2174416816710da 0x35cc481805f107e 0x1442d585dc80a3) (w 0x132c26788b114fa 0x1dec05780cd0196 0x2dc6b9886b06a2 0x20c02c8081020a)) (q (w 0x2042028c61707d2 0x1884028405984fa 0x14402e8c7880a3 0x1a3c4ff405d9ae6) (w 0x47c028805d02ce 0x17aa028c05100ba 0x25ac3c2405d82fa 0xb4c18a405f85da))) (q (q (w 0x1d43428a6303c6 0xbbc17583570336 0x187a040c6cb06b6 0xf2a041c00f0022) (w 0x7dc40840af86d2 0x2de28d86dc8167 0x1b0a065c2511021 0x2bcc43340cd8a8e)) (q (w 0x41628387ea81a7 0x1cea086c6571021 0x44e40881cf113e 0x76209fc52d10d5) (w 0x73e5db868b181a 0x247c390810b0959 0x64c16f410b9156 0x92e5df881083ef)))) (q (q (q (w 0x34a128c35511fd 0xd8a069c7210216 0x9dc222410b854a 0xd4449484b484ab) (w 0x1a5439d881e84ef 0x19ca13fc84f074e 0x1cec36c42a588b2 0x7e613a81f885a7)) (q (w 0x9d62b0834d17b5 0x35201dc1850075 0x255412040d58c02 0xcbc03042438486) (w 0x5d617e817485db 0x21d2169c2d303b5 0x12d44494309932e 0x188413f434d904e))) (q (q (w 0x14521c9c623070f 0x3a419581bf03de 0x14f451589f116da 0x210c40c89c709aa) (w 0x1b3436d882b1092 0xe964b384288737 0xf2e43a82ed10d9 0x98c41643d79022)) (q (w 0x213c311881f01da 0xe4e21e839300a2 0x3292204cca30d09 0x256c469443184ae) (w 0xca413780d4888b 0x16942ee44498656 0x256c07683ac88cf 0xbc04f43ad903e)))))) (q (q (q (q (q (w 0x209c1a487f488e7 0x27242734349906e 0x112622482c488ff 0x20b41d6c3ad109d) (w 0x79c18a449780a2 0x20b431083ac8943 0xb5433843ad8c46 0xb5610486eb065a)) (q (w 0x57223fc15308fd 0xeb421e415d81d2 0x12b65618810875b 0x12d616283d11051) (w 0x131e4b882f30399 0x36f20e4c1c910b9 0x21b4265c85d189a 0x1894268c84f099f))) (q (q (w 0x149406083a70e66 0x291a27cc81f075a 0x95c13e84b90d92 0x1c4c13080671586) (w 0xeb40a983a70d2a 0x213c2d285850776 0xeb429286530c4a 0x4945e0800884c3)) (q (w 0x6443bc827b0896 0x141c23382cd06de 0xf7c5e485a904c2 0xeb429286530b4a) (w 0x9ee196828684c3 0x141c3348327050d 0x20b4130827b0fc2 0x14942d286e703c2)))) (q (q (q (w 0x14d2130c4f9075a 0xdec3ad815b19de 0x1d74435883f0fd6 0xe9c34a8625109e) (w 0x98441687850e96 0xc9c16142cd875a 0x11b4333891507bf 0x1894303836f090e)) (q (w 0x112e28383e30386 0x112c40889c902b5 0xe9c34a8153059a 0x207c27c85a904c2) (w 0xb36322850284c3 0x121e130846d906e 0x121a27cc2570889 0x149437381e113e2))) (q (q (w 0x83a243c261075a 0x14b610486eb05a2 0x21cc6718a2104e5 0xb4441682990736) (w 0xe9c34a82090dd6 0x9ce0a98785123e 0x68412980e313ad 0x1354194832b0332)) (q (w 0x1fbc16289050a3a 0x1bac16883490fda 0x1a5c3c2891f0412 0x66616a82990d9a) (w 0xb144ed851d10f9 0x17c43338327048e 0xf8c22785e90bce 0x1e1449a82090dd6))))) (q (q (q (q (w 0x141c0cc87e48737 0x20b414c82d50736 0xd443bd82730b52 0x16ec1d68261090e) (w 0x91432f82e68333 0xc6c561828d04ae 0x1bcc34b806701b2 0x116439a8039083e)) (q (w 0x213c42e81e11b7a 0x169432986e70c4a 0x149448c83d90776 0x106c3bc4039903e) (w 0x113c23384bd06de 0x2ffc27280d909e2 0x1b9434a873302b2 0x784493831b109e))) (q (q (w 0x169457283bb0dce 0xa642928919154e 0x1bac463831a84c3 0xa6413088670a06) (w 0x7841ec882d0072 0xeb429286e71232 0xe0c23240398332 0x15ec111824e84c3)) (q (w 0x135434e800d0c9a 0x93e2bd8bff07ee 0x153c0d186b50d0d 0x187c297881b0cf6) (w 0x11bc1ba87bd08ea 0xf04213842b0886 0x1d2c3bd824f0776 0x1ccc3798067001a)))) (q (q (q (w 0x1a7426a878506a2 0x21cc43583a70d9a 0x16ec3ae885d10da 0xe40cc864b075a) (w 0x19ec03f424f905a 0x79c0f786eb0a2a 0x1dfc104808301c6 0x21ac34e84d513e2)) (q (w 0x93c42e886d10e6 0xe40cc840b075a 0x1d6c3fa41ef905a 0x26340db82570a0e) (w 0x163c0d48ba90322 0x19342bd81e1102a 0x2bc47241a9910a 0x10ac3a8870706ea))) (q (q (w 0x19c022867f0002 0x13540ad80eb01ca 0x16ec1dd8261109e 0xe9c34a84d90816) (w 0x91a000c7850e96 0xd241d885071166 0x6a40f3858f104e 0x1dec000864d0af6)) (q (w 0xd443a589350d2e 0x221428e87850d9a 0x16ec32583ad10fa 0x49401d40018b52) (w 0x310c0c882e3019e 0x82c00484a302c2 0x2be0038ba901f6 0xcac1f787690b45))))))))) (q (q (q (q (q (q (q (q (w 0x1845f28cbf0c9a 0x1f54057881103d6 0x189442788ef01ca 0x1dec43685bb0c96) (w 0x135406c815306a2 0xe9c34a815b00ce 0x327c40840af875a 0x1dfc5b6820b04ae)) (q (w 0x207c4ad805b1456 0x247c0ad8067015e 0x21b41d387850d2a 0x7bc00380010eba) (w 0xeb40cc8039105a 0x116430289ec8003 0x15cc0f9403981ca 0x27c451585f70422))) (q (q (w 0x213c312881f07ce 0x135428580790072 0x21ac41f8ce30d3a 0x40a9885d10e6) (w 0x1a54104878b0dd6 0x247c1d387330e4a 0x274a01cc3ad0f0a 0x286c6de80e507da)) (q (w 0x9bc19840af801a 0x27c468985f704d6 0x189440f83e71456 0x1a7426a80af109e) (w 0x102c42e887310de 0xe9c3c587330072 0x15c400083ad0412 0x10bc2d04039905a)))) (q (q (q (w 0x4f45d6832b0eca 0x1cc67782b50cfe 0x13540ad80d901d6 0xdec552897f0326) (w 0x15c43258625109e 0x1dbc375886b0a92 0x1c9434a882d0412 0x1a5c3c2874b074e)) (q (w 0x160a057c83f0d9a 0x19ac56b858f0e5e 0x17c42fb85f5064e 0xf9c51582c50a0e) (w 0x20fc057881f041e 0xe4439886b0a92 0x1dbc375800110de 0x2be1d682090f16))) (q (q (w 0x10b43f58507066d 0x163c0f0858304f6 0x2bc1ec85850b1a 0x21bc10485490ede) (w 0x1494439882d10d6 0xe601c8001075a 0x88c33f84550d0d 0x94c36983771522)) (q (w 0x1ccc41f81c9189a 0x2be436885d074e 0xca4067c29d033d 0x33fc68f80710b2a) (w 0x15c408419995ba 0x64c057819900af 0x18341ba801700ce 0x21ac4378a0b0d3a))))) (q (q (q (q (w 0x2174436882d10e6 0x1d2c104876f0eba 0x1dec36686970f0a 0xeb4000803906a2) (w 0xbcc6898448802f 0x21e441082991456 0x1e1448f82090dd6 0xca40388882815f)) (q (w 0x16020cbc1970c9a 0x104440885c30862 0x1dbc41f847f081a 0x33fa0ccc0670412) (w 0x1dbc56e81eb032e 0x102c00382ab0412 0x56c0c980670332 0x21bc505860d1146))) (q (q (w 0x21b4416887310d6 0x1dec00b84d90eba 0x1e141a886950e96 0xeb40008039074e) (w 0x16f417d85508003 0x25845398b170b7e 0x21cc43a85f3065e 0x8243758797105a)) (q (w 0x5e2dd85710002 0x11f417c85551a89 0x91c40f878b04de 0x1bc1048a730f32) (w 0x23442a4832f129e 0x21ac43788750be6 0xeb400b882d10e6 0x11e446440178002)))) (q (q (q (w 0x16cc19a81c51522 0x1dec1238799162e 0x1bac3c587970e96 0xd441978a730842) (w 0x21d42f982090f0a 0x21b4416887310d6 0x400b80398eba 0x336c3264001875a)) (q (w 0x1e1c23d83130afa 0xca4195868d0ed6 0x36a00bc785126a 0x234c00b81c7037e) (w 0x1a22037c51d048e 0x56c326800d008a 0x11ec14e831309aa 0xcac34681890f0e))) (q (q (w 0x24d41d386950652 0x4c36a40458f0a 0x187c29781a30c62 0x8a2009c51d06f6) (w 0xd545d685c30436 0x36e2a482f905f6 0x10aa0cbc7a306c1 0x36c23441998776)) (q (w 0x429141a399fe 0x1a343c385fe8353 0x24441d48778836f 0xfa413f41c58b4a) (w 0x600081a903cf 0x24420d4ca3f08c1 0x204205bc0c1016e 0x12fc33c40fb81f6)))))) (q (q (q (q (q (w 0x21e043881083df 0x6a20f9cc891021 0x144411184e509e6 0x3439980730786) (w 0x13541d3869502b6 0xbd414f82dc8353 0x19fc58e814e8423 0x1bac58b8071197e)) (q (w 0x2c741b1414f8412 0x8a613e84cc8437 0xabc1ae80eb0c09 0x1ccc39286950c36) (w 0x23c565424f874e 0x240c0288d470d02 0x3ac0af42618062 0x140439b867f0106))) (q (q (w 0x144c2a981a5053a 0x984436875d19a2 0xeec1f6824f107e 0x1a5439989351b7a) (w 0x125c1d387851436 0xeb4435852502da 0x11640a98873105a 0x21740008051109e)) (q (w 0x19c1e1841884c3 0x1d2c05b80b510da 0x9ce41f837b0f0a 0x1b7c2b2878d10d9) (w 0xd4139842d1552 0x70c37a81910502 0x144427816701f2 0x240c103885d1ae6)))) (q (q (q (w 0x2d946374273907e 0x130c38a427b89c2 0x55403c80730daa 0x14442784e50832) (w 0xac42618a9a853b 0x13cc14e84db13da 0x1a5439282af09ee 0x213c1bd83a70e66)) (q (w 0x9ec0e442af80a2 0xcbc14381e1055e 0x54c42e827310ea 0xe9c39982090f2e) (w 0x1e2415d4273907e 0x19642708451077a 0xe9c39982090f16 0xb563a087830e86))) (q (q (w 0x2a2c14e87890bbd 0x1c94389874305aa 0x213c1bd83a70e66 0x2a2c14e42d580a2) (w 0x213c1bd85110786 0x1e24264429d80a2 0xcbc1578aa1153e 0xa74290874305aa)) (q (w 0x9cc43785491416 0x144427883f06f6 0x1e5c3b786eb10ba 0xe9c39987130412) (w 0x2952139c7850e96 0x1bd40c885670c26 0x14407c81c3063e 0x148450940f98886))))) (q (q (q (q (w 0x1a1c3a180430cfe 0x130c3c4849b02be 0x19c0af42d5893a 0xb8e1ba84a70852) (w 0x175418dc523103d 0x213c22d82d505c6 0x1e143a5869500a2 0x9ec27984f70ae2)) (q (w 0xe9c399828703c2 0xf3218fc2090f2e 0xeec0238a070732 0x13dc279831f09ca) (w 0x1e5c028857104f6 0x102c1d387330412 0xf5a18fc28703c2 0xa1c0f0831f1aae))) (q (q (w 0x110c07c8875065e 0x9cc481885d1ae6 0x3e60a9886b10e6 0xc7e1b483f30df9) (w 0x1cfc37d84c30575 0xc7c15dc5010e72 0x152427284e108f2 0x282c0478d86863f)) (q (w 0xb8e17184270663 0x15941ad81ef1429 0x110447085c314fa 0x213c22782e3085a) (w 0xcc20f7c54900a2 0xb8e211842706ea 0xd6c37e84c30cf1 0x10b447085c308ea)))) (q (q (q (w 0xeec0f7865905c6 0x213c2b88d47063e 0x1e2c3b7816d00a2 0xe9c39986950412) (w 0x7be2a487850e96 0x160a171c9170a01 0x11e415d859307e6 0x1e2c3b784e509c2)) (q (w 0xaee1d387330412 0x57c38a800f12fd 0x3e24e84c30936 0xc7e00789b30cf1) (w 0xcc626184c105c5 0x12ac240837905c5 0xc7c32c8331116e 0x21b415d83c10792))) (q (q (w 0x5b4427887503de 0x1e2c48182071ae6 0xe9c39286950412 0x152402887850e96) (w 0x41d6886b10e6 0xd6c5d641ef82a6 0xb8e45b86790c9e 0x130c16a843711b9)) (q (w 0x11e422d84f705c6 0x14442784e509c2 0x8243c5876f02e6 0x1d2c1d387330d2a) (w 0x21b216ac5490f0a 0xf3213dc3a104f6 0xb8c261843711ba 0x11c13d84f709e6))))))) (q (q (q (q (q (q (w 0xcbc14381e105aa 0x3e4437854903de 0x1e5c39982730816 0x8241d3876f0f16) (w 0x9840b98051109e 0x20b41d6886b10ba 0x132207cc00110e6 0x7be028884f0986)) (q (w 0x55407581cf0f95 0x1c4c14e86d5078a 0x1e143a583a70e66 0x3c028884f08b6) (w 0x1444278aa1078a 0x152434a82090ede 0x138432c87850e96 0xc6a007c3a70e66))) (q (q (w 0x11f417141cf81da 0x7bc5508da509fe 0x1524104878b0ede 0x9f45448ac284c3) (w 0x12c40338811089e 0x1c9434a815f08e2 0x27c094830684e7 0xeec3088b2b09de)) (q (w 0x9cc06c81550832 0x81c1d38167092e 0x5b408289031ae6 0x21ac41f837b01f2) (w 0x1444278153075a 0x534142409f8002 0x113c05a80ad07c6 0x213c0af84b100ce)))) (q (q (q (w 0x13b4392869500a2 0x52408740ad82ce 0x207c21683031722 0x3640aa80ed0f96) (w 0x64401a8281015a 0x59c0e1809f0dea 0x35cc10383a70e26 0x3e40b681051206)) (q (w 0xeb4435883f06f6 0x4028884f02a6 0x176c217801a806b 0x1e0425880730dee) (w 0x1dbc028884f02be 0x1c9434a82090f16 0x2200dc1ef074e 0x184459584ef08e6))) (q (q (w 0x3640aa84190776 0x81c0b381290036 0x5b408289031ae6 0x1e143a58a0b0a92) (w 0x213c0a9886b06f6 0x15c4290401b80a2 0x17f43c483e30e86 0x24209802f085e)) (q (w 0x113c27781290776 0x57c36a84b100ce 0x1c94389869502ce 0x282c4818207074e) (w 0x213c1bd87850e96 0x54c6b9812500a2 0xd4437801b039e 0x21ac028884f107e))))) (q (q (q (q (w 0x5b408283ad10e6 0x2200dc0f90002 0x1c6b98031024a 0xcdc10589e8806b) (w 0x22443584430386 0x1c6b981250012 0xcac06b40899206 0x10c2a482870bfe)) (q (w 0xa5c044807f10de 0x57c5c481a1051e 0x3b417a8c5105ba 0xd424b881f12b6) (w 0x21d4082801b0816 0x1e2c0b68173109e 0x247c1d386950412 0x21cc43580510f0a))) (q (q (w 0x407c882d02a6 0x130c37b401b875a 0x1b543c084b100e6 0x21b201ac37b02be) (w 0x10641dd85770b12 0xfdc2c7803502aa 0x14942f987990b7a 0x8243cb8051109e)) (q (w 0x21ac1d387250d2a 0x1a2c18e403583c2 0x1e042588073017e 0x1ce392869502be) (w 0xf3c21c857903b1 0x11c34587090e2e 0x3943e5841907d6 0xd4039815501d6)))) (q (q (q (w 0x144427837b04c2 0xe9c389816d02e6 0x18cc43587850e96 0x57a01ac32f050e) (w 0x314414b8cbb08be 0xc440f895b01da 0x1c09280090016 0x18cc1438035107e)) (q (w 0x21cc6b9801b065e 0x5cc4278153105a 0xe9c34a80f909b2 0x40288785123e) (w 0x3b40584001875a 0xbbc13783648017 0xd603c815c8037 0x1b9c696821f05c9))) (q (q (w 0x27540b140479aa2 0x9dc44340738b4a 0x2265ca887e80ff 0x113c51a8abd0cc5) (w 0x27e2f285e90be2 0x141c6b940ad8a3a 0x2fe2c78bc68163 0x35e2158b271649)) (q (w 0x68416c801112fd 0x463c2874b01d2 0x23e221808f0595 0x39614983330951) (w 0x3a407186830701 0xedc14a40f981da 0xb8403b848a824b 0x4a63c2891f05b2)))))) (q (q (q (q (q (w 0xa44092837f13b1 0xb84301854d0536 0x205c417819d0ee2 0x1e143a5891f1062) (w 0x5262008282824b 0x27447e835f04bd 0x14e3858053029b 0x54e47e80910011)) (q (w 0x17040e9809d02dd 0xfc43af41558a4a 0x204204ec3d9013a 0xbdc4e5415d8ebe) (w 0x2fca0afc00703a6 0x80440841638cde 0x5ce0ff881082df 0x20420d8c1b11021))) (q (q (w 0x6d4408409b8136 0x70e1268810836b 0x2042045c08b1021 0x91440841cf84f2) (w 0x76644a881083a7 0x20420ffc2891021 0x2c7c408416182c2 0x87e29c88108403)) (q (w 0x2042122c2331595 0x2ce4408424d934e 0x9865cd881084bf 0x2042139cba91021) (w 0x2e9c4084279973a 0x9f65e1881084f7 0x2042140cba11021 0x2fb440842859776)))) (q (q (q (w 0xa3e3ce88108513 0x20420d9c1b31021 0x308440842939886 0xb2e49d8810852f) (w 0x204216acb2d1021 0x2fd440842dd96e2 0xbd61198c3685c7 0x318a17bc65b1021)) (q (w 0x312c40843038466 0xc763cf8810860f 0x204218fc2331829 0x8cc329433199fa) (w 0xcd64ca88108667 0x2042023c233008d 0x31f4408433798ee 0xd6e59088108693))) (q (q (w 0x28ea1afcdb11021 0x365440843698466 0xdde608881086df 0x20421bcc2330d75) (w 0x2eac408437f91ae 0xe6633a88108707 0x20421c8c3911021 0x204c408439b8a66)) (q (w 0xea66c188108743 0x20421c4c3891021 0x19dc40843b78c76 0xf064a08810877b) (w 0x20421e2c9df1021 0x1d844084107820e 0xf3632e88108793 0x20421e7c2330dfd))))) (q (q (q (q (w 0x1e6c40843d79782 0x8ae115881087c7 0x2042031c23300c5 0x2a5440843eb8e16) (w 0x6060c0881087db 0x20420dcc1b91021 0x8440843f199da 0xc1618288108043)) (q (w 0x2042133c23304cd 0x157440842ff85fe 0x7f60fe881087e7 0x20420d6c1ad1021) (w 0xafc408425584aa 0x2460488810857f 0x20420d5c1ab1021 0x13c4084097812e))) (q (q (w 0xfde2848810809f 0x18ba200cdb71021 0x2a440842338466 0x5ae0b588108153) (w 0x2042206cb991021 0x23c408438b8716 0x106e2258810811f 0x20420a6c14d1021)) (q (w 0x35c408415382a6 0x7e60fc881081af 0x2042029c0531021 0x8a4408409d813a) (w 0x107e028884e8453 0x7e05a801f16f1 0x2fc205ac0931845 0x31400486d501ea)))) (q (q (q (w 0x1f2c033816501b2 0x53207ac41f02ce 0x200a029c053000e 0x24f44de44238002) (w 0x95c4828193033a 0x1b3451580af0db6 0x108c416829905a2 0xeec6de8bca884f)) (q (w 0xd642c3858d0b1e 0x1a5c4f888ff03c2 0xe9c366876f0e66 0x10c620f85250412) (w 0x108c0aa8427105a 0x95c4de415585a2 0x1b6c5b688d30326 0x5ec1c544278d9a))) (q (q (w 0x5560aa88728717 0x22c43782710f79 0xb4403d8a2b084e 0x10344e5443785e6) (w 0x4cc5b7843982ce 0xbcc1d580d9086e 0xa6436686db120a 0x4cc21884368267)) (q (w 0x21cc0aa8423105a 0x1704028846c8267 0x7844f8813305a2 0x4ce29281330dce) (w 0x1b2c0f1825b0479 0x6742a486cd00be 0x9ac19481b680bf 0x28ac123878b04de)))))))) (q (q (q (q (q (q (w 0x228c0aac2f30412 0x4cc325886f036f 0x19e4437423d905a 0x54c1308bf310d6) (w 0xb4411e816700a2 0x29a212dc2f30846 0x874119808d02fa 0xbcc1688d1300c6)) (q (w 0x21ba10ec25b0846 0x107c119c86b00be 0x4cc2b8825b043a 0x52210ec873105a) (w 0x52642787d517e6 0x3d61d3871301e9 0x2407883c50e91 0xdec0a480f184c2))) (q (q (w 0x21ac437883f1146 0x59c028841f05e6 0xb44048821d047a 0x1ea0a4c8730846) (w 0x1ee0a4821d05a2 0x1ec20f82331059 0x21cc0a481330ae2 0x5260e282d480f7)) (q (w 0x5e210ec2cd00f5 0x59c11481530212 0x10b421c80b68213 0x1b5407a874b01b2) (w 0x9844e542298f0a 0x1d2c2168bf1016e 0x59c3c280f50452 0x424435883f06f6)))) (q (q (q (w 0x213c04885a5043a 0x4cc211807b07d2 0x20fa05bc87305a2 0x363207ac86b19e6) (w 0x95c21f84b9064e 0x14c42a386931222 0x42643e87850e96 0x1e143a58cf30491)) (q (w 0x21f452e81091092 0x146c09982d1043a 0x42603d80b7008e 0x110c04681c50851) (w 0x75c5fc82de838b 0x151c36d869303aa 0x9d40c882310d9a 0x21ac0bc89ff033a))) (q (q (w 0x16c0998423038a 0x59c05b80470a36 0x1ec084805115a6 0x1e143a580f48267) (w 0x11c28d82f30266 0x42420f807b016e 0x326443a407b90e6 0x2de03d82f3105a)) (q (w 0xc8a07ac32f10e9 0x2fbc16f84af027e 0x54c0b2826101b2 0x1440b382d1127a) (w 0x1b3436d82f3083e 0x17a084c3a70e4a 0x21ac4378b8916da 0xb4436686db0212))))) (q (q (q (q (w 0x20b4179841f0ae2 0x135a02fc423016e 0x2a8419785f90bf6 0x228c43a83e703de) (w 0x1e2c3cb886f107e 0x20b410486eb0ede 0x17c03d80b705a2 0x206537808080bf)) (q (w 0x7a202fc05f10e5 0x1b6c0ce82df01de 0xbcc495825d0d9a 0x4ce3a480088213) (w 0x4fe0b3826107da 0x24c4221802b0d59 0x164045883f137a 0x5e453b8bef0daa))) (q (q (w 0xb44048813f09c6 0x424435841f00a2 0x20b44358875065e 0x1ec21180b7083e) (w 0x213a02fc87300be 0x1ee30b88030e76 0x17c05bc6cd0d56 0x107c0768262838b)) (q (w 0x27bc0e2882d1006 0xf143e741c580be 0x64c16f80d901c2 0x95c13889bd0f6e) (w 0x38636686db11a6 0x7560bd82611261 0x7a611281710faa 0x1f5425c81d51b25)))) (q (q (q (w 0x20b40f482f104a2 0x1b3437586db0d2e 0x185c42789ef0412 0x7a6168805f038a) (w 0x3122078c16701e1 0x1f54271882d05e2 0x24436686db01e2 0x71430b884f13de)) (q (w 0x2460f482d100be 0xb8453780ef16ad 0x71618980f1833a 0x17bc47580430a09) (w 0x3c435941e9905e 0xae40f482990656 0x99467f801b08d2 0x1b6c36582090dd6))) (q (q (w 0x3c63c289350d9a 0x15c430b884f10de 0x27bc02f864b0c52 0x213a0f4c05f0122) (w 0x19fa078c61701e2 0x2ec5cb41ef81de 0x10c006821303ea 0x23ac5b682db05be)) (q (w 0x1aca10ec19d0bde 0xcac5b68329032a 0x14ec10e882f0532 0x182c08c419584ca) (w 0xc0c01b8033045e 0x192430483c706e6 0x1c6c2dc842d0a8e 0x7842c3858f0b5a)))))) (q (q (q (q (q (w 0x59c2f788eb00ce 0xce4ee8aad04ca 0xde18a81e30d65 0x1f54019882f0532) (w 0xbc41ab82ef05d6 0x192c2b8819505d2 0x1b2c104876f0dd6 0x24d436686970db6)) (q (w 0x7a4028849f0f0a 0x17c31480910a4a 0xce02f89ef10de 0x466132821d0a75) (w 0x78c17081ef0d09 0xbac416829914de 0x23ac021811905de 0x9942b8819d0bde))) (q (q (w 0xbbc17580368087 0x20bc14c819506ae 0x17c31485710086 0x2db201bc41f0c96) (w 0x20cc6c588450102 0x82437582d1006e 0x1b3434b86db0d96 0x107c0488785126a)) (q (w 0x17a019c03303d2 0xcc4f7403793de 0x22c3db403380be 0x10e46980e104e2) (w 0xa640ca8357062d 0x38613b88748103 0x102019c82d0066 0x1061ec850f14ae)))) (q (q (q (w 0xda070c0e11059 0x27741cb40338066 0xbbc0e240378816 0x12e446988eb0572) (w 0x65636686db0d96 0x161c1dd858f0b8d 0x172c16541c58b1a 0x57c5f482dd0b0a)) (q (w 0x23a0afc93d07b2 0xbc5fe408f80b2 0x5fe0bf83ec83c7 0xcc292804701c1) (w 0xce02f89ef0122 0x9c4469405f8c42 0xb444ad886f0f7a 0xe4c09088028123))) (q (q (w 0xd32070c52d0066 0x190c17980c7059e 0x109c0b2819105d2 0x22c0be85f10766) (w 0x2440a18697035a 0x217440182990d9a 0xe4c416884f01c2 0x17c29682d10066)) (q (w 0xca40df80d480bf 0x91c4698b6d0656 0x24614c86cd0db6 0xbbc17582510215) (w 0x24d413b809105e6 0x1b343c286eb0d2e 0x200a063c2990412 0x4ca06ac0330726))))) (q (q (q (w 0x36413081ff078a 0x24141d587d50326 0x107c0b382f30b9a 0x21cc14c86cd0db6) (w 0x5bc17f81fe81c3 0x384416405580aa 0x20b202fc05f01aa 0xcc2948571018e)) (q (w 0x1641ad8930818f 0x38608e813f02f2 0x42e4ff817f14ed 0x17c01980c701c2) (w 0x344c419405f81aa 0x21ba063c05f106e 0x123a06ac05f1a26 0x1e1417782eb0656))) (w 0x222c2348cb719fe 0xcc294857101aa 0x31e063829900be 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(3,14698537099),(5,65894352893423179207729183),(7,20771641887985837278157759268438417439),(8,36574175471404191230189575),(9,3992233582707386744269500476126972255016435752),(11,60150082125198666234387637052639764520),(13,1441214006856851488),(15,4726370954754116574936580775616654),(16,1058448726903808046),(17,963884132261617799),(19,11437526309087280939033),(24,113811735502881),(25,129208052826167),(26,10551893424771143294983),(27,9335174030111171952847),(28,76171477274750967069171744),(29,3732379362683433193840726416425094),(30,1288055334098952209),(32,9298240006267967594703),(33,3772921885367067848603274712563744),(34,20605468108577185647608628124340977695),(35,9335137998015013797935),(36,1917101),(37,1139547611097399374),(39,8633913992795328397358),(40,1761313),(41,579425459257975625943077871662),(42,8670902047186858434606),(43,70730204160225929742893102),(44,132503030603822),(45,139104395567159),(46,118208171581585),(47,9150643508734669021230),(48,58827899101231),(49,1080943079164600352),(50,25840670990353),(54,9150512881256066441231),(55,60150082125198666234387639801284591648),(57,626470506330021849076357005456),(58,1751943688910684175),(61,1288166393229271072),(63,9298212918691451330615),(64,18582182966027898591056137637457220255980101790825381473148961),(65,517972787932028935),(67,79724190687278),(68,9298194897142962077738),(69,87420906364974),(71,1085481321864765486),(72,34760380715454793553133600),(74,60149737269758787654810196241998233606),(75,1040434328931033134),(77,113809051148334),(78,594282251329491152984100438062),(79,7505118023555179703296150748282930),(80,927828394321764486),(81,3948013102775342137361),(82,856682013347301726032108863494),(83,916151799441142539984130727986),(84,3772981326741597458334482080841774),(86,61481926848964032129402066930538176562),(87,594280738806770214743078035488),(88,1139532216457740321),(89,102815948431406),(90,8671005660219421483147),(91,136899801309216),(95,1139525618113151085),(96,9335137998015014060238),(99,74962256311710564147978272),(100,65893393987035604224016527),(101,1058448728111824942),(102,911196413060111146336152584222),(103,2332732137901609417499431710023690),(105,1042420474522404676952757035030),(107,69520872489714884996612142),(109,911161350079068966706804662329),(110,86871619592224),(111,544983388365463574),(114,4612203991212367454255),(120,338959456530968757621838415158252059090976),(121,14020088512500852424763),(122,16911933499),(124,23576710133417695275835402),(125,8634008573885799260206),(126,9297996768449929895991),(128,9298276019114752237646),(130,139103053766684),(131,8670902060382340440110),(132,36573806464467873592434735),(133,1085454931840057377),(134,11806758473766678151200),(136,932332544107528225),(137,581888338956181413760757661727),(138,64683139704580399163506713),(139,1085460979356147758),(140,53175408126124311449108911534423597103),(146,38884584291486334148847883814657450006),(148,19109822793423367188100046196108943382),(157,119857371906183),(158,62129386946608),(160,53337808909400814550790875937740398607),(161,522480784801194034),(164,5132063720829809803313333203623982),(166,70729798237259824767254574),(167,309521581561526486417727938566),(168,2080555022),(169,581901339336528359999671418926),(170,307045703955184263449752821792),(171,8486322022507198136366),(172,157232310509590),(173,157232310509582),(174,936862535503831086),(175,4888642615820090243465114742415406),(176,93469830922286),(177,136349643227225),(180,3210102802481504583711),(181,1085458779393286190),(184,1441254145809383456),(185,129205167022126),(186,1441218405171699737),(188,10201727009),(192,8486434621845811585070),(193,113809185431598),(195,1558308699163549783),(196,222104838832168),(198,131953543487632),(202,31133049854288144516898848),(203,4612208495361817772064),(204,113812742193227),(205,130868396936808676827742222),(207,31131758528153741401669642),(209,911161350079068966706804547616),(210,517967839459205205),(211,6125540256393235927987932551790632),(212,309519468155217192280496799775),(213,118210050646062),(215,9298240006267967348906),(216,100616522227758),(217,74962293209700666021568558),(218,127004801294382),(219,5030607071604850573657197930536992),(220,9298240006267967332398),(224,1950084479322415121),(225,96768433111086),(226,581900129045392941349270601788),(228,128657491869788),(230,76171477274726773384159287),(231,97318121644078),(233,97318256042030),(234,87421711753262),(236,932356186828955694),(237,1892438),(238,30789479956497),(239,1080977165501472815),(241,616555801459361739932842467463),(243,100063208800287),(248,17531121683048928624328710),(249,932345739991900206),(251,1396207697464320022),(252,8671005642624953622574),(253,1085496717980688557),(254,842267148361449518),(256,1058459725644046382),(257,9335137998015013806219),(258,136895305277523),(259,10604445729),(260,413),(262,963870386419859479),(263,11807033202148497391648),(264,421970241867849670449804223631259066351634),(268,4575283464424284102703),(269,14906410396426915143712),(271,8892380109248801128494),(273,409868250168680467),(277,8892371099300633321518),(278,8560329705973458714759),(289,91282754872004453815599118),(290,8670987639222432776239),(291,4026990624),(292,933974),(293,1058470170803527726),(294,70730204160225929273098286),(295,36574249258400280969076767),(297,13355924648407215857675),(298,8892366574258851520558),(303,1040428282355720238),(304,720663361822449710),(305,517946396431884310),(307,72544035606993245336952879),(313,9335169526511208603694),(315,68727194738743),(316,846779546095403054),(317,6862968009424483991598),(318,765704855117422638),(319,117659958247455),(320,101716235460654),(321,12618117929805699014681),(322,71032730812578761746235438),(323,4027015210),(324,7305734899341093560366),(325,7342856270845887814179475564683371),(327,87420973473838),(329,1085460978416599086),(330,307043890308155370335036063782),(331,6789226075724130082862),(334,7018540703383674711204482638946335),(335,34456636623030742931537938),(337,102816485367922),(338,37783396492986990186684445),(339,842273747645841542),(340,102816350888050),(341,8633913987295756763182),(342,819754100241612915),(343,309521583627836575239909941279),(344,47834259308566),(346,792376532571739135308892430368),(349,20605488388512722941672779171645440028),(351,71032915140374922225860654),(352,9335043393282626437235),(353,11878760480),(354,1441218405239021600),(355,7969808679346279465096),(356,139102986379445),(361,57494912166270017776179875482500857887),(362,936862535235395630),(364,17594266599438),(369,128104447197230),(370,1139543212648005808),(374,68726657867823),(378,8486331036854419349551),(379,8633913992795328143406),(384,126458200187019),(386,8671010148971480932398),(387,842274846687969326),(388,11807051180804623753248),(389,136343468826656),(390,481935193277063238),(391,13872514559911175979064),(396,114363102019718),(397,933942),(398,986391134543888430),(399,8707921672960638025775),(408,842268247806033966),(409,626472622171607639805521715247),(410,9298240006266691870766),(411,1058470171943985198),(420,1058442679187234862),(423,47832447057951),(424,416),(429,1040428280677720110),(430,103367400792108542871592982),(431,71032435610619941236236334),(432,175925887434784),(433,175925887369248),(434,175925618933792),(435,347),(436,70730646913613844368941103),(437,222656742391880),(439,581900130816564151433211117614),(440,9187564045424532250829),(443,11812298798),(444,8633923006042299793455),(447,1062978719843835950),(449,1139539913509019694),(450,91282754466637057448337422),(451,127005807083551),(452,1085494515199189038),(453,932332544577445934),(456,72846304045474638944608302),(458,4746653365566915461945481910894726),(459,9335174030111171772494),(460,9335137998015013806126),(461,1058470171138678830),(464,9335137998013403193390),(466,62871780211568413611057234),(467,428),(468,1085460428459401262),(469,30790016974870),(470,136354945515551),(472,503677388511116232134092336718140674596908),(474,58827831918639),(475,1040445324785672238),(476,4612231017210392829981),(478,963884131992821806),(480,986392234793762862),(482,716156463458951214),(484,932341891231440942),(485,138554169057327),(486,932338592495321134),(487,1080943079433035808),(488,4612231017211802509372),(489,10994750418568285085706),(490,32989040082969),(491,792726452881645614),(495,12685025312),(496,995415378242396298),(497,71031734548761351438811182),(499,13873068568094002561140),(500,1761394),(501,579425459663898571157533876270),(504,932341891030114350),(505,1085496714423746606),(507,71032730817071915744944174),(508,113813212414094),(511,26391433527334),(512,71032878246906565814698030),(513,132503232192558),(514,118205889585269),(515,40047293748989299493529522600487837832),(516,16624648679265192862998538),(518,720663361621123118),(519,130307833077937),(521,1504246261309063238),(522,827014676889565655717609332750),(523,103371201321320822661120055),(524,463918595677175822),(525,2821372338700196846587994318260842733785956384),(526,119860794843279),(527,704545),(528,63779392733266),(529,16644522142),(537,299615645461887276137289482254),(538,131955220938833),(542,1892466),(546,136351656050720),(547,8855274856800871374880),(550,70730204160229230425260170),(553,1116992772810072096),(555,7600878292668978028559),(558,13873086517063852032056),(561,1139527816330846322),(564,62126165450784),(565,63779392602162),(567,132505379938511),(568,1288072927291629590),(571,117655462436947),(575,113252852039711),(577,1135033560404377661),(578,995414279334707350),(580,93700901424897285605965855),(582,936862531476611143),(585,117651435413527),(586,311),(588,1085481323139809415),(592,11585037196439035723821),(594,11142315338119445266446),(596,481918149437308975),(598,74962293209700666021363758),(601,247724370401951767),(602,6490995049958923789829221466472480),(603,851212768387612704),(604,4026925088),(605,15772434571),(610,74962256073004392680521758),(611,623996742056138865518175526967),(613,12766128796983192543319),(615,12766200861180407210071),(616,12766200861180944826483),(617,486447589735653418),(618,2147737622),(622,43433863675935),(623,190221686366290),(625,83568722632727),(626,190221619183690),(627,2147737614),(628,9335169523759611019379),(634,517973337956999210),(636,136351657107488),(641,96723400707168341942788128),(645,1288072926284996619),(646,270246766115545110),(651,36573216047057574356574222),(652,355810211233259542),(657,1499250),(658,15436898419),(659,15705333875),(661,1139540462795317429),(662,1116994972638699552),(667,1139540462795317436),(672,9150666053128802877545),(673,981884784526180409),(681,4612231017210795745367),(683,15053047625036465766440),(684,7464223873909382567510261274902572),(689,1085485721588998279),(692,1693419988130136120),(693,1693419987324829752),(698,1693419988130267192),(703,1657386792527724592),(709,9335133493862006169661),(712,138551015555133),(719,1053944570607689742),(723,792357796619945124310748626976),(724,9335169526510470668403),(728,9150666024530091565088),(729,113652235457531251960594505),(730,9335174029561348718773),(731,1711436585663037532),(732,1657386792527921200),(734,1711436585663037500),(735,1711436585662906428),(736,1117019165787865203),(740,1116992770729697312),(743,9334894775044209459368),(745,1116992773749678110),(748,8855491060922825105507),(758,409872651369660447),(759,463901001410535438),(774,108203325485551235583762470),(775,9150688572223633391731),(777,1139543212648169641),(781,4243215057748501389391),(783,517972787932479526),(787,9335169526508390031475),(793,4027015218),(794,409871001766641678),(795,517972787932512298),(796,63225945612343),(799,12683968544),(801,136349642858551),(803,9298276025714439249980),(806,58830449360938),(808,626472622171535567917967384691),(810,463901001343385614),(816,1139540460647653546),(822,6936818044912748806259),(828,544997684231733304),(830,11806479219253095694365),(832,8486466158039661658246),(834,213308745809960),(836,222652312666118),(837,224851335921670),(838,224853617901608),(840,93700237342093589631852566),(842,3514655),(843,3547451),(844,96723215973965194959642656),(845,14316114619603850887185),(846,50029926801422),(847,1035927973074952234),(848,1053944578527313966),(851,1040445326933418126),(853,3547423),(854,936862535235395729),(855,33853944816841031007174696),(856,220455571390504),(858,3186983),(859,8053899350),(860,3186987),(862,1139544862318362829),(864,9298275992726473170974),(866,7505070978810781986970028349177906),(867,856725237389638850566653927454),(869,3547439),(870,432),(874,463919145969901590),(876,856725237389638863760793460790),(877,3547447),(879,3948067152569081397327),(880,10603462678),(881,9334894774494520754291),(883,1139543212648317098),(884,7600878292671192629279),(888,86871620321313),(889,3547457),(902,579425459774628592790428836040),(903,747788327911460538984306098190),(904,79168595681312),(905,3514703),(908,131951059410991),(909,1657386792527724591),(910,16643465271),(911,1103484175300837491),(914,3514711),(915,13577920657409239015441),(917,13356005721448725102666),(920,1053969871657287846),(921,3514715),(925,1288077325875019807),(926,11437373169657520209951),(932,87421040590881),(933,3449191),(934,13577366650333239574575),(935,8855378505021028368545),(937,62126433763345),(941,32438814507037),(942,128658296430691),(945,132503030833198),(950,7504798598752878679705123849388081),(952,7261682063565781206096727329161263),(953,1761334),(955,990463861641951598581708652594),(957,3416427),(959,517972784979566639),(962,420),(964,1824024375511933004),(967,11806974655894640771104),(968,995414828620832910),(972,563016481593065532),(976,96723216005511288709308448),(984,481935743771099215),(998,136351656902713),(1006,3481963),(1019,138550948626493),(1059,13577938677313427013679),(1062,9664077871),(1096,8486322015906839584791),(1102,3383583),(1105,136354877808745),(1109,3449209),(1112,119311441690777),(1115,13872496542763753201752),(1118,96768432947246),(1119,68722698215453),(1122,1116994974383554617),(1126,3481959),(1129,3758489632),(1132,33853944816850376856010792),(1135,544997684231667760),(1137,157240766234638),(1138,891425031574052344718489616454),(1141,11142297321521979711530),(1142,1441214006924009504),(1148,1085481319381712967),(1151,1414193508939948087),(1152,11142315338119512449038),(1153,10604380193),(1154,1396182408629731366),(1155,70730204160208885702017159),(1158,139104596893867),(1161,7490080713748104462364),(1164,1139543212648317130),(1167,3449143),(1168,4612208486565724749856),(1175,87421711696006),(1176,10671595654),(1177,3481903),(1178,3449203),(1180,2040035),(1182,113810124955694),(1185,14698143878),(1192,963870386419851398),(1196,3416445),(1197,16644489273),(1199,12550660230),(1200,1441220604195176480),(1201,3383631),(1202,3416411),(1204,1441214007192444960),(1208,1117024661197946937),(1211,7383589410300383433029353218596896),(1212,8486484121853924925523),(1214,1035930179346415677),(1215,13208413754460270542886),(1217,8633787858466026315806),(1219,2213825479221526577166),(1220,819742001720664094),(1224,3481969),(1225,138553096110173),(1228,93469629595694),(1231,1499256),(1232,1859767),(1233,1040445877024571527),(1236,8634058125027579117706),(1237,983094),(1242,139100906021032),(1244,1058448727910498350),(1245,1441220603993653277),(1246,96768164479022),(1249,2039894),(1253,120407194681478),(1255,8855364983772758269967),(1259,1918659564040838266886),(1260,32340684347767820887670790),(1261,1117021357562339383),(1262,1139539913509298381),(1265,100615985488010),(1271,2039922),(1272,63225878470698),(1273,172631714652210),(1274,13208332681418425950255),(1275,72846451619424479909306545),(1277,932333094467453063),(1278,1085495068377948360),(1279,10470162465),(1280,1058448728581586990),(1281,114363102478471),(1285,13208413754460270772294),(1293,63228093358167),(1295,424),(1297,11806425144171730042905),(1299,36573880323514957748928556),(1301,66524144861216),(1303,886401642377635721902182555727),(1307,224858516987944),(1308,896304297448423559),(1312,119859250954375),(1313,1072104436920664117441204715567),(1317,225331384349031170608812253199),(1321,7261716728910819167369514036420638),(1331,932345738918355079),(1335,11437373171306787553299),(1337,68723436552224),(1339,10470228001),(1340,8634112156672665083962),(1343,37480832969660159670714408),(1344,8634112154473641828406),(1346,132506990485703),(1350,91277847448039477437923375),(1353,198465338834984),(1366,136903761952921),(1368,1441220604195110944),(1369,1139547609687875765),(1388,13208413748962376736809),(1390,13577348635934797389871),(1413,824246703410585742),(1419,1441220608355901472),(1420,213308745850927),(1421,562982392235900960),(1422,222104838873135),(1428,124807925784691),(1431,8670987648019868237962),(1435,1049465169229701254),(1437,103366643761299),(1451,6125438744705404038538038238920710),(1453,114912857038895),(1459,164380478373928),(1461,1085495067438088337),(1462,11437499272096421175334),(1476,126456051392551),(1478,10470006845),(1479,16912711741),(1487,102816753819818),(1489,87421443252359),(1495,128655344107691),(1507,1139540462124204220),(1513,121510599188622),(1517,1139544862318485692),(1522,13355929156955920621615),(1524,1058466322915647630),(1528,136349643120727),(1529,136353804386393),(1531,8634058125027780444298),(1537,13208386729564038815782),(1545,9298276032309361516649),(1547,1085481323139948679),(1558,981871590655582346),(1565,842273747646120104),(1567,65893947393870761792094364),(1571,8486430102296889712670),(1572,11437499272096421175318),(1574,119860592730187),(1576,11437373169657520111647),(1583,824256598410469415),(1594,747805852612901954708832616486),(1596,12550643846),(1609,1139539912234213546),(1617,1751930493697449994),(1627,563012079788089376),(1628,891425031574052344718489354278),(1631,1823983689688825871),(1636,129207784521867),(1640,111829881547431942942285874),(1642,1139543212715114672),(1646,936862535235256395),(1648,1010267275345448851108805279782),(1655,3288653839),(1660,1121528812259319953),(1663,62126433886240),(1673,544997681010171936),(1676,109411734719758510718410799),(1677,111829881506892948957519927),(1682,108203104088588605979025455),(1683,9150639005135377129515),(1689,824246703410520199),(1697,1360149213027319846),(1698,1499222),(1702,76473708761179823164465352),(1706,109412029908202684592807978),(1708,1085481322938507406),(1712,11437526324480443850790),(1718,837755302798901281),(1721,10604478497),(1730,138554573144173),(1734,76473708761182573486997692),(1737,10469482555),(1742,238046415151118),(1758,1558308699096408138),(1760,9150638968851158327395),(1761,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c41ac823b0335 0x1b6c0738b6d0c66 0xa6420f86cd0756 0x17c070c82d01ab) (w 0x18ca099c2f3018e 0x20dc14c80d506ae 0x31e02f80c70266 0x82437585030611)) (q (w 0x4ce0638873105a 0x17c45ed8327062d 0x1e1434b89350bca 0x11c28d82990d9a) (w 0x31e063882d00be 0x224a09fc2f301a9 0x1b3434b813f13e6 0x17c41680c70532))) (q (q (w 0x17e019843d0266 0x17a063c2650b71 0x108a019c0330c2a 0xd3c427405f816e) (w 0xcbc31940b78c2e 0x21d4058809e8267 0xa6468d885d04ee 0x21b4435882d0a3a)) (q (w 0x1e1449a805f083e 0x2b4489405f8066 0x7644be832d09d6 0x24090802b0c72) (w 0x136400382ab025e 0xa640198785126a 0x27c2056c93d0816 0x2b4058c3eb03c2)))) (q (q (q (w 0x27a056c03305a2 0x27e3c289350532 0x83a057c0af10f9 0x2bc28e809f0a0e) (w 0x82437582d110da 0x1db209fc033105a 0x4140b8875b05d6 0x21bc3ae809f0a0e)) (q (w 0x824375813f0c52 0xcc3c289350532 0x275a04fc82d0c96 0x68405e826b0652) (w 0x2db462488d3048e 0x1bac00d86cd0db6 0x21bc41f82530412 0x2bc28e85e912b6))) (q (q (w 0x1e1449a82d110da 0x2be14c83510ef6 0x21ac42e8cd11385 0x2b404f80af10da) (w 0x17c0198785126a 0x3f204fc82d0532 0x27c416805f0242 0xcc16880b0815b)) (q (w 0x2be056882d00be 0x2b4057828b00fd 0xd443bd882d013e 0x364131407f8066) (w 0x4bc147809f82ca 0x59c04f40ad82ce 0x22c21a8414813f 0x1c4c362809f00ce))))) (q (q (q (q (w 0x1443c28935074e 0x20b402980ad0532 0xb4402f807f02ce 0x176443c40538066) (w 0x1fe30b849280bf 0x2764358829b0eed 0x350c1098083015b 0x15344b482eb0486)) (q (w 0x20cc223819d0a92 0x20bc53c87711062 0x1b2c10486eb05a2 0x1e1449a874b0d9a) (w 0x2202057c0530066 0x18a4019805301e2 0x14c4408d13110a 0xd545b640b18066))) (q (q (w 0xa64254819d151a 0x2bc3bf80b081e3 0x1082057c64b00a6 0x129c4ec85e9056e) (w 0x153407780e71a86 0x20cc092819d13ea 0x20bc53c87711062 0x1d2c36686cb05a2)) (q (w 0x14c0198785126a 0x20417981188163 0x824375888110ee 0x1b3434b86db0d96) (w 0x14c0198785126a 0x2bc20f80b10c96 0x2bc20f80b10efe 0x1094415408180a6)))) (q (q (q (w 0xeec208842d00ce 0x1cac3a6824306ea 0x20cc41c819d13ea 0x1dbc4178a791062) (w 0x1d2c36686cb0412 0xcc1a8877b0f0a 0x222057c08100a6 0x22614c81eb01e2)) (q (w 0xa6404489f3110d 0x1a5c0298081015e 0xcc36686cb0db6 0x1fec02181da80a7) (w 0x14c16883ad118a 0x185402940439066 0x7543fa40438086 0xc2c32185d3065a))) (q (q (w 0x24417982d1075a 0x10c30a80818a52 0xeb4401404380a6 0x14e029861500a6) (w 0x2260458749051d 0x20b4029809f813e 0x1dfc43640438086 0x10e021882d0066)) (q (w 0x1dbc2ac405393de 0x33fc10482eb067e 0x2be689826508d2 0x364058c1f70d41) (w 0x20b40db887281e3 0x3f643780430c96 0x1b3436d82f30161 0x2240b280d90066)))))) (q (q (q (q (q (w 0x21cc000880302ce 0x99434f40b181fa 0x2c40f582d1020b 0x466019886d105a) (w 0x222c08483591519 0x21b4058811910f2 0x1b3436580fd083e 0x10c21e8033105a)) (q (w 0x304c0aa405380a6 0x10c26381cd12c2 0xb4410486eb0b4e 0x10f4029882d0066) (w 0x3c40b240b18086 0x200c26380f18112 0x1b3436d816705a2 0xcc02980010162))) (q (q (w 0x59c01980f08163 0x21bc451884681e3 0x14c05882090ede 0x27bc021843d0066) (w 0x7c35640438086 0x13a00fcb6b0886 0x28ac029c19304ae 0x1ba058c033120a)) (q (w 0x221443e851d0762 0x16ec185832b0162 0x1b3436d805b0c96 0x24d41a8877b0e96) (w 0xcc41682990f0a 0x20b404f80810086 0x5ec20340818846 0x16bc08e80090faa)))) (q (q (q (w 0x2cdc01381d10ba2 0x13c17b81930376 0x1b6c193825708c6 0xcc36682471456) (w 0xfa4427843d00b6 0xb4402180810846 0x9e296887305e6 0x2240b28baf02ad)) (q (w 0x9c0b38803087a 0x402d803305a2 0x27c2013c0810086 0x20b45b6804f846a) (w 0x9c51586cd0db6 0x23400f408185e6 0x108c3de805d02fa 0x10c01382f303ba))) (q (q (w 0x1d200fca2b04ae 0x20fc58c84a514de 0xfa4427886d1712 0x28ac01982d1003e) (w 0xca436686db0d96 0x91c0138081105a 0x5c4040843d05e6 0x21cc17982090dd6)) (q (w 0x107c084886a803f 0x1741ac869e80bb 0x21b441681eb05a2 0x1760138033003e) (w 0x17441680d50879 0x21cc013801f05e6 0x9e549855a803f 0x1760f2825911d5))))) (q (q (q (q (w 0x1dec048806f10d9 0xcc436406f86a2 0x20625083b080eb 0x1b3434b851d008a) (w 0x1e1449a82990e96 0x1bc03a886b05de 0x192c2dd80331006 0x20b400f80430c52)) (q (w 0x2db402988d2808b 0x1b3436d805b0066 0x5c04040538086 0x1d2c36686970a3a) (w 0x24d414c83510ef6 0x23fa00bc2ef0f0a 0x5c3eb81d512fa 0x1a5c314864b0b76))) (q (q (w 0xbc4021801f0d9a 0x20b4022807500a6 0x7c30a801f13de 0x2db402788d2808b) (w 0x20b402286cd0db6 0x14e1da8876809f 0x213c0ca8355062d 0xa6436686970c2e)) (q (w 0xcc14c804f00a6 0x27bc022801f105a 0x11600f8615003e 0x27a027c05d0761) (w 0x1b6c39e880301c2 0xa64022841f0d9a 0x5c4354045905a 0x10c2dd882d008a)))) (q (q (q (w 0x21b400f86290c96 0x185400f89ef0066 0x27f435e4017803e 0x3d4185401f86da) (w 0x21d2021c017105a 0x20b414c80170266 0x10a029c9ef008b 0x3c2021c04513de)) (q (w 0x1b3436d88030e3a 0x21d2021c0010086 0x5c416804305da 0x5e029803310da) (w 0x2a2019ca370aad 0x1c7c0d882970592 0x51c08d86670012 0x10e49e8165028a))) (q (q (w 0x2fa434080ab03e5 0x41c0b283d9013a 0xd9c6de4045927a 0x14e340885d0776) (w 0x213c02180451482 0xe6c4ee83830c4a 0x207c083893d0a4a 0x207a021c423002e)) (q (w 0x6340544045802e 0x240d881f304f6 0x24f40b2817d0236 0x1743fb864680bb) (w 0x200c19a8045020e 0x149400080430082 0x7641ed80568083 0x14bc0c983750556))))))) (q (q (q (q (q (q (w 0x1d7443688a30c1a 0x24f4437886b10e6 0x1043c2874b0846 0x10e00b831a8083) (w 0x188c02240418082 0x112020c04100af 0x106020805d8c32 0x592037c0071395)) (q (w 0xc040a64075820e 0x1d2040c05102ce 0xe544d44075927a 0x11430c84228123) (w 0x95c25b8d8c813b 0x12b4416843f03c2 0x1142d281490dce 0x10404e893d0a4a))) (q (q (w 0x3ec029884e813f 0x1bc49e80538c4a 0x274022809f01f6 0x2a60af8040813f) (w 0x21d442e82a50fd5 0x154004811b10e6 0x274054882d109e 0xe9202ac09f0a4a)) (q (w 0xa2443489f708b2 0x7845f9803f1636 0x29044cc82570716 0x7cc60b816b0752) (w 0x213c41680550362 0x27c054893d0082 0x1894022809d0a4a 0x1bc029403f808a)))) (q (q (q (w 0x24f4022803f01f6 0x148c0228619013a 0xfe0228623008a 0x1060b380751005) (w 0x207c02080810845 0x188c0008017007e 0x207c30c8017103e 0x32dc0d1403f802e)) (q (w 0x20b4437886b0083 0xfc2b882090ede 0x2e40cf405390e6 0x278c4fd811080ab) (w 0x2d4022806f82ce 0x14e02980510846 0x7ac31b842d0919 0x21b413288df1416))) (q (q (w 0x21bc439886b0eba 0x1e143a58053105a 0x10443b4075807e 0x8243b788311102) (w 0x20bc02a80088083 0xae4109890103da 0x349c03183cf0082 0x24c3878719047e)) (q (w 0x14c03a8067011a 0xfc36686cb0846 0x11a462f8d428083 0x10404c807480ab) (w 0x10602285230846 0x1d6033808d0709 0x1faa040c9311ad9 0x1841968009023a))))) (q (q (q (q (w 0x59458580ff0102 0x4401886d02ce 0x14c0228041007e 0x5dc08d87e280c3) (w 0x24c03a87b70012 0x1b2c4368061011a 0x14c02088030d9a 0x200c533803f0002)) (q (w 0x4022804102ce 0xeec31b85228003 0xbec12c88d88083 0x2ac458b80f30f32) (w 0x14e43a832f12c2 0x15c42dd85250666 0xfc291806190e6 0x410487970dd6))) (q (q (w 0x1a0203ac045105a 0x21ac0f586250082 0x11403a882d10da 0x21342cf4041807e) (w 0x104033808d0103 0x10601f80750846 0xbe419580cf07fd 0x12e40f583b500d2)) (q (w 0x21b43de80810e22 0x42218b5b10d6 0x1a6416803f00ea 0xac0908d930569) (w 0x1a4501842907ca 0x40c60b85231a9a 0xc00084230132 0x1a5c10486eb0082)))) (q (q (q (w 0x20b402280750d9a 0x1d441683cb10e6 0xc040374001807e 0x4028881f0846) (w 0xfd44bb4001802e 0x179431680c7027a 0xc4c3a2876b0a3e 0x1b2c49a81a70d1a)) (q (w 0xcac17d86eb0ede 0x82436687850652 0xe1328cff08d2 0x17402286230001) (w 0x102c1b883968003 0xfe07b83c48057 0x15aa020c0170ee5 0xfc5f887d505fa))) (q (q (w 0x21cc39388a30f7a 0x5c40f8623007f 0x8243c5876f107e 0x2744378041109e) (w 0xa020c05d0002 0x3dc0bd8a4301b6 0x99440f82fd0faa 0x1dbc23486cd196e)) (q (w 0x33fc19687eb0412 0x104416886f1356 0x3512001c09d002e 0x8244c8878b007e) (w 0x20fc00b881f143e 0xc021403f8002 0x106081840c8007 0x8840c7860f1219)))))) (q (q (q (q (q (w 0xbd2021c587063e 0x1174004818b05d2 0x163c02184bb063e 0x8243b7878b15ba) (w 0x21cc00b881f0a4a 0xfc291886b1146 0x207c21181671a66 0x10ca021c0170006)) (q (w 0x2c2c033808904ca 0x5e4439886b086a 0x107c0b38001107e 0x1a600b8003103e) (w 0x36407b80df0fa9 0x1b341bd82651486 0x20fc439886b007e 0x1a4021882d10da))) (q (q (w 0x5c40f841f02ce 0xe00180010846 0xa01fc1e1165d 0x21bc00b881f0c46) (w 0xe00b881f0c32 0x3043fb82871059 0xd24004811b025e 0x45c0f085250002)) (q (w 0x22c4de80450362 0x10e0018059013a 0xc13983770415 0x26f40d8894280d3) (w 0x274001808b00b2 0x1a449887f70c8e 0x26f402281b10086 0x27408b808b00b2)))) (q (q (q (w 0x14ac0c840438006 0x30448c80731b86 0xc00082730b4a 0x9a435785bc80d3) (w 0x13f42f98b1705f6 0x5c43de83630772 0x20b443987eb10ea 0x16ec10486eb0f2e)) (q (w 0x1be0ea87f70006 0x1f5419785f30229 0x1894416887310ea 0x15c4034806f008a) (w 0x1a604e80430a4a 0xbec34d86b50025 0x5c443687bd065a 0x20fc43987eb10d6))) (q (q (w 0x5c312884f105a 0x287c46682090dd6 0x4e02281d50002 0x1f5420d81750fd5) (w 0xc2d4882d10e6 0x410486eb008a 0x27402180690026 0x70c2c781b280df)) (q (w 0x234c0f0857b04ae 0x21b417e8d550786 0x21ac3ae87d510ba 0x4c037883f10e6) (w 0x27402180450006 0x1a40008a1f0fba 0x862009c0690072 0x14c439403985f2))))) (q (q (q (q (w 0x1bac00185bb105a 0x15c402382090f2e 0x10e00985250006 0x1fac0b880390eb5) (w 0x11e416864b0242 0x16cc58e847906d5 0x29cc19785bf0bc6 0x11c43a80e50be6)) (q (w 0x2f940f58581077e 0x21cc435875d10da 0x1e2c375882d107e 0x1f7446682090f2e) (w 0x43c28935143e 0x10e04e80130086 0x1843ae8d1910d9 0xc416883f10ba))) (q (q (w 0x1f7410487970dd6 0x4c0218001143e 0x104498401380ae 0x59c04e8017103e) (w 0x27408580028083 0x202001c0130082 0x21ac20c83bb048a 0x19c0048085107e)) (q (w 0x107c0b38b0b023a 0x5c40f80010236 0x34cc49740418a4a 0x102021c16702f2) (w 0x27408d804300ae 0x5c009881f0006 0xeec122886c8083 0x21ac20c89430996)))) (q (q (q (w 0x441f841f0a4a 0x13403389ff1a66 0x207c0b38a771616 0xe9c3998057002e) (w 0x1040018013013a 0x6022852300ba 0x13ac16040038622 0x1bac4ad878e8027)) (q (w 0x4ac6b980010412 0x35cc25c40178002 0xc9c1e0812b04ae 0x1060008173064a) (w 0x35c09b809b0011 0x40b9818107b2 0x15fc0e784348087 0x824020876f1876))) (q (q (w 0xf64000825710de 0x16341c1858f0386 0x14941bf83f70372 0x148c000801702e6) (w 0x148c0214017802e 0x41ec824b0a4a 0x206439d87fc8083 0x409b80128087)) (q (w 0x2413e81908027 0x40b98413086a 0x311c4488158808b 0x258c021804506f6) (w 0x95c1b186eb113a 0xc9c1a283c1026e 0x185c4278013064a 0xe0c09583bb1ae6)))))))) (q (q (q (q (q (q (q (w 0x14940dc83370b1a 0x4020801702e6 0x5c30c801713de 0xfbc19c8a7e8027) (w 0x200bc33d0c9a 0x162c16240418256 0x1bac40f887307ce 0x4c021c2090f16)) (q (w 0x35ca022c0010166 0x11602280478082 0x4ac6b986e30085 0x10e00980450002) (w 0x221c2a089db061d 0x8243c58823110a 0x21ac6c284f4808b 0x120a029c1e1008a))) (q (q (w 0x4ac1e681930c1a 0x1bac25a83271676 0x11450f88cd0412 0x144009805310e6) (w 0x15e00080430b82 0x14402b89710219 0x14c10486eb0b82 0x14600080430026)) (q (w 0x1bac25a812b171d 0x14e00080450412 0x107c41f8a2f10d5 0x11450f88cd00a6) (w 0x10c028886f10e6 0xa8400040438026 0x1461518000808b 0x2029c3450001)))) (q (q (q (w 0x5cc00040578686 0x18609c800080bb 0x2034c1370001 0x4c4000406f826a) (w 0x1d6093800080e7 0x2040c11f0001 0x48c0004085825a 0x22e19280008113)) (q (w 0x7d2046c34b0001 0x2cc00040938006 0x27e1548000813b 0x2054c3470001) (w 0x257c00040ab8642 0x2ce55980008163 0x7c205acb3b0001 0x9e400040c78006))) (q (q (w 0x3561428000819f 0x206bc9b90001 0x30ec00040df973e 0x39661f800081c3) (w 0x2078c00318e9 0xc7400040f3860e 0x3de4da800081eb 0x207dc3310001)) (q (w 0x43400040fd98f2 0x40e1af800081ff 0x2083c66d0001 0x1984000410986de) (w 0x4361bc80008217 0x2088c3990001 0x32c00041158742 0x45e3c780008197))))) (q (q (q (q (w 0x208cc3c10001 0x7ec000411b9402 0x47e3718000823b 0x2064c0c90001) (w 0x604000412187c6 0x4960dc80008247 0x2011c0230001 0xc1400040218042)) (q (w 0x4ae0fe8000824f 0x2096c00307a5 0xafc000412f84aa 0x4ce0d580008263) (w 0x204bc0970001 0x10040004135854e 0x4e62c88000826f 0x209ec2030001))) (q (q (w 0xc04a413f8b9e 0x60898000812b 0xa7a089c0030421 0x1ec40f40038006) (w 0x10c03dc6cd0d56 0x5840c84043808e 0x20943a987b4828b 0x2f454085e8828f)) (q (w 0x200a0a4c0e30176 0x10e021814d83ce 0x10a0aac1cf07ad 0x18940114043808e) (w 0x5665178d4482af 0x55c0afc0690011 0x18943ff4161800e 0x20fc0ac886c82df)))) (q (q (q (w 0x287c466887310d6 0x10c0b0852310de 0x4e02186190026 0x91a021cdc30791) (w 0x19445c7815992b6 0x26c02184990322 0x56a021c013025e 0xd9451585d300da)) (q (w 0x5a036c25700b2 0x1fac27a89bb15b2 0x21b44ad875d02b2 0x233440f887310d6) (w 0x1041048a1f0dd6 0x1740f080130b76 0x370443e4017829a 0xc9c1618118829b))) (q (q (w 0xf7c07a41198116 0x1b440f4161802e 0x8241d386eb0d2a 0x3d40b080090086) (w 0x4c020806100d2 0x100c45e4043802e 0x10c08c8051013e 0x1ec0238013002e)) (q (w 0x19c4714017808e 0x22f409581b1137a 0x1b3435580411ae6 0x1b82021c01700d2) (w 0x234c17482e701b2 0x95c0208d7303a6 0x10c6e1876301c2 0x1d8c09f80170026)))))) (q (q (q (q (q (w 0x4c00b80431b86 0x200c45f87ea8027 0x10c12b801310ea 0x241c1f840138082) (w 0xaf44eb40178136 0x4428582230036 0x21ac439881f02b2 0x4636686ab0de6)) (q (w 0x1fe2021c4bb01a9 0xb04045406d9456 0xe3407b848507d2 0x4dc06588b1000a) (w 0x25fa03dc05d1926 0x256c1ba88d319de 0x213c033807b1352 0x233406c80ed02b6))) (q (q (w 0x287c06e84d50d56 0x200c40f80130d9a 0x1ee091886b10e6 0x3b4427840507cd) (w 0x21d410484d50f16 0x200c437881f00f6 0x37c087407b90e6 0xb1a04fc05d0042)) (q (w 0x26a433c8029097e 0x5540c880d1013e 0x3f40c180fb005e 0x81c6b9890312b6) (w 0x48c03d816710e6 0xa6009886b10de 0xd941f3826b0021 0x8244ad86f30f16)))) (q (q (q (w 0x21bc4368c4d0d9a 0x35a008c83f10ba 0x56c29880670326 0x1b3450f86ab119a) (w 0x21ac00880430a36 0x642008c86f1146 0x32c045852500a2 0xbe02e804303f2)) (q (w 0x21b4626824f0575 0x3f40468087005e 0x192c6b9890302da 0x20fc42e886b1006) (w 0x93c007402f883e 0x107c0178875055e 0x2174014883f0022 0x200c439886b1146))) (q (q (w 0x51a007c01310de 0x10a008c2d901da 0x1d4447240299272 0x3f2017cca301f2) (w 0x252028cc2d0042 0x78c0a2407b8446 0x1740c18201026e 0x2dc007409f83f2)) (q (w 0x240a068c803103e 0x3c1038d73013e 0x3c01480d102ce 0x81415840298026) (w 0x48c0c189a906ea 0x10bc525409f883e 0x1b5420c85ed073e 0x27c41f8c4d0dbe))))) (q (q (q (q (w 0x3b4014886d1206 0x21ac42e80d1083e 0x3c40f886f1006 0x1074309400f8026) (w 0x4540858191028a 0x922014c05d0b4a 0x13cc51340018002 0x22ac2db857509ee)) (q (w 0x1bbc19f833b12b2 0x256c08b81970dda 0x14942c385f30b1e 0x4bc014887510d6) (w 0x27e02e887310ba 0x207c04f895b0001 0x1a8c4b28dbc8003 0x163442783bb0e76))) (q (q (w 0x44f789390c2e 0x17440f880310ba 0x10a000c013001e 0x21c07e409f8a4a) (w 0x3466b989030526 0x6007805d0002 0x12fc40f800b109d 0x200c02589ef0c2e)) (q (w 0x1cf4427400b8816 0x2e427a800307d2 0x33540f080090b1e 0x95c13680ff002e) (w 0xc9c10b86f30db6 0x1ef40ac86cd1456 0x21ac439895b10da 0x4c005881f1006)))) (q (q (q (w 0x3c000808f0246 0x2e033869c8007 0x28ac12b80170271 0x207c091887302b2) (w 0xc40f8803016e 0x23c48180010026 0x6a443a4003801e 0x44c2c780ed19aa)) (q (w 0x85c0638d5509a6 0x28ac01a850b04ae 0x88c35586db0fba 0x1b3450f895b064e) (w 0x21b44398159189a 0x200c435885d107e 0xc0078013103e 0x313403d400f8002))) (q (q (w 0x21b43ae850b006a 0x207c401885d107e 0x1b3450f86ab0fba 0xc009800f13de) (w 0xa74439400f8002 0x1c94399835d13de 0x200c1d380ed0e26 0x21b4435885d107e)) (q (w 0xc007841f103e 0x32a000c0130002 0x49407b869d00ce 0x11dc0e240038a4a) (w 0x44443a89930c4a 0x22c6b983270006 0x55c1cd813501fa 0x200c292805d0002))))))) (q (q (q (q (q (q (w 0x1494021801310ba 0xe00085230026 0x21740ab800b0121 0x35ca005c625077a) (w 0x200c005800f81fa 0x4009800302ae 0x1e41be86348017 0x107c111850b012a)) (q (w 0x1d74626883f049e 0x21ac42e886d10e6 0x287c35587dd1006 0x4c001800b0d9a) (w 0x430c80010a46 0x93451c80908003 0xe099893d0246 0x45a005c06f0001))) (q (q (w 0x13e445e401385e6 0xd6000805d010a 0x1c341f283fd0cd1 0x24f45fb813302ba) (w 0x1e42078bc680f3 0x24f4048801717ee 0x13e400b40798266 0x4cc49e81230122)) (q (w 0x5e01a800b0002 0x1ef41418ba30fa9 0xe9c05187250162 0x21b441f895b06f6) (w 0x207c435885d10e6 0x2c0008133109e 0x54a00bc035002e 0x24f40b280030042)))) (q (q (q (w 0x1f5413080b08007 0xe9c1bd87250506 0x21ac4398003107e 0x2c00b8167103e) (w 0x5e0008133109e 0x1082010c1570161 0x116430d852f0c56 0x287c291851d119a)) (q (w 0x21ac1bd885d10da 0x21cc41f8103109e 0x4099800b0042 0x1cc03c4017802e) (w 0x1d3c16a40218002 0x32c08d80370706 0x8201ac93d0242 0x5c01a83eb0156))) (q (q (w 0xe00080030246 0x149400189931435 0x20442e8133109e 0x5c4f780010016) (w 0xe7c0d280a48007 0x1ec439980ef01ce 0xe9c3ae82b1061a 0x27c22c861b10da)) (q (w 0x20fc1bd885d103e 0x2c00189ef10d6 0x5c0008133109e 0x1312000c0170c32) (w 0x19c0c180038022 0x20a41e888248017 0x1b2008c8271046 0x7440e1401784ae))))) (q (q (q (q (w 0x6341a9402183ae 0x56c39d8456806b 0x6400e80d6806f 0x1f7c1a082468033) (w 0x764068989101e 0x64408781cf0de1 0x15c0a580a901e6 0x18fc045406d82ce)) (q (w 0x56c00684d480f3 0x2662006c3a70d2a 0xe9c34a815b00ce 0xebc171856e80f7) (w 0xe3c04d84290a8a 0x122440f4091836a 0x43c1068986812b 0x70a04fc803030a))) (q (q (w 0x87c21440a38a7e 0x6d41c7809b0a8a 0x3b4179850c8137 0x2a62af822c814b) (w 0x29642780a5103d 0x1b043ef84fb1241 0x2de2e98801101e 0x31e40086c10285)) (q (w 0x35600083871005 0x200440784fb1435 0x37e310800081bb 0x24409580891ae5) (w 0x24602e85270002 0x1ccc20f8047099d 0x35404880e1874e 0x1ba400e409180ba)))) (q (q (q (w 0x213c1c881910ca2 0x188404d80a902d6 0x104034812b036a 0x149c055809d0002) (w 0xb2200ec09100ba 0xec22c84df09e2 0x34c4b2816310ba 0x1cec07686a30d4a)) (q (w 0x200c4278529103e 0x2741158191011e 0x22400e862112a2 0x149c04d812b0186) (w 0xee000809100ba 0x1a8c4b2818710b9 0x213c4c9881f0e76 0x4ac044803b1006))) (q (q (w 0x149c000809b0c42 0xee00e809100ba 0x1b1a047c3870001 0x1884427808f06ce) (w 0x7402e808f8002 0xd6c095401d8076 0x35cc481808900b2 0x760008091003a)) (q (w 0x3640ad80670059 0xb61d384d50d2a 0x76000801d0879 0xee03480610011) (w 0x2412b80c3013d 0x60c12f82810042 0x5140c88067009a 0x47c07e832700a6)))))) (q (q (q (q (q (w 0x7400083b712a2 0xf34594842a8043 0x42405a80c901ca 0x1343108020809b) (w 0x41db803b01fa 0x89c01a4021803a 0x14fc4cc81c30306 0x3f40268021035e)) (q (w 0x7400083b70076 0x207c28b88028043 0x41c3108327109e 0x19c09380f5031a) (w 0x740da899910e6 0x41a01ac03b0002 0x284065405d831a 0x35a048c25f039e))) (q (q (w 0x276064809b8a7e 0x3f401a804301ee 0x400e80210122 0x2dc29f807a8123) (w 0x3f401a8043064e 0x244000801d0042 0x7400080fd013a 0x8601080350086)) (q (w 0xa02ec08d00b9 0xb40634003864e 0x174001808b051a 0x19c0128621109e) (w 0x4ec00c88bd1332 0x840028127036a 0xe00e8001006a 0x1ff2002c3b70011)))) (q (q (q (w 0x21c13f8731019a 0x6d43108999004a 0x14104876f0012 0x1a403080f504ae) (w 0x86001801d0002 0x47c029800b0289 0x2e1938621109e 0x1604480750009)) (q (w 0x443f5834f01b9 0x188442783270016 0x33c1c380168017 0x84002800b10e6) (w 0x2e000801d0006 0xe9c399869505a5 0x174c07f40118002 0x1bcc010801d0022))) (q (q (w 0xe001800b0d9a 0x2005c11f0051 0x29405b4005800a 0x140268011864e) (w 0x21cc01d800b01be 0x400e8003076e 0x16940858190800b 0x1bac19383628017)) (q (w 0xa3404a4017913a 0x1a9448f80170116 0x18844278803006e 0xc07a825700b2) (w 0x1400bc001003a 0x2e08f800a8043 0x1401080a30085 0x26a012c001003a))))) (q (q (q (q (w 0x10c01280590142 0xc00080050042 0xdc00987f8804b 0x29c3be86f30d56) (w 0x213c02b808b051a 0xfcc43986210322 0x9409381b50276 0x84021851b0016)) (q (w 0x740018389000a 0xedc01d40058002 0x14c0c8400b8002 0x172c18c4013819e) (w 0x100c029810b016a 0xedc1c4811f0026 0x1a9c4cc40138002 0x3f400880c901ca))) (q (q (w 0x21cc00580130c42 0x400e8003076e 0x23a005c0170007 0xe0058003000a) (w 0x7400083b7001d 0x1b408340058006 0x4c40288019031a 0x22403a80fd117a)) (q (w 0x746b980010082 0xc00280e10006 0x10f400e800301a2 0x185400086230002) (w 0x25c21e40038002 0x21d45c68646800b 0xc00280008017 0xe5b380f08003)))) (q (q (q (w 0x2d9c09640058426 0x12cc26a400f842a 0x24a008c26507fe 0xbac16d40138d72) (w 0xa6c65f40178522 0x664428b1d120a 0x6400ec2950c3d 0x287c499865511d6)) (q (w 0x663c2891f002e 0x28ac109814d0761 0x139c11b88d30972 0x287c46685bb0032) (w 0xd8200cc785126a 0x13a419384b90072 0x13d4326858f07de 0x8610486eb0c96))) (q (q (w 0x210a012c23b1b39 0xa63e0819119f2 0x195403e806b003a 0x1474027402d833a) (w 0x1ac11b802911a6 0x16ec01684e700fa 0x287c46689330c52 0x1462014c785126a)) (q (w 0x1efc67c884100fe 0x16c01481910382 0xa640f86cd0c96 0xb7c0388ca31631) (w 0xbcc515815b002e 0x247c1d386951126 0xca016c19d0f0a 0xb142ba85690746))))))))) (q (q (q (q (q (q (q (w 0xce17986eb0f16 0x7b40f284090251 0x147430f8ad9052a 0x358450f88cd110e) (w 0xd63c2891f033a 0x71c0f6868b19c1 0x17bc32a814901d2 0x14c43c2893505b2)) (q (w 0xde50f88cd033a 0x1e1449a8149029d 0xbcc16f84e700ee 0x6743c2891f006a) (w 0x1f46ac8848806b 0xdc3e3837500ce 0x534442806513ea 0x287c46685bb006a))) (q (q (w 0x67403f82e0806b 0xde0008785123e 0xe741c081cb18a1 0x6744fa85311972) (w 0xee15889c28073 0x1ac4208cf90f7d 0x23e401d404180fa 0xe428e85e10f82)) (q (w 0x32fc34587550e06 0x16ec03f80370536 0x247c50f88cd0c52 0x1f403b80670f0a) (w 0xde000806b00e2 0x187c1ce802f09a9 0xdc421851d1a4a 0x674273807d00e2)))) (q (q (q (w 0x287c46686290b76 0x794013402f8002 0x9e2f78655038e 0x350a009c0130d09) (w 0x33fc47682ef000a 0xe7407c400584ca 0x137407c8128806f 0x34941ce81ed0a9a)) (q (w 0x67430f8a1f119a 0xe403880128073 0xbbc6a184e70426 0x8243758cff11da) (w 0x4e0ce8a1f1266 0xdd42168cdd0c99 0x183450588df0476 0xe60338a1f119a))) (q (q (w 0xee50f8933047d 0x3c2001c33f0005 0x1e4402540438d7e 0x25e40b4404d8166) (w 0x32fc0a0821a809f 0x3f405c87ed0906 0x13c42785630012 0x2fa4214885f06ea)) (q (w 0x19c03587bf0886 0x16ec2b882b309ce 0x210443f85250976 0xca027c00109ba) (w 0x10443e82090be6 0x13c0c881bd09ce 0x149408e85bb10fe 0x2c6422240338002))))) (q (q (q (q (w 0x67403f80171946 0x1e1448f84e700e2 0x200c019800109aa 0xcec0074033903e) (w 0x33fc05780110036 0x1bac2b8887f10f2 0x994021400f8412 0x16c44378cbf067e)) (q (w 0x24cc2b88617005a 0x56c26a80e3143e 0xe9c34a873b109e 0x2d5a008c001033a) (w 0x3a016c2650036 0x1a540ad80710022 0x3e0008033074e 0x25a4132801b0005))) (q (q (w 0x203c404819d002e 0x1bac2b8800f100a 0x247c50f89330412 0x207c00080330f0a) (w 0x10a4033803a8007 0x95c1b9846f150a 0x13ac1fd83e10922 0x2ac334866505ca)) (q (w 0x169409e891903c2 0x3e29280010dce 0x6c17582d716ad 0x21e4476896904ca) (w 0x16c400b802c8023 0x440ce861710de 0x24cc10486eb001a 0x38c3c2891f143e)))) (q (q (q (w 0x3c26a80ed109e 0x14da001c0010006 0x1b9c2d289190156 0xc40140118182) (w 0x152c07c4003903e 0x14c200dcd250c3e 0x233402f89f5006e 0x187a016c19d143e)) (q (w 0x210c019cd25006e 0x21fc0a786b6806f 0x1cec0ad8001001a 0xd2006c3a70d2a) (w 0x13540a4800d005e 0x40018785126a 0xb400b8012805f 0x1c4006819d005e))) (q (q (w 0x137426a815b0292 0x24d448f83a70d2a 0x200c00080030f0a 0x640268028801b) (w 0x67432587c10886 0x67450f88cd0066 0x660ce80368027 0x1200dc19d0035)) (q (w 0x4c016801b002e 0x1c4435819d0032 0xf426e815b00ce 0x1b2c10486eb09aa) (w 0x1d2c36686db0d56 0x2b2009c0010f0a 0x8dc51588d30396 0x1d2c69289350106)))))) (q (q (q (q (q (w 0x5c00e81e50f0a 0x6636686db033a 0xb7c14d80150d11 0x2c7401382f3120a) (w 0x5c00c824104ca 0x7b436686db0d96 0x1d2c692839d003a 0x560ce861f0f0a)) (q (w 0x4c40288071306 0xc000800d0c96 0x1cec0ed4003903e 0x200c00186cd0d56) (w 0x363118003903e 0x4e42080db1091 0xa00bc6250005 0x137400940198c32))) (q (q (w 0x8243b7846919fe 0x4c4e7815a8027 0x432583a70d2a 0x4e00c800d0ae2) (w 0x167417d87890311 0x2c5c46988b70b36 0x212441d810115ba 0x210442581df108a)) (q (w 0x1bcc3b7878b09ba 0x6400986cd0412 0x200c0068001002e 0x6e23f80008027) (w 0x5ba013c0530b69 0x1e143a5861914a6 0x201c00688050a3a 0x4e00180130036)))) (q (q (q (w 0x6e05d80bd08d5 0x2014c077029d 0x44425402d89ba 0x342928013005a) (w 0x8dc11c801c8023 0x18b40128c02803b 0xa3402285e50042 0x234c1938627021a)) (q (w 0x1474273801d0972 0x2104424884b1086 0x1e143a58935005a 0x4c00180110d9a) (w 0x4600c800d0002 0x135400d802909cd 0x192c01688490202 0x200c00080190022))) (q (q (w 0x4e1ee8cc88023 0x21ac43781a310e5 0x15200dc2090ede 0x22c0f08009018a) (w 0x4d40008cff064e 0x4c36686cb10de 0xe2010c1570a4a 0x21cc3ae84e704ca)) (q (w 0x4435886f10da 0x4400c800d0042 0x8c0af40218006 0x36f442740258026) (w 0x189448c83bb10ba 0x53c27340298a4a 0x21cc26a884f01d6 0xa400488750172))))) (q (q (q (q (w 0x4c3128023004a 0x1ccc29280210002 0x4400c800d074e 0x1c0af40138006) (w 0x741468078800f 0x1242738cd106d2 0x21ac436885d109e 0x763c289350c96)) (q (w 0x1d7442e8553109d 0x1c00e887510e6 0x3400980170046 0x6400880030002) (w 0x1e02380039006 0xe9c34a8471107d 0xc20f881f01da 0x46311800d8002))) (q (q (w 0x20fc42e824f133d 0x44003841f10d6 0x662006c003001a 0x1ccc0a884e500ce) (w 0x3b41588375074e 0x217422c800d103e 0x1e001841f000e 0x35cc003803101f9)) (q (w 0xe4018003001a 0x1b343798a230fa9 0x1b640588ba310de 0x1ccc001800100de) (w 0x412003c9c3074e 0x1cc037886f007e 0x14940018001000e 0x270c00082670c2a)))) (q (q (q (w 0x33fa003c6190c2a 0x1c6a006c86f171e 0x42168441017e 0xeec6de85428023) (w 0x11a419380111406 0x45d1886f19fe 0x1dbc1d387330006 0x12008c84f0412)) (q (w 0x1b3436586f31712 0xab4024810c800b 0xc9c0028571004e 0x185403183cf0572) (w 0x2140038011103e 0x1bc30b886f0162 0x1fa2002c0010006 0x264c50d88690cfa))) (q (q (w 0x213c379886f000a 0x1bc04086170d9a 0x1630c80030002 0x29dc003cba30161) (w 0x46001808113fe 0x17244374005800a 0x6a009c001000a 0x192c311884f0996)) (q (w 0x18941d3800d0e66 0x1bc04080130002 0x240ab80050006 0xc0098073010a) (w 0x268406040058022 0x36007800a8013 0x1bc04086170c42 0x21ca009c003000a))))))) (q (q (q (q (w 0x1b34379881f0a06 0x185400580050c2a 0x5e001806f0102 0x664c98a1b10b9) (w 0x4c4278017001e 0xc0378081000a 0x1c945f984168027 0x13c40e44017874e)) (q (w 0x1a64193810d0582 0x1bcc02d80171746 0x1ccc42786d90d9a 0x1854310800b074e) (w 0x1bc04280810002 0x4c00180050162 0x5628e8014802f 0x21aa00dc7d90fae))) (q (q (w 0x207c325886d002a 0x544c981c8802b 0x4c00b806f0102 0x2a009c0030002) (w 0x20400280090c32 0x26009800300de 0x1342005c6250025 0x2400583a70e66)) (q (w 0xa004c00300de 0x341f2400b8162 0x185c1c683f90856 0x1cc00580990c42) (w 0x24001806f0102 0x110c3d0400b800a 0x169401589a3178e 0x26460b8001001e)))) (q (q (q (w 0x10ec226400d8006 0x6a007c9a3071e 0x199c556832707aa 0x207c31e8bd3003e) (w 0x3c2e0804b0c82 0x1cc000864b001a 0x1bc36686f30816 0x2c400c80030132)) (q (w 0x1bc0408005109e 0x1600580090006 0x2c00280230161 0xe00880030012) (w 0xc291400593de 0x2e00183e88013 0x1a42006c0030879 0x1b6c42787cd09c6))) (q (q (w 0x14005800d0d9a 0x3e004881f0002 0x9fa008c49518a1 0x256c008400b8016) (w 0x40068b89000a 0x200a006c41f103e 0x200c00680090016 0x3a004c0030a46)) (w 0x114c003c009000e 0x27fa000c0050002 0x2400380010102 0x30a46))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h31 h32 h48 h55 h59 h61 h77 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3971,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1065,(R u98 Z1942 98),(R Z2991 u50 50)⟩,⟨⟨Z329,Z4158,Z329,Z329⟩,Z1227,(R u34 Z2134 34),Z3318⟩,⟨Z551,Z1424,(R Z2355 u48 48),Z3644⟩,⟨Z814,(R Z1768 u33 33),(R (R Z2726 u55 55) u61 61),Z3845⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),Z1997,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z348,Z1262,Z2179,Z3460⟩,⟨(R u77 Z648 77),(R u77 Z1481 77),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨Z937,(R u34 Z1811 34),(R Z2778 u50 50),Z3880⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),Z2044,(R u123 Z3105 123)⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),Z2226,Z3536⟩,⟨(R Z695 u13 13),(R u32 Z1516 32),Z2636,Z3771⟩,⟨(R u18 Z972 18),Z1860,(R Z2881 u55 55),Z3913⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4128,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1189,(R Z2088 u33 33),Z3223⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),(R (R Z2300 u13 13) u61 61),Z3593⟩,⟨(R u77 Z752 77),(R u32 (R Z1629 u31 31) 32),Z2680,Z3808⟩,⟨Z1023,(R Z1900 u97 97),Z2932,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3977,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1072 u81 81),Z1955,Z3003⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,(R Z1233 u96 96),(R u98 Z2152 98),Z3325⟩,⟨Z562,(R Z1442 u96 96),Z2374,Z3670⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1782,(R Z2749 u119 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),(R (R Z2009 u111 111) u119 119),Z3071⟩,⟨Z395,Z1280,Z2188,Z3465⟩,⟨(R u77 Z653 77),(R u32 Z1501 32),Z2594,Z3732⟩,⟨Z948,(R u98 Z1828 98),Z2783,Z3884⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4112,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1167,(R Z2058 u112 112),(R Z3123 u128 128)⟩,⟨(R u77 (R u65 Z449 65) 77),(R u82 Z1329 82),Z2252,Z3542⟩,⟨(R u77 Z702 77),Z1535,Z2652,Z3786⟩,⟨(R u18 Z984 18),Z1872,Z2898,Z3917⟩⟩,⟨⟨⟨Z303,Z4132,Z303,Z303⟩,(R u32 Z1196 32),Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨Z529,Z1394,(R u77 Z2309 77),Z3613⟩,⟨Z778,(R u34 Z1719 34),(R Z2694 u114 114),Z3816⟩,⟨Z1037,Z1905,(R (R Z2938 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4025 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z1971,(R Z3015 u114 114)⟩,⟨⟨Z340,Z4166,Z340,Z340⟩,Z1239,(R u98 Z2160 98),Z3333⟩,⟨Z613,Z1447,(R u63 Z2396 63),Z3684⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1794 u97 97),Z2755,Z3861⟩⟩,⟨⟨⟨Z175,Z4060,Z175,Z175⟩,Z1126,Z2017,Z3091⟩,⟨Z402,(R Z1287 u81 81),(R Z2196 u59 59),Z3491⟩,⟨(R u77 Z658 77),Z1506,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨Z960,(R u98 Z1838 98),Z2794,Z3896⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1179 u95 95) u119 119),Z2065,Z3195⟩,⟨Z497,Z1341,Z2259,Z3572⟩,⟨Z723,(R Z1547 u96 96),Z2656,Z3793⟩,⟨(R u82 Z999 82),Z1880,(R (R Z2907 u119 119) u128 128),Z3929⟩⟩,⟨⟨⟨Z314,(R (R Z4138 u48 48) u112 112),Z314,Z314⟩,(R u32 Z1202 32),(R Z2114 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z539,(R u32 Z1400 32),Z2329,Z3617⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),Z2700,Z3828⟩,⟨(R Z1044 u17 17),(R u34 Z1912 34),Z2965,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),(R Z1984 u55 55),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z344,Z1248,Z2171,Z3341⟩,⟨Z617,(R (R (R Z1471 u13 13) u31 31) u61 61),(R u63 Z2402 63),Z3697⟩,⟨Z926,Z1799,Z2762,Z3874⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4064,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1135,(R Z2037 u48 48),(R Z3096 u59 59)⟩,⟨Z406,(R u18 Z1299 18),(R u123 Z2212 123),Z3498⟩,⟨(R u77 Z664 77),(R u32 Z1512 32),(R u123 Z2629 123),Z3745⟩,⟨(R Z966 u81 81),Z1850,(R Z2805 u114 114),Z3907⟩⟩,⟨⟨⟨Z275,Z4122,Z275,Z275⟩,(R u32 Z1184 32),Z2076,(R Z3201 u61 61)⟩,⟨Z512,Z1355,Z2276,Z3578⟩,⟨(R (R Z747 u13 13) u31 31),(R u32 Z1620 32),(R Z2671 u50 50),Z3801⟩,⟨(R u82 Z1009 82),Z1892,Z2912,Z3935⟩⟩,⟨⟨⟨Z318,Z4154,Z318,Z318⟩,Z1214,(R u34 Z2122 34),(R u63 Z3269 63)⟩,⟨Z545,(R u32 Z1407 32),Z2338,Z3633⟩,⟨(R u32 Z794 32),Z1754,Z2719,Z3835⟩,⟨Z1053,(R u98 Z1932 98),Z2977,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3972 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R u98 Z1943 98),Z2992⟩,⟨⟨Z330,Z4159,Z330,Z330⟩,(R Z1229 u96 96),(R u98 Z2145 98),Z3319⟩,⟨Z555,Z1428,Z2361,Z3651⟩,⟨(R (R Z826 u96 96) u112 112),Z1777,Z2736,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z362,Z1268,Z2181,Z3462⟩,⟨(R u77 Z650 77),(R u77 Z1490 77),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3721⟩,⟨(R Z938 u17 17),(R u34 Z1813 34),(R Z2779 u50 50),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4109,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),Z2047,(R u123 Z3106 123)⟩,⟨(R u77 (R u65 Z437 65) 77),(R u82 Z1323 82),Z2231,Z3538⟩,⟨(R u77 Z699 77),Z1532,(R u123 Z2640 123),Z3773⟩,⟨(R u18 Z974 18),Z1866,(R Z2883 u55 55),Z3914⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4129,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1190 32),(R Z2089 u33 33),(R (R Z3224 u125 125) u128 128)⟩,⟨Z524,(R u123 Z1376 123),(R (R Z2301 u13 13) u61 61),Z3594⟩,⟨(R u77 Z761 77),(R u32 (R Z1630 u31 31) 32),Z2690,Z3809⟩,⟨Z1025,(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3978,Z88,Z88⟩,(R Z1074 u81 81),Z1958,Z3004⟩,⟨⟨Z334,Z4163,Z334,Z334⟩,(R Z1234 u96 96),(R u98 Z2154 98),Z3327⟩,⟨Z564,(R Z1443 u96 96),Z2375,Z3680⟩,⟨(R u82 Z906 82),Z1789,(R (R Z2750 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),Z3085⟩,⟨Z399,(R Z1282 u81 81),(R Z2191 u59 59),Z3467⟩,⟨(R u77 Z654 77),(R u32 Z1502 32),Z2598,Z3733⟩,⟨Z949,(R u98 Z1829 98),Z2787,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1176 u95 95),(R Z2059 u112 112),Z3177⟩,⟨(R u77 (R u65 Z450 65) 77),(R u82 Z1331 82),Z2253,Z3543⟩,⟨(R u77 Z703 77),Z1536,Z2653,Z3787⟩,⟨(R u18 Z985 18),(R Z1874 u33 33),Z2901,Z3919⟩⟩,⟨⟨⟨Z308,(R (R Z4135 u48 48) u112 112),Z308,Z308⟩,(R u32 Z1197 32),Z2097,(R Z3228 u125 125)⟩,⟨Z530,(R u32 Z1395 32),(R u77 Z2311 77),Z3614⟩,⟨Z779,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2695 u114 114),Z3817⟩,⟨Z1038,(R u34 Z1906 34),(R u123 Z2941 123),(R (R Z3952 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R Z1979 u55 55),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z341,Z4167,Z341,Z341⟩,Z1242,(R u98 Z2163 98),Z3335⟩,⟨Z614,Z1452,(R u63 Z2398 63),Z3686⟩,⟨Z917,(R Z1795 u97 97),Z2756,Z3866⟩⟩,⟨⟨⟨Z176,Z4061,Z176,Z176⟩,Z1129,Z2018,(R Z3092 u59 59)⟩,⟨Z403,Z1288,(R u123 Z2199 123),Z3493⟩,⟨(R u77 Z659 77),Z1507,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨Z961,(R u98 Z1839 98),Z2795,Z3897⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4119,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R (R Z1180 u95 95) u119 119),Z2067,(R Z3198 u61 61)⟩,⟨Z498,Z1343,Z2265,Z3574⟩,⟨Z724,(R Z1552 u96 96),Z2664,Z3794⟩,⟨(R u82 Z1000 82),Z1881,(R (R Z2909 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨Z315,(R (R Z4139 u48 48) u112 112),Z315,Z315⟩,Z1205,(R Z2115 u97 97),(R u63 Z3265 63)⟩,⟨Z542,(R u32 Z1401 32),Z2335,Z3619⟩,⟨(R u32 Z785 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2706,Z3829⟩,⟨(R Z1046 u17 17),(R u34 Z1916 34),Z2966,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),Z1985,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z345,Z1251,Z2172,Z3385⟩,⟨(R u77 Z645 77),(R (R (R Z1473 u13 13) u31 31) u61 61),Z2488,Z3706⟩,⟨Z934,(R u34 Z1801 34),Z2767,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4103,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1141,Z2040,(R u123 Z3099 123)⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),(R u123 Z2216 123),Z3517⟩,⟨(R u77 Z666 77),(R u32 Z1513 32),Z2630,Z3756⟩,⟨(R Z967 u81 81),Z1852,Z2859,Z3908⟩⟩,⟨⟨⟨Z276,Z4123,Z276,Z276⟩,Z1186,Z2077,Z3220⟩,⟨Z516,(R (R Z1363 u31 31) u59 59),Z2281,Z3579⟩,⟨(R (R Z748 u13 13) u31 31),(R u32 Z1623 32),(R Z2673 u50 50),Z3803⟩,⟨(R u82 Z1011 82),Z1893,Z2920,Z3936⟩⟩,⟨⟨⟨Z319,Z4155,Z319,Z319⟩,Z1215,(R u34 Z2125 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z546,(R u32 Z1412 32),Z2339,Z3635⟩,⟨Z804,Z1763,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z1058,(R u98 Z1936 98),Z2978,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u81 81),(R u98 Z1948 98),Z2997⟩,⟨⟨Z331,Z4160,Z331,Z331⟩,(R Z1230 u96 96),(R u98 Z2148 98),Z3321⟩,⟨Z556,Z1436,Z2363,Z3661⟩,⟨(R (R Z827 u96 96) u112 112),Z1779,(R (R Z2747 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),(R Z2006 u111 111),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z363,Z1271,Z2183,Z3463⟩,⟨(R u77 Z651 77),(R (R Z1495 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩,⟨(R Z940 u17 17),(R u98 Z1826 98),Z2781,Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2053,Z3111⟩,⟨(R u77 (R u65 Z443 65) 77),(R u82 Z1325 82),Z2233,Z3539⟩,⟨(R u77 Z700 77),Z1533,(R Z2643 u119 119),Z3774⟩,⟨(R u18 Z981 18),Z1867,(R Z2884 u55 55),Z3915⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1191 32),Z2091,(R (R Z3225 u125 125) u128 128)⟩,⟨Z525,(R u123 Z1377 123),(R (R Z2302 u13 13) u61 61),Z3595⟩,⟨(R (R Z775 u95 95) u111 111),(R u32 (R Z1631 u31 31) 32),Z2691,Z3810⟩,⟨Z1027,(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3979,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1075 u81 81),Z1965,Z3010⟩,⟨⟨Z335,Z4164,Z335,Z335⟩,Z1235,(R u98 Z2157 98),Z3328⟩,⟨Z565,Z1444,(R Z2377 u112 112),Z3682⟩,⟨(R u82 Z907 82),Z1790,(R (R Z2752 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨Z139,(R (R Z4056 u48 48) u112 112),Z139,Z139⟩,(R u82 Z1120 82),Z2011,Z3086⟩,⟨Z400,(R Z1285 u81 81),(R Z2193 u59 59),Z3488⟩,⟨(R u77 Z656 77),(R u32 Z1503 32),Z2604,Z3735⟩,⟨Z950,(R u98 Z1836 98),Z2788,Z3886⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4114,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,(R (R Z1177 u95 95) u119 119),(R Z2063 u112 112),Z3190⟩,⟨Z486,(R u82 Z1332 82),Z2257,Z3546⟩,⟨(R u77 Z705 77),Z1545,Z2654,Z3789⟩,⟨(R u82 Z997 82),(R Z1875 u33 33),Z2904,Z3923⟩⟩,⟨⟨⟨Z309,(R (R Z4136 u48 48) u112 112),Z309,Z309⟩,(R u32 Z1199 32),Z2103,(R Z3229 u128 128)⟩,⟨Z531,Z1398,(R u77 Z2320 77),Z3615⟩,⟨(R u32 Z780 32),(R u98 Z1735 98),(R Z2697 u114 114),Z3823⟩,⟨Z1039,(R u34 Z1910 34),(R u123 Z2952 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R Z1982 u55 55),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z342,Z1245,Z2166,Z3337⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R u63 Z2399 63),Z3691⟩,⟨Z922,(R Z1796 u97 97),Z2757,Z3868⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,Z1130,Z2021,(R Z3093 u59 59)⟩,⟨Z404,(R u18 Z1293 18),(R u123 Z2204 123),Z3495⟩,⟨(R u77 Z660 77),Z1509,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨Z962,(R u98 Z1840 98),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4120,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R (R Z1181 u95 95) u119 119),Z2070,(R Z3199 u61 61)⟩,⟨(R Z506 u66 66),Z1344,Z2269,Z3575⟩,⟨Z729,(R u32 Z1617 32),Z2665,Z3799⟩,⟨(R u82 Z1007 82),Z1886,(R (R Z2910 u119 119) u128 128),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨⟨Z316,(R (R Z4140 u48 48) u112 112),Z316,Z316⟩,Z1211,Z2117,(R u63 Z3266 63)⟩,⟨Z543,Z1403,Z2336,Z3620⟩,⟨(R u32 Z789 32),Z1746,Z2707,Z3830⟩,⟨(R Z1048 u17 17),(R u34 Z1917 34),Z2968,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1095 18),Z1988,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z346,Z1254,Z2174,Z3397⟩,⟨(R u77 Z646 77),Z1478,Z2499,Z3716⟩,⟨Z935,(R u34 Z1802 34),Z2768,Z3877⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2041,(R u123 Z3100 123)⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R Z2218 u111 111),Z3521⟩,⟨(R u77 Z669 77),(R u32 Z1514 32),(R u123 Z2634 123),Z3763⟩,⟨Z970,Z1854,Z2872,(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z287,(R (R Z4124 u48 48) u112 112),Z287,Z287⟩,(R u32 Z1187 32),Z2080,Z3221⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3589⟩,⟨(R Z749 u31 31),(R u32 (R Z1627 u31 31) 32),Z2678,Z3805⟩,⟨(R u82 Z1012 82),Z1894,Z2921,Z3938⟩⟩,⟨⟨⟨Z320,Z4156,Z320,Z320⟩,Z1218,(R u34 Z2128 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z547,(R u32 Z1413 32),Z2349,Z3639⟩,⟨Z805,Z1765,(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z1063,(R u98 Z1937 98),(R Z2989 u50 50),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1071 u81 81),(R u98 Z1950 98),Z2998⟩,⟨⟨Z332,Z4161,Z332,Z332⟩,(R Z1232 u96 96),(R u98 Z2151 98),Z3324⟩,⟨Z557,Z1440,Z2365,Z3665⟩,⟨(R (R Z829 u96 96) u112 112),Z1781,(R (R Z2748 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),(R (R Z2008 u111 111) u119 119),(R u123 Z3068 123)⟩,⟨Z379,Z1273,Z2185,Z3464⟩,⟨(R u77 Z652 77),Z1500,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨(R Z941 u17 17),(R u98 Z1827 98),Z2782,Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4111,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1158,Z2056,Z3112⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R Z2245 u48 48),Z3540⟩,⟨(R u77 Z701 77),Z1534,Z2647,Z3784⟩,⟨(R u18 Z983 18),Z1868,Z2897,Z3916⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,Z1192,Z2094,(R (R Z3226 u125 125) u128 128)⟩,⟨Z528,(R Z1388 u95 95),Z2307,Z3596⟩,⟨Z777,(R u32 Z1632 32),Z2692,Z3813⟩,⟨Z1032,(R Z1904 u97 97),(R (R Z2935 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3980,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z1969,(R Z3013 u114 114)⟩,⟨⟨Z336,Z4165,Z336,Z336⟩,Z1236,(R u98 Z2158 98),Z3331⟩,⟨Z612,(R Z1445 u96 96),(R u63 Z2394 63),Z3683⟩,⟨(R u82 Z910 82),Z1791,Z2753,Z3860⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,(R u82 Z1121 82),Z2014,Z3087⟩,⟨Z401,(R Z1286 u81 81),(R Z2195 u59 59),Z3489⟩,⟨(R u77 Z657 77),(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z951,(R u98 Z1837 98),Z2793,Z3895⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4115 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1178 u119 119),Z2064,Z3194⟩,⟨Z488,Z1337,Z2258,Z3559⟩,⟨Z715,Z1546,Z2655,Z3791⟩,⟨(R u82 Z998 82),(R Z1877 u33 33),(R (R Z2906 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨Z310,(R (R Z4137 u48 48) u112 112),Z310,Z310⟩,(R u32 Z1200 32),Z2109,(R u63 Z3235 63)⟩,⟨Z532,(R u32 Z1399 32),(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z782,(R u98 Z1736 98),(R Z2699 u114 114),Z3826⟩,⟨Z1043,(R u34 Z1911 34),(R Z2963 u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R Z1983 u55 55),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z343,Z1247,Z2170,Z3339⟩,⟨Z616,(R (R (R Z1470 u13 13) u31 31) u61 61),(R u63 Z2401 63),Z3696⟩,⟨Z924,(R Z1798 u97 97),Z2761,Z3873⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1132,(R Z2033 u48 48),(R Z3094 u59 59)⟩,⟨Z405,(R u18 Z1297 18),(R u123 Z2210 123),Z3496⟩,⟨(R u77 Z663 77),Z1510,(R u123 Z2622 123),Z3742⟩,⟨(R Z965 u81 81),(R u98 Z1841 98),(R Z2804 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4121,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,Z2074,(R Z3200 u61 61)⟩,⟨(R Z510 u66 66),Z1349,(R Z2270 u112 112),Z3577⟩,⟨(R (R Z745 u13 13) u31 31),(R u32 Z1618 32),(R Z2670 u50 50),Z3800⟩,⟨(R u82 Z1008 82),Z1888,(R Z2911 u128 128),Z3934⟩⟩,⟨⟨⟨Z317,Z4153,Z317,Z317⟩,Z1212,(R u34 Z2119 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z544,Z1404,Z2337,Z3632⟩,⟨(R u32 Z791 32),Z1752,Z2710,Z3833⟩,⟨Z1051,(R u34 Z1922 34),Z2969,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4041 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z1991,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z347,(R Z1260 u17 17),Z2177,Z3452⟩,⟨(R u77 Z647 77),(R u77 Z1479 77),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3718⟩,⟨Z936,(R u34 Z1810 34),(R Z2776 u50 50),Z3879⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4105 u48 48) u112 112),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2043,(R u123 Z3101 123)⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2223,Z3524⟩,⟨(R u77 Z670 77),(R u32 Z1515 32),(R u123 Z2635 123),Z3765⟩,⟨(R u18 Z971 18),Z1855,(R Z2880 u55 55),Z3912⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,Z1188,Z2083,Z3222⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),(R (R Z2299 u13 13) u61 61),Z3591⟩,⟨(R (R Z750 u13 13) u31 31),(R u32 (R Z1628 u31 31) 32),Z2679,Z3806⟩,⟨Z1021,Z1898,Z2922,Z3940⟩⟩,⟨⟨⟨Z323,Z4157,Z323,Z323⟩,Z1224,(R u34 Z2131 34),Z3317⟩,⟨Z550,Z1423,(R Z2351 u48 48),Z3641⟩,⟨Z808,Z1766,(R (R Z2724 u55 55) u61 61),Z3843⟩,⟨Z1064,(R u98 Z1938 98),(R Z2990 u50 50),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
