import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136350046027806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 13490512009) (lf 7852548179)) (node (node (lf 81605370723237347941498886) (lf 123159127523406) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288703019) (lf 123709085573325) (lf 3473695)) (node (lf 87421443301523) (lf 16443154611) (lf 66526963769431) (lf 3342675)) (node (lf 86322065875085) (lf 12685107373) (lf 1876195) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 120410416455883) (lf 2039929)) (node (node (lf 7600842271574514024582) (lf 126458467762266) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 26941189349415) (lf 8265082710607389065360) (lf 3408175)) (node (lf 7895918115861830975622) (lf 12282388647) (lf 14698569931) (lf 3440993)) (node (lf 87421577519247) (lf 1441184869865881632) (lf 127558852591782) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 128654538260526) (lf 1812062219) (lf 1812062219)) (lf 7046832169) (lf 14027432139) (lf 16376496316)) (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 3288719377) (lf 117661972979858) (lf 3440955)) (node (lf 17044376608787) (lf 101717107974297) (lf 15101173917) (lf 3391851)) (node (lf 53328528777241) (lf 1745101) (lf 9150634525732254580904) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 119859250413626) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 12322848423038629232654) (lf 3482023)) (node (lf 954862087519248530) (lf 3959873587) (lf 48934106488855) (lf 3342661)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 53332287299617) (lf 3342709)) (node (lf 123705863938193) (lf 118210990497927) (lf 15906726061) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (lf 1876137) (lf 1044949476249747592) (lf 203417436569650)) (node (node (lf 87420906365063) (lf 128656685744206) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 14027448521) (lf 3195173)) (node (lf 100615985504407) (lf 16443154581) (lf 66526963769429) (lf 3490135)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1892455) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 129207314800843) (lf 13872528070710125199416)) (node (node (lf 97317584773263) (lf 15369764960) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899417126) (lf 6107603027) (lf 3522863)) (node (lf 31337759301653) (lf 3825655861) (lf 15101288661) (lf 3162467)) (node (lf 720663361889681550) (lf 1441222253261226016) (lf 66527500754985) (lf 10939990040))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 15637749927) (lf 1712333) (lf 1056889)) (node (lf 14161191059) (lf 11879702701) (lf 5973385299) (lf 3277117)) (node (lf 32437539397651) (lf 136901614297241) (lf 1008926177527169180) (lf 3178861)) (node (lf 2214797329) (lf 1630279) (lf 1630362445917274154) (lf 10940022812))) (node (node (node (lf 17043571204107) (lf 126456320278586) (lf 17043571204107) (lf 17043571204107)) (lf 90067113590792198824411146) (lf 113813078204559) (lf 3244303)) (node (lf 30238650343447) (lf 102816485367955) (lf 12617996333166656798742) (lf 3244363)) (node (lf 102814874558603) (lf 846779546229620890) (lf 106390194929471083827036192) (lf 3449251)) (node (lf 1335331) (lf 127008023044231) (lf 1941677) (lf 95668115193886)))) (node (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (lf 1026919682631073954) (lf 58829979623499) (lf 8121131093)) (node (node (lf 113811198713999) (lf 14362124374) (lf 113811198713999) (lf 113811198713999)) (lf 12684992683) (lf 14027448465) (lf 3326245)) (node (lf 118209782161559) (lf 31339772698647) (lf 66526963769369) (lf 3359067)) (node (lf 10551960966121102983190) (lf 1499311) (lf 1612345848116068390) (lf 113259361976336))) (node (node (node (lf 110511187370119) (lf 11677491246) (lf 110511187370119) (lf 110511187370119)) (lf 6715398561535624495238) (lf 981897982156300426) (lf 16712106216)) (node (node (lf 7674638256168252850316) (lf 15435874405) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702699) (lf 5839151123) (lf 3408183)) (node (lf 101715094462613) (lf 66524279136297) (lf 1794261) (lf 3457383)) (node (lf 53328528793629) (lf 811075) (lf 15638257865) (lf 10201096216))) (node (node (node (lf 10403045515) (lf 12214640694) (lf 10403045515) (lf 10403045515)) (lf 12416524425) (lf 1695823) (lf 3195139)) (node (lf 7748434236364146507923) (lf 11879653521) (lf 1745107) (lf 3473729)) (node (lf 50029859659795) (lf 1116994424628740264) (lf 6510338079) (lf 3285391)) (node (lf 88521357631641) (lf 56630151012359) (lf 1062978719843958954) (lf 10469531676))) (node (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 102815948431499) (lf 114363102445710) (lf 3293463)) (node (lf 47830836371475) (lf 3825639475) (lf 118211594469526) (lf 3408207)) (node (lf 120409073868947) (lf 4094124061) (lf 7181492323) (lf 3359103)) (node (lf 811043) (lf 1646665) (lf 15906513073) (lf 113260301500446)))) (node (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 58829979607051) (lf 16712114389)) (node (node (lf 113811198697607) (lf 136353804124246) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 15101206729) (lf 3162411)) (node (lf 118208171532423) (lf 1396146674501730326) (lf 1558297154224275530) (lf 3490139)) (node (lf 10805829787) (lf 4094107697) (lf 128108608413863) (lf 9664503824))) (node (node (node (lf 900812294115631238) (lf 123156980039726) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670247) (lf 5436448843) (lf 136905574121656)) (node (node (lf 5570207763) (lf 16643981413) (lf 5570207763) (lf 5570207763)) (lf 792729753094504590) (lf 118211795902611) (lf 3522871)) (node (lf 828746454143238280) (lf 3825541145) (lf 1794205) (lf 3260777)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 16712016073) (lf 123155503644696))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 43435743043599) (lf 3326211)) (node (lf 117108257235091) (lf 3691421747) (lf 1745045) (lf 3178821)) (node (lf 50031738707987) (lf 33539064422427) (lf 6376054863) (lf 3424627)) (node (lf 123705863954585) (lf 118211393167559) (lf 59930564993069) (lf 123155772080156))) (node (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 8633913991695816810658) (lf 53331750412361) (lf 3522845)) (node (lf 47832447049751) (lf 3825639445) (lf 118211594469526) (lf 3539279)) (node (lf 8043618172539877081226) (lf 11658617006051033448476) (lf 827491) (lf 3473791)) (node (lf 1859747) (lf 7047094345) (lf 129757943038128) (lf 10604027934))))) (node (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 15638077641) (lf 7852548147)) (node (node (lf 87420906365067) (lf 13825253454) (lf 87420906365067) (lf 87420906365067)) (lf 4094009387) (lf 14027448525) (lf 3490079)) (node (lf 100615582834835) (lf 12685090997) (lf 53332287348761) (lf 3359063)) (node (lf 10537361557) (lf 12685107357) (lf 1908965) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 88858040197222780681601030) (lf 129206509478091) (lf 66528306077785)) (node (node (lf 79724190736521) (lf 128657491050586) (lf 79724190736521) (lf 79724190736521)) (lf 26941189349391) (lf 1728595) (lf 3440943)) (node (lf 7896026202252887867526) (lf 12282290327) (lf 14698569883) (lf 3490145)) (node (lf 10671579287) (lf 1441222253529727024) (lf 127008761233574) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 7046897705) (lf 1679563) (lf 1056863)) (node (lf 5570453523) (lf 3288702993) (lf 119860996235410) (lf 3473723)) (node (lf 17044376608779) (lf 136901614297269) (lf 1843357) (lf 3441003)) (node (lf 2214830097) (lf 1876173) (lf 1925227) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 123157785346106) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 114912858300615) (lf 3514795)) (node (lf 1237015) (lf 3691405331) (lf 47834326425623) (lf 3162439)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 12987084341976450662480) (lf 3252619)) (node (lf 123705863905425) (lf 127008023109831) (lf 15906726093) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 12482723875) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 1663051) (lf 203417436438578)) (node (node (lf 96216999387271) (lf 136353267253326) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 114912858284177) (lf 3227941)) (node (lf 118208171548823) (lf 1499191) (lf 53332287332377) (lf 3178841)) (node (lf 1302559) (lf 1532087) (lf 57731273482279) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 120410416439435) (lf 13872528070710125068344)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417102) (lf 5704933395) (lf 3211569)) (node (lf 48932092846103) (lf 3825655849) (lf 15101288653) (lf 3309923)) (node (lf 1318945) (lf 581699) (lf 13282128667113555558440) (lf 95667712540696))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 12416589993) (lf 15906513101) (lf 1056865)) (node (lf 10403111059) (lf 11879702697) (lf 7852433491) (lf 3350935)) (node (lf 32437539397643) (lf 136901614280857) (lf 6510338139) (lf 3244397)) (node (lf 53328528744465) (lf 56630151028807) (lf 1630361895557480490) (lf 95667980976156))) (node (node (node (lf 17043571204103) (lf 128655343566906) (lf 17043571204103) (lf 17043571204103)) (lf 90068884478223274941366282) (lf 114363102478534) (lf 3277077)) (node (lf 47830836387863) (lf 819754100241744018) (lf 12617996332616565440534) (lf 3293515)) (node (lf 120407194820755) (lf 1548349) (lf 15101206689) (lf 3187075)) (node (lf 319523) (lf 963883583378350214) (lf 15906480301) (lf 100066161770526)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 58829979639883) (lf 8121131061)) (node (node (lf 113810124955787) (lf 15369683030) (lf 113810124955787) (lf 113810124955787)) (lf 15906218155) (lf 15101206733) (lf 3162407)) (node (lf 118208171532435) (lf 11437233557518980268054) (lf 103972048106303450790821912) (lf 3391835)) (node (lf 10551960966121102983182) (lf 1499295) (lf 1612345298024710182) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 113261375242286) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 1053955576194228362) (lf 136905574121656)) (node (node (lf 7674638256168252850312) (lf 15436914790) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524510351) (lf 6107586579) (lf 3424567)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 14698586269) (lf 3506535)) (node (lf 2214846489) (lf 630857) (lf 15638257833) (lf 113259898847256))) (node (node (node (lf 11476787339) (lf 15369420854) (lf 11476787339) (lf 11476787339)) (lf 15637881001) (lf 44535523139655) (lf 3227907)) (node (lf 1220629) (lf 797232803100295312) (lf 16443416787) (lf 3506497)) (node (lf 32437673615371) (lf 1531963) (lf 6376087639) (lf 3482023)) (node (lf 88521357631633) (lf 56630687883271) (lf 129758144315562) (lf 113260167282716))) (node (node (node (lf 25840603750411) (lf 14630469699) (lf 25840603750411) (lf 25840603750411)) (lf 129205167038635) (lf 113813011087502) (lf 3244315)) (node (lf 47832446984211) (lf 4094074931) (lf 14430126230) (lf 3440975)) (node (lf 120409073868939) (lf 33539064504349) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 1368227) (lf 5973286983) (lf 15638077617) (lf 117658348077086)))) (node (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 30239724199943) (lf 99739700883462732043010058) (lf 16712114357)) (node (node (lf 113811198828687) (lf 123159932829786) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 123709085524113) (lf 3244331)) (node (lf 118209782210711) (lf 1396146124410372118) (lf 1558297154224275482) (lf 3539291)) (node (lf 88521357582479) (lf 4094107681) (lf 127558852821190) (lf 15369109520))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825541159) (lf 7315497035) (lf 2007277)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 120410819158163) (lf 3211577)) (node (lf 828750302635278472) (lf 8120639529) (lf 1843413) (lf 3309929)) (node (lf 6509830175) (lf 1679561) (lf 16712016041) (lf 10201374744))) (node (node (node (lf 13624500363) (lf 12482797626) (lf 13624500363) (lf 13624500363)) (lf 32438747504683) (lf 12322848423588720623686) (lf 3350935)) (node (lf 99516339658901) (lf 3959857203) (lf 16443416725) (lf 3195205)) (node (lf 50031738707979) (lf 32439015923739) (lf 6376054815) (lf 3506547)) (node (lf 123705863954577) (lf 127007486189767) (lf 1639370194458083372) (lf 10469810204))) (node (node (node (lf 43432789794823) (lf 16643981379) (lf 43432789794823) (lf 43432789794823)) (lf 8633859947400709554314) (lf 53331750412305) (lf 3359007)) (node (lf 47832446984199) (lf 7852204085) (lf 53332287348821) (lf 3211601)) (node (lf 1286173) (lf 103916399665309) (lf 860261) (lf 3506559)) (node (lf 368681) (lf 7047159881) (lf 15839396016) (lf 15369224222))))) (node (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 14027399305) (lf 7852417075)) (node (node (lf 96216999387275) (lf 15369617486) (lf 96216999387275) (lf 96216999387275)) (lf 7315234859) (lf 114912858316945) (lf 3522847)) (node (lf 118207768879251) (lf 12416622741) (lf 66526426882121) (lf 3408215)) (node (lf 10537312397) (lf 12685058205) (lf 1941733) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 88859811084653856798556166) (lf 113813212455051) (lf 66528305946681)) (node (node (lf 97316511015053) (lf 136354072559706) (lf 97316511015053) (lf 97316511015053)) (lf 26941189316623) (lf 50033618231379) (lf 3457327)) (node (lf 7896026205551422750854) (lf 828762948696850582) (lf 120410684874907) (lf 3514795)) (node (lf 10671579279) (lf 1441222253529727008) (lf 1908841) (lf 86871619387416))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 11879653543) (lf 15906480331) (lf 25636634718)) (node (lf 10134659219) (lf 3288670225) (lf 119861130453138) (lf 3506491)) (node (lf 32437673631771) (lf 101717107875993) (lf 1745053) (lf 3457387)) (node (lf 53328528777233) (lf 1876181) (lf 1630362445917470794) (lf 86871887822876))) (node (node (node (lf 918828892453707914) (lf 12483076154) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827026554891) (lf 114912858300559) (lf 3547567)) (node (lf 17044108140563) (lf 3959840787) (lf 12617996333166656897094) (lf 3342663)) (node (lf 120407194837147) (lf 12685107371) (lf 12987084341976450662432) (lf 3375481)) (node (lf 725166411895472272) (lf 118211393151111) (lf 15906726061) (lf 10603487262)))) (node (node (node (node (lf 1335443) (lf 12483584058) (lf 1335443) (lf 1335443)) (lf 1876141) (lf 50033081294923) (lf 203416228479026)) (node (node (lf 113809185431687) (lf 119861129461846) (lf 113809185431687) (lf 113809185431687)) (lf 7315365933) (lf 15101206735) (lf 3260709)) (node (lf 100615582834823) (lf 31339772796967) (lf 66526963769417) (lf 3211609)) (node (lf 18144022454287) (lf 1532079) (lf 1612345848116297798) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 129206509461643) (lf 13872528070709319761976)) (node (node (lf 7674566190327676371080) (lf 128657893703776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360113478899384334) (lf 6107619411) (lf 3277107)) (node (lf 48932092846101) (lf 3825655833) (lf 1843419) (lf 3342691)) (node (lf 18144022470681) (lf 614467) (lf 13282196222757233557544) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 11879653513) (lf 1941709) (lf 3162371)) (node (lf 14161207443) (lf 11879702673) (lf 7852466261) (lf 3375425)) (node (lf 50031738724379) (lf 136901614182553) (lf 6510338135) (lf 3309933)) (node (lf 6509830169) (lf 56630687948871) (lf 129758144512202) (lf 100066027552796))) (node (node (node (lf 25840603766799) (lf 136351925076026) (lf 25840603766799) (lf 25840603766799)) (lf 90068884532266470469812234) (lf 936862535504150670) (lf 3162391)) (node (lf 47832447000599) (lf 837768498751226002) (lf 118211661586583) (lf 3342667)) (node (lf 120407194820747) (lf 4094124085) (lf 15101198496) (lf 3219847)) (node (lf 352291) (lf 1035941177416278150) (lf 15906709713) (lf 102265185058846)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 50033081278475) (lf 66528305913909)) (node (node (lf 113811198697611) (lf 126458199326806) (lf 113811198697611) (lf 113811198697611)) (lf 12685025453) (lf 123709085556881) (lf 3211559)) (node (lf 118209782145171) (lf 1396146674501828646) (lf 1794139) (lf 3440987)) (node (lf 10551960966121102950414) (lf 1433759) (lf 128108608643271) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 117659421818926) (lf 110511187435657) (lf 110511187435657)) (lf 8486322021408760414342) (lf 1053962173263995018) (lf 16712106168)) (node (node (lf 7674638256168252833928) (lf 15704342629) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 102157552558725185994768402) (lf 3473719)) (node (lf 720660063086346376) (lf 3825639449) (lf 1794253) (lf 3178857)) (node (lf 53328528793625) (lf 827469) (lf 136904835915977) (lf 117657945423896))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 15637749897) (lf 44535523139599) (lf 3260675)) (node (lf 10182981059645284720658) (lf 1466419) (lf 14295916693) (lf 3522881)) (node (lf 50029859659787) (lf 33539064487979) (lf 6376087631) (lf 3359091)) (node (lf 123705863954589) (lf 98530627489893313900199942) (lf 129207784521898) (lf 117658213859356))) (node (node (node (lf 43432789794827) (lf 15033172035) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 1712209) (lf 3293467)) (node (lf 30238650327047) (lf 7852171315) (lf 118211594469526) (lf 3457359)) (node (lf 8043492070650799079562) (lf 4094074909) (lf 126459139874978) (lf 3408255)) (node (lf 1400995) (lf 7047028807) (lf 15839592656) (lf 119857371365406)))) (node (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 56628540203047) (lf 99740291179273090748661770) (lf 16443416757)) (node (node (lf 6420178585566483398790) (lf 14630559834) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 14027399313) (lf 3309867)) (node (lf 118209782145159) (lf 12416639143) (lf 1558297154224209946) (lf 3318163)) (node (lf 10805829783) (lf 4094042145) (lf 127558852821158) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 15369355310) (lf 1138699) (lf 1138699)) (lf 7046766631) (lf 7315529805) (lf 2007229)) (node (node (lf 3422740499) (lf 128658296356966) (lf 3422740499) (lf 3422740499)) (lf 3288719405) (lf 120410953375891) (lf 3359035)) (node (lf 828750302635262088) (lf 8120639513) (lf 15101239453) (lf 3342697)) (node (lf 18143888220177) (lf 1745097) (lf 15638012073) (lf 15369175064))) (node (node (node (lf 7453250302387237781643) (lf 113262180548666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827026571307) (lf 12322848423588720623630) (lf 3416479)) (node (lf 117108525703317) (lf 3557187603) (lf 1761367) (lf 3227973)) (node (lf 85231410240267290920763402) (lf 1414163272303001642) (lf 6375989279) (lf 3539315)) (node (lf 88521223381137) (lf 113812943986823) (lf 1941739) (lf 15369207836))) (node (node (node (lf 43433863536647) (lf 117661569302606) (lf 43433863536647) (lf 43433863536647)) (lf 8633913990596238000266) (lf 53331750395921) (lf 3408159)) (node (lf 84023517438318590189256710) (lf 7852236853) (lf 66526426882133) (lf 3277139)) (node (lf 10478020867438799962132) (lf 12685107381) (lf 893029) (lf 3539327)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 15570960560) (lf 126454441230366))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 15638012041) (lf 203417436569682)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 4094042157) (lf 123709085573321) (lf 3178789)) (node (lf 87421443301511) (lf 16443187381) (lf 66526426882073) (lf 3424599)) (node (lf 12684861581) (lf 12684992669) (lf 2007269) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 88859811120682653817520134) (lf 129207314784459) (lf 13872528070710125199448)) (node (node (lf 114908697059465) (lf 15033213024) (lf 114908697059465) (lf 114908697059465)) (lf 25841409253391) (lf 5839167571) (lf 3506479)) (node (lf 1253401) (lf 1515577) (lf 120410617757850) (lf 3539297)) (node (lf 10671546511) (lf 1441222253529661472) (lf 66527500755017) (lf 10200834072))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 12416524455) (lf 13758980237) (lf 8658034785)) (node (lf 10403094675) (lf 11215841098488869093392) (lf 1744981) (lf 3522875)) (node (lf 50029859676187) (lf 136901614297257) (lf 1679517) (lf 3539307)) (node (lf 6509830173) (lf 125358554317000) (lf 1630362445917470762) (lf 10469269532))) (node (node (node (lf 1171471) (lf 15369453626) (lf 1171471) (lf 1171471)) (lf 58827831861259) (lf 114912858267791) (lf 3383707)) (node (lf 17044108140551) (lf 92484965266054652776169490) (lf 12617996333166656897046) (lf 3162443)) (node (lf 102814874558611) (lf 12550758555) (lf 12987084341976450596896) (lf 3424633)) (node (lf 1008894837821505680) (lf 127007486173319) (lf 1941709) (lf 10940039198)))) (node (node (node (node (lf 89070240874630) (lf 13825064995) (lf 89070240874630) (lf 89070240874630)) (lf 1876149) (lf 58829174317131) (lf 2007157)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 11879686315) (lf 123709085573265) (lf 3309861)) (node (lf 118207768879239) (lf 31339772796951) (lf 53332287234073) (lf 3293529)) (node (lf 17044242358287) (lf 1532063) (lf 1612345848116297766) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 102266258800686) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 129207314768011) (lf 136905641238713)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360112928808026126) (lf 50033618214931) (lf 3359031)) (node (lf 48932092911641) (lf 8120639543) (lf 15101288605) (lf 3424615)) (node (lf 2214846493) (lf 680003) (lf 16712016103) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 123157516910646) (lf 13624254603) (lf 13624254603)) (lf 15637815465) (lf 15906480269) (lf 3187075)) (node (lf 14161240211) (lf 11879686289) (lf 5973385237) (lf 3440961)) (node (lf 32437673615379) (lf 833265998702641304) (lf 6510338127) (lf 3342701)) (node (lf 6509830161) (lf 47834057990151) (lf 129758144512170) (lf 102265050841116))) (node (node (node (lf 43432789811215) (lf 13825065027) (lf 43432789811215) (lf 43432789811215)) (lf 129204361732267) (lf 114363102478478) (lf 3211543)) (node (lf 30238650327059) (lf 1482805) (lf 14430126278) (lf 3359055)) (node (lf 120409073901723) (lf 4094124077) (lf 1859683) (lf 3416479)) (node (lf 417827) (lf 1035945575462789254) (lf 15906709681) (lf 10603749406)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 56628003282983) (lf 58829174300683) (lf 13724918087123332661300)) (node (node (lf 113810124955783) (lf 128657222615126) (lf 113810124955783) (lf 113810124955783)) (lf 11879686285) (lf 14027432081) (lf 3309863)) (node (lf 100615985488007) (lf 1396146674501828630) (lf 50033349713947) (lf 3473755)) (node (lf 10551960965571011592206) (lf 102266796621982) (lf 128108608643239) (lf 123154966773776))) (node (node (node (lf 110512261177481) (lf 119858445107246) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 1679437) (lf 16712007864)) (node (node (lf 1204243) (lf 15705350250) (lf 1204243) (lf 1204243)) (lf 97318524477583) (lf 120410953392339) (lf 3506487)) (node (lf 828750302635278484) (lf 8120639541) (lf 14698520733) (lf 3211625)) (node (lf 2214846481) (lf 827477) (lf 136904835915945) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 8560118009301034123400) (lf 44535523106831) (lf 3293443)) (node (lf 86321931657363) (lf 32439284441139) (lf 2007253) (lf 3547567)) (node (lf 50031738740763) (lf 33539064487963) (lf 6376087583) (lf 3391859)) (node (lf 88521357598865) (lf 98531217785703672605851654) (lf 1941613) (lf 119857237147676))) (node (node (node (lf 43433863536651) (lf 15435874371) (lf 43433863536651) (lf 43433863536651)) (lf 6862972516324592599178) (lf 53331750412365) (lf 3490077)) (node (lf 47830836371463) (lf 4094107701) (lf 14430027926) (lf 3490127)) (node (lf 8043618171440365453450) (lf 4094009373) (lf 128658163130530) (lf 3441023)) (node (lf 1466531) (lf 5973352521) (lf 15839592624) (lf 123155906297886)))) (node (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 56628003266567) (lf 99740291233316286277107722) (lf 1117027413064843444)) (node (node (lf 7600842263877932630150) (lf 15369715802) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 15101206673) (lf 3359023)) (node (lf 6715326495144419672198) (lf 12416639127) (lf 12765570287405265141786) (lf 3375457)) (node (lf 10805829775) (lf 3825606689) (lf 1044962122311188646) (lf 128652524994576))) (node (node (node (lf 1006739467) (lf 126455514972206) (lf 1006739467) (lf 1006739467)) (lf 3825606697) (lf 5436448781) (lf 1941693)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 3288719401) (lf 119861130461395) (lf 3391803)) (node (lf 1269787) (lf 94300641405253634983526424) (lf 1843405) (lf 3359083)) (node (lf 2214830105) (lf 1876169) (lf 136904835670185) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 117660227125306) (lf 86321394720907) (lf 86321394720907)) (lf 58827831877675) (lf 12322848423588720590862) (lf 3449251)) (node (lf 954862087250813074) (lf 32439284424723) (lf 48934106587159) (lf 3293509)) (node (lf 85232590831888008332066826) (lf 1414163272303001626) (lf 1843297) (lf 3277173)) (node (lf 123705863938201) (lf 127008023060679) (lf 15906726093) (lf 126454307012636))) (node (node (node (lf 43433863667727) (lf 119860592590926) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 12396576851988690042896) (lf 3440927)) (node (lf 84023517546404981246148614) (lf 12416622771) (lf 53332287348809) (lf 3293523)) (node (lf 10478020867438799962124) (lf 103916399599773) (lf 958565) (lf 83572547584016)) (node (lf 1384611) (lf 15638012103) (lf 129757943038128) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230e1d583b10b19 0x231623983fd08dd 0x1b3433dc7730cf5 0x23263b486a2918f) (w 0x1dcc36648cb8e5e 0x233e0ab8190919b 0x1b52468c0530139 0x234e1d486d58cca)) (q (w 0x1a0c1d486630da5 0x1d9e3b4876691ab 0xea431486cf8d9e 0x23660ab886291af) (w 0x1c7a46dc7730d3d 0x237e0ca88dd8cf6 0x238633387710c89 0x1dc2471c7730e3d))) (q (q (w 0x191438f88e58ee6 0x1af2474c56911cf 0x198439848eb8ee6 0x1d92477c59311db) (w 0x1d9431448e591ca 0x1a7e466869e91e3 0xf1a479c02108e1 0x1a1247ac4850916)) (q (w 0x87415448f78cca 0x23ee3bd864491f3 0x1a1432286650ef9 0x1a943a986808d0b) (w 0xe941b887d691fb 0x240608784f691ff 0x240e2a5854d1119 0x240c44785531135)))) (q (q (q (w 0x24160ab81929207 0x15443fa49078376 0x155c3fb49098a96 0xaaa485c9091136) (w 0x6dc3cb490d84c6 0xf8c450490f8376 0xcbc18a4911911a 0x24561fe84f69227)) (q (w 0xff41f68483078d 0xa441498640922f 0x246e47586cc9233 0x173248ec5dd0be9) (w 0x12342b6491f8bba 0x248e40a800e9243 0x1c8a492c10b0269 0x249e36987238e4a))) (q (q (w 0x1d4c37a49298ace 0x24ae24c856c8deb 0x1ee2496c64b0fed 0x1c9437b492f8c96) (w 0x1aca353c6a70def 0x23742b3465f8cbe 0x24c62a987f491bb 0x1c7c388c7730e21)) (q (w 0x24d633186c49267 0x1c6235fc76f0d7d 0x192c4314935926a 0x24e6325889a926f) (w 0xe9a40cc819001d 0x207400749299252 0x2036406800e9277 0x1a3249ec16102c6))))) (q (q (q (q (w 0x3540fe866b0ea2 0xee432d86e081ab 0x121c1e3466b8d22 0x24fe2b6853f0a76) (w 0x19124a0c3e308d5 0x14ec1e347778eee 0xe9a4a2c53f1287 0x26c43f4947924e)) (q (w 0x15644464949906e 0x24c43f494b8aaa 0x1984352494d9032 0x1b4636882ad129f) (w 0x16142c383890c81 0x22024a8c20d041e 0x3a4a9c93b0126 0x153440a887d0126))) (q (q (w 0x1564447495592a6 0x25564aa89578a9e 0x2566440809b1071 0x20d24adc3270631) (w 0x25642a6887d0136 0x20d42a6883892b3 0x257e24083c692bb 0x25863f8855b10f9)) (q (w 0x25842ae85590fe5 0x212c2a9884c92c3 0x224c2a9889e92c7 0x207e40f800e92cb) (w 0x152c44f4967878e 0x1dcc35749699152 0xc644b6c6cd12d7 0xc6433186b692df)))) (q (q (q (w 0x1da438349718d06 0x1c0a4b9c67f0e0f 0x25d63b287038ee6 0x3a4bbc65f0cfd) (w 0x1d4c3bc48099012 0xab4352c6450d4a 0x1aa633286a892f3 0x212c4bdc32f1131)) (q (w 0x25fe29a83c692fb 0x21624c0c2e10635 0x260e427884b0a02 0x22ba331c6630d05) (w 0x1a224c2c84f065e 0x1aee0fe86bb0eda 0x205644988150421 0x19024c3c6d90771))) (q (q (w 0x1a424c4c5850b0e 0x1b8432dc1fd0cb6 0x182a348c3b905f2 0x1fda32ec65d0eae) (w 0x11ca4c5c55b0a9a 0x153442f498d89da 0x12f4279498f90c6 0x264e35f86b09323)) (q (w 0x1bba4cac2e106bd 0x265e38f86ef8ee6 0x1c4a4ccc4991289 0x1c16382899b8ede) (w 0x20024cec7fb1331 0x16e44a2499f8c92 0x22624d1c6371343 0x214c4cc49a58c92)))))) (q (q (q (q (q (w 0x26a637a8680934f 0x17ea4d5c5af1129 0x192445749ad8bce 0x232435949af8c96) (w 0x23262d889448d67 0x11c423580550139 0x26ce3b486f29363 0x2232498c9310fe5)) (q (w 0x24c6498855b0aae 0x1dc24dac4ad1141 0x233632283a7119a 0x26de43483710fbd) (w 0xcfa46ac8d50329 0x1aee45c833f8d76 0x3824dcc805001d 0x31e06384d90306))) (q (q (w 0x1fca408c811001d 0x262e4c5888f0aa2 0x22b24ddc5710ffd 0x154445449bd8ae2) (w 0x15443f349bf8ff6 0x51c44d481d903a 0x23f40ca49c18fb2 0x12e427949c3855a)) (q (w 0x8ce0f98232938b 0x271e12282490bf9 0x17ec2fb84030b81 0x1ff40a287de9393) (w 0x1c943bd49cb90d2 0x652341c6830ef7 0x161c31946858d0a 0x174c2bb49cd8b06)))) (q (q (q (w 0x140442149cf80b2 0x16c420449d1906a 0xa6c2e949d38912 0x1dcc39f49d58522) (w 0x275e1f384708e7f 0xea24ecc2c10751 0x1b4632182c10da2 0x1b044edc7690eb1)) (q (w 0x277e220843493bb 0x13602680530155 0x10ca3aac7730ea9 0xb4a219c5270886) (w 0x1b443ca47738496 0x21fc4a4808f043a 0x2526033854f0a96 0x10224f0c21d0da1))) (q (q (w 0x1d9431649e384a6 0x464089800e93cb 0x27a648d835e93cf 0x27b617089eb874a) (w 0x226a368c1cf0da1 0x19324f7c8810aaa 0x434389f18ed6 0x97413289f383fa)) (q (w 0x27de3b7875693eb 0x23024fcc263055d 0x1a7c1d349fb865e 0x1934000469f8556) (w 0xff41f7464d8c9e 0x27f601484708c9f 0x11ba4ffc16b1275 0x172a327c4730c9e))))) (q (q (q (q (w 0x1af44ca4a018ae2 0x1af61d386cd0cce 0xc5a501c76f0d41 0x199c3578a0585c2) (w 0xcbc3e146678d9a 0x98c42146af865a 0xcbc4164a0790da 0x213c2a788489413)) (q (w 0x22bc2a7888a9417 0x152c2a7887e941b 0x12241e349ef93de 0x199633286c6941f) (w 0x164a363c32d0f69 0x16042ba4a11843a 0x198435a457583f2 0x15c02c85d48cc3))) (q (q (w 0x285621484729427 0x17dc2fd84030941 0x14c02a85d4942f 0x22042a6887c9433) (w 0x255c48184291437 0x287e19783a8943b 0x1fc2510c5dd0b9d 0x1fda511c54f0aa2)) (q (w 0x288e51188810aba 0xb84321837113d5 0x2896170860c93d7 0x286a513c53112fd) (w 0x20740074a1b92ae 0xe944b68316903b 0x28ae08284f09453 0xd723abca030ead)))) (q (q (q (w 0x1d4c3a24a039326 0x19863308730945b 0x1ac4398c76f0e81 0x2042517c5cb0e83) (w 0x11c2518c93b0a9e 0x1da43a14a338912 0x1d6630385c50eb2 0x17d251ac66506b9)) (q (w 0x84c2cf4a378b62 0x254c2a5894c8b3f 0x25364f78451012e 0x218a51cc5d70b89) (w 0x17f251dc8610a96 0x152c4504a3d8576 0x152c4514a3f9156 0x153c4434a41915a))) (q (q (w 0xcbc5064a439156 0x1b9e3b586e6941b 0x291604b809b1371 0x15b2523c5a50c61) (w 0xf6427b4a49833e 0x293626883c69497 0x29465258a4f89e6 0x16423b4c7690e5d)) (q (w 0x11ca465c2a91196 0x1442374a5387c6 0x14ae29583c694ab 0x170252bc3d908d5) (w 0x29662fa85fb049e 0xaa252dc3e509f1 0x14aa52ec3190d66 0x67c237452b8a52))))))) (q (q (q (q (q (q (w 0xf642248a4e94bf 0x2986125834e949f 0x18da531c60f0c61 0x130a532c3270b4a) (w 0x28b42e44a6789a2 0x257e243895e94d3 0x3a535c94f0555 0x155444f47a98f52)) (q (w 0x27c436c4a6d910a 0x27ca36cc3b90002 0x13ca16bc2d705be 0x7fc00749f189a2) (w 0x29be24c83c683ff 0x29c642685551091 0x29ce3d985550f6d 0x21f253ac4490ad9))) (q (q (w 0x252e4a5887f0aa6 0x2182335c66b03f9 0x1f5253bc85f0aa6 0x1eda53cc88d029a) (w 0x22b253dc7b50aa6 0x20e253ec8890a9e 0x11ca53fc8330a9e 0x2a0604981a900b2)) (q (w 0x18c2541c42908d5 0x94c31a45bf8b7e 0x25b41d442538c62 0x1b43c5496d862e) (w 0x1dbe3b7867c950b 0x239632288e50c55 0x1dd2543c8e70ac9 0x191428c8a899336)))) (q (q (q (w 0x103420a86d89517 0x100c1fe85a0951b 0x172c1ad860c951f 0x7c200803a9523) (w 0x17f254ac2511527 0x1dbc3894a978b5e 0x55c28e88cf0e27 0x12bc25286d88edf)) (q (w 0x2a662d285fc894b 0xea43168a9b8576 0x124c5374a9d867a 0x104c0a3851c8927) (w 0x1d143a9871694df 0x1d1620985cb0a32 0x10c23a9c1450321 0x13e254fc3c7096e))) (q (q (w 0x16452a4aa187c6 0x146c499856480b3 0x191434181929267 0x1c943ad468380fe) (w 0x1bb252ac7190c0e 0x420e86590d96 0x178e2f185cc883b 0x15a2376c977062d)) (q (w 0x6d43d5497788f2 0x19143bd8708836b 0x1dd63ba86448ef7 0xee2551c3830f95) (w 0x4dc3d546e18dc2 0x2a9e08887aa954b 0x18c2554c4750acd 0x238c2b14aab8bda))))) (q (q (q (q (w 0x1c9438447718ee2 0x238e332877c8e13 0x1ae2556c64506c6 0xc5c3be86b98dae) (w 0xa42794aaf8c8a 0x7345434ab189de 0x11bc012846a9567 0x2ac41f684ee956b)) (q (w 0x1e2404787e8956f 0x11ac55a83ee9573 0x2af60dc87e89577 0x18da55fc0f90321) (w 0x2b062db859d048e 0x2b0e2db822b0b39 0xfaa36ec6dd0771 0x2b162cd859d0056))) (q (q (w 0x18c2563c3e70b45 0x6d43f44ac98b5e 0x3c4f38105036b 0x102c2e94805900a) (w 0xd8a565c25913cf 0x73c3c44acd82ae 0x2b462118aba959f 0xee2569c1570a39)) (q (w 0x8f42d646df8dbe 0x2ae256ac58d0b26 0x1eaa55cc1bb039e 0x2b5e28884f3020a) (w 0x159a3b8c7710c89 0x265e037845d132e 0x55c0a38aa3105d 0x1c6639287189547)))) (q (q (q (w 0x1fa256cc1730a4d 0x191256dc82f071e 0x3e418b48e391c6 0x51c0a68ada95bb) (w 0x173402d843095b7 0x238c1af4adf8b9e 0x282419e8aa691c7 0x1cbe4d9872e954f)) (q (w 0x26ce3228a890a35 0x13ba544c3cd08b5 0x16bc2fa4ae187c6 0x2b96037819295c7) (w 0x2b9e28d8adb0f95 0x8c2176c1f705d9 0x161c30f423183e6 0x15de0fc85768c3f))) (q (q (w 0x9da175c1f705d5 0x7d413c427783ea 0x9f60fa827c84f3 0x8d213dc1f504f5) (w 0x160c2e0423583e6 0x25364a6890a8b83 0x9aa522c0931489 0x15ec2d5426b83da)) (q (w 0x107e1d6841e8b57 0x9b220dc3ad0835 0x15ec2d6426d83da 0x185e2bf86168b5b) (w 0x88a173c1ef05cd 0x15f42ed422383d6 0x12d61d784b48bb7 0x89a134c1ed04d1)))))) (q (q (q (q (q (w 0x7ac112422783d6 0xf5e1d583d6844b 0x15ca1eac3ab07a9 0x25644c5457383e2) (w 0x25564aa898a92b3 0x274a574c1051389 0x155c46749d387b6 0x241e2a88906919f)) (q (w 0x107235dc8290d75 0x7e44e7441d875a 0x24264a48908939f 0x2a324a4c1ed13e9) (w 0xebc25249f5875a 0x24ce2a58932894b 0x24d1c9cd1345 0x196400046578cae))) (q (q (w 0x194632880008cb3 0x2329c6530001 0x1a1c0fe40018caa 0x1a1e34481fc8cab) (w 0x7f2344c68b03f9 0x1a3c0fe468b8d1a 0xee636d83b883fb 0x1912346c77d0c89)) (q (w 0x1c9433b46458ef2 0x19e636b86788cef 0x1b8a347c76b0e51 0x1dac33646d78ed6) (w 0x1a4e3b586928cdb 0x194234cc76b0d31 0x1db434346518eda 0xee63b683b88d0f)))) (q (q (q (w 0x1a22329c7630ca5 0x1d8c36e46898ec6 0x1b763a887388db7 0x1a2a000c7510001) (w 0x1c74338468b8ea2 0x19d638e86748ce3 0x1bfa371c71d0dd5 0x1c7438746eb8e3a)) (q (w 0x195e38e86568dff 0x196236fc71d0dbd 0x7cc00746598d96 0x80e101800e83e7) (w 0x3a0fcc1f9001d 0x7d400741e983d2 0x7de0fb800e83eb 0x3a100c201001d))) (q (q (w 0x208c00746cb8fce 0x1c763e4800e8e1f 0x3a392c82b001d 0x1e1c0074729904e) (w 0x1e0038210801f 0x842005c00b0421 0xec42b9400d801a 0x16042bb42118af2)) (q (w 0x15de4ab89588ae7 0x1dba39cc55b157d 0x15c4e747518aae 0x1dae1e4846a8ec7) (w 0xd7a3b6c4131511 0x1c0fb476f8d7e 0xdc41d241f78016 0x169c2d4866a8ef3))))) (q (q (q (q (w 0x1e1e47086cc8efb 0x1ce23b7c76f0cf9 0x179c52c47c9828e 0x11844d481928fcf) (w 0x1c6456d851c9047 0x1fa2413c41311f6 0x15421a482b8326 0x2566238846b12af)) (q (w 0x65407b80f10cb1 0x1cb632c872c939f 0xea2544c05304f5 0x1b3c3164a8d8f0e) (w 0x17d415d85a50752 0x19643804abf8bf6 0x3400389b88e03 0x38c0d44aeb8016))) (q (q (w 0x12b456d89b295db 0x23ec331819095df 0x1bce4ed86f295e3 0x146c28e84b313e9) (w 0xf2422d4af38aaa 0x250e41e894295eb 0x1cca57bc6d50749 0xf342c685190e32)) (q (w 0x1e1c1d247338826 0xc1f7847095f3 0x2aec21a8afb80aa 0x2bfe16a860a95fb) (w 0x1fa2580c3931059 0xcf45524b038322 0x13da552c327154e 0x183c3034b0581c6)))) (q (q (q (w 0x2c2636f873a960f 0x16aa585c5dd15bd 0x842586c6870e6e 0x1544dc472d8e5a) (w 0x28ac08789b8961f 0x1b941eb4a2b89e2 0x128c2794b118cb2 0xc9c30786349627)) (q (w 0x295652a8518962b 0x2c5e2e282850bb5 0x20f45754b198b96 0x2a2e2098a8a95d7) (w 0x139428c84530ac5 0x23ec383899b0e46 0x20d425687770eea 0x167258dc8331072))) (q (q (w 0x244c2d28b1d8426 0x282441782e10c5a 0x1fa41c9838f105a 0x189c12185aa9413) (w 0x1d9c2b8860111ca 0x1cdc3a58b190eee 0x2a2c25483b90db6 0x1cde3ba87310826)) (q (w 0x18b42ca8aa709ed 0x29640dd85a51412 0x1cdc42085dd0bea 0x158c23a847908ee) (w 0x2a1c35c87670e46 0x20f4346877711f6 0x165642188311076 0xe4c41782e11059)))))))) (q (q (q (q (q (q (q (w 0x20e42ca8b1a954f 0x13ca2cac8371066 0x151c1e34b198216 0x19c0d44b1b8a8a) (w 0xf2428d845f027e 0x42c58c84f70946 0x1f2a58fc1bb0fd2 0x2c643f48a6f0a8a)) (q (w 0xf1c4208a8b0946 0x2c8641e85e70bba 0xdac55283090c81 0xb3c57583a70752) (w 0x17ec3c482bb05a2 0x2a962b3847508f6 0x2c845528561163d 0x1b5428887ab1066))) (q (q (w 0x1bdc3ba899b0d1a 0x1f2a552c8fb0e46 0x2c7e41e81471636 0x210c4e88aa5106d) (w 0x2c640c687e8954b 0x128c28e845d0ace 0x2a2c4cd86f70e46 0x636209877511f6)) (q (w 0x165641c8aa50b29 0x1902552c65b0e9d 0x71c30787cb070a 0xb3c2d28aeb0c4e) (w 0x1e242fd85f505a2 0x1d9c2b1847508f6 0x23ec3bb8a870e46 0x2c861678aea8c4f)))) (q (q (q (w 0x1cda591c1cd0f55 0x1cde2b1847908ee 0xf24592c4a309dd 0x13bc06684c2964f) (w 0x2cae1ef8b2989ee 0xeec1de8adf0aea 0x27442af85950bba 0x2bca2cac84108a2)) (q (w 0x51c57881930026 0x7740eb87cb0fd2 0x6ac2b3847b0f12 0x166a579c8031076) (w 0x1962596c3df0b62 0xf240aa846100f6 0x20c458c84ef0fd2 0x104c28e86f71006))) (q (q (w 0x12cc25188fb0e32 0x63423b86e11516 0x14443d58af30b2a 0x20ec4e8850d0a12) (w 0x1c6433185151062 0x63642188fb0e46 0x21022cac5dd0c4d 0x1c8c0c685950e6e)) (q (w 0x210c418883b11f6 0x16561de8b2a831b 0x8c2313c56f0c11 0x2bce01387378222) (w 0x166a595c19d09e5 0xff42fa4b2f87be 0x100c2fb4b3187fe 0x42c27b4b338bf6))))) (q (q (q (q (w 0x2cde15d83a8966b 0x12d259cc3df0b41 0x2cee30486070186 0x2cf62ef84270b99) (w 0x6d2223c4470159 0x6d64028119021e 0x2c0a402c4bd1371 0x13da581c0e30216)) (q (w 0x71c3e54b3f8792 0x1cf25a1c5391683 0x2cb45134b458cb6 0x20dc5a18a86968f) (w 0x2bdc3934b43831a 0x1684122873695ef 0x16c4599890109ee 0x177441e8a2707be))) (q (q (w 0x289c5988a2a9693 0x17342178521107a 0x28ae2ee8b490aea 0x1c025a3c83d168d) (w 0x181c3048b3b0186 0x164c01e86230442 0xf244dc882d0b1a 0x13cc2778ab10222)) (q (w 0x1404401883115ae 0x1c0628887ab0a12 0x195420785d90b89 0xf432c864d0dc2) (w 0x20b44dc82e30432 0xf4427b8111021e 0x184c2c6858f0792 0x12f4303860d0c46)))) (q (q (q (w 0x20c441d87010946 0x20dc284850d1006 0x20fc2b885110f56 0x1da44ed8731168e) (w 0x21042b987770eea 0x14443d589d11456 0x63441b88431686 0x42c0dd87e8831b)) (q (w 0x28ae01982568bb3 0x167256bc40b08b9 0x13da5a1c5a307fe 0xf8427b4b4787d2) (w 0x2d2e59884ee9693 0x2d2a46ec8dd0321 0x1b341d44b4b8bba 0x43c08289b8969b))) (q (q (w 0x2d462eb85fe969f 0x2ca25a9c3cd09c9 0x2d425aac3bd07fa 0x38c5894b518b4a) (w 0x20d45aa856c96af 0x14b43e5883715de 0x20e441e89450a86 0x16c42ba4b59831a)) (q (w 0x2d6e2ee891d15be 0x20dc2a188270f95 0x209e0c688390a5a 0x15ac4138b5b1081) (w 0x2d644a2853f0a5a 0x63441c8451107a 0x4f406280e0831b 0x2d5c28d40c58276)))))) (q (q (q (q (q (w 0x2d6619383a4904f 0x14de29b8533078d 0x9aa5aec60f0c65 0x2d1a344c6890d36) (w 0x46427b4b5f8232 0x239e473856696c3 0x24725b1c24b0c6d 0x159a5b2c4750b72)) (q (w 0x23ec3918b65038e 0x20f451385390f96 0x2d9641b8839031a 0x2a9a5b3c02b0461) (w 0x2d9c2cd4aa7871e 0xfec3354b678b3a 0x2dae5608b6696d3 0x13da5b6c5b50726))) (q (q (w 0x2db40c64b6f87be 0xe94193863496db 0x18241b881c70c1e 0x276c1c78aa7105e) (w 0x2dc634686d50eee 0x18ec1938b370bfd 0x11d42dc86310c6e 0x23ec391818d0ace)) (q (w 0x2dc25b9c68d0daa 0x1f2c5b6883f0ae2 0x21042b98a270a72 0x20e40c6883d16ca) (w 0x2d9a5b2c8370fd2 0x16745608637063a 0x92c59084a096db 0x17d2590c5f70bea)))) (q (q (q (w 0xf1a5b8c5df092e 0x16d42cd4b758b72 0x2cbe2da8b2e96ef 0x2cca583cb070c61) (w 0x2dca59bc327166e 0x289c29c87cb0362 0x2d9441c8837107a 0x201640284ee96cb)) (q (w 0x18ca5b9c5af16d9 0x20da5bcc61b0686 0x181a5b2cb650a5a 0x6425bdc77713b6) (w 0x16942c84827904e 0x2dfe5608aea96fb 0x2bac52a828f13cd 0x183c30d824b0ade))) (q (q (w 0x2b242fb863716da 0x279e25685dd0b5e 0x73c2b38927166d 0x1124590849d0f12) (w 0x17d431b861b08ea 0x11442ee85af1592 0x18c2590c18d1072 0xd1c31b4b378c32)) (q (w 0x16ec5b185f696db 0xcc09d4b818bba 0x17342218ade9707 0x15d45c3c5dd170b) (w 0x14542288b211713 0xa3c1694b2196ca 0xef41e089429717 0x110c2ba85cc971b))))) (q (q (q (q (w 0xffc4a185af0bbe 0x150c57349439652 0x2d9447d8719095a 0x14544a14ae79642) (w 0x20d45908b8d16ca 0x24724a1c18d15ce 0x2c845c689430926 0xe1c5754943907a)) (q (w 0x16bc0c64ae7870a 0x20d45928a8a9643 0x15c42c683c9079a 0x1ddc3b48b21107e) (w 0x16945b289431082 0x2c962f48b7e9643 0x17d42cd847515e9 0x15cc47d86f7164a))) (q (q (w 0x2d944a188410826 0x63459086310c36 0x2a8c56d815c95eb 0x9a434e83690cea) (w 0x182416a835b105e 0xa1402386310c1e 0x17142e5813f04b2 0x276c39884b30a3a)) (q (w 0x1ddc3ba8a8b0e32 0x2bd441f857111f6 0x2104209818d1642 0x1dd20aecb651286) (w 0x7342b2418d93ee 0x20be2568b528ceb 0x20ba4a1c1cd0ad1 0xb3c2ff477b8ef6)))) (q (q (q (w 0x2a8e5738b40905f 0xf1a573c0e90321 0xd2431a4af58892 0x1eac28189429643) (w 0xd2c59149438692 0x17a43204b2395d6 0x2a8e5918aa3164b 0x20aa3b5c40b0ed5)) (q (w 0x128c293813f034a 0x1c7c47b870309ca 0x2ae403385650e4e 0x20cc235846f0792) (w 0xf8c2cd41a582ba 0x146423a876a9057 0x1c2438c856309ca 0x20cc47088fb0e3e))) (q (q (w 0xf5a591c4ad02ba 0x196420e86e50766 0x146c00d80490176 0xf5e27384e50a32) (w 0x11ba20ec29304ed 0x15c42c64b419572 0x2d961e4883f16a7 0x2d4a5bfc46b1282)) (q (w 0x2d942774b538792 0x19aa5b2c4a315c2 0x1a1c3554b8d8472 0x23cc27b42c7858e) (w 0x15d448f468787ca 0xf1a479c9410d57 0x13bc3e583d90a8a 0x146428e84a315b6))))))) (q (q (q (q (q (q (w 0x20f4479840b0846 0x102c5b2851891e7 0xa1c5b44adb96fe 0x6ec1d283a9150e) (w 0xc7c3f4882d05b2 0x12a421b84f3154e 0x18241e3823d0946 0xf241ec85930c0e)) (q (w 0xc9c41f8b290ae2 0x18dc415860f0c32 0x15cc56d85a50c62 0x20ec41e88f31082) (w 0x57441988031062 0x1c6447086cd0a2a 0x1ddc4ed876911f6 0x23ce26983c6847b))) (q (q (w 0x131c36b870b0a25 0xf241f98b2907aa 0x1b5e2c7858d003a 0xf8c385c4d11651) (w 0x118c2f14b6595c2 0x178e5aa8b29078e 0x186431a82531545 0x20f45b285750bc6)) (q (w 0x13dc57985a28bc7 0x2a8e1f1882b0b6e 0x1fa236bc4dd0dad 0x183c30481bb154e) (w 0x15c436b85a50c62 0x21042b98aa3107e 0x7343d586210bc6 0x276c2b185671066)))) (q (q (q (w 0x23843bb871f0ed2 0x57428a823d08ea 0x21c4dc423d9072 0x291446845e3811a) (w 0x102c23985d10042 0x13dc25184b90a32 0x118c2e645d189de 0x279c35545d18ba2)) (q (w 0x3ec58046d78816 0x273c05d87e90c9a 0x2d041e4806709d6 0x200c418846b08de) (w 0x2daa468c15d1066 0x250e2d786371286 0x19342d283d30b19 0x183430780c10c62))) (q (q (w 0x20fa4f3c5710c0e 0x234423a89e71286 0x15cc20889870dc2 0x20c441d86d71082) (w 0x1c7c27d84ff1006 0x1da4384866311c2 0x102c591877713b6 0x1c6428c851b0092)) (q (w 0x19d236bc4ad11f6 0x1b5c41a46758a06 0x159a11ec839047a 0x1e243f481b911be) (w 0x11d403385e3034e 0x20cc214846b08e6 0x2dfa2f1c0e302ba 0x1da40e684211552))))) (q (q (q (q (w 0x1eac1e385a50e3e 0x2cbc41588e10eee 0x178c42085731546 0xf8c25e84b709ee) (w 0x20cc41e883515c2 0x20f451346d782ba 0x10a423583db11a3 0x91c18e823091bf)) (q (w 0x16d423986370046 0x237c46883db151e 0x20dc0ae88330852 0xd245b545b5847a) (w 0x1eac2d788d18c6e 0x237a4a1c50311bf 0x15cc4a18a87039a 0x20dc41c86d70b6a))) (q (q (w 0xd9c29345b5847a 0x14c4dc8277097a 0x18c236bc68708de 0x237e513863b0806) (w 0x17342ea82930dae 0x2012149c83d0852 0x2dfc2c6842b0792 0x289a36bc6870ae2)) (q (w 0x250e277880587b2 0x18c430786070946 0x15c441e86d70b4a 0xb8c32c49e79082) (w 0x1b94306882d007a 0xf542518111036a 0xfcc00e84ef09ee 0x20c42c6858f0792)))) (q (q (q (w 0x2c4a00ec8351006 0x18c430786070bb2 0x7343d5801d0b4a 0xfce41a85670ac6) (w 0x276c1f9847513cd 0x23843bb871f0ed2 0x20d414988410ae2 0xa4e41b815d1066)) (q (w 0xffc1f9c63b0c61 0x10a42e68abb08d6 0x10a42e688df0aea 0x289a2ecc575107a) (w 0x279e41e88df8b72 0x88410c804113e5 0x6ec57883190d0a 0x9fc16c87e901f2))) (q (q (w 0x2bac41684b1154e 0xd241a686070c12 0x18dc307861b064e 0x19d43d589e70c62) (w 0x15c440188311076 0x276c32f88e10e3e 0x13742ec88410eee 0x20dc41f85750526)) (q (w 0x8f42da815d1066 0x2c3c238423d9072 0xa4e1f189410d0e 0xf8c14980cd09ed) (w 0x2744591429395c2 0x12b41eb45b5906a 0x17660da84f687af 0x20ca33ac4750ee1)))))) (q (q (q (q (q (w 0x2ca23b8c15d16ca 0x11ba416c3bd07b2 0x177452c49e780a6 0x17742e84aa3907a) (w 0x73c2b3871f0e22 0x12442418789078e 0x15d44168aa308ea 0x574419883d0ee2)) (q (w 0x20e441b85b5106e 0x12f42f145b5847a 0x20cc1f18ae109ee 0x69441a45d182ba) (w 0x10a44e88675034b 0x20e22f1c15d1066 0x16d421486ab0ba2 0x16d42f1815d1066))) (q (q (w 0x1eaa2dac23d1072 0x174628884f7169e 0x178e0ae82931065 0x28240e78b1f104d) (w 0x23dc35c87110ece 0x158c393871f0e42 0x11d441b88431072 0x100c11e84910f12)) (q (w 0x16d42b9882b0bc6 0x1cda2f1c15d1066 0x174427b87ab0006 0x12dc57045d18a22) (w 0xa4c2018483078e 0x168c12485d10bc6 0x20e441e83e31056 0x16d42b9823d1086)))) (q (q (q (w 0x20da149c15d1066 0x20d40d285d19646 0x178e55c8470834b 0x4fc068c0d901a1) (w 0x1fa454e81930f56 0xe4c36a88f70ece 0x1c8425d83230642 0xf1c4dc82310e4e)) (q (w 0x16c403380230aca 0x166c23885e30492 0x574419883d0b46 0xc861ed8a2681b3) (w 0x694210842b01b2 0x17440ae8833107a 0x274433a8573106a 0x8f442188390526))) (q (q (w 0x128c27c40d98b6a 0x15428c81b5034b 0x6d623584710816 0x1fa4237808f159d) (w 0x175c2e281bb0816 0x6d4149c3d914b2 0x20cc54381b5907a 0x23ec38c857102ba)) (q (w 0x174641f87750e62 0x128c28b8b0309e5 0x188c2eb86070b8a 0x1eac0da8adb14b2) (w 0x20dc2e88511105a 0x15c40ae8833107a 0x1da447d87190cc6 0x1dd4398877713b6))))) (q (q (q (q (w 0x17620dac843107e 0x2a1c149846b0856 0x15c40ae8833107a 0xa4e41f87750e62) (w 0x128c30386230dad 0x6d428a82930e02 0x1da42b8815d1066 0x210c41f877713b6)) (q (w 0x1e2458c8abc836b 0x188c30384910946 0x159c28887ab003a 0x13740da84750ac6) (w 0x1c7c2b8815d1066 0x1ddc4ed876911c2 0x178a00ec843107e 0x1b620dac56308ea))) (q (q (w 0x17142e384390096 0x16942d385f50bae 0x163425384b10032 0xf242c984e509d2) (w 0x2a1c2b18475036a 0x20ec00e883513a2 0x57441988031062 0x1c24470871f0ae2)) (q (w 0x1cc43bb876911f6 0x2104421883f0eea 0x8f441c85b501b2 0x3661de8548803b) (w 0x6d62d482190b1d 0x65211ec605062d 0x102c237429381f2 0x174619383148b6b)))) (q (q (q (w 0x295a2ecc483141d 0xeec56845e38912 0x1aae46987268ceb 0x11c236bc24b0bf9) (w 0x1c061f1894112ae 0x2932390c3d912b1 0x1c441eb47378886 0xf5e2b2871f0e06)) (q (w 0x11ca3b8c5af1055 0x15cc5b9478987ce 0x209e13385ca9007 0x1682415c22f158d) (w 0x2b82117c22f07ce 0x20ee1f184f7019a 0x16dc41fc34d0c6d 0x234e1ed8b769083))) (q (q (w 0x139a4abc2450461 0x1ae42e849d1895a 0x28260b081a88ba3 0x15b252bc4ad09c9) (w 0x1c142754aa392be 0xd82553c4ad0a32 0x2bbc41a4aa9926a 0x1f2c4a28837105a)) (q (w 0x574419883d0a86 0xfcc2fa415d803a 0x251455cc5b90f97 0x74296815c957b) (w 0x57630d8634803b 0x20e2567c61b0c71 0x20f455e4ad18c96 0x19244214abd95a2))))))))) (q (q (q (q (q (q (q (q (w 0x266255ec01d157a 0x745688abd107a 0x20f63328360803b 0x146a4ccc6610b19) (w 0x3340f94abd829a 0xf9427b4ad1804e 0xbe405c80d495b7 0x8fc144812d099e)) (q (w 0xe9c0bf817d0a36 0x1b5433c8711074a 0x2e61b887270e3e 0xa2421f84cf0d21) (w 0x3560bf817d047e 0x149a096c1611011 0xbe625e84f908d2 0x1eb221fc33d10b1))) (q (q (w 0x21644c185110216 0x121421a44cf8abe 0x1494239469188e6 0x4b2292ca5b07ca) (w 0x104c426412d82c6 0x53c0a9865894b7 0xaf415f865495df 0x150429e83c695e7)) (q (w 0x2c0621e85da8a83 0x2c0e1b683350749 0x7f2587c4971359 0x18da58fc2bd057e) (w 0x2a565498a9504aa 0x214c006800b1011 0x8c15b89569647 0x255e0038b22856f)))) (q (q (q (w 0x174a591c09508e5 0x8a42ce4b418896 0x2d9604d8470969f 0x1c1628f870509c9) (w 0x2da62e784450861 0x23ea4abc85312ad 0x9345494b778c96 0x8d25bfc0ad0162)) (q (w 0xa542fd42358492 0x51c2ab8192971f 0x2e4e2b985a29723 0x2e561f2808d08e1) (w 0x11aa5cbc2e10c11 0xc041754b998912 0x11ac29a8a0e8603 0x242c25b8a23137e))) (q (q (w 0x288c4df88051316 0x1a1a402c90b1316 0x10ac1e3881d0912 0x12f425b88050842) (w 0x242c511898b137e 0x262c4df8942900b 0x2016402890b1446 0x20762778ad109ed)) (q (w 0x198618c86610b25 0x242e10282c91391 0x289a4a1c6a90555 0x28a24c5c9ef1152) (w 0x26fe1b88643065a 0x24ea4b6c32d12d9 0x134457a4a0f8232 0x277c2384a238a4e))))) (q (q (q (q (w 0xcb44b783a493bf 0x27ca4b7c64306e2 0x190c4b64a298506 0x5b40b58a3092db) (w 0x2012568c9ef100a 0x44c40c4b9b872a 0x9241184b9d8232 0x13da124c59b0b46)) (q (w 0x240c4f78b9f87c6 0xb7c10d86569743 0x2c0c18b8319163e 0x1d1c36a86b90752) (w 0x10b445182630b96 0x15bc0e6832d0816 0x9243db803d08e6 0x4640858b9d034e))) (q (q (w 0x21344308ba101c6 0x190c1f18393071e 0x226c48189ef100a 0x205c44e8b9b106e) (w 0x12443ca4ba190e6 0x2c1418c4ba38582 0xcb41d486cd12d6 0x2e8c59a87b7039a)) (q (w 0x69c27b4b3588e2 0x213410e8643166a 0x9540594b358726 0x2e962fe87950b82) (w 0x25ac5d3c2e10629 0x87432183a90d9a 0xf1c57488189753 0x2cc222804f152a)))) (q (q (q (w 0x1e5423785fb0162 0x2ea415d82c11746 0x2eae1ec83e51212 0x206407081630351) (w 0x134c0648309129a 0x1edc0858b19026e 0x2134193832d0c6a 0x28fc59a83e50726)) (q (w 0x226c5cd88371742 0x2eb640289ef1206 0x6a406781631031 0x1f5c047810b1632) (w 0x7340e387950f6e 0x2e8c5d24baf839e 0x24245d482bb0582 0x2292484c3d91756))) (q (q (w 0x2ebc484832f175a 0x21344308b3507ca 0x25a44028393071e 0x20dc44d890313de) (w 0x24265d08a3f1736 0xaa259ac1cd0f6d 0x70c1d34ba184c6 0x35c09b4ba386e2)) (q (w 0xc9c19687b9174b 0x2e8c3ec8ba7109e 0x1a8c46d865f0d9a 0xe4c4278643055a) (w 0x240c089838f10c6 0x23c3cb82c100ce 0x152c41c880513de 0x22aa351cb9b1212)))))) (q (q (q (q (q (w 0x27bc351821d1076 0xe4c4278b9b1072 0x240c40289090a96 0x6a406784f28d47) (w 0x201448181130d46 0x2e5402c893a8d47 0xb043cb8bab8922 0x1641f2893a975b)) (q (w 0x135409b4baf88e2 0xcb43dc8bb19632 0x1f640e18ba9064e 0xf1c56d893b02c6) (w 0x25a45d587970906 0xe3c4318393109e 0x24545cd8839175a 0x253440281a9175e))) (q (q (w 0x27bc484854b0d46 0xf8c4554bab9206 0x2b6c49d8a811756 0x152c48189ef100a) (w 0x2ea2540c6a31212 0x2eae19682c10392 0x1244237804f16fd 0xf8c51f8bab0f2e)) (q (w 0x218c5cd883913de 0x46449d894d071e 0x2a0408587b90d46 0x20141c9884f1206) (w 0x1e5a5d6c9090a96 0x2ece1608baf8922 0x1b541d481c9175d 0x9242b785cb0e8e)))) (q (q (q (w 0x2ecc52e821d1156 0x102c21688ad04c6 0xcb45d6847108e6 0x464085893b0f72) (w 0x1a8c4a68a8101c6 0xe4c1c7884f10c6 0x240c484854b1072 0x2e6c402864313de)) (q (w 0x24ec04b87888d47 0x10a4511816d02d6 0x27fa3c4c8a9100a 0x118c511890982da) (w 0x22a4351880507ce 0x41c080893a929b 0x288c21584650352 0x27fe45486a3100a))) (q (q (w 0x2a3c3c4894d1725 0x84c351821d1156 0x20123c4cb9b1072 0x1e24427494d8726) (w 0x12ec1e34789929a 0x174c29383db089a 0x98c45684291506 0x289a52ec8a904b2)) (q (w 0xb84306856f1686 0x2a0645486a30946 0x168c5c9c56f0b95 0x102c2148469115a) (w 0x1cc44fb8a810a4e 0x218c52e82ab0d42 0x1e5c4a982c1071e 0x2014033808f012e))))) (q (q (q (q (w 0x22ac10984510d46 0x20e44a6884f043a 0x11c2350c7891736 0x22a435186a10642) (w 0x2534427821d1156 0xc863c48b9b1072 0xc84484809713ad 0x201410e88ab0f12)) (q (w 0x213c5cd88390d46 0x2a6c2c84321929a 0x1b0c4a788ed0552 0xf24456826306c2) (w 0x20e455a84710852 0xdc409f83211736 0x5bc43181650fb2 0x242404b89d71156))) (q (q (w 0x1af2350c8050d46 0x70c5d746bd8c86 0xdc43508bb30d7a 0x5bc0b288630fb2) (w 0x20e43518805027e 0x1a864a6884f1736 0x27fc35ec4030c6d 0xc9c4c2832d0f72)) (q (w 0x1e26350894d109e 0xab418c806715d9 0x1f624ffc8db12d6 0xe8c1b88a5d8a72) (w 0x1e244ff86cd1503 0x1a8c40286431766 0x25344278b9b1072 0x2a023c4c6a10642)))) (q (q (q (w 0x24ea540c6a30c86 0x11bc08381010856 0x2a6e35188050352 0x254c5d18ba50fb1) (w 0x23c04b81a70f2e 0xc9c19687b91536 0x114440286431502 0x1e24350894d109e)) (q (w 0x19c54d87b89503 0x236c4ff82ad065a 0x20e44028a810d9a 0xc844a6884f1736) (w 0x2a4a190c7890d42 0x2cc12a84711536 0xb043cb85fd011e 0x20143c483210576))) (q (q (w 0x218c3508b9b1072 0x24ea190c805071e 0x286c04480831322 0x2892350c805034e) (w 0x149c2ea84a30ade 0x1545a3809e8f13 0x96413188ad0f12 0x22ac46d87550556)) (q (w 0x7241d489e10d9a 0x282c50d8643065a 0x19c1c788630726 0x1e5c1608805034e) (w 0x25365cd88390d42 0x1ee450d80251201 0x25363518321129a 0x218c3218ba314b9))))))) (q (q (q (q (q (q (w 0x20e41608805071e 0x98c53e49ff9736 0x1d5415587898f12 0x14c4ff86cd11b6) (w 0xb044a6809f00aa 0x1a8c03386a10f2e 0xe4c5058b9b1072 0x20141c788630642)) (q (w 0x22b4217891e8d43 0x15bc1248a430ae2 0xc5c35889f70c1a 0x2e6c25184ed05c2) (w 0x28c4071838f10c6 0x1ee419681190226 0xe4c5058a1b0216 0xf7c124494d900a))) (q (q (w 0x172c2b8898b1156 0xb8418b86b5145a 0xe4c5058a1b0ae6 0x2e6c41c8a7d04c6) (w 0x10bc402838f10c6 0xcb44a685270816 0x42c08987b91462 0x1a840d480e30232)) (q (w 0xe4c5058a1b0d46 0x286a217c8050642 0xfa42d146a189e6 0x2536109821d1156) (w 0xc5419386351309 0x182c2b7860f129a 0x1b0432f89db0c1a 0x1a8425182e106be)))) (q (q (q (w 0x2b440d187d906e2 0x218c217813f02ca 0x20141c9838f1416 0x286c5cd88390d46) (w 0x10742e643218642 0x9427b441d8baa 0xc842a7854d10fa 0x1a8629c87d2885f)) (q (w 0xb04321869f06e2 0x15d45b783c68d83 0x29f42e985d5089a 0x1e440e786c104c6) (w 0x2044041805500a6 0x19c35184b7097a 0x20cc2a6887d110a 0x20141c7885d1736))) (q (q (w 0x13cc21783210a9e 0xc842a6854f10fa 0x10be160896c80a7 0x14e40281a700a5) (w 0x1b063da81130f51 0x1c3c4a6c3e30b45 0x7e400781f313c2 0x24c0338a4512aa)) (q (w 0x25b64028097011e 0xe24c5c1a71009 0xc9c27b813b07b2 0x3c19081cf12da) (w 0x25c4aa81ff011e 0x24c40488050126 0x262c4028053012e 0x25c04987a90726))))) (q (q (q (q (w 0x4d24aac80500a6 0x32451389ff8802 0x11a644984690a4e 0x148423584050269) (w 0x12ec0648893078e 0x1084511846a8977 0x14e43ea4a318776 0x1a7c53ec371148b)) (q (w 0x149c214889704c6 0x12ea34fc2c10c86 0x1a7c3da84691462 0x224c3c9898f039e) (w 0x5ac1c782f90aee 0xc842a686a312aa 0x2014029808f00ce 0x98439644699316))) (q (q (w 0xb84155860d04c6 0x86c36688db0eaa 0x1b444f083a90946 0x72c16086c70d3e) (w 0x21c43c9884b131e 0xbe41c785771026 0x190c05b816b0726 0x19c190854d0d46)) (q (w 0x262c4028053011e 0x25b217cc469024e 0x24c1c98809065a 0x3c0e58805012e) (w 0x23c04b846905f2 0xc8440280530126 0x4dc25b80e080a7 0xc9c19687a91632)))) (q (q (q (w 0xbe40e389ea85f3 0x2024406871d0406 0x11a64f58a0a85f3 0x1ecc27b801f0275) (w 0x71c2348327065a 0x1494505885d0fa6 0xe4c190854f05f2 0x5b40b2813f071e)) (q (w 0x201402986a30352 0x136c18480e085f3 0x25f436381370c6a 0x1a8c0d48165064e) (w 0xe4c190854d1096 0x1f540e389eb100a 0x59417c884b131e 0x6a41c9838f027e))) (q (q (w 0xc842a686a3100a 0x1cfc5c942f980a6 0xe9444a86cd0b46 0x98c4b78371043a) (w 0x2014321838f131e 0x102c0e08b9b106a 0x1a8c2398429112e 0x14c190854d1436)) (q (w 0xc842a686c68613 0x11c4244853688d3 0x1ed423483090faa 0x201408380270052) (w 0x286c07180530d46 0xc26190854d1126 0x11cc23783fd1445 0x12ee215816d08d3)))))) (q (q (q (q (q (w 0x248c08b83091095 0x201450d88930976 0x14c190854d0d46 0x15c4517411785f2) (w 0x203419682630632 0x1ca4404821d071e 0x168c20584290e1e 0x12ec0f981f908e6)) (q (w 0x25bc29b871c8613 0x8741c7880d039a 0xc241f183d90e1e 0x153408586c101c6) (w 0x46425d811b1012 0xc2608c84bb1372 0x10ac0b6898d0a4d 0x12ec40f83088977))) (q (q (w 0x26fc35043098232 0xe3c42e81cd05c2 0x42c1848a0b0f66 0xbe407181170236) (w 0x153c3518b9b100a 0x2a3a08bc0530642 0x26fc52242f98426 0x212c3da81cd05c2)) (q (w 0x38c0898101131e 0x5ac1c981a9071e 0x1a8c4028053022e 0x922029c3210a9a) (w 0x85c4f9411787c6 0x11342a44309843e 0xb8430543218c82 0x14960ce80528977)))) (q (q (q (w 0x293c2394577900a 0x1aa4154469f88de 0x20e42a588368d43 0x1b1e21685728d47) (w 0x1b46427854b1099 0x232a351cb9b0d45 0x17d413182bb0b4a 0x108c2228a410bf6)) (q (w 0x13441e3891708de 0x13cc27b83c907b2 0x28ec5cf8a3f043a 0x1b444b4838f15b6) (w 0x108e35188050726 0x1a8e1d8857913e5 0x2014029819d0845 0x12dc52589668847))) (q (q (w 0x16142fa46d189e6 0xb4c2fb472d8b06 0x8342c185850922 0x108434f473f8412) (w 0x1a7a368c6d1103e 0x1b44215846f0e7e 0x15dc56d84f3097a 0x22a2211cb9b0846)) (q (w 0x288a2bbc8850a9e 0x289c4f7469f922a 0xffc27b46d18aee 0xc9c31b8a0c8e7f) (w 0xf7c5218ba9103f 0x1cfc2fe82bb09ee 0x2e6c53f81ab0da2 0x66434f83931416))))) (q (q (q (q (w 0x21744f7857700a6 0x108c402838f0a9e 0x1b344b583149073 0xaa412c87889197) (w 0x29fc4f788db0eaa 0x282c02981991736 0x282a3c4c8050726 0x207e4028393103e)) (q (w 0x8742b7859d1485 0x1d543c4860d0426 0xaec40f83a90d9a 0xb84368873f0bfa) (w 0x128c34f883910c6 0x27bc0d586430a4e 0xe3c2bb8b9b14fe 0xe4c50580530332))) (q (q (w 0x13ca2bbc8050846 0xd7234fc9ef0a42 0x15da368c3150542 0x201429284230d3e) (w 0x8c01285a28847 0xeec48a87208047 0x20140cf84228a4b 0x2e6c4ae442380a6)) (q (w 0x134426045778846 0x48a390cad90d3f 0x11a23c4c0030012 0x108c4818a1b143a) (w 0x20e634f8526903f 0x17da491c21d1155 0x175c15d897b1356 0x17241d383a50ae2)))) (q (q (q (w 0x23ac51686cd0b96 0xb840d5835d0d86 0xf74519495594fa 0x225c131895492bb) (w 0x212c234881f0816 0x286c2bb86431126 0xe3c4c7819f0726 0x240c40280530332)) (q (w 0x2ecc2fd49558846 0x17241d385d70576 0x1b0c4758a2d0d9a 0x102c0d5864306ba) (w 0x22b41318a1b08d2 0x6640cf88a9103e 0xb842bb890300a6 0x213c211838f131e))) (q (q (w 0x20141c989550a9a 0x1e5c076842e8333 0x1f640e881d30f72 0x213c170819906e2) (w 0xe3c4c789550a9a 0x14c0d588050726 0x1672029c5770846 0x11d454c41998b5e)) (q (w 0x10be221846e8847 0x252c2a6c48d00a5 0x25122bbc0530ada 0xb844df464387b6) (w 0xe3c4b18a7701da 0x7543eb81ab0726 0x24c40ec8a7b0aa6 0x228a2bbc57700a6)))))))) (q (q (q (q (q (q (q (w 0xffc1f748058ae2 0x240e2b88608903f 0x1e0a4aac5b90be9 0x1e424b1c07100fe) (w 0x258e4b187f100da 0x213a4b4c07f0d09 0x5143e949239246 0x1f624b6c85d0fe2)) (q (w 0x17842e7496f828a 0x6ac05a890e8bc3 0x262e51a868c92f7 0x219c00580071019) (w 0x148c533498d801a 0x1c00586ca8a47 0x263e3fd800d0ff6 0x190430fc4d70c3d))) (q (q (w 0x26fe5a183ea9373 0x17961c085e51371 0x242a018c0310269 0xef4261490b8bd2) (w 0x1e8a4f5c4f707da 0x1eda4f7c7e30a22 0x17f2505c8a50a22 0x15cc2ce4a0d8926)) (q (w 0x28762ee85f69437 0x1172517c41308b5 0x15c442a4a318826 0x105420684a49467) (w 0x13cc558811e881b 0x22c04286ca882b 0x22e46583a2810b 0x96420985d30ffd)))) (q (q (q (w 0x1fa403882ab08ba 0x125424d83c6894b 0xb2c164898e892b 0x28d626b8af49197) (w 0x1282137c26f0bc1 0x92c2fb4a3b8782 0x21c04686ca947f 0x166c1fe89c69483)) (q (w 0x263a521c5bd0b3a 0x4d2525c2cf05a2 0x28d43204a4f806a 0x29de2d785f6946b) (w 0x1aa43778ad70949 0x192c2b387270e3e 0xb243f48963039e 0x1fdc02984750576))) (q (q (w 0x1e0c24487f10932 0x12962f48b33093a 0x1f140e2864b11cd 0x11d425287f50a72) (w 0x1e0c24c87f700a6 0x112425044a5893a 0x1fec2528945094a 0x1bbe29885d88943)) (q (w 0x2e454347e98ff6 0x1fd405cc14d0ace 0x14c3fb864b0fd2 0x1e0c0e184a1091a) (w 0x1f1423a87f90fca 0x28d41c087ed070e 0x12863fd85e9094a 0x71c3fc87e50171))))) (q (q (q (q (w 0x14c43fa40b98c96 0x14c3fb83c70172 0x1f14250849f092e 0x28d41c083870fda) (w 0x17a43fd8475094a 0x186c1be86408173 0xa1c21c8b8c8943 0xe942b3858f0b8a)) (q (w 0x1c7c4768a2d0752 0x2384322850f0daa 0x71c3258a870d1a 0x26ec193834b0f4a) (w 0x1fe43f787e50c6a 0x1ffc2af805305de 0x1fa64ed860c894b 0x1ff431885a50949))) (q (q (w 0x14542a484c71592 0x1fda252c17b0abe 0x1fd43e284a5128a 0x17f42dc8a271636) (w 0x175c226861b0ff6 0x2aca252c4a10bba 0x15262af80530c96 0x18c253ec61b0c61)) (q (w 0x2aac2528a7f8bde 0x18e2252c61b0942 0x17d42fe863b0496 0x28fa540c99d0b76) (w 0x16ec12986370c76 0x2a6e2dd86d69527 0x263a0c6c18d0c11 0x632252c4a51526)))) (q (q (q (w 0x1fac3fe82e11376 0x15cc12383470b3a 0x183c2dd8b810c6e 0x14c32584a50fda) (w 0x1fda0c6c2530abe 0x27b20c6c18d1502 0x1fd43e28371029a 0x192c0e68a271636)) (q (w 0x1e943f589450fee 0x1fec193834b0686 0x177432049ed8b72 0x29f44f686349503) (w 0x1fb40c6898f0c36 0x104c3fa418d894a 0x27b6209851c894b 0x1632549c49d078d))) (q (q (w 0x141f6472f8e5e 0x171a559c4c31652 0x16dc2ce4ad184c6 0x2b5e05c85fa8b6f) (w 0x11ba191c32309ed 0xcb45464ad98852 0x1912576c1cd0c96 0x1eba477c57111de)) (q (w 0x1ee257ac86d0a0e 0x22ba5a1c5010a0e 0x2d0e5a187c30a06 0x2dbe44785110f69) (w 0x22625c9c5110f49 0x21f25a1cb4316de 0x2ada5b7c7b30a06 0x130a5cdc4ef07fe)))))) (q (q (q (q (q (w 0x127c4b14ba389a6 0x10d44624ba5891a 0x6b45734ba98776 0x13bc1ff863695cf) (w 0x161c2c18630975b 0x1e0c0e787f69767 0x11045a0490f921e 0x2ed606d813c9683)) (q (w 0x19625dbc07f1091 0x24a25dcc6e100e6 0x2ed2494c371038e 0x41c4044bbb8696) (w 0x101c09e4bbd8202 0x13742bb4bbf8b82 0x148e06785228aef 0x2ef2520c08f1481))) (q (q (w 0x155c5694bbd8212 0x7de00681f695a7 0x27425e0c48912a9 0x83448549d18aa6) (w 0x1d8e2c087629217 0x1db2537c55514dd 0x1574572476d8aaa 0x24162ab890495cb)) (q (w 0x2dda149c55b0525 0x7c43514b778aa2 0x179610585e48d47 0x2c6a3bdc5550ef5) (w 0x15543a24bc3841a 0x1c162a987048e8b 0x1df2184c1eb0611 0x156c4e7477d8af6)))) (q (q (q (w 0x1cce2ac87328ab7 0x2a724e7c649157d 0x152c1eb4a9d8c92 0x295e2a98a5687af) (w 0x2d6a545c5551515 0x154c5534abf8776 0x2d6e1b888cc954f 0x20632986690101)) (q (w 0x2832334c8671319 0x15c42c7498d859a 0x2f1e2148468978b 0xae01585990469) (w 0x17da11ac4410861 0x193a2ccc5830b0a 0x102c3824bc980b6 0x9da382c46f0792))) (q (q (w 0x2f2e2e785cd00b6 0x1b2a5e6c09712b9 0x1c9204cc099012a 0x22ec003800b001a) (w 0x26fe4df85a2979f 0x2b5a5e8c4130b95 0x32c0ba4ad78bd2 0xee203803a82eb)) (q (w 0x181a032c44f00c9 0x187c592444f895a 0x2c00681f897a7 0x7ca5eac581000e) (w 0x1a2c3644bd7801a 0x2f6602886ca8d93 0x2f625edc6190c69 0x4443d24bd98042))))) (q (q (q (q (w 0x2f7e4fb860897bb 0x11825f0c4ad0e65 0x15b25f1c8fb0dee 0xe543d54be58356) (w 0x2926524847097cf 0x29425f4c52d00a5 0x67c0ce846f0886 0x29ec02987bd0ada)) (q (w 0x2fa43db85570f4a 0x29ca0cfc053091a 0x67e029819f0a5a 0x294626e81190d81) (w 0x1ef4005800d0f51 0x1ca253dc7bd000e 0x22dc006800b000e 0x3400381f497d7))) (q (q (w 0x2c003881097db 0x21225f7c885001a 0x1f5a5f8c887043a 0x64c4828bf3828a) (w 0x2f862b88be097eb 0xaa25fbc5af16cd 0x226a3abc6090eae 0x2fca5fcc8810826)) (q (w 0x1d0418a4bf382ae 0x1d423a0c21d15a2 0x15c43a04bfb8826 0x132c584474185c2) (w 0xfd412085ad0876 0x164c2e5860d0c12 0x98c3a082a90b1e 0x28b4476894f0ae2)))) (q (q (q (w 0xc5435889f70d6a 0x2c9235ac21d05c2 0x3a43da47418c5e 0x98c42b4b0981f2) (w 0x191c4734bfd908a 0x191c2888a8697ff 0x300602988630f5e 0x2c00680071275)) (q (w 0x1c740e2800e9807 0x716005800d000e 0x1f12602c64711d1 0x1fc2603c14d02ae) (w 0x212a604c5550aae 0x302e58487ad01d6 0x28c642b8a311091 0x23f615588fd1209))) (q (q (w 0x300a606c00b001d 0x1c3874c039152 0x22ce459800b001a 0x2e9a607c21d174d) (w 0x98c10e82a90d66 0x213c43188ad1156 0xaac353845c8d67 0x175c20585c88d4f)) (q (w 0x23f603688fc9823 0x22fa350c6a10d19 0x17f2609c859043a 0x15744114c158922) (w 0xf3403f84609047 0x306607c8318982f 0xab415480431451 0x30760a28ae69837))))))) (q (q (q (q (q (q (w 0x17e260fc2590551 0x6cc1d245f98922 0xb7c18d4c21865a 0x9aa612c0bb1847) (w 0x309e1ae835f008e 0x15fc11d82fb03f9 0xd2c1a1811e9853 0x26ba615c0090006)) (q (w 0x1fc4e14c2d8c36 0x30c632f8980985f 0x223225dc4ad0975 0x104c45e4a45948a) (w 0x30ce22f845d079a 0x243442b821d1179 0x6cc3fe4c35855a 0xcbc5464c378f7e))) (q (q (w 0x30e61e6845e951b 0x147261dc1d90ad9 0x2c6c3ea4c3d9552 0x192c4498929187f) (w 0x55c03681929253 0x23f613188fc9883 0x25da621c06d0fe5 0x8b456349778a1a)) (q (w 0xaac00a8226845b 0x641124ac78552 0x19543498ac6844b 0xe041be8814958f) (w 0x311e0338470988b 0x16d24ebc08d13ad 0x28b42e345b580ce 0x8e01189be9893)))) (q (q (q (w 0x26fe043842b08dd 0x18ca625c1530c99 0x8a42db4c4d8b5e 0x16de2d2859c8453) (w 0x17ea627c34b0c69 0x20f43464c51893e 0x15440dd8af8907b 0x177c21385d28aa3)) (q (w 0x15b429e8494884f 0x223c3c987d50bbf 0x6ac0dd81b7035e 0x2d0c6024c539126) (w 0x2d0e44780531132 0xae262ac0f50c99 0xe1c40a4c5784b2 0x16cc50e4c59870a))) (q (q (w 0x17a45998b1a98b7 0x317e572887c98bb 0x2ca630cb33144d 0x317c3c94c63806a) (w 0x132e265861698bf 0x24fa632c6930ca9 0x224c029896103be 0x212c170885e92c3)) (q (w 0x5143b78c1c98cf 0x132421c86d88edf 0x3bc07a8045183b 0x2b4c28d85650ace) (w 0x1c6439188cf120a 0x192c1af86c50cc6 0x22341f8888f02ae 0x258429c8b1b0a86))))) (q (q (q (q (w 0x204c449889110e2 0x5144f449618fe6 0x16e4567881493d3 0x223c4a282c90596) (w 0xe84325832712fa 0x2b3e44982bb074e 0x3bc07a803f0c99 0xfe0a287530326)) (q (w 0x31a6029852d1261 0x5fc144803f0ca9 0xd7c36286770cc6 0xe9c1d2832b0652) (w 0x212c409889110e2 0x16e4506403f828a 0xa264a2817f8a76 0x192c324888f1132))) (q (q (w 0x1f544f48acf007e 0x1fcc425889312c2 0x10c60e403f98d2 0x15942b380ef01ea) (w 0x64c1b18ad30a36 0x23ac38887230322 0x55c36686d30cf6 0xd8c49a8ad292c3)) (q (w 0x3d43268043008a 0x55c0c8819301de 0x15942548512926b 0x19ec4cd871f0a36) (w 0x7f437f89350cfa 0x21c4197832b0caa 0x49c42588131122 0x12a6325815707e2)))) (q (q (q (w 0x1e4c0ee849d18c5 0x24d40338655058a 0x204c44888710326 0x11fa37fc2bb02ae) (w 0x1bec13582c50826 0x1b7c1dc869d03fa 0x159c02584c90872 0xd8c569851b0aca)) (q (w 0x19ec35f899b0e3e 0x12a41d486ff0cfa 0x223c0ab864b12c2 0x2c6c2a1888d07e2) (w 0xdc41b687d50a72 0x2244438803f06de 0xa7c42588131126 0x2e3201fcc690fe6))) (q (q (w 0xc4c2b2836f0992 0x2c0c1d484390a36 0x266c32f871f1842 0x19fc33d896111ba) (w 0x233c3a8864b0cfa 0x22341f8888f02ae 0x21c429c8b1b0a86 0xcb440988931122)) (q (w 0x1f541b8876e8097 0xfc3da8c0b0096 0x212c42f8c6718d2 0xe543f98c530fe6) (w 0x12e0ad8aac807f 0xe5a189c2e111c5 0xf245be43f1807e 0x164c1fa85ac88ff)))))) (q (q (q (q (w 0x309447144a98b1e 0x1bee34686b905be 0x76c37fc49f0ad9 0x1dbe16087930ea3) (w 0x18c42b7860f172d 0x237642585af16d6 0xc5249aca030629 0xc6a198c331042a)) (q (w 0x225a4b0c2af031e 0x53c62549e984c6 0x3152567c6551407 0x98c4c54b6b81de) (w 0x256e071895a9317 0x2e3634686b9181d 0x164415d85a51439 0x195c009801b055a))) (q (q (w 0x225c130825b03fa 0xb844c5835d0636 0x1da4607832b0652 0x1bec35f86a90d72) (w 0x21c43ba868d0eee 0x192c02988131122 0x217c425821d111e 0x1a3237dc03f106a)) (q (w 0x212c42f8ba70d72 0x2e5e447864b00a6 0xd74607c2a10745 0x1dd434686bf0daa) (w 0x212c42f8b9705c2 0x192c029803f106a 0x6ec3f94b97911e 0x2e5e4be8b96983b)))) (q (q (q (w 0x1832610c5e7078d 0x844265c6090996 0x195432d868f0ec2 0x312e1958329184b) (w 0x96c6258c0f0629 0x27dc36a86b906ba 0x262c3ba868d0d7e 0x217c409889105c2)) (q (w 0x14c01f88351096 0x2e5c310888f0c96 0x192c5c646fb8df6 0x195c130804a971b) (w 0x183430880bf096a 0x1bac3ba89f70c12 0x2d0c58085c88097 0x195c09381cd0092))) (q (q (w 0x2ab450180bb01fa 0x1d3c025821104c6 0x195432d86710d1e 0x2e9c198821b03fa) (w 0x1a3455787310d72 0x21c45c682e10eea 0x20d442588131122 0x223c3258053007e)) (w 0x217c37d836d06de 0x25c97d1132 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,11677712430),(17,8523413693231168536719),(21,128106460790951),(24,7416311777694326096007),(29,1049431082355728518),(31,963872587053916246),(37,9150593984536696504406),(38,6494024117452704669832),(41,1835103),(44,114363102093451),(50,1067447680156934282),(64,1582191371073917348503010435743750),(66,6457072074813548388382),(69,38687840089188797795139622),(76,7637740263321761865758),(92,114910576230430),(98,64079857652130375701569672),(99,12080865429),(104,64383048328715367900954771),(106,25942769221037435847080815516898551768567796441114),(108,1008926176990273692),(139,69823804979453883109982342),(150,6715331001493094449206),(174,16711614645),(186,8043492070650799120522),(191,1121521666641961136),(198,136900741677086),(204,136904701657254),(207,10201325592),(210,118210788769875),(218,13208413748962376736809),(226,564555065922452715531917860897),(244,80273610948643),(249,91819019944070),(250,94018043199622),(251,1026919683100868776),(252,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(264,194620672491619),(273,10846928735012546469894),(274,10847144907794660253719),(275,10847144912192706764806),(276,1121523315976298665),(278,1040455772629491847),(279,1044962121035997319),(280,819750800968704134),(281,1035923583082487942),(282,981899631557959818),(286,11437508292489815449622),(292,8523413684433464967302),(297,16712106153),(308,10994520702001000833034),(309,10994736874783114616842),(310,10994736881380184383498),(311,129207784300717),(315,837765199746654346),(316,1053944579064430763),(317,1053937981860438154),(318,1053944578930204810),(324,136904500322480),(329,10551929453568162258958),(347,100067437764751),(355,247603725700719154157431570448),(363,16616688732438838669006218255830958086),(371,11289668611578937106450),(373,100067639189650),(374,102266662445202),(380,127007620407335),(384,134702389682322),(388,2089335797133173826439968242941962),(393,4722789854223926747162),(400,9003020034147788226716),(401,118210789040295),(408,11437526291494759424041),(415,2434136757675242939008448914014232),(476,14499591248083033849922),(490,12027664488512367419398),(491,174242186203510610874964936510403669934112),(504,963872587053776982),(505,16712048872),(518,2028466291749516073564784185065478),(522,7933045807683017572498),(525,12175256455500821782538),(526,8670987639222433071242),(527,12175328519691929477130),(529,11812020305),(531,129207314784426),(535,114363102503054),(537,8634062630277010899082),(543,1116992766971658265),(547,62871706699349633019265160),(551,1666395640378908759),(564,8412701699742960402574),(575,1612416773058781222),(585,125359426797777),(586,1026944424327389329),(592,136905036882101),(594,8043492043707663343646),(596,108816532174561988472799270),(605,13651113082135461191735),(613,13726043988679308247090),(615,74960116147105199498666038),(657,1728667),(658,8634058129426230091926),(661,125359426855112),(667,125359024046237),(672,125359426699421),(676,6510280729),(678,14027448415),(680,576514082644361247),(685,8296213655892576140887563882840074),(697,1917155),(698,1884387),(699,14630510679),(714,127008224501961),(716,1876144),(719,1044962122311188519),(725,1621353597059530792),(726,1621361843598065704),(730,114363101437967),(731,127008760971369),(735,136905573867689),(736,1117020816129196200),(744,1950160347168391206),(748,125358554357967),(749,200118431744044),(751,1026944420837302417),(752,129207784284330),(753,118211393175753),(754,136355213959341),(764,1062977069301235857),(779,1675405039931916340),(783,16645005492),(787,203424885801010),(801,1040456873349341383),(802,28455207006),(806,14351864145614343323654),(807,8486466158039661658246),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,229255959691314),(815,3449143),(816,31133455732197912253612054),(817,3514655),(818,3547451),(819,1445687919737495574),(820,837768498281513018),(821,2028448957264014187371642338213922),(822,3186967),(826,8671005660219488985293),(827,3514653),(828,3547421),(829,3383583),(833,38689094571364202219560986),(834,4722789838828884639758),(835,118211460325511),(836,2150183021712667094620374800023562),(837,14794739135668052885538),(838,28992077918),(839,3187043),(840,579421832554398342737652990090),(841,3186983),(844,3186987),(847,14363025554),(848,4722789847626051567654),(849,29922832695026112912244742),(850,20335034462),(851,232756908816962640674497576974),(852,3547439),(853,1589841040964452384),(855,136349642858551),(857,4746653367379271061052676632870959),(858,2434154102740137023413956483932207),(860,3547447),(861,614054529363309102598229131288),(862,136903225057464),(863,3416379),(864,48060409819999336426815512),(867,124808462950539),(868,11695686131284848214050),(869,711649014735487006),(871,3088705),(872,6369444156507045711141828766867503),(874,3547457),(875,127557308981417),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285353),(879,14942313105852063088706),(880,15052993570294320398402),(881,3318091),(883,3187019),(886,1292563883072307222),(887,125359024120015),(889,3039567),(890,3481935),(891,3514703),(893,8265105217608932311100),(895,15100805265),(896,70730683825120790760251596),(897,3383639),(898,4219253764885110406635521900691482),(899,3449175),(900,3514711),(901,119861197562054),(903,1035908187906162790),(904,3383643),(905,2842911),(908,3514715),(910,702641815480746012),(912,8080637785668265853067),(913,3514721),(914,1116972981198831736),(916,1053922586415644778),(918,1876176),(919,1508763056686776390),(920,3416427),(921,264950604278852041168223092815),(923,125358487199944),(924,10551929453568162258970),(927,128107534688406),(928,1121524412937871533),(930,3948044634570608992298),(936,15100797073),(937,86441664356061815668711446),(938,3383667),(939,35062464555869065940647974),(940,4280131072690821414986),(945,129757607059595),(947,3449209),(948,3449191),(949,114363101438023),(950,100949254004974105169363023),(951,8301998690906501685295),(952,1121523315976626383),(953,833263249520951440),(954,27918336094),(955,28186771550),(956,11806492700365767835677),(957,4722830403664949731407),(958,2454431560583041301546289728946210),(963,21542994014),(964,963870386017198219),(980,684627416971264024),(996,86441553801710807428620317),(997,16712007888),(1011,9150621013832518705352),(1012,231453774987314),(1025,136904903024814),(1026,1053962166485147738),(1028,819735405792378934),(1030,837749804301860922),(1032,927821796849270862),(1034,963869287847886934),(1036,981864992377716826),(1038,118210788909194),(1039,1049465171377447046),(1041,23879015370781403396653070),(1043,13355924648406880313355),(1045,1040455772629557383),(1046,119861197529289),(1047,1062977069368320145),(1052,986405979695562898),(1053,127008023109779),(1054,4722789854223926640666),(1055,136904768299161),(1056,136904701190297),(1113,1035926881885814886),(1121,196819561537603),(1122,113813011112078),(1123,2629919),(1124,128108608651489),(1125,810745251451093022),(1126,576512433376854048),(1127,10551947470165694996502),(1128,9187523510829667696793),(1129,1121523315976560841),(1130,316941061880069820791631560718),(1131,38690090862208706440200224),(1132,8264979067335235330075),(1133,3383599),(1134,916150893226812046532783292475),(1135,136904835891419),(1136,27717009502),(1137,4722789854223926706202),(1138,4722911482202540408888),(1139,576514084926259232),(1140,4722803383716452892704),(1141,3383611),(1142,3481959),(1143,4722848424660931493926),(1144,15200693644017212915768),(1145,1103507267192979656),(1146,1026937277300465809),(1147,3547423),(1148,11142297321521979711530),(1149,28723642462),(1150,264946673646399610962649014289),(1151,792347517355773034457127649312),(1152,118210788794503),(1153,1666395640982986802),(1154,10551947470165694996494),(1155,10551974509357457203214),(1156,8265127720761850642528),(1157,136354878316717),(1158,11142315338119512449038),(1159,123155906691105),(1160,8043712770668483002454),(1161,1396182408629731366),(1162,118211527385238),(1163,8486529211183694143622),(1164,16375980203),(1165,2629947),(1166,15772483792),(1167,15772434634),(1168,15101190304),(1169,8486511180284925698087),(1170,7932820615056929751176),(1171,2892097),(1172,529898786684215225064555503664),(1173,15101141152),(1174,123155906568222),(1175,123155503915032),(1176,119861130018911),(1177,38689205305894383349137434),(1178,18136064262251954405982246),(1179,123157785616442),(1180,123159933100122),(1181,1008886590141939808),(1182,6862904954082770862138),(1183,125359426756768),(1184,1040449725382910154),(1185,1950085030084952078),(1186,15302664392),(1187,1589841041232887840),(1188,2170465435547780508135207559380998),(1189,119861130412127),(1190,1040455773166624934),(1191,3481903),(1192,15369453724),(1193,67705712620638843091812430),(1194,136905037054153),(1195,819754099772031030),(1196,8634058125577939419334),(1197,1396217599444312102),(1198,113812943519879),(1199,1026944424327389391),(1200,6288294709540321106910483858055195),(1201,927828394320977935),(1202,125908712865887),(1203,7822338331537795268742),(1204,38689094571364202219560982),(1205,3383607),(1206,7600896314770914394139),(1207,8264843959344266731547),(1208,1292563883072208918),(1209,2810143),(1210,3088727),(1211,871548477747684348346489184288),(1212,4722789847626051534862),(1213,67707520536664406315245599),(1214,1117010367546572857),(1215,125359024144584),(1216,1396148323769171990),(1217,9150593984536427307062),(1218,1117015865104793657),(1219,14315123807345938333762),(1220,1876156),(1221,38689574254271261716135983),(1222,8560316194625559060625),(1223,810742502202261534),(1224,120410952876179),(1225,2580791),(1226,1414163272303042586),(1227,2596388618047743773859212368797713),(1228,1400676665629884486),(1229,3416411),(1230,123709085171742),(1231,136350046101534),(1232,136904835891425),(1233,16711950520),(1234,136353804197974),(1235,123709085368374),(1236,2744607),(1237,1121524414682021974),(1238,13960323248),(1239,16644833409),(1240,62871780463815627174445190),(1241,576512435457507354),(1242,1035947767908458579),(1243,1035930179346415677),(1244,136355281076404),(1245,1053929181136314398),(1246,1053965465020031072),(1247,986402681496150155),(1248,8265123215508995563547),(1249,232747236229651964539936358414),(1250,118211795402899),(1251,13960028327),(1252,9150648036531136495784),(1253,8486340030308973068315),(1254,16711983288),(1255,8707800018039760945184),(1256,1540281106246066198),(1257,127007486189704),(1258,129206173802669),(1259,1040445877024596103),(1260,11806492698715896414225),(1261,3449203),(1262,3039547),(1263,70730204160228680669446282),(1264,255044362147287244147764895758),(1265,7674750867052342616200),(1266,15200693644016407478328),(1267,936862535503929483),(1268,8634040044099287244843),(1269,569518312461494248219866185862),(1270,12765628835850292420634),(1271,9150287705671201398812),(1272,14430150806),(1273,2028404384168011861222355525255174),(1274,2028466290842674116885172300431366),(1275,3416435),(1276,11142315338119445266446),(1277,1117021357562339383),(1278,936862532081139847),(1279,7416487421928285585556),(1280,1630361895893024810),(1281,117570471193471488694116358),(1282,1396148323836420118),(1283,9150422825756194070571),(1284,5903674262249538740366),(1285,9150566928848098377817),(1286,1044960472976752816),(1287,67707778714526292569571424),(1288,13208332681418425950255),(1289,129207784136843),(1290,1058466322848465038),(1291,8707872122370828664976),(1292,129207784038539),(1293,128658431598758),(1294,15772483760),(1295,11806492734450561318944),(1296,15772434602),(1297,8412701700842472407194),(1298,1666385743700254775),(1299,15302615240),(1300,16616688737389691836617105506075492358),(1301,70124486732194071539032209),(1302,3481963),(1303,100949253964441708053258310),(1304,6774904225824438227951665614864398),(1305,1035927977034801206),(1306,1062974870412394684),(1307,129757875929289),(1308,1630433364417462346),(1309,8265100726655300206736),(1310,15570960433),(1311,129757942849705),(1312,932325396946477086),(1313,127008761258153),(1314,117653784674332),(1315,16712106089),(1316,1013424279260807327),(1317,810745250310135838),(1318,125358487208136),(1319,7416311777694326096017),(1320,7932816107608877383704),(1321,1040449725315760270),(1322,4280086029547252367434),(1323,1540281106246066246),(1324,9150648036531136757960),(1325,8043600130098720235574),(1326,123159999938588),(1327,936862535503847583),(1328,833265998702715032),(1329,16712007797),(1330,16710967353),(1331,14631461010),(1332,1914089222441615402),(1333,1914056233065988110),(1334,125908712800351),(1335,12765628834200219279389),(1336,981897980679020598),(1337,981897978665754648),(1338,15101173920),(1339,136905037242544),(1340,8043744272225300602907),(1341,810742502202212376),(1342,16712007861),(1343,136905574162609),(1344,16376488124),(1345,1058466322915647686),(1346,6715263390866586460175),(1347,576514084926324768),(1348,1053937981860438159),(1349,576519582283087951),(1350,4722911470105294929952),(1351,127007620407462),(1352,916185040805901156987932467227),(1353,1026937277300441233),(1354,136902553567369),(1355,136904701509808),(1356,13960085609),(1357,136903157817513),(1358,113650833896797565387800601),(1359,564565645462391544464620978314),(1360,1040449725517127830),(1361,1026944424327372960),(1362,13466573562360965169186),(1363,409875399813152790),(1364,1562782060006162458),(1365,136905574162641),(1366,4722789853673566847002),(1367,4722789852024635015190),(1368,14430126215),(1369,69521278376647797188968648),(1370,114363102478471),(1371,1035946125889749192),(1372,16711811273),(1373,8486466158589753508040),(1374,12765570287405265018909),(1375,1058465773159825609),(1376,136904701657257),(1377,1121523315976364201),(1378,8560329705974331457736),(1379,411078048925814595148352666896638757109794),(1380,16712106215),(1381,129758143275051),(1382,11584965138294637936671),(1383,16616688732437931716369072554770653190),(1384,13355929156955920621615),(1385,1558295503815794719),(1386,891425031574011810672575840326),(1387,96768634372126),(1388,1058466322915647630),(1389,118211392749703),(1390,11437373169657520209951),(1391,8707921672962785788108),(1392,127008023134415),(1393,136905037242576),(1394,10551893412126692425745),(1395,86441664338046867269173273),(1396,118211795427475),(1397,810743601982406702),(1398,436900844592824345),(1399,123615100291544634567647238),(1400,4722789838828884672534),(1401,14315123789751940145186),(1402,9150422813659485626426),(1403,1589841041232953376),(1404,576512433376919584),(1405,69521130771167260804972683),(1406,579425459663930110651060027592),(1407,203421664575570),(1408,200118431785004),(1409,11806492700365566509081),(1410,14430027799),(1411,1666468766894800978),(1412,963853886832238615),(1413,1058470171877425356),(1414,259998239548003133278107533346),(1415,13758759057),(1416,2068998919981883390543564107759622),(1417,14429634643),(1418,16711065657),(1419,110025605509579661912916011),(1420,118211594150041),(1421,15302459549),(1422,127558852821031),(1423,14905419600110645796898),(1424,136905573720217),(1425,932356186829086859),(1426,16376103085),(1427,14429085767),(1428,119861197570246),(1429,118211594166431),(1430,127008761372873),(1431,1121523315976626377),(1432,15839338695),(1433,15839338672),(1434,981868288160776225),(1435,16712007893),(1436,1044962121573015718),(1437,111838108835818465202454612),(1438,129207784661197),(1439,14429634631),(1440,129206643695786),(1442,13318999609771288756258),(1443,127008022642823),(1444,118210990096519),(1445,129207046389961),(1446,1855553418979311648),(1447,1044962122311000233),(1448,114361021341801),(1449,1612398075187101799),(1450,119861197545673),(1451,14429085719),(1452,1441253594174554144),(1453,4722789853673432547357),(1454,136904768422005),(1455,127008022716551),(1456,118210788843655),(1457,136904768364713),(1458,936862535235526815),(1459,8560329705972183711912),(1460,71032730812578762820239498),(1461,117570471175457090184601610),(1462,136904768413865),(1463,7896134288640320413774),(1464,129208187199633),(1465,136904701657262),(1466,1121524415622447308),(1467,28723388447),(1468,136904768413877),(1469,576524530555273298),(1470,1612416766616059942),(1471,62871485144761566481203340),(1472,16712032425),(1473,6789163015433339715729),(1474,1062978719844090062),(1475,129207784653006),(1476,129208053088462),(1477,797232803033186448),(1479,129756332269741),(1480,10551947455322220896270),(1481,5829855740962542395422),(1482,968388282986668167),(1484,113813011112134),(1485,1049465171444646094),(1486,8043748777478558138458),(1487,127008023109782),(1488,11142315338119512449062),(1489,134704805863570),(1490,1013424825727049743),(1491,1396148323836420134),(1492,8634058125027780444298),(1493,31133345002193323802435601),(1494,1121514518809747640),(1495,1008921229388414992),(1496,64987621946012021447401622),(1497,2040037),(1498,6789217058629136621704),(1499,7600878243190485016591),(1500,136126905203972540194209550650157849239558),(1501,9187293788211378331784),(1502,716156463526002742),(1503,614088687900872197106937569428),(1504,136905037045961),(1505,13423190173),(1506,1612347497450889254),(1507,8670996655768945770638),(1508,69521130766643865874161798),(1509,8707921672960638042284),(1510,113812943659143),(1511,1116991675178483832),(1512,13355924648408021327914),(1513,136352059785389),(1514,124806650757288),(1515,68915413320611904489603206),(1516,5829869268257387700254),(1517,16711852216),(1518,7932924197298468274200),(1519,229255959822386),(1520,3948071662766047027279),(1521,4722789864670293966862),(1522,15101198369),(1523,87421375332376),(1524,1794143),(1525,1053941280395296874),(1526,8412526040113959207050),(1527,927840490828922958),(1528,8486430115490425069607),(1529,981870484633411611),(1530,708167594684214036332414230542),(1531,9187519004478308466856),(1532,8265123242997524987979),(1533,32342123337929553864810518),(1534,8633913996085943459883),(1535,544988887534665760),(1536,8264979098123574394912),(1537,1008905284121591904),(1538,4464548966684519170080),(1539,711654509138894875),(1540,113260301639771),(1541,963870386016215063),(1542,564555065922452710034360025104),(1544,1630433370859986986),(1545,9150620988537844391975),(1546,127557241798801),(1547,826975079550868842794516340767),(1548,11437373169657520111647),(1549,3367548648892260790728930442054176270729756678),(1550,963857188186144801),(1551,1360181098931675174),(1552,130307430449352),(1553,11437247068317056942099),(1554,61479228956678916948735770943967002658),(1555,777516413555760094553181634604),(1556,14905496164052754554914),(1557,9187311814154826997899),(1558,134705208270977),(1559,232756605441688001758707834902),(1560,1896047882407297046),(1561,6774904233074746505169469876854798),(1562,747786514375139103323181146126),(1563,1035914785915191329),(1564,100949106390486919353589774),(1565,123709018071193),(1566,28413114401664562478006298),(1567,1026938376207122460),(1568,708130115585571620661728894993),(1569,7895918079570966880271),(1570,963874236656844886),(1571,114363102445583),(1572,1914089222441812010),(1573,61479228956678916948758291691285610530),(1574,136905574113464),(1575,136905573703833),(1576,129757473013905),(1577,117653515804703),(1579,792729752825872427),(1580,963874235381686358),(1581,129208119853225),(1582,125356138143901),(1583,708166387603294023898970185754),(1584,129757674692784),(1586,10884029392041627942946),(1587,963872587053187123),(1588,14362591327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c52284cd1265 0x4c32b80bf0c16 0xab43b0826106b2 0xe640fe865b0552) (w 0x2e9c18d832b0736 0x27dc35486b905c2 0x21c410e87750d1a 0x192c02988131122)) (q (w 0xdc41b6836f111e 0x2e8462544b58c42 0xb841b783150732 0x56c29c888c899b) (w 0x195c0ac8a448c2f 0x8441318aad0c2e 0x196c34787610996 0x86c10a81fd0caa))) (q (q (w 0x27dc35486b9099a 0x12d417087750d1a 0x14c409889110e2 0xdb41b7888f0c96) (w 0x12c31083710faa 0x20d4425885f0df6 0x2a3c51b404b807e 0x8443098608896b)) (q (w 0x195a108c72b03fa 0xaa2266c07900e6 0x17742fd461784b6 0xb043c9849f0ce3) (w 0x24d44f4868f8576 0x1924170808b8116 0x150c3ea46eb843a 0x1bae37586fb86e2)))) (q (q (q (w 0x98412d86570421 0xc5c1af835d0176 0x1b344b588eb0eaa 0x21c444b868f0746) (w 0x86c37588131122 0x22e324808b042a 0x1e4c24f88c90bf9 0x1b341d182bb0582)) (q (w 0x22c131835d11d6 0x2254324889318ce 0x12c44c897d0dd6 0x217c425803f106a) (w 0x1bae60587f28117 0x12c42f86fb0115 0x1cae24685fc8117 0x7242b6849f0f25))) (q (q (w 0x24ac4a248c98356 0x225249ac1d91267 0x1d545d3821d11ba 0x23241d086cd12d6) (w 0x1dbc44989350f6a 0x1d5637d884b106a 0x1d5419689350f69 0x212c42f889307e2)) (q (w 0xfe045804b007e 0x192c2a8404b8726 0x12e02587f28117 0x175450c805708d1) (w 0xfc61c8803e80af 0x20522a8c3930fe5 0x144a1a3c343068e 0x174a1dcc3b90e1a))))) (q (q (q (q (w 0x2dd2289c28f0532 0x17ae2fd85fd0bd6 0x17ac386c4971525 0x1d56131835c8bd7) (w 0x1dbe16882cf1029 0x20d2058c0610161 0x1542464c03f0722 0xc0c32048dd8376)) (q (w 0xa545e94935860e 0x15d45e549e9902a 0x23242ee829f0416 0x9dc1488bd29433) (w 0x15d451085cd00b6 0x1774464829f1432 0xd84565851c9433 0xe9c36688eb0e22))) (q (q (w 0x223453c87d506e2 0x29164498a271636 0x291453cc49d146d 0x29162ee82bb05a6) (w 0x2914338847517fd 0x14c42f82070416 0x232414f888f0c96 0x11d45478928948b)) (q (w 0x217c2d98245123a 0x27a415d888f00a6 0x192c02988cc9253 0x21f24f4c36b111e) (w 0xb043c984910d06 0xe4c3f9814513d2 0x2ccc51a8c590faa 0x2914494867118b6)))) (q (q (q (w 0x217c44985dd1432 0x223c3258053007e 0x176a341c8c91132 0xdb419d8929954a) (w 0x1b3446683a906de 0xf2c36d49e991c2 0x1d2c2c6887d098e 0x16942488497078e)) (q (w 0x17ec59987930bb6 0xaec16082bd0bee 0x172c2eb843b13d2 0x2244438857115a2) (w 0x98c44c88131126 0x1da43ba8731112a 0x192c42f80530eee 0x176a1e5c897111e))) (q (q (w 0x2b442e589e98876 0xcec5634a198e62 0x1aa41b7836d0752 0x238434688cd0d9a) (w 0xfc18588131122 0x2264447864b00a6 0x29162c4885f04c6 0x1d1c12b86d516b1)) (q (w 0xfac2b78ad1005e 0x16742d085d7151e 0x8ac2fb85fd182a 0x12742fe402f8b66) (w 0x5142a842578b62 0x2c6c01f885f0faa 0x217c131889306c2 0xdc461f474784ae)))))) (q (q (q (q (q (w 0x95c34686650e8e 0x291415d82c10f26 0x223c32580531126 0x1a0c1e5885f112e) (w 0xa3c62e43cb9192 0x16c1b882770faa 0x15d451085cd119a 0x1774325885f1126)) (q (w 0x159c1938af68d07 0xf1c1b586190c6a 0x1e4c23a8497146a 0xaec16086711666) (w 0x192c44985dd0d06 0x85c4944497853e 0x2b442e582a90876 0x1dd43228731129e))) (q (q (w 0x23341b7836d0ae2 0x217c13188131122 0x10ec3a785da8d07 0x1d1e56885cb0cb6) (w 0x1dd44c5873105b6 0x98c40988910ae2 0x1a0c15e82bf10be 0x15c450c8774948b)) (q (w 0x29141b6865b0e9e 0x98c34182bf057a 0x224444a8497112e 0x125e325885f1026) (w 0x1a0e14a83470c6d 0x1af42b383270d55 0x11d415d8683146a 0x224c2ee891d143a)))) (q (q (q (w 0xfc24b85af0c96 0xaa41098a1a8d07 0x98c1d386cd11b6 0x17a401788148d57) (w 0xaec1608a770f26 0x16bc5bc885f0d56 0x2f0a017c897007e 0x166c40a85e91662)) (q (w 0xdc43ea85731586 0x16bc5bc8683005e 0x192c029885f092e 0x23241e5803f111e) (w 0xf2e53c8b1a805f 0x15c43ba87310b95 0xfc46e802e892f 0x64501402f911e))) (q (q (w 0x1fc15781930d0a 0x19144a788fb0cc6 0x1aae39e84a88d07 0x78c2b648c98cb6) (w 0x237603f890491b7 0x286632486fb074d 0x77c49f85df18bd 0x2d6c19e87d50f6a)) (q (w 0x286e32488930752 0xbc34787871431 0xfc441a88990c92 0x19244704a1990be) (w 0x2a4e2668b1e948b 0xb6c17289051436 0x21c447d8aad0cc6 0x98c32488131122))))) (q (q (q (q (w 0x1b3442f802f02ae 0x20d450c8897148a 0x12e025889907e2 0xbc025852d1119) (w 0x11bc2058ad28097 0x1b443e8793091e 0x241441a806700fe 0x217c1c987f30722)) (q (w 0x2234388867b007e 0x2866017852d005e 0x268c19386fb0741 0x217c1c888350d1e) (w 0x2d4a347c03f005e 0x17d423888950b4a 0x1fc5d2887d15c6 0x23b4331890500ce))) (q (q (w 0x55c1b086c30d8a 0x268a361c2630316 0x15421a3c5e9068e 0x223444b885f0d86) (w 0x1a3c01f8347106a 0x217c1f886fb005e 0x12c50c86cd005e 0x24c2025c02f0a5a)) (q (w 0x12e025803f0726 0x12a1a3c5b50b91 0x1542017c02f0a5a 0xbe017803f18a6) (w 0x14f4025c4930ad9 0x14f61a08bb487e3 0x1f322a8c0710555 0x1bc14945b5865e)))) (q (q (q (w 0x1b0e1608a1e8d1f 0x255a362c5b31829 0xebc27546fb8b76 0x250c3464a198756) (w 0x286e16283a89287 0x1bb607c86ed0e71 0xbcc1bcc6c906f1 0x29161e68a108d93)) (q (w 0x29da552c3290ca9 0xe214dc29b052a 0x138422f4407880e 0x23ec47486850dee) (w 0x2b0e037868489c3 0x12442dd82d10bf9 0x2b2e5db87ea958f 0x10fe357843f0f59))) (q (q (w 0x137460580ed0f49 0x2d0e03f819495ef 0x313a5a9c00b17d9 0x137c28d4b598c36) (w 0x8744bc44df8e32 0x10e403c8bb892f3 0x14745c884b30992 0x266c1fb88f70a36)) (q (w 0x1dd4473868d150e 0xf2452b4b75828e 0x23ec26f8af0971b 0xf3447744df950e) (w 0xcbc3c54b97843a 0xe941608ba18f42 0xb4462d4ba5874e 0x2ee63268748976f))))))) (q (q (q (q (q (q (w 0x137a5f6c64b111d 0x55c57844df82ae 0x30fe3318b76981f 0x30fc0c983591285) (w 0x1fac1978af89287 0x16bc31b4af99002 0x223407c884c987f 0x313e3318b909897)) (q (w 0x1472058c2cf0161 0x1dd4473899b0872 0x1c0068c0c98ab 0x2c624880b0981b) (w 0x4ca62cc1571089 0xb0447e413381b6 0x281e50388c098bf 0x250e0dd864b1285))) (q (q (w 0x3fa5c1c3451705 0xdc43c040ff8cde 0x318e06d81368cdf 0x2bcc0c983590d05) (w 0x192c5bb89430cc6 0x1a0e1b6807f0376 0x3052362c2d10d89 0x24ea4a1c2d10b7a)) (q (w 0x1e02633c16902ce 0x1b2a635c1c7039e 0x14043164c6d8206 0x164a637c64b065e) (w 0x16d43f14c71879a 0x2124197888a8b6b 0x255c1978bce98e7 0x1c006871c98eb)))) (q (q (q (w 0xe143344c778016 0x11e44744c79870e 0x71c3e9447989fe 0xb84256860c98f7) (w 0x192c0e38b5a98fb 0x5640ad865696b7 0x31fe25386d882b7 0x2b8a566c2631599)) (q (w 0xa3c5a94c818bce 0x21ac53787ce9907 0x321e10e8bc4990b 0x21ac3ff8c410f3d) (w 0x21b413188c09913 0x217403f87ec9917 0x323e0d88752991b 0x2b42644cc891145))) (q (q (w 0x1e92648c7df0ae2 0x1e92649c1bb039a 0x1ecc3db87af11ba 0x2c0038818992b) (w 0x21b264bc89f001a 0xd0c0ae4c998a22 0x30363cd8c0c9937 0x37a64ccc990f5d)) (q (w 0x107206fc18909b2 0x25b457844d98852 0x17745e54c9d92d2 0x27444b988ce9797) (w 0x326464789ee993f 0x2b842698b2893df 0x1c5eb4c8f87c6 0x23844f24bd78016))))) (q (q (q (q (w 0x32340ab887e93cb 0x32860ca819100fe 0x328e3e7814710c1 0x3296436898b1181) (w 0x21b263bc7dd18ed 0x95401d4c019802 0x19614e80648077 0x2f6204cc09b0131)) (q (w 0x42c528409b8342 0xa760f58c288343 0x31e2528c30b15ed 0x156461c4af78706) (w 0x28be2aa8a2e97b3 0x305a614c54b1579 0x15746174c178ab2 0x153e2a78976985f))) (q (q (w 0x2f4a4bbc5991391 0x7742ef49c98416 0x15f62be892897a7 0xb5a2a9c5531865) (w 0x8342f542d783de 0x24a62ae89688bd7 0x2f8a2acc559172d 0x83462e49698aaa)) (q (w 0x152e2a58b74972f 0x153a04dc0cb0135 0x15544f6454f8c8e 0x2dd62ab8c4093db) (w 0x2a32361c6490d85 0xb3c2f54a8d8c92 0x152e0d8854a8bd7 0x28ea5f1c47b17b1)))) (q (q (q (w 0x1a7c2194a3b877a 0x30ce64887e08867 0x1f8261cc20f144d 0x1bd45ec4c41829a) (w 0x2bd657a885e98bb 0x2fd2294c5290925 0x21c263cc8fb0cc6 0x5344504a199432)) (q (w 0x14044314c918fbe 0xf24582485f90be 0x329e0a2835e960b 0x2e4224ac9f10929) (w 0x21843e7878d00da 0x32a642f886c93e3 0x32ae6038bf30fe9 0x26424f8c9f10fd9))) (q (q (w 0x7343d74cad822a 0x25fe1ec897e995f 0x1b2a636c10918d9 0xd458d4cb18726) (w 0x1404279802e9967 0x4444f787a4996b 0x233c50549ef81c6 0x38c08887a51932)) (q (w 0x32e60ee8188996f 0x32ee0e381bb0f89 0x1ff265ec1bb0fe1 0x6ec6584cbf8376) (w 0x33060dd86ca9963 0x1f8a661c0350159 0x2c4c28d4cc58a72 0x2762589c8fb0e32)))))) (q (q (q (q (q (w 0x7c430647878f0e 0x16c4f34cc783de 0xbc2808a8693cf 0x46c65b4cc98716) (w 0x332c5338cb49997 0x198c6648a870a22 0x33361c5800911f6 0x286a4f5c9eb09e5)) (q (w 0x32342304a1b8676 0x1f9c1e34ccf8826 0x1494667885c8fcf 0x219c43589170fce) (w 0x333e1e488fb0dee 0x245e59889170fcd 0x32dc5748ccf09ed 0x2a1c2888ca91932))) (q (q (w 0x198c2af880d0726 0x1f9a64cc01d11f6 0x1b2c3fd87a515d2 0x239c589847502ae) (w 0x4e40ee87729627 0x17f40648c33026a 0x130c64a85d70bd2 0x20b4598873f0802)) (q (w 0x2c4c27b83bd16aa 0x32d42518c290726 0x1404288802f1996 0x1c643988c99150e) (w 0x333447d87750cc6 0x2722589c38b003a 0x30a65e58a210522 0x2c4e589838b0aea)))) (q (q (q (w 0xeec1e1844514b1 0x1f9a1e1c95908d6 0x2c4a222c3c10906 0x114420d47e78722) (w 0x332c4c389eb0dce 0x2a1c28885090a1a 0x23ec3318819007a 0x1cc42e585c70876)) (q (w 0x228c13185710eea 0x21cc44e88a11852 0x1b9e430801d0aea 0x282c27b8ae9122d) (w 0x175c3738115150e 0x228c13185710b8e 0x743ba87311852 0x15d443088a1113e))) (q (q (w 0xe2c3f38cc90722 0x28841488bca8dcf 0x245e31f8c608fcf 0x27ba119c9c70465) (w 0xbc2888cb50a72 0x2bfc19249c78a02 0x289a192c3270c4a 0x282e2cc85fd0e7e)) (q (w 0x282c15d83250751 0x239c4f784750466 0xe4c4e384a30a72 0x2a1c2808511005e) (w 0x1ddc366866313b6 0x1b9c1c588e111f6 0x176423542338722 0x1b9e1c88c28864b))))) (q (q (q (q (w 0x1dfa4e3c4650861 0xfba4f7c1cf039a 0x21c1e180ad0802 0x1dec3f84a0b8922) (w 0x2bfe0dd87f50ffa 0x243c65d805f1416 0x8cc1c981ab0abe 0x32c41c5802f0a02)) (q (w 0x27fc1f74a0b8466 0x140457f84910786 0x32ec60e810301ae 0x282c1c98c93121e) (w 0x40e11981ab0abe 0x15d4081838b1851 0x14942488a588207 0x175c2e584130fe2))) (q (q (w 0x1ffc3f68ad104c6 0x1cc43fa87fb1376 0xe2c61481bb0eea 0x243c65f81030222) (w 0x157c00e83931926 0x1c72081c5750466 0x10ac2354525838e 0xe4c29c8cba8e3b)) (q (w 0xe44081c2330206 0x27fe0dd87fa8467 0x281a505c49108e1 0x210c16082ab1852) (w 0x2c4e2588c7e95ff 0x2304503840b1401 0x222c614849108de 0x2dd446e80670f42)))) (q (q (q (w 0x1cc41c5886d120e 0x229447d87750cc6 0x210c1c988010376 0x241e1198575117e) (w 0x2bfa4dfc491137d 0x182a500c84300da 0x1b8417d82db094e 0x11e42ad86bb0872)) (q (w 0x20a40758c1709c2 0x276c37b88b910f6 0x198c5a1807f0eee 0xb6c18442fb91f6) (w 0x21ec5038ca5055e 0x210c34686a91172 0x53c15e8c2910da 0x1fc3418193119a))) (q (q (w 0x28043d089bf1116 0x198c354838b10da 0x21ec41488fb0d1a 0xe4c40081bb1172) (w 0x22fc4218725007a 0xe4448382330aea 0xaac15d85f888f3 0x193c2358067103e)) (q (w 0x125c568840b0bae 0x210c4608a070ae2 0x32b4248886d117e 0x1aa42ba800909b2) (w 0x125e3ba87310d1a 0xaf417d8991005d 0x23340718153047e 0x1a0c49481930116)))))))) (q (q (q (q (q (q (q (w 0x1e8424b888b00fe 0x1aa41c5886d1402 0xc2c47d868d0cc6 0x6ec45c887b1052) (w 0x210c23c83931002 0x241c1198575117e 0x288c54142fb8722 0x157443f44798852)) (q (w 0x2b6a24bcc090fea 0x6cc3d944a7823a 0x1fec2ab889e89c3 0x22842aa88868aaf) (w 0x15762aa87948ab7 0x1e322fcc94500a5 0x24390466f8cde 0x135626a81348d07))) (q (q (w 0x17e2337c66f0749 0x2fa42ab8c69105a 0x2fa424b46bb8726 0xffc1f646bb8d76) (w 0x1aee1c986ba87db 0x20ec40e81f91299 0x155441b472187c6 0x15743c845559066)) (q (w 0x207e19185a08abb 0x12dc4af48378806 0x210e4ee89949077 0x1baa341c42b0d05) (w 0x110c38046eb94a2 0x20b44a247019282 0x155c4988497120f 0x296224bcbe900a6)))) (q (q (q (w 0x155e221844d1282 0x10fa498c1c30efd 0x1aec02989bf9876 0xb6448949dd892e) (w 0x288e53685f89403 0x7243c04a5197d2 0x24c0d44aff837e 0x24c649887a296eb)) (q (w 0x14c24b8b2b0ad9 0x155c1e384d11657 0x17e22abc72d14a2 0x155e5f4855712ca) (w 0x13da2fcc38f007d 0x259624b83df033a 0x27840388bab10b9 0x29c41c783950aaa))) (q (q (w 0x76c2ae81ab0d76 0x25942ad8053092e 0x30ec2b68a730aab 0x155c4a589dd092e) (w 0xf64524455b80a6 0x155c02984970ab6 0x15dc24b86bb0bf2 0x156e1f084f08aaf)) (q (w 0x2d822abcbe90aad 0xd3c4e6455d87ca 0x2ca24b2c20f0412 0x15544a249dd8792) (w 0x29b4538894b065a 0x125c0ec819f0d76 0x67e029852d00a6 0x20b4595873714bd))))) (q (q (q (q (w 0x125c0ec8965033e 0x17e402985570d76 0x14b42bb84970d76 0x14e029856d00a6) (w 0x14c4a58b551445 0x135c5648ab6833f 0x1534029449789a2 0x2852029cbe9033e)) (q (w 0x134458c419f87ce 0x4ec18280e08a9b 0x264c4ca4555826a 0x2bfc4984557940a) (w 0x9401084f68aef 0x6dc0d78780804b 0x1fc454587fe8bf3 0x55c28d46bb8fea))) (q (q (w 0x32f4440493180a6 0x25960dd88ac9297 0x264e44081cf0f21 0x1e7a4f0c1cf0f29) (w 0x6ec3fa4a15839e 0x29264b287fe9447 0x29463fa81af0fad 0x1f02536c1b30f45)) (q (w 0x28544564a71839a 0x1ee40e48796942b 0x1c4c4f649ef93de 0x87435282ae93db) (w 0x288c44d46a580a6 0x144c22489ac94e7 0x16ec5b649ad8886 0x29b60d78a6c9657)))) (q (q (q (w 0x2d8644d88dd0fed 0x222a5b6c49b11b5 0x19244524bab8c92 0x24061f0890097d3) (w 0x30f2538ca711159 0x2fe4131814d06e2 0x302602988ad0fb2 0x32ec3ec81af0fed)) (q (w 0x35c0828134983b 0x31862ee8b329867 0x195206cc3bb01b1 0x4745a44c69866e) (w 0x31fe0e387d6823b 0x1f1264ac2bb0745 0x29b653687a5037e 0x32663ce821d0f15))) (q (q (w 0x265e029847b132d 0x27b602989ed0325 0x265a652c27b06d1 0x134455b49978372) (w 0x307e15d8c1e995b 0x2d0a098c1310311 0x15b24b8c05312e2 0x1e0a0edc49b03b6)) (q (w 0x220224dc7c50386 0x6ec3f54b4398f6 0x14c4d94c7b909e 0x129625287fe9367) (w 0x26242ee8a3514b1 0x126e2fc849a9963 0x17e60d5856d093e 0x32d655b8cad1565)))))) (q (q (q (q (q (w 0x19c65bc2130571 0xea40ca83190576 0x14c36a88f70d72 0x64602981909977) (w 0x13920cac0530329 0x14c2b444e580a6 0x159602985648ad3 0x65a0c9c0530325)) (q (w 0x14c28e419780a6 0x146e029851a8a3b 0x159a28cc0530a31 0x14c2b1456780a6) (w 0x13a602984e88ac7 0x139a275c05309d5 0x14c28f44e780a6 0x1176029845c8a3f))) (q (q (w 0x116a22fc05308bd 0x14c230445b80a6 0x1a16029868488c3 0x23524e1c0531385) (w 0x14c54348d580a6 0x1d4e0298752950f 0x2382557c053155d 0x14c47248e180a6)) (q (w 0x1a36029868c91cb 0x1dd23bbc0530eed 0x14c47d477580a6 0x1916029864491f7) (w 0x2ab252ac05314a9 0x14c5784aad80a6 0x76029801c95e3 0x2af2474c05311d1)))) (q (q (q (w 0x14c4774abd80a6 0x2dee0298b7a91df 0x239a576c05315d9 0x14c57348e780a6) (w 0x28c60298a3095cf 0x2fd2353c0530d4d 0x14c4714bf580a6 0x30f60298c3c91c7)) (q (w 0x3012546c0531519 0x14c5ff4c0580a6 0x262e029898a97ff 0x1a82466c0531199) (w 0x14c57c46a180a6 0x137e02984de95f3 0x31524bcc05312f1 0x14c41e4c5580a6))) (q (q (w 0x2b0e0298ac2907b 0xc4a5adc05316b5 0x14c644431380a6 0x31e60298c789913) (w 0x32724f2c05313c9 0x14c6504c9d80a6 0x28660298a189943 0x8ca081c0530205)) (q (w 0x14c3c3423380a6 0x303e0298c0e8f0f 0x23ea029c05305f5 0x14ac65a42fb989e) (w 0x32f638484e8989f 0x1bae60586eb0fd5 0x1cbe1e6872f08c1 0x30f2530ca610bfd))))) (q (q (q (q (w 0x2420a4c3d829a 0x104c2a988969993 0xfbc66484348aa7 0x1e4a1f7c47108de) (w 0x1bc0ca4c439886 0x2c16582845e9993 0x1b824a3c9470acd 0xd3a285c50b0a1e)) (q (w 0xf2422f450f860e 0x333649385689997 0x11c2667c3910039 0x16e44794cd1810e) (w 0x117a479c6370c6a 0x11dc2b34cd380fe 0x26a64d4845e99ab 0x196266bc1450325))) (q (q (w 0x240904cd981ca 0x1c7c2b44cdb8006 0x8ec5144cdd8cf6 0xaac05d80470032) (w 0x1aa40ca8193055a 0x2a82514c2f711ee 0x17a45c744bd897a 0x16cc1a28a2a9543)) (q (w 0x1864564422b8456 0x2b8c14c8a96868b 0x28ae66689d88533 0x1b541d48a29074d) (w 0xca41b683a29453 0x96c130865703fa 0xab415582150436 0x2b21d1c6d50d52)))) (q (q (q (w 0x1c346614ccd8e1a 0x158a661c5451636 0x191c28088fb0e46 0x338647b868c99bf) (w 0x2ab2063c0c70269 0x11044e34ce384c6 0x1c0e38184e6938f 0x26ca4efc9df08e5)) (q (w 0x31844a24ce5895a 0x33a624e8a2699cf 0x116a675c2e10dd9 0x12b428f4ced88ea) (w 0x33c649a863499df 0x200225dc8430975 0x15c44604843831a 0x33d6165801c99e7))) (q (q (w 0x1cca389c7130a3d 0x2ee42ed47338ae2 0x33de22184309773 0x33e6378899b0a31) (w 0x332267dc3950039 0x1924d4c06f1352 0x13e23780af009e 0x151c2218a5f03cd)) (q (w 0x2be3258c0280cb 0x1e5c45688fd0fed 0x10541c589370c96 0x243c29a89390986) (w 0x105604e842e83cf 0x1a1c15d81e70012 0x1aca0f3c2c9003a 0xe4c1c7884f065a))))))) (q (q (q (q (q (q (w 0x3140f3864b0f72 0x740328a210a8e 0xe405782c9051e 0x15d46168687078e) (w 0x18d42ec85b90b76 0x268c5d98637187e 0x14b448340398576 0x26bc246872d00cb)) (q (w 0x1965d9806483cf 0x17a43188c2d015d 0x23f65e085b90d67 0xf1c2f38935015d) (w 0x2ecc032824b11fa 0x1902483c1e70072 0x17d431789071542 0x92c47e83c70bce))) (q (q (w 0xe45d985d900ca 0x16e4610403983ce 0x176401c85fd0bf6 0x275201cc1e71766) (w 0x2bc2778aa108c6 0x177449a84d10c82 0x186431a825300ca 0x2c641cb490783ce)) (q (w 0x119c015834f0572 0x134427984ef063e 0xa541c08aa10c62 0x18d418180af0522) (w 0x79c032861904a6 0x2664502402b8072 0x22ac456884f0ae2 0x2741f744678c96)))) (q (q (q (w 0x289c0578c2b16b2 0x2c941c685ed071e 0x94c23389370c82 0x18d419386310b4a) (w 0x2ac41e4831f01c6 0xac26884f309de 0x18641a28635120e 0xf141e081e700ca)) (q (w 0x2ba015c039077a 0xe61078209041a 0x12843208381015d 0x79e2ba8a2080cb) (w 0xacc0f344679716 0x17d42de8b3308ce 0x14b459883c308e2 0x12343968945146e))) (q (q (w 0x19244364467935e 0x38c09c87c2920f 0x13ac19380d30252 0x19e438383a102fa) (w 0x2af438d87150daa 0x19243f18371029a 0x2fa449081ab0a86 0x1cac15d84010792)) (q (w 0x14fc296895907fe 0x26bc246872d128a 0xbc2568353005e 0x26bc2968be906a6) (w 0x304c07c89c281a7 0x744cf885900da 0x1e841c6838f0716 0x241c324802b1132))))) (q (q (q (q (w 0x24840d5802b01a6 0xffc39582bb07b6 0x14b423385dd12b2 0x123439689450a7e) (w 0x2cdc2ec4129935e 0xe3413d417d8be6 0x9ee14789e704fa 0x5f6246803902f9)) (q (w 0x2af213dc12904f6 0x12b41b8814d1552 0x24621d0c64b0fb2 0x2545e444018c32) (w 0x9e613c827d0006 0x1962fb85bb00c9 0xac20082791556 0x12342ec83450c32))) (q (q (w 0x9e6094827b0b32 0x2aea200c64b1155 0x279c2f385b9086a 0x119e54b85fb0bfa) (w 0x19e631a830316a5 0x119a321c64312b1 0x4a4015827b04f2 0x9ee129867884f3)) (q (w 0x19d2233c9190c82 0x2f042ec83c715c6 0x19d430c84668ceb 0x9e42ee802b0252) (w 0x16640be872c84f3 0xe20bec12904f2 0x18c213cc72d091a 0x192c45644678be6)))) (q (q (q (w 0x19d413183a08ceb 0x192c675884e8743 0x19e456b88428cf3 0xe541c8890f180e) (w 0x2f6c19383a1003a 0x2fb413c86211636 0x19449b89390056 0xf1c30c84670c32)) (q (w 0x4a413c84890906 0xf1c30c8aab091a 0x4a413c84890906 0x120c1e3834503ce) (w 0x9e40be81290912 0x179c2dc8afc80cb 0x19c42fd8a970bfa 0x2a8418180ae83cf))) (q (q (w 0x17bc31786408743 0x1acc2fa446783ce 0x2a6c01583a108ce 0xfca1d0c12900ca) (w 0x19e65e084838b72 0x4a413c83a1128a 0x1ace325884e8743 0x10d248cc5ef0c6d)) (q (w 0x15d457d8a210886 0x24645e08ae31576 0xac03281e70742 0x289a015c17d0252) (w 0x18e2032cbb30cf2 0xaa0becc2d0696 0x2302015c12900ca 0x19245e741298c92)))))) (q (q (q (q (q (w 0xe443b986328743 0x19e632487c28c67 0x1f8a48cc97309cd 0x267c0ea89738c92) (w 0x31024ccc14d02ae 0xaa4e1c8a30eaa 0x1944d74a5f8922 0x2bc6168a7e9537)) (q (w 0x297c54d81e7059e 0x29fe4d7802b158e 0x2aa621a82771441 0x2aec57d84430aea) (w 0x2b2453f8bc10942 0xb3c16680af185a 0x2b1c52f8a9b03ce 0x33c253fc9af0056))) (q (q (w 0x17ec16780af185a 0x26bc0158ac714be 0x2b5e1b483969537 0x21c0478a8902ea) (w 0xbfc02784f30122 0x2a5426885ef0686 0xf1c318863516b2 0x18fc31d80af12b2)) (q (w 0x2a6c2f485e70bba 0x29fc47e80651636 0xac563803914be 0x2a423848fd935e) (w 0x241a53fc5fb1662 0x14fc4ac83d901a6 0x25144958a7f0bba 0x23f4296802b04f2)))) (q (q (q (w 0xcb435a40d394be 0x228442688a310c2 0x2a9c439889d0f6e 0x18840c68b791816) (w 0x76c5b6802f01a6 0x741ed83d90792 0x11bc205853b131a 0xb440548ba90016)) (q (w 0x17744ac83ff0e56 0x24ac53f85e90a7e 0x23f413c89450a5a 0x2692069c02b14be) (w 0x1bac3188be9154e 0x11bc20580d30716 0xf641ff872b0152 0x177431d89590792))) (q (q (w 0x24ac5b681db14fe 0x14b40158279128a 0xae52f88fd0a7e 0x2a6015864b1101) (w 0x2ee2069c7490bb5 0x1d5a13cc26704be 0x1e5a35ac21d05c2 0x2a403887578c96)) (q (w 0x297e16780ae91fb 0x15d42e982b114ed 0x3b442c4a7f8ae6 0xe82544c6490f86) (w 0xe861078209041a 0x22fa54ac64910b1 0x12b42754a9b8c92 0x2bf60ed8944954f))))) (q (q (q (q (w 0xf342568cf908b5 0xe4c12382309753 0xff42d083950d7a 0x3ac4d442478806) (w 0x6a41ca809e9353 0x3860708134813f 0x24ca530c63b14c1 0xcb42ab4bb9833a)) (q (w 0x24dc3dc86b306e2 0x13cc071811b1772 0x192c4a8802f1632 0x874330455782f6) (w 0x19d4200832d0ae2 0x198632587b90d66 0x12b4251838f0aad 0x25461c7802e8aaf))) (q (q (w 0x13cc2a187dd1771 0x19d45a58b1a9793 0x1ac435f836304c6 0x1f6419682e1140a) (w 0xe449b87b90d66 0xe3c071811b1792 0x155c4a88b1909e6 0xe5400e84ad0946)) (q (w 0x2e6c31845578c96 0xe3c48346b19592 0xe8449989991793 0x18bc5304999935e) (w 0x186c5d989a30926 0x28d4571462f8c32 0x1ac431e8bb3156e 0x2d2c2ca866094c3)))) (q (q (q (w 0xe5400e8a610cc3 0x18bc07184ef0792 0x46c58c802b0d62 0xf243304a6189e6) (w 0x18bc27980e309de 0x308400e802b0d62 0x186408d839514c2 0x1ac458c84f31766)) (q (w 0x12b42ab899912a2 0x155e28a84a30056 0x19864d7852d17d1 0x16e431883930c5d) (w 0x2ecc49981d9128a 0x18e24a8c5570cc2 0x2d8a55bcc2d126a 0x15c435a4b4b8b72))) (q (q (w 0x19d45b982630802 0x117235ac01d0ae6 0x102c379c6090de6 0x1ad451085d30ade) (w 0x7432088fd0c1e 0x2bc1648295051e 0x127415d82e11696 0x255459986b308ea)) (q (w 0x16e455b89370726 0x254449c8039144e 0xfcc1c785570cc2 0xe449c8a270b72) (w 0x155e2ab866112a2 0x1ad2241c483135d 0xa5416486410c1e 0x1acc15d8b4b015e))))))))) (q (q (q (q (q (q (q (q (w 0x120c55b83931666 0x26bc01c8a270b72 0x9da241c16f126e 0x17342e9851314fe) (w 0x5b424185dd18c2 0xe4513852702de 0x15bc379416f935e 0x288430782e111fa)) (q (w 0xa3c3208937003a 0x2bc14a838f0592 0x11d424e86b31696 0x24746308ab70726) (w 0xe451385b90bba 0x120e0b7840b135e 0x127415d88fd0d4d 0x98c4aa8b3308ea))) (q (q (w 0xe44d78a27126e 0x120c33a816f0816 0x16e41f9838f19f6 0x5be01c89af144e) (w 0x237c31d8631135d 0x26ba241c039135e 0x18c2330c03911be 0x144c35a46a78c7a)) (q (w 0x2ccc35982bb0592 0x1a9c320860f0726 0x26bc01c8a270a42 0x2d8c59946a7926e) (w 0x1a9c0578039144e 0x120c33089af156e 0x28d20b7c38f02de 0x18f4241c5f51662)))) (q (q (q (w 0x134425f86311652 0x19860b789af0072 0x16bc2688ab3097d 0x26bc01586610b72) (w 0x16e4526466182de 0x1d62353c9af0072 0x1ad6209857114c6 0xf7c25f46f3935e)) (q (w 0x10041a2859b078e 0x19d435385730de6 0x19842eb85e70bba 0x24e401c89af0aae) (w 0xe545b944bf82de 0x2d9a330c5dd0ae6 0x2bc16485730726 0x186c2d786370496))) (q (q (w 0x26bc3308a771592 0x33dc001824691fb 0xa5447e85d3146a 0x29dc12580af051e) (w 0x186c31b866115c6 0xe40158ac90b5e 0x2e12123c16f135e 0x291c39946618056)) (q (w 0x298452a8bed0c1e 0x198433a84130ae2 0x15d420089390aae 0x5bc4d784bf048e) (w 0xf343588bec8e67 0x183c3a187690b1a 0x1bcc3ac85c50b4a 0x177433a84130ae2))))) (q (q (q (q (w 0x91c20087330bae 0x26bc0b78939097e 0x26820b7c5570056 0x5bc123c3f30b0a) (w 0x1bce24985f4897f 0x5bc25f8587166e 0x161c24944bf8c62 0x160c4a2473395c6)) (q (w 0x12fe0b784bf0b72 0x2a842de839505a5 0x175c32085f51666 0xe8457e85710b8a) (w 0x1c5c516816f097e 0x1d0e2ab84130a32 0x13ac18c83c90b3d 0xe4c54a843f1512))) (q (q (w 0x2a6c2d88595134a 0x1c5435c87070e86 0x15cc20985190e36 0x25142b58abf0252) (w 0x24cc0ec85570056 0x12fc5f4816f0742 0xac26e8ac48b3f 0x1c644cc851e8e87)) (q (w 0x104c2b886070eb6 0x16242ba8b0b0252 0x5bc29f85570056 0x167c30784bf17d2) (w 0x1d6e25f89988eb3 0xdac3ad84bb1791 0xe4c54a860f146a 0x12fc1d0849917d2)))) (q (q (q (w 0x1d0a25dc59f02de 0x1d6454d84bb0bda 0x5bc24c84bf0ae6 0x17b65dc84f28977) (w 0x124c26984bb134a 0x12fc2cf83a102de 0x18ec51b89448977 0x2a245028bc88e87)) (q (w 0x1d7435c85ed134a 0x134c585856f0c0e 0x10fc3a184930976 0x1d6454d8393152a) (w 0x24cc0ec85570056 0x5bc25f853f0742 0x5bc296859f0c1e 0x25142b58abe82df))) (q (q (w 0x27b409444bb8a5a 0x15ac5f48abf028e 0x1f8c037852d128a 0x77c0f186490f42) (w 0x6ac0b7899f0056 0x12fe4d783a11266 0x19242abc1470fc5 0x263400e807f13da)) (q (w 0x2afc594812907fe 0x25142b58be903ca 0xac296853b0a86 0x24cc0d5816f133e) (w 0x79625f89af0742 0x25ca25fc6490f41 0x2e44075867903be 0x167e0d589af032a)))))) (q (q (q (q (q (w 0xe84499802b0975 0x29bc4b945ed935e 0x19f44cd85ed0252 0x14b42a18be90b3e) (w 0xe84499816f133e 0x167e0f289a5135e 0x2fa45fd838d120d 0x19c429680eb0252)) (q (w 0x127c0f182cd0cf2 0x1fc037801d097e 0x6ac0f289a50b3e 0x26bc1d0899f1266) (w 0x1f2442a40eb82de 0x18cc3c086b51592 0x26342eb85e90c76 0x25142dc895502fe))) (q (q (w 0x23dc39685430a76 0x3ac25685190e36 0x4a62b581ab0826 0x1e544a285b91319) (w 0x1bc00e872d0252 0x15ac29d80eb00fe 0x7962f489548253 0x4a43fd8843128a)) (q (w 0x3ac310816f0ad6 0xe8625d879e8253 0x1cb41d082cd0511 0x15ac03f806f003a) (w 0x1fec25d87fe8513 0x5bc01581290512 0x1e6c499412981d6 0x15b424f899d00de)))) (q (q (q (w 0x2c2a094c16f0252 0x2ea2144c3450aea 0x100414486750826 0x11d4224870d068a) (w 0x24e401c80eb0056 0x16945f086748513 0x2a5c2fe86710802 0xb3449c80eb0512)) (q (w 0x1fc037801d0eae 0x4a60b78129125a 0x17ec5cd85e70d4d 0x3ac0158a970bfa) (w 0x127424b870c8513 0x743ab82cd0512 0x24b45f6807f00de 0x3ac0b7802b0072))) (q (q (w 0x18ec37941298252 0x2ecc4a285b90c62 0x4a607581290a76 0x17f2144c6191555) (w 0x289c38683a18b72 0x743ab82cd0a62 0xe4496807f00de 0x3ac0b781290a5a)) (q (w 0xfce1f989548253 0x14d42988ab9078d 0x125e29680eb0072 0xb2c1648ab7015d) (w 0x2fb225dc0eb0be2 0x25c407180f9122a 0xc9c0b7892d043a 0x26a225fc0eb0d7a))))) (q (q (q (q (w 0x16e42fb459f879a 0xc0456b45ed81d6 0x13bc066831f0a46 0x30ba180c63d09ee) (w 0x12fc07c840105f2 0x100217cc16f125a 0xc7449785a10b3e 0x2fb417c86b30692)) (q (w 0x92c00e8b8b0602 0x18ec2f682bb0976 0xff43ab86bd0c62 0x16e424b8475093a) (w 0xe44968c1d078e 0x14b429a85390a62 0x24ba17cc0eb02de 0x20fa180c92d0366))) (q (q (w 0x2e042b9431d8b76 0x2d5436b44979582 0x125c2dd8cb50c6e 0x154c31789388977) (w 0x65434086f508ba 0xd342ff86eb08ea 0x94c31b863b0496 0x2cac2dd81291702)) (q (w 0x125c0b78205031a 0xac07582f90976 0x5bc18e830084a7 0x6ac499825301d6) (w 0x17e2129c20904a6 0x11760b7834d8a86 0x12740be8a5f0bf9 0x94c0758b1b0b72)))) (q (q (q (w 0xc0460e890f0072 0x27020bec16f08ba 0x2ca45f643018c96 0x18c4075445d895a) (w 0x174c4ea827a8977 0x177428e86410816 0x27b433e86751336 0x16e458d83010326)) (q (w 0x5f409480eb0976 0x24e40b7892d0072 0x27b433a427b85f2 0x2c6c1e38301135a) (w 0x24b401c817d0252 0x186417c893902de 0x3ac13d861b015e 0x117452a430184a6))) (q (q (w 0x2cc4289856f0816 0xbe449c8a1d0cc2 0x2bc31d86190c1e 0x16e413d82530c36) (w 0x2ca2057c0eb0602 0x29542568bed0906 0xe345b984010ae2 0x18ec30c860f0072)) (q (w 0x15cc18085b90c7a 0x24dc20980eb04f6 0x2bc33a89ed02ae 0x5bc496812902fa) (w 0x255201cc2f91272 0x3ac29d89450926 0x2be01c820d0bd2 0x22da13dcbb30925))))))) (q (q (q (q (q (q (w 0xf1a180c583123a 0x14ec13d830112aa 0x16e4318427b8a7e 0x161431d83c70603) (w 0x9ee29d853f04f6 0x91e07582470071 0x169437889f7160d 0x15c41e6872f08c2)) (q (w 0x2412200c4ad0826 0x21a222ec1570e26 0x1cca25dc8b30942 0x27b225fcac9068a) (w 0x9ec25f84bb02ae 0x5f4057816f031a 0xe4123812904a6 0x2c9c41144bb81d6))) (q (q (w 0xd4c0ab845d005e 0x9ec25d84010826 0x5f4057816f031a 0x100607581290072) (w 0x150c63b84a10f9d 0x91c20089ed028e 0x5bc057818d04f6 0xe40be82530252)) (q (w 0xc044a2412981d6 0x4a444f80eb0c36 0x325a01cc03905f2 0x94c0948039015e) (w 0x15ac1f9403985f2 0x221449989450b72 0xe40158bab0152 0x1b4c39185668057)))) (q (q (q (w 0x264c164883313b2 0x29dc23a87911102 0x17a414c85eb097e 0x125c1a2802b17de) (w 0x30fc1938ac90c36 0x179c46989668073 0x2f54006800b000e 0xe42ec829915c6)) (q (w 0xd1424b85870c36 0x23845a640399592 0x16343b585c48153 0x1ddc3ba87690e62) (w 0x17745f588b30ae2 0x169401585d70bd2 0x300a057c7cb0b76 0x19c48640eb927e))) (q (q (w 0x1bec1c584710cd2 0x163c2c6821d0792 0x1a343bb86a90ed2 0x15c42d2802b15d6) (w 0x2d940db818c8253 0x182418683c90752 0x1da44ed858f0b1a 0x1bec47087770d9a)) (q (w 0xac31a860f0722 0x1ca409485710b4a 0x2d4c5ea8a21000e 0x1cb42dd800b001a) (w 0x6ac0e780ea82df 0x3c0b783270152 0x28843948129059a 0x2c0038b531166))))) (q (q (q (q (w 0x1cb40158bd5001a 0x17ec15d87cb0b76 0x15341a740eb815e 0xe4c1e386190c6a) (w 0x24c2378afb084a 0x27c44868c888253 0x19141b48663129e 0x14d402e806711f6)) (q (w 0x243c02c816f884a 0x18641e38b1b128a 0xac17587410c6a 0x7414b82cf0576) (w 0xa3c2ba8a210592 0x3ac55081290bf6 0x1f2c2dc85bb015e 0xbb40b7417d8e5a))) (q (q (w 0x251448780590716 0xac30c83c71636 0x91e036819282df 0x5f40b787410c69) (w 0x7414b82cf0576 0xa3c2ba8a210592 0x2a8410081290bf6 0x16e42dd80af01d6)) (q (w 0x1052094c72d0f96 0x190430c83c70726 0x5be00485b90e5a 0x30d443489791089) (w 0x186421783c682fb 0x253c0be80670c82 0x16e4396802b0c8a 0x4a40b7801d0576)))) (q (q (q (w 0x288416487cb059e 0x3ac1478aa10aea 0xf1a0b7c0af0bf6 0x190430c838f082a) (w 0x1cb4094800902de 0xb2416787cb0b72 0x2bc0758aa10bf6 0xf1c2218ab48253)) (q (w 0x16e439686410c32 0x3ac55081290f96 0x12b428d40af815e 0x30ac0ba8ca481d7) (w 0xe340f384f3071e 0x17742f7832109a2 0x12840328b1b128a 0x82c3e585b90e5a))) (q (q (w 0x186c31a830305fe 0x19c3424129815e 0xac0c68a6d07de 0x27bc4ec866e82df) (w 0x7402788e10d9a 0x38c0b78395034e 0x251426881e709e6 0x82c01580651636)) (q (w 0x186c31a8343064e 0x16e42f383c70bde 0xec09485dd0e5a 0x24d43e580af16b2) (w 0xc0c51384670d0e 0x16e4057861b0c6a 0x13e01c872d0f96 0x1961d288e10d99)))))) (q (q (q (q (q (w 0xdac48780af8056 0x4a60278491091a 0x16640b7cbdb0bb1 0x243c01583a70576) (w 0x1b541b58491091a 0x243c23a85670e4e 0x5d6015848d0922 0xc9c0ba88a902dd)) (q (w 0x4a6027848d0252 0xac43187790fb1 0x28d414485d882df 0x4a40bac4891312) (w 0xc0c31a4129809e 0x73c15d894683cf 0x26243cd859906d6 0x18e2129c02b1152))) (q (q (w 0x239a13dc5bb147e 0xac6018b1b038a 0x1234129848903ce 0x18f413d84750922) (w 0x53418941c58c7e 0x1f644318a271136 0x239a0f3c02b109e 0xe1c1c081e718d6)) (q (w 0x1224015836b038a 0x1244246839304a6 0x28d20bac17508ea 0x5d409441c58bba) (w 0x7243c34175809e 0x17342208ade83cf 0x32d446f863084a7 0x1b4c391856516de)))) (q (q (q (w 0xdac4a28881074a 0x1ecc3e981bf164a 0x16e419383491786 0x2fbc44286310c6a) (w 0x1e4213dcb2b1936 0x9bc2f5883303ce 0xafc10b86a084df 0x2b442e5843b0afa)) (q (w 0xa263ba873104c6 0x2e5c3e98aff0ef1 0xa2441982c90bd6 0x22242b8860905b6) (w 0x1ddc36689db04de 0x9be13f880f11c2 0x15d4137838b10b9 0x221c13d860f0c32))) (q (q (w 0x9be5958c9b17de 0x2514440850b0a91 0x203c19c865b10de 0x2fbc13f8883066a) (w 0xf1c21b8b2b1936 0x18dc2dc88850c32 0xe413d826f064e 0x20ca137c1750056)) (q (w 0x182416d82890722 0x203c42e877713b6 0x26b4444838b0ae2 0xd2431b85b9078e) (w 0x221c442826f0f66 0x2cac64d8bef04fe 0xe413d86190c1e 0x21f2137c1750056))))) (q (q (q (q (w 0xf2407184e309ea 0x1694193858d155e 0x1ddc3b486310c6a 0x1824306860f0946) (w 0x1ddc4ed888705c2 0x5d401c826f1092 0x28f4054427b8056 0x18e4473832708ea)) (q (w 0x14b42dc88811686 0x5d4442802b144e 0x18dc4ad84f48513 0x163c47785a50792) (w 0x21f41c6883317e2 0x1ddc3b4865f110e 0x2dec251827b10ba 0x212401c802b0c1e))) (q (q (w 0x239a14bc17504de 0x25544408b4308ea 0x289c176c52d0a72 0x221414b84ad10fe) (w 0x5d4015860f16f6 0xe3441942978c76 0x18c42d2858f17e2 0x221c13d885d052e)) (q (w 0xe413787770ed2 0x221c2b8802b02ea 0xa2213dc03902ea 0x173402d8cf70a72) (w 0x9ec4448a210bba 0xbb41e3428982ea 0x2214015844319ee 0x173402d82890c32)))) (q (q (q (w 0x9ec44485dd1442 0xe601c857502ea 0x16e56283fd0b35 0x1f4a0bac70909d5) (w 0x19743ba427b835e 0x7b40f885ca8513 0x65c22c84ea852f 0xe3400e41978a3e)) (q (w 0xbe61c787f285db 0x251217fc4910bf5 0xbe401743019126 0x29a4322430398a6) (w 0xd0e01588fa8643 0x4d21a7c1910cc6 0x16cc2fe43ef8042 0x1006014840887e7))) (q (q (w 0x38220ac38d007d 0x143c31b40e1877a 0x28b4322442f8c62 0x1166171831a886f) (w 0x2352233c48f11b5 0xc0c3da86eb065a 0x2512244c7f31096 0x51c578448f96da)) (q (w 0x14ec2d88a0c8977 0x90458644e3928a 0x77e0ef83f089eb 0x18844be88e111e1) (w 0x146e18684a88a1f 0x28ea291c6f711f5 0x16841e3894508c6 0x91448e876f151e)))))))) (q (q (q (q (q (q (q (w 0xe0440a85b318b6 0x224c320844306fa 0xa409c45498bba 0x118c24484db07d6) (w 0x16842208c43078e 0x247415d876f151e 0x316c122824d0496 0x152444982070b66)) (q (w 0x265c3c94139807e 0xe425f8a79111e 0x224c1c085e5146a 0xac2b985dd0aea) (w 0x1c341698c608497 0xdf430e824d946a 0x1774449824b102a 0x235a125c40b0ae6))) (q (q (w 0x25f4231c2bb0b4a 0x2b8c2fd85f51132 0x152430781390496 0x174c1c787f30056) (w 0x15d420a88350606 0x4e62b985dd007e 0x92e2fd84630be9 0x186c44c897d049a)) (q (w 0xac4498303102a 0x177432084d70c1e 0x91424185a0849b 0xd9412685b318b6) (w 0xfc13985dd1126 0x177424b89b8848b 0x118e2b98575040e 0xfc40a837d0499)))) (q (q (q (w 0x10541228138849b 0x2b2209cc5750ae6 0x9162d78637060e 0xc02241c8e7111d) (w 0x11d418184830932 0x9cc127824c8603 0xfc5108671123a 0x93618084150272)) (q (w 0x186c25085ef0c71 0x22544d5859c8907 0x1c415689790426 0xc9c241876f0f26) (w 0xaec54680a91132 0x120e34686a90606 0x104c54586010b89 0x20542878c39111a))) (q (q (w 0x26ac1f985b11132 0x175c2f48c87112a 0x120c2fe85fb0b4a 0xc0409c884b007e) (w 0x191451688ed112e 0x105441a887d049a 0x2a340278898849b 0x934228884b0606)) (q (w 0x13e18085fd0576 0x92c3078c450c81 0x152c17c424d8606 0x138c58d888f0faa) (w 0x17a440a8c39111a 0x224c43888131122 0x25f412685ef106a 0x16cc1808415007e))))) (q (q (q (q (w 0x13c2d788990b62 0x321c3b48776807f 0x307c510424d912e 0x23c23842f98ce2) (w 0x1a3435482f88907 0x87402785a5049a 0xc0401f88951096 0xac20a88350272)) (q (w 0x13e2098320807f 0x12b409cc4130a3d 0x936426884910ae 0x23fa17cc44308d5) (w 0x11436c43018056 0x2af456980bf0992 0x64c009871918aa 0x51457888fb0cc6))) (q (q (w 0xc864738a8707ee 0x10c009825f13e5 0x198c578819306c2 0xd863ba86bf11f6) (w 0x105627d84ff0dc1 0x110e36687651539 0xdc4244c02b1199 0x32f447d44a18386)) (q (w 0x31a226bc3cd0993 0xe9c1d282c3058a 0x136e0d78778858b 0x172a287c02b0ee9) (w 0x312c3fa4437886e 0x21b22a4ca5709d2 0xac054454d865e 0x218452883008aa7)))) (q (q (q (w 0x8142f489768603 0x166e1708aac8ad7 0xeb41d885c510f1 0x17361b681fc8b3f) (w 0xcac1b78acf0325 0x233447b80f50652 0xac34686850152 0xd7c1b686548bdb)) (q (w 0x2a922f8c18f16d6 0x17c45788aaf1406 0xac346866505ae 0xcac03a807b0be3) (w 0xe9c1d485ed06de 0x17b601588e10d9a 0x111a02bc42900ad 0x3a460744478882))) (q (q (w 0x18060ee8a4e8bef 0x93e338824f1239 0x271a303c4291189 0xaec62d462f80aa) (w 0x18e60b381888c67 0x294451185431135 0x197603f84608c77 0x1fda330c32d0631)) (q (w 0x19be64987b90366 0x1dfa33ac9bd1155 0xf3455346798a06 0x1a1e48188a28cfb) (w 0x139a353c9030fc1 0x1a1a359c4d7136a 0x143a305c60b095a 0x2e8c31a46b597be)))))) (q (q (q (q (q (w 0x1b664ff88a88daf 0x1b1e4a686c714a5 0x1ad63fe89bb0d69 0x11c2378cce11209) (w 0x1fc2220c4730882 0xef451344e189c2 0x1bee28085648de7 0x26c238dc08d12b9)) (q (w 0x14e460e472f99a2 0x1d060868c6c8e67 0x5fa139c2730bc1 0xb44115417f877e) (w 0xf161e286f28457 0x286a119c6470465 0x1cb452c45e18c92 0x1cb64c48a348de7))) (q (q (w 0x40a3abc18b1941 0xef465641038c8e 0x1a260f686888eb3 0x38227ac57b09e9) (w 0xc39740e1880a 0x152626e85488e5f 0x226a3adc3af1625 0x774661475d9812)) (q (w 0x9e60f682788ed7 0x92a3a1c5870e85 0xac1d3424b8c92 0x65433d86cd074f) (w 0x8ce31082328c93 0x152a081c6210205 0xcbc3f5454b8c8e 0x1e4e2bd858e8edf)))) (q (q (q (w 0x25341f180031039 0x5343ec47c9822e 0x27dc30589b48f97 0x32bc431460b8512) (w 0x1edc074884c8fab 0x1ebc19e886c9027 0x207619988e4902b 0x1fc443f815710b9)) (q (w 0x4e60ab81389047 0x213c3dc85f710c5 0x64a2fbc7f71136 0x5e2419cbf51946) (w 0x11ec473417980a2 0x1dbc40048358372 0x15362a68844907f 0x64a425c6630325))) (q (q (w 0x774619487d99ba 0x22361608794910b 0x243a447c48d13cd 0x70c3cb48938726) (w 0x4d244acc6b0fb2 0x1d4a44cc02d03ae 0xa0434448cd81f2 0x1a261af835d008e)) (q (w 0x234e3d2833d1001 0x35208dc11b17b9 0x2db429540d587ee 0x18e606b86388a57) (w 0x230246ac7fb1289 0x4d246bc857143e 0x1f3a46dc13b060a 0x251246fc147180e))))) (q (q (q (q (w 0x2182478c5430fba 0x1f4a46fcbf311be 0x2b943c548fd86e2 0x23ec07c86631092) (w 0x141c22148ff95e2 0x241e131883c9207 0x1312496c32d0f6d 0x3164426492f819a)) (q (w 0x24e61658c5a926f 0x141e40085070f49 0x1f0c3d0848f115d 0x22ec0df81c3038e) (w 0x1f8c0e987a0928f 0x2bcc30b865492a3 0x1a9230bc3290656 0x308a03bc26100ee))) (q (q (w 0x10f42e2495b81e6 0x8ec2c744398872 0x112c54b423b8486 0x71c3dc443d94ee) (w 0x6fc3ec444b8f46 0x21a24b3c44b039a 0x215a4b8c86b0ae2 0x140447449739466)) (q (w 0x213c37687f692ef 0x1bc62e86808ddb 0x23e2340ccc908f6 0xac346497d84c6) (w 0x19c412782d2931b 0x264e34e826c849f 0x101a4ccc40b1471 0x1e6c0ef425584aa)))) (q (q (q (w 0x101e0d981b70efe 0x6a24cec1c51239 0x23a24cfc089020e 0x147a0e5c47b0396) (w 0x1b451449a182ae 0xaec05449a58582 0x227422788909353 0x1dd2227c57f0af2)) (q (w 0x2694346460b8c16 0x26ae22881289123 0x19ba4d7c70909cd 0x7842ef49b18726) (w 0x26f61c989aa8bbf 0x4ca4e0c02113f9 0x37409a41338682 0x271e03080ad11ea))) (q (q (w 0x4cc4e38b83000d 0xb41c98c1d0db2 0x4340d58893011a 0xf0e2ec83c29127) (w 0x11e2449c8931361 0xf8c4a08051106e 0xc921f1c42914a6 0x13bc47984d3084a)) (q (w 0x6bc3ee4425939a 0x20c0d444798ff6 0x2f540cc44d382c6 0x74c269483797ae) (w 0x7c45e888249363 0xe5440049c783da 0x1ac50149d9940e 0x15b2035c1950322))))))) (q (q (q (q (w 0x2c0c56741918a52 0x15e02b84d88a53 0x19143428a2d068d 0x33542858a86868f) (w 0x2a226cc8fb0e46 0x28aa054c2bf0672 0xce60e6833d0a22 0x54457880bf0a3d)) (q (w 0x272228fc8fb0e32 0xc62127c24f1542 0x31840e249e78666 0x12bc078819693db) (w 0xa642d7805a832f 0x27c60e388e6895f 0x13d2285ccd90a15 0xbf433549f387f2))) (q (q (w 0x18a414383f70a12 0x1ddc3b383a513ca 0x19c217ec8e10d9a 0xf6c5cc466b93da) (w 0x1941ab8aae93ff 0x1bca032c02b15e2 0x1832506c3bb0bce 0x193436d82dd0956)) (q (w 0x176c2be87490e96 0x11400b828b0482 0x2f1415786a107ea 0x1914476868d0d52) (w 0x10dc21d877513ee 0x123412942dd8ae2 0x12ae2918a2e84a7 0x6743d2802b0975)))) (q (q (w 0x1edc49980e30356 0x1ef429685430f46 0xbd4308877c833b 0x18343e18439050a) (w 0x18c4517858d0b8a 0x1bd44768a2d13b6 0x1d1438b87150c1e 0x13cc251851914aa)) (q (w 0x1f042b88413033a 0xf241ff87b3157e 0x1ec43d38b29105a 0x1edc4a284930f7e) (w 0x67629d87bd0a5a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,1425454),(17,8523413693231168536719),(18,14429577351),(21,129),(23,14362820694),(24,7416311777694326096007),(28,2039886),(29,128103306305670),(31,14362787926),(37,125359426797728),(38,6494024117452704669832),(39,4722852930459380867114),(41,9150620989088540393569),(43,71032804635591001771557038),(44,114363102093451),(45,8560329705974331482318),(50,2176968032515577339926),(53,7890565457472423925014783756255249),(59,38689426612764127604891659),(64,1582191371073917348503010435743750),(66,6457072074813548388382),(69,53330340937759),(76,932341339932188702),(77,85222285762590),(79,510079659085119510680716787846),(84,576486593578401817),(87,4026990624),(88,7637731257222756966542),(92,114910576230430),(98,64079857652130375701569672),(99,6641548527698237898888),(104,64383048328715367900954771),(105,213312571277356),(106,3166841945927421353194763392032168516887224346),(108,123159933690012),(111,465519862336850895076083253388),(112,517519691585273118271856623762),(117,190221619224602),(127,118477903405421912725274630),(129,8486326528304707739745),(139,69823804979453883109982342),(141,968374535332282392),(142,118210990366855),(148,136903090487374),(150,6715331001493094449206),(152,465521373494125413362618785932),(153,55315034689386229911437448),(156,104576031409769848825667615),(173,122407096840672632358789126),(174,16711614645),(183,96722330548270654896406560),(186,1932092074401251350),(188,8043618172539877081231),(190,6125867125761287662362824324538382),(191,136904298799280),(198,136900741677086),(200,125359426855072),(201,1288047087694594062),(202,1288047087694561294),(203,7018560560291902968517781446934547),(204,136904701657254),(206,1035951623782989848),(207,8671010166567827783815),(208,968361341193633816),(210,118210788769875),(218,13208413748962376736809),(226,1058471270785024188),(229,4722803380417313579025),(237,123708548309137),(239,125359426347161),(242,136903157948589),(243,576491541783322641),(244,80273610948643),(249,91819019944070),(250,94018043199622),(251,1026919683100868776),(252,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(264,67133518578305132504567109716080394274),(273,10846928735012546469894),(274,10847144907794660253719),(275,10847144912192706764806),(276,1121523315976298665),(277,1040432130579177617),(278,1040455772629491847),(279,1044962121035997319),(280,819750800968704134),(281,1035928528602734689),(282,981899631557959818),(285,1612345298024603689),(286,11437508292489815449622),(290,16711999669),(291,10551749296938616569873),(292,8523413684433464967302),(293,8707800018041639993376),(294,856725237389638863758914142234),(295,1117021914164215952),(297,8707921672963255648465),(298,128102769434758),(299,127007083331729),(308,10994520702001000833034),(309,10994736874783114616842),(310,10994736881380184383498),(311,16711606350),(313,129207784399021),(315,837765199746654346),(316,269903270134089960476169617414),(317,927827290380050463),(318,1053944578930204810),(324,70376529477682),(329,10551929453568162258958),(331,199018785882147),(332,136904701509805),(333,136904701354157),(334,1819518574713471015),(347,100067437764751),(354,7870367246532081557994390608412689),(355,247603725700719154157431570448),(363,2028404386284037923462673126735878),(366,174242684765435936236602862362859623727138),(371,11289668611578937106450),(373,100067639189650),(374,1531950),(380,114363102503110),(381,4722776328030002585614),(382,11693362435305816404981554634462951514608517791776),(383,129756265054353),(384,96722109187342873920225336),(385,14362001441),(388,2089335797133173826439968242941962),(393,576493741612130330),(398,16711491737),(400,21269676413706892252499262635289862173),(401,118210789040295),(402,1026937277166207174),(408,11437526291494759424041),(412,38690090776627118776459281),(415,2434136757675242939008448914014232),(417,428),(418,16711999701),(419,4219253743425422801911143379230742),(422,15100788769),(423,17594266632214),(432,11693206324639258850398830625206598190873434079250),(444,247606446115881701997610811420),(464,136903157948592),(465,589390329183402363656569190938310137233422),(467,175925887369248),(476,2434136767347830231678982132613144),(481,614088990132525286639116345542),(482,1794261),(485,1062976520954552465),(490,12027664488512367419398),(491,174242186203510610874964936510403669934112),(497,581901642342913178178770362507),(502,1049465170840576134),(503,5903647235703502340231),(504,125359426371741),(505,127007553093801),(512,8560226109434778157191),(515,1013396237485088799),(518,2028466291749516073564784185065478),(522,123314123386405015691821122),(525,12175256455500821782538),(526,8670987639222433071242),(527,12175328519691929477130),(529,11812020305),(530,75264672143994516432945291),(531,129207314784426),(535,1121523862779265176),(537,70730241085243671794827402),(539,576519582752784426),(540,1630361895557537869),(542,136904701485232),(543,136351656902713),(544,113813212414094),(545,15201053931985522917401),(546,9150621013832451596488),(547,7564079388915934544008),(549,1008892088638775320),(551,203424282624101),(556,1396146123604934675),(557,1504246261309063238),(558,27506087995559712257204238),(559,1504246261309030414),(560,1504245711217672206),(561,15235252393),(563,123708950913169),(564,8412701699742960402574),(572,125904685858849),(575,1612416773058781222),(577,936862535235395729),(580,4026925088),(583,125359426314385),(586,8412728725739240865937),(587,16711999657),(589,86871888756769),(592,32438814482449),(594,8634058098081557733406),(595,118211393020039),(596,108816532174561988472799270),(597,4722848418062922276934),(599,9187519004480456212653),(602,129757875871910),(606,8523382168583599734931),(607,136905037242593),(612,576509136654090262),(613,13726043988679308247090),(614,122406174417886809864421391),(615,74960116147105199498666038),(617,5903674262249538723979),(618,7859263322892843270280),(619,4722830402015615115286),(620,1010197761372883679792179970073),(621,11806492700365767827485),(623,38689205305893832049819679),(624,927828394858102817),(625,127008895672496),(626,1540279456911474758),(627,1540279456911474710),(628,1540279456911376406),(629,1540278906820018198),(634,31738066224962816346259490),(643,9150296712869919252510),(645,136129065463146919049809389030130734678022),(647,416),(649,129206173704365),(652,190221619183690),(653,7302553858654304744000000899833896),(654,190221619118106),(655,4722776351119813894163),(658,5756041752418271895585),(660,29231460130434678420066483311014796621824894640134),(661,1026944424796692625),(667,125359024046237),(670,6752323570481717518472),(672,125359426699421),(676,103371201177208931308200006),(677,2454419179369517927692186067132445),(678,1116994974383554617),(679,12987052816778052313120),(680,11142189231282564972561),(681,3758489632),(682,64078972100324597892792456),(683,9150287688078612226075),(684,38689574294818503111663663),(685,968389382095683719),(686,118211392823431),(689,1585337444088873040),(690,1585337444088872992),(691,1585337444088807456),(692,12987084341976047943712),(693,136354878324909),(697,1917155),(698,1884387),(699,85772108693537),(702,4021732510230617849890),(714,127008224501961),(716,1876144),(717,576493191587774490),(719,199027308986435),(725,1621353597059530792),(726,1621361843598065704),(730,1116992773615460380),(731,127008760971369),(735,136905573867689),(736,1117020816129196200),(742,122105197404644304371384354),(744,1950160347168391206),(748,125358554357967),(749,200118431744044),(751,125359426347153),(752,1441218403963764753),(753,118211393175753),(754,136355213959341),(757,136903426154641),(758,2028436574840827119644608366379039),(760,1115127104275570395223909618900013957127421958),(763,4543799549296868539339439805825056),(764,123705662603297),(768,7416298266895443984529),(771,1058466322848489614),(773,70730646931584808410341426),(779,7870322672225898957079418149060642),(783,16645005492),(787,203424885801010),(791,119860794843279),(793,129208119795761),(796,56826413324833400894414988),(797,119857371365409),(801,579425762264369440876071084236),(802,3473536),(804,2213825479221526577166),(806,14351864145614343323654),(807,8486466158039661658246),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,12322780866295170981919),(815,3449143),(816,1396146123604959254),(817,3514655),(818,3547451),(819,1445687919737495574),(820,837768498281513018),(821,129207918624944),(822,3186967),(823,123155906756641),(824,15772287152),(826,1053968771675086944),(827,3514653),(828,5608458770086332391440),(829,3383583),(830,12618036867212570648598),(832,255044967754003262176997064721),(833,986405980031377547),(834,576478346570022926),(835,111834272372428192084607026),(836,52174349017582079009859655311515041832),(837,14794739135668052885538),(838,3539072),(839,86441406191729420733243409),(840,579421832554398342737652990090),(841,3186983),(844,3186987),(847,14363025554),(848,576487143736950822),(849,29922832695026112912244742),(850,4722830383870988599310),(851,111834272093205015187308572),(852,3547439),(853,123323642009937538569273382),(855,136349642858551),(856,1121530462063968462),(857,846820508149184874482565242902),(858,8634112141279569002526),(860,3547447),(861,70730204155700337332338718),(862,136903225057464),(863,3416379),(864,48060409819999336426815512),(865,11806461172968749006865),(866,127007485927569),(867,8523364149784292212875),(868,247606446115877198397983440924),(869,711649014735487006),(871,3088705),(872,6369444156507045711141828766867503),(874,3547457),(875,1121516168144158866),(876,125909115060257),(878,3285353),(879,14942313105852063088706),(880,15052993570294320398402),(881,3318091),(883,1117021915372273847),(885,963870386419859479),(886,4543710409148386094868209466605594),(887,125359024120015),(888,4722776342873476685838),(889,1117022465396703432),(890,3481935),(891,3514703),(893,12987084355170791514144),(895,15100805265),(896,8634116677871190278351),(897,1860035030454779926),(898,4219253764885110406635521900691482),(899,3449175),(900,3514711),(901,119861197562054),(902,125358554357905),(903,1035908187906162790),(904,3383643),(905,1292583126337929242),(908,3514715),(909,113812943544455),(910,986402681496584331),(912,1040449725315235974),(913,3514721),(914,1116972981198831736),(916,1053922586415644778),(917,127558450012336),(918,129756399468732),(919,7674777888649368551563),(920,3416427),(921,123160000446497),(923,125358487199944),(924,10551929453568162258970),(927,128107534688406),(928,824242854582894622),(929,134705678393552),(931,492746647754446132791208009302057658155042),(936,15100797073),(937,10551803340134145040406),(938,11585037196439035723823),(939,708167596529302768272017711126),(940,126458267345102),(941,247614305056154502556540813318),(942,579423646275164631315526410287),(945,129757607059595),(947,3449209),(948,3449191),(949,8412422446875424178316),(950,100949254004974105169363023),(951,819742001720664094),(952,1121523315976626383),(953,833263249520951440),(955,3440768),(956,11806492700365767835677),(957,4722830403664949731407),(963,576491541783379985),(964,963870386017198219),(969,1612345298226266150),(980,684627416971264024),(996,8523413693780991590574),(997,8264843959346414444571),(1002,1008908581313396769),(1011,1058470169931104430),(1012,231453774987314),(1025,136904903024814),(1026,1053962166485147738),(1028,819735405792378934),(1030,837749804301860922),(1032,927821796849270862),(1033,8043600154838469697559),(1034,1116994972370288697),(1036,981864992377716826),(1038,4722911482202137485337),(1039,1044962121572991159),(1041,8043708259925788049435),(1043,13355924648406880313355),(1045,1040455772629557383),(1046,119861197529289),(1047,1062977069368320145),(1049,86446239720617418101612558),(1050,576514083919224849),(1051,9187519005577685860520),(1052,986405979695562898),(1053,68917073739273562312286415),(1054,576493741612023834),(1055,1116992773749678110),(1056,136904701190297),(1057,94568604172318),(1061,1932061834408574990),(1071,8265105217604838694970),(1086,316941969755170267668999782414),(1090,7932807100959110078600),(1094,981863889644167215),(1095,123708951060619),(1096,316942875637729621709536092177),(1097,1008920128266493985),(1098,123155772473377),(1100,5866753748655930482823),(1113,1035926881885814886),(1121,196819561537603),(1122,113813011112078),(1123,2629919),(1124,59485386955573298366970991795922845730),(1125,810745251451093022),(1126,86441406101657428185833501),(1127,10551947470165694996502),(1128,9187523510829667696793),(1129,1116979579207491614),(1130,123708481191966),(1131,792356587177355434948380983328),(1132,8264979067335235330075),(1133,815239503753166984),(1134,86441553765684210439553055),(1135,8043618172539943247899),(1136,3383424),(1137,576493741612089370),(1138,576527280542253112),(1139,70375254392864),(1140,576514084523606048),(1141,3383611),(1142,3481959),(1143,576519583088295974),(1144,15101132828),(1145,1121521665702461624),(1146,1026937277300465809),(1147,3547423),(1148,11142297321521979711530),(1149,3506304),(1150,927827290380279867),(1151,510086307623607940697446146074),(1152,118210990121095),(1153,15201053931985455808537),(1154,10551947470165694996494),(1155,4722848401019082498074),(1156,8265127720761850642528),(1157,136354878316717),(1158,11142315338119512449038),(1159,123155906691105),(1160,8043712770668483002454),(1161,1396182408629731366),(1162,118211527385238),(1163,125359023956144),(1164,1292581477406097430),(1165,2629947),(1166,15772483792),(1167,15772434634),(1168,15101190304),(1169,8486511180284925698087),(1170,7932820615056929751176),(1171,2892097),(1172,4722722293080878473238),(1173,15101141152),(1174,981868287690743863),(1175,119861130453143),(1176,1558295504352665631),(1177,15302664352),(1178,15839207605),(1179,8043618185727237677083),(1180,129208119845033),(1181,1008886590141939808),(1182,6862904954082770862138),(1183,125359426756768),(1184,1040449725382910154),(1185,113812943741073),(1186,15302664392),(1187,136347495178269),(1188,2170465435547780508135207559380998),(1189,1008919576832491553),(1190,1040455773166624934),(1191,3481903),(1192,9150310227519171952656),(1193,67705712620638843091812430),(1194,136905037054153),(1195,819754099772031030),(1196,8634058125577939419334),(1197,11437373171306787553299),(1198,113812943519879),(1199,1026944424327389391),(1200,6288294709540321106910483858055195),(1201,927828394320977935),(1202,1053965465220816927),(1203,123155772538913),(1204,4722776353871411855374),(1205,3383607),(1206,7600896314770914394139),(1207,8264843959344266731547),(1208,1053968769124950074),(1209,1053968768856514614),(1210,3088727),(1211,4722911471756710117408),(1212,4722830383871055749134),(1213,67707520536664406315245599),(1214,91277847448039477437923375),(1215,8412701704141678436551),(1216,1396148323769171990),(1217,9150593984536427307062),(1218,1117015865104793657),(1219,14315123807345938333762),(1220,1876156),(1221,4722848401019082522671),(1222,432),(1223,810742502202261534),(1224,120410952876179),(1225,14905446625006609326090),(1226,1414163272303042586),(1227,4722803375469175758865),(1228,1630433370859987042),(1229,3416411),(1230,1058473471083348156),(1231,5903674260600472608903),(1232,12765556771658043711519),(1233,16711950520),(1234,8782600301256811023190869342937105),(1235,123709085368374),(1236,97315369451552),(1237,16711803038),(1238,15772262573),(1239,1932092624492707862),(1240,716158662482206859),(1241,70374851756058),(1242,1035947767908458579),(1243,1035930179346415677),(1244,136355281076404),(1245,1053929181136314398),(1246,16711803063),(1247,9150598484837520367673),(1248,114363102060679),(1249,52176945458194211648724393209652174875),(1250,118211795402899),(1251,1630431714076123171),(1252,16644538541),(1253,8486340030308973068315),(1254,16711983288),(1255,8707800018039760945184),(1256,1540281106246066198),(1257,127007486189704),(1258,129206173802669),(1259,1040445877024596103),(1260,9150639005135377096734),(1261,3449203),(1262,119861197570119),(1263,8634058125027579117706),(1264,981863890114265121),(1265,7674750867052342616200),(1266,576527279736946744),(1267,11437526291493953937430),(1268,200118431735852),(1269,69521278376644494559953030),(1270,1058471270784925872),(1271,123155504037921),(1272,70375254392861),(1273,31738066265495212992593954),(1274,2028466290842674116885172300431366),(1275,3416435),(1276,11142315338119445266446),(1277,1117021357562339383),(1278,936862532081139847),(1279,127007486197961),(1280,1396182408629755942),(1281,117570471193471488694116358),(1282,1396148323836420118),(1283,9150639005139001606187),(1284,5903674262249538740366),(1285,113812742217870),(1286,136354878587085),(1287,67707778714526292569571424),(1288,13208332681418425950255),(1289,129207784136843),(1290,1053965467771551777),(1291,8707872122370828664976),(1292,188030850195478),(1294,15772483760),(1296,15772434602),(1298,1666385743700254775),(1299,15302615240),(1300,71947061667895795938931637699494535182),(1302,3481963),(1304,827014676003959742973000204302),(1307,129757875929289),(1312,932325396946477086),(1313,127008761258153),(1314,108202661326189092844003375),(1316,1053965468711075873),(1317,810745250310135838),(1320,981871590655082529),(1325,8043600130098720235574),(1326,123159999938588),(1330,16710967353),(1331,14631461010),(1333,1914056233065988110),(1334,86871888822305),(1335,12765628834200219279389),(1336,1053965468308422689),(1337,1008926173902356513),(1338,15101173920),(1339,136905037242544),(1340,129757875871889),(1341,810742502202212376),(1342,16712007861),(1344,16376488124),(1345,1058466322915647686),(1346,6715263390866586460175),(1347,70375254458400),(1349,576519582283087951),(1350,66524144861216),(1351,127007620407462),(1352,916185040805901156987932467227),(1353,2028404384168196360188290884845583),(1355,136904701509808),(1356,13960085609),(1359,564565645462391544464620978314),(1360,13960192173),(1361,1026944424327372960),(1364,559614791741346796608538640522),(1366,576493191252230170),(1367,576491542320398358),(1368,14430126215),(1370,114363102478471),(1373,8486466158589753508040),(1377,4722722284834474082321),(1379,136903090577553),(1380,16712106215),(1381,7600878300365559554063),(1382,94904624852840169098043423),(1384,13355929156955920621615),(1385,1558295503815794719),(1386,891425031574011810672575840326),(1388,1058466322915647630),(1389,118211392749703),(1390,11437373169657520209951),(1392,127008023134415),(1393,136905037242576),(1394,10551893412126692425745),(1395,10551785325185745502233),(1396,118211795427475),(1398,53330005327897),(1399,123615100291544634567647238),(1401,14315123789751940145186),(1402,9150548933144977547322),(1403,103915124400186),(1404,74960116142588953004081182),(1406,125359426363537),(1408,200118431785004),(1409,11806492700365566509081),(1410,12323393359143632035854),(1412,963853886832238615),(1413,1058470171877425356),(1415,13758759057),(1416,2068998919981883390543564107759622),(1418,16711065657),(1419,110025605509579661912916011),(1420,118211594150041),(1421,15302459549),(1422,127558852821031),(1423,14905419600110645796898),(1424,136905573720217),(1425,932356186829086859),(1426,16376103085),(1428,119861197570246),(1430,127008761372873),(1431,1121523315976626377),(1432,15839338695),(1433,15839338672),(1434,981868288160776225),(1436,1044962121573015718),(1437,111838108835818465202454612),(1438,129207784661197),(1439,14429634631),(1440,129206643695786),(1441,1008919576698273825),(1442,13318999609771288756258),(1443,127008022642823),(1444,118210990096519),(1447,1044962122311000233),(1448,114361021341801),(1449,1026919682631098536),(1450,119861197545673),(1451,14429085719),(1452,16711590041),(1453,53330273763357),(1454,136904768422005),(1455,127008022716551),(1456,5801323809674264364125649811922976),(1458,936862535235526815),(1459,8560329705972183711912),(1460,71032730812578762820239498),(1461,117570471175457090184601610),(1464,129208187199633),(1466,7637672709877644050571),(1467,28723388447),(1468,136904768413877),(1469,70376529608786),(1470,1612416766616059942),(1471,62871485144761566481203340),(1472,16712032425),(1473,6752269527285920612497),(1475,129207784653006),(1476,129208053088462),(1477,797232803033186448),(1478,1540340480075300951),(1479,129756332269741),(1480,10551947455322220896270),(1481,5829855740962542395422),(1482,968388282986668167),(1486,8043748777478558138458),(1487,127008023109782),(1488,1116992772810154000),(1490,792356585258722914493660520480),(1491,1396148323836420134),(1494,1121514518809747640),(1495,1008921229388414992),(1496,64987621946012021447401622),(1497,2040037),(1498,6789217058629136621704),(1499,129208119795857),(1501,9187293788211378331784),(1502,716156463526002742),(1503,614088687900872197106937569428),(1504,136905037045961),(1505,13423190173),(1506,1612347497450889254),(1507,8670996655768945770638),(1509,1058470169729679532),(1510,113812943659143),(1511,1116991675178483832),(1512,13355924648408021327914),(1513,1026944420635943057),(1516,12322888959833724805134),(1521,100949106403997718168084494),(1522,15101198369),(1523,87421375332376),(1525,1053941280395296874),(1527,927840490828922958),(1528,8486430115490425069607),(1531,9187519004478308466856),(1532,8265123242997524987979),(1534,8633913996085943459883),(1535,66526963695648),(1536,9150593969141250998304),(1537,1008905284121591904),(1538,544988887132012576),(1541,963870386016215063),(1542,810742502202146832),(1543,4722776342873476685846),(1544,1630433370859986986),(1545,9150620988537844391975),(1546,127557241798801),(1547,100949106358957323512569887),(1548,11437373169657520111647),(1549,3367548648892260790728930442054176270729756678),(1550,123155906789409),(1554,61479228956678916948735770943967002658),(1555,777516413555760094553181634604),(1556,1117021915372273838),(1560,1896047882407297046),(1561,7932820613957418115208),(1563,1035914785915191329),(1564,14698479797),(1565,123709018071193),(1566,3357640720776872411165),(1567,16711999672),(1571,114363102445583),(1572,1914089222441812010),(1573,8043744286519219970071),(1574,136905574113464),(1575,8486529218330922434760),(1576,129757473013905),(1578,4722803382066446860314),(1579,792729752825872427),(1581,129208119853225),(1583,32342123247850964247633937),(1584,15772229808),(1585,6789217058629136621718),(1586,10884029392041627942946),(1587,8264983604474263158880),(1591,13872496536165609562167),(1592,13208332681419566997542),(1593,1117005969499996217),(1594,9150404814659709632569),(1595,810742502202245148),(1596,65892213129641477445771278),(1597,1008906382692761633),(1598,13651032017342168522807),(1599,981870487184031777),(1600,136904701509837),(1601,1026919682966642856),(1602,856725236208822013031818412063),(1603,13208350699117684908079),(1605,9150639005135377129515),(1606,7600896314764337471503),(1607,1103508916930273487),(1608,8486484144393913065499),(1609,86871619936289),(1610,1441249196128043064),(1612,8486322008206566809616),(1614,4178636939805184104210838994542614),(1615,27506309415035391927640086),(1619,11584825526706189361181),(1620,9150593984536695742522),(1621,981871590654828571),(1624,1117021915640823996),(1625,1026907036972097673),(1626,1035947775492735176),(1627,792729753094307879),(1628,56825306493165181198278796),(1629,8782716688778993129001801920798742),(1631,1035914782559707169),(1632,5829828728713110102049),(1634,136354139668508),(1635,24830951459),(1636,10551893412126692392977),(1637,1504311682318065678),(1638,68916593858176780311036040),(1639,1499182),(1640,936862535235281035),(1641,12322785372643577421855),(1642,12987084341975443939360),(1643,10551803340134145040398),(1645,963857191877664907),(1647,66526963753040),(1649,4722848400468722704410),(1650,70374851797018),(1651,129207918928048),(1652,125359024119953),(1654,1504317179809054790),(1655,1558295504688332826),(1657,1117021358502240355),(1658,11879653422),(1659,119860593516682),(1661,1302574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6743de85951289 0x2c14664419d8a5a 0x103422d42f580de 0x135c27584ff0ac2) (w 0x23ec38486f7079a 0x31bc2d787c2881b 0x1d943df85a10b4a 0x1a82206c8e1081a)) (q (w 0x117a249c83d073a 0x14644fa807d079e 0xf3e27f856109f6 0xc6c30b80c30c99) (w 0x38c10e80770632 0xe4c27987d50f5a 0x1eec3d887a7071e 0x1a3435c86a90946))) (q (q (w 0x1ed43dc864b1926 0x19c43e04077895a 0xab420984750576 0x87c1e8846108be) (w 0x1bdc354807700fa 0x1ee432583430d1a 0x1de3dc8c9317ce 0x2ab410a836f05ad)) (q (w 0x17412c8493107a 0x117c205851700fa 0xf41a186f708b6 0x1ec41e48b7f08ea) (w 0xe3c3ea864b0f76 0xe4c3d683950f56 0x324c04181630356 0x112c4f7805f0f72)))) (q (q (q (w 0x238a02ec4a309de 0xe8c230839d0a2e 0xb841a1868d0dee 0x2dc0b081a900ce) (w 0x13e41e483e90f52 0x1eac3d6805d0342 0xe3c1ca83930faa 0x192c3dd87b10f4e)) (q (w 0x6ac3dc8c930896 0x17603b87bf0946 0x1ed203bc7891361 0x158a02ec05d095a) (w 0xf3c272851908a6 0x1c7c37b87090e32 0x1f632588e111f6 0xaec3358a8b0f81))) (q (q (w 0x1ec43d3868d0746 0x19c32587bd0f76 0x2dc03e86c10352 0x6ac3dd87a70f52) (w 0x10343da40c39926 0x38c0d08029004e 0x30c00880890352 0x1eb432587bb0f4e)) (q (w 0x6ac1ca87ab0726 0x1abc55740279926 0xc142618bad05c2 0x37c0c48b1b0a8a) (w 0x26c402f807701c6 0x192c3de80270012 0x6ac64983930f5a 0x192c4d940278a2a))))) (q (q (q (q (w 0x3252013c027027e 0xdc2df80b50d5e 0x2c6c31e818716aa 0xdac28a87ad0f7a) (w 0x1b541c3838514f6 0x238a01bc64b0d1a 0x1ed403e82df02b2 0x1e9c1ca87ab006e)) (q (w 0xe4c3d6864b0f76 0x9c1b581ab1926 0x112c02e838f0faa 0x9e4f787b91926) (w 0x192c03e81591365 0x1760318b7e806f 0x1ea2061c4850882 0x2dfc02f81a11412))) (q (q (w 0x12440478483172a 0x5662b78c7c81bf 0x11ba0c3c77713b6 0x145424880b11552) (w 0x1ed403b81870186 0xe3c1ca87d501be 0x9c3d9808f0f5a 0x27bc649844b0726)) (q (w 0x9e3dc864b0356 0xe7c03bc2e10da1 0x14e43db40b1873a 0x2122061c44b004e) (w 0x222a06fc78b00de 0x1fda0c3c7a100de 0x38216fc801180a 0x191c2b44305820e)))) (q (q (q (w 0xfa62968642879f 0x672206c4ad007d 0x1cb42fd444b81d2 0x2f421ddc3bb0bce) (w 0xffc1e144538ae2 0x1cb21dec5c1077a 0xd7a1e1c5fb1666 0x2c221b9c37305b6)) (q (w 0x5143f1444b8896 0x212c47d445b93b2 0xfa629f83e8890b 0x1212249c92b11a9) (w 0x30a242c02b00fe 0x73c00744bb81da 0x13e60db879c89af 0x1dfa126c7390499))) (q (q (w 0x1e9227dc7830366 0x72627d81c9036e 0x1a220cbc151032d 0x13ee11f82e10652) (w 0x2002291cb7d0c6d 0xac1d445619726 0x158e01585688753 0x18aa2b2c02b0ac9)) (q (w 0xac31645698056 0x170601586288b7f 0xe922b3c02b0acd 0xac34243a58056) (w 0x18ae0158a868c53 0x2382316c02b155d 0xac47246438056 0x192e01587768c8f)))))) (q (q (q (q (q (w 0x2a2a322c02b0c89 0xac3bd46858056 0x1a360158b028d13 0x23a21ebc02b07ad) (w 0xac47746af8056 0x1b460158b7a8d83 0x238a36dc02b11cd 0xac4b447158056)) (q (w 0x1cb6015898a8e2f 0x2be2350c02b0d41 0xac26f47458056 0x1d2e015897889bf) (w 0x31523bac02b1251 0xac41e47778056 0x1df60158ac28ef7 0xc4a2acc02b0ab1))) (q (q (w 0xac63c43138056 0x1eae01589e48f4f 0x1e1a3dac02b1939 0xac60747878056) (w 0x14e01580528f77 0x32ea352c02b0d49 0xac4cb47c38056 0x212e01589b2907b)) (q (w 0x335235dc02b0d75 0xac51448d58056 0x238e0158ce491c3 0x5f21d1c02b0745) (w 0xac0f3417d8056 0x136e01584da83cf 0xd822cdc02b0b35 0xac3bc43618056)))) (q (q (q (w 0x23960158ba48ef3 0xbea162c02b0589 0xac21b42fb8056 0x13e015804e886f) (w 0x1bea190c02b0641 0xac35946fb8056 0x132601584c88d67 0x21f2144c02b0511)) (q (w 0xac47f487d8056 0x23a60158ce291cf 0x1bc240ec02b1039 0xac2fb46f18056) (w 0x235e01588d68bef 0x2a2477c02b1351 0xac44840a98056 0x23ee01589069123))) (q (q (w 0x20d219cc02b0671 0xac30548358056 0x136601584d88c17 0x14a247fc02b1349) (w 0xac0e545298056 0xd1e01583468397 0x27c228fc02b0a3d 0xac17e49078056)) (q (w 0x24a6015897685fb 0x12aa16ec02b05b9 0x190c366402b8056 0x24ae618864a8957) (w 0x25a632285711891 0x25de44d85011149 0x25e642e804f10c1 0x21a24c5c4a30271))))) (q (q (q (q (w 0x2b424cbc86b0d82 0x26963fe87ff1376 0x132a4d4c1cd004d 0xb8431649b38ebe) (w 0x23a24f8c32d13cb 0x123c3c54a1b85c2 0x288e0ec843e943f 0x2744514c7070c95)) (q (w 0x28ae0228cee93a3 0x249427880c90aa9 0x251429d83fd080a 0x213a064c10b0a86) (w 0x2c6c4a287cd0382 0x76c3f541c190a6 0x1f340de81ad0f16 0x7040e6884f0a86))) (q (q (w 0x287c42741ad8f5a 0x6b442981c70386 0x150c0e7884e8383 0x20220edc1c10f9a) (w 0x42c44284d31202 0x35c4044885806a 0x4c2492c4d30c02 0x216431886bd0c7a)) (q (w 0x2b423a840319be 0x24945de808300be 0xd42a1884f025a 0x214c58d8885007e) (w 0x41c0c186008263 0x214c58d8131133e 0x76c3c58c7b0263 0x6b40e087cd0a86)))) (q (q (q (w 0x35c09a41838356 0x70616683a0835b 0x1baa0edc0670c51 0xfa442c0e3173e) (w 0xc9c2a9492593ba 0x27664ec835c93bb 0x337a50fc4750bfd 0x83448b4a2f88ea)) (q (w 0x28d65928a33852a 0x28e636d847512a9 0xb2400e80710e95 0x1e5c1e18a3b8576) (w 0x28e445581e50e1a 0x289c31e85310072 0x17a4106852d146a 0x18f624e882e8a63))) (q (q (w 0x16e431e88950a61 0x14b42f4820d144e 0x277431b45318a72 0x22542988a770576) (w 0x83451385b90c7a 0x14c629c852d0bd2 0x14c62988a331391 0x20be4e4838701b1)) (q (w 0x218a4a3c9470fc5 0x11d467d8cdf0eba 0x251c16782ff0bf6 0x17a45e18895183a) (w 0x24cc298830b007e 0x24cc41781ab041a 0x20be0d58531041a 0x26e24eec3871391))))))) (q (q (q (q (q (q (w 0x217a519c20b0702 0x1eac07186b9140a 0x8d43b181a9131a 0x24cc1cb889505fe) (w 0x18bc2d285970572 0x251c50e856b0b9e 0xa5414889d51542 0xc2c41789c9070e)) (q (w 0x28cc0d58531041a 0x14fc1e342b98bd2 0x42c0d58bb08a7f 0x30745c789670e1a) (w 0xe1c2f4820d112a 0x24cc102820b06a2 0x27240d5820d0616 0xcbc4a342b98572))) (q (q (w 0xae64e482b9070e 0x165e3e781c710c5 0x1f1c3ed84ad006d 0x270a01bcc7f038e) (w 0xb8418987e70e5a 0x263433285970aea 0xdac2988395003a 0xae41c083870536)) (q (w 0x1d8e0d589328c5f 0xe1c3b1862f1839 0x32d401f462f841a 0xc2c06c875d006e) (w 0x741c785971686 0xbfc53b8c1d072a 0x83444a82cf0cd6 0x17a429882b90c5e)))) (q (q (q (w 0x2c6c2dc863c806f 0xfa31ec5e9041a 0x19ac2ff860b16aa 0x182e30785b914ee) (w 0x12b43aecb19007d 0x190430782890946 0x734061878d05c2 0xe3c2f4830b039e)) (q (w 0x18bc31e89e1121e 0x20be15c8531006e 0x22ac14485950819 0x1904307860b1476) (w 0x218c1708b1b0072 0xe3c41787971136 0xc2c01b863d121e 0xae42f4862f041a))) (q (q (w 0xde10687630a62 0x81453b82c917ed 0x8340f28b1a8573 0xac3b6892483cb) (w 0x1bd444d88ad1156 0x15d45c386450db6 0xae01c84510a8a 0x144c11880030469)) (q (w 0x2c6c1648573096a 0x11d40158a770572 0xc2c01c845103ca 0xdc298820d040a) (w 0xae4ee85430bd2 0x2ba0f2c6cd0ef1 0x10363e9885d06e2 0x1d7c39e851b0995))))) (q (q (q (q (w 0xca4195868b0cb6 0x2bc1b583c28a27 0x2194405851311de 0x1da401b85e904fe) (w 0x232228dc64b13b6 0x1e4c10e860b857e 0x154c1c6801d043a 0x18be325876904fe)) (q (w 0x18bc289830d0f25 0x183c30481ef05b2 0x9fc28d83810c82 0x276c3b480370bd2) (w 0x114401c430d8c96 0x18be4d68b0b0a37 0xf0c2f58a3b0f3d 0x190430c80390bd2))) (q (q (w 0xc342b889710702 0x15d431786210bd2 0xdac057430d8a62 0x17a44e48a330a9a) (w 0x17a447783c28bd7 0x1d743fe43818702 0x1a1453784a3136a 0xcb43df80391142)) (q (w 0x21a445e87df0702 0x266c2f5862f061a 0xac01b830b0a1e 0xc4a186c5750a62) (w 0x32443ef838186e2 0x288440285128bd7 0x5340f68259113a 0x1de44ca835d065e)))) (q (q (q (w 0x15d401b827f06e2 0x263433286d505c2 0x17ac32589db0ed2 0x1d76298802b061a) (w 0x1a9a3b1c5710fc1 0x19044e4860f0c5e 0x1d8c289462f8bd2 0xa440578a21065e)) (q (w 0x1f1c3ed862f06d6 0x1da44ed85eb0eba 0x15d418682e10c96 0x14c4015803704fe) (w 0x183c31382b8861b 0x17ae2f486411392 0x1b6c313c98502dd 0x15cc5a083c70a76))) (q (q (w 0x18be23a898d0daa 0x288422d832f015d 0x26541ae8b330c5e 0xa6c14a82911542) (w 0xd4c17085eb06d6 0xdc2f4820d0616 0x2634332830d0056 0x362148c64b13b6)) (q (w 0xa6c2b9899d0932 0x83415c85af15c6 0x159c43140d98bd2 0xe94369872309c6) (w 0x1f2c44d42b98a9a 0x170436783a488b7 0x11d414882b88acf 0x28cc1b582951542)))))) (q (q (q (q (q (w 0xc2c18680d91392 0xdc29885e9041a 0xcbc2b3402b8056 0xc5c1128314806f) (w 0x213437887ea81b3 0x24d45da4225908a 0x2592148c0350356 0x12b44a586bb0d0a)) (q (w 0x14e431d82910bba 0x2c6c01a8c330606 0x19bc0d5890f0db2 0xef405285fc8523) (w 0x274c06581890c9e 0x10d40068bbb11b6 0x142ee85e90c7e 0x151438685390012))) (q (q (w 0x151c01a8c3301ae 0x32052cb1b1286 0x2f041678bbf126a 0x29453c82ff0bea) (w 0x1c3458d81ab1286 0x35c2a2890f0db2 0x2d2052c2910cde 0x17f2065c2cf00c2)) (q (w 0x32c00682d10b7a 0x2c6c3868035014a 0x6ac48786d90cde 0x3a052cc1d0a8a) (w 0x32fa0dcc93b0372 0x49418c83df043a 0x10244c680290d72 0xa4649a80e30bde)))) (q (q (q (w 0x17c09a810f1275 0x319c0bc4295830a 0x36c46d8189021e 0x1dac1688c03070a) (w 0x32c29c829512f6 0x6ec0d5866f006a 0x2941e3890f0e1a 0x5e660e85450a8e)) (q (w 0x24d409285ef0801 0x300c29e88db176a 0xd406580a505a2 0x24ea14ac1ab183a) (w 0x61402f81350042 0x5e414a897b0166 0x6ec33780350356 0x2941e3890f0e1a))) (q (q (w 0x5e660e85450a8e 0x290404283ef0141 0x2d4059818500be 0x60c41f8290810b) (w 0x7429e88db176a 0x63404282cd1496 0x19bc38680350196 0x1fdc05281ab121e)) (q (w 0x15142a38179078e 0x2742042c6d9183a 0x286502892d025e 0x284052c6b91319) (w 0x60a050c3030976 0x1f5405080b38726 0x150c33785390186 0x2841c7866e8143))))) (q (q (q (q (w 0x38c31640a18a86 0x44c50740b589a6 0x4be26184f28197 0xe7403b41798196) (w 0x263435c86650746 0xe540d4801d00ce 0x32c0bc80b702c2 0x6ac19682e1016a)) (q (w 0x73443a88a71036 0x27bc1c787d50166 0x14e4050866f0186 0x1f7203bc5430a8a) (w 0x15dc57e87bd037e 0x1de03b8a6d12ce 0x28660681c318ed 0x2d608080c7013d))) (q (q (w 0x6ac05082090095 0x12a061c8950a76 0x2254061853b041e 0x2d4100404b8356) (w 0x1418240b58416 0x113c18488688187 0xb8417183191432 0x1ae438489db05b2)) (q (w 0x26341a1864b0c5a 0xe5400e82310b42 0x38407181090306 0x30c05a8009007a) (w 0x10140628327071e 0x24fc20180c907fa 0x83413f853f1876 0x6ac025820b040a)))) (q (q (q (w 0x2254296853b00ee 0xdac4c4403d8936 0x2d610d831a8097 0x652061c52d0e65) (w 0x276c32540c59232 0x3c0e7893a818f 0x38633c87968193 0x30fc5648307106d)) (q (w 0x10ba084c2cb0592 0xcbc1d24179892e 0xefc1b888f0840b 0x19042a183888523) (w 0x16141068587041e 0x17fc24f8c0c852b 0x82410782bb0582 0xae62c28583041a))) (q (q (w 0xb262c285810b9d 0xb2445b8263199d 0x55c148877b04b2 0xe4c4c7889f10ce) (w 0xe2c1078209041a 0xb2e15d85988593 0x6ac23c86ff080d 0x83c1068209131e)) (q (w 0xc1637a8644859f 0x83c19389cd18e9 0x2a32186c20d0412 0x22ec42982cb059e) (w 0xb26164818b1766 0xb243fd838f0529 0x219c14880ae852b 0xb2e1c988528593)))))))) (q (q (q (q (q (q (q (w 0xb3e54682b905d9 0xb3c185830d0591 0x214a164cbb31176 0x214a167c2c90716) (w 0x1222164c2c90722 0xa44164801d0572 0x282148c2cf10ce 0x83c2b6852f093e)) (q (w 0x6ac14a820d0412 0xb2c36c40a18522 0x284396848905c2 0x22dc2cc82bb003a) (w 0xd4c10685811796 0x1e6c0e784888413 0x8242cc82bb059a 0x12e02580a11152))) (q (q (w 0x122436d82bb143d 0x71c1b585850b06 0x219c4c483830fba 0x12e05088a90096) (w 0xb0453540a1891e 0x19c52087830c8a 0x836660893a8413 0x12c02a84b70649)) (q (w 0x79c19386d6841f 0x13b408d820f0f06 0x40c400801d0d96 0x79e01080cd0132) (w 0xbdc1568217067d 0x1e1c2448283129e 0x48410481270c8a 0x19c3fe810303ce)))) (q (q (q (w 0x843f287f90616 0x33404c801d0582 0x1312081c783039e 0x1b2c02a809b1072) (w 0x18d204dc021019a 0x12c1f1831f191e 0x1e0c08d83391002 0x1b2c02a894108ea)) (q (w 0x40c010809b003a 0x1dc42b980cd0132 0x11d408d83391002 0x26c36580551282) (w 0x743c181030042 0x141a04dc0cd0132 0x336a081c741137a 0x1f14273810303be))) (q (q (w 0xb0432584a10e0e 0x1fcc25180e3003a 0x46e02587830fda 0x49e591842b0989) (w 0x46a0f3c6830989 0x1c1c27583c9024e 0x38c25187f30c96 0x1d0423380cd03ce)) (q (w 0x49e2488cd08237 0x130402583c111e5 0x8cc4008349019a 0x46e08d810d0fee) (w 0x336c0818a2909cd 0x1fcc25180e30236 0x139c4ba85be8237 0x8bc40088d30b4a))))) (q (q (q (q (w 0x336c0908103137a 0x1fcc06684a301c6 0x123439741038236 0x192c38384eb0792) (w 0x1fcc08187410722 0x26a08dc0e30946 0x13ac1e484731482 0x24bc215864b0e0e)) (q (w 0x128c071811b0fee 0x40c3a087f3019a 0x257c38e8b288207 0x40c25386cb09da) (w 0x46e268804b019a 0x1b2c268842b0985 0x48608180cd094e 0x46c3fb809b08e5))) (q (q (w 0x26e08184ed0242 0x26c04388f508d9 0x13b436584d10242 0x12c0668103094e) (w 0x1ea40d986288137 0x38c2398067010e 0x21e08884a7019a 0x12c0d58aa3121d)) (q (w 0x26c04380e30c52 0x272043c4d100ce 0x1b431441038722 0x21e04384728237) (w 0xea2090c1570e25 0x1b344a482a3066a 0x2a428f843700f2 0x1e7c2b886290c86)))) (q (q (q (w 0x1e74215842d0f2a 0x1e643c7877f001e 0x1b1a08dc11b0816 0x72408d87210646) (w 0x26c2538111010e 0x233a08dc0e3019a 0x46c66741218242 0x46c02a81028237)) (q (w 0x49c081c087094e 0x23d462386288237 0x20340908819096e 0x46c3d481b30716) (w 0x444043840b0206 0x33425180e3094e 0x722043c04b0136 0x12c3378a6d0bbe))) (q (q (w 0x40e066869e8137 0x5d41a14087810e 0x21c27681028223 0x842908472810f) (w 0x21c06681250052 0x1c2a081c0cd098a 0x65208dc10309da 0x84365893b1982)) (q (w 0x48606680e300ce 0x40c25b84ed0649 0x6e40ed41258096 0x38c2ec89c108e2) (w 0x10ac25b84ed019a 0x49e0258103024a 0xd0c331812108e1 0x12dc276812711ea)))))) (q (q (q (q (q (w 0x12c08181250856 0x1b2c010895c8243 0x108421583c70242 0x40c06684b7024a) (w 0x1fa208dc11b0096 0x20342b8864b05c2 0x18a2090c7290e1e 0x24404c800f036e)) (q (w 0x33407180670042 0x26641d84708123 0x40c276809113be 0x262048c04b0236) (w 0x10d423940998096 0x49604c84710902 0x8408f84670139 0x21c0668091024a))) (q (q (w 0x21e08d810309da 0x40c2768a8314cd 0x1752048c0cd010e 0x7d40fc809108ca) (w 0x8604380cd0042 0x12c043c4870e6d 0x13b4010847108e6 0x257a010c11b0206)) (q (w 0x1cbc048c04b09a2 0x40c08d802109da 0x2c8c0438470823f 0x46c010811f012a) (w 0x86025810309da 0x48a043c2490241 0x130a04ac0cd1876 0x15b40cd84d10132)))) (q (q (q (w 0x24401080cd09da 0x25404b89fc8133 0xe4c04880210132 0xe4c01040918042) (w 0x158c381871e812b 0x11d424889ef01c2 0x148426240998946 0x33ea070c4dd019a)) (q (w 0x12443cb81038f0e 0x47e1ca82488237 0x13b44a9811b08e1 0xcb4070803f0232) (w 0x334228884f0f72 0x38604a80910042 0x3a08dc4d10bb1 0x120c00e80550f0e))) (q (q (w 0x13b408d8b6508e2 0x12c01080cd0232 0x27040818098801f 0x38c007803f0246) (w 0x2540488021019a 0x1104479400f81c2 0x33409180970052 0xa602580950042)) (q (w 0x1094404832d0f51 0xa408c84ed0c6a 0x3340078327087e 0x24ba007c0950042) (w 0x84007810b0852 0x3c08584c48053 0x21a02ac0cd0042 0xf240fc8809071e))))) (q (q (q (q (w 0x10ac06683950222 0xfc014810700aa 0x254010800f0216 0x11a2007c0e30946) (w 0x12c01081a3034e 0x1a92007c00f0053 0x3c533405584c6 0x24ac406400f819a)) (q (w 0x60c10e80e3071e 0xe5400e8095001e 0x442043c021019a 0x45c01f82490792) (w 0x128c07180870e1e 0x7e40108395012a 0x12444f74087819a 0x8404381071382))) (q (q (w 0x1cda043c00f0122 0x11cc23889ef0916 0x254048878909da 0x840438093001e) (w 0x42c497400f8096 0xa2007c021001e 0x3e043800f0856 0x2632010c04b0a81)) (q (w 0x2fc415640298d52 0x263437b86a908be 0x12c2ef40878686 0x2562dd86368123) (w 0x251204bc04b078d 0x12c51340998096 0x3860258a9e819b 0x2a006c04b0019)))) (q (q (q (w 0x12c003400b8096 0x40e0258536800f 0x7da08dc04b1635 0x12c2ec41218096) (w 0x49602583ca8247 0x2d4a093c04b17a5 0x12c24a41758096 0x68e02583248337)) (q (w 0x25fa0d3c04b0889 0x12c67441b98096 0x79e025870c83b7 0x339a0e2c04b0389) (w 0x12c62741f78096 0x83e02589328413 0x138a0efc04b03bd 0x12c64142178096))) (q (q (w 0x92602586ee845f 0x27b2148c04b178d 0x12c4ce42958096 0xb2602588368573) (w 0x15a0c8c04b0321 0x12c48b40578096 0xb3e025852a8597 0x19aa186c04b07e1)) (q (w 0x12c1f443178096 0xc8e0258cb2863f 0x422192c04b1999 0x3b44f3404b8096) (w 0x136c46387528213 0x154a19cc1af01f2 0x3e450c433f8622 0x98c21b438990e2))))))) (q (q (q (q (q (q (w 0xec41d683bd803a 0x3c5cf43bf90b6 0xf1e43883c195c2 0xf2e15d836b062d) (w 0xf8e19783a9040a 0x28921f4cc610235 0x19721f7c3af0762 0xeb44d04305860a)) (q (w 0x31c1f743f1875e 0xeb41d58304818f 0xeb607c8110860b 0x216a1f7c30510dd) (w 0x23b432240c7818e 0xec41d58a108803 0x21d405087b08807 0x6dc0dd81b30f1e))) (q (q (w 0x100c1e088768813 0x1c1c3b4886f0712 0x20c43f7864b060a 0x31c1c680c7071e) (w 0xe261c987ee818f 0xe360638393108d 0x2bc1b8838b10b5 0x329a201c0c7108e)) (q (w 0x15c439442186e2 0xc141f8887910de 0xe2c418885b077e 0x15d4287899b0722) (w 0x31c423838d0fde 0xfc44cd850e884b 0x1e3a1f8c38d0fde 0x19c0368ad90922)))) (q (q (q (w 0x68a216c38d0fde 0x1f44081853307b6 0x2ddc331842d19ae 0x21d41c687ef0376) (w 0xfc44398429084a 0xe343f783ef10b6 0x68e06388470716 0xe361d783ab0221)) (q (w 0x31c423838b077d 0x68e14f81a310f2 0x20c40638391108d 0xc141c441a38346) (w 0xefe0638847060b 0x1e1c3e880910f1d 0x1ec21f7c1a30806 0x1894095887b1642))) (q (q (w 0x1c2430784e507de 0xeac1c683430da2 0x31c42383af0762 0x4ae1df886f078e) (w 0x31c42384090711 0x167a095c8310256 0x12342fa85d7123a 0x1da446185a50346)) (q (w 0x21dc287864b0e62 0xc14418412b8256 0x4ac43780c7108e 0x31e06388470722) (w 0x4ae03a81550325 0x5561448b150c59 0x6920d1c1e70bf5 0x6962c6860d0792))))) (q (q (q (q (w 0xab410984b50199 0x15a430984f4860b 0x240407043898b7e 0x12dc04b40e19562) (w 0x29b404881c8871b 0x34625c80d08393 0x18aa1d5c4911729 0xe3427943af8a22)) (q (w 0x45608a84bc871b 0xec614582bf0af9 0x23821dfc1bf0ef1 0xab40f5833f10a2) (w 0x253c4c6877500fe 0xfa1e3c0c70c8a 0x28221f7c0e3173e 0x2a432d43f183a6))) (q (q (w 0x2c42201c0c709b2 0x13fc0208151002e 0x2744314834f0222 0x1462020c0c7095a) (w 0x12b428284fd13ea 0x7c463888208813 0x14041e741f183d6 0x109639f8b38879f)) (q (w 0x1aba216c2a319ad 0x195a220c4c908ae 0x2b7418d829d0442 0x243214ec0c701f2) (w 0x2a4c35040298052 0x31c322894f13f2 0x115e23b86da888b 0x1ec2208659082a)))) (q (q (q (w 0x31c1a7862902a6 0x7405883a28883 0x6ac0d4839500ce 0x199c3bc40b1818e) (w 0x75c04781a888bf 0x100e346840283af 0x72084c21d0211 0x11961c880c71122)) (q (w 0x2f420cdc19b0ad9 0x2522234c413162e 0x31c329446d818e 0x6063800088f3) (w 0x1962240c0c70cad 0x31c36f4487818e 0x12560638986891f 0x1932250c0c70dc1))) (q (q (w 0x31c32844bb818e 0xf5e06383d68983 0xc22262c0c715dd 0x31c60d4309818e) (w 0x133606384cc8993 0xb5a269c0c716d5 0x31c50142d7818e 0x138e063854a89b3)) (q (w 0x23820adc0c702b5 0x31c13c44e5818e 0xe8e06383a284f3 0x17c21b0c0c706c1) (w 0x31c2f644eb818e 0xee606383b889db 0xc8220ac0c70829 0x31c0404321818e)))))) (q (q (q (q (q (w 0x35606380d48103 0x23fa27ac0c71121 0x31c29444fd818e 0x1ae063806a8a0b) (w 0xb7217ec0c705f9 0x31c28542dd818e 0x141e0c588de818f 0xc82285c55f1351)) (q (w 0xc07041b18362 0xc860c587b481c3 0xd661d383590555 0x198c36a86a90326) (w 0x126a28cc343131a 0x1dea203c90f080e 0x24542354521828a 0xf1400780cd0372))) (q (q (w 0x10ac00488390a4e 0x14446280cc801f 0x1252007c42b001e 0x6ac53a40518976) (w 0x149e16085508857 0x26ba200c4011789 0x207431683430c0a 0x15a2199c33301da)) (q (w 0x209a11ec32f047a 0xec44b44417882e 0x176c568452986da 0xcdc30a85c10b16) (w 0x12ec1848749092a 0x28b439688fb0182 0x11c1af452b8c8a 0xc3c1a7453786ba)))) (q (q (q (w 0x12ec32a453d8e2a 0x150608083f08a7f 0x6b22a2c1bb0fd9 0xb744b441ad8202) (w 0x145e28b81108a8f 0x152e4ca891b0409 0x12cc2508419090d 0x212c3bb851d0026)) (q (w 0x1c640a382fb069e 0xb441f941478686 0xcd417983a485f7 0x12424342e785ce) (w 0x3fe26080fe866b 0x134c31585090929 0x15461a186630256 0xdb41b78239058d))) (q (q (w 0x158e1028a8d1226 0x236a2b3c0e90ee9 0x2e9a2b4c10f005a 0x15fc32a40a5814a) (w 0x96c13086090976 0x1f3a2c0c1ed05c2 0xb5a2c1c78d037a 0xd7c3bd825b04c2)) (q (w 0x1f8216bc98d0cca 0x820dec79f037a 0x874052435f96aa 0x155426a84f2814b) (w 0xc608780308aab 0x218a2c2c3df012d 0x130a014c8ad0052 0x13dc00f8ab109aa))))) (q (q (q (q (w 0x6a444a8165000a 0x161e0d58119004a 0x162e3ce81cf1155 0x8264808b5f0411) (w 0x13540c0c1810649 0x1458c88990aaa 0x8242c3802d0352 0x6ac08c802515b6)) (q (w 0x135601089ee8413 0x161e3ea8a1b14e1 0x6f60de8a1b0b05 0x66c0de8b4909a9) (w 0x60c1048587033a 0x6a409f838f0726 0x4640128395003a 0xf84010419d8356))) (q (q (w 0x27bc2bb811909ee 0x17421841bd8412 0x259c0b284f7046a 0x67420e81bd0336) (w 0x6a41ca838f15b6 0xc0d58575004a 0x1765af82090232 0x25c00383e113c5)) (q (w 0x2b2003c06300c2 0x960d5802d004a 0x6ac012856d121d 0x15b4337402580ba) (w 0x1740d580250337 0x1740d5819a804b 0x840c280308337 0x4d406e80068063)))) (q (q (q (w 0x243c01685690276 0x940cd810f0062 0x3072003c05d0356 0x1740d580070ada) (w 0x9665f88aa800f 0x126a018c54510c5 0x101402e890f0042 0x244536413b800e)) (q (w 0x4ec016866f030b 0x1740e4413b80ba 0x84261855a8337 0x4d400280dd0a5e) (w 0x4ec0d5819b021e 0x6ac0cd810f0aaa 0x79a010c13b000a 0x4ec087813501ba))) (q (q (w 0x243c0038c1d0cde 0x1e02e80210356 0x126a010c52f0e65 0x860108a6d059e) (w 0x64202ec1131321 0x149449d410f8356 0x225408581a90106 0x174003853912ce)) (q (w 0x4ee061810f0356 0x5b40b285251211 0x30c02e810f0276 0x2c644b340c3800e) (w 0x33e0618177019e 0x43e3ec845b0701 0x71c3e387db0161 0x2dc4c686650d72))))))))) (q (q (q (q (q (q (q (q (w 0xe4c0c1810f0a4a 0x165c0618007019e 0x1832067c9670216 0x86c2b785810966) (w 0x1f845d38a13042a 0x276c0e3836d0736 0x166c4c6864b0d72 0x4fc50d82e10626)) (q (w 0x742cb80c318fe 0x6a41c98183072a 0x42c44a80cf0106 0x60a087c1ab12ce) (w 0x6a409f83930626 0x42c44a80cf0106 0x1f641b881ab12ce 0x9a067c597021e))) (q (q (w 0x26c4071810b13e2 0x226c43183930306 0x32c4e2893a804f 0x33c0618007004e) (w 0x32e2858b34804f 0x43e085850b1739 0x80c1a88bf713d5 0x2c6401984b903f2)) (q (w 0xe5406e8135026e 0x43c1c980070356 0x9c06780c30196 0x32e08580ca821f) (w 0x33c061810f1362 0x30c065410f804e 0xb842e840cb804e 0x142c4c680dd026e)))) (q (q (q (w 0x24f440c801d043a 0x6a41f883950e1e 0x23c06589b1173e 0x1c0d58027021e) (w 0x33c1c981830186 0x32e0858076804f 0x30ca087c0c3025d 0x32c03b810f0646)) (q (w 0x9e01380cf0356 0x162a03bc16316e9 0x32e00e874b0782 0x5840d480670166) (w 0x1c3cb82c11276 0x42c03b8395003a 0x6b2087c1ab13de 0xaec09185fd04aa))) (q (q (w 0x6a457480670196 0xe4c0c184d702c2 0x6ac1ca8077021e 0x1de4f7810b000e) (w 0x1c0d58161013d 0x27bc08580070192 0x13dc1ef811a813f 0x1dc04f800913d6)) (q (w 0x9c4f7810b000e 0x10ac013c0c3019e 0x27e268809680ef 0x15dc0858b19122a) (w 0x6ac03b856d06be 0x9c24f80270186 0x614013c02717ca 0xe6c4f240778142))))) (q (q (q (q (w 0x30c1af40c98626 0x1de01380770936 0x1dc60e83fd0235 0x13442774077804e) (w 0x1dc0618b288197 0x243a03bc0770196 0x1dc5f240c38922 0x741c8818280ef)) (q (w 0x33e32d84a08197 0x9e01380770109 0x7203bc82d0235 0xdec0c4410f859a) (w 0xbac1b4412f81b6 0x5a413881378716 0x1841bf8639041a 0x9c00381ab0416))) (q (q (w 0x1864878c1d0cde 0x6ac013812f026d 0x30740b480090706 0x132004c0270cde) (w 0x2c019800905a2 0x9c0d58169025e 0x1844878c1d0cde 0x3401981348013)) (q (w 0x59c08280d7025e 0x1c0d58009041a 0x243c60e866f004e 0xba4068400980c2) (w 0x18040198097001a 0x30cc0b3810501ae 0x2402f8063041a 0x19bc60e890f00c2)))) (q (q (q (w 0x1e01380070356 0x1a004c52f06bd 0x6ac2b680090bf2 0x1e013838f000e) (w 0x2607189f10341 0x2e32186cd0805 0x18dc5fb83ed09ed 0x13a006c32718ea)) (q (w 0x1ca41b683b104c6 0x1c00680af1442 0x7a40fa81f9003a 0x8040ff82031022) (w 0x1c0068552804f 0x8040ff820303f2 0x17f439f8102801b 0x206427984b703ce))) (q (q (w 0x115c00682bb004e 0xe5400388110012 0x261c9880d1012 0x3607186610341) (w 0x18dc013c47f09ed 0x345d3832718ea 0x263432586b90ed2 0x80c0ff8201043a)) (q (w 0x7e400481170e1e 0xe4c404893b101a 0x261ca801d071e 0x163c21885a516e1) (w 0x177413b856f0ba6 0x7410e802b1796 0xce59f8590801b 0x192c3b4821d004d)))))) (q (q (q (q (q (w 0x1da410e8032804f 0x18dc46b40338c96 0x15ec16b839912fa 0x1c00680270066) (w 0xcac193813f0022 0x263435486430d9a 0x2b6c052864b0ed2 0x6a40b2838f0726)) (q (w 0x2404481d30232 0x174a006c395003a 0x177458787ad01c2 0x96c5fe82bb0016) (w 0x201c3bd848904b2 0x9e003884910a2 0xdbc00581310f59 0x21244038851004e))) (q (q (w 0xe4c003800d109e 0x6a409f8adb071e 0x2404481d30232 0x22f2005c395003a) (w 0x4fc00e8b5f1436 0x46404481d30352 0x2da420e400d872a 0x2d1c2cd857504b2)) (q (w 0x4fc0b2800b001a 0x22456d81d30352 0xe3c1ca80090232 0x345af8854801b) (w 0x2e004800b0726 0x265c20e84470861 0x13dc2ba83c9003e 0x21145af8869043a)))) (q (q (q (w 0x2b6c0d481650016 0x74c00480890232 0xe5400e838f0726 0x1cfc22680968013) (w 0x2e0f381a30bfa 0x33dc20e817d0576 0x15d425c898d0d52 0x17400e839309e6)) (q (w 0x44c1f8808f00ce 0xadc212811a801b 0xfc41c984b90016 0xe54004800d0226) (w 0x2408984f3071e 0x18dc128842e8013 0x17cc217400b8076 0x2c05580ad05a2))) (q (q (w 0x1eb41d788588017 0xe4c0858007109e 0x3002006c0091362 0x10fc071800713ca) (w 0x244d883930216 0x74c005838f001a 0x17c04180030726 0x2600489b10216)) (q (w 0xc4eb83e70d21 0x1ae41cd8ba68017 0x22f410e898d0626 0x324079807c801b) (w 0x12b4006800b1112 0x267c09f81651146 0x215c45a88250112 0x21ac1ca801d0726))))) (q (q (q (q (w 0x28540e387e1071e 0x6ac003830314e2 0x27ea006c55f1492 0x12b417089e502aa) (w 0x38c43588571146 0xe3c00687291362 0x292400383030726 0x157c50a81c70fc2)) (q (w 0x40c01a8324803f 0x17c041801f0a66 0x71c3f0800d0e52 0x29240d58a71142a) (w 0x28c0d6400d8abe 0x7e0b080d71972 0x4d431f80a70bf5 0x26341d182bb003e))) (q (q (w 0x40406b854100ce 0x74435800d016e 0xe4c1ca838f10ae 0x29c450a81c70fc2) (w 0x157c45a88251492 0x2d5c425400d8356 0x23542a8401f869e 0x9e321871f0f76)) (q (w 0x1eaa019c07b0989 0x81201dc6af0846 0x2a642e0404d86d6 0x13ca027c4750576) (w 0x22f42f38b2d013e 0x180c071858f0c82 0x1ae42b989130632 0x225c3258769131a)))) (q (q (q (w 0x176311860f0a02 0x222410e83c11179 0xbf423e8477058e 0x188c309805d0472) (w 0xdac14386db009e 0x140446b8897015e 0x1b3418588b5104a 0x13e31086430eca)) (q (w 0x5e00a80170d81 0x10da02ec3b30835 0x215202fc0470092 0x186424884d0d12) (w 0x139a031c475139d 0x1d9c32f8707047a 0x2744359887e80fb 0x18432580ed0e0e))) (q (q (w 0x20e46c889a80c3 0x318a04fc39909f5 0x3e44c040a38696 0x2154347879c814b) (w 0x1e2c06f8be2814f 0x1a043cc84408157 0x7c405380ab01f2 0x53c33186f70ed2)) (q (w 0x29e47383430c96 0x18aa055c2bb0075 0x3e464f40ad8a02 0x346654862a8193) (w 0x105407880f7090d 0x35e31580410eee 0x32a44bb84df1001 0x1cd2070c02f0a02))))))) (q (q (q (q (q (q (w 0x7ac15740ed8976 0x28ac378410183da 0x213c422893701ae 0x27dc66383430e32) (w 0x20a081c4ad0a1e 0x40c07c87390082 0x198c4fb844f198e 0xfc25683430a1e)) (q (w 0x229419783388083 0x362081c84d0fae 0x2374667410598ca 0x1f340d8884c8227) (w 0x4be4288807108a 0x4c636d84550a39 0x22943eb83710a95 0x189c097813110c2))) (q (q (w 0x198c36a81930722 0xd0c4c6801d1336 0x62c60e84850a1e 0xcf41df412f8a0e) (w 0x187c10382d2826b 0x272418b8a81024a 0x18cc5e741258bba 0xdac1c28387074e)) (q (w 0x1ec0284137824a 0x154401d86290a12 0x21b42a9854f0576 0x2354432880b0a9a) (w 0x20c0ab8151126e 0xd0c331812b0e46 0x238c2ca802e80a3 0x153c2a8413b8236)))) (q (q (q (w 0x2354432886d108a 0x13ca0aac3430e46 0x64a0b0c8571316 0x4c61a186630262) (w 0x4bc1c880510275 0x312c23d82f480a3 0xcbc17089e50ac6 0x226c43088a5109a)) (q (w 0xe440288817113a 0x1b541a186f70cc6 0x14614f898d0d72 0x29cc01881570275) (w 0x1460c5812f00a2 0xbbc236801b0e2d 0x21ac33489790826 0x19c41f985d70bd2))) (q (q (w 0x4be43284510bf6 0x2ffc15d82bf08ea 0x544432886d09ca 0x12143ab89050106) (w 0x4041a1866308a2 0x1aa4028801d00fe 0x12b4498413b931a 0x4ec00383030062)) (q (w 0x4ee0c5850f1336 0x18441b68037044d 0x128457986950b56 0x121c25d84c10e7a) (w 0x197201bc2bf0032 0x1b8c240841f0036 0x58e157835b0422 0xafc15e803713f2))))) (q (q (q (q (w 0x1d5c1ac8153029e 0x22942a78457090a 0x227444d8a7310c2 0x7403f81010276) (w 0x1c8c36a86a900a2 0x26344fb86630dee 0x16240c5850f0686 0x554431405188a2)) (q (w 0x5561c888448277 0x211454682bb042d 0x4ba0b3c86d0722 0x5443c682bb093e) (w 0x1dd427a84e5057e 0x59c00e807f090a 0x1444c6880b10ca 0x61c050844a825f))) (q (q (w 0xb34628416790b2 0x37e1f185dd01be 0x10842b181df0fb5 0xbc0b082e10896) (w 0x114406f89c7049a 0x38c1c8806f02ae 0x741c88167003a 0x266c39886630d72)) (q (w 0x263424286cd0d7e 0x1eec378850f0686 0x55c02884510c86 0x1bfc20340df825e) (w 0x1440c580df0356 0xc040ef881281bf 0x2134170832f0c5a 0x263436a88610316)))) (q (q (q (w 0x1e9c0488794825f 0xe4400e807f09ea 0x586430889d102e 0x29440d981df0f6d) (w 0x58409741678316 0x14406f88a502ce 0x138c08d87d280a3 0x37e445880f1106)) (q (w 0x29e406f80991101 0x62c42e86f112c6 0x1b1457b40df8bba 0x1f3c27a81250f1a) (w 0x2194405886d09c6 0xba097c01d10c6 0x38c5cf816191c6 0x4be09781570f76))) (q (q (w 0x5a62468a370131 0xe4400e80df025e 0x154a06fc0510bba 0x13340fe8b1f0676) (w 0x23ec17282db06de 0x1bc400e8665159a 0x222c4448391131a 0x220c407885d1046)) (q (w 0x1c02097c0510316 0x13d43c680d10922 0x74432880b10c6 0x5b606f812f0722) (w 0x102c06b8baf08dd 0x113c2568cef198e 0x1cc0368b9f005e 0x266c4fb80e300ce)))))) (q (q (q (q (q (w 0x162428787bb0de2 0x74028816d02ae 0x35e06f812f0722 0x35c0b6c48d063d) (w 0x212206bc0df025e 0x10206fc88b07c6 0x177406f83c102d2 0x263436a80510b12)) (q (w 0x99c275412f81ae 0x2e9c07a836f0472 0x1bc42a58a8d0b36 0x22244248c730f76) (w 0x203c42e88231116 0x263435c818b1106 0x16241e0804082d3 0x35c097816902da))) (q (q (w 0x119c3d7404180a2 0xf0401740d78f1a 0x218c0b6c0ad025f 0x2e34235417790da) (w 0x19fc20584750e0e 0x55c482845d10fa 0x12d408d417d895a 0x17741f48125056a)) (q (w 0x61e596811a830b 0x1404170832f0dd9 0x1c1423841899306 0x17841b785cc8337) (w 0x1b5425d8481058a 0xf3c3c5872700d2 0x19c0cd84750922 0x201c07880f702fa)))) (q (q (q (w 0x32464f884f10a2 0x12b40ab818b0312 0x5f617c89588193 0x11c4109806713f1) (w 0x38431541898b46 0x1edc233889b0337 0x13d43ca84911206 0xbc1c8801d0c86)) (q (w 0x227440b818b0782 0x144020887f114a 0xf3c1fc8388833b 0x205c44d897718de) (w 0x1eda0d0c8a5065e 0x68424681df1206 0x1d9410283a906de 0x1adc4b587230d9a))) (q (q (w 0xf04017810315ba 0xcbc028887f0b12 0x67442682e1114a 0x9ea020c04110c2) (w 0x62c270894b03be 0x6ac49080848207 0x1040c580510206 0xe44242801c8083)) (q (w 0x19520cec88100a3 0x143431541a389a6 0x2444b14027804e 0x6c61e08ca8835b) (w 0x4ba0dec4650f19 0xe44503412f8a02 0x218c41a878c838f 0xdc0b141c990ba))))) (q (q (q (q (w 0xd0c37b8153029e 0x263435481010c52 0x115c24282bd057e 0x1e443d087990a9e) (w 0x258c28c82c10f2e 0x27dc0e48391003a 0x62c321850f0e3e 0x1042e185150b12)) (q (w 0x58e1658316806f 0x7262ee8a790199 0xf1a01bc041006e 0x20d45d041e98576) (w 0x7d62a98c73130a 0x177450b82bb006e 0x1a7201bc0410a6a 0xbd20ffc26b0902))) (q (q (w 0x26341a188f70dee 0xdc0e480408403 0x726056802e806f 0x10421489ff0199) (w 0x14b40204037806e 0x1e0201bc0370413 0x62c042420d8142 0x279211ac037044f)) (q (w 0x11aa11ec98501f2 0x82128c3db0916 0x8d402080370316 0x3345968ca88043) (w 0xde2b988630c56 0x1464244807f11f9 0x16c402d85fd0576 0xe44066801d165a)))) (q (q (q (w 0x8402080370ae6 0x260c46687e2846b 0x198c313862b0df6 0x190c1a186cd0e3e) (w 0x2cb40664255805e 0x842b9803704aa 0x10429c82350082 0xde020818b0e66)) (q (w 0x21643f182e10841 0x11ec100423590da 0x95619d82c68403 0x153c25085090ac9) (w 0xf6c066426b91aa 0x1e840c4c4910312 0x22e41c8801d09fa 0x1aa4460886d1052))) (q (q (w 0x840208573131a 0x38c25e872484e3 0x84c3e4831b045a 0x8b642c800f129a) (w 0xdbc13bc25f06b9 0x54c00a832b09d6 0x29439c829315ba 0x197c332822d005e)) (q (w 0x192c4c682e10cc6 0x230413888590686 0x10445c882910da 0x7ca052c0210ae6) (w 0x20ac007894d022a 0xbc05680a4822b 0x842b98037022a 0x6243cb41158082)))))))) (q (q (q (q (q (q (w 0x1aa41c8801d09fa 0x45445688a71036 0x2634020857302ee 0x27ca020c021006e) (w 0x191c3d582870c26 0x15343578a8d040a 0x202c43181b1108a 0x8f442741158b12)) (q (w 0x4541e0802f02da 0x2944c686d50082 0x136a01bc227006e 0x1b340a283710a7a) (w 0x3d40ca40418c86 0x18a4019834e814b 0xde10480368067 0x62c0ca81ad0641))) (q (q (w 0x217208ac3430cc6 0x23ea0bbc861190a 0x33ba0c4c48511fa 0x1d220d6c89b17f2) (w 0x11a428f80110976 0x2354209812b0466 0x218c435884512e2 0x2184405885d10da)) (q (w 0xd0c33186430e3e 0x228c08988888363 0x333a089c3430cc6 0x47465a41f38eae) (w 0x4e4440405380a6 0x13cc25180531136 0x7cc07183430e32 0x2e1c1a186630226)))) (q (q (q (w 0x62c0cd40538aea 0x47404181ac823b 0xbc1a187190226 0x14c01b8575170e) (w 0x24dc0984053806e 0x14c426884f1092 0x143c38c87310362 0xdc2ba8b870686)) (q (w 0x44e2ba86e680a7 0xdc4290411d806e 0x66e29c87cc8273 0x9640aa811d0272) (w 0xdc2ba8c291442 0xebc07f411d80a6 0x1dd4242805f0176 0x4426e8391003a))) (q (q (w 0x21144b8823301a2 0x2174436886310d6 0x87c29540119016 0x98c4fc854f0a52) (w 0x1f843f187db057a 0x54c22b81010a32 0x121403f89cb028a 0x1d9438f80370316)) (q (w 0x3464c686a90c86 0x62c444896d0311 0x1214068896e82ab 0x4466780d182aa) (w 0x14c29c8037023a 0xa04572825482ab 0x51426d83730272 0x1b343e680d116b6))))) (q (q (q (q (w 0x19941a186630c86 0x2144424884f131a 0x55429c880710b2 0xdc029811d0022) (w 0x14e25583e28023 0xb340fa40d190da 0x4418581630576 0xdc2ba8b871852)) (q (w 0x1f5c3ed8026823b 0x166c02088fd03da 0x5dc3138235132a 0x190c366830b0a0e) (w 0x263433283430e32 0x18b414086c8804f 0x2a341028453036a 0x153443489710276))) (q (q (w 0x202c42e886d10d6 0x1b34185886110ca 0x1cc432587690c86 0x9c0bd80370a1e) (w 0x1c640ab8130804f 0x20d42b141318686 0x4c440b889d114a 0x192c32f86430d9a)) (q (w 0x5a443f413b85c2 0x228c03f805482ab 0x156098813b1142 0x22bc5b08ae50ac5) (w 0x154041881b114e 0xc2c01382e102aa 0xd0c33186430d9a 0xdc0c5864b0cbe)))) (q (q (q (w 0x7f446a848e804f 0xbcc304405586ea 0x154098c3790c26 0x18ac0da82870a12) (w 0x25c454682050a9e 0x2174436886310d2 0x1c7c36688651016 0x192c4ed87690c86)) (q (w 0x105c077853e8277 0xdb41b782190442 0x814489857100ca 0x1f843e387db0b6a) (w 0x1b3418582350fbe 0x1994325865f0c86 0x1f4c02082e1131a 0x9c09d80410a72))) (q (q (w 0x4408e850f0e62 0x141c28e4011806e 0xac41f4402790c2 0x1b343888027023b) (w 0x21b4089884507c6 0x10a42058c291442 0x4401b8575123e 0x4ee1b88c3c804f)) (q (w 0x15d448f842900ed 0x1dc064802e80ef 0x2164426813b0f9a 0x10a42058a2104b2) (w 0x1de0898575123e 0xf8c452813b0fc5 0x141c1b188eb0d9a 0x9c03b82e1023a)))))) (q (q (q (q (q (w 0x247c12c840b0852 0xdc2ba8c291442 0x283421a40278022 0x12441d5871b1576) (w 0xe4400e84f50f1a 0x202c43282330006 0x51c3e7407790da 0x2184431880b10ca)) (q (w 0x3240bd81308193 0xa1c01d85090a1a 0x2a340da82050576 0x4403b88450a9a) (w 0x21ac431880b10ca 0x263436a897110d2 0x192c4ed876910da 0x1bca03bc037004e))) (q (q (w 0xeac38d8abb1332 0x7427a878d0922 0x202c43282330722 0x332064c86b10da) (w 0x171420581138bc6 0xdac65483c30bae 0x2a34102862b0576 0x1cc403b80c9108a)) (q (w 0x25c44c6850f0daa 0xdc436886310d6 0x9e203bc0270022 0x4c21b85c50a3e) (w 0xee2064c7bb0de2 0x38406383fb09ba 0xf2435784c70b1a 0x11bc23984750246)))) (q (q (q (w 0x1cc4064840b0832 0x1ddc03380130ed2 0x1eec2b8864b0a1e 0x22fc46081570de2) (w 0x62c45c8829114a 0x24a401740c7806e 0x11bc239847507ca 0xc4ae81a7086a)) (q (w 0x2414446851881c3 0x198c0708067011a 0x8cc1c8801d0686 0x9c0088037018e) (w 0x1a4c24a408d80ee 0x317c2f085a70446 0x1e5c26386c10b1a 0x11cc24881230792))) (q (q (w 0x2b4c205841108de 0x1b5403380130ed2 0x1bc43dd864b0e32 0x22bc4558343131a) (w 0x19d444d88ad114e 0x11bc23a8bfe81c3 0x1ddc39880c90816 0x25cc11280670a1e)) (q (w 0x234426893710ae 0xdc0c580e1018e 0x23603b80270022 0x166c0338c570039) (w 0xb840ab86f1159a 0x692064c98d0cca 0x228434385710c46 0xbc109804f0192))))) (q (q (w 0x38c07c89130076 0x197c3b489db0576 0xb843258a8d00ca 0x4401b80c7065e) (w 0x31e03b808d004e 0x1b3427585e10101 0x5c077825f04ce 0x1eec2cd8a1b0c86)) (w 0x229c45788ab0de2 0x226c04188ad1036 0x114401b808d018e 0x20603b80270022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,1761313),(4,1008924524702572689),(5,70730683825116388485349511),(6,128649974784033),(7,14698537099),(8,9150593980138648764447),(11,58830784421895),(14,1425454),(15,968323949811458074),(16,1117021915707818015),(17,8523413693231168536719),(18,1035951070201561121),(19,9150643529630154489887),(20,70730425426523139070091278),(21,1417271),(23,14362820694),(24,1008908581716049953),(25,123615579906890551083130902),(27,136354945515551),(28,2039886),(29,6493798902832893984800),(30,10470162465),(31,14362787926),(32,265742616732360733),(37,136904701255855),(38,1441255792728006688),(39,579392512302747952907630862368),(40,824202164665835546),(41,129200736886816),(42,3925067284006751415210772587647460635234795549),(43,8670987648569691291822),(44,114363102093451),(45,8560329705974331482318),(46,12175256455500754657290),(47,58830448975883),(48,69521278336098899612852249),(49,8707408186729768091680),(50,2176968032515577339926),(53,963203790936997240536834424849),(59,9150593969134942552095),(62,15532703494002704834582),(64,9150593986735718531103),(65,8265123232001669980187),(66,15033679905),(67,569514684465960249142689521678),(69,53330340937759),(72,15100780689),(74,16711614633),(75,14228750536),(76,1843400),(77,10604445729),(79,777458384895053158769477689390),(80,15100747921),(81,9187293788211378331798),(82,10551785325735635435527),(83,38219483505848382798536539732298694687),(84,25841274978329),(85,4464548963383836549152),(86,66526963752992),(87,4026990624),(88,4828538781645542729975934202902466387494838290),(89,10670751777),(90,11437229051170372370439),(92,114910576230430),(97,1008921229388922913),(98,26599578134303431016497166),(101,3624255521),(102,1794248),(103,247613398103517349159771635746),(104,9150643508730843815968),(105,213312571277356),(106,386577385977468425090158194705497311125530),(107,8301967180550637813776),(108,767611684168065468537604784168),(111,96723216212690068258275360),(117,190221619224602),(118,1625818158386462726),(127,212942008510136900825406062598),(128,166029410197518),(129,113254932422687),(130,421967084667289578646179748031015021772834),(132,93696215596118192817561625),(135,11879456814),(136,47834259308566),(137,120410953343178),(138,68009678249576630774390806),(139,69823804979453883109982342),(141,1638557),(143,8523413684433464844422),(144,98968060395688),(145,14228791503),(146,9150643533478580568221),(147,123705595469969),(148,136903090487374),(149,10551947481160811274251),(150,6715331001493094449206),(151,8523328109439380889689),(153,55315034689386229911437448),(154,1441218405171699737),(155,792356587214469624769731821600),(156,32438411845661),(157,409868251980709917),(172,13651612981694099316791),(173,14942272559708702466054),(174,16711614645),(176,117660227166234),(177,15772377264),(179,1013429768965857311),(182,8523328109439380889632),(183,96722330548270654896406560),(186,98967590625448),(188,1121523866067714200),(190,1053962173532463302),(191,136904298799280),(192,524934939482761600734606770312),(193,12214255649),(194,1117021915707834525),(195,127008761372829),(198,136900741677086),(200,15101288608),(201,1288047087694594062),(202,1288047087694561294),(203,856757880895007686586643243027),(204,136904701657254),(205,120408737497116),(206,67707446781189112633483290),(207,8671010166567827783815),(208,4193019256106993500821569558529888520876949536),(209,2028377149487147582856308617043978),(218,13208413748962376736809),(220,986406530122899655),(222,460569008283521516626424102943),(224,1121510669914857617),(226,129206643654844),(227,9150639005139605585963),(228,963872582959636512),(229,436897547668365329),(235,7637668203529170501777),(237,14698553489),(239,15100780697),(242,1855515485828022301),(243,14228791441),(244,6715412023398185041951),(248,1612415116274950179),(251,15772426416),(252,124804368777350),(254,14905419600110310195234),(255,262457192598933338477446643718),(256,7932536844291819167761),(257,99515601338502),(258,1441218405239021600),(262,1013395688333213712),(263,1843360),(264,67133518578305132504567109716080394274),(267,15503990960),(276,1121523315976298665),(277,1040432130579177617),(279,98967926169768),(280,819750800968704134),(281,1035928528602734689),(282,94909827262578546871042079),(285,1612345298024603689),(290,16711999669),(291,10551749296938616569873),(292,14698553551),(293,8707800018041639993376),(294,57494912166266088324436131545224568858),(295,1117021914164215952),(296,1040445326933696657),(297,8707921672963255648465),(299,127007083331729),(308,10994520702001000833034),(309,123323420653510604347793440),(310,10994736881380184383498),(311,16711606350),(313,129207784399021),(315,11585037196439035723821),(318,1053944578930204810),(324,7785300018),(328,1058466322848104590),(329,10551929453568162258958),(330,129206643556528),(331,199018785882147),(332,136904701509805),(333,136904701354157),(334,421969577030705656456758333513648002187274),(348,129208187158716),(355,247603725700719154157431570448),(356,1121523312889266344),(366,2211047597099968671261936847208482),(367,74961665669069155716038686),(371,792374110107909430037184716818),(374,1531950),(381,127007553036433),(383,129756265054353),(385,14362001441),(386,91282607284559207266115598),(388,255045873156951779398740230154),(390,15100805277),(393,32989308706842),(395,15772123312),(398,16711491737),(399,1053969321498902735),(408,11437526291494759424041),(409,544983939262373913),(410,15089774440959975768070),(415,247724370401951767),(417,428),(418,16711999701),(419,515045622238861879591110434838),(422,15100788769),(423,17594266632214),(432,145657469609199642671983077534381105168402),(444,247606446115881701997610811420),(454,986406529585971350),(464,136903157948592),(465,8782530964222715566986650928168974),(466,175925887434784),(467,175925887369248),(469,118211392708743),(470,391858252256043039),(472,4021732510230953451554),(477,13758857392),(478,783685165611827259),(479,1441184320109912089),(480,15503909071),(481,15839232176),(482,1794261),(483,6714970653592272502815),(485,15771082801),(487,12987052816778589241376),(490,12027664488512367419398),(491,2150187987074900111955261881860128),(497,1441281081495445536),(500,15772024989),(503,1040445325590577175),(512,58830852251686),(515,86871082541087),(516,57491565236875167558595542488952487942),(518,7600896313666168094752),(522,15052993577442018517068),(523,13355924648407215857675),(525,12175256455500821782538),(528,1414162721943052317),(530,1040449724912812182),(531,129207314784426),(534,708119535935069445070296178717),(537,70730241085243671794827402),(539,58830449360938),(540,1630361895557537869),(542,136904701485232),(543,136351656902713),(544,16617317556468447920791208574851399698),(545,15201053931985522917401),(546,17780452830676257372643791779796344850),(549,1013393482733314071),(551,203424282624101),(553,13355924651156800397354),(555,53331616178208),(556,1396146123604934675),(559,2176968032515577323542),(560,1504245711217672206),(561,15235252393),(563,123708950913169),(564,110025605509579662919589964),(566,264949393471234821048244518918),(572,1787947744971800582),(576,1823976541990764550),(577,936862535235395729),(578,355810211233259546),(579,1841990940500246534),(580,4026925088),(583,1824012830304206920),(585,123705796837406),(587,16711999657),(589,86871888756769),(594,8634058098081557733406),(595,118211393020039),(596,108816532174561988472799270),(599,9187519004480456212653),(605,1751918947952836614),(607,136905037242593),(612,411077715827796721407849408258558233034758),(613,13726043988679308247090),(614,14942074387581001416719),(615,74960116147105199498666038),(617,14351814606019314769930),(620,14351832620417824284678),(621,1441184320109928477),(626,1072086298937728802744458010638),(628,1540279456911376406),(630,247611886318976968973818789919),(634,3689560502618242146321),(636,1035907085977788447),(638,130869909533786226404089873),(642,435578046205519662110949182453532078579718),(643,981886983817388059),(647,416),(649,61484056204827209377949391176130199586),(651,3357699275819103510550),(652,2176931999320511864846),(653,2040015),(654,190221619118106),(655,409868250168680467),(657,13208990254245236752422),(659,1360130521329647633),(664,14698258487),(667,1414163272303001611),(675,264950301936595051686457032738),(676,103371201177208931308200006),(677,4464382314254637989914),(678,1116994974383554617),(681,3758489632),(683,9150287688078612226075),(684,3948067150369521066031),(686,118211392823431),(688,9150296712870456139806),(690,193520556769312),(691,2914833287466285522969),(693,136354878324909),(697,1917155),(698,1884387),(702,4021732510230617849890),(706,1040449725651321031),(715,1008908581581832225),(717,32439284351002),(725,1621353597059530792),(726,1621361843598065704),(730,1116992773615460380),(731,127008760971369),(736,1693419988130267192),(749,200118431744044),(754,136355213959341),(763,554663030920027897868583698464),(764,123705662603297),(771,1058466322848489614),(773,487304289940056460222226387314046782455842),(779,7870322672225898957079418149060642),(788,17594266599438),(789,6510280736),(790,30790016974870),(798,136900808777873),(801,413),(802,424),(804,2213825479221526577166),(805,420),(810,14315123789751604543522),(813,15089887040847405711394),(814,12322780866295170981919),(815,3449143),(817,3514655),(818,3547451),(820,837768498281513018),(822,3186967),(824,15772287152),(826,1053968771675086944),(827,3514653),(829,3383583),(830,12618036867212570648598),(835,111834272372428192084607026),(836,463920795304517711),(837,14794739135668052885538),(838,1441184319908610073),(844,3186987),(848,26391433527334),(849,29922832695026112912244742),(850,463901001343385614),(852,3547439),(853,123323642009937538569273382),(856,1121530462063968462),(858,8634112141279569002526),(860,3547447),(862,136903225057464),(864,58830784872486),(865,11806461172968749006865),(874,3547457),(877,6510215200),(878,3285353),(885,963870386419859479),(888,409860003831472142),(889,1117022465396703432),(890,3481935),(891,3514703),(893,1585333595798167584),(900,3514711),(903,1035908187906162790),(906,32989308665882),(908,3514715),(909,113812943544455),(913,3514721),(917,127558450012336),(918,481918149437308975),(920,3416427),(924,10551929453568162258970),(929,134705678393552),(930,9150404802557564420126),(931,492746647754446132791208009302057658155042),(933,463901001410535438),(936,15100797073),(937,10551803340134145040406),(938,11585037196439035723823),(940,126458267345102),(941,247614305056154502556540813318),(948,3449191),(951,819742001720664094),(953,833263249520951440),(954,355810211233259542),(956,1441184320109936669),(958,355801964828868625),(963,30789479956497),(981,66527433523256),(989,409860003831472150),(993,1072108970797892674968132771862),(1002,1008908581313396769),(1011,1058470169931104430),(1025,136904903024814),(1028,819735405792378934),(1033,8043600154838469697559),(1034,1116994972370288697),(1039,1044962121572991159),(1049,86446239720617418101612558),(1054,436892599530545169),(1055,1116992773749678110),(1056,136904701190297),(1057,94568604172318),(1090,8523328107242841112599),(1095,123708951060619),(1097,1008920128266493985),(1100,5866753748655930482823),(1113,1035926881885814886),(1125,810745251451093022),(1128,9187523510829667696793),(1129,1116979579207491614),(1130,1585320400450592800),(1131,96723216208173269390852128),(1134,86441553765684210439553055),(1137,6107619354),(1138,96723215973965194959642656),(1140,481917599077490714),(1141,3383611),(1142,3481959),(1147,3547423),(1148,11142297321521979711530),(1149,481918149437284378),(1155,6510215197),(1157,136354878316717),(1158,11142315338119512449038),(1159,123155906691105),(1160,8043712770668483002454),(1161,1396182408629731366),(1166,15772483792),(1167,15772434634),(1168,15101190304),(1169,8486511180284925698087),(1171,2892097),(1172,544988887064903712),(1178,15839207605),(1180,129208119845033),(1182,6862904954082770862138),(1187,136349911810081),(1190,1040455773166624934),(1191,3481903),(1192,9150310227519171952656),(1194,136905037054153),(1195,819754099772031030),(1197,11437373171306787553299),(1200,6288294709540321106910483858055195),(1201,927828394320977935),(1204,59380809392170),(1205,3383607),(1206,7600896314770914394139),(1208,1053968769124950074),(1209,1053968768856514614),(1211,9150593986729276547159),(1214,91277847448039477437923375),(1217,9150593984536427307062),(1218,1117015865104793657),(1222,432),(1223,810742502202261534),(1225,14905446625006609326090),(1227,8634112156669644849190),(1231,5903674260600472608903),(1233,16711950520),(1234,896339319089276676858792239134),(1235,123709085368374),(1237,16711803038),(1241,14759061656807043137586),(1243,1035930179346415677),(1244,136355281076404),(1245,1053929181136314398),(1247,9150598484837520367673),(1252,16644538541),(1259,1040445877024596103),(1260,6369290704535133238451958136061982),(1261,3449203),(1268,200118431735852),(1276,11142315338119445266446),(1277,1117021357562339383),(1280,1396182408629755942),(1282,1396148323836420118),(1283,9150639005139001606187),(1285,113812742217870),(1286,136354878587085),(1288,13208332681418425950255),(1291,8707872122370828664976),(1293,481917599413035034),(1294,15772483760),(1296,15772434602),(1297,9150598470542459920441),(1302,3481963),(1303,114907086069847),(1304,827014676003959742973000204302),(1313,127008761258153),(1314,108202661326189092844003375),(1316,1053965468711075873),(1317,810745250310135838),(1325,8043600130098720235574),(1326,123159999938588),(1330,16710967353),(1333,1914056233065988110),(1337,1008926173902356513),(1339,136905037242544),(1340,129757875871889),(1342,16712007861),(1344,16376488124),(1345,1058466322915647686),(1346,6715263390866586460175),(1350,66524144861216),(1351,127007620407462),(1352,916185040805901156987932467227),(1355,136904701509808),(1370,114363102478471),(1379,136903090577553),(1380,16712106215),(1381,7600878300365559554063),(1384,13355929156955920621615),(1386,891425031574011810672575840326),(1390,11437373169657520209951),(1393,136905037242576),(1394,10551893412126692425745),(1395,10551785325185745502233),(1398,53330005327897),(1401,14315123789751940145186),(1402,9150548933144977547322),(1408,200118431785004),(1415,13758759057),(1422,127558852821031),(1423,14905419600110645796898),(1430,127008761372873),(1431,1121523315976626377),(1432,15839338695),(1437,111838108835818465202454612),(1438,129207784661197),(1440,129206643695786),(1442,13318999609771288756258),(1447,1044962122311000233),(1448,114361021341801),(1452,16711590041),(1453,53330273763357),(1454,136904768422005),(1455,127008022716551),(1459,8560329705972183711912),(1468,136904768413877),(1472,16712032425),(1473,6752269527285920612497),(1475,129207784653006),(1476,129208053088462),(1477,797232803033186448),(1480,10551947455322220896270),(1487,127008023109782),(1491,1396148323836420134),(1499,129208119795857),(1509,1058470169729679532),(1510,113812943659143),(1511,1116991675178483832),(1516,12322888959833724805134),(1525,1053941280395296874),(1527,927840490828922958),(1531,9187519004478308466856),(1534,8633913996085943459883),(1535,66526963695648),(1537,1008905284121591904),(1538,544988887132012576),(1541,963870386016215063),(1544,1630433370859986986),(1545,9150620988537844391975),(1546,127557241798801),(1547,100949106358957323512569887),(1548,11437373169657520111647),(1550,123155906789409),(1554,61479228956678916948735770943967002658),(1555,777516413555760094553181634604),(1556,1117021915372273838),(1563,1035914785915191329),(1564,14698479797),(1567,16711999672),(1574,136905574113464),(1581,129208119853225),(1584,15772229808),(1591,13872496536165609562167),(1593,1117005969499996217),(1600,136904701509837),(1603,13208350699117684908079),(1605,9150639005135377129515),(1606,7600896314764337471503),(1612,8486322008206566809616),(1620,9150593984536695742522),(1621,981871590654828571),(1624,1117021915640823996),(1627,792729753094307879),(1631,1035914782559707169),(1634,136354139668508),(1637,1504311682318065678),(1639,1499182),(1641,12322785372643577421855),(1643,10551803340134145040398),(1654,1504317179809054790),(1655,1558295504688332826),(1657,1117021358502240355),(1658,11879653422),(1659,119860593516682),(1661,1302574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23646081c7086d 0x2b52063c1451989 0x1cd437483c900ba 0x11425d847908e6) (w 0x64c07b80f100ce 0x44c01780c7069e 0x22e428a84510816 0x1da41a186631052)) (q (w 0x14e411a405d8c96 0x2634332805d011a 0xdc45f88c10ae2 0x1e7c38d80cc80bb) (w 0x8cc1c8801d09ea 0x23642b88b5104a 0x2a42063c4a70465 0x31c4b984f10946))) (q (q (w 0x11c4033819501c6 0x198c1e281230372 0x32632589db0686 0x108409a82e501fd) (w 0x25cc21b82670336 0xd3c0c98013018e 0x190c36684dd0192 0x263433283430cc6)) (q (w 0x1bec01740c9852e 0x190c38f80c901c3 0x44c070408d811a 0x190c38f808d0816) (w 0x172413386a2811b 0x175c089840b0b8a 0xf0c02780ef005e 0x19456e80190472)))) (q (q (q (w 0xdac1b6836f0c56 0x81419789130576 0x1cc404682e1151a 0x192c28786cd0cbe) (w 0x20402e80370c86 0x236008802700ee 0x44c20583910779 0x44e0a28a5c8193)) (q (w 0xdbc21d874d0bb5 0x23ec56884cd086e 0x3c41c8801d04c6 0x206c45680c9005e) (w 0x64c1a7850f0e62 0x72064c3430cc6 0x2e9c13e82bb196e 0x26140158a8d1436))) (q (q (w 0x64c03380c9109e 0x192c331865f0226 0x23433a88ad0686 0x1dc040800f00ba) (w 0x4601b8011004e 0x14643a482bd0bb5 0x9e242807f09b2 0x53c16d83090889)) (q (w 0x281c47d872d02a6 0x230441488b9003a 0x1de2a187e280bb 0x15d451082590272) (w 0x171c4f484368103 0x1d3c3b084cb06aa 0x276c1b6836f0cb6 0xa2c2e3408d8c96))))) (q (q (q (q (w 0xe4402e40c984be 0x8ec04684890192 0x23042b888291172 0x2043258769117e) (w 0x8e4200405d90da 0x154c046824101e3 0x10fa08ec571015e 0x47402e823503be)) (q (w 0x263428786650e62 0x22e400880811182 0x21b401b88bf1052 0x116022848080bb) (w 0xd3c0c984370026 0x132c172835706aa 0xdbc32d81fd0ec2 0x276c1a1866306da))) (q (q (w 0x77c3df40818c96 0x11c467b41318fbe 0xacc29684991662 0x9d42ee81f71962) (w 0x19c40b18252828f 0xdac2ee84890576 0x30a4510891f028e 0x51e00880370aea)) (q (w 0x141424080690325 0xb1c03580e701ca 0x20ca034c1fd0caa 0x77c037806b8a5a) (w 0x3ac1ec802e81cb 0x2640be88610a0e 0x39442e848d0a5a 0x198c0ef80a10f1a)))) (q (q (q (w 0x9f2073c3430e32 0x1df43e1896d111e 0x6d42258ae7058e 0x1f3c1ba8391108a) (w 0xd0c331898d0316 0x202c432864b0ed2 0x20542a982870f5e 0xbcc31640eb853e)) (q (w 0x21140da844b06f2 0x242c075817b0722 0x202c432864b0ed2 0x154c143897110d2) (w 0x1aa075c0e7102a 0x25a2035c18b191a 0x16942eb84010542 0x54e15d872b05fe))) (q (q (w 0x1e340a9809100d5 0x154c075801d09ea 0xd0c33180e7102a 0x21a4435880b10ca) (w 0x205405081bc80d7 0x202c03580af0a9a 0x51c008805d10ca 0xe443d6406b806e)) (q (w 0x141c1ec816081cf 0x14b404c817d0fae 0x1e0407287d3091a 0x39c072c1df0142) (w 0x2482073c3430cc6 0x1e8c3d9877f03c2 0x3ac2a1820c81d7 0x7428c807f00da)))))) (q (q (q (q (q (w 0xcbc19e839901ce 0x3c2073c3710022 0x1f6c3d180690b52 0x150c3f087df0f8e) (w 0xd0c33186430d9a 0x198c072829f0aa6 0x98c3a340698686 0x1f7c3e387db0ae2)) (q (w 0x3ae2a180e58fc2 0x154c034801d057e 0xdc41b6836f01ce 0x1cc40a3805d0022) (w 0x1a603580370a1e 0x7f2073c3910b69 0xb94240839110a2 0x7b414080430026))) (q (q (w 0x4e43a98cd70842 0x19941a1866301ce 0x10b409c40e7931a 0x39c00e82bd01ca) (w 0x81424483430cc6 0xcec19b86430d9a 0x1ac0348543015e 0x4401b850f0e62)) (q (w 0xd82008c14700ba 0xd3c38a80bd05b6 0x1424247874c80bb 0x18ac21c83f71602) (w 0x48c23840698db6 0x39e09888aa80d7 0x1e72078c52d14b9 0x48e45587bf0142)))) (q (q (q (w 0x177448e83ff0de5 0x51e16682fe8263 0x65c33e80f70811 0x1c6438486630d12) (w 0x238c18141538686 0x20c0088155800e 0x440dd818b14e6 0x5a62a1850682c3)) (q (w 0x1c18188e31149 0x1f7c0938c3682ef 0x62c0b081af09f2 0x59a093c0370022) (w 0xc0c0f8812702a6 0x192c4ed844f0ed2 0x5840b48177000e 0x4408180370022))) (q (q (w 0x6cc0db80d6824f 0x35c0ab816681af 0x35e093801102c2 0x4406b815502cd) (w 0x119c20340d782c2 0x2843d741278316 0x6bc07841538f1a 0x4600880d70376)) (q (w 0xc9c1b586bd0571 0x287415d85530912 0x442d780d7923a 0x18c430c81e681e3) (w 0xd1404b4155923a 0x5842248c8082c3 0x1dca0b4c011165e 0x12bc54b8c3f0096))))) (q (q (q (q (w 0x5a4025c5af00b6 0x16e00880f10ae6 0xb241668b7917ed 0x16bc14c8a9705f6) (w 0x5a41a281e682d3 0x3c42b9805b02d3 0x404272405b8022 0x1ec05240f18d52)) (q (w 0x9a41e8865c80f7 0xa143a486990976 0x235409585c508d2 0x198c37b84370e62) (w 0x104c287851f0e3e 0x25c443586430686 0x296405886910ba 0x47411d808d00b9))) (q (q (w 0x143c2b887690e62 0x220c40788890c96 0x1440088621110e 0x15d45c380a502ae) (w 0x115c2be405180b6 0x19943aa8ad105b6 0x12240648ccf131a 0x15c408e823b011a)) (q (w 0x21843108b871146 0x15d443f889d102e 0x1cc4450864b0ed2 0x14402d80110a1e) (w 0x144041819c80a3 0x17602d8b8880a3 0xba041c0a510c1 0x198c0ab824d003e)))) (q (q (q (w 0x7e04183430e32 0xa72052c4a30d61 0x183c052802f0962 0x105c06486870c1a) (w 0x228c27682e10ae2 0x205c44e887f109a 0x197c041801f1142 0x143c398864b13b6)) (q (w 0x174028805b0022 0x28c0158c02803f 0x1f643cb81dd063a 0x1bc402080e300de) (w 0x226c42785f70f76 0x14400f88631102 0x12a00fc0110316 0xf2440f404182d2))) (q (q (w 0xc12025c6f919a6 0xaec23a804b0d52 0x1fc2ee8a1d123a 0xe444018391003a) (w 0x15cc020404b8b5e 0x12c020c5af01ae 0x4401c8011003e 0x79c1d080cc8097)) (q (w 0x105202dc75900a3 0x18ac60b80f7066a 0x1e3415d805b005e 0x13d427284570176) (w 0x7464684850eea 0x202c432818b0722 0x21a41a186f7131a 0xa3c18b405d8022))))))) (q (q (q (q (q (q (w 0x1be3f38a211796 0xafc15e836d01c9 0x146405784db0e62 0xc9c32186cd0a1e) (w 0x14e406685b90c6e 0xe442ba806f003a 0x7403f805d0022 0x12e025801f0722)) (q (w 0x12e02580390021 0xe4400e81130909 0x12c00f888110c6 0x5542b981688097) (w 0x10f40b0405d8b5e 0x15cc0cc8b2d056a 0x62c2d7839701ae 0x10600880410022))) (q (q (w 0x19a2041c1db0ce1 0x1ebc1938b59012a 0x25a04acaed0aa6 0x2c3c1e281e70382) (w 0xaec02d40a5859a 0x804298878d012a 0x285a02dc85d108a 0x144a04ac5dd167a)) (q (w 0x1e7c2b8811d0192 0x1e1427682bb012a 0x8043c5879d0f32 0x192c4ed87690aea) (w 0x25631080a50072 0x14464c89f90f3d 0xf1c03f82bb0eb2 0xe44c686a90402)))) (q (q (q (w 0x16c04a801d00de 0x23543ad40518aea 0x1ec27f811100ea 0x18ac1e680f90526) (w 0x202c434885d108a 0x198c321871f10ca 0x29942c6405b8686 0x215c4b983cd023a)) (q (w 0x7c4310885510a2 0x132a03ac64b0ed2 0xca43b084410af2 0x1ce456e8033029e) (w 0xd0c33182e101f2 0xce32589db0cbe 0x29c166808300ea 0x192c3b4862103e2))) (q (q (w 0x2b4407b802680f7 0x215c4b9877508ae 0x1ec019801d00de 0xbc02d803903e2) (w 0x192c3b4862100a2 0x1042ba850f0e62 0x7e008801f0096 0x1612013c3df0199)) (q (w 0xce27984f7096e 0xa6486800d0051 0x22b2020c3330f5d 0xa0c0ff400d801a) (w 0x166c07781ed0086 0x1460c980130626 0x11c14084811325 0x3d40c786a50e96))))) (q (q (q (q (w 0x514242404781de 0x284202dc8490f9a 0x26942b8821d05ba 0x1cc432587690ffa) (w 0x98c3f287f90a1e 0x17745988a8280f7 0x21b2041c249019a 0x1060178af50082)) (q (w 0x27204ac29f0461 0xa7c169409d853e 0x29e14f8396814b 0x2342064c29f0ee5) (w 0xa7c5b340d7853e 0x3de14f811681cb 0x2fda088c8cb0039 0xa7c5e54113853e))) (q (q (w 0x4ae14f8c28822f 0x1ba02bc29f00ad 0x8a400e406f853e 0x55e14f8b8a829f) (w 0x93a0b0cb4f0039 0x24e400e4169853e 0x4de14f813682ef 0x72092c29f0249)) (q (w 0x1c181401d828e 0xdbc0ad81fc828f 0xd8c17782210432 0x23ac0888ba706ba) (w 0x1f1436683e912d6 0x1fd4487813b07c6 0x1fe43f28083003a 0x243a00ec2e10bba)))) (q (q (q (w 0xf8c087c163021e 0x745c386430d9a 0x247c2e7840b04b2 0x20043f685750256) (w 0xc2c008883f0ffa 0x4ac67d401d8bba 0xf3a00ec01d0aea 0x2472031c50100c6)) (q (w 0x14043d585a5145e 0x4c609884708223 0x32a209dc491011e 0xd3402941638012) (w 0x1ba00eccfb003a 0x7600e817d8aea 0x20020c4c1d50619 0x5f400e801119f6))) (q (q (w 0x7b407d84c8803b 0x87447c831b12b6 0x15e4304418b86aa 0x33ec3f641978afe) (w 0x66e2a187c48333 0x164414485a516b9 0x13dc27983c90946 0x263435c831b01c6)) (q (w 0x1420cec64b0ed2 0xdb407a865509b2 0x22c2a98065050e 0x276c0cb898d11ee) (w 0x75a028c2e10c96 0x146c00e4065827e 0xbdc195818a8117 0x1aa4244855311f2)))))) (q (q (q (q (q (w 0x1fb20c5c98d0d72 0x2a020d2c863003e 0x33d4117836b0c36 0x33412c8c6106ba) (w 0x15d44c686651442 0x22c00e81a505c2 0x15d40458b87021e 0x102c6768954803b)) (q (w 0x43e2ee891f019a 0x760be8cfb0039 0x5f64348a4510b9 0x69e2ba852d170d) (w 0x69a087c10f170d 0xa4200ec01d0116 0x7ac082408b82d6 0x2e9c1b7836d0472))) (q (q (w 0x263435c80af0aa6 0xb8432589db032e 0xf6050803c820b 0x263a031c92700c5) (w 0x5dc0c2816b870a 0x18c1f141a78056 0x109c1c640638bba 0xd741098259084a)) (q (w 0x32ac4b588eb1226 0x117c2a586cd01c6 0x69c3e283710ef2 0x20043b78063007e) (w 0x18e3fb82e10616 0x1fdc0318111028d 0x18e18588010ede 0x1a7406c81fb184d)))) (q (q (q (w 0x244c00c84810d2e 0x52c0a4896b11d6 0x1de422f854b0d9a 0x170c2a187c506e2) (w 0xb843f288010b12 0x3640d5849281b3 0x20043b787ed00c6 0x33ec00e80210616)) (q (w 0xf62a1803c80c7 0x166c1ce82a70745 0x7ac058813f0e2a 0x38c0798ba7032e) (w 0x18b435c866513b6 0xb840a3898d0c96 0xca415e8c248163 0x1f8c3bc8b5b0656))) (q (q (w 0x1b342c485c3026e 0x192c4ed81970c86 0x14c457882905c2 0x366031801d01a2) (w 0x1f8c1b8875111c9 0x1b341f18801026e 0xc2c06c80d10c86 0x346031801d0042)) (q (w 0x218a06cc4910905 0x51c436854d0222 0x2d607d80b48293 0x5ec4a383310421) (w 0x11e4240867302be 0x14dc0f6825b016a 0x2a041b5871506ba 0x56430484b10c1e))))) (q (q (q (q (w 0x19944ed81970c1a 0x170c4c6864b0d72 0x15bc17081470b12 0x524031814b80de) (w 0xc2c00e802101a2 0x1c01e80408293 0x52a01ec14901a2 0x344031801d0042)) (q (w 0x29f41644021807a 0x29c2d7802b02ee 0xf600e80210616 0x30fa020c93502b9) (w 0xac50e81550192 0x8401e8cfb0b5e 0x33ec018401d803a 0x21041a582c88043))) (q (q (w 0x8144ec403d987e 0x263433286430d9a 0x26ca031c2e1003a 0x29e236868b05c6) (w 0x8744be8399174d 0x20fa068c2e10e5a 0x414185803719f6 0x104c42e40378b12)) (q (w 0x2244308cef0016 0x21ac09f893d02ca 0x52600881988017 0xec336850101f9) (w 0x2a341b782bb0caa 0x244c00c801100c6 0xb84316898d0d72 0x183405f80850033)))) (q (q (q (w 0x1ff430985710432 0x1f943ff87f70d6a 0xc2c41f862d0ff2 0x1ae4489864b13b6) (w 0x44400801d131a 0x31ba07ec14905c2 0x15cc01b81470b6e 0x84c32187650fee)) (q (w 0x744c686b91226 0xde17080111002 0x73457685110155 0x1fdc0a4803701fa) (w 0x44400830b107e 0xdc40cd403799f6 0xdc0a4801100c6 0x3f60d5820e8157))) (q (q (w 0xde67d80370156 0x2ec01d85110031 0x1f944008a1b140a 0xdb44c686b90ff2) (w 0xafc15d87ed015e 0x1ffc185883f0aa6 0x2ae01b801d0022 0x15cc03d8b1d174d)) (q (w 0x16943ff898d0d72 0x1fdc055814718de 0x1fb4400830b107e 0x4401b86430eca) (w 0x1de40cd407b803a 0x190c366807b01fa 0x4418587ed107e 0xde410e8a0080f7)))))))) (q (q (q (q (q (q (q (w 0x2ae405886510d2 0x326400480ad007d 0xc2c0558ba71246 0xcbc057878700f6) (w 0xafc15e898d0d72 0x2ae0bd8037151a 0x218c3c681630075 0xfc29c81a081fb)) (q (w 0x7f42cd815b030e 0x65c0f5821b0542 0x3f41b682e1174e 0x1ec18580ab0b12) (w 0x1d941a187230f0e 0x276c4c686b90c86 0xafc15e82bb0c96 0xcbc0578037151a))) (q (q (w 0x25a2055c01d0ae6 0xb6400d846d00d2 0x21ac4b88997017a 0x2e9c18c891310ca) (w 0x2bc00e89b7043a 0x1cc44c686b9065e 0x2a3415f82bd0a1e 0x219402a87ce80d3)) (q (w 0x2ec00c40559016 0x281450d87db0f8e 0x103402a837106da 0x1444284850d025e) (w 0x5bc034803b009e 0xcbc057801d0156 0x190c36683430e46 0xaf415d898d0d72)))) (q (q (q (w 0x6601b8a8d057e 0x230443680d1117d 0x263435c86a9006e 0x31ca02ac01d0032) (w 0x1e843c385270782 0x1a64c686a90012 0x38c0d4808f0045 0x28143d089510426)) (q (w 0x263435c8787174e 0x7f40ad88a48047 0x2d4011832b0a72 0xdb409f8069007e) (w 0x18c1708a1b06de 0x1ec008830b0ae6 0x20a446088b910da 0x263435c80371916))) (q (q (w 0x5ec02a801d0032 0x1f8c1b880628047 0x4400c886d0046 0x1e341e480d88033) (w 0x25c40e78a1102fa 0x51c058886310d2 0x192c3b48023803a 0xcbc01b801900f6)) (q (w 0xfac52180e480ab 0x38c4cf81d7023e 0xc2c2b9807d0016 0x31bc3c685a5003a) (w 0x1f542cb8ca9039e 0x1c0d5807b10c6 0xd0c38c864b028e 0x15401b86430eca))))) (q (q (q (q (w 0x1ec19780b10032 0x1cb2005c0370032 0x15605882e10736 0x64006800b10da) (w 0x2e03d8037003a 0x2c03d87510f19 0x143c39880ea8033 0x1e1c00c877906da)) (q (w 0x190c366832f015e 0x2c54682bf057a 0xaec10b8037003a 0x1da00cc00b151a) (w 0x2c008806306e2 0x54a00cc01910da 0x150c3e781bf0386 0x18c058803680c7))) (q (q (w 0xcbc03d800b0032 0x1a402a88c080d3 0x1ec005801900c6 0x26ac005c01d006e) (w 0xb641bc4019834a 0x6667d8018806f 0x16b202ac9ab003d 0xafc01b4063968a)) (q (w 0x2bc2a98315050e 0x23e201bc98d0d72 0x182a034c25d057a 0x2bc2a9803706ea) (w 0x202c31089710a26 0x276c3b4821d10ca 0x263435480690c96 0x7443588690016)))) (q (q (q (w 0x1de24b8112806f 0x6401b807b8ae6 0x66005801d0616 0x86408e80511159) (w 0x1ae45d3810503d6 0x65c2878731131a 0xde32589db05c2 0x27c00f84ed0251)) (q (w 0x26343328825115a 0x192c4ed82e1032e 0x640158843006e 0x14600e800b0c42) (w 0x20403ec2770a25 0x1da44c686650ae2 0x192c4ed82e1032e 0x15445540818656))) (q (q (w 0x2c310802b1086 0x1d7c36e84a880ab 0x15c404084cb03d6 0xca4195805100aa) (w 0xac00e8843006e 0x192c4ed87690c42 0xde00c82e10016 0x19942b8808d00f9)) (q (w 0x143c3988769131a 0x192c4ed82e1032e 0x33ec01b40518656 0x2e9c1938c4c806f) (w 0x167416482130c36 0x16bc0158573029e 0x263435c801d006e 0x228201bc00b0032)))))) (q (q (q (q (q (w 0x166c02ac15b0a72 0x1f7c1b682a1163e 0x154c0f5821d0436 0x1b345d38779015e) (w 0x65c4c686b90c86 0xdc32589db05c2 0xe6429b407d8032 0x3ec4ad818b0976)) (q (w 0x209430b819d007e 0xc2c10e80d10636 0x263433286b90d52 0x192c4ed82e1032e) (w 0x5402a4081864e 0x26dc0fe890d0d42 0x23a4396836f0732 0x20445e882104c6))) (q (q (w 0x65c03e83290656 0x2634354801d05c2 0x2c00c864b13b6 0xc2c01b807b006e) (w 0xb2200ac00b003a 0x15cc03b8161048a 0x16bc015801d0616 0x5fc04c40198016)) (q (w 0x2c00a85530576 0x12241bb87ce806f 0x54c3d782c303be 0x21a401b832d0a26) (w 0x74405886512e2 0x276c3b480150c42 0x46a01bc00b0c96 0x47415d87e102fe)))) (q (q (q (w 0x7408285530ef2 0x190c36680150c42 0xb840cb850f0e62 0x2e9c0f5864b13b6) (w 0xdc005898d0d72 0x2bc2a189b680ab 0x545d38055043a 0xde01b898d0d72)) (q (w 0xdc19389a30029 0xf40bc40158016 0xac18580150b5e 0x1a428940158016) (w 0xc44b888690046 0x188440588650042 0x2634354801d001a 0x2c32589db0ed2))) (q (q (w 0x8c67d4021802a 0x1ae40158add031a 0x2c3258769131a 0x841708015028e) (w 0x7b402880248047 0xe6c396835d19f6 0x199401082e10046 0x340058621131a)) (q (w 0x6ac1078015003a 0x1faa005c019002a 0x44006c00b199e 0x6600580ca802b) (w 0x2c3f5851b0021 0x1de43e6401d99f6 0x333c00e40219446 0x224c11987f6803b))))) (q (q (q (q (w 0x3c04581f88047 0x1e0a01bc01d00ae 0x77c46987870122 0x119c3c1403d8022) (w 0x4d41d387a50582 0x7401e87c506e2 0x190c36687ed1002 0x31c070403d8022)) (q (w 0x1fac1a187231002 0x4401e87f70016 0x1e2c21f878680a3 0x4b40d481d303a2) (w 0x3542b240558016 0x2d6c3bc814d120e 0xd0c391867706e2 0x4c202bc6430d9a))) (q (q (w 0x1542678c0508ea 0x201c42280570f9a 0x213400e885910a2 0xde0058051006e) (w 0xdc427848d0261 0x1943d640378016 0xdc409a88fb11ca 0x216442280550f9a)) (q (w 0x7432186cd0016 0x13a4085803e80ab 0x11c422183c90f5a 0x21642678c0508ea) (w 0x38c1a187090c86 0x150c010892080cb 0x215c02a8065109e 0x1b344228051006e)))) (q (q (q (w 0xc22010c00b0c86 0x2dc15582ad04c2 0x2024160836d06de 0x23c049878b11ca) (w 0x1b34354802100ce 0x21140288643131a 0x74005885510a2 0x23941b58cb08043)) (q (w 0x2f3432186cd0276 0x2ad460886f2806f 0x24a42ae803e80ab 0x1234491406590b2) (w 0x1e2c16086a100ca 0x215c02a84750922 0x1cc45e6803717fa 0x74005850f0042))) (q (q (w 0xe4c028401d80a2 0x2484011401d803a 0x60c0d580111002 0x2ca010c00b003a) (w 0x7401080238016 0x44400801d82da 0x8401e87f68043 0x248404280218022)) (q (w 0xe4c010c0210356 0x2c00e8858806f 0x841c9800b109e 0x2bc24689be803b) (w 0x21142a187cd06e2 0xdc00e80210016 0x7401b8182803b 0x94404e401d8016))))))) (q (q (q (q (q (q (w 0x3c21480cd0c0e 0x7628d801c801f 0x263a00fc01f109d 0x4cc525856b1706) (w 0x1fac119802d021a 0x20040ef87f70016 0xd409e40218022 0x263c08d834101b6)) (q (w 0x2c3f5822b1392 0xe1c0b540358022 0x1fac010822b006a 0x1fda010c00b0022) (w 0xd63fb85610c56 0x8600880210122 0x77400881e10069 0x142406740218042))) (q (q (w 0xcdc19d836f0a1a 0xb7c2a984570912 0x1fdc3fc87e51002 0x1fb40ef87f708f6) (w 0x54160801d0fe2 0xd600880210f06 0x5401a88d30f0d 0x8600880210f06)) (q (w 0x1fdc01ac1e30925 0xd413587f6806f 0xb0415e87830cb6 0x122439183370676) (w 0x1f944008343015e 0x1fc43f683710ff2 0x443e2801d0022 0xf446980ae807b)))) (q (q (q (w 0x843e28371002a 0x126a00ac0110fda 0x4404281df006a 0x4600a809b002a) (w 0x74005804b003d 0xbc457282c6802b 0x1c5447b8281047e 0x263409c80af0912)) (q (w 0x21243e6814506e2 0x2c422880710a2 0x77c667801f803a 0x16c4224021802a) (w 0xd60ef801d0016 0x5401a83491345 0x7a010c0110042 0x7e66780150a86))) (q (q (w 0x211442488dd1025 0x20ca01ac01d0016 0xd4137807f0a86 0x4541a186630042) (w 0x4400a801f003a 0x15f200ac0150a5a 0x234207872d05e2 0x98c08e823b0b96)) (q (w 0x9fc3ff89bb134a 0x1fb4310818d00de 0x1ff43f887f90fca 0x1914476850f0e62) (w 0x440068575003a 0x2e414c400d802a 0x54008800d031a 0x163200ac019001b))))) (q (q (q (q (w 0x15c456882bb16a2 0x1bc0188a490052 0x941e68bd908ea 0x1cc41a186f70aea) (w 0x1aa432288ed0a1e 0x40c03f8147131a 0x5600e8015001a 0x64428388e302cd)) (q (w 0x6ac20380150122 0x63200ac00d028e 0x5460e890f0c7a 0x542498011001a) (w 0x4200ac00d0356 0x124a008c01500ba 0x440d5890f080e 0x4667d800d801a))) (q (q (w 0x2d6c00ac3370761 0x213429c87cd0ef2 0x2b442e584530876 0x4ac4b9885717fa) (w 0x190c32286cd145a 0x213c424885510b2 0x15d40058845100e 0x340088393003a)) (q (w 0x7e08580328033 0x2c42c81c9109d 0x10fc1df87ac8043 0x84004801f0f9a) (w 0x211432186cd0a6a 0xe4c00c800d0016 0x11ec5ff401f801a 0x213c42488590f16)))) (q (q (q (w 0x7c1c9801d0016 0x494518401f801a 0x2394038847b06d6 0x1f3401080090f16) (w 0x191402b86cd0dea 0x213c424884d0c86 0x2c422880710a2 0x4400c800d003a)) (q (w 0x660068393003e 0x10fc32181e50f99 0x7e00588450a86 0x7c0ec89a70ad9) (w 0x6400683930016 0x66006800b0166 0x13dc038847b1995 0xbc004810b0f16))) (q (q (w 0x2c00e8849109e 0xf340878074803f 0x6244228023003e 0x1bd442a8575001a) (w 0x212400c8645145a 0x7e008800b003a 0x172c21d83b10911 0x215c5fe8ad1011a)) (q (w 0x2a4346806f12e6 0x1b34516801f0f5a 0x18842ba86430c8a 0x214440388450046) (w 0x440058019001a 0xa6c54782b8803f 0xb2404a85730532 0xc1c2d7884101ae)))))) (q (q (q (q (q (w 0x16bc0bc8c3f1592 0x7e00c8011003e 0x22644cf80dd0301 0x41c0e88089005a) (w 0x11ec36d4021801a 0x213c01180210f16 0x74424800d0312 0x21a010c01f0016)) (q (w 0xf2403882c108f6 0x2d7c08c84f70f16 0x2124427802f0012 0x10ca004c00b003a) (w 0x15d4030811702ca 0x72c3c5805d0c7a 0x1eb400484dd0a06 0x7c00180050042))) (q (q (w 0x74005884f1092 0x4400c800d0312 0x332001c00d0726 0x15c42686370b72) (w 0x2bc1938851100e 0x211400187cd06e2 0x1600581830032 0x1e2c0028751109d)) (q (w 0x1f341b884890582 0x3400588450306 0x341c980110006 0xa002c3530007) (w 0x5cc001400986fa 0x360b880028017 0xa008c3690005 0x1413640198706)))) (q (q (q (w 0x7e1c58002803b 0xa010c2ed0005 0xd9c0014023871e 0xa61b28002804b) (w 0xde2016c5e50005 0x9cc001402f800a 0xc600282e68007 0x1832002c005008d)) (q (w 0x3bc05e80bf12e6 0xf667988be806b 0x11e4008a8d0fd5 0x12e006800b0e1d) (w 0x25dc4c184ad0759 0xd0c384803f0a92 0x34005820280a3 0x18a400281928017))) (q (q (w 0x3616a8010800b 0x15616c83290629 0x28842ee80291371 0x16ac2e040578aea) (w 0x1a8c28687350c26 0x48c024862b09a6 0xd407485c70b92 0x26e431481930bae)) (q (w 0xdac15e82a50542 0x1b0c1028a8d117a 0x87410d8215065e 0xd0c33181eb1826) (w 0x28b432187650d9a 0x8432589db0c8a 0x244c17184cc80b7 0x209446088b5163e))))) (q (q (q (q (w 0x151c239880e80c3 0x10dc1e4857b0816 0x1842b886c10802 0x1a9447c806700fe) (w 0x197c02a8645129e 0x15ec23640618c96 0xd407a82bf0802 0x198c314874b000a)) (q (w 0x197c02a89db0686 0x144a032c1ed0c96 0x2a3414188b9007a 0x19415185530912) (w 0x1914476806103da 0xaba01ec64b13b6 0x2c7c07a846d099a 0x2a3411b831905c6))) (q (q (w 0x22f4459832f1226 0xf441088b1117e 0x253c015805b00aa 0x84325865f0c8a) (w 0x122400a83a480b7 0x175c21d89b906d6 0x190c3668969086e 0xa9c15080f0802b)) (q (w 0x1ab4018860880c3 0x11b400080ff0c26 0x212401a801b079a 0xaec1518c150c52) (w 0x192c4ed86430d9a 0x99440384fd0f16 0x16a42d2859310ae 0x263442880610b1e)))) (q (q (q (w 0x215432288ed12e6 0x21240338a0a8063 0xf2401883c709ca 0x1e2c00a80610b26) (w 0x25cc42c885709fa 0x16c403885110aa 0x8432288ed131a 0xdac12c800c8063)) (q (w 0x26ec10e8015062a 0x20043ff876f0e8a 0xc43f287fd0fd6 0x8402b864b0cbe) (w 0xf1c15d8c60801b 0x2e1c0c68039019a 0x56010851b0006 0x1e7c5f58ac71111))) (q (q (w 0x203c17f878480af 0x25a42bd85470bae 0xaec02b8c870d82 0x1a9447c807f00da) (w 0x15ec289405b843a 0x154c2b88c8700d2 0x1fc03682a300ae 0x87402d81ed00ca)) (q (w 0x1914476894f0c42 0x1efa02bc64b13b6 0x2b1c4438567063a 0x22c445984fd0f3a) (w 0x263401580571042 0x10ec25d80d280af 0xabc4b48437043e 0x3b202dc645129e))))))))) (q (q (q (q (q (q (q (w 0xa8436084a907a2 0x17c15f82bd00b6 0x1dd403f83c70176 0x25cc42b8039090a) (w 0x188402b880710aa 0x210a02bc64511da 0x5402b87eb0056 0x15d4010800d0c42)) (q (w 0x198c0808004801b 0x16322894f0686 0x5d4090804d0021 0x2bcc2698318802b) (w 0x220c4078055151a 0x1fc325865f18e6 0x121c355404d80e6 0xd407a824104ca))) (q (q (w 0x276c314874b0d4a 0x23b410e858f0c96 0x90c60c40578c8a 0x163c25483f507aa) (w 0x148a02dc21d1422 0x15a032c64511da 0x253c08080050ae2 0x97403140058c8a)) (q (w 0x15e3a586a50482 0x142031c39f0e95 0x49c14884710792 0x19c03f81030922) (w 0x1c203843f00c6 0x3e4325865f0632 0x60c010821d028e 0x101c5058102800f)))) (q (q (q (w 0x19c03f80650792 0xc64193800700c6 0x8410e864b0cbe 0x340a3818301f2) (w 0x6bc0d980e6800f 0x340038051997e 0xcbc11d84a8800f 0x1cec01c89fb0ae2)) (q (w 0xb8c031807f099a 0x87418c831b03de 0x23b40a3818301f2 0x84325865f0c8a) (w 0x1e006800700a2 0x4443fb81df0bf1 0x2004084876f0f4a 0x192c32f8183028e))) (q (q (w 0xc0c680210ffa 0x11b42a340038aea 0x6d43b7831901e6 0x23b43fc87e51402) (w 0xf4c325865f0c8a 0x11c2028c21d0d82 0x15c03389210186 0x1fc41e4805100aa)) (q (w 0x321c2ac86c107ea 0x197c00187ff1376 0x874322864b11da 0x1c3f287f90ffa) (w 0x340d581470306 0x87435040038042 0x365358644800f 0x14600185dd0081))))) (q (q (q (q (w 0x92a031ca8d117d 0x32c40ab860f093a 0x28842ee83171502 0x14445f832f0012) (w 0xc10385750042 0x196077845880a3 0xc5c12c82bb000d 0x8402880091442)) (q (w 0x1aa028c0030aea 0x32c40338acb1662 0x10415d861d0556 0x177418b8a8104b2) (w 0x19144a780091442 0xc2ba802100a2 0x99410a81a280a3 0x34156862904ba))) (q (q (w 0x28a034c645129e 0x1efc0a187df03ba 0x64c07180e909a6 0x20841a186630c52) (w 0xa9403284cc80d7 0x1fc01c806280df 0x22c441082ef00d2 0x50c017820480c7)) (q (w 0x64c03584d3117e 0xaf43ce806f0c52 0x13d458f8af3057e 0x22c43fe88bd00c6) (w 0x198c00182ef1042 0x197c32186cd0686 0xbe01080510c96 0x15c400e8283074d)))) (q (q (q (w 0x1a6c372873d00b6 0x1e403f8479090e 0x7b4310821d00ca 0x76105818d0086) (w 0xc5400e803d107d 0x1d2c12c801105aa 0x23b432186cd000e 0x874325865f0c8a)) (q (w 0x1fc01c40078012 0x84310818d000a 0x6c23640058416 0x244c18c854705c6) (w 0x1ffc421883f0d82 0xafc01e87e50ff2 0xbc10e8007000a 0x197c00182ef0416))) (q (q (w 0x1601080510c96 0x99412e80350611 0x253c00682ad0c52 0x1e32589db0c8a) (w 0xf242e580610d81 0x124423784710816 0x1c0338acb150a 0x1914516898d05de)) (q (w 0x25cc3f5885510a2 0x6c2c9400790ae 0xd402f84810612 0xd0c33186290326) (w 0x192c4ed864511da 0xa8c2a38592801b 0xaf458f800d054a 0x1fac4b98857000e)))))) (q (q (q (q (q (w 0x14403885110aa 0x84028864511da 0x212001c00305de 0xe0018005869a) (w 0xc2ba80251441 0x102c28e8910800f 0xeac23784710096 0x4fc443879d0922)) (q (w 0x462a386c0801b 0x3410e80390079 0x12140c9803f00ce 0x23dc09f8739048e) (w 0x841a18719131a 0x154c12180a6801b 0x276c00b82a3151a 0x9743258769190e))) (q (q (w 0x1ae410e80550022 0x6c2404017931a 0xcbc489831905c6 0x5c1568b1f00ae) (w 0x263435c86a900aa 0x321c1fa801104ca 0x874360864b0ed2 0x1f943fc87ff1376)) (q (w 0x84001800d0ffa 0xf74005400d800e 0x11c423784351872 0x12440188059141a) (w 0x2124123878b0252 0x4fc0c98067090a 0x844c688f70006 0xe00687eb000e)))) (q (q (q (w 0x11cc20d83c90a2d 0x10dc2e3840b0876 0x18b2003c50f0e62 0x1c35182d90652) (w 0x1cc03384790dd2 0xa9c0c7807f00f2 0xaa2003c021042a 0xcac45c846d163e)) (q (w 0x2e18c8055065e 0x1c248828d068d 0x2a34244803f0f42 0x84c15282a7129a) (w 0x1b403c84cd0016 0x1dc4c686b90d52 0x1e0c785730042 0x16d419785391149))) (q (q (w 0x3040a881410c5a 0x8403b818f000e 0x1ce41f740078ae6 0x2e4c688f7069e) (w 0x7b40f781eb12c1 0x1aa4010800b000e 0x2a32003c98d0d72 0x1fc445804d054a)) (q (w 0x27ec1528318801b 0x2c003818f11ae 0x1b3435c8077001a 0xc0108643131a) (w 0xcfc15640078ae6 0xbbc00a8bce8017 0x171c2e480490d46 0x16cc1b583c30bae))))) (q (q (q (q (w 0xc44150859d074a 0xaec09f802b0426 0x3601082bf057a 0x1d2437e84691675) (w 0x15fc1da83b71106 0x11b426980010d46 0x34157805504ca 0x1dc00582bd057e)) (q (w 0x1ae432186cd0ae6 0x143c398864b13b6 0x1aa408080f501de 0x263447b81930042) (w 0xea000c62901f2 0x1e7c05088ad009e 0x27ec46084f50576 0x8445a87c111ae))) (q (q (w 0x2005c6430d9a 0x40401f800b173e 0x1aa407180e901f2 0x8403b898d0c52) (w 0x600180070ae6 0x16cc2528c39131d 0x84c150859d0b92 0x175c01087ff0ae6)) (q (w 0x1292003c2bb0786 0x11b400d84610066 0x1c157831505c6 0x1fe408d87c506ea) (w 0x1bdc4c686b90d52 0x1ffc28787310686 0xeec01082bf0056 0x2e071836b0576)))) (q (q (q (w 0x1fcc37580ad006d 0x95c3a2883f0016 0x15cc03b80470576 0xac42186c30f06) (w 0x401086430d9a 0x1c18c400b8006 0x1cc44c686b90016 0x1d141b5883f0a1e)) (q (w 0x1dc02382bb04ae 0x210c36187830ae6 0x8432186cd0056 0x1fda003c0030002) (w 0x3dc29d87f30df6 0x1c3f8849113ae 0x1e0c12b83bb012e 0x11c361836b0576))) (q (q (w 0xac03b88430e8a 0x1c7c36685730006 0x1e01080010c86 0x2c7c17180450b91) (w 0x15418a85d70026 0xa9415183c30632 0x1d14023836b0576 0x15cc0018077107e)) (q (w 0x263435c87f90fca 0x43ff850f0e62 0x1972000c0070042 0x13dc1e4802714b6) (w 0x2b442740078042 0x1c01f8c0b0142 0x13d43c5862901c6 0x1e0108851100e))))))) (q (q (q (q (q (w 0x284005c6fb109d 0x21241e08885007e 0x1bdc391878b000e 0x21641a1862909ea) (w 0x1fac2b9800300ee 0x442b8851100e 0xc7c00540078042 0x15cc03b849110b2)) (q (w 0x190c38f87eb150a 0x1c56583c1007e 0x601080010006 0x401580531085) (w 0x2e0cf800e800f 0x1dd433d86cd01bd 0x14d4019400d832a 0xf1c1e580ae801f))) (q (q (w 0x1f4c00c81848023 0x21fc366867b1722 0x22e4612401381be 0xca418789db1052) (w 0x192c15e82bf065e 0x4c2e183c70022 0x3e401f800f0b12 0xc010800d01c6)) (q (w 0x92a006c001000e 0x177454081c50c1e 0x245db8bee801f 0x222c6398a79001e) (w 0x84006807f12c6 0x177401580070006 0xa45a0400d8002 0x186423186bd012e)))) (q (q (q (w 0x17431880a50192 0x1dc53b8ae30b5e 0x8401585dd001a 0x146c006c0030002) (w 0x341e08002801f 0x123405081688023 0x229409b85568027 0x26341a786d507c6)) (q (w 0x4401f80f90106 0x84003800d001e 0x20f2003c0030002 0x1e2c42785d30816) (w 0x12fc5c08041045e 0x21242ee8a7700ba 0xc00387eb0002 0x244ab400d9356))) (q (q (w 0x2662d8671052a 0x84424802d03d2 0x3400180010fd6 0x12343a1400f800e) (w 0x3141b589831502 0x461e0803f0c92 0x201c427898307ad 0x22140098015807e)) (q (w 0x2425682bb0022 0x84041802d109a 0x1fac00085c30b12 0xf0401f8451001a) (w 0x260038003001e 0x177453c80990029 0x19c542800b109a 0x3c22883c10012))))) (q (w 0x170c00387eb001a 0xc2c480210002 0x118005003e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h95 h96 h97 h108 h110 h120 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3979,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),(R u98 Z1829 98),(R u57 Z2920 57)⟩,⟨⟨Z323,Z4105,Z323,Z323⟩,(R u18 Z1077 18),Z2039,Z3464⟩,⟨Z539,(R u82 Z1323 82),Z2229,Z3706⟩,⟨Z702,(R u126 Z1535 126),(R u98 (R u82 Z2577 82) 98),Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,Z937,Z1880,Z3071⟩,⟨⟨Z352,Z4127,Z352,Z352⟩,Z1130,Z2059,Z3538⟩,⟨Z560,(R u95 Z1378 95),(R u110 Z2307 110),Z3760⟩,⟨Z761,(R u32 (R Z1627 u31 31) 32),(R (R Z2645 u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4029,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z983 18),(R u98 Z1932 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1190 32),(R (R Z2114 u97 97) u121 121),Z3593⟩,⟨Z619,Z1423,(R u110 Z2370 110),Z3803⟩,⟨Z790,(R u98 Z1739 98),Z2697,Z3935⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1037,(R Z1984 u55 55),Z3335⟩,⟨(R Z510 u66 66),(R u57 Z1248 57),Z2179,Z3641⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),Z2453,Z3849⟩,⟨Z818,Z1781,(R u120 Z2783 120),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z909 82),(R Z1850 u108 108),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z331,Z4109,Z331,Z331⟩,(R u18 Z1088 18),(R u120 Z2043 120),Z3489⟩,⟨Z544,(R u82 Z1334 82),Z2235,Z3722⟩,⟨Z718,(R Z1547 u96 96),Z2594,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,Z950,Z1892,(R Z3093 u59 59)⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,(R (R Z1151 u31 31) u55 55),(R u57 Z2070 57),Z3543⟩,⟨Z568,(R u32 Z1395 32),(R u110 Z2356 110),Z3765⟩,⟨(R Z772 u111 111),(R u32 (R Z1631 u31 31) 32),Z2656,Z3921⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1000 82),(R u110 (R u98 Z1942 98) 110),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u65 Z441 65),(R u120 Z1212 120),(R u34 Z2119 34),Z3602⟩,⟨Z624,Z1430,(R u110 Z2377 110),Z3810⟩,⟨(R u32 Z794 32),Z1746,(R (R Z2724 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨Z302,Z4059,Z302,Z302⟩,Z1044,Z1997,Z3385⟩,⟨Z518,Z1267,(R Z2195 u59 59),Z3665⟩,⟨Z652,(R Z1498 u125 125),Z2460,Z3861⟩,⟨Z830,Z1792,(R u126 (R u120 Z2794 120) 126),Z3963⟩⟩⟩,⟨⟨⟨⟨Z88,Z3994,Z88,Z88⟩,(R u82 (R Z916 u66 66) 82),Z1860,(R u57 Z2968 57)⟩,⟨⟨Z336,Z4116,Z336,Z336⟩,(R u82 Z1107 82),(R u120 Z2047 120),Z3496⟩,⟨Z548,Z1349,Z2242,Z3733⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1597 95) 127),(R (R Z2619 u55 55) u59 59),Z3906⟩⟩,⟨⟨⟨Z176,Z4020,Z176,Z176⟩,Z964,(R Z1900 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,(R u95 Z1157 95),(R u57 Z2080 57),Z3574⟩,⟨Z594,Z1403,(R u126 (R u110 Z2361 110) 126),Z3789⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),(R u120 Z2679 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4042,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1010 82),Z1958,Z3319⟩,⟨Z455,(R u120 Z1227 120),(R u110 (R u98 Z2148 98) 110),Z3617⟩,⟨Z631,(R Z1442 u96 96),(R u63 Z2392 63),Z3823⟩,⟨Z804,Z1765,(R Z2749 u119 119),Z3947⟩⟩,⟨⟨⟨Z310,Z4081,Z310,Z310⟩,Z1057,(R (R Z2009 u111 111) u119 119),Z3428⟩,⟨Z525,(R u18 Z1290 18),(R (R Z2218 u108 108) u111 111),Z3682⟩,⟨Z663,(R u32 Z1503 32),(R u57 Z2499 57),Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R u120 Z2901 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,Z1872,(R u126 Z3003 126)⟩,⟨⟨Z345,Z4122,Z345,Z345⟩,(R u82 Z1115 82),(R u120 Z2054 120),Z3517⟩,⟨Z556,(R (R Z1366 u31 31) u59 59),(R (R Z2297 u46 46) u61 61),Z3739⟩,⟨(R u95 Z753 95),(R u32 Z1617 32),Z2630,Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4025,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z971 18),(R u34 Z1906 34),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4149,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1178 u119 119),Z2094,Z3579⟩,⟨(R Z615 u108 108),(R u32 Z1411 32),(R u126 (R u110 Z2365 110) 126),Z3797⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),(R u120 Z2690 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,Z1971,Z3327⟩,⟨Z489,(R u57 Z1239 57),(R u110 (R u98 Z2161 98) 110),Z3632⟩,⟨Z637,Z1455,(R u63 Z2399 63),Z3837⟩,⟨Z810,Z1777,Z2763,Z3952⟩⟩,⟨⟨⟨Z317,Z4093,Z317,Z317⟩,Z1071,Z2016,Z3458⟩,⟨Z531,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨Z670,(R Z1525 u62 62),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R u120 (R Z2908 u119 119) 120),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3981,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),(R u98 Z1837 98),(R u57 Z2921 57)⟩,⟨⟨Z328,Z4106,Z328,Z328⟩,(R u18 Z1081 18),(R u120 Z2040 120),Z3465⟩,⟨Z541,(R u82 Z1325 82),Z2230,Z3716⟩,⟨(R u110 Z704 110),(R u126 Z1536 126),(R u98 (R u82 Z2583 82) 98),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z938,Z1881,Z3085⟩,⟨⟨Z380,Z4128,Z380,Z380⟩,Z1132,Z2064,Z3539⟩,⟨Z562,(R u95 Z1384 95),(R u110 Z2309 110),Z3762⟩,⟨(R u95 Z762 95),(R u32 (R Z1628 u31 31) 32),(R (R Z2646 u119 119) u123 123),Z3918⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z985 18),(R u110 (R u98 Z1936 98) 110),(R u63 Z3235 63)⟩,⟨(R u1 Z426 1),(R u32 Z1196 32),(R (R Z2115 u97 97) u121 121),Z3594⟩,⟨Z620,Z1424,(R u126 (R u110 Z2371 110) 126),Z3805⟩,⟨(R u32 Z791 32),(R u98 Z1740 98),Z2700,Z3938⟩⟩,⟨⟨⟨Z288,Z4056,Z288,Z288⟩,Z1038,Z1985,Z3337⟩,⟨Z512,(R u57 Z1251 57),Z2185,Z3642⟩,⟨Z646,(R (R Z1473 u31 31) u61 61),(R Z2456 u46 46),Z3854⟩,⟨Z821,Z1789,(R u126 Z2787 126),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3985,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),Z1852,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z332,Z4112,Z332,Z332⟩,(R u18 Z1089 18),Z2044,Z3491⟩,⟨Z545,Z1341,Z2236,Z3725⟩,⟨Z724,(R u127 (R u95 Z1592 95) 127),Z2598,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z952,Z1893,(R Z3094 u59 59)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2074 57),Z3546⟩,⟨Z575,(R u32 Z1399 32),(R u110 Z2357 110),Z3773⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R Z2670 u56 56),Z3922⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z443 65),(R u120 Z1215 120),(R u34 Z2125 34),Z3613⟩,⟨Z626,Z1436,(R u63 Z2385 63),Z3813⟩,⟨Z795,Z1752,(R (R Z2726 u55 55) u61 61),Z3943⟩⟩,⟨⟨⟨Z305,Z4060,Z305,Z305⟩,Z1046,(R (R Z2005 u111 111) u119 119),Z3417⟩,⟨Z519,(R Z1285 u121 121),(R Z2196 u59 59),Z3668⟩,⟨Z657,Z1500,(R u110 Z2476 110),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),(R u120 Z2795 120),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,Z1866,(R u57 Z2969 57)⟩,⟨⟨Z341,Z4117,Z341,Z341⟩,(R u82 Z1109 82),(R u120 Z2051 120),Z3498⟩,⟨Z551,(R Z1362 u31 31),Z2247,Z3735⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1598 95) 127),(R (R Z2620 u55 55) u59 59),Z3907⟩⟩,⟨⟨⟨Z184,Z4022,Z184,Z184⟩,Z966,(R Z1901 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,Z1158,(R u57 Z2083 57),Z3575⟩,⟨Z612,Z1404,(R u110 Z2362 110),Z3791⟩,⟨(R u32 Z783 32),(R u34 Z1719 34),(R u120 Z2680 120),Z3928⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4043,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1011 82),Z1959,Z3321⟩,⟨Z459,(R Z1229 u96 96),(R u98 Z2151 98),Z3618⟩,⟨Z632,Z1447,(R u63 Z2394 63),Z3830⟩,⟨Z805,Z1766,(R (R Z2750 u119 119) u125 125),Z3949⟩⟩,⟨⟨⟨Z314,Z4083,Z314,Z314⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z3445⟩,⟨Z528,(R u18 Z1293 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3683⟩,⟨Z664,Z1506,Z2511,Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),(R u120 Z2904 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z934,Z1874,(R u126 Z3004 126)⟩,⟨⟨Z346,Z4124,Z346,Z346⟩,(R u82 Z1120 82),Z2055,Z3521⟩,⟨Z557,(R (R Z1367 u31 31) u59 59),(R (R Z2299 u46 46) u61 61),Z3741⟩,⟨Z755,(R u32 Z1618 32),(R (R Z2641 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z972 18),(R u34 Z1911 34),(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2097,Z3582⟩,⟨(R Z616 u108 108),(R u32 Z1412 32),(R u126 (R u110 Z2367 110) 126),Z3799⟩,⟨(R u32 Z787 32),(R u98 Z1735 98),(R u120 Z2691 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4051,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1025,(R Z1979 u55 55),Z3328⟩,⟨Z497,(R u57 Z1242 57),(R u98 Z2163 98),Z3633⟩,⟨Z638,Z1464,(R u63 Z2401 63),Z3840⟩,⟨Z812,Z1778,(R (R Z2779 u56 56) u62 62),Z3953⟩⟩,⟨⟨⟨Z318,Z4099,Z318,Z318⟩,Z1072,Z2020,Z3460⟩,⟨Z532,(R u18 Z1303 18),Z2224,Z3690⟩,⟨Z671,Z1532,(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),(R u98 Z1838 98),(R u57 Z2922 57)⟩,⟨⟨Z329,Z4107,Z329,Z329⟩,(R u18 Z1083 18),Z2041,Z3467⟩,⟨Z542,(R u82 Z1328 82),Z2231,Z3718⟩,⟨(R u110 Z715 110),(R u126 Z1545 126),(R u98 (R u82 Z2586 82) 98),Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,Z940,Z1882,Z3087⟩,⟨⟨Z382,Z4131,Z382,Z382⟩,Z1135,Z2065,Z3540⟩,⟨Z564,(R Z1391 u123 123),Z2320,Z3763⟩,⟨(R u95 Z764 95),(R u32 (R Z1629 u31 31) 32),Z2647,Z3919⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z434 65),(R u32 Z1199 32),(R (R Z2116 u97 97) u121 121),Z3595⟩,⟨Z621,Z1428,(R u126 (R u110 Z2374 110) 126),Z3806⟩,⟨Z792,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4057,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1039,Z1988,Z3339⟩,⟨Z513,(R u57 Z1254 57),(R Z2191 u59 59),Z3651⟩,⟨Z648,(R u95 Z1475 95),(R Z2458 u46 46),Z3858⟩,⟨(R Z824 u96 96),Z1790,(R u126 Z2788 126),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z912 82),Z1854,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,(R u18 Z1094 18),(R u120 Z2045 120),Z3493⟩,⟨Z546,Z1343,Z2240,Z3726⟩,⟨Z726,(R u127 (R u95 Z1594 95) 127),(R (R Z2615 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,Z962,Z1894,(R Z3096 u59 59)⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2076 57),Z3559⟩,⟨Z581,(R u32 Z1400 32),(R u126 (R u110 Z2358 110) 126),Z3774⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R Z2673 u56 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1008 82),(R u110 (R u98 Z1948 98) 110),Z3317⟩,⟨(R u65 Z447 65),(R u120 Z1218 120),(R u34 Z2131 34),Z3614⟩,⟨Z628,Z1440,(R u63 Z2388 63),Z3816⟩,⟨(R u32 Z796 32),Z1763,(R (R Z2747 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨Z308,Z4063,Z308,Z308⟩,Z1048,(R Z2006 u111 111),Z3422⟩,⟨Z522,(R Z1286 u121 121),Z2211,Z3670⟩,⟨Z659,(R u32 Z1501 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),(R u120 Z2897 120),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,Z1867,Z2981⟩,⟨⟨Z342,Z4118,Z342,Z342⟩,(R u82 Z1113 82),Z2052,Z3500⟩,⟨Z554,(R (R Z1363 u31 31) u59 59),Z2276,Z3737⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1599 95) 127),Z2623,Z3908⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,Z967,(R Z1903 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u95 Z1160 95),Z2086,Z3577⟩,⟨(R Z613 u108 108),(R u32 Z1406 32),(R u126 (R u110 Z2363 110) 126),Z3793⟩,⟨Z784,(R u34 Z1724 34),Z2681,Z3929⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1012 82),Z1962,Z3323⟩,⟨(R Z483 u2 2),Z1235,(R u98 Z2152 98),Z3619⟩,⟨Z633,Z1452,(R u63 Z2396 63),Z3833⟩,⟨Z807,Z1768,(R (R Z2752 u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨Z315,Z4085,Z315,Z315⟩,Z1065,Z2011,Z3447⟩,⟨Z529,(R u18 Z1297 18),(R (R Z2220 u108 108) u123 123),Z3684⟩,⟨Z666,(R u32 Z1512 32),(R (R Z2538 u97 97) u121 121),Z3882⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z935,Z1875,(R u126 Z3010 126)⟩,⟨⟨Z347,Z4125,Z347,Z347⟩,(R u82 Z1121 82),(R u120 Z2056 120),Z3524⟩,⟨Z558,(R u95 Z1372 95),(R (R Z2300 u46 46) u61 61),Z3756⟩,⟨(R u95 Z756 95),(R u32 Z1620 32),(R (R Z2642 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨Z194,Z4027,Z194,Z194⟩,(R u18 Z974 18),(R u34 Z1917 34),(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1184 32),Z2103,Z3589⟩,⟨(R Z617 u108 108),(R u32 Z1413 32),(R u110 Z2368 110),Z3800⟩,⟨Z788,(R u98 Z1736 98),(R u120 Z2692 120),Z3933⟩⟩,⟨⟨⟨Z244,Z4053,Z244,Z244⟩,Z1027,(R Z1982 u55 55),Z3331⟩,⟨Z498,(R u57 Z1245 57),Z2170,Z3635⟩,⟨Z639,(R (R Z1469 u31 31) u61 61),(R u63 Z2402 63),Z3841⟩,⟨Z814,Z1779,(R u126 (R u120 Z2781 120) 126),Z3954⟩⟩,⟨⟨⟨Z319,Z4103,Z319,Z319⟩,Z1074,Z2026,Z3462⟩,⟨Z534,(R u18 Z1306 18),Z2226,Z3703⟩,⟨(R Z694 u46 46),(R u126 Z1533 126),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R u98 Z1841 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,(R u18 Z1087 18),Z2042,Z3488⟩,⟨Z543,(R u82 Z1329 82),Z2233,Z3719⟩,⟨(R u110 Z717 110),(R u126 Z1546 126),(R u98 (R u82 Z2587 82) 98),Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z941,Z1886,(R Z3092 u59 59)⟩,⟨⟨Z386,Z4133,Z386,Z386⟩,Z1141,(R u57 Z2067 57),Z3542⟩,⟨Z565,Z1394,(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨(R u95 Z767 95),(R u32 (R Z1630 u31 31) 32),Z2655,Z3920⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z998 82),(R u98 Z1938 98),(R u63 Z3270 63)⟩,⟨(R u65 Z437 65),(R Z1205 u56 56),Z2117,Z3596⟩,⟨Z622,Z1429,(R u126 (R u110 Z2375 110) 126),Z3809⟩,⟨(R u32 Z793 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,Z1043,Z1991,Z3341⟩,⟨Z517,Z1256,(R Z2193 u59 59),Z3661⟩,⟨Z650,(R u95 Z1487 95),(R Z2459 u46 46),Z3860⟩,⟨(R Z827 u96 96),Z1791,(R u126 (R u120 Z2793 120) 126),Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3993,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z914 82),Z1855,Z2965⟩,⟨⟨Z335,Z4115,Z335,Z335⟩,(R u82 Z1103 82),Z2046,Z3495⟩,⟨Z547,Z1344,Z2241,Z3730⟩,⟨Z735,(R u127 (R u95 Z1595 95) 127),(R (R Z2616 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,Z963,Z1898,Z3112⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R (R Z1155 u31 31) u55 55),Z2077,Z3572⟩,⟨Z584,(R u32 Z1401 32),(R u110 Z2359 110),Z3787⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1668 1) 34),(R u120 Z2678 120),Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4041,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1009 82),(R u98 Z1950 98),Z3318⟩,⟨(R u65 Z450 65),(R u120 Z1224 120),(R u34 Z2132 34),Z3616⟩,⟨Z630,(R Z1441 u96 96),(R u63 Z2390 63),Z3817⟩,⟨(R u32 Z797 32),Z1764,(R (R Z2748 u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨Z309,Z4079,Z309,Z309⟩,Z1053,(R (R Z2008 u111 111) u119 119),Z3424⟩,⟨Z524,Z1288,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3680⟩,⟨Z660,(R u32 Z1502 32),Z2488,Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),(R u120 Z2898 120),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,Z924,Z1868,(R Z2991 u62 62)⟩,⟨⟨Z344,Z4119,Z344,Z344⟩,(R u82 Z1114 82),(R u120 Z2053 120),Z3505⟩,⟨Z555,(R (R Z1364 u31 31) u59 59),Z2294,Z3738⟩,⟨(R Z750 u31 31),(R (R u95 Z1600 95) u96 96),Z2624,Z3909⟩⟩,⟨⟨⟨Z186,Z4024,Z186,Z186⟩,Z970,Z1905,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,Z1161,Z2091,Z3578⟩,⟨(R Z614 u108 108),(R u32 Z1407 32),(R u110 Z2364 110),Z3794⟩,⟨(R u32 Z785 32),(R u34 Z1726 34),Z2682,Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1021,Z1965,Z3325⟩,⟨Z486,Z1236,(R u110 (R u98 Z2160 98) 110),Z3620⟩,⟨Z634,Z1453,(R u63 Z2398 63),Z3835⟩,⟨Z808,Z1769,Z2753,Z3951⟩⟩,⟨⟨⟨Z316,Z4091,Z316,Z316⟩,Z1070,Z2013,Z3456⟩,⟨Z530,(R u18 Z1299 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3686⟩,⟨Z669,(R u32 Z1514 32),(R (R Z2539 u97 97) u121 121),Z3883⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1877,(R Z3015 u121 121)⟩,⟨⟨Z349,Z4126,Z349,Z349⟩,Z1129,(R u120 Z2057 120),Z3536⟩,⟨Z559,(R u95 Z1373 95),(R Z2302 u61 61),Z3758⟩,⟨(R u95 Z758 95),(R u32 Z1623 32),(R Z2643 u119 119),Z3913⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z981 18),(R u34 Z1918 34),(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1187 32),(R (R Z2111 u97 97) u121 121),Z3591⟩,⟨Z618,Z1418,(R u126 (R u110 Z2369 110) 126),Z3801⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),Z2693,Z3934⟩⟩,⟨⟨⟨Z275,Z4054,Z275,Z275⟩,Z1032,(R Z1983 u55 55),Z3333⟩,⟨(R Z509 u66 66),Z1247,Z2174,Z3639⟩,⟨Z640,(R (R Z1470 u31 31) u61 61),Z2435,Z3847⟩,⟨Z816,Z1780,(R u120 Z2782 120),Z3955⟩⟩,⟨⟨⟨Z320,Z4104,Z320,Z320⟩,Z1076,(R Z2034 u56 56),Z3463⟩,⟨Z536,(R u82 Z1316 82),Z2228,Z3704⟩,⟨(R Z695 u46 46),Z1534,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R (R u120 Z2911 120) u128 128),Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
