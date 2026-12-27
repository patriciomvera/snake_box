import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2067758 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1908905) (lf 15906611405) (lf 3326235)) (node (lf 43432789794827) (lf 62126769446929) (lf 136903762026649) (lf 85772107743256)) (node (lf 83573018345606) (lf 12282306713) (lf 66528037642281) (lf 786467)) (node (lf 53328528777233) (lf 1581121) (lf 132506722107568) (lf 786499))) (node (node (lf 2617434119) (lf 129204361715851) (lf 62128917192777) (lf 3227973)) (node (lf 2951695242168969052168) (lf 132504104607889) (lf 12839366271999003951132) (lf 136349643374616)) (node (lf 32437539397643) (lf 33539064487963) (lf 59380809351242) (lf 11677581358)) (node (lf 811043) (lf 11953940565911115726914) (lf 68727597867061) (lf 786518))) (node (node (lf 92919001391241) (lf 12685025453) (lf 6241820755) (lf 3342691)) (node (lf 1812127763) (lf 819754100241744018) (lf 1859683) (lf 131951865233436)) (node (lf 51131384569883) (lf 35738222026797) (lf 68726792478765) (lf 12214640694)) (node (lf 1368103) (lf 5973286983) (lf 16712114393) (lf 15705350250))) (node (node (lf 7453250302387237781643) (lf 96768768688294) (lf 48384350765078) (lf 9663963152)) (node (lf 1237015) (lf 30239992635415) (lf 57181517660230) (lf 15704342558)) (node (lf 17594266599438) (lf 139101174472891) (lf 9298226494919463764140) (lf 131953878499386)) (node (lf 100617059360903) (lf 12175328511995280900106) (lf 1139544861982818492) (lf 138555109113976)))) (node (node (node (lf 1204363) (lf 32438747488267) (lf 43985767317574) (lf 3326245)) (node (lf 43433863536647) (lf 106114751783081) (lf 136354006204568) (lf 95667712540696)) (node (lf 10268893333) (lf 16711688373) (lf 136905372803303) (lf 15436374118)) (node (lf 53330676293657) (lf 35738154827808) (lf 7852417075) (lf 16107044931))) (node (node (lf 11208302727) (lf 1417261) (lf 132505178546321) (lf 3244363)) (node (lf 97317584773263) (lf 1466419) (lf 16980353229) (lf 10940022812)) (node (lf 10404224882845061103626) (lf 32989308600346) (lf 130307900334283) (lf 15369355310)) (node (lf 1859747) (lf 1745101) (lf 136905641074869) (lf 15704342614))) (node (node (lf 1812062219) (lf 8707709976289488486540) (lf 16443416787) (lf 3244397)) (node (lf 5570453523) (lf 4094074901) (lf 128658163130530) (lf 1335326)) (node (lf 6936696433977169445004) (lf 68723570860085) (lf 110016824868412175078228012) (lf 131953610063926)) (node (lf 30239724199943) (lf 14027399367) (lf 68727262249052) (lf 16644874360))) (node (node (lf 112711552835723) (lf 1450033) (lf 53332287348821) (lf 102264245534736)) (node (lf 47830836387863) (lf 30239925518358) (lf 128108608643239) (lf 11677319203)) (node (lf 18144022470673) (lf 139100906021037) (lf 62129722499121) (lf 12885540928)) (node (lf 6715398561535624495238) (lf 1679437) (lf 3227907) (lf 6715398561535624495238)))) (node (node (node (lf 1105927) (lf 90068884478223274941366282) (lf 1712209) (lf 3326247)) (node (lf 96216999387271) (lf 132504104607919) (lf 1663131) (lf 10201186328)) (node (lf 14563877013) (lf 16711688345) (lf 136904835915945) (lf 16643981347)) (node (lf 106113677893777) (lf 106115557105825) (lf 6577340466) (lf 786510))) (node (node (lf 13355835527) (lf 7315234859) (lf 131955422724240) (lf 3227987)) (node (lf 114910844690577) (lf 32439284424723) (lf 139103053652125) (lf 105563585773596)) (node (lf 10537361547) (lf 102816351084699) (lf 129758144512202) (lf 136351119769646)) (node (lf 1482915) (lf 1630279) (lf 1135041811574325428) (lf 827488))) (node (node (lf 5033517067) (lf 26941189316623) (lf 16443482325) (lf 3309941)) (node (lf 10403111059) (lf 12148170901) (lf 893029) (lf 12885426206)) (node (lf 8117414155484147122316) (lf 68723839311925) (lf 132507057873069) (lf 12482797626)) (node (lf 88858040197222780681601030) (lf 15638077641) (lf 139104664527069) (lf 131956831289446))) (node (node (lf 1171471) (lf 35737416622097) (lf 53332287348761) (lf 9664380944)) (node (lf 47832446984211) (lf 100617327796375) (lf 127558852591782) (lf 12482723875)) (node (lf 35736342749209) (lf 106115557073053) (lf 62129655382064) (lf 15369502784)) (node (lf 7046766631) (lf 7315529805) (lf 3211529) (lf 7046766631)))) (node (node (node (lf 4764803079) (lf 102815948431499) (lf 62128917192783) (lf 3326251)) (node (lf 95667109314694) (lf 132503030833297) (lf 53332555767837) (lf 15369175064)) (node (lf 17044376608787) (lf 1116992775226982552) (lf 9150666052578913616040) (lf 100067235512366)) (node (lf 105563922071696) (lf 614467) (lf 8121131061) (lf 15704342606))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 12470386349580669698066) (lf 3342685)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 53332488683600) (lf 10469769244)) (node (lf 1286173) (lf 103366643761306) (lf 1941613) (lf 12214362166)) (node (lf 1482925) (lf 47834057990151) (lf 8121122904) (lf 16107044960))) (node (node (lf 13624270987) (lf 26391433494542) (lf 48934106587159) (lf 3219847)) (node (lf 14161436819) (lf 2007221) (lf 1941733) (lf 786462)) (node (lf 18144022421519) (lf 95509714816837451367415836) (lf 139104396091565) (lf 12483076154)) (node (lf 96218610196615) (lf 1663051) (lf 139104597410012) (lf 136355146301546))) (node (node (lf 25840603766799) (lf 62126769446957) (lf 53332287332377) (lf 126453501706256)) (node (lf 47832446984199) (lf 16711606453) (lf 62129454243913) (lf 639011)) (node (lf 53330676293663) (lf 139100905906333) (lf 132506789224625) (lf 136352327729216)) (node (lf 1384615) (lf 14832738507) (lf 3293463) (lf 1384615))))) (node (node (node (node (lf 1138823) (lf 1400875) (lf 44535523139655) (lf 3178789)) (node (lf 43433863536651) (lf 106114751783085) (lf 136903761928345) (lf 10200793112)) (node (lf 1253401) (lf 16711606441) (lf 108807456308923179341512744) (lf 1335392)) (node (lf 53330676293661) (lf 35738221944865) (lf 1085497268139327664) (lf 1876035))) (node (node (lf 4764917767) (lf 6862972516324592599178) (lf 53331750363153) (lf 3293509)) (node (lf 79724190736521) (lf 7084346957107568115856) (lf 12839492372788570325020) (lf 138548666662936)) (node (lf 32437673615379) (lf 33539064422427) (lf 59380809351210) (lf 11677646894)) (node (lf 1368227) (lf 1679561) (lf 112434676557187076642734132) (lf 827478))) (node (node (lf 110511187435657) (lf 15906250925) (lf 7852433491) (lf 3178857)) (node (lf 5570224147) (lf 837768498751226002) (lf 7181492323) (lf 136349911810076)) (node (lf 51131384569869) (lf 35738222026781) (lf 68727060930637) (lf 15369420854)) (node (lf 30239724216359) (lf 7047094345) (lf 136905574121688) (lf 16107044965))) (node (node (lf 86321394720907) (lf 96768768688270) (lf 48384350666774) (lf 10939924496)) (node (lf 17044108140563) (lf 3691397158) (lf 57181517660198) (lf 16107044894)) (node (lf 17044175241230) (lf 103916399665309) (lf 9298240007367613317292) (lf 136351925076026)) (node (lf 127005875364007) (lf 15772262603) (lf 3162371) (lf 127005875364007)))) (node (node (node (lf 1335435) (lf 58827831894059) (lf 43985767317518) (lf 3162407)) (node (lf 43433863667727) (lf 97318524493969) (lf 136354006106264) (lf 100065759117336)) (node (lf 10805780631) (lf 16711590041) (lf 132506789404873) (lf 15704809578)) (node (lf 53330676293649) (lf 4362469408) (lf 7785431122) (lf 16643981379))) (node (node (lf 13355786375) (lf 3288703019) (lf 131955422757064) (lf 3260747)) (node (lf 114909770817679) (lf 32439284441139) (lf 14832738461) (lf 95667980976156)) (node (lf 102814874558611) (lf 32438948806682) (lf 130307900334251) (lf 126455514972206)) (node (lf 10773348927599370633250) (lf 1876173) (lf 139104664330421) (lf 16107044950))) (node (node (lf 5033287691) (lf 1433647) (lf 14295916693) (lf 3309933)) (node (lf 10134659219) (lf 7852236853) (lf 1876069) (lf 11677319198)) (node (lf 8117288054694580748428) (lf 68723570860077) (lf 110016824881924623227781164) (lf 136351656640566)) (node (lf 56628540203047) (lf 14564270279) (lf 68727262249020) (lf 16912449637))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 66526426882133) (lf 105562780467216)) (node (lf 47832447000599) (lf 12282388647) (lf 127558852821190) (lf 11678277678)) (node (lf 35736342749213) (lf 139100906021021) (lf 62129454063665) (lf 12885606464)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 3293443) (lf 8486322021408760414342)))) (node (node (node (lf 1006706695) (lf 102816082665643) (lf 53331750412365) (lf 3244331)) (node (lf 79174434898054) (lf 132503030849681) (lf 120960373571738) (lf 10201251864)) (node (lf 14563942553) (lf 16711491737) (lf 136905372803273) (lf 16644333688)) (node (lf 106113677861009) (lf 12953460897) (lf 2007157) (lf 827470))) (node (node (lf 11208417415) (lf 4094042157) (lf 1728595) (lf 3293523)) (node (lf 6493974569610265067656) (lf 3959873587) (lf 53332555800657) (lf 10469531676)) (node (lf 12550643867) (lf 846779546229620890) (lf 129758144512170) (lf 138550143057966)) (node (lf 1417385) (lf 47834058006599) (lf 2039929) (lf 1876064))) (node (node (lf 11476770955) (lf 25841409253391) (lf 16443416725) (lf 3342709)) (node (lf 12013723795) (lf 16443154611) (lf 958565) (lf 548894)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 139104127639757) (lf 12482887738)) (node (lf 88859811084653856798556166) (lf 14027399305) (lf 139104664527037) (lf 136354877866086))) (node (node (lf 17043571204107) (lf 62126769446959) (lf 66526426882121) (lf 9664462864)) (node (lf 30238650327047) (lf 100617260679318) (lf 127008761233574) (lf 12483584058)) (node (lf 53328528793625) (lf 139101174472877) (lf 62129386946608) (lf 126456722931776)) (node (lf 3288670217) (lf 7315628109) (lf 3293449) (lf 3288670217)))) (node (node (node (lf 1543626759) (lf 129205167038635) (lf 53331750412305) (lf 3277117)) (node (lf 1187857) (lf 106114751733905) (lf 68725987057741) (lf 126454038577176)) (node (lf 17044376608779) (lf 1116998272785121432) (lf 1925227) (lf 102266258800686)) (node (lf 319523) (lf 680003) (lf 8389566549) (lf 16107044942))) (node (node (lf 22541129293831) (lf 12684992683) (lf 14295916691) (lf 3318163)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 53332488683552) (lf 10469810204)) (node (lf 33537319477275) (lf 102816283967642) (lf 68727060930667) (lf 12214452278)) (node (lf 1876141) (lf 56630687883271) (lf 8121024600) (lf 16643981408))) (node (node (lf 11476885643) (lf 25841342136334) (lf 48934106488855) (lf 83572547584016)) (node (lf 86321931657363) (lf 12685058197) (lf 2007269) (lf 827422)) (node (lf 17044242358287) (lf 106115557187765) (lf 132507057627309) (lf 15369453626)) (node (lf 127005338443943) (lf 58829174317131) (lf 139104597409980) (lf 138554169589866))) (node (node (lf 43432789811215) (lf 35737416572945) (lf 66526963769417) (lf 131951059927056)) (node (lf 84023517438318590189256710) (lf 12953510057) (lf 62129454243881) (lf 1335374)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 132506990739664) (lf 138551351017536)) (node (lf 15637749927) (lf 15906480331) (lf 3244315) (lf 15637749927))))) (node (node (node (node (lf 1204359) (lf 32438747504683) (lf 44535523139599) (lf 3260709)) (node (lf 25840603750407) (lf 97318524526737) (lf 136354006204616) (lf 10200834072)) (node (lf 396334361072549908) (lf 16711606425) (lf 108807751456828358694338600) (lf 1876003)) (node (lf 35736342700049) (lf 4362567728) (lf 7852548179) (lf 15435874371))) (node (node (lf 4765048839) (lf 8633859947400709554314) (lf 62128917192721) (lf 3342661)) (node (lf 97316511015053) (lf 8855234388183685070992) (lf 16980353237) (lf 10469228572)) (node (lf 32437673615371) (lf 32989308665898) (lf 59380809154602) (lf 11677728814)) (node (lf 1400995) (lf 1745097) (lf 139104933028053) (lf 1876054))) (node (node (lf 900812294652502150) (lf 12684992653) (lf 6241853525) (lf 3228009)) (node (lf 3422773267) (lf 1482805) (lf 106993846205060452603936802) (lf 138548935098396)) (node (lf 121506840682651) (lf 68723839311931) (lf 68727060930605) (lf 126456051843126)) (node (lf 56628003282983) (lf 7047159881) (lf 2072701) (lf 16108003440))) (node (node (lf 95117487743115) (lf 96768768655502) (lf 47834259308566) (lf 95667175669776)) (node (lf 17044108140551) (lf 3691397142) (lf 57181517430822) (lf 16643981342)) (node (lf 1318945) (lf 139100906021045) (lf 1974385) (lf 138550948364346)) (node (lf 127005338427527) (lf 15772246155) (lf 3187075) (lf 127005338427527)))) (node (node (node (lf 1335443) (lf 58827026554891) (lf 43985767284750) (lf 3211559)) (node (lf 81605370723237347941498886) (lf 132503030849705) (lf 1810635) (lf 102264782405656)) (node (lf 10805780629) (lf 12953395353) (lf 132506789404841) (lf 16107044899)) (node (lf 88521223381137) (lf 12953559217) (lf 7785431090) (lf 16912449603))) (node (node (lf 10134610055) (lf 4094009387) (lf 114912656949392) (lf 3342667)) (node (lf 114910844559503) (lf 3691421747) (lf 16980353181) (lf 100066027552796)) (node (lf 10537361555) (lf 103916399648939) (lf 130307900137643) (lf 128654538260526)) (node (lf 1384611) (lf 1876181) (lf 1135043461982748852) (lf 16643981398))) (node (node (lf 2885902347) (lf 26941189349415) (lf 14832836821) (lf 3342701)) (node (lf 10403094675) (lf 1482931) (lf 827491) (lf 12214255646)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 139104396091627) (lf 138550679928886)) (node (lf 56628003266567) (lf 15638012103) (lf 68727262117948) (lf 16913309820))) (node (node (lf 112710479126669) (lf 35737416622121) (lf 53332287348809) (lf 9664225296)) (node (lf 30238650327059) (lf 12282388631) (lf 127558852821158) (lf 12214255651)) (node (lf 53328528793629) (lf 106115557138589) (lf 62129655578704) (lf 12885688384)) (node (lf 1384489) (lf 7315497035) (lf 3326211) (lf 1384489)))) (node (node (node (lf 1543577607) (lf 96218878664843) (lf 62127843434573) (lf 3260715)) (node (lf 95667176464522) (lf 106114751766673) (lf 1810525) (lf 10201333784)) (node (lf 7969714099905612644488) (lf 864791196094234776) (lf 136905372803241) (lf 16912449571)) (node (lf 88521156264080) (lf 106115489988768) (lf 8389599349) (lf 1876046))) (node (node (lf 13355901063) (lf 7315267629) (lf 5839167571) (lf 3342675)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 53332555800609) (lf 10469621788)) (node (lf 12550627475) (lf 103366643826858) (lf 129758144315562) (lf 102266795671606)) (node (lf 1482921) (lf 56630151028807) (lf 66528238960728) (lf 15435874400))) (node (node (lf 10403045515) (lf 26391433527334) (lf 9003002018649834406036) (lf 3252619)) (node (lf 14161207443) (lf 1548469) (lf 1876195) (lf 639006)) (node (lf 18144022454295) (lf 68723839311901) (lf 139104127639725) (lf 12482953274)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 139104664395965) (lf 138553901154406))) (node (node (lf 43431850270731) (lf 62125695688721) (lf 66526426882073) (lf 9664503824)) (node (lf 47830836371463) (lf 12953510069) (lf 1908841) (lf 12885426211)) (node (lf 35736342749201) (lf 139101174472861) (lf 132507057856721) (lf 128655746220096)) (node (lf 7046832169) (lf 6241755149) (lf 3326217) (lf 7046832169)))) (node (node (node (lf 2617368583) (lf 102816082649227) (lf 62127843434513) (lf 3350935)) (node (lf 2951623176328392572936) (lf 132504104607913) (lf 53332555702301) (lf 128653061865496)) (node (lf 32437673631771) (lf 1531963) (lf 59930564976683) (lf 105564793733166)) (node (lf 352291) (lf 811075) (lf 8389566517) (lf 16643981390))) (node (node (lf 9740205152083657170950) (lf 11611234445) (lf 14228807826) (lf 3162467)) (node (lf 1204243) (lf 102816485367955) (lf 53332488618016) (lf 15369207836)) (node (lf 51129505521691) (lf 1548349) (lf 62129722712141) (lf 12214517814)) (node (lf 1876149) (lf 13423403142) (lf 136905641238745) (lf 16912449632))) (node (node (lf 13624369291) (lf 97318524477583) (lf 47834326425623) (lf 85771570872336)) (node (lf 99516339658901) (lf 16443220149) (lf 1892455) (lf 1875998)) (node (lf 17594266632214) (lf 106115557187757) (lf 139104127393965) (lf 126456320278586)) (node (lf 127005875314855) (lf 58829174300683) (lf 139104597278908) (lf 136355548954736))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 53332287234073) (lf 136349106503696)) (node (lf 100615582834835) (lf 12953510041) (lf 66527500755017) (lf 704547)) (node (lf 53328528777241) (lf 9298010295745849426076) (lf 132506990739632) (lf 639043)) (node (lf 1450153) (lf 14832771277) (lf 3277083) (lf 1450153))))) (node (node (node (node (lf 1335431) (lf 58827026571307) (lf 44535523106831) (lf 3309861)) (node (lf 43432789794823) (lf 132503030849709) (lf 119311240331416) (lf 10939990040)) (node (lf 396334361072549896) (lf 12953493657) (lf 108807751488355205353373736) (lf 15435874339)) (node (lf 53328528744465) (lf 4362567712) (lf 7852548147) (lf 15704342595))) (node (node (lf 9597689991) (lf 8633913990596238000266) (lf 132505178579089) (lf 3162443)) (node (lf 114908697059469) (lf 8855301943827363070096) (lf 14832803997) (lf 10469269532)) (node (lf 10404224881745549475850) (lf 32989308665882) (lf 58830449360938) (lf 11677769774)) (node (lf 1466531) (lf 1876169) (lf 139104933028021) (lf 15435874390))) (node (node (lf 1138699) (lf 15906349229) (lf 7852499029) (lf 3309929)) (node (lf 5570256915) (lf 4094074931) (lf 126459139874978) (lf 286750)) (node (lf 121508719763613) (lf 33539064504349) (lf 110016382146554406048989228) (lf 128655075131446)) (node (lf 56628540153895) (lf 5973286921) (lf 68727329366109) (lf 16643981413))) (node (node (lf 95118293049483) (lf 96218677297294) (lf 1777753) (lf 100065222246416)) (node (lf 30238650343447) (lf 3691298838) (lf 56631426072614) (lf 16912449566)) (node (lf 18144022470681) (lf 103916399599773) (lf 62129722695761) (lf 12885450816)) (node (lf 127005875298439) (lf 128656552321162) (lf 3195139) (lf 127005875298439)))) (node (node (node (lf 89070240874630) (lf 90067113590792198824411146) (lf 43435675926542) (lf 3309863)) (node (lf 96216999387275) (lf 106114751783057) (lf 1810587) (lf 105563317338136)) (node (lf 10268876937) (lf 16711688361) (lf 136904835915977) (lf 16107462768)) (node (lf 106113677893785) (lf 12953559201) (lf 7785300018) (lf 704590))) (node (node (lf 11208351879) (lf 3020251149) (lf 131955422757008) (lf 3162451)) (node (lf 114910844559501) (lf 3959857203) (lf 139103053717661) (lf 102265050841116)) (node (lf 102814874558603) (lf 103916399648923) (lf 129207851638955) (lf 131953073193006)) (node (lf 1417379) (lf 125358554317000) (lf 1117027413064843444) (lf 16912449622))) (node (node (lf 5033385995) (lf 26941189349391) (lf 16443449557) (lf 3285391)) (node (lf 12013707411) (lf 12685058227) (lf 860261) (lf 12482723870)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 132507057873101) (lf 105565599039546)) (node (lf 56628540137479) (lf 14564335817) (lf 68726725247036) (lf 128658296356966))) (node (node (lf 918828891648401546) (lf 62125695688745) (lf 66526963769431) (lf 9664315408)) (node (lf 47830836371475) (lf 12282290327) (lf 1044962122311188646) (lf 12215148598)) (node (lf 18144022437905) (lf 139101174472885) (lf 62129655578672) (lf 12885729344)) (node (lf 3288670247) (lf 6241787981) (lf 3350935) (lf 3288670247)))) (node (node (node (lf 2617319431) (lf 129204361732267) (lf 53331750412361) (lf 3309867)) (node (lf 95667176464518) (lf 132504104607917) (lf 68725987057749) (lf 10201374744)) (node (lf 1269787) (lf 1116998272919437480) (lf 9150634525732254580904) (lf 16912769148)) (node (lf 105563922071704) (lf 581699) (lf 8121131093) (lf 15435874382))) (node (node (lf 13356032135) (lf 7315365933) (lf 5839151123) (lf 3244381)) (node (lf 7674638256168252850316) (lf 3959840787) (lf 53332555735073) (lf 10469687324)) (node (lf 12550627467) (lf 103366643826842) (lf 129207784521898) (lf 105565330604086)) (node (lf 1876137) (lf 56630687948871) (lf 8121122920) (lf 15704342624))) (node (node (lf 11476787339) (lf 26391433527310) (lf 48934106587207) (lf 3187075)) (node (lf 12013756563) (lf 1482901) (lf 1908965) (lf 704542)) (node (lf 18144022454287) (lf 68723570745373) (lf 139104396091597) (lf 12483035194)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 139104127525053) (lf 131957099724906))) (node (node (lf 43431850270727) (lf 35737416605713) (lf 66526963769429) (lf 15369109520)) (node (lf 47832447049751) (lf 12282405017) (lf 66528037642343) (lf 12886237248)) (node (lf 53328528793617) (lf 139100905971869) (lf 132507057856689) (lf 131954281152576)) (node (lf 11879653543) (lf 14027432139) (lf 3244303) (lf 11879653543)))) (node (node (node (lf 4764852231) (lf 129205167055019) (lf 62128917192781) (lf 3178821)) (node (lf 2951695242168969052172) (lf 132503030800529) (lf 68725987057693) (lf 131951596797976)) (node (lf 32437539397651) (lf 33539064487979) (lf 58830516477995) (lf 11677491246)) (node (lf 417827) (lf 630857) (lf 68727597867093) (lf 16912449614))) (node (node (lf 84122371432583) (lf 15906218155) (lf 1744981) (lf 3309923)) (node (lf 1812111379) (lf 102816619585683) (lf 53332220182560) (lf 128653330300956)) (node (lf 51129237069837) (lf 35738222026805) (lf 68726792478797) (lf 12214599734)) (node (lf 1026919682631073954) (lf 5436416071) (lf 16712114409) (lf 15436914790))) (node (node (lf 13624500363) (lf 792729753094504590) (lf 48384350765126) (lf 9663922192)) (node (lf 117108525703317) (lf 1499191) (lf 57731273482279) (lf 15435874334)) (node (lf 17594266632206) (lf 106115557187741) (lf 8855504637150434525356) (lf 128655343566906)) (node (lf 127004935774343) (lf 12175202411205714526218) (lf 139104060407996) (lf 138554572243056))) (node (node (lf 25840603750411) (lf 62125695639569) (lf 66526963769369) (lf 138548129792016)) (node (lf 100615582834823) (lf 16711688375) (lf 66528037642313) (lf 1335382)) (node (lf 35736342732817) (lf 9298023808193998979228) (lf 132506990543024) (lf 704579)) (node (lf 15637815465) (lf 15906513101) (lf 3293467) (lf 15637815465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeba3f1c4190811 0x13dc3dd47e5879e 0x11fc34f47e78f6a 0x12fa3f4c7dd0f72) (w 0x13dc2da47eb82f2 0x1b8c212865e8fdb 0x1fc60fc82f28fdf 0x152431086550c91)) (q (w 0x87c13345498742 0x1fd6139838a8fe7 0x1b3a3fbc3430d81 0xbca3fcc6cb043e) (w 0x95a3fdc4e70382 0x5d433947fd8416 0xd141c247ff82f2 0x9bc280856e9003))) (q (q (w 0x200e073816084df 0x15342bd480582e6 0x18dc32a8620900f 0x13b2250c4a10742) (w 0xd7c3b2480983c6 0xc1c0df480b8ef6 0xdd41b5874e901b 0x1bfc007480b9016)) (q (w 0x1d5c1b587bc901f 0x204e38b800e9023 0x3a37bc6f7001d 0x1bcc00747038e06) (w 0xe842f786248de7 0x90c1ca48158c12 0x203240bc3730bbe 0x136c2ec480d861a)))) (q (q (q (w 0x1bbc007481989b2 0x207614183949037 0x78c179481f86e6 0x208e25483ae9043) (w 0x209636c846f0dc9 0x1d2a413c2b305d1 0x20a639f873d08de 0x1c8c1ad8289037d)) (q (w 0x9043aa87a50dfe 0x1f3438b880c9057 0x20be1ae8361105b 0x1d0c377835d1019) (w 0x1bfc0df46ef8e6a 0x187c1d046ff8f4a 0x6940d383349063 0x136426d85da9067))) (q (q (w 0x20ce419880d106b 0x1c5e3e68717037d 0x20de183830d1066 0x182241cc3730729) (w 0x99a2f7c1ab0bde 0x4dc19c460980aa 0x20f61b083369077 0x98241fc3610671)) (q (w 0xacc1934841843e 0x1f5428487de9087 0x1eac28487a6908b 0x76c28684f0908f) (w 0x212e14b83949093 0x99a426c1e309e1 0xd0c362484f83c6 0xd541c44851868a))))) (q (q (q (q (w 0x1aac1aa873290a7 0x215e27b84e490ab 0x182610e86090671 0x3a42cc6eb001d) (w 0x130c37046fb8df6 0x217626187b690b7 0x15fc2be83d10a2d 0x218616982c290bf)) (q (w 0x218e1e783d50b01 0x2196391846f0e61 0x219e11d82470a69 0x21a60d981b90631) (w 0x2ca435c2710715 0x15f2436c05300ae 0xffc2b0486f8a72 0x6dc10085810afa))) (q (q (w 0x21ce2ca85cc90e3 0xdf243ac1fd0545 0x13642b0487785aa 0xb3416a833690f3) (w 0x21f60fe86fe90f7 0x180c43fc6570bc5 0x834440c1ab0002 0x11fc2dc4207840e)) (q (w 0x1b9c2ca86e4841b 0x17942f180009107 0x17962ca858e8bc7 0xb92442c239044d) (w 0x82c39848878566 0x72c27348898ec6 0x6a426a84c69117 0x223624f85c8898f)))) (q (q (q (w 0xaa4159833b0ead 0x16c02e8536911f 0x224629c85ca80bb 0x15f42bf83d10859) (w 0x22562a685329127 0x177244bc2b30ead 0x176244cc593067a 0x1294411489b8a9a)) (q (w 0x22762c985dc9047 0x13dc3eb489f892a 0x8ec12082629143 0x229616985ae9147) (w 0x177a453c28b04c9 0x142c2bd48a98a72 0x22b60e084ee9157 0x177a457c2690b01))) (q (q (w 0x195c31748b188a2 0x189e32b86268c5f 0x16ea459c5950f3d 0x22de2c088b589ea) (w 0x173a45cc3610bb9 0x14ec2b848bb8a76 0x15fc0ff8516917b 0x9041bd48bf8af6)) (q (w 0x170c16c85b09183 0x165423a85b89187 0x231e2c985b6918b 0xe52343c687001d) (w 0x21fc30f48c985aa 0x220230fc3a10002 0x3a43fc2ab0562 0x7f418c41ad835a)))))) (q (q (q (q (q (w 0x136c46148cb872a 0x20540d548cd8b86 0x113e22785d8902b 0x170a467c425097d) (w 0x1e433348d18402 0x3a40ae48d38e32 0x235e2ca85b891ab 0x176246cc11d11a9)) (q (w 0xd541c348db848e 0x1586200856091bb 0x148246fc29d0af9 0x14242c048e18a76) (w 0x239627a858091c7 0x239e1c585bb04d2 0x16042bd82430ac1 0xb4c16e833491d3))) (q (q (w 0x23b603d815e91d7 0x57a477c11d02b9 0x10842b648f18116 0xcec38d48f389f2) (w 0x23de20c856c91eb 0x13b247cc0f702b9 0x12fa47dc1dd0a1a 0x127c25d48fd882e)) (q (w 0x24061b586aa91ff 0x14da312c6250741 0x13dc27049038982 0x12f2483c72f120b) (w 0x3ac23149098822 0x243607b84629217 0x15c2487c1890975 0xc1434449118832)))) (q (q (q (w 0x5e41ca871c9227 0x2034344491582ca 0x1bac0bc81730e3a 0x7e427646eb8e52) (w 0x774276480d8a22 0x244c38c49178a22 0x188631083a09227 0x13ac27680370779)) (q (w 0x246e28485c29233 0xe8248ec5930b99 0x8d42a443a18c46 0x1526213857e846b) (w 0x138427381f10a0d 0x188e1c4871c8a0f 0x5dc38e82a10cc9 0x3dc172491f82f2))) (q (q (w 0x241e483872a9243 0xcda491c5d90e65 0x125425c492586be 0x24a61db87e2924f) (w 0xb0a495c5090af5 0x68c0f442c3834e 0x16be26d85ae83d3 0x13222d8c4db0b61)) (q (w 0x69c16044c98352 0x88e0d282228583 0x892113c1a5044d 0x68c0f54225834a) (w 0x16b626d85ac83d7 0x14622afc4d90abd 0x13642b1451989ae 0x145e26b85168ac7))))) (q (q (q (q (w 0x2212430c1a710c1 0x136c4524885834a 0x8460ce8210914b 0xf82281c4cf0a05) (w 0xe641ef43e18732 0x1416267850487bf 0x7422d1c4d30b45 0x13442a541d18336)) (q (w 0x151e26885468a97 0x83a21cc39b0871 0x66c0ea420f833a 0x74e0cd81d283ab) (w 0x1bba262c1a10989 0x20bc41b46ef85fa 0x81e0ce8206906f 0x2485c4711215))) (q (q (w 0x17b400045eb8bd6 0x179e2f380008bdb 0x6aa000c5e90001 0x18140d545e98c06) (w 0x6ae30381aa8c07 0x182a302c6570c79 0x19642f346078cae 0x182e32a86308bcf)) (q (w 0x2318c6550c89 0x195431040018caa 0x185632786148c43 0x180a315c64f0c55) (w 0x18ec2f946038c9e 0x17e631d85f88be7 0x18ca2ffc63b0bfd 0x18ec2f546338c76)))) (q (q (q (w 0xe8631d83a08bd7 0x18022fac61d0be9 0x187430846018c3a 0x186630e86188c23) (w 0x3a2f6c61d0bd9 0x6c400741a38346 0x6a60d4800e8363 0x3a0d2c1a5001d)) (q (w 0x6bc00741a7834e 0x1876364800e835f 0x3a31dc709001d 0x1aa4007463d8e1e) (w 0x193e389800e8c8b 0x3a32ac70b001d 0x1c0df400f8cc6 0x2e00581be800f))) (q (q (w 0x1312006c00d037d 0x13220dfc4cd073a 0x112445244c589aa 0x195e1b088328993) (w 0x235232cc16711b1 0x1c0d3466382e6 0xd0c1c346a98016 0x1c2602d82248d93)) (q (w 0xcec19b823b0449 0x1cb4470872e8e17 0x3d407785ec8e1f 0xd4c2f7471382c2) (w 0x20ce1b8839486a7 0x15fc452c2690715 0x340038858925b 0xc1c14b892f8016))))))) (q (q (q (q (q (q (w 0x24c63948395061a 0x1ec499c41d0815 0x23a628488e8926b 0x160449bc2690711) (w 0xd842ef49398a12 0x24f607b81609277 0x24ba49fc33d0729 0x25063948309061e)) (q (w 0xd7c0a780af0729 0x251606f814c9287 0x158a4a3c5390a61 0xbc0d14949847e) (w 0x25361d086469297 0x8dc2a383a10c95 0x15142a18814846f 0xa5c1ae83948a8f))) (q (q (w 0x205629d856c8c97 0x17742aa82d5125d 0x1ca42d288d10bb2 0x25460748160929f) (w 0x17624a9c8f91225 0x45c47c49558b4a 0x2566284891892af 0xe224adc5510af9)) (q (w 0x1654491495d868a 0xb742d749238b26 0x2586134839492bf 0x257e2ec895f0bbd) (w 0x5cc38e82fd0d11 0x1c4205496382f2 0x24be394892e92cb 0x12e24b3c0870c3d)))) (q (q (q (w 0x16142dc49698832 0x12bc25883ae92d7 0xdd44b6c5df095f 0x5b40bc86ab0e3a) (w 0xc34497496f8e52 0x17bc326497186de 0x113e226844e92e7 0x25d614f8299125d)) (q (w 0x17224bbc189070d 0x1bac36549798a76 0x25f6150839492f7 0x1c7433286ab06ea) (w 0x5940c4818702fa 0xc34183892e92ff 0xf341e4857a9303 0x15fc1e8857c9307))) (q (q (w 0xa841c5871c930b 0xa842c0498784d2 0x118c00d840e9313 0x204207498b8772) (w 0x104c31285ed07ba 0x3d437584bf082e 0x15642a6872d0d96 0x2636374871f0e4e)) (q (w 0x26344c7c8d70e65 0x117c23180c30882 0xfac204498d876e 0x25d4216499187de) (w 0xea44bac57b0afa 0x16d427a895f074a 0x177c2ec859305ba 0x1dc2f649938e62))))) (q (q (q (q (w 0x103420486650096 0x1c7c2bd84110852 0x104445f49958dd2 0x17b245fc4dd0e52) (w 0x1034204804b0036 0x6c4ca88be8037 0x2194231845f0186 0x1c7c3748723076e)) (q (w 0x16d427a84fd0c4a 0x26444c987330b2a 0xedc22f8441131a 0x1254398871f0e4e) (w 0x22da27ec8650e46 0x13aa45fc665130e 0x117c285898d8762 0x265621f8441075e))) (q (q (w 0x106c25b8411117d 0x24c245fc8650e62 0x5940c1871d12e2 0x6a498c97f0d12) (w 0xecc22f8463086e 0x128c31b86390c42 0x1ca426289950c73 0x1cac374871f0e4e)) (q (w 0x24c42ab854d0b8a 0x1b2a4b8c4bf0ab2 0x25ac230815982b2 0x25c41f5840b0a42) (w 0x12fc29c854d0e5a 0x1c8c39888bf131e 0x263a27ec4fd10ca 0x219424a87311326)))) (q (q (q (w 0x9042be44fd89fa 0x8e448a86ca917f 0x14d44bd823b0a6a 0x1a241148980922b) (w 0x60c0be81ab0e3a 0x1c7c39386390742 0xddc49746398dd2 0x164c49185dd0aaa)) (q (w 0xb9438c84f103ba 0xec40ac84610b12 0xfac4c886ab0816 0x18e2491c495093a) (w 0x13d4280892309fe 0x12fc2dc85bb0b32 0x235c39787330832 0x1cc4391886509fa))) (q (q (w 0x5642c284609247 0xfcc1f5840b0a42 0x166428084ff0c72 0x106425f85b90b76) (w 0x188431b84a282b3 0x248c0ac872c8947 0x13f446b872f0e56 0x566398872310ca)) (q (w 0x1fb4483858508bd 0x1cc40ac84dd076e 0x13f439788650e46 0x56422385b882b3) (w 0x10e20acc73110ca 0x3262c6858b0192 0x1034204804b07c1 0x1c744c086888097)))))) (q (q (q (q (q (w 0x8d227ec18302fa 0x8d62b6857307e6 0xfac290458589ee 0x15644bd463787e6) (w 0x12ec46b87331326 0x5644b4872f0e62 0xa6441c871c8c73 0x12b435589310306)) (q (w 0x106c33288d70e66 0x18e425d81650972 0x5644b4872f0e62 0x16544bc415990ca) (w 0x13cc1e684ec8c73 0x20e60998336879b 0xb02483c0810c3d 0xcec19c8923859e))) (q (q (w 0xf3c1ea88069263 0x25ae097833887ab 0x1caa4b8c4f51319 0xec41db84f509d6) (w 0x18dc4c8856d0982 0xedc2314637882a 0xcdc11c870892ff 0x263610d83389303)) (q (w 0x150c2b6498f86ba 0x164c2dc4415882a 0x5660ac87249327 0x16e444cc899070d) (w 0x265e24f84bc932b 0x26662b881f50a09 0xeba437c26910dd 0x2522255c4ab094e)))) (q (q (q (w 0x252629885370802 0x188a49cc9091271 0x144c4c288df04d2 0xf8c11d83af125e) (w 0x14cc2d285a7067a 0x153444d85df0a62 0x189c41846238e52 0x2404111499b8096)) (q (w 0x14cc1f2823b09fa 0x13f62a685df0a62 0x126c282c94d0a09 0x12fc0fa83c5092e) (w 0x24062b68571097a 0x7a24a6c5c70a41 0xde27684eb006e 0x267617982cd0585))) (q (q (w 0x104420c88e90e5d 0xc4434448e98e52 0x17444c38582933f 0x1cbc33285130b86) (w 0x104420c841b08ce 0x56424a84bd0976 0x79c15a8718930f 0x2f421b88590b22)) (q (w 0x20c430285e3037e 0x10dc077846483cf 0x268628983ae90b3 0x10d420b8413120d) (w 0x216422f8409081e 0x162a483c3b71316 0x189c0df804b08ae 0x11b42e388310c0a))))) (q (q (q (q (w 0x150c3f584bd08d2 0x262e0bc84191202 0xc4c08b86630d11 0x1544294892f0926) (w 0xea4224891912ea 0x246c46185a9074a 0x1c8c39287290a12 0xebc21f81e68893)) (q (w 0x13cc27a850f082a 0x1c7c393872909d6 0x23d20f3c4dd0dd2 0x10dc2c882a9056e) (w 0x150c4cc84148cc7 0x125c23484b891eb 0x191c47a88309333 0x14bc33185eb0bc6))) (q (q (w 0xec41d981e70982 0x102c3f18081010e 0xf6424883e307ca 0x16cc374871f0e4e) (w 0x106439184dd0a36 0x14dc11f894083cf 0x5cc4cf46638a62 0x1a240b988f891eb)) (q (w 0x267e17f83110e32 0x1c644c782b30e35 0x16444c7c2ff1282 0x267c08b84930866) (w 0x26640f386630982 0x1cbc20c898b0e3a 0x16cc38f87270892 0x1ccc28d86cb0e4a)))) (q (q (q (w 0x79e391815909ba 0x112627583cb1231 0x247c331c411097d 0x1c94294857d0af6) (w 0x12041d7452988ce 0x3dc489499f8906 0x154448a491381d2 0x124c08b815d0dd6)) (q (w 0x1bac21984608dd7 0x14a423387231226 0x56439285090892 0x1c7447a84be8a53) (w 0x14a439784191316 0x137439181e708ce 0x5642d9871f0e4e 0x1ccc28d86cb0e4a))) (q (q (w 0x1a24188871c83cf 0x11a404089668a53 0xedc42c8907081e 0xf82375c413082e) (w 0x57c02787130c5a 0x1014298855112f6 0x1c9c20986eb07b2 0x1c8c28d86e90e3e)) (q (w 0x12c24d84bc880b 0x42a8862912f6 0xf6404080870a62 0x1c7c2028409081a) (w 0xedc42c851b0dd2 0xfa402544058e46 0x411f86290ac6 0x20404385310a6e)))))))) (q (q (q (q (q (q (q (w 0x1064494840d07b2 0xedc42c84050e5e 0x79c39584c70e46 0x1b2c39286e90e3e) (w 0x12ea0f3c7330a36 0x129c46188f588ce 0xa8438e893910aa 0x106c2c08665123e)) (q (w 0x142424a87290822 0x1144461466582b2 0x1f9242ac5091236 0x12e21fec44d07fa) (w 0x1ca4332885508ce 0x230a332c159092a 0x230a3f2c3a50a26 0x1aac25384ab0a1e))) (q (q (w 0x119c25e872902da 0x1994397841912d2 0x2522332c49502b2 0x199439584c7080a) (w 0x1c9439981e7091a 0x7f449741e78d96 0x177c2be85a70482 0x10162a6889b0a12)) (q (w 0x263c22b87eb0e39 0x164c260858d0b16 0xec428785c309d6 0x12441f18409075e) (w 0xf8e391872907b2 0x115e2aa88670bbd 0x170c2d38313125d 0x11b4344823509ea)))) (q (q (q (w 0x12f425f844508e2 0x8d62e2871f0e4e 0x14a60b981790a51 0xf8c11ac457046a) (w 0x10644a7851b0e46 0xf8e0ac84050e5e 0x12042ef8553075d 0x1aac34483750906)) (q (w 0x12fc38e816d02e6 0x56439484190fd6 0x25bc331440588ce 0x153428483d50af6) (w 0x1014397448188ce 0xf8e0ac83e30902 0x8d2240c4fd0c45 0x146c391892907b2))) (q (q (w 0x564240872f0832 0x131c240872f080a 0x1c940ac83e30e56 0x1c7211ac1e70d96) (w 0x7f41c5892f052e 0x261a1f1c98504d2 0x208c25686ab02da 0x1ca40f38235080b)) (q (w 0x24620f3c6cb0e4a 0x240211ac5090fca 0x16cc38f87270a52 0xd141c3448189ba) (w 0x13f60fa85048907 0x1064240c53b0901 0x1ccc39482350e5e 0x1424224450582b2))))) (q (q (q (q (w 0x131428281590c47 0x14a40ac45058e5a 0x106429d89010ccb 0x1c9c26e85050e5e) (w 0x1cb40ac85b30e3e 0xc7c38d45058e66 0x148c2e58247066a 0xaa429c8879047e)) (q (w 0x16a42c9858d12ea 0x1cb446185c30752 0x1a2639487e50e66 0x13d427083b70e45) (w 0x1cac26181590d12 0x1a2639687250a0a 0x83c2ce82af0b19 0x1ba439386190bde))) (q (q (w 0x125c2cd85c88d57 0x8ac27d86ab0c4a 0x23cc291856d0ae2 0x106429d83dd07b6) (w 0x1c7c393872f0e1e 0x322115c72d0986 0x141c1db8403129a 0xe8441886470c5e)) (q (w 0x12ec20b8413092e 0x119c29484c3097e 0x1cac11585650d12 0x1c7c39387330a0a) (w 0x1b2c39281590b66 0x246227dc1e70e5a 0x24bc4b1855907c6 0x246c40685a7006e)))) (q (q (q (w 0x1bac20443e38a12 0x23544a94505876e 0x14141ec8493022e 0x170c2c9858b0866) (w 0x1c9c1db84e109ea 0x56439186e90e3e 0x1a2639585290986 0x6a1f1c15907c6)) (q (w 0x1c6c477845b01de 0x18942d3892f06d2 0x14f42ec85df0946 0x1ba438f87270a72) (w 0x13f229ec4450b8a 0x14f42b685710c6e 0x1c9c391846d101a 0x56426e85b30e3e))) (q (q (w 0x106425f84bd088a 0x131427d83e30e5e 0x1c940f3872d0d96 0x1c9436581590a52) (w 0x1cb436587250d12 0x12fa1f1c15903ce 0x1cbc20c84670cca 0x183a27dc1590c46)) (q (w 0x7c401081d10bd6 0x2164486846307ba 0xedc28284e109ce 0x130c374871f0e4e) (w 0x13ec395872309fb 0x1b2c39283e308ce 0xf8e0f3872d098a 0x23a411a84810e5d)))))) (q (q (q (q (q (w 0x1cb426281590e52 0x191c28342358e66 0xf6c23684690742 0x1c9c1db850509fa) (w 0x1c8c26186e90e3e 0x1cac11585650903 0x1cb40ac85b3046a 0x23a425c422b8e66)) (q (w 0x8d6233849502b2 0x8d439589690901 0x5642d9822b08ce 0xf8c20284950e5a) (w 0x1b2c392872903ce 0x15541b485de82b3 0x169c1b285dc83cf 0xce406b82c08457))) (q (q (w 0x230a1f1c335046b 0x18b2202c3a507a2 0x12c04080870bda 0x12e1db8859081a) (w 0xbca240c3d9128d 0x104447144fb857e 0xd8c15c833689fb 0x14a616e85b08a0b)) (q (w 0x177a29ec11702b9 0x15f22d8c55506f2 0x153431bc51503fa 0x1a2620885808ccb) (w 0x160a355c80d006d 0x39c0ae46e98532 0x1c3e20c88148dd7 0x176a393c06b0165)))) (q (q (q (w 0xa642bf47298ab2 0xc14355472d8aa2 0x208c4aa83ae8d57 0x57c08d87128e67) (w 0x230e070816090ab 0x23a61b9836f125d 0x240613c827d0bdd 0x15341ea844f075d)) (q (w 0xe8c1d4848487ab 0x15fc1238394889f 0x143446f4485852e 0x241e28486aa91bf) (w 0x257a489c46f097d 0x178a48ac3a90aae 0xea42af491f80e6 0x16ec2b5838a9273))) (q (q (w 0x564390456b897e 0x250614b894082b3 0xb924a3c3fd0b85 0xc3c474494981ce) (w 0x36421e48e98bba 0x17642de857a929b 0xf64494494f8aae 0x2556101852292a7)) (q (w 0x257e2d0859f0a8d 0x95a4b1c21d0671 0x87c19d49678406 0x25d6101826292df) (w 0x151e27f85010a8d 0x17b24bdc5950e95 0xe1a4c3c123024a 0x9b42f4498b86a2))))) (q (q (q (q (w 0xfc42a5498f84d6 0x269619f83869347 0x269e135826d0355 0x26a619c82cf0675) (w 0x206a4d5c3430711 0x206e3a1800d0016 0x206a4d6c1330671 0x244132481b800e)) (q (w 0x26c61498262935f 0x98a4d9c21f0671 0x221413349b5850e 0xa4c132488584ca) (w 0x26e624a84ba936f 0x122624483a50915 0x20ca245c7431035 0x4ac0a6481b852a))) (q (q (w 0x3340a9483386d6 0x7ec0f540cd829e 0x26f60ed82609377 0x26fe19c80d70669) (w 0x122a4e0c2410afd 0x271618389c3861a 0x16324e3c1810d49 0x14e429149c98566)) (q (w 0x6cc143885e9397 0x273e1fb842c939b 0x24c2069c0d3034d 0x68c13349d1843a) (w 0x8fc2be49d3834a 0x13cc0fd81e893ab 0xacc17149d789d6 0xd0c0bf838893b3)))) (q (q (q (w 0xd0c25686b693b7 0x277e219859093bb 0x13361ce84cd1101 0x13ca294c5d50a51) (w 0x16da4f0c02f0062 0x13d42b749e38b2a 0x279e28484ec93cb 0xc92472c41111c9)) (q (w 0x177a155c2ab0692 0x130c2c6455d8aba 0x27ae289857a93d3 0x27b629983fb0a6d) (w 0x27be03e808b0cbd 0x27bc36a80790cdd 0x27c61db840c93df 0x12fa4f9c08b02c1))) (q (q (w 0x3dc23049f58832 0x1b440bb866a93ef 0x47435a49f98eda 0x14ca4fdc7530daa) (w 0x24a436c49fd8aa2 0x1b5c37186df0daa 0x280620c840a93ff 0x15bc20c82730ed1)) (q (w 0x60c3524a038ada 0x281e1a28324940b 0x28263b4808b0da1 0x282e10785eb0c2d) (w 0x283629c84951275 0x283e1448283000d 0x284614482830d51 0x1d6c00580070de5))))))) (q (q (q (q (q (q (w 0x6940d182608de7 0x2a509c00b000e 0x1b740034a158dba 0x285c50a861c942f) (w 0x98402a894a942b 0x4d4109894b84c6 0x1bca50bc2130672 0xb0419b46f3801a)) (q (w 0xcce16083329433 0x252a50dc21d0349 0x345094a1d937e 0x287650e83389427) (w 0x287e36e8a171425 0x2852510c1330d49 0x16ba50ac6dd001a 0x177c511c5db08a2))) (q (q (w 0x289e44185b6944b 0x1c005800d0ded 0xffc43c4a298ee2 0xcda515c57d0b02) (w 0xc5a516c33b0476 0x28be0fc82cd05d6 0x1daa518c3cd0779 0xcd2519c773076e)) (q (w 0x7e41304a3585aa 0x288c0f34a3783fa 0xf8a511c3690aaa 0x22c42d74a3986d2) (w 0x99c10b88849163 0x28f62ac89cc9477 0x28fe10b85550a65 0x290610988a30671)))) (q (q (q (w 0x16b251ac2cd1469 0x10943cd45ad9162 0xb3417948b18836 0x29160f0899c9487) (w 0x12fa523c54d0af9 0x21ec50c4a498836 0x292e1db873a9433 0x157a526c4c30e89)) (q (w 0x176c10f8a4f8802 0x294616c8a350bba 0x2462529c21f0a6d 0x295626a83a709ae) (w 0x177252bc21f146d 0xcda527c5db149e 0x87c5154a59826a 0xd6c5284a5b84c2))) (q (q (w 0x11fc0c388ce94a3 0x27840f2826494bb 0x28540ec89ae94bf 0x766109821d034a) (w 0x984048808f0345 0x10aa0ecc1d904c6 0x29861ff83d10aea 0xce016803304c9)) (q (w 0x298e14682871429 0x8fc532c8230bbd 0x85c4fe4a678476 0xf1c00b803c94d3) (w 0x29ac2f981aa94d7 0x8be04f80a1045e 0x17ce1d283a90859 0x10be21783a30861))))) (q (q (q (q (w 0x1b7c36b83b71215 0xc0c42486830d9a 0x1b2c36c86d50626 0x1b3a218c65f04e2) (w 0x91c3738a1f0906 0xf242188a150ab2 0x16fc2be83ff085a 0x9c43658269085e)) (q (w 0x16e2217c2d90cbe 0x164c36b843188de 0x10bc1c548498db2 0x982217c8490dca) (w 0x12f2424c23f0486 0x15c1134a1f8832 0x6cc51b8a6b84ca 0x15ba536c1fd03f2))) (q (q (w 0x28522b7c27309ee 0x26b2537c299053e 0x7dc50a49ad86d6 0x29c62bd85810ab2) (w 0x10341e380190079 0x6620d80a1097e 0x12f2050c5090af9 0x1b6432f86a50302)) (q (w 0x15642ef8495095a 0x26121e3c4290822 0xf1e2ac83c70482 0x5fc539c33d070d) (w 0x1b441bc86a50cbe 0x15641e38a6506e6 0x11bc36b4a758dba 0x1ccc3728a77897e)))) (q (q (q (w 0x29d421386d90306 0xde41b986a50da2 0x1b7420883c714ca 0xd942ed43c78ab2) (w 0x1c2443d4a758b4e 0x1604289882294f3 0x251a53dc22b0dba 0x1b422bac6dd0aea)) (q (w 0x267c1848683121e 0x169c36e85c308ce 0x29ec2bb86d9092a 0x8ac53a84010aea) (w 0x62448444018b4e 0x7f436886830b06 0x23442e8830f0626 0x15d636c84950a2a))) (q (q (w 0xff428a81fd0b01 0x1a0a2bac5750dba 0xc4c19e86d112ee 0x16324a3c5dd061e) (w 0x17044a34a7b90b6 0x10ba4a3c6d90aea 0x16042ab83af0852 0x1a0c36c81890afa)) (q (w 0xc3c18981fd0da2 0x14544a388d10b4a 0x100636e8401142a 0x1b3436f82b314f5) (w 0x13140fc830309da 0x1b3c2c985150cca 0x170a217c8d10802 0x277c22a49478b4e)))))) (q (q (q (q (q (w 0x155c42d83af0566 0x208c36e889b0bc2 0xb5416b82f90d9a 0x169c48d86df0dba) (w 0x15342ed42d78a26 0x285416b894693bf 0xb5e20086cf085e 0x1a94368817b070d)) (q (w 0x177419e837706de 0x17642ab899f0d06 0x285441185bd0dba 0xb5c36e85150a26) (w 0x119c48786d8885f 0x1a0c18486d1092a 0x15d450a45bd8616 0x148a2bac2d70b7a))) (q (q (w 0x1b2c42d85bd8416 0x13b429c8a630dbe 0x13142bd858114e2 0x251e36788070dc2) (w 0x119c36c818b097d 0xa7432f86d10822 0x12fa538c94714de 0xc3c3684a7b8312)) (q (w 0x267c34186d914f6 0x1b74538857d0aae 0x28544a3841108ce 0xb5e21782d70802) (w 0x169c200c2d50bb9 0xb5e2ba82d7085f 0xeba2bac48f066d 0x144427649478852)))) (q (q (q (w 0x153c28583ae94e3 0x29f61e3857e94f7 0x29fe14a81ff1429 0x178625783790bc1) (w 0x139a540c1890715 0x21943924a838986 0x1d2c23a868a90cb 0x2a1e1e88518950b)) (q (w 0x2a2623784750d29 0x2a2435084710f75 0x1e8423f86929517 0x2a2e54587ad151b) (w 0x2a3e34884710f1d 0x1a763db84710d39 0x2852548c05704c1 0x992549c37106da))) (q (q (w 0xc2450a4a919522 0x7ec1324a95861e 0x14545154a9783fe 0x2a6e0b386ea9533) (w 0xeb426b84870b85 0x34a54ec3a709b6 0x2a7e19b8339043a 0x189c1f0805104ad)) (q (w 0x150c1cc89991062 0xecc2b98571099e 0x14620c840b081a 0x1ffc32f818b0db1) (w 0x1254454857087c3 0xa7414b848a8c4f 0x16ae2d583ae8fff 0x1582294c4510a51))))) (q (q (q (q (w 0xbf44e2456189b2 0x27161f089f89333 0x1aa24fcca891519 0x6ec51e46a9801a) (w 0x2a2610b89b4947b 0x13323f2c3a70fc9 0x6e451144cd8342 0x29ee26c8a7a9447)) (q (w 0x2942505c19d1415 0x60c47f4a518372 0x17860dd85e0951b 0x151a54cc1b31531) (w 0x13444af4547899e 0x254001809692bf 0x25e0dd89cc812b 0x250a4e6c00913a1))) (q (q (w 0xa444a049438322 0x274611f855e9283 0x23600085f70119 0x17de3de816d0d89) (w 0x1c6a379c75b0de5 0x138a38dc6cf11e2 0x940e84aa18986 0x1e7c20d867e804b)) (q (w 0x197420d86b483a3 0x2a4411f82269547 0xbd45094aa584c2 0x21e61d18878954f) (w 0x992554c3b709c9 0x15f2555c0710382 0xbd44974aa5954a 0x13642be4aad85f6)))) (q (q (q (w 0x85c2624aaf89ae 0x78c0eb885e9563 0x21e643c85169567 0x146255ac05b1295) (w 0x1f8255bc4ed079a 0x285255cc7d509ee 0x7045504abb86de 0x14c402f8222957b)) (q (w 0x10743c84abf8a66 0x27b42b14ac18ce6 0x344e945638a66 0xa24507800b1587) (w 0x343274a0f8506 0x2b163e480070016 0x2ada518ca3109e5 0x16543d74ac7898a))) (q (q (w 0x2b2e10f8a1c9593 0x29f2566c4ad0bb9 0x106c39d4a7d8ab2 0xd741ad8a12959f) (w 0x2b4e384833695a3 0x177a56ac52b0af9 0x127c36c4ad78ab2 0x15642d6872895b3)) (q (w 0x2b7611f833495b7 0x1f3256fc1370675 0x204a570c7c90b2a 0x2c006864f0b2a) (w 0x6a2409cae1000e 0x1354003800b001a 0x2b8e15c86a88353 0x1f7a572c00d0345))))))))) (q (q (q (q (q (q (q (q (w 0x180c30d4ae78b2a 0x186e26189048c07 0x131a574c4f70b6d 0x4642f64aeb83ca) (w 0x109425e4aed8236 0x2bc61db86d495df 0xcec57183670671 0x2bd6048826695e7)) (q (w 0x16ba57bca3507c5 0x24e65278a251272 0x228a57cca4f05b2 0x99a451c33b00aa) (w 0x228c19a4afb83c2 0x2bf61208a909147 0x2bfe49c82431449 0x2c062b182430a65))) (q (q (w 0x21ca43cc8791455 0x127c4394b0395b2 0x2c1e4488532960b 0x1a0a584c2891379) (w 0xd7c352817d061a 0x2c2e1ae835b142a 0x1b924a5c1351295 0x24744684b0d90e6)) (q (w 0x2c2c58684bb08ce 0xd741ad8a15067a 0xd8437386d9093e 0x2c2248ec35f0d4a) (w 0x3ac1734b09843e 0x28d451b81a89617 0xc3c18481a8961b 0xbe418181a8961f)))) (q (q (q (w 0x2c4e1b283369623 0x1a64005800d0d0d 0xcaa343c699000e 0x177258ac493022e) (w 0x10cc2c74b1791b6 0x2c561ec851f162a 0x3400580070ca9 0x84c4df46558f82)) (q (w 0x3400381a49633 0x2c00386fa9637 0x1cea58ec795001a 0x138a58fc7970396) (w 0x130c2de4b218396 0x2c9628480369647 0xacc593c20b0649 0x2cae21383ae9653))) (q (q (w 0x122c5098b2111d1 0x16fc2bb84f505fe 0x1c284863b0986 0x195426c800b001a) (w 0xc3c184854d0ab2 0x23a626c85131046 0x68c497894104c1 0x340058007034a)) (q (w 0xc3c18484d90ab2 0x2c861b083349283 0xdc31d8b230de6 0x69447489410496) (w 0x1aa400680070caa 0x15342ac81a90016 0xbfc18484d90a72 0x72c4ec48e9861e))))) (q (q (q (q (w 0x2c84591c6f31283 0x122c0d381a50c76 0x2cb6184830f05fe 0x2cbe17f89410915) (w 0x176a598c309061e 0x2cc43ad8b3386c2 0x2cb400384db0f7e 0x2cb6474830f0612)) (q (w 0x136c3df8b331645 0x122c4748b2d0016 0x2c8e184830f05fe 0x2ccc3798b2f0f7d) (w 0x23a4591800d09b6 0x92c5928309061e 0xc2418781a905fe 0x2cb65578a129647))) (q (q (w 0xc24591892f0522 0x16fc3944b23861e 0x2c8c1b982970afa 0x16fc2be48e991d2) (w 0x3dc07386929647 0x340038702965f 0x6040074b318016 0x2c00680070c8a)) (q (w 0x1b3c07487548303 0x3a439e4b358d1a 0x19ca597cb2f0d16 0x3a59bc16f02e6) (w 0x1ecc5984b398016 0x34003863a9663 0x164259dc7bf0016 0x9c41c44b3d818e)))) (q (q (q (w 0x2d06045840e967f 0x3dc1734b43876e 0x2d1e08e8a9a968b 0xe1a5a4c2730711) (w 0x3dc3d04b4b82e2 0x2d3e443873e969b 0x27625a6cb4d0db1 0x1ada26fc5b709be)) (q (w 0xc9a5a8c7af159a 0x135c2e14b53823a 0xa3c1ca44db89b6 0xcd4175826096ab) (w 0xc2c1898b1c96af 0x2d6e14a839496b3 0x21225aecb2f02b9 0xacc39e4b5f83c6))) (q (q (w 0x2d8e03c86d696c3 0xe825b2cac90b6d 0x16542e54b67892e 0xd461a8835296d3) (w 0x12f21a9c21f1359 0x11ec312841f0b0a 0x125c312458588ee 0xf9429b4b6b8936)) (q (w 0x2db623d88fc87cb 0x18925b3c49b16cd 0xaf419b4b6f89fe 0x2dce01081d296e3) (w 0x2dd62768a97156d 0x1e3a451c21d1145 0x2b244e44b778832 0x241401284e29393)))))) (q (q (q (q (q (w 0x181c0e9402589ee 0x278451849058bd2 0x2dee24f86b696f3 0x2df619e835f1176) (w 0x29c25bfc1250bc5 0x47435b4a7183b6 0x28411f8a2a9703 0xa3414386fe9707)) (q (w 0x2e1e0bc8386970b 0x2e263b583450f42 0x5541c34b8b8dae 0x1d525c6c32705ca) (w 0x106c25e4b8b9716 0x2e4635b849f171f 0xe525c9c1c105d1 0xdc437f4b958522))) (q (q (w 0xca40388974972f 0xc3437f497582be 0x2e6e1ca83711733 0x2e6a5cec07104c9) (w 0x1bfa5cdc18f060e 0x2e6c18382890506 0x189430c8210973f 0x111424d83c50a8a)) (q (w 0x22f42b98571064a 0x109409284bf097a 0x1e8c3bf87a1064e 0xa4414787ab0ce2) (w 0x1b5c159824b04d2 0x97a108c7550e7a 0x201417480710382 0x2e7c1018693165e)))) (q (q (q (w 0xc9c08e86b7064a 0x84439e82b30f42 0xb92108c7550dae 0x1adc5cf825f965e) (w 0xacc36b8211069a 0x2e5a108c7550e7a 0x8445c5461986da 0x1adc5cf86928423)) (q (w 0x1a4a5cbc16d02e6 0x19c437f816f060e 0x5be144828f0506 0x1b5c1088b970f41) (w 0x2a2c25f42119716 0x16e25d0c7a11717 0x10944cb4ba39516 0x261c3124ba58f42))) (q (q (w 0x2ea607985e2974f 0x1bfa5d5c34d16a5 0x291a5d6c37706f2 0x26142574baf8a1a) (w 0x208a5d8c5590bbe 0xbc4dd4bb3930a 0xc8619082e49377 0x2ed610181c104c1)) (q (w 0x2ede13483890ed5 0x17a25dcc4430b45 0x22943b54bbb8c0e 0x840f78904977b) (w 0xd0415982e3110e 0x2e343b54905867e 0x1d5439e82b30dae 0xe2c26f8904971b))))) (q (q (q (q (w 0x1dac37e87a30f5a 0x241639e82b30b1a 0x98c20c8b1512c9 0x155411f87ab0f52) (w 0x1bfa4b2c58d0ab2 0x1e844b28b158626 0x92c48285a70f1e 0xacc2ee85930bbe)) (q (w 0x8443d7833d0e7a 0x24165de8b8d0eaa 0x1bfa4b2c23f0bbd 0xacc3aa4bbd8ab2) (w 0x241412f4bbf8e7a 0x97e5df86d70e7a 0x1b5c2568b530d6d 0x2efc12f876b13ba))) (q (q (w 0x97e10887af0eaa 0x1b5c12f81790f41 0x2a2c467425f8ed6 0x8045238a6c920b) (w 0x2e7c44e8ba293bb 0x1eb410887af06ea 0xc1c5ae4b5384be 0x2f06484857e977f)) (q (w 0x25d63aa811d12e9 0x20c25dec9dd1779 0x3cc24e815f123e 0x12f423d847701da) (w 0x19c421284bf02ba 0x1e8c3bf83190326 0x1eb43d0873d0dfa 0x2a6c34940f3823a)))) (q (q (q (w 0x2ef43d580f3061a 0x4745df873d0bbe 0x1e845cb8b530d6e 0xe543aa82110f5e) (w 0x2a2c25d491f84be 0x2efe3d08a9b892a 0x2f0624a85591781 0x1bfc5e080f30f55)) (q (w 0x2f06476878e81e7 0x1bfc1b782d90bb9 0x2e625e1c2830512 0x2d743d7837306de) (w 0x2d4c48f86b7023a 0x1ebc12f8bc3172e 0x1b5c3d087550422 0x12540b784bc923f))) (q (q (w 0xa443d587a1084a 0x5be36b828f0ce2 0x1adc5cb833d12e9 0xc340794975973e) (w 0x1adc4ba8395060e 0x5bc5cb8bbf173e 0x8443d7825f123e 0x3ce36b87a10eaa)) (q (w 0x1b5c1888b2f110d 0x97c07987550e7a 0x5be1b986fe81e7 0x84636b8b890f5d) (w 0x1d5212fc08b0f1d 0xa8433842118422 0x25d60e182e2923f 0xac609182b10655))))))) (q (q (q (q (q (q (w 0x2d4e12d815b05d1 0x2d4c0e481c30999 0xcac19281250696 0x2762158c2ab0562) (w 0x6fc32085ef0386 0x146c583834909be 0x80c26086fd0f46 0x1b5c15982b1040a)) (q (w 0xd2410587a88693 0x2b244e482b30562 0x3cc391873d0f5a 0xac63d786d70eaa) (w 0x1a4a1a4c12316fd 0x17a226fc8050622 0xd2c0e481c30692 0xcac19282ab16a6))) (q (q (w 0x137c12989d88557 0x1e8415882b30556 0x1cf437e87a30efe 0x1d543d780f30e46) (w 0x2ea2158c6d70422 0x70c43f40ed81da 0xd2e10282090392 0x1c8c3aa89410e79)) (q (w 0x27643aa44df81e6 0x9341c249c98e7a 0x16345dc8590960f 0x181432981bf16a7) (w 0xb8a5aec5e90bde 0x2c1e1598325160e 0x165c5bfc0c30871 0x165e319858d0b22)))) (q (q (q (w 0x2e843fa89a30a49 0x17ac0818189009e 0xcac1a480c101f6 0x19342cb81bf0416) (w 0x17a42f785f90c0a 0x27644ba81c90356 0x1dfc4a082b305ca 0x1c8c39e86fd0f46)) (q (w 0x1e8415885c501e6 0x1d545c6833f0682 0x2d42319c7ad0ed6 0x22a24d1c58f0b26) (w 0x22a60278525095a 0x22a42f580c71345 0x2d4c0df820b0656 0x17a42f786050ca6))) (q (q (w 0x27640e481c30356 0x1e8c3bf89410566 0xd0419e85c50dfa 0x16cc1a186b7067e) (w 0x1d543b58b8d0c66 0xac407987230e7a 0x1adc08e86d68c0b 0x268e0ad86d68c67)) (q (w 0x16320b7c36f02dd 0x18fc0d581bf0b32 0x17ac09186d696a3 0x8144ec81c916a2) (w 0x2c9c19289750412 0x1dfc4a082b31086 0x1cf43aa86fd0f46 0x25d63d680f30e46))))) (q (q (q (q (w 0x2e25c4c26904b1 0x28043c74b8d8326 0x1ea4101853707b2 0x2c9c19282e91346) (w 0x72c26382b31086 0x23a43d5873d09ba 0x2e861b98b0e972f 0x2e842ed8555161d)) (q (w 0x1ea4260858d0b26 0x13b429c89e4961f 0x7041268b0f0a66 0x1ea4192820313b2) (w 0x2e5c3d382b3164e 0x3cc391873d0eaa 0xac44ba88e90f56 0x1ada126c7a10c0a))) (q (q (w 0x832454c1211152 0x190407d85ef0596 0x165c2f581bf024a 0x95c1198b510bf2) (w 0x1e8c3bf89a30182 0xc84159832b0dfa 0x3ee159832b0a36 0x16e42c784770871)) (q (w 0x8cc31a85e90596 0x3043fe85ed0bc6 0x1e8c3bf88871346 0x1ea445482b30dfa) (w 0xacc19e832b01f6 0x19042cc85ee81f7 0x165c06181bf0b1e 0x58c36b459796a2)))) (q (q (q (w 0x94c5a885eb0b2e 0x82c10482050646 0x7240e182b301f6 0x1e8c3bf87ad1392) (w 0x1c8c39e87550dfa 0x9343d082b101e6 0xc4459740fb89be 0x1cf419583210dae)) (q (w 0x30c443425396c2 0x163c0df86410bda 0x8145ae82cb0b1a 0x70c129820b0412) (w 0x1dfc5b082e30392 0x1cf43aa86fd0f46 0x137c2d9824d0b8a 0xac407d80f30e46))) (q (q (w 0x15342bf40f38c0a 0x81659786d681f7 0x1bfa104c2930afd 0x1bfa126c2f90606) (w 0x90c29a42538a2a 0x156c4d043238472 0x251a26fc57f0b02 0x137e26f8597884e)) (q (w 0x17e614f82990dfd 0x2e1a302c345126d 0x5e436b4635868a 0x22a616a85da8c83) (w 0x22a24a3c28d13b9 0x198c47348a985b2 0x1e843d68a8b12eb 0x13d446385e09343)))))) (q (q (q (q (q (w 0x1bfc5de857d130a 0x1adc13489a105ee 0x251c5c383430716 0x1eb407987a10eaa) (w 0x2992463c7ab0dae 0x231c3b54947930a 0x1b2435b48c78422 0x15f44c285bf0bc2)) (q (w 0xbe41268b85177a 0x231c3d580f30eaa 0x1bfa463c2110ed6 0x272617b89a38602) (w 0xb5417b8a9b0bb9 0x27763d080f305b2 0x9e419f85ef0b09 0xe2c1c385bb04fa))) (q (q (w 0x1e8c3bf87a709ee 0x17143d087550dfa 0x12fa2c2c7ad0a36 0x1bfc1808a8b16ee) (w 0x78c130821713ba 0x3cc45287a10b0a 0x277607e880e8b0b 0x3cc53681e3158d)) (q (w 0xcfc5dd802493cb 0xe1c261827d04f2 0x1bf43d187a70716 0x1d543d680f305be) (w 0x1dac2c287a913ca 0x1c8c46385650422 0x16164528260804b 0x85c29984c703c6)))) (q (q (q (w 0x2796079824d0aaa 0x177c54dc4950979 0x148c29c8569158f 0xcf43298b53063e) (w 0xe2c1c389a51202 0x171437e87a30986 0x1ea43d387550b66 0x194e2628b78863f)) (q (w 0xc7c0f188a504ca 0x231c01289e501e6 0x8443b587a10e46 0x1bfc1208ada804b) (w 0xc7e2a688a903fa 0xc7c4c28a7314c9 0x1eaa18fc7a50a9a 0xc7e18f88c78fea))) (q (q (w 0x92455c4291155 0xc7e3b58211063e 0x18824b9c9730a95 0x13843c7843f076a) (w 0x13d421383af0c92 0x15fc4c286710a96 0x9a4138826b0afa 0x149c29c83ed0716)) (q (w 0x1dfc2b284c30b7a 0x82c2e287a50f46 0x1ea446387550f4e 0x149c1f6854a8c93) (w 0x13042de49e58b7a 0x7742be84ed0a72 0x10a42c04b0f8a1a 0x18cc3aa4b538a16))))) (q (q (q (q (w 0x63406e814c8c67 0x45c3198bad095e 0x1e9458783290dfe 0x2d4c3aa820b01e6) (w 0x2d7617b80f2961f 0xcf45d686330651 0x6340a74b618eaa 0x45c319806b095e)) (q (w 0x82c3d28329161e 0x16ba319cb530eaa 0x1ac2f0815308a6 0x6345ae86ff0ab2) (w 0x18cc1a186b7095e 0x13144d088fb16c2 0x9a4138867116a6 0x82c07987a50716))) (q (q (w 0x231c32487550f52 0x94108876b063e 0x1adc11c8bb0863f 0x17c19e83430446) (w 0x131c44a85310712 0x88e2a687550f4a 0x261433884270e65 0x88c134827101f6)) (q (w 0x88e12587a50a9a 0x9541f681c512e5 0xcfc26185bd0a4e 0x1bf43d183890682) (w 0x1d5410585650b8a 0xfb4326854a8683 0xabc2de85270bde 0x1bf43d184c3164e)))) (q (q (q (w 0x1d5410585650b8a 0x114e1a0826b04da 0x17bc32684c313c9 0x9b41358453067e) (w 0x88c3d4820b0682 0x1d5437e87a30f4e 0x932111c5650b8a 0x291c2088ac70482)) (q (w 0x88c284854d100e 0x260c48c434181e6 0x245c27586ff0ab2 0x142417c8341098a) (w 0x231c07987a10446 0x943b58211063e 0x8462d38a4e804b 0x25b2111c5551449))) (q (q (w 0x25141d7431f9156 0x1e8432080248683 0x841a440258ed6 0x22c12d815f02c2) (w 0x18645ad86fe8043 0x3cc01282f505f6 0x152e524873a88a7 0xcda2d7c07b1279)) (q (w 0xaa4171461994e6 0x9940e086190c67 0x193652487688c93 0x1926099854b0c92) (w 0x1b52455c53d066d 0x12fc20d873b127a 0x106c3ce48fb80e2 0x21ac49e86d0922f)))))))) (q (q (q (q (q (q (q (w 0x152e2a5894593de 0x1936134838b0c99 0x25aa4b6c07b0f39 0xaa430c496b843a) (w 0x23e417281171307 0x594333865f01ee 0x23ec32449a18cd6 0x19342a581590c93)) (q (w 0x23ee0e08b448a97 0x229403c886504ca 0x20a4372893d00e2 0x1c722a5c54b08de) (w 0x11bc4a2864d0c92 0x6642a587790e6e 0x18622a5c9a102ca 0x204c2dc464985d6))) (q (q (w 0x4cc32482610426 0x562324c165114a 0x594324864d90d6 0x68c17946498332) (w 0x2b8c00680070016 0x1926237864890cb 0x84c4a2c13315e5 0x279611e81509343)) (q (w 0x26843264b0f95e6 0x59432487c9158a 0xd9c58746498332 0x28a4587c1330c9b) (w 0x19260cc86490ee2 0x12ec25e846f122d 0xc040868648922f 0x662324c54b05ee)))) (q (q (q (w 0x192433b8865161e 0x4342a5830105ee 0x8ec1bf454b8216 0x5821bfc3370676) (w 0x17ec093464980e2 0x22c3ce4b0f8002 0x2d763a586e5127a 0x91c5b0c23f0671)) (q (w 0x2e8642a8624972f 0xdfa5d4c46f11ad 0x45c1548bad90f6 0x2ee607b815d05ca) (w 0x1f7c14c8b970afd 0x12fc208879f0832 0x17b4040815e9777 0x12743cf84170c4a))) (q (q (w 0x3bc25d84bf0932 0x2eec08b815d01ea 0x1d3418082f710ca 0x1c5436286e71772) (w 0x2ea43c687cb0f9a 0x2374361471588de 0x42c38a87790fc2 0x5942a5818d1773)) (q (w 0x260c49086d88a97 0x260e3b6873f0266 0xd9c5ddc3011661 0x2cc25dec33706c6) (w 0x1ecc08683010c9a 0x260c0998bbd0572 0x19360cc854b02ca 0x1ef43b688dd0d71))))) (q (q (q (q (w 0x152c326818d177b 0x2b3c333454b82ca 0xe5c1cd84648c9b 0x9441328158959f) (w 0x2efe13480710382 0xb025e1c5150b01 0x9c412b4bc581b6 0x84c0ac88d3178f)) (q (w 0x2f2613d838a91a7 0x2dac5e5c351070d 0x12fc25e846d179b 0x1b1c5e486d50836) (w 0x197c0b286db0da6 0xeac0374bcf831a 0x54411e80530d52 0x2e1a029ca730672))) (q (q (w 0x14c19b8bd1867a 0xce2029c1650266 0x28541b3813313ca 0xc2c189810d00a6) (w 0xd62029c18d0a96 0x255c3a6410d8c06 0x180e182854a86b3 0x1ab2445c3b71115)) (q (w 0x45c1c3835511f2 0x5941ac805302ca 0x255e46e86a486b3 0x14c0b283590dce) (w 0x2040438b0e86b3 0x2bd610f8af493cb 0x2e1a5e9c2a91241 0x2f5e3568bd586aa)))) (q (q (q (w 0x152c185837f17a6 0x255a5ecc35900a6 0x2f64029895782ca 0x2f6e24f86a497b3) (w 0x2f7612382410141 0xdfc15489210dcd 0x22c49e4bdf8616 0x2f8e236846297c3)) (q (w 0x2f7c3a64be58766 0x14c2a5835917b2 0xd6614c84de80a7 0x14e2a5830500a5) (w 0x1da42a5c07b02c1 0x1b44335873701ee 0x6645ecc165031a 0x564504816097bf))) (q (q (w 0x11a430f4be78da2 0x46c08c80870826 0x5740b084bd0976 0x1dbc0b2876917ca) (w 0x1ac424f87670dea 0x2f6436880f70ef6 0x14e30180530e6e 0x46607b854b0f21)) (q (w 0x19cc39f81650db2 0x27cc3c84bd980a6 0x1ae40b288dc97d3 0x1db45ec818d0f7a) (w 0x12ea029c60300a6 0x11bc33e460388de 0x244a48bc9170976 0x244a5ecc6c31546)))))) (q (q (q (q (q (w 0x2f6424f87e103a2 0x63c0b28917922e 0x12ea5ecc3110326 0x106433d4beb9052) (w 0x1032458c8b10cde 0x2fb625f816108b6 0x19ca5f7cbd900a5 0x46636c873f0232)) (q (w 0x139c1ec82031205 0x72c1db8b4304b6 0x64c5f781189207 0x14c17e816500a6) (w 0x56403c8bc680a7 0x2f1e28884f080f3 0xcda5f7c6030dc9 0x122a5f8c147028a))) (q (q (w 0x80c5e9866711a6 0x2f7c0a381450672 0xc4c18580530332 0x2f4c5eb873691a7) (w 0x2f5c490874c97af 0x234e15488d3031a 0x234c5f8848f06fd 0x2faa469c0530616)) (q (w 0x14c24a81651242 0x2eb2469c8d30552 0x1b9a5d6cbf1091e 0x1b444ab86d1179e) (w 0x14c5d688d30dce 0x1e24abc30511a7 0x1f2433e8ac51342 0x59430182030572)))) (q (q (q (w 0x51c19c818d092a 0x255c1808053028a 0x180c3bc407991a6 0x14c24a816500f2) (w 0x5945dc407992ae 0x2eb44ab80790332 0x255c5f7407980a6 0x14c03c849502ca)) (q (w 0x260c5de407997b2 0x1c920a2c07902ca 0xc0459889a110d6 0x1ecc0b2818d0ce6) (w 0x51415c8bbd0eda 0x14c5d6807902ca 0x64c17e811880a7 0x14e0b2807900a6))) (q (q (w 0x1a3a03cc0cf0581 0xa14131411988e2 0x1b41d741458426 0x2cbc0758682828f) (w 0x96c13681d491a7 0x13c0268b4304ae 0x57c3128b0f0c22 0x12fc24b849b082e)) (q (w 0x22c07a80ef0976 0x3a44f9461193e6 0xa2c0eb826492af 0x26860058b1a9307) (w 0x8940a8855300dd 0xb0411f800901b6 0xc4c354406f8bbe 0x1b8a58dc4db0616))))) (q (q (q (q (w 0x15642bf4bad9692 0x2f3e0e582589773 0x2f7e2ed82d31449 0x2fae3ee854d0fb1) (w 0x2fbe1c58bbf02c1 0x2fc618082f710c9 0x176a56ec36915b9 0x176a5f9c36505b2)) (q (w 0x1bc19b4bf59326 0x12b41b581330456 0x8d2037c199135a 0x26fa5fbc1b9047e) (w 0x169c1608009044a 0x124a5fccbf7149e 0x157c16083fb01b2 0xda41b2832f0bae))) (q (q (w 0xedc54140d997f2 0x267c58d455f8396 0x3642ab855917f3 0x2fe25fdc4d900a6) (w 0x13645fd85550aa6 0x242405a4bf980a6 0x208c11c823d0086 0xda42ef8339092a)) (q (w 0x2c6a5fdc1bb016b 0x4d404c8bfb0226 0x29d416080050012 0x14c037816517f2) (w 0x2b4e56983348227 0x2fe63cd8be10e91 0x2fee56e8bd115a5 0x123c11583131341)))) (q (q (q (w 0x2b7426c8335066e 0xcf45a48bf897fb 0x5945fd854d17fa 0x2fee089805302b2) (w 0x15f22bac5750bbd 0x122a5fec515053e 0x2ff458e8bff97c2 0x14ca5fecb4917f2)) (q (w 0x2ff2600c1a91342 0x29d42ba833d06d2 0x1bc0b2811317f6 0x2632089c05302b2) (w 0x2f8439b498d86d2 0x5940898bfb8ed2 0x2d344f9411382b2 0x59408987910e7e))) (q (q (w 0xda45fb411382b2 0x267c2a980d897fb 0x1b745fe8b1b05ae 0x2d636e80b481b3) (w 0x119c2a9c9f50dc5 0x26405a8b1b05ae 0xb040028009026a 0x1b540b280d914ea)) (q (w 0x3661398910816b 0x14e456e82d70dc6 0xda416b8bac9223 0x2d44888575067a) (w 0x44c36c86d10daa 0x564029816500de 0x2d61b48b6080df 0x44e138807d04ad))))))) (q (q (q (q (q (q (w 0x2d419c8239128d 0xda456b4b1b86d2 0x2c6c5d6c48f16c3 0x301605a8a249807) (w 0x30260dc8c0786d2 0x124c02f852d0449 0xcdc2ef84c9016a 0x12b41b581330bba)) (q (w 0x2fbc17340b5935a 0x1b5439d852d81ee 0x302e2188b5c97df 0x302a606ca730bb9) (w 0x1b8a44cc48f1132 0x1d22605c7f51242 0xcdc1548c0b0fea 0x1b9244cc89914e6))) (q (q (w 0x302e0ac874b17c2 0x227e2dc889f0975 0xcc42ee88eb0581 0x124a607c48f026a) (w 0x17c4dc85dd0992 0x11bc6078339044a 0x45c0af44c995a6 0x104c24c8ba0981f)) (q (w 0x13225d0c4bf0976 0x15642a68c0b14e6 0x13260ac8bef1132 0x22662378a7317e9) (w 0x2d725fac4110fd5 0x5640b284c91132 0x13245fd86d08993 0x1cfa264c15902ca)))) (q (q (q (w 0x1b6444cc79117c2 0x14c0b2806f0992 0x22c607406f82b2 0x2fee20c8bec8993) (w 0x1aa2605c30500dd 0x301641a8337180a 0xc0417b886506d2 0x304e237897e9823)) (q (w 0x1f7460ac46f113d 0x1fd42188778982f 0x15bc3da4c19982e 0x30643b687bb0f72) (w 0x2b7417584c5156e 0x2d840f385930a72 0x219424785dd0bbe 0x28a22b7c835180a))) (q (q (w 0x15bc19e8369070e 0x302c085830105ee 0x14c0b2815900de 0x9cc26f87aa80df) (w 0x1ebc46e86b68217 0xd543ef4c0b8ed6 0x268419d4c198d82 0x21ac3384c1b8d52)) (q (w 0x307e0b2876b183b 0x302a610c15900de 0x1bc0b28c1f031a 0x300c37f4c1f82b2) (w 0x300e3d2830b0626 0x287c0a0c14102bd 0x308e139808b0712 0x1b5c35b8c030f56))))) (q (q (q (q (w 0xf8a612c76b0f1e 0x2ecc5b04c278436 0x8d2614c5590532 0x17a40768047044a) (w 0x8d656982a905ca 0x153411a834f070d 0x1bf439e8c230f56 0xe2c13587a30efe)) (q (w 0x251c37f81ed02b2 0x308c3d58c290bf2 0xce211ac1590f4a 0x3b42478047044a) (w 0xaa416982e50bba 0x251c2f4854d15a6 0x8d4134826d058a 0x1eac614838b04d6))) (q (q (w 0x1e943d1877f1846 0x8960ac873d0dfa 0x8d624e84990c49 0x1b5c35b8a730449) (w 0x8963d0876b0f1e 0x89224cc34f0bdd 0x59460f8c21031a 0x23743d74c1f80de)) (q (w 0x63435b876b02ca 0xcf429c8ac69847 0x1eac20c8b4901b2 0x1dac3c78c231806) (w 0x1bc0ac81650f42 0xd5458240d99842 0xe82563c7ad0f5e 0x12f423b847b0826)))) (q (q (q (w 0x1dfc1a789a70976 0x2e1c0ac86fd0f46 0x63435b81650716 0x22c0a04b058dae) (w 0xb644d141418712 0xd944d14c038bba 0x9cc3d58c291806 0x2b1c58284950282)) (q (w 0x30840c686b70dae 0x1e843b5878f0f5a 0x56460f81650f4a 0x2892037c0d900de) (w 0xd1459f40d997e6 0x1d4c337879f0283 0x2c1649e87349347 0x2f8433381410e99))) (q (q (w 0x944f789a3160a 0x268e4f7893c8283 0x1cec582c64d17d9 0x1cfa59fc9ef1346) (w 0x5944d1cb3f1346 0x8bc12c4b3f804a 0x12fc19f8bc904ae 0x197c20d82710712)) (q (w 0x27bc36386db0daa 0x2cfc36781650206 0x2cfc36c806f02b2 0x1aba117c06f02b2) (w 0xe1a59fc76511ba 0x1b3a59fcb3f10a2 0x2fce39a875317c2 0x27cc601c9fb02b9)))))) (q (q (q (q (q (w 0x29f416b4c1f81ee 0x308613482730dc6 0x307c35283430712 0x308e08e815e983f) (w 0x1d4a615c6ad0116 0x2fba616c0f713e6 0x1cd25f7c0f713e6 0x945f7873b1856)) (q (w 0x1a9436486ce97df 0x594117818d17de 0x1b42117c06f02b2 0x1da420d807d17da) (w 0x94335815902ca 0x2fbe037822f0eda 0x1b44615c11d11f1 0x1d3c5f7818d0d62))) (q (q (w 0x940b2822f0e6e 0x11a4312422f80de 0x105c20987131742 0x1bc438d8bed0236) (w 0x1b3c04587590ea2 0x105c11a411b82b2 0x1c6e42a87eb0976 0x2fb25d0c20b0655)) (q (w 0xe241a2879f03a2 0x8be182822e97df 0x2b5a617c9ab0d49 0xa6453e4ad786f2) (w 0x308c35c4c3185ae 0x106c3f54c33831a 0x22c38d4c358cd2 0x1c6c3574c3788de)))) (q (q (q (w 0x11bc0458c35031a 0x1bc43a887590ea6 0x30d601281650ec6 0x2fb25f7c9ef17dd) (w 0x19f43ce8c398836 0xcf42ee85930862 0x2fbc256838913de 0xcf444f4bef82ca)) (q (w 0x120c33f8c3b970e 0x2fbc138867d08de 0x30d401281650332 0x6660378159045e) (w 0x1b0a5f7c95d0f3d 0xcf44288343182a 0x305661186c290a3 0x134e26984cf0b69))) (q (q (w 0x6640c68851170d 0x940ac8165186a 0x19ca0ccc22f00de 0xd0c35c818d10d6) (w 0x21460b2838902ca 0x21441388c330ce5 0x6643ab87910116 0x666037815902ca)) (q (w 0x1b9432f846f1491 0x8bc0cc86d502ca 0x30ba117c06f004a 0x1b3c0b2822f031a) (w 0x1a92117c06f0332 0x9c432f818d0d92 0x5640b286cf045e 0x66436c819900de))))) (q (w 0x59461c866a8333 0x308c358422f8eda 0x1da4504822f031a 0x1d3c012815902ca) (w 0x664368806f0332 0x3ec4c289ce80df 0xccc54d0a6a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,5354796319609718360676985978626062),(13,1012659133566734209357168435218),(16,7890052950296159836133268434190367),(18,12886425686),(25,96768768532615),(27,8560329705972183711912),(37,2150190459932258264771172367613983),(40,2535581006945450578930107907694606),(41,1135009921240342615),(46,129207784136843),(55,105564794527897),(60,100067639189653),(70,1582191371073917348503010435743750),(74,11678122127),(75,9150670557827942441133),(80,1121528814205984944),(90,1139547057717362845),(100,1522280452303011924),(102,8117414157133615882380),(105,98416425255046),(108,1139547061005811899),(118,117570471175457090184601610),(121,12483739734),(125,1139543212648169648),(133,41376846283134914901278453698270732335),(134,2515266397298923014271456770277404),(137,355820107844632593),(140,7084234324780115484736),(141,460566286466374905533410050077),(160,5111642645317072408337439112036383),(162,842269349196734606),(163,8412670170694258139277),(172,1425454),(183,1139516821281767510),(192,564555065922452715531917860897),(204,9335137998011658223760),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124806650757288),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194620672491619),(232,1134986279256858705),(233,10847144907794660253702),(234,10847144912192706764806),(236,56523923687580200839815198),(243,1139539913106481325),(244,819750800968704134),(245,1035927981128999046),(258,100065759379479),(259,2170465435547780508135207559380998),(260,1085497266528444561),(262,66528238903321),(263,10994520702001000833034),(264,76473745650166568704188588),(273,9335169523209855205549),(274,5131925055222955668823066834288672),(275,1053944578930204810),(277,1139547609687875765),(282,123314123386407213708361757),(283,2271899778577775247328590166507581),(294,136901479989334),(297,9187564044322738634838),(303,47282154364943),(311,544997684566941737),(341,20771215838525594552040946039781605407),(344,138550948839510),(352,100067639189650),(353,102266662445202),(363,1139547611097038878),(399,626470506366937860168507170961),(400,274752016553828374),(401,129206173704365),(409,56826413423925238221193362),(416,4624934144912462768721202051760281),(420,117570471193471488694116358),(421,2028404386284037923464322595741730),(424,123617277192009961460531234),(425,1139539910891790493),(428,9187564041576107057297),(447,76169411027718040785748122),(464,14942313105852063088706),(483,1139543210903052318),(486,127008761258150),(490,9335137998015148269772),(495,1486230763086635018),(496,9664208929),(497,846779546498138282),(498,129207784259723),(510,125359158403281),(512,139104597278901),(514,9298280534815652061385),(522,563012082808250445),(535,139104932823221),(536,66528238903383),(540,1522263958689046546),(548,127558852821209),(551,16644776141),(553,837757502158413910),(555,1139539913106604205),(576,129207783759947),(577,68723839295520),(578,1085481872359006368),(580,16644776088),(581,819754099772031030),(588,1012665177679282903948303024157),(592,247617025508219547944967749660),(593,307039356319737415769300418588),(597,125359158263965),(599,1139536064882999453),(610,1917155),(611,1884387),(612,698101376106102815),(614,29922832695026112912244742),(617,8121000024),(621,16711983320),(623,75264524628591469214933137),(637,842273746773524627),(638,1121528813869989969),(641,13282160193960348811304),(642,842273747780214938),(643,891353100192596835057327996998),(651,1117020816129196200),(652,1117024664621220008),(660,16443482301),(662,391848905400385567),(670,85214298890262),(675,2535600816102142132265419658395682),(676,1085497266327126161),(677,355801964828868625),(681,8854874052928253198366),(686,1139531665762648237),(687,3948067150369521066031),(688,1135037413930541228),(689,9298240006267967209642),(693,4464621025927824416800),(695,2821381859627394853248381183395807413605359648),(698,1139540460714811570),(706,788223404418801696),(715,1085492868750647441),(721,13724936103172250435636),(725,9335156008563756302517),(726,1117027413601517748),(727,3210089283434741751825),(728,1139539913106366621),(734,486447590205251631),(752,9335151509361906786461),(753,14351864145614343323654),(754,68727597580338),(755,14499438098204019736582),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(761,14295900304),(762,3350793),(763,1134992876326101023),(764,1085466478122246230),(767,3318043),(768,3350811),(769,544988887400505376),(770,797205857883873312),(771,3186983),(772,846779546028261515),(773,3252563),(776,766322608178110798947310985011601442479918636599429292060),(778,3285291),(780,842270997188452384),(781,544997684500291654),(782,80273610948638),(783,2028448957264014187361744988487686),(784,14647165200672710262850),(785,1121528813870399705),(786,15052993570294320398402),(787,9334899240155627520048),(789,3285323),(791,3187027),(792,3252585),(793,12012937254),(794,563003284097818655),(795,136905372827817),(796,563016481458970716),(797,1035908187906162790),(798,1080944184179867760),(800,53332085841953),(802,702641815480746012),(804,78617229123606),(805,1085473625619144864),(806,819734303528853558),(807,1116972981198831736),(809,128658363957391),(810,1053941280395296874),(811,1139516821147582617),(812,391845605254864921),(817,114905475383328),(818,1139547611097555113),(835,810742502202212376),(836,132506721845329),(846,1053925882802675799),(852,1026919683100868776),(853,9187523510829667696793),(868,35738087587869),(884,8892393620597372199057),(885,247715573772009497),(887,869298642199461942),(889,837768498281513018),(891,864771402066083904),(893,80273610948686),(895,98967590600790),(897,80273610948704),(900,1053937981860438171),(901,8633918497494601515146),(903,4612194984016132972623),(905,1012661248707141040763291418634),(906,343036531121401688574097980154725333131296),(907,1135006073687965820),(909,1115169304108169200084677881592457054593982478),(915,53199119357155448965939336),(916,1139544862318100653),(918,1085496716772614289),(921,9335174027361922941128),(1009,508960089509019718),(1010,1135044011470029001),(1011,1117019159009239136),(1012,1117024659184681049),(1013,436897547735801887),(1014,544999334170386520),(1015,1080943081916342302),(1016,100617260703894),(1017,1058448728514674830),(1018,62126769430560),(1019,8855139778499468304443),(1020,1058439924568932382),(1021,6752310054181652938822),(1022,481917598943272974),(1023,8892199938323725557814),(1024,68723839295536),(1025,247715573772001294),(1026,436879402505281550),(1027,1139543212648366288),(1028,1044962122311065775),(1029,851266649557827642),(1030,136904701657257),(1031,80273610948694),(1032,851266649558089786),(1033,9298276004824792498293),(1034,563012083009781840),(1035,1139531664957218976),(1036,16980418780),(1037,869289846577012881),(1038,869298093920985248),(1039,1139516820342284448),(1040,1040432131183337622),(1041,139103523545288),(1042,136345415245854),(1043,32439284318230),(1044,136351656386614),(1045,7121294490094010843182),(1046,1135013220513423484),(1047,869298644481941628),(1048,14315123807345938333762),(1049,76472675500278829288685715),(1050,16980418748),(1051,869297543963680892),(1052,103366643826845),(1053,103366643761291),(1054,1139516821147631770),(1055,1139516821147566234),(1056,1058448728581857446),(1057,32989308706842),(1058,9298280537558256320614),(1059,1121524407836917846),(1060,130303873360038),(1061,1085473625686253728),(1062,1044962120432017583),(1063,1040432130981970062),(1065,562985690770702365),(1066,1012661248707141040763291541518),(1067,544997684231585830),(1068,47833453682707),(1069,128649773473822),(1070,128649773473888),(1071,74962293209726508034556072),(1072,134702658117778),(1073,132505715417264),(1074,68915671624575129729958038),(1075,129206173802669),(1076,136351657074840),(1077,35737282281489),(1078,6494024117452704669832),(1079,132506721296433),(1080,9298244509314483323049),(1081,68727597662268),(1082,864788446912544912),(1083,1135011022429847708),(1084,5111781311226231937892171847663784),(1085,12550840474),(1086,98967926177878),(1087,16616688732438838669006218255830958086),(1088,2028404384168011861222355525255174),(1089,138555109056542),(1090,8633913992245169733770),(1091,3959873558),(1092,9150422825756194070571),(1093,3800470679781707800623),(1094,563013732344274973),(1095,765696605491224627),(1096,130300517449788),(1097,1085497266260017296),(1098,1139543212648317098),(1099,102261024284723),(1100,6715047236226414542879),(1101,1139544862318485724),(1102,139102986403957),(1103,9334899244553942532128),(1104,8855491064220957352039),(1105,842270998598623371),(1106,11878801440),(1107,788222854663643278),(1108,16980476085),(1109,6936818042703792300054),(1110,1044962122311188519),(1111,132506722107441),(1112,131951059804241),(1113,138546586230862),(1114,15637356632),(1115,1085481871217729624),(1116,1139544860908855483),(1117,563012083009683516),(1118,563012083009585200),(1119,1085497268139172013),(1120,7084401006900703273116),(1121,83015275634702),(1122,68727597621273),(1123,1080911193931374624),(1124,106115020226720),(1125,74960522106096258303393944),(1126,1135044010866049236),(1127,508960090112655377),(1128,136905573990569),(1129,819738700904062999),(1130,391830761847865369),(1131,8389599320),(1132,3209999198797743497241),(1133,1139544860908822701),(1134,68723839074333),(1135,1085497268072095913),(1136,563012083009732682),(1137,1121528813870252208),(1138,132502963167313),(1139,8892267458776856535072),(1140,139104932995265),(1141,134702725243050),(1142,355801964828901393),(1143,265729972281516054),(1144,355810211233259546),(1145,508966138433773641),(1146,119303521927200),(1147,508966138500882511),(1148,391843406298734618),(1149,91815059841055),(1150,436897547668758560),(1151,563003285641101341),(1152,123616834470152191827386402),(1153,581862951514073089339585454094),(1154,9150269669832214708241),(1155,9187564043226314031257),(1156,114905475416096),(1157,436896997308817433),(1158,396364600662482975),(1159,436899747295928345),(1160,42041886273529376217333478202565582878),(1161,544988887064903712),(1162,1139547061341618381),(1163,76171476923422911161360416),(1164,127558852821192),(1165,1121530463808970968),(1166,106115557187614),(1167,1085473624947343376),(1168,47832447205407),(1169,103916064104594),(1170,869297544366366874),(1171,121502545150032),(1172,4169428084752130891850),(1173,1121528814205984976),(1174,1085497266527543328),(1175,810743601982406702),(1176,842273197286178962),(1177,508950193568358414),(1178,508950193568473105),(1179,97311141625888),(1180,76473708756678421285077164),(1181,1139540462862344379),(1182,391843406298734606),(1183,106114684551229),(1184,56628808704047),(1185,66498631687124958158471313),(1186,8412557571358597644445),(1187,9335137998564903846064),(1188,30239925461017),(1189,842269899086971035),(1190,14228807859),(1191,76473745654662473696542925),(1192,391830761847857166),(1193,7489887057315329925199),(1194,94015492808802),(1195,3210089279036695240729),(1196,1121528813870399688),(1197,1085496718383251629),(1198,562985691509030944),(1199,2535600817311215543840439949131810),(1200,106115489857585),(1201,846779546028163211),(1202,1139531664621674667),(1203,94011465785358),(1204,508960090381549647),(1205,846779546028187787),(1206,1116958680366063631),(1207,1058448728716075162),(1208,127008760471623),(1209,2515296122368525333366585419956258),(1210,8891875632415135768608),(1211,53330676514841),(1212,563013732679901276),(1213,1116992771535577142),(1214,1085473625686147217),(1215,463919145969901590),(1216,70729097265498520244568235),(1217,824254950418817166),(1218,132506990485680),(1219,123615100291544634567647238),(1220,1085495067505336465),(1221,68723839246368),(1222,1139539910891774106),(1223,117269494144196338226946082),(1224,51132592922694),(1225,16442663000),(1226,9335043359741414219808),(1227,563003285104230429),(1228,106114416058422),(1229,2150183031385328187778551494787138),(1230,837770147146154130),(1231,1121521666105114777),(1232,1026919682631098536),(1233,6715263409008528326687),(1234,35738087759904),(1235,122105197422654854925770786),(1236,102816485294234),(1237,292766414593589277),(1238,139100771664029),(1239,792729752825897095),(1240,1085463728873414798),(1241,1058449279075868826),(1242,1085463729074946190),(1243,1085463728604979342),(1244,121502545149984),(1245,1049465169229701263),(1246,1040428282691272873),(1247,103366643761299),(1248,1085497266528559277),(1249,7121262966551658831926),(1250,12886081569),(1251,702614870398582801),(1252,100616857919574),(1253,130299309342762),(1254,842273197621723275),(1255,114912589840528),(1256,1080994218401956011),(1257,788210208669253766),(1258,1085495065357689003),(1259,8523413684433464967302),(1260,3959873574),(1261,292766414593564689),(1262,6752197464743073595478),(1263,1139544862318485692),(1264,127008760782983),(1265,8389599336),(1266,1602473784304346536324238242103311),(1267,1121528813870399654),(1268,63778855903282),(1269,1121528814205796553),(1270,129207784546474),(1271,9664061455),(1272,463918595744325646),(1273,355810211233259542),(1274,508960090113040416),(1275,396364601467789343),(1276,10201538649),(1277,102265051004955),(1278,1085496717980573866),(1279,131956830978078),(1280,508960089509019662),(1281,7084058690442968703023),(1282,702614872546091038),(1283,562985691509047338),(1284,105557411618831),(1285,163425616307353245215308726278),(1286,1139516821147066461),(1287,8412584591307564245134),(1288,68915892971992665942253714),(1289,8412526042313250930856),(1290,98967590600734),(1291,846779546095444141),(1292,846779546497925266),(1293,842269349062525062),(1294,846779546095444138),(1295,508960090381475872),(1296,102814739316764),(1297,1139547060938694829),(1298,1139547061005811892),(1299,1135043453660233758),(1300,864790096045736000),(1301,9298244509318241452204),(1302,102816283992218),(1303,136352328212647),(1304,127008760971398),(1305,1035933472713662528),(1306,12550840490),(1307,11745444009),(1308,9334894774494990540970),(1309,6862977020473640075402),(1310,9335169526511208620205),(1311,1139539913509036205),(1312,842269349196808334),(1313,100617462005910),(1314,6863013050369096958087),(1315,1139543212648366256),(1316,436897547668422673),(1317,819711762869313590),(1318,1035927977034801206),(1319,9335151511563211866284),(1320,9335133471323024957615),(1321,1058470170803527855),(1322,1892581),(1323,129205167055017),(1324,103366643826835),(1325,623994626140594960057253593254),(1326,544997683828563985),(1327,1040455770549117063),(1328,15906709713),(1329,1085466478122491934),(1330,1139540463399272636),(1331,1139536063473492139),(1332,1085496717980590253),(1333,70729023428980979902275750),(1334,128655344132265),(1335,1085466478122246174),(1336,1121523315976298665),(1337,12684107808),(1338,1139547610761617589),(1339,544988886594748446),(1340,8633918499143869104299),(1341,8892398125847945208020),(1342,1139543208688459806),(1343,8597052032044659515422),(1344,53330676416537),(1345,58830784872486),(1346,9150404799260976144438),(1347,1117024664621293736),(1348,1085496714558021774),(1349,16644243545),(1350,563003285641371677),(1351,83569393999950),(1352,96768768655499),(1353,869298643206905886),(1354,136902151077918),(1355,128104850071694),(1356,9298280541963685331113),(1357,121502545084448),(1358,16711983256),(1359,6936818041062713122950),(1360,58830852251686),(1361,702640713217220636),(1362,72846414752945283790135462),(1363,68915892985501815422681256),(1364,468430991934480422),(1365,96768767614991),(1366,869295345074798638),(1367,16175112368),(1368,124806315221163),(1369,614091105974070521880817033383),(1370,792729752087707787),(1371,9150666051479267508390),(1372,9298276032309361516649),(1373,9334921799940508549150),(1374,91816402419815),(1375,8707921672960638042284),(1376,79172421288017),(1377,564555066033151200969620537478),(1378,1116991675178483832),(1379,9298275959189287739421),(1380,138546586230870),(1381,1058449279075877039),(1382,139104597016733),(1383,5839020054),(1384,68915893012529460567990440),(1385,8633923006042299809964),(1386,8892389116999019921579),(1387,1139543211641249949),(1388,68725718106141),(1389,9335169526508390088877),(1390,1139541010403442861),(1391,102816283967627),(1392,138555109974133),(1393,8412557571359201657000),(1394,68915413320611904489603206),(1395,1135039055613829232),(1396,66528239034471),(1397,124806315171975),(1398,123615100178952994481725446),(1399,508960090381090833),(1400,56630687883294),(1401,68915671624569631903293594),(1402,8670811983992216232071),(1403,103366643859626),(1404,9335169525961721348268),(1405,824254950485901447),(1406,851276548451647627),(1407,76473708756678421285077169),(1408,9298240006267967250602),(1409,563016477901570077),(1410,3691755103915579421615213154394126),(1411,292766965087789103),(1412,8671010152272834715817),(1413,47832447107097),(1414,1022419931495760042),(1415,163425615864559321056148537350),(1416,136904432869548),(1417,1139513522210095258),(1418,1121495274805731414),(1419,139104597278893),(1420,846779546028318867),(1421,9335137994164105748634),(1422,98967590600782),(1423,1035927975088218151),(1424,1139516821147631786),(1425,1121531013564825776),(1426,75264524642109965081100456),(1427,481918149437308975),(1428,481918149437349935),(1429,8892357580805304287377),(1430,8892141388229699272872),(1431,100065758928919),(1432,98967590600800),(1433,1139544861982597307),(1434,102264782405655),(1435,79167052046361),(1436,564555065922452710034360025104),(1437,1035926881885814886),(1438,53879425425427),(1439,1135009371148263456),(1440,355825057190502431),(1441,3800421135787424604191),(1442,47832447107103),(1443,265742616665235481),(1444,508942496047685664),(1445,35738154688537),(1446,6442901527),(1447,100062001061910),(1448,8194393093405079719267378466717730),(1449,1085494517279621265),(1450,869298093920878737),(1451,6936818045462236225706),(1452,136900741636174),(1453,869298093786661009),(1454,9150404781668655554592),(1455,1067480117562171565),(1456,1139543211641364653),(1457,47282154250255),(1458,138546586124374),(1459,122408351372412926619615298),(1460,68727597793340),(1461,123315045737123898500644930),(1462,544988886527975456),(1463,1010195646232350740450671951938),(1464,846779546430816403),(1465,10847144907794660253719),(1466,74962256293718159898493070),(1467,62128917233745),(1468,127008760971407),(1469,702630267856855126),(1470,477901983808778872989948846166),(1471,1522263958689046551),(1472,702608824829468699),(1473,623997044324487282614945054891),(1474,1085466478122491990),(1475,53330676514847),(1476,97309933486094),(1477,1116976276981809184),(1478,62871263855890825760325768),(1479,436899746691678225),(1480,47152719087885413358239761),(1481,91812912316438),(1482,1085473625686270112),(1483,130304678666394),(1484,869293695672983638),(1485,869291495643095126),(1486,96768768655375),(1487,869290945887281238),(1488,481917599077490714),(1489,136349643382900),(1490,4612194972466428485649),(1491,16617053857906804222980013733877866502),(1492,68727597703255),(1493,562982392370028573),(1494,1139543209426657435),(1495,9335137998015349260457),(1496,76473450448192904250106013),(1497,9335137998564904116400),(1498,96768767647783),(1499,864788441006047264),(1500,1139543210835968173),(1501,824257699399278688),(1502,1135012669683400736),(1503,3288653839),(1504,387327162220494865),(1505,1121528812326486185),(1506,6715425589180031508629),(1507,1121523314097201318),(1508,35736879628305),(1509,123617277192009960051195936),(1510,20771215915288153484462613427145424928),(1511,463901001410535438),(1512,103910358917151),(1513,98412129607711),(1514,563003284097589277),(1515,475423987815015499844589117471),(1516,9298028296398651007063),(1517,702630267856855070),(1518,1121528813870096557),(1519,1139547061005811891),(1520,3210089283435748392991),(1521,436896997510266902),(1522,436896997912944662),(1523,864786790261981206),(1524,432371404898557974),(1525,9335169524304802873450),(1526,29319661219454985995280398),(1527,9297510329658636632096),(1528,8412557571358731739286),(1529,6863008498384783138848),(1530,941305654340493343),(1531,8744603470484825596077),(1532,72542264296171570934841375),(1533,34155733464320174276730894),(1534,9335119957225272402093),(1535,3691844258268755495351785785393183),(1536,8707921674059747000488),(1537,6862891399844924219414),(1538,76473708522465401601589402),(1539,9335169496821039210650),(1540,1139547057717354650),(1541,1135012669683318816),(1542,1139544860907806752),(1543,85214298890254),(1544,626472621691776097465312419990),(1545,4464575989931483717654),(1546,74959156740722399237103630),(1547,626472622134502419797480497184),(1548,9298239962829606625341),(1549,8412557569709464420506),(1550,648565629703807008),(1551,42041886147250119677671129187749322784),(1552,9335173933341664993310),(1553,265729972281516046),(1554,42041886162114771870244725694570815520),(1555,8670816494189987397805),(1556,9335137994164105748625),(1557,3209999211442194341917),(1558,56218260606788100197449759),(1560,1139547611096817694),(1563,1349331213576525289590394841025884869175271453),(1565,76469022639588679740555295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067758,get4 s2067758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba117c9670671 0x14d60bc815910d6 0x17242e683f1046d 0xcd456e89a0846f) (w 0xfc45fb86a887e3 0xc2c0d445cd906a 0x259e2e685de90a3 0x14b256ec52b0989)) (q (w 0x1e3c39d852d82f2 0x303e0bc8c0e985f 0x53a619c2190671 0x1fd460c4c3580d6) (w 0x2b8c5894c19870e 0x26e40a74b138016 0x2c74237823b047a 0xc14180879d15e6))) (q (q (w 0x4cc28287950f1e 0x1c541b4856e9873 0x2fc418282f70f3a 0x15be3ca80ff0602) (w 0x1bee09b81350df5 0x11bc60388ff0f3d 0xc0417b879d163a 0x1ad42b786fb060a)) (q (w 0x14d4617878f1872 0x14d60bc815900de 0x5640458be11609 0x5e460e456f82f2) (w 0xce411e81488df7 0xd9c619423d86ce 0x5642b786fa960b 0x24843a4456f8a6a)))) (q (q (q (w 0x8e413984df0df7 0xce41c580df0552 0x6ec1b3823d066e 0x301e0bc8bff02f2) (w 0xe2c06f82390215 0x1bfc1b3823d0672 0x21ec1898c070f4a 0x42e099815902f2)) (q (w 0xd9c11e8bc5066d 0x5e45f04bc58266 0x1d344148610980f 0x301c3a086ed0e72) (w 0x4e40ac831d02f2 0xd02617c10b016a 0x160421484270956 0x5e41c582730f56))) (q (q (w 0x7f45e883418266 0xc5c61781b70402 0x1bc2b7810b10f6 0x42e29a813302b2) (w 0x9c433f8ba90cf9 0x2d40bc81590716 0x30be1a88b6a862f 0x5640bc83171839)) (q (w 0x2fb218bc10b060a 0x8f408780bb0822 0x30ce0ac808b00d6 0x30cc61ccba91589) (w 0x2614255814e9867 0x1c5c3ef806b172e 0x9a41398c330f9a 0x2d428281790716))))) (q (q (q (q (w 0x5e453981590266 0xf4425547cd8602 0x53c08780bb0682 0xd9c035823d0472) (w 0x1e9418086ff15e6 0x141418283170f9a 0x56403781330216 0x8ac4b3410b8a6a)) (q (w 0x8f60bc84c8821f 0xc5e003800d1671 0x2fe211ec23d02b1 0x2fec19b86a909be) (w 0xce4045848b0472 0xd941b48c1a8683 0x17145eb837e8993 0x43c25283408f9b))) (q (q (w 0xaa449087430e9a 0x303c3e68bd1066e 0x22c0bc830b0626 0x15bc085853502b2) (w 0x43c6128c0a821f 0x43e085815902f2 0x5621a0c2d30d51 0x20a438d456f980e)) (q (w 0x1d0437687390d5a 0x56404581790ade 0x43e087810b0a6a 0x43c60582251839) (w 0x43e085815902f2 0x8964c289cf0afd 0x245a2b7c305021d 0x2f543f0471b82f2)))) (q (q (q (w 0xbb438d87150d86 0x8f40bc82f706fe 0x14d4085810f0ade 0xbdc5398c048e2b) (w 0x15bc11e87150602 0x14d6087853502f2 0x27222b7c1790715 0x9c43d586711852)) (q (w 0xc14563856f04e6 0x43c29a87a50d6e 0x256a085c1590216 0x18d43cf410f8532) (w 0x30d229ac10b0ea6 0x14f45ac863586f2 0x1cec25689a301ee 0x5e40ac806f0a6a))) (q (q (w 0x8f429ac10b004a 0x5e45f087428e2b 0x5e4539814e8e37 0x120c3b047cd80d6) (w 0x287c1ac81790fbe 0x5e43e68495094e 0x2ffa1acc1590e36 0x1c541ac830b0626)) (q (w 0x5640bc806f0282 0x50608580250a6a 0x221a1acc1791345 0x1bcc245871581ee) (w 0xc2c11e86350626 0x14d40a084ad06b2 0x42c012815900de 0x8f623384be8283)))))) (q (q (q (q (q (w 0xd6625380df0295 0x129e1bc84b10ab9 0x2cfa0a0c3050281 0x307c39d44b182f2) (w 0x1ab229ac1790ea6 0x22c5f98c1f1846 0x5e40ac84b10a6a 0xc140a0810b004a)) (q (w 0x5e461687348283 0x2fbc5f0874c8963 0x281a29ac17912ba 0x1be43c9879f10fe) (w 0x22c03f824f0efa 0x584136826b010a 0x1fe29a817901ee 0x12c403f84830e99))) (q (q (w 0x1fe012817902b2 0x20a43a581791875 0x1fe03f80250a5a 0x1842042c3410bb9) (w 0x11bc16f8179151a 0x43416585b88683 0x1d443788179186e 0x9b4135846f0eb2)) (q (w 0x1d8c1a0856f070e 0x1bc43a887590ea6 0x2224010434182f2 0x263c3f0894717d6) (w 0x5e419e833f068a 0x1c443e387c90f16 0x56413987dd04d2 0xd043ce856f170e)))) (q (q (q (w 0x227c3cf402182b2 0x5e45c3833d068a 0x111c251433f88de 0x2fb425d85b90826) (w 0x1e343e58b6d08de 0xcf41a18345113e 0x2e1c045846f02f2 0x1fc1a08021067e)) (q (w 0x56408580250282 0x1fe27e840a8043 0x562085c50d0b01 0xc1401087a11132) (w 0x2cc20a0c0210f76 0x80c19c83670626 0x1fa19fc6b904ae 0x72c58787b5009e))) (q (q (w 0x2d143dc80c50392 0xcfc134827305ca 0x1e44185808b02c6 0x1e0438081590266) (w 0x5ac35c87bb063a 0x50439f87a101ee 0x843dd83050042 0x263c30381d480ff)) (q (w 0x13c4c5825b1686 0x2d458787bd009a 0x1e0438087b10272 0x1e4404585b3063a) (w 0x2ef20a0c15904da 0xe2c08b81411822 0x3d4077873f02be 0x22c4f980e1169a))))) (q (q (q (q (w 0x16cc3d981590f22 0x50601087a100fe 0x75619e8383045d 0xfcc22284730941) (w 0x165443985cb0b72 0x1ef40ea87810f62 0x1e4405a81330116 0x16cc0a0816b0d72)) (q (w 0x843d0815900fe 0xe14135887e80ff 0x49419081c90386 0x1ec41728163168a) (w 0x1cfc07b87810e02 0x26942f441418116 0x9b407a815f0692 0x1ec41c589f304d6))) (q (q (w 0x1e4404587810e02 0x843d0807f0eae 0xc140a041d582b2 0x1e4403f87570f42) (w 0x1ef2117c1590042 0x1eda190c7571002 0x80c10582490aa2 0x52408482f2867f)) (q (w 0x96c08b82a90382 0x1ac19f8329064a 0x22c18082f71662 0x45c0b1433f84d2) (w 0xebc2dd835908b6 0x104421384f5081a 0x91c2bf857d130a 0xc0417b8b3100d6)))) (q (q (q (w 0x9a413987b9067e 0xd1411787bb0642 0x50404587b30f7a 0x1e8403f87570f22) (w 0x1ae41f0806f02b2 0x8be01081d502d6 0xb643db85b11775 0xcf41c185dd0ffa)) (q (w 0xc860b586b902b2 0xcfc1bc83771775 0xc841c282730f72 0x504045822f095a) (w 0x1e8403f87570f22 0x1ae41f0806f02b2 0x8601081d502d6 0x214a03fc4191179))) (q (q (w 0x241c36f41418306 0x131403f855f0dc6 0x75636b86d50dc2 0xb0410d83130019) (w 0x4cc18583370672 0x8bc0a086a4845f 0x1b9c36686dd03aa 0x2ea437241418d9e)) (q (w 0x1b5c190c6e703ab 0x50601086cb0282 0x95410186330669 0x177c1608910867f) (w 0x28c21a0c48f026a 0xcdc26282c1000a 0x70436a830b0682 0xe2a160c1cb0dbe))))))) (q (q (q (q (q (q (w 0xb04258c0b5140a 0xc4c50a42c1867e 0xd04160898d067f 0x1b5436584b10616) (w 0xd0620c85728583 0x8436680210581 0x50601081410d9e 0x1b9c36b830503a9)) (q (w 0xb061808ae283ab 0x2d43528183113d 0x1b5c18286e508de 0x504367802103aa) (w 0x264c2ee41418042 0x13f624a84b50963 0x13142af8b250dbd 0x1b8c1348a990daa))) (q (q (w 0x14b636686e104e6 0x6e45e28bdb0971 0x13d42c08a2b0822 0x14b4372846f0b76) (w 0x9cc37182690dce 0x239425c452d8dae 0x14d644f84fd0b76 0x14b461086e508de)) (q (w 0x1b5c13986e304d2 0x1a940c188dc8a5b 0x8be37386dd045e 0x8ba2a4c54f0a91) (w 0x14b436b83210042 0x8be03780210d96 0x3ec2a6842914c9 0x1b8c32f852d045e)))) (q (q (q (w 0x9cc13486cf0dba 0x84365814104e2 0x72c554422f80de 0x8fc5fb83348a5b) (w 0x16ea2a7c57d1456 0xedc273455d88de 0x181e27a89e28adf 0x752308c3050641)) (q (w 0x2b4a0eac22f0042 0x362160c6dd0582 0x308453e82c10a9a 0x9cc13486cf0dc6) (w 0x1b2c0a0822f03aa 0xcf41c240d98042 0x75620d89f08283 0x1a94117c183070d))) (q (q (w 0xd9c1b18a148583 0xcf418982c10c67 0x1b5c36783210042 0x52a38dc0d90042) (w 0xd8c37f475187fa 0x1c00686448f1b 0xdac16046458016 0x84367833d0042)) (q (w 0x163206cc71b01b2 0x1c6e26088830552 0xe9406f84ab02a5 0xf84371806b09be) (w 0x20041c3826904e6 0x54e37383450dba 0xcfa255c52d0da9 0xc840a9833f8616))))) (q (q (q (q (w 0xd14160831d004a 0xacc5d041538dce 0x16c431a86e1022e 0x1b343fa83e1095a) (w 0x15642df857a8583 0xb0437183c70e52 0x60c4d542c1867e 0x308416086a5078f)) (q (w 0x11bc25684b08583 0x1b9418e80250a5b 0x1a940c186c88b63 0x1b2c0a982c10b62) (w 0x54e06c806f0042 0x2c003800d0c79 0x16c60c186b48583 0x22da3e5c30502a5))) (q (q (w 0x1f2c19047cd8822 0x36418e80250042 0xc1429686e48f97 0x1b8a1e3c3c70d4a) (w 0xf1c13482730a6a 0x1b2c18286e508de 0x36418e80250042 0x12aa0a9c7cb02a6)) (q (w 0x2f742be86df09ea 0x91c1c282730dc6 0x9419e833f0482 0x28aa19fc6cd063a) (w 0xc821e3c57d048e 0x184418e8025067e 0xc7401280210d96 0x50219fc15301b2)))) (q (q (q (w 0x1b2c19f81531842 0x2ca437044ab8042 0x9cc27a86e3148e 0x1b341c2855d04d2) (w 0xc0450a452d8dca 0x29f411786a506ee 0x50413482730dc6 0x1b2c255833d0a5a)) (q (w 0x36418e80250042 0x2afa06cc33f02a6 0x14ca0a9c5330476 0x36436c422f848e) (w 0x147c12d40218042 0x1da45048b431116 0x1c743b581cb0da2 0x240a06cc7730eea))) (q (q (w 0x1cdc36887691412 0x1c7406c876b0ee6 0x28a206cc0210e6e 0x275c279863503be) (w 0x45c1d884ad0616 0x27140b1840d0d62 0x28240378be702da 0x1b443b580f70e3a)) (q (w 0x241c3bb84190e6e 0x843b4876d01b2 0xdde1898a28867f 0x2e219fc4c5067d) (w 0x278401481c11712 0x28a2014c9d709e6 0x299431a85d905ba 0x12b40ef83d114c2)))))) (q (q (q (q (q (w 0x13cc2758029022e 0xec40b186b113ae 0x2f9c486816d138a 0x1c74504876d0ee2) (w 0x1cdc368876b01ee 0x106c014866a83bf 0x77a014c3b10822 0x1db43bc876b08de)) (q (w 0x364037833f098a 0x25c420641df8042 0x241c3bb8419102a 0x28243b480d90eda) (w 0x102a19fc0210e3a 0xa638e840f0052 0x100c21989270925 0x58c4868461022e))) (q (q (w 0xf643b580f708de 0x1bc19f87790052 0x36436887370eda 0x8438e8a090ed2) (w 0xf6424a8492867f 0x100e20584b907a3 0x77c3bd84c5067d 0x280a0efc0210eea)) (q (w 0x1da438e80290902 0x1ddc35584f5067f 0x3643b6806f120e 0x8438e8a0903be) (w 0x12ae21984928903 0x1424087830b06ed 0x2c3c0628b3c821f 0x103402783b9110e)))) (q (q (q (w 0x43c3bb84191402 0x24f40b1816d138a 0x1d9c37a876b01ee 0x28243b486d10eda) (w 0x36424084c10e3a 0x43e010873703be 0xb140d5823316d1 0x1dec21f8a290742)) (q (w 0x105c2a68a7b0a1a 0xcfc20687770826 0x13b427984f50762 0x95c12d81c10386) (w 0x14c41018539047e 0x1dbc01483d90a6e 0x1cdc38e87670dea 0x2e9c40540298ed2))) (q (q (w 0x1ac4201831f0826 0xee41d98433086a 0x11840b689c5022e 0x11bc49e8163121a) (w 0x1dc42a6876b01ee 0x1db43b386f50ede 0xc7e2e287790da2 0x118408b84330805)) (q (w 0x1dac07b846f02c6 0x1db418f87770832 0x1c7450487690da2 0x12dc11b431f8ef2) (w 0x45c1d984030832 0x24f421a8163121a 0x10cc3b580f708de 0xc7c3bd85950b16))))) (q (q (q (q (w 0x1d9c3b780290982 0x146c36887370eda 0x1de438e8a090ed2 0x364010806f021e) (w 0x10d430f402983be 0xf6c20b81cd00df 0x2164541845f07ba 0xedc2378b4313e2)) (q (w 0x43e182802881b3 0x54c0e6c48d0bbd 0x5b435841df8a62 0x156445f8728846f) (w 0x125446d84fc863f 0x1ddc20c8969097e 0x164c2dd84f5063e 0x235c514877b0b72))) (q (q (w 0x1dac237830105ee 0x1da43bc80290eda 0x1bda010c10f0042 0x8e44d04029825e) (w 0xc7e0b686ae821f 0x1e8219fc1cb1541 0x1edc39f87b50abe 0x25043e743778f22)) (q (w 0x3ca1d9c75f0e8e 0xb9c36783b981ee 0x3ca201c1cb13b2 0x1cec3a5808b01b2) (w 0x1b343a086ed0e72 0xee444340d98806 0x1d7436f87450773 0x289206cc3b301b2)))) (q (q (q (w 0x1d5a1d9c3610b9a 0x36439f87b51282 0x100e1b98ada81b3 0xc3418383b301b1) (w 0xece0ac80210622 0x27ca21ac0f70561 0x1ea437080f702da 0x12063a387990d7e)) (q (w 0x22343d5886f179d 0x2b243d784f70116 0x13d43d686d70d6e 0x22842db44fd8abe) (w 0x19542ca818f0c96 0x1f643e787db0902 0xe544c083e28903 0x1b5228fc35f031e))) (q (q (w 0x147c27e878f01ee 0xb8c17384e30552 0x36424084c30396 0xecc188830d060e) (w 0x1d22240c02102b2 0x8e427a84f70a9e 0x1bbc2ca83e30b6e 0x12043a589990e9a)) (q (w 0x36418e83070766 0x3660ac80210622 0x1f5446b846f0f4d 0xc441d980d90fa6) (w 0xd744d040d98042 0xdda1d9c3370676 0x1b8206cc15901b2 0x1d1c07983778e2a)))))))) (q (q (q (q (q (q (q (w 0x22c53f44818ebe 0x12b440b44fd93de 0xdc27e87fd0de6 0xdd41ca830d04d2) (w 0x3ca27ec307031e 0x1abc367816d0236 0x285408e86448237 0x70426b8ab715b6)) (q (w 0xc1c19e89d9006e 0x2c9c1958311061a 0x13f408d820b0566 0x8424080d9098a) (w 0x5b4611411b82b2 0x1b3404584fd0d5a 0x364262811b0e6a 0x46e0ac80210902))) (q (q (w 0x1d4c39d83b90da9 0xddc158411b8236 0x1b921bbc75f0e8e 0xdc27a8435144e) (w 0xee6188830d110e 0xac41888ba90ec5 0x46c01083b90eca 0x1932158c4c501b2)) (q (w 0xac2068411171a 0x13cc5188b790762 0x95c12d82690382 0x1cec366820b0116) (w 0x841bb82b10e6a 0x46c06c84c502b2 0x20dc56d8afe8057 0x17141ca8311060e)))) (q (q (q (w 0x106c53b411b86c2 0x195a158c65f0dca 0xd8419b8bdf17fa 0xac615886d486ef) (w 0xc441bb811702be 0x46c0b2819313de 0xdde01581590042 0xdc1f184d7021d)) (q (w 0xee61ca830d060e 0x1bfa21ac35f031e 0xc44186882f1872 0x841dc835d06b6) (w 0x19c45c887ae8903 0x12040b2819300a6 0x2c72240c021086a 0xd6c1ae879d061e))) (q (q (w 0x14c25d83b908de 0x1ad43c7849f02da 0x10d424086d50f3e 0x131401583770042) (w 0x2d34443402b81b2 0xdde015873f0eae 0x21cc598830f0f75 0x4ec3de835b06ba)) (q (w 0x58c08d83b9027a 0x1b644f9808b02ca 0xddc21a86b9169a 0x8401587910e7e) (w 0xae06c84c502b2 0x12fc326893d0561 0x27bc0798b5d08de 0xdcc1b781a881b3))))) (q (q (q (q (w 0x46c42581a88237 0x7a209dc30d060e 0x197209ecab7000e 0x15d20b1c16d02ee) (w 0x2e5a0f4c83507e2 0xd8459985dd091e 0xee607b873a86ef 0xa921f8c5f70dcd)) (q (w 0x197a21ac1b50372 0x23b2240c163138e 0x1ae436c84fd823a 0x64c3398165031e) (w 0x8417e802a8a3f 0x153409d81de8057 0x2c01b863a8277 0x15dc5e78007001a))) (q (q (w 0x120406c452d89b2 0x153e0b484fc8a6b 0x19142afc11d1085 0x15de50a815309b2) (w 0x1d4c39d89fb1085 0x158c26c89a08b17 0x287a2e6c1a902a6 0x23ba2ecc49f02da)) (q (w 0x894433461182da 0xf6449a42258aa2 0x6644c28a668c8b 0x64c1c984d50352) (w 0xc342a6813b03be 0x204c448413b860e 0xc441b887171802 0xe5419e8307061a)))) (q (q (q (w 0x1a9458186e483bf 0x22c205464d8dce 0xf64326858b0cab 0x21dc39688670822) (w 0xcf4557831103be 0x162e0c982a1072a 0xe5411281df06f9 0x14d20efcaaf060e)) (q (w 0x162c0ef818f0622 0x84015813b02b2 0x6a42968abe83bf 0x77c13482970ffe) (w 0xc340ac858b13de 0x84015813b060e 0x1544303857c83bf 0x1ef43dd8b31052e))) (q (q (w 0xc44015813b03be 0x4ee0108307061a 0x2cc1fb80430855 0x13c426341df816e) (w 0x1bcc2bb848a844b 0xcf41b983750236 0x2ec543822486fb 0x26401780270062)) (q (w 0x219c0a981df00b2 0xdf42e68247048a 0xc340158193072a 0x84188813b060e) (w 0x18f4322800e804f 0x1c006800b0a6e 0x6a455f84d91342 0xdf41118b1d142a)))))) (q (q (q (q (q (w 0x4ec183830d0056 0x26601380210622 0x1ad20a9c4810561 0x54c32a879f132e) (w 0x19ca0a9c8b10902 0x1d5c36c86b90a9e 0xf640a981df8f22 0x5642e6837110ce)) (q (w 0x1ae427e867282a7 0x3643c887570db2 0x54c1ca8165031e 0x56401580270132) (w 0xc4409d8307061a 0x24a407940278042 0x14dc31d863d07b2 0x1c006800b027a))) (q (q (w 0x2cc455f84d91342 0x26614a8b1d0352 0xa94121838d1449 0xc3418380270132) (w 0x4ec010802b0622 0x13fc4af858c81b3 0x70c1a585710ae6 0x1cec3cd879d0f3e)) (q (w 0x6743a9877d0f26 0x56412b82590816 0x27bc458813d84d2 0x2b0409e415382b2) (w 0x27bc06c81530f72 0x14cc260832307b2 0x26415282430472 0x4ec0ac8311060e)))) (q (q (q (w 0xac0138021061a 0x14dc24883b2804f 0x2abc0d489a10d52 0xa8418683070c96) (w 0x63c1ca40998326 0x86c0cc40d986be 0x1bfa09dc0990cae 0x14e1ca8053184e)) (q (w 0x2cc437f81811279 0x14c1ae86ef123a 0x36409d830d060e 0x26418e8aaf13de) (w 0x366169857480a7 0x4ee0b1893d0dfd 0x24f435481770ced 0x4ec09986ff066e))) (q (q (w 0xe344cc8b31142a 0xa7414b89ef060e 0x564015809900a6 0x1af2029c0270042) (w 0x158c4d087c50bb2 0x2c740d48b310e2e 0xd841ad835d123a 0x1443e2409986be)) (q (w 0x158c04589a10dfe 0x2c740d48b31142a 0xc1c28d8657106e 0x1445ec896080a3) (w 0x26432b8b310dfe 0xc1c04c8c27060e 0x9c01081590056 0x1f4338402780a6))))) (q (q (q (q (w 0x1465d286708057 0x9e010830d004d 0x1d52029c1690d71 0xbf401340999702) (w 0xd745ad40218042 0x1a7c0c48776804f 0x5e40b9868e8277 0x20d45b08084827b)) (q (w 0x5e40c48682810b 0x196c14a868682a7 0x1a820b1c17702e6 0x5b4340418181d2) (w 0x5f4352419982e6 0xb020ccc1990d06 0x3a4601419d8f8a 0x5bc4ab86868447))) (q (q (w 0xedc3e8416f963a 0x8e64fa87aa844b 0x92c010837302dd 0x88e111869082df) (w 0x22c0b0889f0301 0x60612580210446 0x1a6a122c89f0f39 0x255c47b86a109ee)) (q (w 0x14e460b8ab7048a 0x177c04281e7098a 0x7a424782eb15c6 0x2a2c0c08835180a) (w 0xbec0b7824b0042 0xdda042c2f505fe 0x5be37f87ad1326 0x22c0b7809902bd)))) (q (q (q (w 0xbec54580850f1e 0x92c01082f505fe 0x1a4423f879c810b 0x28541b9889e8133) (w 0x1b9423f82fb05ea 0x1b520b7c68305fe 0x2140b741818aa6 0x840cc824b0042)) (q (w 0x10c43c740858496 0xdd4258416f8f3a 0x1a844ab87ac83cf 0x92c0108a8b03ce) (w 0xdd42ee859302de 0x6445ad416f895a 0x156414b889283cf 0x7a61ba84a703ce))) (q (q (w 0x5be04282ff02dd 0xe5417a82fb02c5 0x92c010816f02ca 0x1b8a0b7c08506ea) (w 0x7a423f865f119e 0xbec50a86e503ce 0x2141ba82f505fe 0x5bc12580210d06)) (q (w 0xbec14a8a1483d3 0x61c1ca865f05ea 0x5bc34181e902ca 0x92c010808506ea) (w 0x5be4ab876a810b 0x1b4409e868f0ed2 0x2161258021010a 0xc5a0f4c9a11641))))))) (q (q (q (q (q (q (w 0x79c32f42458cee 0x79c32d42a5942a 0x79c33842b18d0e 0xb063c78a490dfe) (w 0xd2e35189570dcd 0x106c15289570561 0x8417a82c1097e 0x27bc0b042a58496)) (q (w 0x1a4458e80e903ce 0x8416082a50daa 0x1eba0f3c2f50496 0xac625d82a596f6) (w 0x127c5ed89570d01 0xb0612580210696 0xb0435a849f0f3d 0x79c158c2b10976))) (q (q (w 0xbfc12580211516 0xb062388a4883cf 0xd2e3ef849f0d81 0x1eba1bbc8b1097d) (w 0x1bfa1bec6a308e2 0x28543438b1d12ae 0x79e17d81e68767 0x28540c382950cbd)) (q (w 0xbd417d81630d06 0x840f38165072a 0x2a2c15841638496 0xeca0f3c24b0042) (w 0x79c125802106e2 0x79e0b182f505fe 0x2a4c1b881730d0d 0x840f3819906da)))) (q (q (q (w 0x1fa20b1c1630496 0x1a0a04cc0990832 0x196a0f3c177030e 0x79e0f3865f02e6) (w 0x1a6a0b1c2fb02c5 0x5f435a429588e2 0x5f436042b18d22 0xac615889690d3e)) (q (w 0x1b44074824b17cd 0x58c368813d0d1e 0x1dac1258021010a 0x25f2042c08502c6) (w 0x6e420141638322 0xece0c8845286db 0x19e1b8806702a1 0x1f7a0a8c1911035))) (q (q (w 0x11e4312440391ae 0x2b92215c41f0842 0x16ea218c00b000e 0x171c2b6445389ee) (w 0x106427b87ed12d2 0x19dc18383168963 0x2b9c4f4431782ee 0x109445e44fd8fae)) (q (w 0x7740ff84ec8a5b 0xe061c0808483bb 0x14d634f84710f55 0x153e34684710ea9) (w 0x112158c2b10975 0x11605980b707a6 0x2c121e9c2df11a5 0xecc0124553825e))))) (q (q (q (q (w 0xdb6474836c8767 0x10122b6caaf10bd 0x6e456d4405874e 0x162e0dd8b1a8aef) (w 0x21fa268c4d112e5 0x6ec26f419f833e 0x171e0dd8bb089bf 0x137a1e7c3cf0809)) (q (w 0xde42e344058532 0x171e0d3833a89bf 0x7a22e6c23f1341 0x24542d541e98d52) (w 0x17660de88230bba 0x1b7a31dc53b0f6d 0x235c55c464595e2 0xd6c562464d8b76))) (q (q (w 0x91c2b1465586ba 0x1aae15f81a68cef 0x2ada326c64d0805 0x11bc3ab46cb83c6) (w 0x21e42b646ef8eaa 0x19cc02986d88eab 0x232459640538902 0x1f2e17d81590522)) (q (w 0x1eba028c0510d6d 0x20723e7c7bd08de 0x59c35c437186e2 0x1fa610b82628fb7) (w 0x21da3fec2fd0d29 0x13dc47b47ff848e 0x202e53582609003 0x1bfc562846f1661)))) (q (q (q (w 0x8d403985ec902b 0x88e11186d480e7 0x1f743d5846f0f71 0x207617d8a129037) (w 0x2212417c6ef0ec5 0x2bfc1ca484b8382 0x2d6a429c2f506c2 0x84c4d0485f86e6)) (q (w 0x21de0eb8a9090df 0x21e609e81530da1 0x2c4a43fc1870cd5 0x2c4a444c33906d2) (w 0xa2444c8890432 0x1b440b686b10256 0xcdc15f81a48053 0x4d431e41a58672))) (q (q (w 0x21fc347488b826e 0x8de11b86d090ff 0xf9231ac18d0c69 0xafc19d43e58442) (w 0x5e4352488d843e 0x1b5211bc2370306 0x1b7a448c76902f2 0x1872449c77302f2)) (q (w 0xa4095889982f2 0x226437b4029846e 0x226610189ca8257 0x171a44fc08f1361) (w 0x21da2e3c88d043e 0x75c1304877851a 0x154404b488d851a 0x6964b181a49143)))))) (q (q (q (q (q (w 0x128a2ebc5d71765 0x28cc3b448bf823a 0x62c0c4865a919f 0x234e0bc8a288313) (w 0xa611b812f0051 0x4be36e81790ee1 0xd6405b80431655 0x227c031808f10da)) (q (w 0x10dc03740438526 0x2de1b285d880df 0x99413381fd10dd 0x135c26c857a86b3) (w 0xd5451083368bb3 0xf4c102486d867a 0x5ec0c2865c840b 0x236e1aa88ba87a7))) (q (q (w 0x23be0de81b70629 0x1ea43d588db0f5d 0x7dc54c48db8d6e 0x240e592850909da) (w 0x1972483c07b0cb9 0x1a62488c17502d6 0x19fa493c74301ce 0x2cdc36c467f80f6)) (q (w 0x1e420f3c1e70d2a 0x5e43ba48919122 0x62c33747758f6e 0x1b820c5c7910ed2) (w 0x59c36847758eea 0x1a0249ac6b10d1e 0x614339494182e2 0x96a0c4c1890d2a)))) (q (q (q (w 0x154450a425b8396 0x25862c0857f0a2a 0x25024b1c3091661 0x18ec3dc494182d6) (w 0xdc418681a88c77 0x1b624b3c18f060e 0x8dc3b686b902d6 0x25c61498b52846f)) (q (w 0x1b8a4b9c54d1309 0x1db24c0c6d50832 0x2d520c4c18910fe 0x16c43b4487f8322) (w 0x1fde3fb87768b63 0x2504341817b0d49 0x59c3484935926a 0x7944d749418d6a))) (q (q (w 0x263e0ed8bc6931b 0x2a31dc63b0f79 0xcf450e49938aa6 0x197a4ccc38704d2) (w 0xe2a0bfc6a502fe 0x16c43c849999332 0x1b040c187b88b63 0x1eec0bc86e49347)) (q (w 0x1cfc0bc86cc934b 0xa4450b86569357 0x14542bd49af86c2 0x5fe488817e9363) (w 0x2192488c8b30f39 0x2bea432ca37146a 0x2bf430449c7805a 0x272e13181589393))))) (q (q (q (q (w 0x81659782050d99 0x1e3c39d89210da9 0xbe01781ea93af 0x278e208807113e1) (w 0x27a618783091425 0x26ee13089bb04c5 0xf8a500cb630ce1 0x21ba501c3610612)) (q (w 0xc3c5018309106a 0x84c124486f86c2 0x11e423e86249407 0xc5616c831488f3) (w 0x28c2502c3b10819 0xa144c682611562 0x12f41f98570940f 0x1ac5014a09883e))) (q (q (w 0x13c2f64a0386ce 0x288625e840b16d6 0x40600180090201 0x110622080c70c3d) (w 0x246a30fc5591381 0x90c47149c18b4a 0x15440504a279256 0x41405f815c8aa3)) (q (w 0x2455a40bf81c6 0xd561aa8b489467 0xe2c1c381ef06a1 0xc8c12081cc83df) (w 0x4643b641cd8aaa 0x272417588a28233 0x298609a81a29147 0x13ca533c21d15bd)))) (q (q (q (w 0x2143b64a6b83c6 0x29de0108486810b 0x1bfa4aac95507c5 0x2b0a53dc0250456) (w 0x2a2453fc00b000e 0xa1c4ea89b4950f 0x234411d89a093ab 0xc2c4d04a8985aa)) (q (w 0xacc3b04aa98626 0x2ae60b88956956b 0x131255fc0d10ded 0x1c82332c80d0cca) (w 0x19bc0c5828710d6 0x2c742ac84050142 0x169c33289c10ed2 0x10ec22a46659236))) (q (q (w 0x21aa0d8c2db0362 0x29cc3944185830a 0x178434886b502f6 0x15642e18513060a) (w 0xb6e18182f9163a 0x101439081850cdd 0x71412a443b94d2 0x149c1f684d104da)) (q (w 0x1b220e2c20b0b7a 0x101426f86b507a6 0xabc0e28721050e 0x10ec3cc84c30b1a) (w 0x8a437c85650b8a 0xf4e1438a16838b 0xa642cb85bf0b01 0x1c843ca81850cde))))))))) (q (q (q (q (q (q (q (q (w 0x7143a9836907a6 0xb6c2c985a5098e 0xc0c17c8b1d0f2e 0x1a420c2c6650ed2) (w 0x1e3a0c2c185060a 0x13d427082e508ba 0x16342c885930b86 0x61439d87970566)) (q (w 0x22bc1c541c58cca 0x1e442d884bd0822 0x1e5424a88230a26 0x5ec34842998ed2) (w 0xdac35a8b59070e 0x5ee2ee833d06d2 0x177c1b486371639 0x14e42e9895485b7))) (q (q (w 0x169c0e2875305b6 0x16c448442db830a 0x10ee25689eb0f22 0x174424a87951046) (w 0x22642ed42db85b6 0x1c841c3833d1332 0x138c2578b1f0b62 0x5ec2e184f50a26)) (q (w 0x1e540e2875305b6 0x19940c287690f2e 0x5ee33287970986 0x1e6444d84ad0531) (w 0x10ec1d7418582f6 0x7163ca849507f2 0x165c134818b0711 0x2c7428a89b1148e)))) (q (q (q (w 0x7142ef833d0476 0x14c40c285a70b4a 0x15343b48795112a 0x1994263817b0f32) (w 0x24641e484ea82f7 0x62e10b89a0830b 0x2adc5bc8a9709d9 0xa665078264838b)) (q (w 0x8ba16dc16b0d69 0x3a42a5422f842e 0xd7c43f43f98d02 0x15e427482608877) (w 0x1b5c500815e88ab 0x13a44ad86fe88bb 0x87c5c28261137a 0x137e1868ad0895f))) (q (q (w 0xc34349817d0f41 0x19043d044e98d6e 0x5b43d045798ed6 0xece1d986d70d6e) (w 0x1a4c3d081730dad 0xd7c27445b1860e 0x16c437f829b072a 0x15e40b283b3004e)) (q (w 0x1e840bb86d68767 0x2ea1d9c3b30ce2 0x1e32274c7ab0bf2 0x4cc079457986ce) (w 0x16f605387508b63 0x1b5c1d988c30229 0x165c46345bf80e2 0x7f405d87230ba3))))) (q (q (q (q (w 0x1e940d68063011e 0x37c186876b0766 0x63402085bf01b6 0x2ec1eb81468ba7) (w 0x1c8c0fe82010ba2 0x37c2e980910062 0x6341d987a50b7e 0x51e186876b0082)) (q (w 0x1dac1ebc3b30715 0x2ea2e8c30d0b7f 0x165a213c06d084e 0x22dc0c685bd01be) (w 0x1e94213899f0f5a 0x119c2d88041031a 0xecc2b54427828e 0x1e94036899f0f5a))) (q (q (w 0x119c186876b0f42 0x109e21387ab028e 0x6342138bf50175 0xc343b580410f42) (w 0x2ee36b814708ce 0x2ee05d82690ba1 0xe1c19e8a9b0299 0xecc0fe80b90822)) (q (w 0x1dac02087a1031a 0x51e05d85b1061a 0x6b41d783c90071 0x7e4059806300da) (w 0x1040c6810903fa 0x2ec3d280db01be 0x7f405c4039828e 0x1040c680bb0072)))) (q (q (q (w 0x106099887a8073 0x3cc01c81450dfe 0xecc46140638042 0x1b603180710dae) (w 0x125405188f50229 0x6341d9814d0292 0x3cc01c85790f42 0x13a2036c06d00c6)) (q (w 0x1e3c25e84110832 0xcca051c3b3007e 0x1254051880f00ae 0x37437f806b029e) (w 0x18c2d8806d01b6 0x6343d080390af2 0xa0c50e403981e6 0xef2031c21306ba))) (q (q (w 0xd7437f406d8062 0xc542e140a386b6 0x2e65ee83d28167 0x1e8205dc53b0b95) (w 0x13c206ec8bd16ee 0x90c56540df940a 0xbc1304109848e 0x10ac25e402f84c6)) (q (w 0x1b5c1028160822b 0x1c8c1d987f4828f 0x20dc0c98026829f 0x6b61018af6804f) (w 0x2bdc18ac23f1449 0xcce1888307106e 0xecc0b0825f0e45 0xd842e28333040a)))))) (q (q (q (q (q (w 0x1b5c079814f0ed6 0x19c40c98204829f 0x9a413a82e7072a 0x97e391873d04aa) (w 0x3ca13ac3071731 0x64c028433395ee 0x2bdc08783951736 0x1e941d98307061a)) (q (w 0x146079814f0f5e 0x1441dec9f911ad 0x51a213c14f0f5e 0x1c8c02883b304a2) (w 0x86c06e87a880a3 0x1eb418783091342 0x1e940288af7084e 0x97c079814f0f5e))) (q (q (w 0x144101833280a3 0x9d41de87ac80a3 0x1441ae80a3061e 0x1460a787af01e6) (w 0x1c8c02887f50ed5 0x87c4cc40518766 0x43416382e281bb 0xe1c1c5823304fa)) (q (w 0xecc37e87a30272 0x1e3a0a3c5c5063a 0x1b5c0af80ed0102 0x45c1d9877f0dfa) (w 0xb8c17382a9066e 0x8cc1a7827d0bd2 0x1e8c1c3838b067a 0x51c35b83b30dfa)))) (q (q (q (w 0x3b6079873d0ed6 0x19c417380390409 0xe2c46e82810d6e 0xecc3b580ed0f5e) (w 0x2e7c10240ed8e7a 0x19c40c98b54828f 0x1e841d98ba516fa 0x2bbc5068570829f)) (q (w 0x84c32b4251884a 0x8140a787af1642 0xb9c15481470d6e 0x14439e80f305c6) (w 0x21f20a3c7a901da 0x97e1ca881f14a2 0x28c2b18b09098d 0x9d6031821f06c2))) (q (q (w 0xecc199cbc10dad 0xa3c33889b3022e 0x51c13a821f143a 0x3b4079856500a2) (w 0x19c408b833281db 0x984415828f1366 0x92c18e83b3043e 0x3b40e080f300a2)) (q (w 0x19c403d878e828f 0x53c3d7825f0326 0x8140af8b9f0d6e 0x15941d986d702ba) (w 0x51c3d480f300a2 0xc3c4d0414f822e 0x84c52782d31272 0xc3c43d86fe84bf))))) (q (q (q (q (w 0x12aa13ac3390426 0x18e42f28333892a 0x14941ec82750f5a 0x80c12f87af0a76) (w 0x53c19b83390552 0x3cc02885650f4a 0x1e820a7c1470f52 0x1ea41b087af16fa)) (q (w 0x51e079814f028e 0x1adc3d7849f11b5 0x1dac1d98a72829f 0x2c5213ac14704bf) (w 0x3cc02883e30426 0x109c0dc8210884f 0x12f2108c5650a36 0x17bc1d08235083e))) (q (q (w 0x11dc23d834f0356 0x15ac1c3827d04f2 0x1bf43d187ad0716 0x51c3b583b30efe) (w 0x45608a890e883f 0x1086210847d097d 0xd3c2f78115046a 0x2a041c3827d04f2)) (q (w 0x1e8c20f82110d26 0x1dac1d9877f0dfa 0xb92108c275028e 0x9e408682c7040a) (w 0x1a4c540838704fa 0x1e8c10886b70072 0xc7439e83b30dfa 0x17140a3876b01e6)))) (q (q (q (w 0x10943138aee821b 0xecc08686710502 0x43613a81470ed6 0x2f32108c2810a59) (w 0x7bc13e81150842 0x19c401c86931502 0x4343d7814f0422 0xecc3bf86fd0f46)) (q (w 0x51c3b580ed0aca 0xa9a086c7a10a36 0x203c0da81b915ea 0x26cc4df83e300aa) (w 0x9843f981470aca 0x3b40e080f3043e 0x9d4028810d0f52 0xd9447585da80a3))) (q (q (w 0x43610f889481db 0x12fa08ac8a91449 0x1e844fc81478f9a 0x53e14889af0766) (w 0x1443d583d70ed6 0x53c3d541ef81e6 0x1b20a7c0f300a2 0x42c13284ef0792)) (q (w 0x2962036c50d03b6 0x1bfc52f880f057a 0xcf4109821d00da 0x1eac1d983871332) (w 0x7bc13480f300a2 0x251a108c14f0ed6 0xcf410185230a72 0x1e9c26183871332))))))) (q (q (q (q (q (q (w 0x9a40a7876b0422 0x1ea43d283b303de 0x3cc02887ab021a 0x29d4129857c829f) (w 0x80c10985230a72 0x1dac07983b31332 0x229402887ab11d2 0x1ea41d987a70986)) (q (w 0x1443d588e90ed6 0xf2c226848683df 0x1bfc2d3891b0616 0x142405c84eb14f6) (w 0x1eb447481ef14e2 0x1eac079810d029e 0x112448d40b980a2 0x25620a7c7ad0a12))) (q (q (w 0x53c3d685c10fca 0x53e02887ab0172 0x9a4148838b0ed5 0x1443d583b30b02) (w 0x84627a85b683df 0x7be108818503dd 0x7ba108c2111455 0x53e05c814f1592)) (q (w 0x7be10f82130421 0x28dc01742118522 0x3cc10882538522 0x3ca108c0510f56) (w 0x7be02887ab03de 0x26ec0d980dd1455 0x3cc1d981ef005e 0x3763b580510f56)))) (q (q (q (w 0x3740f7c26907ad 0x53c05c82110ed6 0xf64205878e81bb 0x160403885370822) (w 0xbc4dd82631532 0x1b5a108c0510f56 0x16345df82e102c2 0xf5c26184f509c6)) (q (w 0x87c10987a91456 0xecc3b581ef0422 0x1443d580f30e7a 0x1eb40a787a70172) (w 0x84c4f4427581ba 0x94c14887a504f3 0x3743d6827504a7 0x53c02887ab01e6))) (q (q (w 0x1eac12980f281bb 0xed43c7425380a2 0x150429f85ef0c4a 0x13842718523038e) (w 0x1ea451584c309ea 0x844101821f0426 0x1dfc37e87a301e6 0x1e9c02887ab0e7a)) (q (w 0x16543d6859b0b3a 0x94c3b588a50f5e 0x53c06e85950f5a 0x2e61d980b90f5e) (w 0x1eac2638a35095d 0x2e4262821f00a2 0xcf45db40b981e6 0x1bfc1f18baf11be))))) (q (q (q (q (w 0x131c1d980ed1472 0x1eac262854d01e6 0xa8c4b940dd80a2 0xecc4968a650b2e) (w 0x177c228876b0f4a 0x1443d5854d0bb6 0x19c4089878e81db 0x3b2089c76b053e)) (q (w 0x3b607986ff06ca 0x1c8c0768113175d 0x131c02887ab0172 0x3cc06e821b0406) (w 0xd8408a40dd898a 0x3cc2a680dd11d2 0x37602887ab098a 0x44e2d983071745))) (q (q (w 0x44a0a7c11708b9 0xc243d641139592 0x1bfa089c0dd0226 0xf8c10d852b11be) (w 0x131c02887ab0226 0x172a089c0f3098a 0xc3c29c87ad1592 0x44c19e80a311be)) (q (w 0x131c02887ab01e6 0x27e2051c0dd0f5e 0x2b2405c85b90042 0x14ac1f140dd81ba) (w 0x8461f180f28227 0x86c29588750141 0x28c12f84c50422 0x3743d680f30172)))) (q (q (q (w 0x84602887ab098e 0x8442fc81130141 0x28c12f84c5098e 0x1eb407980510f56) (w 0x3743d6411381ba 0x28e05185be81bb 0xb643d0823d1235 0x28c13485810822)) (q (w 0x131c08980dd0a12 0x28e02887ab0766 0x1a4c23c835112ed 0x126c24f86b70072) (w 0x3763bf86fd0f46 0x8d2089c5a51819 0xe1c01c86b70932 0x44c3d68a8b16da))) (q (q (w 0x9b413580dd0f5e 0xecc3bf86fd0f46 0x1e843d285970e46 0xe2c24a80510f56) (w 0xecc3d084bf097a 0x2a2a01cc0b90822 0x376474836d0cae 0x127c35b81331285)) (q (w 0xe43b580dd0f5e 0x1e8425e84bf092a 0x1443d583b301e6 0x253424940398822) (w 0x1adc1af8133066e 0x17cc25e8495093e 0x1ebc20883b30f42 0x19c403e840b07b2)))))) (q (q (q (q (q (w 0x1eac06e878f0822 0x44e45687a681bb 0x9c45e48a810031 0x374312876b0bea) (w 0x12fc22283eb0782 0x102c20687a1097a 0x1e3c01c867100fa 0xecc3bf87a301e6)) (q (w 0x104405c872300a2 0xe61d9814e8033 0x95c076807d123d 0x80c10d826903fe) (w 0x3cc44a80fb100e 0x1c8c05180510f56 0xac12b40dd8172 0x1eb2076c2690542))) (q (q (w 0x80437f830916ca 0x3b42c080fb89ea 0x133415a82e2829f 0x20c044826d04d6) (w 0x96c162825509c6 0x145442386ff0396 0x1cf427a8b650f5a 0x1c8c3c780510f56)) (q (w 0x1602041c76b0172 0x20e041808983de 0x80c10d814f0ed6 0x37402887ab01e6) (w 0x643c780b90e46 0x1e3c06e8082829f 0x1443d589fd0032 0x20e3b580a3029e)))) (q (q (q (w 0xfbc2e4858705c5 0x93c4d3840b0742 0x138c21f83b507ae 0x72c1d782c509ca) (w 0x145442385130dfe 0x1e8c27a8b650f5a 0x1e9439e877f0dfa 0x2e439180510f56)) (q (w 0x20c044876b0f5e 0x643c780dd0ed6 0x27b402887ab13fa 0x14cc29c853707b2) (w 0x44a041c0a3029e 0x103c1d88259179e 0x44c4c4802a8227 0x20c07d858104d2))) (q (q (w 0x53c4fe853707b2 0x1443d5873d01ba 0x1c8c3c780190146 0x31c22e402b8172) (w 0x2c9415a87ad0bca 0x70c0e487a7040e 0x1f41628259179e 0xa7407686710dfe)) (q (w 0x1e8c13482970542 0x1eac39e83b30efe 0x2e439180a300a2 0x91c11f83e28107) (w 0x16042bf80fb0372 0x1443d587af0106 0x1e3c01587a90032 0x29e418c408381e6))))) (q (q (q (q (w 0x160432b8af70402 0x28e1b0836d11d2 0x3b41018039107d 0x3cc04180a30542) (w 0xac00c80510f56 0xe605c87230f1e 0x42c28580b70dfd 0x156419f87a7108e)) (q (w 0x7bc2c0857f09ea 0x1443d5873d01e6 0x1c8c01587a90032 0x20e01c876b0172) (w 0x2d9419f88470f59 0x1c8c028873d09ea 0x1dac04180890172 0x1eac01587a90072))) (q (q (w 0x1c2200cc01900a2 0x22a451a887b0a9a 0xd9c1b18a128057 0x11a423686248073) (w 0xe540fe810e80a3 0x8cc16488808107 0x2fc08281f30026 0x4e0b081070716)) (q (w 0x1722044c3450b9d 0x130c28340a38b2a 0x1ddc21d8020816f 0x5e433d86c10d3e) (w 0x1ee40bb816d02e6 0xd941b4819c8173 0x75c16a819c817f 0x1ddc4d18a7281bb)))) (q (q (q (w 0x37606e835d06ce 0x222c06e81e10349 0x9040ce40dd83c2 0x3b616a8261146e) (w 0x3ce06e821d0c12 0xafc50880631039 0xe2207dc7c50572 0x5d42c2410582ea)) (q (w 0xd64048867b0dc6 0x18f43e282b901ba 0x3ec3bb80f3057e 0xb2c1f684d0820f) (w 0x148c29385c50b1a 0x9dc27e84c3070e 0x27840f6838b0fa2 0x84c3eb84c515c6))) (q (q (w 0x5d40838203043e 0xd64048867b0dc6 0xae415487c50e1a 0x1ddc07982bf0c7a) (w 0x3ce06e87dd01f6 0x41a07dc9e1109d 0x3cc181819d0426 0xc040ce40f38572)) (q (w 0x3cc179410785ee 0x4c1c340dd81ba 0x5840ae80490027 0x1c343c486e302e2) (w 0x1eaa079c7770f86 0x384079c0f308ea 0x1a7c3ee82fb01ba 0xa9a085c107033a)))))))) (q (q (q (q (q (q (w 0x44e5488267011e 0xbd4079414f843a 0x37407087dd0216 0x672079c1070d3e) (w 0x3ce07982f90606 0x3cc10980ed0669 0x37606e82ef05da 0x3b63bc816b0d85)) (q (w 0xcaa079c13d0ed9 0xa344de41078566 0x84c1ae8b568217 0x294421a416b8506) (w 0x14843c341a59192 0x1fca0e1c399073a 0x72610f826303ee 0x7be2ee88eb07c5))) (q (q (w 0x1aa20fbc0ff13b9 0x223413081ff850e 0x5c407942118572 0x21e434a86d901e7) (w 0x93e42e87b4847b 0x196a129cbe90db1 0x17b4028425588e2 0x84610e821084af)) (q (w 0x1ee212cc3a914ed 0xe8c12c425b8a6a 0x92610c824884b3 0x1da212fc0031461) (w 0x1e6c35a879f06aa 0x4be09787b284d7 0x9c64588ac10f71 0x11600180650089)))) (q (q (q (w 0x264c49a83870109 0xc0c17f8159060a 0x15419c833d0572 0x2b42ec405780ae) (w 0x15e04a8057155e 0x1a6413480f30715 0x19655786dd0ee2 0x86404ac2411075)) (q (w 0x1841978248815b 0x10b44e7855b00d2 0xf3c0568197008a 0x264c354821900ae) (w 0xc0c18282ff00ca 0x4dc5cb40458572 0x86402280950afe 0xc1417f80650d52))) (q (q (w 0x1762022c2b90606 0x15e1d383ab085a 0x227c02b82eb0421 0x53a022c045043a) (w 0x21940db82ff05d6 0x15e176821d1146 0x24bc3b881710fe9 0x1a1c0ce86a9142a)) (q (w 0xae4182830305fe 0x1b440b7868e80c3 0x154c49a826b1832 0x18418282ff02b2) (w 0x2a72022c04500ae 0x235c3de4057860a 0x8454583810f76 0x5ac17f815900c3))))) (q (q (q (q (w 0x13dc47b872080cb 0x1cc4392872f0e56 0x148c2cc820680d3 0x394071826f0b6e) (w 0x1edc12787e702ba 0x1b643d886950f72 0x1a41c087810f76 0x131408b8165156e)) (q (w 0x288c604853910a6 0x6cc17582ff022a 0xdb40b5802106ba 0x2d40ca406580ca) (w 0x20d417d86a880d3 0x25603282b906c2 0x1a1a056c21f0a65 0x2cc45628813041a))) (q (q (w 0x19415c82fd05f6 0x2aba032c2ff012a 0x114c3e240958522 0x2ab440487bf012a) (w 0x1ecc34c838108fe 0x13540dd84d70f92 0xcd2072c2fd05fe 0x5ac55389a1071a)) (q (w 0x2ab20a7c2fb05ea 0xbec17a8b310702 0x3940a7806082d7 0xc52030c2ff00ca) (w 0x5ac1ae833505ea 0xbfc03280e5029e 0x3940a7815900c2 0xbd42d6406180ca)))) (q (q (q (w 0xe3450940658bb6 0x2544b487c481cb 0xdbc0728819092a 0x3943ca881506e6) (w 0x1941b9836f05f6 0x91452e868680cb 0xa4414782fd033a 0xbec26c82f51426)) (q (w 0x20043a940e580ca 0x22fa0a7c75d0ec2 0x16e40af83c3088e 0xfbc4c081c309a6) (w 0x2e2c04c85bb0976 0x5941318071029e 0x2d7c2aa823f05fa 0x39440f82830ab2))) (q (q (w 0x171403080650a72 0x1c40a88c1480cb 0x264482867c8133 0x8fc3ee82630dca) (w 0xa0c03087630ab2 0x19417e881f02ca 0x2640dc8a248133 0xbd4562409986e6)) (q (w 0x196032809905f6 0x5b43d688d90d41 0x2b1204cc2fd0dca 0x39617a82fb06e2) (w 0x63c33e8a8b1491 0x1b0c07281650322 0x1843b1879d0132 0xdc417e81988133)))))) (q (q (q (q (q (w 0xbf454540e582ca 0x21320a7c0e50976 0x24a018c031116a 0xa0c5488031140e) (w 0x6e40dd81e30532 0xdda018c2fd1516 0x112c21e416f8ada 0x91c1ca819500ce)) (q (w 0x28cc02c849302de 0x39414182fb0012 0x2672033c2fd092a 0x24c00281e10066) (w 0xbf4545828300ce 0x18404c814f0062 0x57c0b387fc80cf 0x1d5c36c86b9023a))) (q (q (w 0x5be0a8807100c2 0x64612d8419151d 0x1d943628c230dcd 0x10442bf8980832f) (w 0x98c11f8ab28387 0x19c45882078532 0x12fc14181bb0372 0xbfc07282fd1516)) (q (w 0x2f6c4a8868080cf 0x5441528197093e 0x53c17e80e500ce 0x19e17f806100ca) (w 0x98c11f8ab30c99 0x2a2c03380710532 0x19404c803105fa 0xa0c0dd81b905fe)))) (q (q (q (w 0x1f9c4fc85ba8063 0x8ec13081e300cf 0x1ee417f87bb0506 0x1eea072c2fd0062) (w 0x25443d0406780ce 0xa6403886d9029f 0xe540b2806703c6 0x1ee417e869501ca)) (q (w 0xc414181bb0372 0x3a43fe406785fe 0x6e410340e582c2 0x14a103c2830376) (w 0x5bc072816506e2 0x1c401886d90f42 0xc617f8067040e 0xc417d82f51661))) (q (q (w 0x2cec2588b1c80cf 0x26436588150e2e 0x6740d482ff00ca 0xbd417d824b0f96) (w 0x284a032c0670062 0x27d43e240998726 0x205458e8099012a 0xbd4033803105f6)) (q (w 0xc617f806502ca 0x308a032c3810db1 0x1a543ab86b902ce 0x53a033c7910116) (w 0x22c033815103ce 0x56401086950f22 0x5641c0806502d6 0x1032018c0610062))))) (q (w 0x9e41314061883a 0x19e0dc8a3880cb 0x160204ac46f0fd9 0x1bc22f40998526) (w 0x21540408087080e 0xe5846a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,16617134962784301243056558866824347658),(12,1491030),(13,1012659133566734209357168435218),(16,1425561),(18,12886425686),(19,869297542688546940),(20,7084391982655930638369),(21,9335137971623714734252),(23,8486322025807343861928),(24,1581239),(25,96768768532615),(27,8560329705972183711912),(28,68915745429563624255717533),(32,12550840477),(33,4888625268034374978970069171839115),(34,9298280512273448853643),(37,2150190459932258264771172367613983),(40,123314123386405015691821122),(41,10470162465),(43,16711983287),(46,129207784136843),(48,508950193299922958),(49,106115422871725),(50,75264044855605821913292942),(51,1139513522277163178),(52,76473708517954653873438864),(54,8892371099298552996009),(55,2028456387020017684960776139390982),(57,1115169304938632429110081844723050369817632774),(60,100067639189653),(63,4612194984015663063088),(65,8412584595705812050080),(66,105565397712943),(68,563009333223759931),(70,1582191371073917348503010435743750),(74,4464634545523806445655),(75,9150670557827942441133),(76,1085495067505189009),(80,1121528814205984944),(81,68727597793372),(86,1062978719843836079),(89,75264192533143952200892568),(90,1139547057717362845),(91,891353100192614851105239138374),(92,1080966722422579231),(93,563013732679901244),(95,9335133469124001595504),(100,1522280452303011924),(102,8117414157133615882380),(105,98416425255046),(108,9335156012960728965301),(110,1080966727188471920),(111,8560329672979988996110),(114,74837745222122993592797944651276398036560982441189405),(118,9150449837458353037343),(121,864774693553692697),(125,8523413676186657964167),(128,10201784459),(130,292766964349394961),(131,32439284351002),(132,1067482316853862573),(133,1085494515534741673),(134,9335137998015013806255),(135,1026919682966642856),(137,594269253753459172555980325003),(138,139104865845436),(140,864774697312247872),(141,1139535513248047272),(149,7084207325725359611937),(151,15369502753),(157,8855301930079440609313),(158,864774697848676383),(160,12684107824),(162,842269349196734606),(163,8892123343589384847392),(168,106114483200145),(169,83569393803297),(172,1425454),(177,1085473625686122641),(189,9335174030109896605774),(191,85771571175457),(192,1080917242788708382),(194,127558852821201),(196,105563317993505),(197,8670996634326321684648),(200,1080947479962918993),(203,9297996768450533654542),(204,85772108308513),(206,1080962878159519856),(207,2028404386284037923462673126735878),(209,91819019944070),(210,76473413397078220452659344),(211,98416089710726),(212,124806650757288),(213,14905419600110310195234),(214,103366643859499),(215,95117554827398),(216,604181238061297189234534334598),(223,194620672491619),(225,1062946275592904734),(226,9150666051479267565734),(228,1058448728514699406),(230,139103992946861),(232,1134986279256858705),(233,10847144907794660253702),(234,3800466176182080118798),(236,56523923687580200839815198),(238,1040455771018895529),(239,102265051545696),(243,10201727009),(244,76472970675220451356410024),(245,1035927981128999046),(247,9335043396581698486442),(251,824242854582894678),(255,72846193157825370428661928),(258,12215058455),(260,1085497266528444561),(263,10994520702001000833034),(264,596756014607177867081553330315),(273,6862891440530545819680),(274,8855473044873370263623),(275,1053944578930204810),(277,1139547609687875765),(279,1058470169931014317),(282,123314123386407213708361757),(283,12886179873),(284,8854874052928723345440),(286,12886147105),(290,810742502202146832),(294,136901479989334),(295,128658296299616),(296,626455997448790068611437035537),(297,52779712512022),(298,5608458770086332391440),(299,16617317561422626556905373725637033990),(300,14564303022),(301,131951596798041),(303,127008760971403),(312,16107307089),(330,8486186877131357364311),(338,1134992874514653270),(341,20771215838525594552040946039781605407),(344,8855139800491848597592),(352,3579060206900091232273),(353,102266662445202),(363,1139547611097038878),(365,702604427185627167),(395,477896845173195353846318374943),(399,6862891410292029530143),(400,1135043452049481758),(401,129206173704365),(409,111061009932371),(416,508963939007717424),(420,117570471193471488694116358),(421,9298239962829606887517),(424,123617277192009961460531234),(425,1139539910891790493),(438,139104395731117),(440,869290946961080477),(446,1134990677303369817),(447,76169411027718040785748122),(464,14942313105852063088706),(473,704545),(476,819702966171983895),(478,10201571449),(483,9298244509318241558704),(486,127008761258150),(488,115459056443467),(489,1085470876840091821),(490,9335137998015148269772),(495,1486230763086635018),(496,9664208929),(498,129207784300683),(504,138548935098401),(508,386283234648273272467456491537),(510,125359158403281),(512,139104597278901),(513,1135039055613788248),(514,1121528812594897041),(522,563012082808250445),(535,139104932823221),(536,1026919682631073959),(540,1522263958689046546),(541,869297544165040273),(544,16617236416925606785221221818539524102),(551,16644776141),(553,66528037625944),(554,72846377854976078946623658),(555,1139539913106604205),(572,123314123386405014953541657),(576,85771571437601),(577,68723839295520),(578,1085481872359006368),(580,16644776088),(581,819754099772031030),(592,247617025508219547944967749660),(593,307039356319737415769300418588),(595,139101979648157),(597,120959836307539),(610,1917155),(611,1884387),(612,9335079425928473149594),(617,8121000024),(621,16711983320),(623,68915893012529460567990425),(637,842273746773524627),(641,13282160193960348811304),(642,842273747780214938),(643,891353100192596835057327996998),(651,1117020816129196200),(652,1117024664621220008),(655,7121168376110976196667),(660,16443482301),(670,85214298890262),(675,2535600816102142132265419658395682),(676,1085496716571312273),(677,355801964828868625),(679,837753100084912186),(680,9187564045425672847533),(686,66527433597015),(687,270248416926490653),(688,1135037413930541228),(693,4464621025927824416800),(694,9150670557827942449320),(695,463924643528040486),(698,1139540460714811570),(699,1139547061341356205),(709,1139543209426657434),(715,1085492868750647441),(721,13724936103172250435636),(725,9335156008563756302517),(727,3210089283434741751825),(739,71031291808897980798419078),(742,1067478468093370536),(747,9335137994166387581104),(753,14351864145614343323654),(754,68727597580338),(755,14499438098204019736582),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(763,1134992876326101023),(767,3318043),(768,3350811),(769,544988887400505376),(770,797205857883873312),(771,15637389433),(773,3252563),(776,436881601528569878),(778,3285291),(780,842270997188452384),(781,544997684500291654),(782,80273610948638),(783,1139543210836074669),(784,14647165200672710262850),(785,1121528813870399705),(786,15052993570294320398402),(789,3285323),(791,3187027),(792,3252585),(793,851283145185796126),(794,76472675437226785036771473),(797,1135039063197065312),(798,1080944184179867760),(802,126449676247070),(804,78617229123606),(805,1085473625619144864),(807,1116972981198831736),(809,128658363957391),(810,9150454359204419666040),(811,1139516821147582617),(812,391845605254864921),(817,114905475383328),(827,76171182140359338062487722),(831,9297807599670978142223),(835,810742502202212376),(836,132506721845329),(846,1053925882802675799),(852,1026919683100868776),(853,842273747645841542),(868,35738087587869),(869,74962256293718160435437736),(884,8892393620597372199057),(885,247715573772009497),(887,102262702284858),(889,837768498281513018),(891,864771402066083904),(893,8855256872091256242207),(895,98967590600790),(897,80273610948704),(901,8633918497494601515146),(903,4612194984016132972623),(905,1012661248707141040763291418634),(906,47832715681823),(907,1135006073687965820),(909,1135043460774387742),(915,53199119357155448965939336),(916,1139544862318100653),(918,1085496716772614289),(921,9335174027361922941128),(938,623996742093032377854448730280),(954,128655746220065),(999,138546787590233),(1005,702614320642777113),(1009,508960089509019718),(1010,1135044011470029001),(1012,1058442681200779406),(1013,436897547735801887),(1015,1080943081916342302),(1016,100617260703894),(1017,1058448728514674830),(1018,62126769430560),(1019,8855301932278463569979),(1020,1058439924568932382),(1021,6752310054181652938822),(1023,1135037410910355612),(1025,247715573772001294),(1026,436879402505281550),(1028,1044962122311065775),(1029,8633913992795529773222),(1032,851266649558089786),(1034,1116991675178483801),(1035,1139531664957218976),(1036,16980418780),(1037,136355548889177),(1039,1139516820342284448),(1040,1040432131183337622),(1041,139103523545288),(1042,136345415245854),(1043,32439284318230),(1044,136351656386614),(1046,1135013220513423484),(1047,136351924822074),(1048,14315123807345938333762),(1049,76472675500278829288685715),(1050,16980418748),(1051,869297543963680892),(1052,103366643826845),(1054,1139516821147631770),(1055,1139516821147566234),(1056,1058448728581857446),(1057,32989308706842),(1058,9298280537558256320614),(1060,130303873360038),(1061,8633913992243559088167),(1063,1040432130981970062),(1064,1121521113329107097),(1066,1012661248707141040763291541518),(1067,544997684231585830),(1068,47833453682707),(1069,128649773473822),(1071,1139516820207960209),(1072,134702658117778),(1073,132505715417264),(1075,129206173802669),(1076,136351657074840),(1078,6899883993024883564574),(1079,9335174003719671300271),(1080,9298244509314483323049),(1081,68727597662268),(1083,1085468127255666827),(1084,105563317608481),(1085,12550840474),(1088,2028404384168011861222355525255174),(1089,138555109056542),(1090,8633913992245169733770),(1091,3959873558),(1092,76472970648196653763477643),(1095,765696605491224627),(1096,12885540897),(1097,1035933474257379361),(1099,102261024284723),(1102,139102986403957),(1103,1085463728873414795),(1104,9150670557278186627245),(1106,11878801440),(1107,788222854663643278),(1108,16980476085),(1109,6936818042703792300054),(1112,131951059804241),(1113,138546586230862),(1114,15637356632),(1115,1085481871217729624),(1116,1139544860908855483),(1117,563012083009683516),(1118,563012083009585200),(1120,7084401006900703273116),(1122,68727597621273),(1124,106115020226720),(1125,74960522106096258303393944),(1126,1135044010866049236),(1127,126456722677824),(1128,136905573990569),(1129,58035080944080237218766879),(1130,391830761847865369),(1131,8389599320),(1136,563012083009732682),(1137,1121528813870252208),(1138,132502963167313),(1139,8892267458776856535072),(1140,139104932995265),(1142,355801964828901393),(1143,125906967773336),(1144,355810211233259546),(1145,508966138433773641),(1148,391843406298734618),(1149,91815059841055),(1150,436897547668758560),(1151,563003285641101341),(1152,123616834470152191827386402),(1153,623997044324487282064853745838),(1155,5756032712776511356943),(1157,436896997308817433),(1158,396364600662482975),(1160,138555109056590),(1161,544988887064903712),(1162,1139547061341618381),(1163,76171476923422911161360416),(1164,127558852821192),(1165,1121530463808970968),(1166,106115557187614),(1168,47832447205407),(1169,103916064104594),(1170,869297544366366874),(1171,1031424380426772503),(1172,4169428084752130891850),(1173,1121528814205984976),(1176,842273197286178962),(1177,508950193568358414),(1178,105563586494497),(1179,97311141625888),(1180,76473708756678421285077164),(1181,1139540462862344379),(1182,391843406298734606),(1183,106114684551229),(1184,702645109988270111),(1186,8412557571358597644445),(1188,30239925461017),(1189,842269899086971035),(1191,76473745654662473696542925),(1192,391830761847857166),(1193,7489887057315329925199),(1195,3210089279036695240729),(1196,1121528813870399688),(1198,562985691509030944),(1199,2535600817311215543840439949131810),(1200,75264524660114467851730974),(1201,1121502421631434848),(1202,1139531664621674667),(1203,1022423230030520473),(1204,508960090381549647),(1205,846779546028187787),(1206,1116958680366063631),(1207,1058448728716075162),(1208,1085494517279613073),(1210,8891875632415135768608),(1212,563013732679901276),(1213,1116992771535577142),(1214,1085473625686147217),(1215,463919145969901590),(1216,131947905556510),(1217,824254950418817166),(1218,132506990485680),(1219,123615100291544634567647238),(1220,1085495067505336465),(1221,68723839246368),(1222,1040428282691068039),(1223,1121523314097250473),(1224,51132592922694),(1226,9335043359741414219808),(1227,563003285104230429),(1228,842269348994752544),(1229,2150183031385328187778551494787138),(1230,837770147146154130),(1231,1121521666105114777),(1232,1026919682631098536),(1233,1080949679992610849),(1234,136347495440417),(1236,102816485294234),(1237,100059920646177),(1238,139100771664029),(1242,1085463729074946190),(1243,1085463728604979342),(1244,121502545149984),(1245,8597218666330316988586),(1247,103366643761299),(1249,7121262966551658831926),(1250,12886081569),(1251,824254950485975175),(1252,842269349196906635),(1253,96768432914478),(1254,842273197621723275),(1256,1080994218401956011),(1257,788210208669253766),(1258,1085495065290580110),(1259,12214452274),(1260,3959873574),(1261,292766414593564689),(1263,1139544862318485692),(1264,127008760782983),(1265,941330944114745423),(1266,1602473784304346536324238242103311),(1267,1121528813870399654),(1268,9187505475537081852076),(1269,1121528814205796553),(1271,9664061455),(1272,463918595744325646),(1273,355810211233259542),(1274,508960090113040416),(1275,396364601467789343),(1276,10201538649),(1277,102265051004955),(1279,131956830978078),(1281,71333523232276441975726225),(1283,1040427732801208465),(1284,508960089374588960),(1285,163425616307353245215308726278),(1289,8412526042313250930856),(1290,98967590600734),(1291,846779546095444141),(1292,846779546497925266),(1293,842269349062525062),(1294,846779546095444138),(1295,508960090381475872),(1296,11419096710950457827393979526697583883110790053894),(1298,1139547061005811892),(1299,1121528813870252205),(1300,864790096045736000),(1301,9298244509318241452204),(1302,102816283992218),(1303,136352328212647),(1304,127008760971398),(1306,12550840490),(1307,11745444009),(1309,6862977020473640075402),(1310,9335169526511208620205),(1311,1139539913509036205),(1312,842269349196808334),(1313,100617462005910),(1314,6863013050369096958087),(1315,1139543212648366256),(1317,819711762869313590),(1318,1035927977034801206),(1319,9335151511563211866284),(1320,9335133471323024957615),(1321,1058470170803527855),(1322,1892581),(1323,129205167055017),(1325,623994626140594960057253593254),(1328,842264949942206598),(1329,1085466478122491934),(1330,1139540463399272636),(1331,102816284008587),(1332,1085496717980590253),(1333,1040455772025577647),(1334,128655344132265),(1335,1085466478122246174),(1336,1121523315976298665),(1342,1139543208688459806),(1343,8412526041763293757582),(1345,58830784872486),(1346,9150404799260976144438),(1347,72846451628415734097707150),(1348,9187577552375257735339),(1349,16644243545),(1350,563003285641371677),(1352,96768768655499),(1353,869298643206905886),(1354,136902151077918),(1358,16711983256),(1359,6936818041062713122950),(1360,58830852251686),(1361,702640713217220636),(1362,72846414752945283790135462),(1364,1121521663084945561),(1365,96768767614991),(1367,16175112368),(1368,124806315221163),(1370,1080966172666945587),(1372,3210089288933306523673),(1373,9334921799940508549150),(1374,91816402419815),(1375,7084247865269100265536),(1378,1116991675178483832),(1381,1058449279075877039),(1382,139104597016733),(1383,5839020054),(1384,68915893012529460567990440),(1385,8633923006042299809964),(1386,8892389116999019921579),(1387,1139543211641249949),(1388,68725718106141),(1390,15906660523),(1392,138555109974133),(1393,8412557571359201657000),(1396,66528239034471),(1397,124806315171975),(1398,123615100178952994481725446),(1401,68915671624569631903293594),(1402,8670811983992216232071),(1403,103366643859626),(1404,9335169525961721348268),(1405,824254950485901447),(1408,9298240006267967250602),(1411,292766965087789103),(1412,8671010152272834715817),(1413,47832447107097),(1414,1022419931495760042),(1415,163425615864559321056148537350),(1416,136904432869548),(1419,139104597278893),(1420,846779546028318867),(1422,98967590600782),(1423,1035927975088218151),(1425,1121531013564825776),(1432,98967590600800),(1434,102264782405655),(1435,79167052046361),(1437,1035926881885814886),(1440,355825057190502431),(1442,47832447107103),(1443,265742616665235481),(1445,35738154688537),(1446,6442901527),(1447,100062001061910),(1448,8194393093405079719267378466717730),(1450,869298093920878737),(1452,136900741636174),(1456,1139543211641364653),(1459,122408351372412926619615298),(1461,123315045737123898500644930),(1462,544988886527975456),(1463,1010195646232350740450671951938),(1464,846779546430816403),(1465,10847144907794660253719),(1466,74962256293718159898493070),(1468,127008760971407),(1471,1522263958689046551),(1473,623997044324487282614945054891),(1475,53330676514847),(1479,436899746691678225),(1481,91812912316438),(1482,1085473625686270112),(1483,130304678666394),(1486,96768768655375),(1493,562982392370028573),(1494,1139543209426657435),(1495,9335137998015349260457),(1498,96768767647783),(1500,1139543210835968173),(1503,3288653839),(1505,1121528812326486185),(1509,123617277192009960051195936),(1511,463901001410535438),(1513,98412129607711),(1517,702630267856855070),(1521,436896997510266902),(1522,436896997912944662),(1528,8412557571358731739286),(1540,1139547057717354650),(1545,4464575989931483717654),(1553,265729972281516046),(1557,3209999211442194341917),(1559,20771215915288153484462613428554760226),(1560,1139547611096817694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e20a7c4d90b99 0x5a4335416786d6 0x5a60bf86b10da2 0x3ca0b5c8e902f5) (w 0x12a448a40f38206 0x42608480ac82df 0xaa0bdc83514c9 0xb740d8402b8372)) (q (w 0x6c61cd844082ff 0x1ba036c28d00d9 0x634021406f8736 0x81e26d8a888087) (w 0x1f8a021c1310085 0x72c585420d87b2 0x8661348b9c8397 0x1c404587e902b1))) (q (q (w 0xd8441a81e88493 0x9ae33f86e683d3 0x1a52137c4bf0ead 0x1b3213ac1990fb6) (w 0x252434a42798062 0x63c1b842978db2 0xa760a281588533 0xba14bc2970e7d)) (q (w 0x854133429f842e 0x240494215910a 0x84c13342a7800a 0xad603889ef02b2) (w 0x1c415a808b0539 0xad60bb8b8e853b 0x79a15cc0b90dc5 0x26943bc42c58042)))) (q (q (q (w 0xb2e4fa87dc8593 0x5940a883710589 0x70e29c81c2858b 0x1b4437182810cbd) (w 0x1b8c045879a85bb 0x2cdc2a5867285d7 0x7fe14681fe85db 0x79a177c3b708bd)) (q (w 0x53c29b42f5860e 0xaa441042fb8a62 0xbf626084c70b22 0x1b7a112c2250f35) (w 0x6217fc74501ee 0x2f0a012c0250062 0xe644cd4315851a 0xcfe204832f87d6))) (q (q (w 0x117c4fb8a4b05fd 0xd3e22f864508c2 0x2daa089c2210225 0xa2c50a4355878a) (w 0xdac49a4359850a 0x2d5411e436586c2 0x20ca1b2c16506ca 0x8dc0ec80db095a)) (q (w 0x195c0b2836506b2 0x16ea0ecc1b306ca 0x126c25a890116de 0x16842cf88bb070a) (w 0x1b1c36986e10176 0xd9637186d10db6 0x296c1b287f904c1 0xc4c0fc82010dca))))) (q (q (q (q (w 0x1b9c18e81b30496 0xdbe18686d906cb 0xc3436c833d06c9 0x22f21b2c35903b2) (w 0xe0c2bf86e31302 0xc3436886e706de 0x158405386e10db2 0x187406d814d0292)) (q (w 0x6cc048808f0052 0x59418682370db2 0x7e413240299596 0x7641b2802906b2) (w 0xe5411e402986b2 0x8f41af8198814f 0x165405d40db8db2 0xd961f984a083b3))) (q (q (w 0x29e06d8165014d 0x29e053828f0479 0xe541ad835d1429 0xa206dc28f061a) (w 0x8da014c0a7036a 0x36e0b280a701b6 0x1874048803f0e4d 0x1041ac8a151632)) (q (w 0xa406d863312d6 0x186a014c165014e 0x22c4e5403f876e 0x23b4333404180e2) (w 0x29e0ae80f70e76 0x71206dc47511cd 0xdd446541c583b6 0x33c0a5436f8062)))) (q (q (q (w 0x15c2067c2c301ae 0xb6420040d784e6 0x1e7416587ba8297 0x15fc22a853284e7) (w 0x2e1c3bc42cb8afa 0x1de41a187bb0062 0xdce36187630062 0xdcc3a588f90049)) (q (w 0xdce3618763023a 0xdde05083ff11c5 0xe0616a82471661 0x821c2ca4d0e8d) (w 0x1c4c028438d805e 0x106c0c384be876b 0xbcc1008ae2830f 0x2bc0a442f389ae))) (q (q (w 0x1452240af8162 0x84c14382608163 0x15a404443c183c2 0x16e2044c95d097a) (w 0x3fc05843c392be 0x12e42b380a28163 0xf2e46b86c28793 0x1ab42f28b7f05c9)) (q (w 0x1ac42f78031058e 0x2ec45e83510466 0x2ba428080c9037e 0x20c431f862f0b6e) (w 0x11ec2598b6b16ce 0x125c24d83cb08de 0x165435986a70d76 0x2d4205dc6b90d86)))))) (q (q (q (q (q (w 0x2ba42808547058e 0xe842a285950b6e 0x1aec43980a30a86 0x16544bc86b30d4e) (w 0x1ae4361847708f6 0xf242da40c98176 0x165435c80bb0192 0x19dc29940bb8d86)) (q (w 0x10c40d489e68193 0x8ce14a87b4837f 0x37a14ac39115a1 0x284a06fc07104ba) (w 0xe5212ecaaf060e 0x80450942c789be 0xd4655788c90c96 0x87c0648b011595))) (q (q (w 0xe4609989248193 0xe2a1e4c0e713e5 0x34c4b7426d84da 0x6cc0fd880a81a7) (w 0x42c2868ad483f7 0x20821e5c28d00da 0x14245c143cf859a 0xf8e1208b0c87af)) (q (w 0x42c1438a351451 0x42e0f182610062 0x78c13083e30669 0xf64499866a87c7) (w 0x7f45718323050a 0x9843f980710ee2 0x42c3bb81e30ed2 0x1bda085c031043e)))) (q (q (q (w 0xf8c06889c700ba 0x87c085882112de 0x15455f405d8062 0x28a417b810080ab) (w 0x98441080310646 0x213c02c8a3703c6 0x37e27a80de8217 0x42e018810b0ded)) (q (w 0xc8e00482850125 0x2a40a4893502c1 0x28a416a8093014a 0x3f406586d10646) (w 0x1c402a810b0012 0x78c4278261146e 0x15641080e10062 0x12543b6823d0c05))) (q (q (w 0x2c4429787790926 0x78c3b582171462 0x1bdc07e80d101aa 0xc441080550442) (w 0x1de423a85ba80ab 0x1a3c3b584f51622 0x3fc51d84f109e6 0x1540018035005a)) (q (w 0x1740f180311042 0xd445a84f0805b 0x1740f1899d0dee 0x3cc4a840558062) (w 0xc6c0fe826500e2 0xb40f180310576 0x40402a40a58206 0x1740f180a5133a))))) (q (q (q (q (w 0x16cc08180310ed6 0x15ca02ac0310da2 0x1da4134841d01be 0xa143bb80a58cd6) (w 0x85c51d826103fe 0x2415d83031452 0x17401681e30ee2 0x2a601880550ef2)) (q (w 0x1de405482f90585 0xc402e802d00aa 0x154238876c80ab 0x29202ac0310ed6) (w 0x28a43bb884f050a 0x1dc415d81ff021e 0xc438e81fd005a 0x13042ca858c814b))) (q (q (w 0x277c51887790ef6 0x6e4167811305f2 0x29443082c3034e 0xb415481e303fa) (w 0x17402a868f0162 0x62a02ec0310e3a 0x17413082cd0602 0x78c3b880550d1e)) (q (w 0xb6018871d005a 0xc438e81e31461 0x15601684c513c2 0x78c02a825f1109) (w 0xc438e802d098a 0x2a7c0ee803280ab 0xcb41988ae305e6 0x78c3b880550426)))) (q (q (q (w 0x1c7401684c51012 0xd451840338062 0x131453580331042 0xc438e81e3005a) (w 0x131407d8a308067 0x1c740f18033005a 0x7ec2c0402d8062 0x27645da83248067)) (q (w 0x54c34a40358566 0x17610582aa80ab 0xc3c0a883090d0d 0x199c03d873a814b) (w 0x32e4b6867c8153 0x2942068c4bf0db1 0x37e14481e90522 0x3ce43d848f0295))) (q (q (w 0x65415381331431 0x7e42c082650156 0x2be40798a130402 0x21bc57b8837043e) (w 0x171401880df072a 0x19a055c361106a 0x2ae01880ab0426 0xa5c25e81910561)) (q (w 0xdb40188495095a 0x24ec41a808302ca 0x6e411f8a250622 0xd84033883d0552) (w 0x8fc2ba40838062 0x19c041833106c2 0x5dc3dd40678062 0x7a2041c6e50cfa))))))) (q (q (q (q (q (q (w 0x37e0338309061e 0x1a0c36681cb0dbd 0x21ec24788b881e7 0xd8401888cb05b2) (w 0x2c7c58540fb81be 0x5944f9873b0d22 0x564079820501f6 0x3ce01880190156)) (q (w 0x293a07dc3b70f21 0x406569893905a6 0x42e465802b0349 0x1b32089c0310e75) (w 0xc40b282050a96 0xc4333810b0226 0x42e06f80ab06c2 0x14ac2dd84f5006d))) (q (q (w 0x7f451a88a90202 0xd841ca88cb12fa 0x6454280f300ce 0x2ac01880df0e96) (w 0x27cc366410b8216 0x44c0858165040a 0x42e05580310e32 0x2ebc56982a905c9)) (q (w 0x13bc1d884628227 0x2be457b81150a56 0xa6c0fc82010226 0x1a42089c03106c2) (w 0xf3404581c11616 0x7ba08ac52b02c2 0x40408a8339091e 0x44c28c815906c2)))) (q (q (q (w 0x42c0b28a8b040a 0x2ac03380df01e6 0x176a08ac0310032 0x44c0f4811501b2) (w 0x640858a8b040a 0x2ac03380df0062 0x22aa06cc0f306c2 0x4561b085db05a6)) (q (w 0xc441f852b006d 0x40408a853d0156 0x2ac03380df03d2 0x44c06c80f306c2) (w 0x42c0b28a8b040a 0x6405580df01e6 0x1b6201bc0670062 0x59454580370302))) (q (q (w 0x44c0f4802b01be 0x2ac00c8a8b040a 0x3cc01880df00ce 0x2ac034402b8216) (w 0x22e2015c0df0056 0x23e201bc5931372 0xdc2dc406784ea 0x1b9436c86a502fa)) (q (w 0x6405a80670d06 0x2a2c43d81170216 0xac06f80311196 0x2ac01080ab06c2) (w 0xde4c2817a8057 0x19e1a382af064d 0x1a61ca8351078d 0x2d60e381cf033d))))) (q (q (q (q (w 0x19f206cc26904c1 0x1b9457d8091020a 0xc40f0877901b2 0xce4002833d1246) (w 0x1eb449086e481b3 0x193c15f874b0552 0x24dc54840d981b2 0x1b0c0eb87bb0306)) (q (w 0xcf43e489ad1112 0x37e01887790672 0x3ce45d83d111c1 0x8c06181f51101) (w 0x2a0c55082290712 0x284c37281750a96 0x7fc43b867d0382 0x3cc3ee889f0422))) (q (q (w 0x10cc06f87e10b3a 0x1f6426185910b1a 0xcf4018877907ca 0x11c4d48339139a) (w 0x1f1c3c582a901b2 0x1f4c3ce87c90e22 0x2b12011c33b098e 0x87c4d481c91482)) (q (w 0x3b449e87ac8187 0x9840f1874b0dca 0x2b1432a824106ce 0x87c4d483390046) (w 0x87c51b80c300e2 0x5840b687ba8187 0x10ec3d680f70d86 0x2fc206cc0310e96)))) (q (q (q (w 0x1d2c35082bf145a 0x1f2407080f701d2 0x4d43d682c902c2 0x1c437282a701b2) (w 0x244047864e81b3 0x30245798916811f 0x2fc418087bb0426 0x23b43a586a1022e)) (q (w 0x152c07080f701d2 0x19f43ce86e50f92 0x1eb406c808f0106 0x23e16d87688107) (w 0x56c5768be50469 0x1543474091810e 0x2940b98a9481b3 0x2960cc81e7058a))) (q (q (w 0xa1414588d306b1 0xa2c1428a7e81bf 0x4063fb876081db 0x21c2034c29100d1) (w 0x2e5452841058366 0x155c2d5410b86c2 0x44e0de85df0bba 0x172a08ac4c30a45)) (q (w 0x27d43a94149868a 0x1b820a8c7610eae 0x1d220a9c6bf02da 0x2db4072417593ea) (w 0x1bb43a086cd0e76 0x1d2c25f849d0e72 0x39623386ad0032 0x25fa0bdc94f07a9)))))) (q (q (q (q (q (w 0x267c0bec745040a 0x13144a786230e76 0x1d0c3a480e502f6 0x12fc20884950032) (w 0x27d439d40e588ce 0x1b32072c46701ca 0x1ab4072817b82da 0x119c0bd84ba81cb)) (q (w 0x39639f80e50d5a 0x119c39f817b11fd 0x396072874d0d5a 0x165443983650b95) (w 0x1cfc0b986cc82f7 0x5b439f41818d16 0x270a0c5c6ad0d9a 0x62c0b2830706e2))) (q (q (w 0x62c4d587368317 0x175a0c0c1810042 0x67e39482410376 0x69625e841113d5) (w 0x2f3a0d3c55913d5 0x9a4143815900fa 0x69c2cb8673006e 0x12940b581a50f6a)) (q (w 0x12540cf88230baa 0x1db203ec5590376 0xff425d8583114a 0x208c289807d08ce) (w 0xdb40dd8559092a 0x67e21486e880fb 0x144c0cf816900f9 0x12b42ac81bb1046)))) (q (q (q (w 0x84059407d86da 0x24ac05083fd050e 0x144c0d982df00fa 0xdb42ac81bb1046) (w 0x2ce1c3874e80fb 0x210c2c781170955 0x5a4059419f8566 0x187c20283f7033e)) (q (w 0x1ccc1b6859315ae 0x15642ef833d0a26 0x2c5c0dd85a516c2 0x177c120857d00fa) (w 0x1d5a03ec55900fa 0x1d3c35783870306 0x5a658381588167 0x15dc19e82410069))) (q (q (w 0x15dc19e816900fa 0x157c53e403580fa 0xcf41b680350d62 0x1f42bb824106f2) (w 0xda419e836d0166 0xd603e857706f2 0x1b0a03ec8870ddd 0x2ce37287631856)) (q (w 0x5a65a289d90d9d 0x60e0d98213005d 0x67e1728b7305c5 0x3a0d2c2f51389) (w 0x2852007c70302ee 0x11bc2294177861a 0x72e2568274834f 0x12b40ccc1990db1))))) (q (q (q (q (w 0xc3455d41cb8396 0x16e20ebcb55103e 0x240c0eec74b12f6 0x13143a485c508ce) (w 0x119c0c0866283cf 0x5f400c41ef8e7e 0xe2c39b417d88ce 0x238c13482a103f7)) (q (w 0x1d0c4cf81ef02fa 0x106c33384190e92 0x119c0c084bf0e76 0x26240fd417d8e7e) (w 0x1d24281866703ea 0x13740c084190836 0x5ba0fac4f50822 0x25ec2da416f929e))) (q (q (w 0xa4c0fa83770e96 0x1d345b381e70c8e 0x125439c874102de 0x106c33384110976) (w 0x6044fa8749097e 0x12220b7c4670e7e 0x10fc1d789710042 0x5bc0be81dd0946)) (q (w 0x4e43a187390e82 0x1d2425d83ef01ca 0x12fc20d866713ea 0x23f439f84670302) (w 0x1cec39f818108ce 0xf540ee874c82df 0x1d0c233817d02de 0x1604100851682df)))) (q (q (q (w 0x199c0b7829310c6 0x1cec4fa841b0e92 0x119c0c084bf0042 0x5f424481ef0e7e) (w 0x5ba0bec25902df 0x80c08a41e7889e 0x7d6149837683df 0x106420d87490cce)) (q (w 0x60423384bf0e76 0x7ee0be816f0e7e 0xfec3a482090ccd 0x10cc24989f50836) (w 0x641a781330e76 0x12ec25f84950822 0x60423381e703f6 0x5f40b7873f01ca))) (q (q (w 0x1524113802e83f7 0xa4c202831503ea 0x106c3a486670086 0x1d0c0c0873b13ea) (w 0x5f407284110752 0xea41d1848703f6 0x119c0c084bf02de 0x1e2021c1e70e7e)) (q (w 0x1e619b814d05a2 0x60439d81750e7d 0x9845588b7881cb 0x78c509814d84ca) (w 0x1f7a0bac30102df 0x10440e888450132 0xf2c262806c8133 0x5f6421873e80db)))))))) (q (q (q (q (q (q (q (w 0x79e3ab854f02a1 0xb20fac2810715 0x954339402d810a 0x5be52a816e810b) (w 0x984132821f0ca5 0x246c16c81be83f7 0x462104c28d050e 0x4660c4808503ea)) (q (w 0x64451382f9037d 0x188c3f241898822 0x143c46641bf92b2 0x12b41bd41f5874a) (w 0x84640a88d68417 0x6dc38b80570f92 0x84202bc1bd0376 0x1f240dd81bd036e))) (q (q (w 0x6ec0db81bd0e2e 0xa8c0a080ae8423 0x6ec0de81b71452 0x10b2057c13304d2) (w 0x2a3435e80af0526 0x15ec55784670222 0x15c10888cd11de 0x135c1d683ab074e)) (q (w 0x1c5c3d98a2909b2 0x15e0de81bb036e 0x1c5c514812f12b9 0x9a40de81bb036e) (w 0x15e02b875b155e 0x2be41a820b1031 0x6dc514812f0711 0x2abc13481bb037a)))) (q (q (q (w 0x44419e88348223 0x11bc2b5405780ae 0x6ec0de80ae8223 0x2f2c4798b6a815f) (w 0x1e0c38284cb0a76 0x6dc514827d0f66 0x15c3e281bb037a 0xbec4a987948283)) (q (w 0x2244ae81410f82 0x1d6c3d98a2909aa 0x2bc38b80570f8a 0x4bc0de81bb036e) (w 0x6ec0db8b3b0dfe 0xd52044ca55037a 0x287c387827d1796 0x1c14265807f13ea))) (q (q (w 0x6f40db8a290f06 0x15c3e287b30376 0x11c44fa879480ff 0x4bc02b86ff0f8a) (w 0x6f40dd81b70f66 0x2b403f87c080af 0x136426a80210f2a 0x6ec0db87170112)) (q (w 0x4bc24a8819037a 0x205202bc0570d32 0x6dc0de846709b6 0x15c3d984bb0376) (w 0x47436e4057825e 0xcf41ba83270d7a 0x1d6c3a188350566 0x6ec02b803103d2))))) (q (q (q (q (w 0x1e5203fc1b7037a 0x6dc40a4089943e 0x1e52056c1bd0376 0x1b72056c0ad12d2) (w 0x15a057c69902e6 0xf0c2b8412f8622 0x140427f839504d2 0x12dc35e85bb06be)) (q (w 0x1f24056849f096a 0x1c140b280af025e 0x6dc03f87170f06 0x2b602b81bd0376) (w 0x4cc018818f00f1 0xb92057c05706be 0xaa450a80af124e 0x125424f86bd0722))) (q (q (w 0xc43a180ad0112 0x6dc03f871700ae 0x2263e281bd0376 0x13b2056c12f1539) (w 0x2ba44ec87bf0382 0x1d6c05687c915c2 0x135c26a87c50112 0x1fc02b80310e86)) (q (w 0x2abc150842c80ff 0x135c1d583a70af6 0x15e02b807f09b2 0x1eca03fc35f0729) (w 0x4ac381405780ae 0x2b60bc87768113 0x1872057c7cf0fc1 0xa64509400f801e)))) (q (q (q (w 0x15c1d7412b80ae 0x50602b8822825f 0x2a006c0570019 0x15c003400b80ae) (w 0x63e02b86a8800f 0x2b8a0dbc0571425 0x15c56841bb80ae 0x7a602b84c8837b)) (q (w 0x2a1a105c0571341 0x15c554421180ae 0x90602b8a7e8443 0x251212ac05713d1) (w 0x15c01c425980ae 0x43e02b810e8073 0x10c2032c05700c9 0x15c5f8427d80ae))) (q (q (w 0x7fe02b81fe8503 0xa52145c057058d 0x15c076429580ae 0x5d602b817481db) (w 0x622104c0570411 0x2d4173405780ae 0xd745a38756816b 0xa0c1b883950d72)) (q (w 0xc4418786951662 0x1b64018873f0612 0x1cfc08588968313 0x231400c410b8062) (w 0x1a5414b810b0f7a 0x6243dd8031060e 0x1ef449f81d88217 0x42c5988283103e)))))) (q (q (q (q (q (w 0x6243dd87b70f72 0x58403f82748217 0xa5c1598757173a 0x1a5407381f903fa) (w 0x1cfc36c810b061a 0xd84034407f8062 0x1ae2034c291072a 0xc64095810b8abe)) (q (w 0xcf436c80310e7e 0x23240348a6d0eae 0x62603f8291072a 0x8ec0c480a11375) (w 0x29b41c08b310afa 0xa441ca88c900d2 0x2d2034c03100fe 0x1d5c172815d024a))) (q (q (w 0x1ec43c087b50306 0x26d203fc2290e7e 0x39c03f83d70c92 0x1cfc12a83110d2a) (w 0x1a40b286d90062 0x1d5a03fc8e90522 0x2b3435c40a18216 0x1a54073815d023a)) (q (w 0x29b4598830705b2 0xe3c0b286d90eae 0xc439f803500d2 0x286a05ac0ab006b) (w 0xe4409a8195131a 0x2cc412e82cd10f6 0x1a41c78a17143a 0x42e14880b5020a)))) (q (q (q (w 0x1fc3dd86071455 0x62614880b50f7a 0x1ae41a6811d02f9 0x1d5c0c488690532) (w 0x1b6405a87bd0216 0x1d5205ac03100fe 0xd42b6802f047e 0x1fc148803114da)) (q (w 0x4143aa4035816a 0x287429c81ee820b 0xd40c18105006e 0x1fc1c780b50f6a) (w 0x1a401887b70522 0xde12a8af8806b 0xdc3de859515d1 0xd43dc82550f76))) (q (q (w 0x1a41c783930f6a 0x1a401883930306 0x1fe13888bc806f 0xab40d583570941) (w 0xfac1d0860f033e 0x92c3d887810e02 0x2d6018873f09ba 0x140405a81ad0a49)) (q (w 0x235c2db83c5088a 0xc42ca80a303b2 0x1c440140b58f72 0x1eec18880650d2a) (w 0x1b64018873f016a 0x29c43dd406582ca 0x19419e829503b2 0x1ee403487b7098a))))) (q (q (q (q (w 0xd431d87bd006e 0x9a4147807e806f 0x1ef43db87b9006e 0x2d3a01ac0ab006a) (w 0x1a5201bc7570062 0x1cfc01b80e70a3e 0xd43c887570062 0xcda01ac0690db2)) (q (w 0x280a01bc33d17a6 0xc1c0bb4065850a 0x18c54a40698532 0x2ae4cb86e680ff) (w 0xcd203fc07f0d9d 0x1b843fc80c90e36 0x1b8c12586e7117a 0x94205ac6cf06b6))) (q (q (w 0x285432f80b5034a 0xa3c14186e30fde 0x1b3c13482910512 0xf8205ac07f0db2) (w 0x2f2c02840e78052 0x1b6c363827b0dae 0xe2c32f849b0da6 0x12fc25e86d901ce)) (q (w 0x1b5436c81a50836 0xa1c16b86e70cbe 0x298c14982910da2 0x1b9c4368386820b) (w 0x252c24783310456 0x1fc36880e710f6 0xc1c095410b863a 0x2b2a095c291061a)))) (q (q (q (w 0x3dc56740398072 0x6f456541778efe 0xe641cb8b4082fb 0x5dc36941898efa) (w 0x139c555840e82ef 0x6561ce8399072e 0x16420d5c1890da5 0x19b20d6c39b073a)) (q (w 0x5840ca807b0526 0x1e043b386d302f2 0x1ce401887850efa 0x1f8c3c4419582ee) (w 0xe641cb877d032a 0xaa43fd41958f02 0xe5c0ca80e1035a 0x1e140bb8739073a))) (q (q (w 0x6540c4871e832b 0x8640b041898da6 0x26dc33641958716 0x1f8c20d80710f12) (w 0xe641cb8409081e 0x5dc39c81e30f02 0x1df40c481ab0e3e 0xf9453085c682ef)) (q (w 0x26a4076418983c2 0x2dc20d5c0710082 0x18ac2fe41ad86c6 0xfb4027812707be) (w 0x2c620dec1150a4e 0x6b60d68a2906ce 0x76634a86eb0db1 0x294a0b8c1710791))))))) (q (q (q (q (q (q (w 0x7be3f989d315d6 0x72452089a90481 0x6cc14f41c9843e 0x15bc38342199602) (w 0x1e9a0cdc19b0342 0x7f40ba41a18466 0x1e720bac1b50042 0xdcc37242339226)) (q (w 0x14c489425180a6 0x946012825103be 0x199c01886c90cd5 0x19a432f811d11f2) (w 0x941288aa30836 0x180a128c1df00a6 0x3d40778c2300e6 0x1b5437c8793004a))) (q (q (w 0x5740bb86b50ea6 0x27ec36a80530846 0x77c128879d0cde 0x9443ce846f097e) (w 0x1ce0ef8053004a 0x27ec47c83050e75 0x1cc02980250daa 0x127c4838bda84a3)) (q (w 0xa1c5dc428984d6 0x916189830b048a 0x308c47c83050151 0x106c334865f023a) (w 0xed425f42959546 0x1abc353815f024a 0x127c5ed849b0d76 0xa5425e8289032e)))) (q (q (q (w 0x1cc0ef8053004a 0xf20cbc17704a2 0x2742f381f30be2 0x30409280f5013e) (w 0x1ec476854b07ea 0x1abc353865d0946 0x94408186a50d76 0x11b425e81970b8a)) (q (w 0x77c02984bf08d2 0x95a01ec177004a 0x3bc04086610cea 0x184461188ed01ea) (w 0x2152060c177023a 0x19a4378805100f6 0x3060bb80c10eb2 0x17bc01882770da1))) (q (q (w 0x1b1c15982af0d9a 0xc1436641038db6 0xec00b810305d2 0x17b404f809d002a) (w 0x1b3c08f8121027e 0xcaa00ac1770d8e 0x40c2f78327045a 0x1b4200bc6db0d8e)) (q (w 0x9ec50a86e306da 0x5e00b81ed04fe 0x50c368884304f1 0x19c00b809f13b6) (w 0x56367830b002a 0xadc03385a30b1d 0x1dc2f6806f023e 0xe84328801500ea))))) (q (q (q (q (w 0x1b1c36d865f00a2 0xf424e80c10d9e 0x12fc25e846d08d2 0x16cc0ef8053004a) (w 0x65c2e2825100e6 0x106c122401582ee 0x65c00a84111162 0x94403981df0042)) (q (w 0x5e1fc86a4802b 0x1ec2a58c231669 0xf623884be8077 0x1b64033c2c10d05) (w 0x9411180170076 0x1b5200bc01500a6 0x197201dc6d900ce 0x196c334865f0cb2))) (q (q (w 0x5e0128015002e 0x19e4c08c310dcd 0x9a410180411845 0xd0c08e83890652) (w 0x1d617f801880e7 0x6ac0a289830415 0x1de038808b02b2 0x23e403881170391)) (q (w 0x180c3dc409d927a 0xa3c3bb409f892a 0x1b8c0b687b88183 0x4041c341038d82) (w 0x23e43d541018eee 0x1ddc4d18100823b 0x40609681350062 0x1b8c08b81030239)))) (q (q (q (w 0x4060808749025a 0x1b8a08ec0dd0e15 0x12fa08fc7ab17a6 0x96c090c463080e) (w 0x1eac34f80e902c2 0x33a096c7b902f2 0x9c424a806b031a 0x1b2448984bb0d82)) (q (w 0xc140ce87dd1036 0x1d840bc812d0602 0xc435582bb0eee 0x1ee4371811f0e92) (w 0x14004879b0f56 0x1b8c175893c819f 0x4fe5c38776823f 0xcf437187b9107a))) (q (q (w 0x81c40d4143866e 0xe4409f418d88ce 0xae43dc84bb0696 0x40419b833d0dc6) (w 0xcec19b8143031a 0x119209fc0cf0202 0x4720a1ca8305c2 0x100a08ec009057e)) (q (w 0xcda0c6c7dd1036 0x1a7a067c101019e 0x1b8c3d589570042 0x40a0cbc24b0f36) (w 0x4ec3dc41df86be 0x92c0cb802103be 0xfa4312413b819e 0x27941f38aed08d2)))))) (q (q (q (q (q (w 0x2f9424980870242 0x14a449e80f711f2 0x4fc05c87ab0f72 0x3744b787490dc6) (w 0x2f4004813b02b2 0x33c18e87c30e1a 0x2f60bb81010f36 0x1fc434f81710e91)) (q (w 0xd843bb81590042 0x3764b786e30f36 0xd7c3a481031279 0x63209dc6e30062) (w 0x35406e813f8626 0x4ec3bb8ab90d3e 0x56437180cf05d6 0x1e6c05e87ab12de))) (q (q (w 0xb5406740d58202 0x67410d833a81bb 0x35608080d501ba 0x6e41ae836706fd) (w 0x4ec06e819c8277 0x2fe08080cf017e 0x1c433d81db114d 0x47c0b0854b02b2)) (q (w 0x37637180f70f36 0x1ddc09f8b4b0d3d 0x374081839106d6 0x3dc2328225017e) (w 0x1b8c06a811d0e92 0x1eac21980cf067a 0x19ea05ec101017a 0x5640b0807b0356)))) (q (q (q (w 0x1b8c07b879b023e 0xcb43a482b90f56 0x1406780bd0d56 0x2012002c1010012) (w 0x1ddc01887490242 0x4b412d80e902e6 0x1eac371879b0d3e 0x264425e40098f72)) (q (w 0x1440e98413076e 0x4842f585ed0c1e 0x5740b08125010e 0x265205ec17713e6) (w 0x1f7440d818d013e 0xc43bb830502f2 0x243dc87ab0dc6 0x27c38a8748813f))) (q (q (w 0x143b086e30f56 0x60bb8000813f 0x188205fc1770945 0x5dc1d040cf82ee) (w 0x3760bb883081ab 0x179a080c1770bc5 0x5dc00d410382ee 0x12e0bb804a8037)) (q (w 0x282a08ec177130d 0x5dc5b3411f82ee 0x4ee0bb8b6a825b 0x8d209fc1770691) (w 0x5dc587417182ee 0x65e0bb8854831b 0x28820cec17708f1 0x5dc00941b982ee))))) (q (q (q (q (w 0x1460bb80508027 0x30ba046c1770119 0x5dc04841d382ee 0x1760bb805c8123) (w 0x920bbc17702f5 0xc4016417b863a 0x66613a8198805b 0x1a920efc17312ad)) (q (w 0x2af2055c6d90156 0x2efc41341f389ea 0xc443bd82078716 0x1d3407b81610eca) (w 0xdf4090420b8f5e 0x3dc3de81610416 0x1e7c3d786e70e9a 0x1a8c188877a8417))) (q (q (w 0x82c10dc17302f2 0x1a8a105c6e70f7a 0x88e0ac802103be 0x8963d786e70f7a) (w 0x137410d80990079 0xf610d879f13ea 0xf404cc97f0fa9 0x3dc3cf86a306fa)) (q (w 0xba01ec6e70f5e 0x32410f82930626 0x51411081aa845b 0x58408b807104d6) (w 0x1ebc07b86e702ba 0x89401e86e70436 0x82c3de874d0f3e 0x6ae0f18194807b)))) (q (q (q (w 0x1e7c04c80310ef6 0x56204cc7af01d2 0x1a8c1be809903be 0xf40188305027a) (w 0x1ef43cf86e70f5e 0x1ef411187ae807b 0x2bc4fa879e8133 0xc43bd8179007a)) (q (w 0x22da09ec7bd0dce 0x12fc20881d10526 0x1dec04c81790fc2 0xf4057879f0062) (w 0x4f43ef86e70f7a 0x4f60ff816e8133 0xa4c2c084f50ab9 0x1ef43d7841103a2))) (q (q (w 0x5e425f803d0fc2 0x1b9c01e80af0f7a 0x25f401387fe83bf 0x10440e8857f0326) (w 0x1ef409585f7097e 0x5cc0a340278522 0x1dec14880270d46 0x1f843de86e703be)) (q (w 0x1a8a013c03d015e 0x564010808b100a 0xb1441641d18f7a 0x5e41f886a30ef6) (w 0x77e3de86e702e6 0x74401389f50fbd 0x2bc3de879f0dce 0x77c04c874d007a))))))))) (q (q (q (q (q (q (q (q (w 0xf64c88050804f 0x3c422d80998036 0xb942c48460815f 0x7fe07581d18b72) (w 0x6c61df83ef0361 0x2a0a090c12102c1 0x134193420b8382 0xa4c060421b864a)) (q (w 0x2b605686e28183 0x88e3a781790d9d 0x89637381790ef5 0x892100c201148d) (w 0xecc237820111ae 0x21e414683130592 0x8d61db840e8403 0x2602122cab50e91))) (q (q (w 0x12f2128c411144e 0x2652051c0a30386 0xfac25e41c3892a 0x271212bc4130816) (w 0x1a2135c2850506 0xa3c1358481062e 0x9ae0b2830d072a 0x1b9213ac31f0d9d)) (q (w 0x1b020b9c6a102e6 0x1eda05dc6c50176 0x2e4c130415382a6 0x174193815902aa) (w 0x9d435386bb0566 0x284018818102da 0x176018818102a6 0x3e003800b001d)))) (q (q (q (w 0x43a050c2230ead 0x54e132826703fa 0x18f20aac2250f79 0x73c046409f813e) (w 0x88e4fa869e811b 0x14423183bf097d 0xba2028c49b0276 0x8960b080711096)) (q (w 0x2a0a12ac06304a9 0xf7a00ec01d003e 0x8c42838521073e 0x10e410780f30776) (w 0x18ac3cf88b3067a 0xce430586310c2a 0x80c2fd85fd135a 0x4e40de818d024e))) (q (q (w 0x1d4c08b86f90f26 0x31c2c684430866 0x7a2093c4c30b22 0x12542e7879f146e) (w 0xcf41ec851d0926 0x23a0c6c2030672 0x3d439d81610062 0x17fc21c81291242)) (q (w 0x7430986170c16 0x1484118811f041e 0x56408b8753031a 0x164406384430866) (w 0x47e09384c30b1a 0x3d43c883bb17c5 0x1b543c78001019e 0x149c1f683df0c52))))) (q (q (q (q (w 0x1be43c9811f022a 0x1644063858d0886 0x13c29340c78986 0xc40c5404d809a) (w 0x139c4a0808f039e 0x4a43c783bb032e 0x18b40008601003a 0xfb409c83df0c52)) (q (w 0x80c08a8527037a 0x31c15480c50676 0x45c37c84c3009a 0x2332000c75302b2) (w 0x6200ec5c30b52 0x64434a404d85f2 0x12f434a408f8aca 0x23c24a81cb018b))) (q (q (w 0x59440b80d8818f 0xf64124840a819f 0x10208ac457039a 0x95c2ef826913a2) (w 0x2fc1bc84a71412 0x2fe2b286970d02 0x6e077845b0035 0x6c0cb809102b9)) (q (w 0x12f408a80bf02e2 0x31c06786910d06 0x11a43428697011e 0x1a4c34a837d08da) (w 0x36424a80c4811f 0x1014042841b06da 0x2a2c0b586930b4a 0x2c8a042c69508ce)))) (q (q (q (w 0x177c56b8b611182 0x96c1b68559010a 0xdf454585a7011e 0xc3c06c40858d2a) (w 0x163c21b82e9017a 0x7b434a86850d2e 0x642047c68d0566 0x12f40ac8411062a)) (q (w 0xac06c8a8b13e6 0x1a2c3498695011e 0x23e3488a8b0606 0x56403881f902a5) (w 0x12d4048c9f302c2 0x1a443418205011e 0x169c04286870606 0x1a541be8a8b0b26))) (q (q (w 0x10bc58b8686810b 0x64425e408f91a2 0x170c0e581410a26 0xdf4042808f092a) (w 0x2162338a8b0d2a 0x362022c0450d55 0x120c347408f814a 0x81444340bf8062)) (q (w 0x2da05fc0bf0d16 0x68434e8647076e 0x104c02b872d01aa 0x287c32d84110322) (w 0x1a5c4fc82b5097a 0xc0c343868308d2 0x1a4c236869105f2 0x56202bca8b0d2a)))))) (q (q (q (q (q (w 0x6c12c89f30426 0x127c09d84b30d02 0xbe4181868700ae 0x153c34186850d2e) (w 0x11b40428691017e 0x15e34a8a8b0d26 0x290443d80910d0d 0x27cc08b807102b2)) (q (w 0x1a2c10288f9127a 0x1a5405f854f00ae 0x21434986830d22 0x15c047869480af) (w 0x2eb42c540579516 0x35c50b8158810b 0x12542ef85390486 0x21412d8191097a))) (q (q (w 0xc43b5837d06d2 0x94181804d0dfe 0x2a2c02b84710032 0x4d409b81ae811f) (w 0x17ba022c045145a 0xf040ce815904da 0x12f44c581910826 0x1dac3d186fd004a)) (q (w 0x8a423880190062 0x23c407181b8816f 0x84c0ac89f30116 0x2dc15284b304b2) (w 0x23c2e280450022 0xc0c37f878f0dae 0x9437e87a3009a 0x2a2c238847d0032)))) (q (q (q (w 0x2594020401180ae 0x12b459880ed06f2 0x1c436c879105f2 0x10424180268083) (w 0x27cc35c815905da 0x2a2c3ab807302c2 0x3a43c880310eda 0x1063d080570db2)) (q (w 0x58408c811700ed 0xc404287b902ba 0x15c36c80e90f22 0x1e8402082f91662) (w 0xa72026c0111516 0x1140ac816103c2 0xbe4598804d04a6 0x1e4436c80e90082))) (q (q (w 0x443d080571516 0x3ac44387568083 0x123c43d40458f42 0x21ec598404d885e) (w 0x45c0388a4100ef 0x94c0ec816102b2 0x1cfc07586d9008a 0x443d080570082)) (q (w 0x1b6407480908083 0x1e8402081b50f22 0x258a008c0570022 0x1060cc82c5061e) (w 0x441d98471047a 0x562008c0571516 0x45c43d4057931e 0x23e0e184ba8117))))) (q (q (q (q (w 0x1e843b588d70f5e 0x1b92048c0310f5a 0x2de3ce87bb0242 0x1b4420880db1301) (w 0x2fe36c80d10dca 0x4c013808f0e01 0x233a062c4d311ae 0x2dc02480c5005a)) (q (w 0x3a446a816108c6 0x440488031017e 0x1b34090873e8123 0x81405b81ff0e76) (w 0x24600880910032 0x6040ff81730f75 0x2441d9823d0062 0x48c04640918022))) (q (q (w 0xef4350408d824a 0x12b40a5836e816f 0x23a05fc1650332 0x15434a86a10022) (w 0x156048868f0122 0x1543518091016d 0x2efc5a240558122 0x1a440908694811f)) (q (w 0x81434186930022 0x2de02a80310122 0x2dc05f88d70d45 0x15404886a10022) (w 0x154042824c80ab 0x1e3c11c80250032 0x15fa042c7a10022 0x964282814f021e)))) (q (q (q (w 0x1adc20883030266 0x27d447f84bf0012 0x2143d7878f0f42 0x1540088019004a) (w 0x1e4c37c81b08013 0x7c09084bb097e 0x11840ae81610092 0x1ec4009876c803f)) (q (w 0x584024801f0e02 0x24074846302ba 0x7c23140098022 0x7e02680548027) (w 0x2164bf80130f21 0x2143cb81210f69 0x238c3028066810b 0x61c20889810cbe))) (q (q (w 0x15400886cf097e 0x26a2048c6d90daa 0x4cc0df892b15ba 0x12fc35284111302) (w 0x24400f86e711fe 0x7e02a80110db2 0x1540088251097d 0x74c1c340918db2)) (q (w 0xec402b40b78976 0xb5c371890b0fea 0x8145f280b7004e 0x28540f683030d9a) (w 0x15400886d90122 0x1b5436386db0dae 0x7e00486d1003e 0x15e10282f900a9))))))) (q (q (q (q (q (q (w 0x1b5436b86df12fe 0x24600f80090022 0x2584323885b0a0d 0x105c0338a6f025a) (w 0x27d432f84111302 0x440c384bb097e 0x1b6436a80550b66 0x1b5c36f86450db6)) (q (w 0x8f400f80090122 0x46c0a0889c8013 0x1304288850f0b1a 0xba40e084f309e2) (w 0x79c07283b10566 0x44474802b08c6 0x7e018801900aa 0x2a4c01d81630cbd))) (q (q (w 0x12fc0098bdb1302 0x6410280110976 0xa3c12a403b8062 0x1e440ac804505da) (w 0xec129873f0db2 0x15400f8027061e 0x7e0048031040a 0xee042864508c5)) (q (w 0xc410280190022 0x10200fc009003e 0x7c0048055014a 0x4402b80128013) (w 0x7e00486830d26 0xc0c3438663144d 0x10600480550022 0x4402082050025)))) (q (q (q (w 0x88c00486830d26 0x1a540088691003e 0x8d200fc00901b2 0x1bc040815f009e) (w 0x3d44c8841705de 0xedc4bf84bb097e 0x7c34d86910083 0x1a1434b80110d06)) (q (w 0x2406c86950d26 0x8140098692803f 0x1a0c02a80a50062 0x240088695003e) (w 0x78c45281fa8013 0x4600c80250ed6 0x208417e813d0d95 0x38422c8301079e))) (q (q (w 0x24010802d0356 0x68c15e8618803f 0x1b44db824103ca 0x45c0388a410196) (w 0x11447d8b74808b 0x20bc04e89cd098a 0x3dc2378779040e 0x23e408b893d00e2)) (q (w 0x84008801f1052 0x23c1c540458012 0x114027c93d0eda 0x84008801f1052) (w 0x8400888250012 0x22940b7401f8012 0x6ac0708301079e 0x1160048021005a))))) (q (q (q (q (w 0x44c080804702fd 0x156421f848b01ba 0x24544c6857f025e 0x199c013829312e2) (w 0x2db4036841b03ba 0x10c37687410e76 0x12541f7874b01ca 0x3dc07780f50822)) (q (w 0x8400984bf0976 0x1cfa023c0450012 0x114023804f809e 0x240108011003e) (w 0x197c14981468023 0x1b54068841b1302 0x8400886e50db2 0x842008c01f0012))) (q (q (w 0x92200fc91b05b2 0x241858241039a 0x105406e404780e2 0x1bb439a8749027e) (w 0xc2c12040558e82 0x15e0b080710012 0x58402b88a50491 0x1d4a033c0090626)) (q (w 0x19e033873b110e 0x11c08e8051004d 0x1da43a78a1f010e 0x19c3bb86f50ede) (w 0x5740048313003e 0x7e00c816100e2 0x1424104818511c5 0x1ab424a8634808f)))) (q (q (q (w 0x2a43a48073143e 0x45c0b080090e6a 0x8540e08b4502ba 0x1c4004830b0482) (w 0x1d7a028c01902c2 0xba415982450e1e 0x85427a81c100aa 0x9c0fa80571232)) (q (w 0x574004831300a2 0x7c262804700e2 0x1d3a028c161010e 0x1460288737110e) (w 0xba411281c104bd 0x14439d87530566 0x90200fc01f098a 0x7c028c87b1482))) (q (q (w 0x5740b0811700e2 0x214200fc0090626 0xc4c10480470aa2 0xcfc50f40558012) (w 0x146c02a87490832 0x287a02bc73b0e82 0x11c3a484190132 0x1bb439d8057098a)) (q (w 0x116c07b80ef0e82 0x64234846d003e 0x51403b401f88ce 0x81c08b86730eae) (w 0x24f447c854b00e2 0x1db43c8873f01ee 0x11400c8021003e 0x7e00480110626)))))) (q (q (q (q (q (w 0x81c4c780510ead 0x1c43b6873f0762 0x5840098463022e 0x44004802102ba) (w 0x4e00f80450032 0x1fac28482090d11 0x1cdc021873f01ca 0x24010801301ee)) (q (w 0x7c02280190022 0x7e18280088027 0x2b2c50a83690155 0x221c367810b0072) (w 0x1544c0838b04d2 0x2418986d90042 0x28c40e082e68073 0xe2c13482dd131a))) (q (q (w 0x1b4401c84c5008e 0x84008801f0d9a 0x197a01cc0130012 0x260420d88e30526) (w 0xe2021c6d50822 0x12fc25e8467015e 0x1b5400f86cd0086 0x1b6c00880090042)) (q (w 0x4c36b86d90d8e 0x7940d681a28023 0x13d41a0401383b6 0x7ec27882690182) (w 0x28409989cd0026 0x3dc48683b1110e 0x11bc0bc802d0e6e 0x271411b80090042)))) (q (q (q (w 0xe600888910766 0x281c0ba82f71661 0x10e004802103c6 0x4cc0aa803702ed) (w 0x20bc239846b02ce 0xb9444381d10552 0x1ec4021818101ee 0x8dc09c89c50072)) (q (w 0xe600882c90766 0x5d450382f71429 0x86a022c00903c6 0x18342ee8103067a) (w 0x164c441819f095a 0x16e40f880f101f2 0x15740e882b313b2 0x11bc05080450302))) (q (q (w 0x1b1c36886d901ce 0x8412582c90072 0x271411b84dd0012 0x10a01cc0110766) (w 0xeca016c02d02f2 0x21ec06f40438e2a 0x4cc4e6801303f6 0x840bc80430142)) (q (w 0x271401681810012 0x192009c011046e 0xc4c03b4045972e 0x28409980450012) (w 0xb40c080130086 0x271411b80090042 0x5a2009c0390022 0x37c50a814d0382))))) (q (q (q (q (w 0xecc00483130616 0x1b64073801f0302 0x8401c80130da2 0x4600889c50012) (w 0x2401281f70501 0x2418086f28027 0x4e0098018805b 0xa044e380930fe5)) (q (w 0xbdc016821f0312 0x19a2016c3e50012 0x24c201cc7350b5e 0x294c24881c9054e) (w 0xe43a94043843e 0x4c01684c70086 0x84201cc4c707ca 0x24c00482f70602))) (q (q (w 0x11e1f280090162 0x15641487410081 0x66c0b0893d05fe 0x32c237808480af) (w 0x15c39d406582b6 0x1960538065127a 0x4c01c831d008e 0x4426383e51142)) (q (w 0x9ba033c0090042 0xe408487630dde 0x1ce26380090042 0x244c3e980cb13e1) (w 0x9c4039817b0466 0x10a033c01100ce 0x843ab802d805a 0x11c02740738012)))) (q (q (q (w 0x844508073063a 0x19c3d084c70012 0x1843dc40738022 0x19cc1db807b00e6) (w 0x19c3d087910f6a 0x1bc402040618022 0x1d8c3a986ef0eb2 0x4c039c75d00cf)) (q (w 0x8426383e51142 0x28bc4b740778012 0xa4c10f88411296 0x1de03b875680f7) (w 0x2417b8301036d 0x23e07b8826810b 0x70404780550e89 0x15c03889b70336))) (q (q (w 0x15600880090042 0x1cec23780f703a1 0xf9400980550f3a 0x228403d808500ee) (w 0x4426380610526 0x21402780090042 0xf9414988a10026 0x240108011098e)) (q (w 0x1cc012405780c2 0x124457a80d280ef 0x42452981890502 0x1d5a048c3e50012) (w 0x24010809100ee 0x27d44eb4077898e 0x24c423782a9000a 0x294c24880c312de)))))))) (q (q (q (q (q (q (w 0x240108073043e 0x15c03b8019098e 0x1cfa002c01100c2 0x640028757013a) (w 0x44004802100ee 0x2644025400580c2 0x12e50f8419076e 0x186237881b0fa6)) (q (w 0x2c72039c19b13ea 0x164c4888301162e 0xbdc3018095092a 0x2403987970f3a) (w 0x85c2994077813e 0xc040e0800d1092 0x1c0c17b83b710ae 0x1dc3dd87910f6a))) (q (q (w 0xf9428d80b1013e 0x1de0048021098e 0x1843e887c30081 0x1e6a030c19b00e6) (w 0x1843b4879d0222 0xc740bd8077009e 0x146c0088057000a 0xa4c5348084800b)) (q (w 0xc4c18586f280af 0x8b402140618012 0x131c004810d060a 0x11e02b804680e7) (w 0x1de3a285af0cf1 0x25633380a903a9 0x152c0e386750179 0x1dc04a80f7011e)))) (q (q (q (w 0x1de05381230336 0x2d64004406180c2 0xbfc103893c812b 0xe3204cc7730e8a) (w 0x27600483130442 0xa4c030838b0ed9 0x11c04a809d04d2 0x14534801300e6)) (q (w 0x131c004802107ca 0x1dc5ac40618022 0x1400f80250072 0xe600480210022) (w 0x1064234846d065d 0x54449483b7143e 0x1d843ae87530eb2 0x12c12286fa812b))) (q (q (w 0x4401280990336 0x24f4046808e813f 0x1e5c37c873b11f2 0xe404d8095013e) (w 0x7c012851b0496 0x84008800500c2 0x1c5439f40398012 0x28fc10c408d8eae)) (q (w 0x7c0468039042e 0x240108005004a 0x7e0088061098e 0x8ac4b78a57031d) (w 0x294c0648491091a 0x14030801f0212 0x4426380090042 0x1b942378974800b))))) (q (q (q (q (w 0x9400286d10db2 0x2743028026803f 0x1b44367804705ae 0x131c5348005003e) (w 0x7e00480210022 0x1ea016c31d0059 0x29a400f802d00e6 0x4426380090042)) (q (w 0x11a4236833e803f 0x19144c089f5097a 0x1b5436d86d90dc6 0x7c002851b004a) (w 0xf644ff402d8022 0x1400f802d14a6 0x4426380090042 0x2140fe8ac4800b))) (q (q (w 0x2200fc00905ee 0xbdc59d402d8602 0x19c36740398012 0x82c5214047804a) (w 0x10407086e1142a 0x7c23784d31826 0xb4012819b076e 0x7c17b8b1c803f)) (q (w 0x24010802d0072 0x241828011000a 0x1f4c2378146803f 0x240108287004a) (w 0x139201cc011003e 0x1861db89f111ca 0x1843b489110291 0x26d40388039008e)))) (q (q (q (w 0x14e4424823f0382 0x9451e8097004e 0x8400f82870022 0x13d44ea401f8012) (w 0xedc03084e500e2 0xc1400f4039850e 0x152c36c401f8012 0x290c14980e10ce6)) (q (w 0x240108b311016 0xa1c424857c80c3 0x2a0c27a81c100c2 0x1ed412783b709c2) (w 0x4400f87910f6e 0x840168025000a 0x6ec533401f8012 0x24010801310ee))) (q (q (w 0xda40f983c680c3 0xa1c1e9821304c2 0x843d387a900c2 0x4dc01140618012) (w 0x11bc182864f043a 0x38407e80ff0076 0x8e00480210502 0xf4c1238305012d)) (q (w 0x8403080230012 0x65436c40238012 0x186004802101c2 0x13ec1e089c90e05) (w 0x2401080610502 0x70407d8a8280c3 0x1db43db87b500c2 0x4400f80230f42)))))) (q (q (q (w 0x2643ae401f800a 0x1da011c0190dbe 0x11c372879d00aa 0x4400f80230032) (w 0x242378221008f 0xd3a02ac01f0032 0x17c02a84bb0666 0x4400f801900b6)) (q (w 0xc4c185800a80ab 0x7c00c846f008e 0xa340f5400b8012 0x124c02c826304ce) (w 0x12ec1a784950866 0x227c00b81310016 0x24010800300aa 0xe008801f0032))) (q (w 0x2e0f580931109 0xa4c005830b000d 0x11bc0238313005e 0x6400880090042) (w 0x140018227003e 0x8f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3948067145420309381147),(1,72844865019269810263695392),(2,15772155936),(3,98967590600839),(4,152),(5,4746653355894328169275500730073222),(6,98967590600851),(7,6641602578040122114081),(8,1892544),(9,11543855190),(10,102265051619472),(11,12483526800),(12,1491030),(13,1012661853945021290595263701015),(14,1135044010866049205),(15,132504037548064),(16,1425561),(17,8486367067301644910624),(18,1523798),(19,2064508),(20,842269347316768798),(21,16980123835),(22,1499305),(23,8486322025807343861928),(24,1581239),(25,72846414644858892733243561),(26,128655813894240),(27,6899775885742837260319),(28,72844237771386572342157350),(29,1035876298645569558),(30,1010189298781447904046158045254),(31,4464621031426389368911),(32,2089335806503677274189877647507487),(33,8670987630975827435664),(34,6899870508620455297169),(35,72844865019269807445057568),(37,2292174759634386173807919483846687),(38,139104932552885),(39,7084369432219046117407),(40,842269348861264014),(41,10470162465),(43,8892389113697532240017),(46,38883833842329187677648299605480448031),(49,106115422871725),(50,614087779435439872036282040351),(52,869290945887281182),(54,132506654728361),(55,247614305056154502556540813318),(58,126456051843095),(59,4665404862539092642261483269652511),(60,66497856896849516015362202),(61,74962293205202014934786193),(62,837736057117532182),(63,1121502421831860254),(65,1116995523670302840),(66,100617126535340),(68,864771402066083873),(69,12550840347),(71,391845606865551391),(72,8670987630975894544529),(78,1121522763267702956),(80,105565598990369),(81,53197348294050998475030558),(86,1080969471202172961),(88,837770147750158471),(89,74960263707529947191369760),(90,869292046606090270),(92,1080966722422579231),(93,1135043461646614556),(100,9298240006267967332527),(102,8117414157133615882380),(110,1747451636638908488),(114,131953609867318),(121,63474287689954817223704636),(128,1751918947952836614),(130,9187564019033769893918),(131,32439284351002),(133,9187320821355289894942),(149,1085473624813707417),(161,32342566095828766847066163),(167,130304208887976),(168,1080966171056357408),(170,138551351017505),(190,8670839012187721556136),(192,12214255649),(193,8486344547104082747565),(202,6457108059072762208278),(205,126449676312611),(210,12147884065),(211,544997684231807063),(212,124806650757288),(219,810744701695393960),(226,9150666051479267565737),(235,76471679322055653175992350),(239,16912449569),(247,71031845229234590057611402),(256,72846451466283398330064929),(259,2398342472198973997071),(262,914292853273387078),(275,1053944578930204810),(279,1058470169931014317),(283,12886179873),(295,128658296299616),(302,72844901867723612891709593),(309,7121289985399368458273),(313,1117024657037000736),(318,98967590600871),(320,842273747176202390),(325,7121285482350973812889),(332,869290946961055897),(356,136352327729185),(357,72846488553457116522078378),(381,1058470170803470504),(394,1121528812326477993),(400,1135043452049481758),(425,1139539910891790493),(450,1053968768856514614),(454,8486322025807008301209),(473,704545),(476,819702966171983895),(485,1085496718316134569),(498,129207784300683),(504,138548935098401),(578,1085481872359006368),(581,819754099772031030),(610,1917155),(611,1884387),(617,8121000024),(642,842273747780214938),(643,891353100192596835057327996998),(694,9150670557827942449320),(802,126449676247070),(889,837768498281513018),(906,47832715681823),(954,128655746220065),(1032,851266649558089786),(1034,1116991675178483801),(1037,136355548889177),(1044,136351656386614),(1047,136351924822074),(1068,47833453682707),(1071,1139516820207960209),(1075,129206173802669),(1095,765696605491224627),(1096,12885540897),(1097,1035933474257379361),(1124,106115020226720),(1131,8389599320),(1148,391843406298734618),(1161,544988887064903712),(1166,106115557187614),(1172,4169428084752130891850),(1182,391843406298734606),(1203,1022423230030520473),(1210,8891875632415135768608),(1214,1085473625686147217),(1215,463919145969901590),(1216,131947905556510),(1224,51132592922694),(1228,842269348994752544),(1236,102816485294234),(1243,1085463728604979342),(1247,103366643761299),(1250,12886081569),(1265,941330944114745423),(1272,463918595744325646),(1274,508960090113040416),(1284,508960089374588960),(1290,98967590600734),(1295,508960090381475872),(1300,864790096045736000),(1304,127008760971398),(1321,1058470170803527855),(1331,102816284008587),(1332,1085496717980590253),(1345,58830784872486),(1360,58830852251686),(1362,72846414752945283790135462),(1388,68725718106141),(1412,8671010152272834715817),(1422,98967590600782),(1432,98967590600800),(1437,1035926881885814886),(1446,6442901527),(1450,869298093920878737),(1493,562982392370028573),(1503,3288653839),(1557,3209999211442194341917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2067758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2e01782930015 0x1b42019c28d0065 0xc2c00c80650716 0x2c1348293000e) (w 0x12fc2088033005e 0x840018227008e 0x14008801f0012 0x27c40b086d48007)) (q (w 0xe455087988017 0x2c1dc86d4805f 0x704132807113e2 0x13d400c8023005e) (w 0x8fc2bf84110afa 0xc0d98287071a 0x4400280090042 0x81c0b04003803e))) (q (q (w 0x1cfc5a686d90017 0xc017c76d0eae 0x7044db4003803e 0x1b941db80651506) (w 0x1f4c041879d0fb2 0xce00c80090042 0x1d1459d808b11f1 0x14201cc0190dbe)) (q (w 0x5740b0811700e2 0x13427a801c808f 0x3dc1c2848b09c2 0x119c00c804708b6) (w 0x2854082810a803b 0xc4c01c801d009b 0x24010846f0066 0x10439d401d8032)))) (q (q (q (w 0x1b4201cc0f70dda 0xcc269803912ea 0x1400c803b00ea 0xce001801f0022) (w 0xe607b87410071 0x10440198315009a 0x7401d84bf00ea 0x1400880090042)) (q (w 0x76001801f0032 0x8400e82870305 0x44001801f0012 0x6402786d88007) (w 0x652001c003003e 0xa0453380e105e2 0x4e01280090026 0x1b5c00982131331))) (q (q (w 0x1ba009c0250ed6 0xedc04384651322 0x1e7438887c7143e 0x124236846f1036) (w 0x1f4200ec16102ba 0x10200fc79713ea 0xc1413940258336 0x2418287d28067)) (q (w 0x6c01e8a1e8083 0x1c443e3841908b6 0x11bc40d801d0f3a 0x242378041060a) (w 0x1e6a00dc0110006 0x7c2698025034e 0xc009801b0066 0x6e00480210022))))) (q (q (q (q (w 0x27c41c58bbf1505 0x1b7c4c086e10c8a 0x6c00ec6d50da2 0xc00480210026) (w 0x1eea009c011000a 0x2400dc03f060a 0x1ee43c880258f42 0xc00987b70f6a)) (q (w 0xea009c0050022 0x3dc00540338072 0x643bb87610e92 0x40426780dc8017) (w 0x27c4261808709c2 0x12c4c8885907ba 0x287c1db89290832 0x2824037403d8336))) (q (q (w 0x73c2c88bbf0092 0xacc49e88f9011e 0x1e6439d87530986 0x2c01e87930df2) (w 0x74019846908da 0x1400880030046 0x4c01780130032 0x8e18980468017)) (q (w 0xbe00480750fa6 0x73c04081010c85 0x130c541893d0a0e 0x21643eb87c30e92) (w 0x11b401783b7007a 0x24010846f08d2 0xc0cd801d0016 0x440098019000a)))) (q (q (q (w 0xec01c801e805f 0x1cec00088f8803f 0x7c01787970f32 0x24010824b003a) (w 0x6400280110006 0x6005831d0026 0x7600480f70045 0x8401f87bb0db2)) (q (w 0x1edc00580190012 0x1ee400887b5000a 0x4c000873f0006 0xbea000c0010f22) (w 0xedc056802d041a 0x2714448805705ee 0x131c00480211126 0xe00083b30022))) (q (q (w 0xb22002c2931549 0x14056803f060a 0x7044e280090042 0x224c1d983b71506) (w 0x2e00087750022 0x141402283011451 0x2c014813302f2 0x130c1db84e109ea)) (q (w 0x224c11b89c51122 0xecc00880090042 0xe00180010eea 0x1234117806b0199) (w 0xb417d8b310112 0xf9404882f70162 0x4426380090042 0x271411b800302ca)))))) (q (q (q (q (q (w 0x143dc400b8002 0x1edc0048021004a 0x1141498084800b 0x1400d81330172) (w 0x2a0c27081c109ea 0x240108791076e 0x271436c87b70766 0x93c3da8001046e)) (q (w 0xe00880030016 0x11bc2a688d702a9 0x80404e82c90ada 0x240108a690526) (w 0xecc4e28003098e 0x1b42002c0010022 0x41c192838302ae 0x294c050400b8566))) (q (q (w 0x14e410185710016 0xf644f885310a6e 0x1405689290832 0x131c00480211122) (w 0x224c00181810766 0x1602002c0010022 0x2e14989b713c6 0xf7403781430b21)) (q (w 0x2b449484f907b6 0x73c26784f50016 0xedc54184e10382 0xecc00480210336) (w 0x130c4e280030302 0x143ba80111126 0x1600088910002 0x274164807b00f9)))) (q (q (q (w 0x240108a690526 0x1e444bf89c5098e 0xc0c086d901ee 0xecc00880050f6a) (w 0x1c5436c40138002 0xc0c083b3000a 0xd4c064401b8002 0x131c00480210026)) (q (w 0x4e00082370022 0x9c40884ad00f1 0x13d400587b901e6 0x93c54184e10382) (w 0x4cc00980370f6e 0x1194219801b0142 0x240108791076e 0x8dc00887b502ca))) (q (q (w 0x1436c80f7138a 0x400181810766 0x91c10b82ca8003 0x64c183897d036e) (w 0xe1e582910012 0xf2c001817d0029 0x4004812b0522 0x2e41480e4800b)) (q (w 0x2c615882f02a1 0x23240db885f0176 0xa3c18681930622 0xc400c8009002a) (w 0x9f4518400b8002 0x259c1868007800e 0x4600483070532 0x4dc0f7807102bd))))) (q (q (q (q (w 0x26a44df81170922 0x18c58481a906b6 0x2c01580c9043e 0x1600080050022) (w 0x24095800300a5 0xa64006800e8007 0x2418681a500a6 0x1d5c4478baa801b)) (q (w 0x77c05d849102da 0xa6442f821710ce 0x2d5414588c9036e 0xc006828f0622) (w 0x140b28181061a 0xe00080310012 0x20a2002c0630001 0x104425f89130166))) (q (q (w 0xc4418381b7090a 0x6400480150326 0xa4400880350062 0x972007c06d0002) (w 0xa44036800f000a 0x22007c0010012 0x712009c001060e 0x140098007061e)) (q (w 0x1314008800f0016 0xfc2003c0030002 0x4442f823b00ba 0xcf414588c9036e) (w 0x34135830d051e 0x2401a800702ca 0x2401080030002 0x53c188856c8007)))) (q (q (q (w 0x841488031071a 0xc340c988c90012 0x1e00480210522 0xc000812b002e) (w 0x1da007c0090042 0x2cc40db86f3051e 0xc1c14c830d163a 0x401880190016)) (q (w 0x3c00480210006 0xe3411d81b68017 0xc341478b551192 0x840188165001a) (w 0xc3c032400d8012 0x1c021825d006a 0x131c01880190522 0x2c0048021000a))) (q (q (w 0x1e0008003001a 0x14245801d1029 0x4c0188019003e 0x8426380c9006a) (w 0x2c01580070012 0xc340008003001a 0xc82001c0010012 0x540c9831103ae)) (q (w 0xc400c86d900d2 0x2401080030002 0x9ac05186e4800b 0x247403f80b515b2) (w 0x9c36c80690d4a 0x84002831d0056 0x180010012 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h64 h92 h95 h97 h109 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2067758 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 (R u82 Z1011 82) 92),(R u98 Z1948 98),Z3449⟩,⟨Z315,Z1202,Z2265,Z3918⟩,⟨(R (R Z560 u79 79) u107 107),(R u92 Z1428 92),Z2665,(R Z3999 u112 112)⟩,⟨Z792,Z1606,(R (R Z2910 u119 119) u128 128),(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),Z1065,Z2028,Z3635⟩,⟨(R Z378 u136 136),Z1228,(R Z2351 u45 45),Z3938⟩,⟨Z626,Z1453,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4022 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2978,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z184,(R u82 Z1113 82),(R u34 Z2122 34),Z3774⟩,⟨(R u1 Z417 1),(R Z1285 u121 121),Z2488,Z3957⟩,⟨Z681,Z1502,Z2762,Z4042⟩,⟨Z917,(R u34 Z1801 34),(R u92 Z3113 92),Z4144⟩⟩,⟨⟨Z244,(R (R Z1177 u95 95) u119 119),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3898⟩,⟨Z512,Z1355,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3976 u79 79)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1530,Z2804,Z4061⟩,⟨Z960,(R Z1877 u45 45),(R Z3229 u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1037,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3496⟩,⟨Z319,Z1213,(R (R Z2272 u107 107) u112 112),Z3922⟩,⟨(R u92 Z594 92),(R u92 Z1433 92),Z2678,Z4006⟩,⟨Z796,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u57 Z2922 57),Z4095⟩⟩,⟨⟨(R u65 Z117 65),Z1076,Z2056,Z3665⟩,⟨Z387,Z1235,(R u109 Z2363 109),Z3942⟩,⟨(R Z644 u45 45),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2732,Z4027⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z3007,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),Z1126,(R u98 Z2151 98),Z3813⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R (R Z2539 u97 97) u121 121),(R Z3962 u79 79)⟩,⟨Z718,Z1507,Z2778,Z4046⟩,⟨Z934,(R u98 Z1826 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4150⟩⟩,⟨⟨Z283,Z1182,Z2224,Z3902⟩,⟨Z519,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2624,Z3981⟩,⟨Z779,Z1535,Z2875,(R Z4067 u103 103)⟩,⟨Z964,Z1905,Z3321,Z964⟩⟩⟩,⟨⟨⟨Z88,Z1046,Z2011,Z3506⟩,⟨Z332,Z1217,(R u111 (R u109 Z2317 109) 111),(R Z3928 u103 103)⟩,⟨(R u92 Z607 92),(R u92 Z1439 92),Z2682,Z4013⟩,⟨Z817,Z1646,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1083 18),(R (R Z2062 u103 103) u112 112),Z3701⟩,⟨Z399,Z1247,Z2375,Z3946⟩,⟨(R u109 Z653 109),Z1490,(R (R Z2747 u119 119) u125 125),Z4032⟩,⟨(R u82 Z903 82),Z1746,(R Z3016 u121 121),(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z1135,(R u98 Z2160 98),Z3848⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),(R Z3966 u79 79)⟩,⟨Z722,Z1513,Z2783,Z4051⟩,⟨Z938,(R u98 Z1837 98),Z3220,Z4154⟩⟩,⟨⟨Z300,Z1190,Z2230,(R Z3907 u107 107)⟩,⟨Z528,Z1381,(R (R Z2645 u119 119) u123 123),Z3985⟩,⟨Z783,Z1540,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4072⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z3352,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1057,Z2019,Z3525⟩,⟨(R (R Z352 u79 79) u103 103),Z1224,Z2342,Z3933⟩,⟨Z619,(R u92 Z1444 92),Z2699,Z4017⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),(R u57 Z2969 57),(R Z4109 u103 103)⟩⟩,⟨⟨Z139,(R u82 Z1103 82),(R Z2086 u45 45),Z3749⟩,⟨Z404,Z1262,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3952 u112 112)⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2753,Z4036⟩,⟨(R u82 Z910 82),Z1764,(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2174,Z3868⟩,⟨(R u65 Z452 65),(R u92 (R u82 Z1329 82) 92),(R u98 (R u82 Z2586 82) 98),(R (R Z3972 u79 79) u112 112)⟩,⟨Z729,Z1525,Z2794,Z4057⟩,⟨Z949,Z1852,(R (R Z3224 u125 125) u128 128),Z4160⟩⟩,⟨⟨Z308,Z1197,Z2236,Z3912⟩,⟨Z532,(R u92 Z1424 92),Z2653,(R Z3993 u103 103)⟩,⟨Z787,Z1546,Z2904,Z4077⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1936 98),Z3428,(R u92 (R u82 Z998 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1023,Z1959,Z3488⟩,⟨Z316,Z1210,Z2269,(R Z3919 u79 79)⟩,⟨Z565,(R u92 Z1429 92),Z2670,(R Z4000 u112 112)⟩,⟨Z793,Z1620,(R Z2911 u128 128),Z4088⟩⟩,⟨⟨(R u1 Z103 1),Z1070,Z2029,Z3639⟩,⟨Z380,Z1229,(R Z2354 u45 45),Z3939⟩,⟨Z630,Z1455,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4023 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),Z2991,(R Z4116 u107 107)⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R u34 Z2125 34),Z3793⟩,⟨(R u1 Z421 1),(R Z1286 u121 121),(R u57 Z2499 57),Z3959⟩,⟨Z691,Z1503,Z2767,Z4043⟩,⟨Z922,(R u34 Z1811 34),(R (R Z3118 u123 123) u128 128),Z4145⟩⟩,⟨⟨Z275,(R (R Z1179 u95 95) u119 119),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3899⟩,⟨Z513,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3977 u79 79)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1532,Z2805,Z4063⟩,⟨Z961,(R u109 Z1886 109),Z3317,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1038,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3498⟩,⟨Z320,Z1214,(R (R Z2274 u107 107) u112 112),Z3923⟩,⟨(R u92 Z597 92),(R u92 Z1436 92),Z2679,Z4008⟩,⟨Z797,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z4099⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),Z3666⟩,⟨Z388,Z1236,(R u109 Z2364 109),Z3943⟩,⟨Z650,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2733,Z4028⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),Z3010,(R Z4120 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1129,(R u98 Z2152 98),Z3816⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),Z2541,(R Z3963 u79 79)⟩,⟨Z719,Z1509,Z2779,Z4048⟩,⟨Z935,(R u98 Z1827 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4151⟩⟩,⟨⟨Z287,Z1184,Z2226,Z3903⟩,⟨Z522,(R u92 Z1369 92),(R (R Z2641 u119 119) u123 123),Z3982⟩,⟨Z780,Z1536,Z2878,(R Z4068 u107 107)⟩,⟨Z967,(R u34 Z1910 34),Z3325,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1051,Z2013,Z3521⟩,⟨(R (R Z348 u79 79) u103 103),Z1218,(R (R u109 Z2327 109) u125 125),(R Z3929 u107 107)⟩,⟨(R u92 Z610 92),(R u92 Z1440 92),Z2690,Z4014⟩,⟨Z820,(R u92 Z1649 92),Z2965,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1087 18),Z2064,Z3704⟩,⟨Z400,(R u57 Z1248 57),Z2446,Z3947⟩,⟨(R u109 Z654 109),(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),Z4033⟩,⟨(R u82 Z906 82),Z1751,Z3071,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1141,(R u98 Z2163 98),Z3849⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),(R Z3967 u79 79)⟩,⟨Z723,Z1515,Z2787,(R Z4053 u103 103)⟩,⟨Z940,(R u98 Z1838 98),Z3221,Z4156⟩⟩,⟨⟨Z302,Z1191,Z2231,(R Z3909 u112 112)⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3986⟩,⟨Z784,Z1541,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4073⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),Z3357,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1058,Z2020,Z3602⟩,⟨Z353,Z1225,Z2343,Z3934⟩,⟨Z620,(R u92 Z1446 92),Z2700,Z4018⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R u57 Z2971 57),(R Z4110 u103 103)⟩⟩,⟨⟨Z147,(R u82 Z1107 82),(R u109 Z2097 109),Z3756⟩,⟨Z405,Z1264,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3953⟩,⟨Z674,(R (R Z1499 u95 95) u125 125),Z2755,(R Z4038 u103 103)⟩,⟨(R u82 Z912 82),Z1766,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2179,Z3895⟩,⟨Z486,(R u82 Z1331 82),(R u98 (R u82 Z2587 82) 98),(R Z3973 u79 79)⟩,⟨Z735,Z1527,Z2795,Z4058⟩,⟨Z950,Z1855,(R (R Z3225 u125 125) u128 128),Z4161⟩⟩,⟨⟨Z309,Z1199,Z2240,Z3914⟩,⟨Z534,(R u92 Z1425 92),Z2654,(R Z3994 u103 103)⟩,⟨Z789,Z1547,(R (R Z2906 u119 119) u128 128),Z4078⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3445,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1025,Z1962,Z3493⟩,⟨Z317,Z1211,(R (R Z2270 u107 107) u112 112),Z3920⟩,⟨(R (R Z588 u28 28) u140 140),(R u92 Z1430 92),Z2671,Z4002⟩,⟨Z794,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u57 Z2920 57),Z4091⟩⟩,⟨⟨(R u1 Z104 1),Z1072,Z2031,Z3641⟩,⟨Z382,Z1231,(R u109 Z2361 109),(R Z3940 u79 79)⟩,⟨Z632,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),Z3003,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1119 82),(R u34 Z2128 34),Z3795⟩,⟨(R u1 Z423 1),Z1288,Z2511,Z3960⟩,⟨Z701,Z1504,Z2768,Z4044⟩,⟨Z924,(R u34 Z1813 34),Z3177,Z4146⟩⟩,⟨⟨Z276,(R (R Z1180 u95 95) u119 119),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3900⟩,⟨Z517,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3979 u79 79)⟩,⟨Z777,Z1533,Z2859,Z4064⟩,⟨Z962,(R u109 Z1898 109),Z3318,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1039,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3500⟩,⟨Z323,Z1215,(R u111 (R u109 Z2304 109) 111),Z3924⟩,⟨(R u92 Z603 92),(R u92 Z1437 92),Z2680,Z4009⟩,⟨Z814,(R u92 Z1643 92),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z4101⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1081 18),(R (R Z2059 u103 103) u112 112),Z3670⟩,⟨Z389,(R u57 Z1239 57),(R u109 Z2365 109),Z3944⟩,⟨(R u109 Z651 109),Z1478,Z2736,Z4029⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R Z3013 u121 121),(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1130,(R u98 Z2154 98),Z3817⟩,⟨(R u65 Z437 65),(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2551 18) 34),(R Z3964 u79 79)⟩,⟨Z720,Z1510,Z2781,Z4049⟩,⟨Z936,(R u98 Z1828 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4152⟩⟩,⟨⟨Z288,Z1187,Z2228,Z3904⟩,⟨Z524,(R u92 Z1370 92),(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨Z781,Z1538,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4070 u112 112)⟩,⟨Z970,(R u34 Z1911 34),Z3327,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1052,Z2014,Z3522⟩,⟨(R (R Z350 u79 79) u103 103),Z1222,Z2329,(R Z3931 u112 112)⟩,⟨Z613,(R u92 Z1441 92),Z2691,Z4015⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1656 u95 95) u128 128),(R u57 Z2966 57),(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1089 18),(R u57 Z2067 57),Z3706⟩,⟨Z402,(R u57 Z1251 57),Z2448,(R Z3949 u103 103)⟩,⟨(R u109 Z663 109),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4034⟩,⟨(R u82 Z907 82),Z1752,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2166,Z3854⟩,⟨(R u65 Z447 65),(R u92 (R u82 Z1325 82) 92),(R u98 (R u82 Z2577 82) 98),(R (R Z3969 u79 79) u103 103)⟩,⟨Z725,Z1516,Z2788,(R Z4054 u107 107)⟩,⟨Z941,(R u98 Z1839 98),Z3222,Z4157⟩⟩,⟨⟨Z304,Z1192,Z2233,Z3910⟩,⟨Z530,(R u92 Z1421 92),Z2647,Z3987⟩,⟨Z785,Z1542,Z2897,Z4074⟩,⟨(R u18 Z983 18),(R u34 Z1923 34),Z3359,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1063,Z2021,Z3613⟩,⟨(R Z375 u136 136),Z1226,Z2344,Z3935⟩,⟨Z621,Z1447,Z2710,Z4019⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R u57 Z2972 57),(R Z4112 u103 103)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1108 82),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3765⟩,⟨Z406,Z1267,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3954⟩,⟨Z675,Z1500,Z2756,(R Z4039 u107 107)⟩,⟨(R u82 Z914 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3111,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1161,Z2185,Z3896⟩,⟨Z497,(R u82 Z1332 82),Z2594,(R Z3974 u79 79)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1528,Z2799,Z4059⟩,⟨Z952,Z1868,(R (R Z3226 u125 125) u128 128),Z4163⟩⟩,⟨⟨Z310,Z1200,Z2241,Z3916⟩,⟨Z541,(R u92 Z1426 92),Z2655,(R Z3995 u107 107)⟩,⟨Z790,Z1551,(R (R Z2907 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1942 98),Z3446,(R u92 (R u82 Z1007 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1027,Z1965,Z3495⟩,⟨Z318,Z1212,(R (R Z2271 u107 107) u112 112),Z3921⟩,⟨(R (R Z590 u28 28) u140 140),(R u92 Z1432 92),Z2673,Z4005⟩,⟨Z795,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u57 Z2921 57),Z4093⟩⟩,⟨⟨(R u65 Z115 65),Z1074,Z2053,Z3661⟩,⟨Z383,Z1234,(R u109 Z2362 109),Z3941⟩,⟨(R Z643 u45 45),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4026⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z3004,(R Z4118 u107 107)⟩⟩,⟨⟨Z194,(R u82 Z1120 82),(R u34 Z2134 34),Z3799⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),(R (R Z2538 u97 97) u121 121),(R Z3961 u79 79)⟩,⟨Z713,Z1506,Z2776,Z4045⟩,⟨Z926,(R u34 Z1814 34),Z3194,Z4149⟩⟩,⟨⟨Z281,(R (R Z1181 u95 95) u119 119),Z2223,Z3901⟩,⟨Z518,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3980 u79 79)⟩,⟨Z778,Z1534,Z2871,Z4065⟩,⟨Z963,(R (R Z1901 u97 97) u103 103),Z3319,Z963⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1044,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3505⟩,⟨Z329,Z1216,(R u111 (R u109 Z2306 109) 111),Z3925⟩,⟨(R u92 Z605 92),(R u92 Z1438 92),Z2681,Z4010⟩,⟨Z815,(R u92 Z1644 92),(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1082 18),(R (R Z2061 u103 103) u112 112),Z3697⟩,⟨Z395,(R u57 Z1242 57),Z2374,Z3945⟩,⟨Z652,Z1479,Z2745,Z4030⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3015 u121 121),(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1132,(R u98 Z2157 98),Z3823⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),(R Z3965 u79 79)⟩,⟨Z721,Z1512,Z2782,Z4050⟩,⟨Z937,(R u98 Z1836 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z4153⟩⟩,⟨⟨(R Z296 u66 66),Z1189,Z2229,(R Z3906 u103 103)⟩,⟨Z525,(R u92 Z1375 92),(R Z2643 u119 119),Z3984⟩,⟨Z782,Z1539,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4071⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z3328,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1053,Z2016,Z3524⟩,⟨(R (R Z351 u79 79) u103 103),Z1223,Z2341,Z3932⟩,⟨Z618,(R u92 Z1442 92),Z2697,Z4016⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),(R u57 Z2968 57),(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1094 18),(R u57 Z2080 57),Z3745⟩,⟨Z403,(R u57 Z1254 57),Z2450,(R Z3950 u107 107)⟩,⟨(R u109 Z664 109),(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4035⟩,⟨(R u82 Z909 82),Z1763,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2172,Z3866⟩,⟨(R u65 Z449 65),(R u92 (R u82 Z1328 82) 92),(R u98 (R u82 Z2583 82) 98),(R (R Z3970 u79 79) u107 107)⟩,⟨Z726,Z1520,Z2793,(R Z4056 u112 112)⟩,⟨Z948,Z1850,Z3223,Z4158⟩⟩,⟨⟨Z307,Z1196,Z2235,Z3911⟩,⟨Z531,(R u92 Z1423 92),Z2652,Z3988⟩,⟨Z786,Z1545,Z2898,Z4075⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z3385,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1064,Z2025,Z3632⟩,⟨(R Z377 u136 136),Z1227,Z2345,Z3936⟩,⟨Z624,Z1452,Z2719,Z4020⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),Z2977,(R Z4113 u103 103)⟩⟩,⟨⟨Z172,(R u82 Z1109 82),Z2117,Z3773⟩,⟨(R u1 Z411 1),Z1273,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3956⟩,⟨Z680,Z1501,Z2761,(R Z4041 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),(R u92 Z3112 92),Z4142⟩⟩,⟨⟨(R u65 Z239 65),(R Z1176 u95 95),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3897 u79 79)⟩,⟨Z498,Z1341,Z2598,(R Z3975 u79 79)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1529,Z2802,Z4060⟩,⟨Z953,(R Z1874 u45 45),(R (R Z3227 u125 125) u128 128),Z4164⟩⟩,⟨⟨Z314,Z1201,Z2242,Z3917⟩,⟨Z546,(R u92 Z1427 92),Z2664,(R Z3996 u107 107)⟩,⟨Z791,Z1552,(R (R Z2909 u119 119) u128 128),(R Z4081 u107 107)⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3447,(R u82 Z1009 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
