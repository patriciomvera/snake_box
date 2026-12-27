import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 118211594469526) (lf 126454307012636)) (node (lf 1187857) (lf 35737953443865) (lf 127558852821190) (lf 15369502784)) (node (lf 1269787) (lf 680003) (lf 16712114389) (lf 1269787)) (node (lf 1876149) (lf 114912858267791) (lf 3162407) (lf 1876149))) (node (node (lf 13355901063) (lf 132503030800529) (lf 136903761928345) (lf 15435874339)) (node (lf 7674566190327676371080) (lf 136902151184553) (lf 136905372803241) (lf 136353267253326)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 2039929) (lf 8117414157133615939724)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 3342709) (lf 8486322021408760414342))) (node (node (lf 10403045515) (lf 12416622771) (lf 6376087639) (lf 126455514972206)) (node (lf 1237015) (lf 106115557138589) (lf 1080994217999302828) (lf 15436914790)) (node (lf 4362346521) (lf 14564335817) (lf 2007229) (lf 4362346521)) (node (lf 94569476931722) (lf 118211795902611) (lf 126453501706256) (lf 94569476931722))) (node (node (lf 1140973575) (lf 4353710854812276670486) (lf 63229100089443) (lf 136351656640566)) (node (lf 963870385950048390) (lf 1581121) (lf 132507057856689) (lf 16643981426)) (node (lf 319523) (lf 14027432139) (lf 909375) (lf 319523)) (node (lf 4058562945784431853606) (lf 14832803989) (lf 10201374744) (lf 4058562945784431853606)))) (node (node (node (lf 1204363) (lf 132503030849709) (lf 136903762043093) (lf 136349911810076)) (node (lf 97316511015053) (lf 101717107974297) (lf 127558852591782) (lf 12885835840)) (node (lf 50031738724379) (lf 1745097) (lf 1117027413064843444) (lf 50031738724379)) (node (lf 88859811120682653817520134) (lf 936862535504150670) (lf 3178821) (lf 88859811120682653817520134))) (node (node (lf 84122371432583) (lf 8855301943827497320592) (lf 423388948615282714) (lf 933923)) (node (lf 1812127763) (lf 9150449853405433594024) (lf 9150634525732254580904) (lf 14362165334)) (node (lf 2214813711) (lf 118211393151111) (lf 4722911483302723125304) (lf 2214813711)) (node (lf 12416524455) (lf 132505178595473) (lf 3219847) (lf 12416524455))) (node (node (lf 13624500363) (lf 12685090997) (lf 778327) (lf 136351119769646)) (node (lf 5838675991) (lf 12953559197) (lf 7584210991) (lf 1876082)) (node (lf 35736342700049) (lf 14564270217) (lf 16443613373) (lf 35736342700049)) (node (lf 7315234859) (lf 14363025554) (lf 136349106503696) (lf 7315234859))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 860261) (lf 14362001466)) (node (lf 101715631349911) (lf 4722659250934043246624) (lf 132506990739632) (lf 101715631349911)) (node (lf 1400995) (lf 14832771277) (lf 8658034753) (lf 1400995)) (node (lf 97318524510375) (lf 48934106587159) (lf 131951596797976) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 106114751783057) (lf 136903762043081) (lf 475171)) (node (lf 97317584773263) (lf 136902151184567) (lf 66528037642313) (lf 933955)) (node (lf 1286173) (lf 1876181) (lf 8121147447) (lf 1286173)) (node (lf 127005875314855) (lf 1712209) (lf 3318163) (lf 127005875314855))) (node (node (lf 900812294115631238) (lf 63225878470707) (lf 51133398229021) (lf 100067235512366)) (node (lf 12013707411) (lf 279256166205636650) (lf 495455339819909162) (lf 827482)) (node (lf 423372451980984334) (lf 1035941177416278150) (lf 136904835801273) (lf 423372451980984334)) (node (lf 15637815465) (lf 16174948553) (lf 95667175669776) (lf 15637815465))) (node (node (lf 86321394720907) (lf 16443220149) (lf 14832771233) (lf 117659958689846)) (node (lf 100615582834823) (lf 4362592315) (lf 7449927759) (lf 131956831289446)) (node (lf 106113677893777) (lf 50033081294923) (lf 1056887) (lf 106113677893777)) (node (lf 12685025453) (lf 14564368595) (lf 95667712540696) (lf 12685025453))) (node (node (lf 96216999387275) (lf 100617260679318) (lf 1908965) (lf 15435874362)) (node (lf 101715631349897) (lf 106115288670369) (lf 531488535422451794) (lf 101715631349897)) (node (lf 1384611) (lf 14832738445) (lf 3195139) (lf 1384611)) (node (lf 792729753094504590) (lf 4353854988144777674774) (lf 95667980976156) (lf 792729753094504590)))) (node (node (node (lf 10134610055) (lf 132504104607917) (lf 136903762026649) (lf 14362632278)) (node (lf 114909770817677) (lf 106115288703129) (lf 132506789404841) (lf 126457662455886)) (node (lf 121508719730829) (lf 56630687948871) (lf 7986798679) (lf 121508719730829)) (node (lf 127005875298439) (lf 14027448525) (lf 3244397) (lf 127005875298439))) (node (node (lf 5033517067) (lf 98968060313746) (lf 14832738461) (lf 117659421818926)) (node (lf 7748434236364146507923) (lf 1548349) (lf 16175177933) (lf 16107044954)) (node (lf 2214830105) (lf 3837319128084159971336) (lf 136904768684216) (lf 2214830105)) (node (lf 1400875) (lf 1728595) (lf 113259361976336) (lf 1400875))) (node (node (lf 918828891648401546) (lf 65424633159703) (lf 14765719712) (lf 126456051843126)) (node (lf 819738705199775878) (lf 516155) (lf 62129722695761) (lf 933994)) (node (lf 10805780625) (lf 13826097355) (lf 974959) (lf 10805780625)) (node (lf 15906349229) (lf 14832836821) (lf 10201096216) (lf 15906349229))) (node (node (lf 113811198697611) (lf 35737953558553) (lf 4353927054535982596166) (lf 16643981370)) (node (lf 7969822190145161576596) (lf 106115489988768) (lf 2007157) (lf 7969822190145161576596)) (node (lf 1482921) (lf 4058707078566841499718) (lf 3350935) (lf 1482921)) (node (lf 96218677297294) (lf 118211661586583) (lf 113260167282716) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 1777753) (lf 10469851164)) (node (lf 2951695242168969052172) (lf 66524816023577) (lf 127558852821158) (lf 126456722931776)) (node (lf 1946378259) (lf 811075) (lf 16712114357) (lf 1946378259)) (node (lf 1026919682631073954) (lf 113813078204559) (lf 3326247) (lf 1026919682631073954))) (node (node (lf 13356032135) (lf 132504104607889) (lf 9150562459341049888920) (lf 15436374118)) (node (lf 7674638256168252850316) (lf 136902151184537) (lf 136904835670185) (lf 14362034262)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 4722911483303528562776) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 114912858284177) (lf 3252619) (lf 3825541159))) (node (node (lf 11476787339) (lf 12685058227) (lf 6376087631) (lf 11677810734)) (node (lf 1677910035) (lf 12953559221) (lf 7584211051) (lf 1876074)) (node (lf 4362346513) (lf 15638077641) (lf 1941725) (lf 4362346513)) (node (lf 95668988559498) (lf 14363033811) (lf 9664544784) (lf 95668988559498))) (node (node (lf 43431850270727) (lf 101717107859607) (lf 106993846205060452603936802) (lf 12885426234)) (node (lf 31337759301641) (lf 2398355985748246003744) (lf 132507057660081) (lf 31337759301641)) (node (lf 417827) (lf 14832738507) (lf 778303) (lf 417827)) (node (lf 4058562945784431853582) (lf 16443416725) (lf 15369175064) (lf 4058562945784431853582)))) (node (node (node (lf 1335435) (lf 106114751783081) (lf 14564384969) (lf 11678277678)) (node (lf 114908697059469) (lf 136901614297269) (lf 127008761233574) (lf 136352327729216)) (node (lf 6107389979) (lf 1876169) (lf 8121147507) (lf 6107389979)) (node (lf 100617059377319) (lf 114363102478478) (lf 3342661) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 8855301943827497287824) (lf 423388948615217178) (lf 1335410)) (node (lf 5570224147) (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 131955757547606)) (node (lf 279240770828025870) (lf 127007486173319) (lf 136905641238745) (lf 279240770828025870)) (node (lf 15637749927) (lf 16174948557) (lf 83572547584016) (lf 15637749927))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 778319) (lf 12214288438)) (node (lf 47832447000599) (lf 12685058205) (lf 7449960551) (lf 16643981413)) (node (lf 88521223381137) (lf 15638012041) (lf 16443482301) (lf 88521223381137)) (node (lf 11879686315) (lf 1744981) (lf 85772107743256) (lf 11879686315))) (node (node (lf 5301723147) (lf 101167352135830) (lf 893029) (lf 737338)) (node (lf 119307817394327) (lf 106115557171377) (lf 132506990543024) (lf 119307817394327)) (node (lf 1466531) (lf 15906513101) (lf 8657969217) (lf 1466531)) (node (lf 97318524510351) (lf 65426780905495) (lf 10201481240) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 132504104607919) (lf 136903762043033) (lf 1335354)) (node (lf 114909770817679) (lf 101717107875993) (lf 108807751488355205353373736) (lf 117661569302606)) (node (lf 103914386186381) (lf 125358554317000) (lf 7986896999) (lf 103914386186381)) (node (lf 100617059360903) (lf 62127843434569) (lf 3162467) (lf 100617059360903))) (node (node (lf 900812294652502150) (lf 92487031319405306755432466) (lf 1810645) (lf 11677417518)) (node (lf 12013723795) (lf 279256166205636634) (lf 495454789460115498) (lf 1876058)) (node (lf 423372451980951566) (lf 1035945575462789254) (lf 136905574121688) (lf 423372451980951566)) (node (lf 12416524425) (lf 14027399313) (lf 100065222246416) (lf 12416524425))) (node (node (lf 112710479126669) (lf 1499191) (lf 14564335777) (lf 12214550582)) (node (lf 118209782161559) (lf 4362592311) (lf 7449927727) (lf 15435972710)) (node (lf 10805813393) (lf 58829979639883) (lf 1056879) (lf 10805813393)) (node (lf 11879686285) (lf 14832804051) (lf 100065759117336) (lf 11879686285))) (node (node (lf 113809185431691) (lf 1515577) (lf 1941733) (lf 868410)) (node (lf 119309428072601) (lf 869298094524989600) (lf 531488535422451762) (lf 119309428072601)) (node (lf 1417379) (lf 15906480269) (lf 3260675) (lf 1417379)) (node (lf 96768768688294) (lf 4353854987594686316566) (lf 100066027552796) (lf 96768768688294)))) (node (node (node (lf 11208351879) (lf 132503030833297) (lf 16711885001) (lf 737315)) (node (lf 114910844559497) (lf 136902151184565) (lf 136904835915977) (lf 13825294414)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 7986798647) (lf 6936696433977169445004)) (node (lf 6715398561535624495238) (lf 132505178595533) (lf 3285391) (lf 6715398561535624495238))) (node (node (lf 9597722763) (lf 3825639475) (lf 1810589) (lf 11677679662)) (node (lf 117110136316053) (lf 35738222026805) (lf 16175177901) (lf 933978)) (node (lf 2214830097) (lf 14027399367) (lf 1121530463204868280) (lf 2214830097)) (node (lf 58827831894059) (lf 63228026200147) (lf 117657408552976) (lf 58827831894059))) (node (node (lf 918828892453707914) (lf 4353710855362368127014) (lf 14765654176) (lf 12214681654)) (node (lf 963853893275631750) (lf 4228309039) (lf 70926084186161) (lf 16643981418)) (node (lf 12953329817) (lf 13691871370) (lf 974943) (lf 12953329817)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 113259898847256) (lf 8707709976289488486540))) (node (node (lf 113811198697607) (lf 66524816023607) (lf 4353927054535982596134) (lf 113262583201856)) (node (lf 7969822186296669536392) (lf 106115221553312) (lf 66528306159669) (lf 7969822186296669536392)) (node (lf 1876137) (lf 4058707078566841499662) (lf 3178789) (lf 1876137)) (node (lf 1450033) (lf 118761685926086) (lf 117658213859356) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 106114751783085) (lf 66526426882073) (lf 131951865233436)) (node (lf 2951695242168969052168) (lf 66524279021593) (lf 1044962122311188646) (lf 12885770304)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 136905641074869) (lf 3959660571)) (node (lf 1368103) (lf 114363102478534) (lf 3309875) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 7084346957107568115856) (lf 50033349713947) (lf 1335402)) (node (lf 7674638256168252850312) (lf 136901614182553) (lf 9150666052579048063144) (lf 15369683030)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 4722911483303528562744) (lf 8117414157133615890572)) (node (lf 7046766631) (lf 16174948559) (lf 3342711) (lf 7046766631))) (node (node (lf 13624270987) (lf 12148170901) (lf 778331) (lf 131953073193006)) (node (lf 1677910023) (lf 106115557073053) (lf 7584211047) (lf 16108003440)) (node (lf 35736342732825) (lf 14027399305) (lf 1941693) (lf 35736342732825)) (node (lf 1417261) (lf 117661972979858) (lf 131951059927056) (lf 1417261))) (node (node (lf 3154255887) (lf 100617327796375) (lf 15302680738) (lf 548922)) (node (lf 48932092846089) (lf 4722659250934311747616) (lf 132506789224625) (lf 48932092846089)) (node (lf 811043) (lf 15906480331) (lf 576525630872207422) (lf 811043)) (node (lf 4058562945784431820814) (lf 9003002018649834406036) (lf 126454038577176) (lf 4058562945784431820814)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 16711885015) (lf 12214255651)) (node (lf 88520417992841) (lf 106115288719529) (lf 1908841) (lf 737347)) (node (lf 10470252690) (lf 1745101) (lf 8121147495) (lf 10470252690)) (node (lf 127005338443943) (lf 114363102445710) (lf 3211591) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 8855301943827363070096) (lf 423388398255423514) (lf 16643981347)) (node (lf 3422773267) (lf 9150449853405299277976) (lf 495455339820105802) (lf 14362230870)) (node (lf 423355958903881742) (lf 127008023044231) (lf 136905641238713) (lf 423355958903881742)) (node (lf 12416589993) (lf 14027432081) (lf 85771570872336) (lf 12416589993))) (node (node (lf 15944059559947) (lf 16443187381) (lf 14832836817) (lf 105565330604086)) (node (lf 5838921751) (lf 12684992669) (lf 7449960527) (lf 16644874360)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 15906611389) (lf 106113677893785)) (node (lf 12684992683) (lf 6241820755) (lf 10200834072) (lf 12684992683))) (node (node (lf 5301723143) (lf 828762948696850582) (lf 958565) (lf 827450)) (node (lf 101715094462601) (lf 106115557171361) (lf 132506722107568) (lf 101715094462601)) (node (lf 1859747) (lf 14027432077) (lf 3162371) (lf 1859747)) (node (lf 97318524477583) (lf 4353854988144777773126) (lf 136349643374616) (lf 97318524477583)))) (node (node (node (lf 9597689991) (lf 132503030849681) (lf 16711885013) (lf 12886237248)) (node (lf 114910844559503) (lf 136901614297257) (lf 136905372803303) (lf 13825163342)) (node (lf 121506572230797) (lf 1630279) (lf 7986896983) (lf 121506572230797)) (node (lf 127005875364007) (lf 62127843434513) (lf 3228009) (lf 127005875364007))) (node (node (lf 1812062219) (lf 100617462112403) (lf 14832803997) (lf 105564793733166)) (node (lf 14161207443) (lf 279256166205571098) (lf 1941613) (lf 15435874394)) (node (lf 423372451578298382) (lf 7047028807) (lf 136905574121656) (lf 423372451578298382)) (node (lf 15637881001) (lf 16174948497) (lf 9664151568) (lf 15637881001))) (node (node (lf 774704907479523466) (lf 31339772796967) (lf 14765719760) (lf 12214640694)) (node (lf 118209782145171) (lf 4362592303) (lf 7449731119) (lf 136354877866086)) (node (lf 12953329821) (lf 50033081278475) (lf 1056863) (lf 12953329821)) (node (lf 15906250925) (lf 16443416787) (lf 10201022488) (lf 15906250925))) (node (node (lf 96216999387271) (lf 35737953558581) (lf 2007269) (lf 16107044922)) (node (lf 119309428007049) (lf 106115490054320) (lf 531488535422320690) (lf 119309428007049)) (node (lf 1482915) (lf 8707854109071898132620) (lf 3293443) (lf 1482915)) (node (lf 96768768688270) (lf 119311441748119) (lf 10469457948) (lf 96768768688270)))) (node (node (node (lf 13355835527) (lf 106114751733905) (lf 14564270233) (lf 1335386)) (node (lf 114910844690577) (lf 136901614280857) (lf 136904835915945) (lf 131955220676686)) (node (lf 8117288054694580748428) (lf 98531217821735768159698950) (lf 7986667575) (lf 8117288054694580748428)) (node (lf 8486322024707362447522) (lf 114912858316945) (lf 3277173) (lf 8486322024707362447522))) (node (node (lf 10403029131) (lf 4094107701) (lf 14832803997) (lf 11677769774)) (node (lf 954862087250813074) (lf 35738222026797) (lf 132507057627309) (lf 16643981402)) (node (lf 4362346525) (lf 14564270279) (lf 2007277) (lf 4362346525)) (node (lf 96218878664843) (lf 63228026216531) (lf 9664413712) (lf 96218878664843))) (node (node (lf 1171471) (lf 4353710855362368126998) (lf 14497218720) (lf 131953610063926)) (node (lf 963870386017198226) (lf 516151) (lf 70926084153393) (lf 16107061360)) (node (lf 12953329809) (lf 1679437) (lf 974911) (lf 12953329809)) (node (lf 1433647) (lf 14564368533) (lf 117657945423896) (lf 1433647))) (node (node (lf 783705509597364358) (lf 66524279136281) (lf 4353927053985891008550) (lf 117660629778496)) (node (lf 7969822190145161576584) (lf 581699) (lf 13724904574675183108148) (lf 7969822190145161576584)) (node (lf 1482925) (lf 4058707078566841466894) (lf 3260709) (lf 1482925)) (node (lf 35737416622097) (lf 118761685926038) (lf 10469720092) (lf 35737416622097))))) (node (node (node (node (lf 1335431) (lf 97318524526737) (lf 14564384981) (lf 10469916700)) (node (lf 2951695242168969035784) (lf 106115288719541) (lf 1044962122311188646) (lf 131954281152576)) (node (lf 6107144219) (lf 1679561) (lf 16443416757) (lf 6107144219)) (node (lf 56628540203047) (lf 936862535504150670) (lf 3350935) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 8855234388183685070992) (lf 423388948615282762) (lf 16107462768)) (node (lf 7674638256168252833928) (lf 7084382990303170461848) (lf 8855486620552901755048) (lf 126458199326806)) (node (lf 2214813719) (lf 127008023109831) (lf 4722911483303528431672) (lf 2214813719)) (node (lf 11879653543) (lf 14027448465) (lf 3187075) (lf 11879653543))) (node (node (lf 13624369291) (lf 16443154611) (lf 6376054863) (lf 11677876270)) (node (lf 3691192343) (lf 12953559213) (lf 7584211023) (lf 933989)) (node (lf 35736342732817) (lf 15638143177) (lf 16443613405) (lf 35736342732817)) (node (lf 4094009387) (lf 14228807826) (lf 9664610320) (lf 4094009387))) (node (node (lf 5301739535) (lf 828762948696850582) (lf 827491) (lf 13825065018)) (node (lf 101715094462613) (lf 4722659250934311682080) (lf 132506990739664) (lf 101715094462613)) (node (lf 1368227) (lf 13758980237) (lf 8658034801) (lf 1368227)) (node (lf 4058562945234340462606) (lf 1761367) (lf 10201415704) (lf 4058562945234340462606)))) (node (node (node (lf 89070240874630) (lf 132503030849705) (lf 14564384921) (lf 12215148598)) (node (lf 114908697059465) (lf 106115288719513) (lf 66528037642343) (lf 15435874371)) (node (lf 10470252682) (lf 1876173) (lf 8121147479) (lf 10470252682)) (node (lf 100616656707719) (lf 113813011087502) (lf 3277139) (lf 100616656707719))) (node (node (lf 756688309946753158) (lf 1466419) (lf 1810525) (lf 16644333688)) (node (lf 10134659219) (lf 2287666513556575436826) (lf 495455339820105770) (lf 136353804124246)) (node (lf 423372451980984342) (lf 963883583378350214) (lf 136905641107641) (lf 423372451980984342)) (node (lf 11879653513) (lf 132505178579089) (lf 10939924496) (lf 11879653513))) (node (node (lf 24740957921293) (lf 12685058197) (lf 14832836769) (lf 113261912113206)) (node (lf 100615582834835) (lf 864795044384964764) (lf 7449960495) (lf 15435907174)) (node (lf 10805813401) (lf 1663051) (lf 134156258083004) (lf 10805813401)) (node (lf 15906218155) (lf 7852433491) (lf 10939990040) (lf 15906218155))) (node (node (lf 5301985295) (lf 101167352037526) (lf 1876195) (lf 1876026)) (node (lf 119309428007061) (lf 106115557105825) (lf 1085497268139327664) (lf 119309428007061)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 3187075) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 4353854988144777773078) (lf 10940022812) (lf 96218744414351)))) (node (node (node (lf 13355786375) (lf 106114751766673) (lf 14564368537) (lf 13825761358)) (node (lf 114908697043081) (lf 136901614297241) (lf 132506789404873) (lf 15369617486)) (node (lf 121508719730837) (lf 56630151028807) (lf 7986896951) (lf 121508719730837)) (node (lf 127005338427527) (lf 62127843385361) (lf 3342697) (lf 127005338427527))) (node (node (lf 2885902347) (lf 100067639189666) (lf 1810637) (lf 113261375242286)) (node (lf 14161436819) (lf 279255615845777434) (lf 13429734148748914294828) (lf 868442)) (node (lf 1318945) (lf 7047094345) (lf 136905573990584) (lf 1318945)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 105562780467216) (lf 15637749897))) (node (node (lf 918820095555379338) (lf 65424767508503) (lf 120960776274080) (lf 15369420854)) (node (lf 118209782145159) (lf 532543) (lf 1974385) (lf 16107044970)) (node (lf 106113677861009) (lf 113813212455051) (lf 1056831) (lf 106113677861009)) (node (lf 12684992653) (lf 14295916693) (lf 105563317338136) (lf 12684992653))) (node (node (lf 113811198713999) (lf 35737953558569) (lf 1892455) (lf 933946)) (node (lf 7969714099905612644488) (lf 106115490054304) (lf 531487984525656114) (lf 7969714099905612644488)) (node (lf 1417385) (lf 1695823) (lf 3326211) (lf 1417385)) (node (lf 96768768655502) (lf 119311441649815) (lf 105563585773596) (lf 96768768655502)))) (node (node (node (lf 11208417415) (lf 132504104607913) (lf 16711884953) (lf 1876131)) (node (lf 6493974569610265067656) (lf 106115288604825) (lf 136905372803273) (lf 13825359950)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 113038991888536552793096246) (lf 8117414157133615939732)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3309941) (lf 8486285992611741450374))) (node (node (lf 13624254603) (lf 7852204085) (lf 14832738461) (lf 15369355310)) (node (lf 954862087519248530) (lf 35738222026781) (lf 15906480301) (lf 15435874405)) (node (lf 2214797329) (lf 15638012103) (lf 2007261) (lf 2214797329)) (node (lf 95669055742114) (lf 102158438002440724053245970) (lf 15369109520) (lf 95669055742114))) (node (node (lf 1140973579) (lf 4353710855362368028694) (lf 120960776274080) (lf 12214747190)) (node (lf 963870386017198214) (lf 516143) (lf 132507057856721) (lf 136355548954736)) (node (lf 864779649611399312) (lf 7315529805) (lf 909407) (lf 864779649611399312)) (node (lf 61026049777679) (lf 16443482325) (lf 10201284632) (lf 61026049777679))) (node (node (lf 927820697673220230) (lf 35737953542169) (lf 128108608413863) (lf 12885639232)) (node (lf 7969822190145161560200) (lf 614467) (lf 13724918087123332661300) (lf 7969822190145161560200)) (node (lf 1876141) (lf 4058707078016750108686) (lf 3326245) (lf 1876141)) (node (lf 62126769446959) (lf 118761685827734) (lf 15369207836) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b8e10082030c69 0x1b8c2d881ff0b6d 0x131426386988dc7 0x1b9e1a083128dcb) (w 0x1ba61c7833b0715 0x1902375c50d08f1 0x1912376c6d10992 0x1bb637684c509a6)) (q (w 0xba2377c06503c5 0x42c09746f183fa 0x1bd610182e88de7 0x1bde16a82d30c61) (w 0x1be635a810b0ce1 0x9aa37dc2d70265 0x1942e046fd8352 0x1c0626285648dff))) (q (q (w 0x1c0e169827b04b5 0x12aa382c18508f5 0x641c647078356 0x1c2e1b086e68e13) (w 0xe8c189470d871a 0x61c0f0439d873a 0x1c3e0ff82e88747 0x1932388c0c104d5)) (q (w 0xb4c325471385ba 0x143c353471585a2 0x132c36847178a1a 0x146435747198986) (w 0x4c238bc7170daa 0x1c341c7471b8216 0x143428886588e1b 0x198428d86d48e3b)))) (q (q (q (w 0x6ec0f1471f8e3a 0xb5416886328e43 0x1c961d3838c8e47 0x1c9e19f847f0951) (w 0x782394c3570709 0xd041ff472b83fe 0x123c294472d8676 0x1cc606381328e5f)) (q (w 0x120a399c3a509cd 0x1a0c24a8735832a 0x1a2c34386350c9a 0x1ce620985388e6f) (w 0xb9a39dc3a508b9 0x107c29d42d185a2 0x11c423a86cd0546 0x1cfe10f82fa8e7b))) (q (q (w 0x3a3a0c3b108b9 0x1854007461d8c3a 0x184e309800e8c2b 0x10dc219839f0625) (w 0xe123a1c45908ba 0xe6422d4745864e 0x107420b8313086e 0x10cc18947478e86)) (q (w 0x7ca3a5c4370e93 0x111c351474d832a 0x24086474f8886 0x97c326410d821e) (w 0x1d461cc8312821f 0x1a4a3a9c6810cf6 0x3a3a7c74f0892 0x3a30fc3130c3e))))) (q (q (q (q (w 0x6f40fa460f8c1e 0x1d5e10282f88eab 0x6541384759858e 0x1d7620985368eb7) (w 0x60a3afc2050305 0xc1230cc6a50c32 0x15e42bf47618b12 0x82c3af457982de)) (q (w 0x59c0b582708aff 0x1d8e25c84e68ebf 0x1a223b2c2db0c69 0x1a223b3c68b0a16) (w 0xbd23b4c67d0a2a 0xec43a5476b8426 0xc4c1d584548edb 0x14e4280849f0e96))) (q (q (w 0xc9c1c6476f8a6e 0x1dce1de84288ee3 0x1d2a3bac5690d5d 0x1dde1d283b10d2e) (w 0x1de62b3856b0d15 0x60a3bdc4b909d5 0x14dc29c82510362 0x86417c477d83a2)) (q (w 0x5ac134477f858e 0x107c39e877d02ce 0x56c17b82fb0a42 0x45c05f477d851e) (w 0x1f208bc24f07c2 0x93e1c68385008a 0x18ca08bc0af022d 0x1e0e16f878185b2)))) (q (q (q (w 0x1a8a3c2c44b0c6d 0x7e23c3c449088a 0xccc0248789832a 0x1e2e03c838d0716) (w 0x1e3636983bd0d69 0x1e3e33882bf0c01 0x1e4630382bf0ced 0x1e4e16b82df0c69)) (q (w 0xafc2fd85150f21 0x1e5e22286bc8f2b 0x3a305c60b001d 0x185c007475f8ebe) (w 0x91612280be8c2f 0xff23ccc2df03c9 0x59c0cf479b8782 0x13a41a184a8833f))) (q (q (w 0x131436b479d89d6 0x91c11c479f8996 0x62c10581f68f43 0x146428986ac8f47) (w 0x1e9e08286008f4b 0x11d429a47a98ce2 0xd1c27647ab88e2 0x133c32247ad8682)) (q (w 0x130c32147af8dae 0xaaa3d7c7af0992 0xaca3d8c17702fa 0x5f415447b38462) (w 0x6a40ce47b582ee 0x1ede0fd81e2833b 0x155439747b985f2 0x1ef62d3856c8f77)))))) (q (q (q (q (q (w 0x1efe0b780010af6 0x1a123e0c18508f9 0x23e1c6db04f6 0xcca2b6c56f0ada) (w 0x841c6456f8676 0xe3c2b7838a8f8b 0x7d40dc82b48adf 0x1f260e581c08f8f)) (q (w 0x17b23e5c1fb05d1 0x19223e6c27904f6 0x149a3e7c6790376 0xe84189452784fa) (w 0x1f4e13d82e88fa3 0x1f560c281b903f1 0x96a3ebc2bf05c9 0xf6c284425b8462))) (q (q (w 0x1f6e063825c8fb3 0x8c412e47dd84fa 0x7340e881f48fbf 0x1f8e0d381f48fc3) (w 0x27a3f2c28d05e9 0x138c26047e7843a 0x1fae24b84e68fd3 0x17123f6c3a508a9)) (q (w 0x1fbe371864503fa 0x1a2a3ddc55b0f75 0x101c18947f184fa 0x1fce20083fd063e) (w 0xffa3fac4450cfd 0x153a3fbc40b063e 0x1bf40cf47f9849a 0x1fee193838e8dfb)))) (q (q (q (w 0x1d4e33d839f0ea5 0xe1a3fec3d90625 0x12a21c3c01b0046 0x1ffe27384eb0362) (w 0xc4a400c3db0625 0x1002401c4070816 0x106c18948058652 0x20261178270900f)) (q (w 0xc4a405c1770559 0x5dc114480d87a6 0x8c427a42298456 0x14dc0da84a68457) (w 0xe7c3a8480f8a66 0x20461d283848ea3 0x3a37ec6fd04e1 0x110c35945cf8b9e))) (q (q (w 0x92417c48138d2e 0x1ef42c4481585f6 0x11622c4c3050002 0x3a3dec3fd07a6) (w 0xec4189417182e2 0x11741b48458902f 0xc1c18684231033 0x156c2aa85289037)) (q (w 0xbda40ec48f04e6 0x116240fc2fb03a2 0x17ea410c45b0682 0xcba411c6a30212) (w 0xafc1684825867a 0x14cc0da8536904f 0x18c403285b29053 0x1124064812e9057))))) (q (q (q (q (w 0x20be143857e905b 0x15fc417823504d5 0x5741d6845a8aff 0x20c62858564905f) (w 0xd461a883550b11 0xeda1aac1051059 0xc2422a845902a6 0x87c2744589861a)) (q (w 0x20d624a84ec9067 0x20de08582d9025d 0xc4a41cc10b0855 0x201a41dc41d082e) (w 0xeac40b4807882a 0xd4c083842a902f 0x20fe1a984b2907b 0x63400781bd0305))) (q (q (w 0x19c0984841832e 0xb64082812e9087 0x16ac09d85ca908b 0x28c00a8032908f) (w 0xc9c2004033814e 0x1f8e3f181f89093 0x212e1c6801b049d 0x1592371c6e305d1)) (q (w 0xe441bc484d8a1a 0x21460338132909f 0xfc2429c0670df5 0x3340974855819a) (w 0x1264241485785ba 0x69c0cf48598322 0xc162c5830490b7 0x1baa2c5c2dd0c61)))) (q (q (q (w 0x1914376885d891e 0xb743ed46ed8c82 0x217e0ad87468fb7 0xde2430c4df0a65) (w 0x841fe48638632 0x741c2486587f6 0x101429348678716 0x21a61d288668a4f)) (q (w 0xbd2435c15b05ed 0xcc41fd486d843e 0x219c199486f90ca 0x10344074867870a) (w 0x21ce206845490e3 0x9a4135801f033d 0x21de085842890eb 0x115243cc31907d9))) (q (q (w 0x115243dc36f06d6 0x2d4135487d90c2 0x120c0d4853890ff 0x6442414881893a) (w 0xcba442c49d1107 0x221e24084830046 0x122a444c32b0915 0x14ca383c4810e0e)) (q (w 0xa44137488b892a 0x223e08582b6911b 0x129a448c0c7025d 0x34413548938356) (w 0x6942494895852e 0x21ba0d2c47908fa 0x19c1bd4897881a 0x226e18c84789133))))))) (q (q (q (q (q (q (w 0x117244ec15b0f25 0xbd244fc45b07b2 0xc9c1fd48a1836a 0x229624a84e69147) (w 0x210a453c1070851 0x9e417448a9820e 0x22b603385b09157 0x912457c2910a6d)) (q (w 0x5ac11c42458162 0x66e0b3819a8473 0x1192284c4750a11 0x5a40df446582da) (w 0x7060b481c0837f 0x1c9a0d0c1670341 0x5ac11b472788e2 0x70e0b481c2846f))) (q (q (w 0x1292260c4730981 0x11c425344a588e2 0x12ae23884aa894f 0x1e82254c4710951) (w 0xb843f747a182d6 0x6760b3819c8fdf 0x1f223ecc4750fb1 0x11b427e47c982d2)) (q (w 0xbf617e831c89fb 0x13fa18ec4690925 0x58c119446988da 0x11ae23584b68467) (w 0x6221dfc301077d 0x594231416182c2 0x62623987e882cb 0x15fa231c445106d)))) (q (q (q (w 0x10d42c4446d801a 0x12de0b488408927 0x97227fc2dd0fb9 0xbfc1a8457f85ba) (w 0xd5616c835486a3 0x11e22c4c44b1085 0x147442a47dd898a 0x1dbe3d5876e8fd3)) (q (w 0x118a41bc7850265 0x15d40004841827e 0x15de2bb80008aeb 0x22b8c5710001) (w 0x15ec0b740018ae6 0x5be2be816e8ae7 0x164a28fc5a50a3d 0x169c2c0457b8b4e))) (q (q (w 0x15c62d485708afb 0x22c0c5a30b29 0x166c0b740018b36 0x15d62c8857482df) (w 0x15da2c1c5870b05 0x59c00745778b0e 0x5d60ba800e82cf 0x3a0b6c16d001d)) (q (w 0x5ac007416982d2 0x5ce0b9800e82d7 0x3a2c3c623001d 0x189c00745918c56) (w 0x16562f7800e8b27 0x3a2cdc62f001d 0x16bc00745a38c4a 0x1e0038182801f))))) (q (q (q (q (w 0x60a005c00b0305 0xc0c0b2400d801a 0x11bc232416588ce 0xc0e0d587268307) (w 0x1c0a0c4c36b0311 0x112442b44658a22 0x1696222883888cf 0xd522d3c0030f15)) (q (w 0x11243f443558272 0x16be22087728b53 0x218a2f7c36308a9 0x1592311c4cb06a6) (w 0x1c0b546258996 0x111431d46278016 0x18be1a984268c57 0x1ffa381c74b08a9))) (q (q (w 0x2d437e47278972 0x42c1594773800a 0x1fa61a9842c8f17 0x18d22c2c5750b09) (w 0x41c23346e38dc6 0x210e066857e9073 0x159242ac4cd0ac9 0x1141ad48578f5e)) (q (w 0x22c61c6838510c7 0x2112459c31506f1 0x22b41bd48b58192 0xf1245bc391076a) (w 0xe5444c48b9816a 0x116a45dc5b11133 0x10e41d688bd82a6 0x1f2e3e584ea917f)))) (q (q (q (w 0x2c00680070c15 0x230602e81308c17 0x17c4461c1071059 0x4dc0ad81550ba2) (w 0x231e0a0882c918b 0x9a2464c0cd0265 0x4dc41648cb834e 0x233e4628638919b)) (q (w 0x1622468c46109e1 0xc6c1be48d38276 0x1bb2031c4d100c6 0xef4453431b88c2) (w 0x145c2b246ed8c72 0xc6c32046318c62 0x1d2631f87488637 0xe32453c1090851))) (q (q (w 0x235602280030666 0x236643388d786b6 0x101446dc0c907dd 0x142c1de889d0ba2) (w 0x237606083fe913b 0x236a46fc1070be1 0x8bc38848e18a16 0x16c445485f08e23)) (q (w 0x238e0ac814f1153 0x239609b84050ba2 0x1742471c13711c5 0x227447288e311b6) (w 0x21e244ec50b077a 0x9cc1744879877a 0x23963c9882c91c7 0x19c473c1070259)))))) (q (q (q (q (q (w 0x5740aa85b10be2 0x20da474c0c1026e 0x41c2f88153115a 0x20de31b8137025e) (w 0x22b6266835306f1 0x23a431a8723106d 0x227431c83fd0182 0x1e0c42b47238c6e)) (q (w 0x23a63f6850b106f 0x18da391c4590e46 0x227622c889d11d2 0x22dc24988df0859) (w 0x18dc32184cd06a6 0x192439183b908aa 0x191c31f83130e92 0xc54193831a8e47))) (q (q (w 0x1e0c09780c107fe 0x5542f881070c86 0x1e4c42b431b826e 0x1fb418d87ed0a16) (w 0x192444e86390e46 0x18ec3a484590c8e 0x18e41de88e08637 0x105c2e884030c92)) (q (w 0x18fc189831b080e 0x744113431b8c8e 0x1922391c2fb05ee 0xc6c31d489d9062) (w 0x324099431b8c56 0x2386471853691bf 0x144c2b248e387aa 0x18d2475c64111d3)))) (q (q (q (w 0x124c0ae85f10fae 0x11543c18137076e 0x9cc319874908b2 0xc4c20a85010a6e) (w 0x23aa3ebc31b0c7e 0x190c26687d71116 0x191c31b87830a02 0xc6c31f8313082a)) (q (w 0x1b8c14886308faf 0x14043d7853704e6 0x1fb41d386450f06 0x116409b86470fae) (w 0xc4c20a874908aa 0x190a18dc31b0c7e 0x18ac18d463190aa 0x1b8e05b87728637))) (q (q (w 0x18c23a4c01d0801 0x1e0c32386490a16 0x182e31f860a8ee7 0x10f621e843f0625) (w 0xf1a21fc3b9084d 0x1f5e1ff83fb016a 0xbe242ac4970901 0xcfc3eb48eb8446)) (q (w 0x23be192848091db 0x23c619f833b09cd 0x23ce275834309d1 0x148c294823f09f9) (w 0x13f62c08598847f 0x1606245833f0905 0x116a2ccc32d07fd 0x45c07f48f5902e))))) (q (q (q (q (w 0x116208bc2f701fa 0x1f5a47bc8f5080e 0x1f5a47cc3090676 0x226247dc309064a) (w 0x2bc05f48fd86a6 0xdea47fc0fd01fe 0x9cc172490186a6 0x241611182fa9207)) (q (w 0x66a483c29105e9 0x242624184810046 0x9c413782410471 0x1c2e1e8870a9217) (w 0xc4a486c49f0625 0x1202487c4110812 0x126c47749118936 0x244e06b859891df))) (q (q (w 0x2456240833d110d 0x245e21084190625 0x1b9a48cc2a305f5 0x9ba373c3d906d2) (w 0x34c29c83ff08fe 0x98c0cd491b852e 0xffc243801f0352 0x140c1458534923b)) (q (w 0x248614a8538923f 0xc3418d4923893a 0xb3430549258612 0x3543d049278596) (w 0xe44459492984d2 0xc643eb86389167 0x22cc3eb492b862a 0x18c428a863910e6)))) (q (q (q (w 0x191c31f849b0e96 0x18ec3218353099a 0x21ca459c773124a 0x24743a58315109e) (w 0x18c428a863911de 0x191c31f88b30a72 0x190c1a984cd0306 0x11aa318c7730c76)) (q (w 0x13640e481a509fa 0x12b4259833706be 0x1184495837908f2 0x249431886410a26) (w 0x18f432184cd06a6 0x191c31d87730a42 0x7261a98642834b 0x236a1afc51310f1))) (q (q (w 0x145420f85d10806 0x1dcc2068639077a 0x69631d8647034a 0x132c3d784950c81) (w 0xc9c24043798c86 0x13661de83ec88d7 0x13f61c2833d10cd 0x11e2318c1830915)) (q (w 0x141429b447988c2 0xca438483fe8a0b 0xc24280880e8c7b 0x1dce28083128e13) (w 0xccc010801701f5 0xc2418f87d6802f 0x213e021838a901f 0x21e616382c30c15)))))))) (q (q (q (q (q (q (q (w 0xbda459c01b0335 0xa4417b48db82a2 0x24ae1b187fc923b 0xff2496c33f0709) (w 0xe6c3e8492f81aa 0x1d14431838c8fa3 0x3342314863864e 0x24ce1b1880c9263)) (q (w 0xf1a444c1991111 0x2d4451493587a2 0x1c1a49bc32707fe 0x14e249cc481068e) (w 0x244249dc49d054a 0x69c0cd49118642 0x24fe1de83ee927b 0x93a4a0c5150192))) (q (q (w 0x212a4a1c31f0c7a 0x215a4a2c48b0122 0x227420686390a2a 0x227619e88b090af) (w 0x215e32387af10ad 0x139c28a83790ac9 0x201c20684b90c72 0x18dc31f89250ea2)) (q (w 0x25141c64379834a 0x24943a884eb064e 0x14242a749458c7e 0x564112817d03a2) (w 0x251431c8423118a 0x13ac27387ff0362 0x1d2c25c845b0306 0x18fc49287510636)))) (q (q (q (w 0x191c1bc81a50c6e 0xde6183889c8637 0x24943a888570636 0x18ec31f81a50c6e) (w 0x215e2a385328637 0x1d2c4a2c49f09ce 0xc7c376494788aa 0x10dc21d85f11162)) (q (w 0xc6c22a842f0e96 0x18dc49287510c8e 0x69631d863f034a 0x14da18dc52b0a9d) (w 0x57445446ed8a06 0x1174454c13702aa 0x154c0ae88ba924b 0x22ee0d2856b0c6a))) (q (q (w 0x117422d841b0e95 0x18ec31f88a91293 0x18d42b386490c6e 0xbea4a5c1a50ad6) (w 0x14ac2a788790362 0xd7c32048798a62 0x18dc0c188870c83 0xdac43c86470c72)) (q (w 0x201c20686e708a6 0xdae31f84030682 0x1d2c22c81c91175 0x18d41b586370c7e) (w 0x19142b386490ad6 0x22ec22c4879834a 0x14cc321853f06a6 0x190e0d285670c92))))) (q (q (q (q (w 0x190a443c1070b11 0x252c1b588790686 0x159c2b586490c6a 0x69431b863b0c8a) (w 0x139c24a864086d7 0x103425c86390c8e 0x251c31f8403100e 0x190631b863b0c7e)) (q (w 0xd1c3a588a908b5 0x19242b486350c7e 0x231422d4643834a 0x150c0d285690c6a) (w 0x139c25c88030c72 0x2494324863f0c86 0x190432485690c6a 0xdac0d286370c76))) (q (q (w 0x19040e488b68c83 0x18dc31d855306d6 0xef421341c9834a 0xc4c1b784e686d7) (w 0x1906060825c8c6f 0x190e1b788a509f9 0x18cc2f8810911c9 0x6c4295854f124e)) (q (w 0x191425c84eb09ce 0x4dc46286350ad6 0xe6431c85d108b6 0x201c206841f0e96) (w 0x18ec0d2863f0836 0x212c24545f18392 0x12e40c187ff064e 0x18fc46286391006)))) (q (q (q (w 0xe9422d815d0c76 0x18d40e485670c8a 0x6942f886490ad2 0x19141d283790e96) (w 0x18fc2f886490ace 0x233a2f8c1c9034a 0x17c43a1863b101e 0x115431f874b0392)) (q (w 0x251432246338be2 0x1d2c31986350ad6 0x6942f884550c7e 0x5744a188ce8c67) (w 0x18cc32485690c6a 0x18ec0d284550e96 0x72431f85f10e86 0x122c00f80d88c67))) (q (q (w 0xc9c148818307fe 0x18fc3848537126e 0x159c32488cf0a02 0x18d431d815b0ea2) (w 0x18cc1d286450ad6 0x18fc2f88743034a 0xe6440341a58392 0x17c615085388393)) (q (w 0x14d2319c52b09cd 0x6e4257463f84a2 0xd1c0d884aa8c93 0x7c05a816690f3) (w 0x22de19483fe9153 0x22ee32d84cd0c9d 0x1982462c40f07fd 0xf4438648cf8506)))))) (q (q (q (q (q (w 0x2396402832907fe 0xb9a492c06f03c5 0x10f422a492783fe 0xebe1d7877a9287) (w 0x195c006800b0c1d 0x1974261865a8c1f 0x6c0f6893c928b 0x251e1b288b0927b)) (q (w 0x252e245893d09d6 0x252a4a6c21303e5 0x1964261865d0306 0x193c1c683850996) (w 0x183a4a5c65b099a 0x1d40fb460f800e 0x253e231864a80eb 0x19724a8c20903e9))) (q (q (w 0x193c4a584c3074a 0xe3a4a5c65b099a 0xf441e2495380f2 0x194426c865e92ab) (w 0x6840fc4957864e 0x12543b149598fc6 0x132c4ab86588ec7 0x156420186530cb6)) (q (w 0x252e4a583150abe 0x255e0fb87c903f1 0x7024adc1c103e5 0x8540fb495d839e) (w 0x252e4a588ba92bf 0xd6a45cc3d11171 0x195c307496186c2 0x258e1d3845a8c1f)))) (q (q (q (w 0x259610e829f05f5 0xb044b3c29905ed 0x25ae45f883a92d3 0xca4b6c2c105ed) (w 0xce05381b70696 0x7ca4b7c1ab0341 0x7442754971831a 0x24fe28a893e92e7)) (q (w 0x183a4bac3530855 0x4c24bbc299053e 0x12ba4bcc107088a 0x6140f244af8376) (w 0xfec45483fe92f7 0x25fe0dd84b292fb 0x26060bb82090f39 0x5aa4c1c93507fd))) (q (q (w 0x25841c649858166 0xe3438583fe92c3 0x261e0e387be8e17 0x9824c4c19504dd) (w 0x59c0fc498b830a 0x6ac0cd498d82d2 0x209a0cdc4810916 0xf441ff4147828e)) (q (w 0x122a194c329100a 0xc5423e4827864e 0x26460dd83a2931f 0x66a4c9c3250625) (w 0x8042da4995864e 0x26663d586cc932f 0x11bc238846b0d81 0x1fec38588489337))))) (q (q (q (q (w 0x118423d470b864e 0x11cc27386c4933b 0xcfc1ff499f88e2 0xbb415349a1868e) (w 0x268e29b88290492 0x122a4d2c1bb0561 0xff24d3c01b003a 0x125424149a9816e)) (q (w 0x117421a87509357 0x26be3a8845c935b 0x1d2a4d8c1c91291 0x61440449b38642) (w 0x26d61b1835a9013 0xcca4dbc33f0665 0x13c3df49b9867a 0x1184279404d809a))) (q (q (w 0x1efe24f84e6809f 0x26ee03780650b71 0x19323c2c7850349 0x4ca37bc6f70eca) (w 0x14741f7476580de 0x4142fc49bd819a 0x41430249bf8cce 0x1bc33d49c18cea)) (q (w 0x171c10886889387 0x2c0038590938b 0x81400349c78d92 0x81431349c98416) (w 0x1c30949cb8416 0x18724e6c66f0016 0x7ca4e7c00b000e 0x2c003816902ce)))) (q (q (q (w 0x274e16e860e93a3 0xb744eac2d90c95 0x273600689cc93af 0x162a4ecc28f13ad) (w 0x344e849db85be 0x1c4e38a871293a3 0x1c005800d0c29 0xb6433147158d02)) (q (w 0x27644efc2d713bb 0x27861a9867e93b3 0xcba4f1c461107d 0x6a40f949e58b02) (w 0xf4c1e249e7835a 0x27ae25d898093d3 0x13b24d0c9a10951 0xdb409249ed902e))) (q (q (w 0x9c21b6c43908b6 0xa8400349ef8326 0xf0418949f18536 0x1c5416a860a93e7) (w 0x27de230865893eb 0x3624fcc2a105f5 0x7da4fdc3fd10ca 0x11624fec9a7032e)) (q (w 0xecc18949ff883e 0x7c0fb4a01875a 0x28164c28a038032 0x224a503c26f04d2) (w 0x282629a8537068e 0x282e0fb80430381 0x6b40d4817713ce 0x283e24a84e8941b))))))) (q (q (q (q (q (q (w 0x1152480c4431201 0x140c2994a11902e 0x1d2c43e854e9427 0x2856124853490fb) (w 0x153a50bc9bb03c5 0x261250ac503142a 0x9a4137807900f6 0xf543a8498583ee)) (q (w 0x1f5c00283309433 0xd1c2554331878e 0x287629881b51437 0xe2a50fc49d0905) (w 0x22c2510c3a700ee 0x288e433833306c6 0x289621e82cd0a9d 0x1752513c29104d1))) (q (q (w 0x12aa514c679080a 0xb0c17b4a2b8686 0x14e2517c287145b 0xa3417d4a318522) (w 0x7d251ac20b1467 0x28de1a184a709ca 0x28e6184830d076d 0x9a251dc5630c45)) (q (w 0xc543ee4a3d848e 0xfec19f886e8fbb 0x290616382f4947f 0x10c0f94a43840a) (w 0x9a405982388087 0x13042a74a4584de 0x29261868433148f 0x292e22a81890a9d)))) (q (q (q (w 0x1d02021c04303ed 0x26ea526c3071076 0xe32527c3a5076a 0x1ba24dbc9b7146e) (w 0x2242374c30706b6 0xa8c43548918272 0x190e4958642946f 0x294610f82190c1d)) (q (w 0x1d42529c03f00b5 0x117252ac45b080e 0x28041134a579006 0x4141594a59902e) (w 0x2976037864e94b7 0x622390c4cf0e41 0xfd445c418983aa 0x224e23888929173))) (q (q (w 0x25a24bbc28f12ed 0x55c4b24969829a 0x189e006862692cb 0x26f252fc3a10f7d) (w 0x110449f49bd8892 0x27ae0bf89ea927f 0x20f24f7c0d713dd 0x110c311483d8886)) (q (w 0x23e61a088f88c47 0xd7a38dc4450e35 0x145426c435f8886 0x230e09c88c294c3) (w 0x23221bcc34106f1 0xc4438448c98892 0x28263d58a088e13 0x149a512c17f1449))))) (q (q (q (q (w 0x112c44c45278a3a 0x298e220842c9133 0x2502213c441084d 0xb4c4554941888a) (w 0x112622488de9157 0x1c3a1f6c44707d9 0x15a43e548df85aa 0x37400280de8f97)) (q (w 0x37e16c871a81bb 0x203a530c44114c1 0xb7446444118822 0x12be26784ae9193) (w 0x20fa4c0c17f1301 0x131c44c483f899a 0x136622084d89133 0xdaa532c5130c49))) (q (q (w 0x15ac46f436b8882 0x26de3f189b691bf 0x1302533c5150ac9 0x19bc4e64a69839e) (w 0x1d2600c8748939b 0x275c535c1931215 0x2176262885c94db 0x29be011847f12dd)) (q (w 0x11c40ec89d10c15 0xbd2538c4ed09d6 0x2744539c2870586 0x7cc021895c94eb) (w 0x29de14382f492bb 0x29e6146828713a1 0x274417a824304d5 0x241c3ce4a7b94f2)))) (q (q (q (w 0x7d40bf81cf0fc2 0x29f60fb81950f46 0x29fe14682870c15 0x291411c8005033d) (w 0x13a2541c2431503 0x122a542c47108e6 0x13ac0c18a878702 0x2a260ca81f3039e)) (q (w 0x7640e6874d1301 0x6540c5879c8e9b 0x2a3600c826e9517 0x2822503c043140d) (w 0x1ba41994a8f832a 0x2a46024856e8667 0x298a549ca8f04dd 0x12aa54ac38b069e))) (q (q (w 0x60c54bc4830b02 0x21e02680869533 0x14d254dc1a71489 0xef45314a9d892a) (w 0x1f1603d87c4953f 0x120a550c23504d1 0x292a551c1950306 0xb0c17b845308a2)) (q (w 0x2a96006898c9497 0x81410589c90016 0x2c0068586954f 0x272610582051392) (w 0x1c005800d0b35 0x2794245459b8d9a 0x2aa6442822c93cb 0x1fa26cc31909b1)))))) (q (q (q (q (q (w 0xf541fe4aab8702 0x1dac1618a70955b 0x84c0ee818b04c6 0x29c610984eb12ba) (w 0x29e44e682510ed5 0x1fc1f28a7d0f46 0xe942288453102e 0x5741098a8505b2)) (q (w 0x241098a0314e2 0x2be4eb80af016a 0x275c53c82910e99 0x84c54282fb05f2) (w 0x98c021861287cb 0x84c50182d90e9b 0xf940578a4314e3 0x62c16189cc94fb))) (q (q (w 0x280c16c86130086 0x2bc538876b0426 0x2be4eb8a7d07ca 0x2bc1098a8514f5) (w 0x280e52189d70316 0x280c53c829113d5 0x275c1098a85032a 0x2a240e789809407)) (q (w 0x9bc1098a8514f2 0x29c610981f703e6 0x2bc4eb8a0304dd 0x1fc0028a6c94f7) (w 0x29e40e784eb0126 0xf945428a7114f6 0x7dc0f989d7015e 0x22341098a030086)))) (q (q (q (w 0x1e0c05789d71406 0xf9610f87e4815f 0x13aa3f2c0d304d5 0x10e4401488d8976) (w 0x29b601080da9407 0x5b202bc05703b5 0x11bc003800b001a 0x29c60ca8a9683b7)) (q (w 0x2c53dc00d02cd 0x171c1ca869e94fb 0xa8410582f49513 0x2ac6065893e955f) (w 0x24b625383431259 0x1ff2559c3f701b5 0x1ff61fe8401067a 0x2a3255ac405127d))) (q (q (w 0xd0429c4a8d8036 0x107c06d4ab78686 0x64c0fc4ab9881a 0x2af606a826a9577) (w 0x21a55fc19504d1 0x148c29484fb01c6 0x11640d78116810f 0xbea071c15b05f6)) (q (w 0x13a20d7c29f02b6 0xb642ea4ac18976 0x2b1622285de9587 0x178c005800d0b9d) (w 0x4ca563c5e3000e 0x168a1f5c55d07d6 0x1b0c006800b000e 0x2b2e03380de9593))))) (q (q (q (q (w 0x2b36006800702d1 0x3400580070c2d 0xb6415a46178d2e 0x2b462708534959f) (w 0x2b4e26984cf0d9d 0x17f23c0c7810349 0x4c406f8ad5820a 0x153c227853695af)) (q (w 0xb643904ad985ee 0xbd45688ad895b7 0x12be23084ae95a3 0x2422528c26914a1) (w 0x13c2c34ad9892a 0x94c28b823115b2 0x8640b381db14a2 0x1c4e38ac90c26))) (q (q (w 0x140c313800d0016 0x1dac56884f908ea 0x184e17a821910da 0x8c4436c2d91349) (w 0x26944a6860a934b 0x5a44e682b91592 0x2c0038167138e 0xb1c2908999001a)) (q (w 0x183a4a6c6130586 0x1c0b3894d04d2 0x26640058627001a 0x184c16182c70a42) (w 0x26960328798929b 0x20ca528c35f0ce1 0x184c25085350a92 0x133c2584613929a)))) (q (q (q (w 0x42c56a44b18376 0x2b463a58458929b 0x13a4238849f0a62 0x2b5630982eb05da) (w 0x14b424f853110f9 0x11342734add88e2 0x116256fc5330a9e 0x14bc29f84e905e2)) (q (w 0x184c56a8add15be 0x27b4178845e95ab 0x14cc2808547102e 0x2b5423984b9100e) (w 0xbb422f45478c26 0x127c26f887d0e96 0x12e440385470a5a 0x151e3098ad508e6))) (q (q (w 0xb6c28d818704b5 0x21f654289d08c27 0x15a406c80d10c9 0x1a434f40578386) (w 0x2b5628d86d28387 0x2b7606680c70bb9 0x2b7e118851704b9 0x2b8632581bb0cb5)) (q (w 0xbc412687d908b1 0x2b8e2a384e90a9e 0x1aec33584af0d69 0xf402c44af8d6e) (w 0x116a01ec125023e 0x96a02cc2f10312 0x7d2092c2d90a2e 0x96e001801b0382))))))))) (q (q (q (q (q (q (q (q (w 0x193c33381250d3d 0xdf2572c445115a 0x1a54033844b099a 0x17d2572cae50b7a) (w 0x49432d4ae7820e 0xc5457286d90ce6 0x120c240818515cb 0x682574c2730306)) (q (w 0x6760d4819d04b6 0x68656b825f0c95 0x96e2ea80c90cd1 0x2b742e980c90ca1) (w 0x2bac57283fe95d7 0x111438f81a10182 0x31c2f241a1895e 0x42c2c44ae5830e))) (q (q (w 0x2b94325864f0b66 0x12bc22281a10266 0x6744ae8785149e 0xe4425a827315d2) (w 0x18720cec3b5074a 0x1c4e68a4f01be 0xa1c53f800b001a 0x2bc0ce8a79051a)) (q (w 0x4dc0ad815508a6 0x12ec02c84ed05f2 0x1662a38ae308e6 0xbac0cec54509d1) (w 0x12be16c81e28343 0xdea3c2c00b001d 0x1acc2df835300d2 0xec43bb874b1026)))) (q (q (q (w 0x204e2678391074a 0x2c00680070b0d 0x182a53fc6c114f3 0x1db2305cac91026) (w 0x84c10c860b0302 0x20cc27484e70446 0x1660d080590a86 0x67602c819d05e9)) (q (w 0x1ad20d0c62b0f01 0x1adc33586531322 0x28b2305cad305be 0x6ec2ea89cd02b6) (w 0x18ae0c3827d03c2 0x61c31587cf03c1 0xbdc0ad85e68c57 0x2b2436d82c304fa))) (q (q (w 0xbdc1618a789027 0x1b5413e85e502b6 0x344e348338d82 0x204c31588329323) (w 0x20ac257462b95a6 0x7ec325865b0376 0x1702409c2130446 0x12bc03285c70c26)) (q (w 0x1940c387989057 0x271e2da86711067 0x88c4e381bb1055 0x84c0d0862b15a6) (w 0x6740fd821f0432 0x179a415c54700b2 0x8c417b815b0fb6 0x2b2436c86730586))))) (q (q (q (q (w 0x2b4c409862b1056 0x242438f81a105be 0x7ec02c81830a8e 0x6741098219043e) (w 0x1c7e03289788c57 0xbdc09b81550c06 0x204e56485c30586 0x204c415c1bb111d)) (q (w 0x84c0d082190446 0x204e02c819d043e 0x16d438fc71f0be9 0xbdc09b81551026) (w 0x88c43a822f1506 0x67410f82130342 0x55438f481380b2 0x273416182f7026e))) (q (q (w 0x1942e1488f8b6a 0x7940f08a2d8376 0x60c2418185111e 0x88c10c82130342) (w 0x1640ce81fb043e 0x10144a040599026 0x217c19385e70d52 0x1b0c36d869b0902)) (q (w 0x13542678ad30db2 0x6840c1854700b2 0x1c8202cc19d0426 0x1adc33585bd00ca) (w 0x7ec0d080af00b2 0x1660ce82130446 0x6760dd8065095d 0x67202cc0590c55)))) (q (q (q (w 0x12be2e3819d899e 0x112c1bf462b8db2 0x1c86066825e86ff 0x92159c2d90565) (w 0x12742f84025862a 0x135403787988be3 0x223e03286fa9027 0x1592115c3bd0455)) (q (w 0x14743564a7985b2 0x23c0184a838a2e 0x11c4299408f868a 0xd4c3674ae388ea) (w 0x2b961be837b0632 0x2ba626a84cf0d35 0x2bb62b585690dbd 0x1a942fd84391075))) (q (q (w 0x5042f24aef881e 0x2bce10882f895e3 0xdf257ac21705f1 0x202a57bc31909a2) (w 0x2bac097480b82fa 0x4c257dc2d915f3 0x2bfe0858afd80ca 0x582580c05d01bd)) (q (w 0x460f081e30022 0x420b0c34f0b49 0x1a8a2bec5730afa 0xae41794b038216) (w 0x2c1603c81f485e7 0x2422583c9a713c9 0x1ec4ab4b09834e 0x2c3620f85369617)))))) (q (q (q (q (q (w 0xb9250fc18d143d 0xed42754b0f85b2 0x83c10486189623 0x2c561da84ec9627) (w 0x1e2e16c878b0d45 0x25ac58bc3a708b9 0x116421a8a0092d7 0x22fc41d8b1988ba)) (q (w 0x4f42dd85fb1637 0x177435281370286 0x7ec0fa4b1d8282 0x262e060898a963f) (w 0x1862590c2c50c31 0xbe417d82c5053e 0x2c9602e81f69647 0x2c8e0a689691645))) (q (q (w 0x282e0c68a0b12e1 0x25b440d824b0079 0x4ae02e812a807b 0x4ae09582d90f8d) (w 0xbe440a89f91641 0x81430c47c782aa 0x2c8659189690416 0x17ea0f8c18503e1)) (q (w 0x4fc09d85dd12d2 0x84410285bb0c32 0x280422e4b238416 0x95e12b82e4964f) (w 0x1862594c3991075 0x6c4b74b2b8482 0x25be2b582e88037 0x1aba596c75108a9)))) (q (q (q (w 0x11a24ffc56913fe 0x133435443cf879e 0x27fc5418a7888d3 0x1d1c349874f08d2) (w 0x19f432886a5029e 0xafc52d44698cd2 0x19f416c84690bf6 0x19a432886ad0462)) (q (w 0x19a411886ac88d3 0x2a0c3ef474f8ca2 0x177457582790d5a 0x194433482d908d2) (w 0x127c4f644698cfa 0xafc21d85fa8fbf 0x1d3c234867d0f16 0x105422c44698cd2))) (q (q (w 0xb643d9478b91ea 0x116c20b8a008f67 0x55401e49ff88b2 0x56c57d403d9642) (w 0x296e161824d05ee 0x62457d815b08b5 0x1e1c1618a5b0a9e 0x84401e85fb020a)) (q (w 0x82c30c82c31646 0xa64435403d840a 0x10ec4118af910d7 0xb64591803d0f0e) (w 0x81410586190586 0x116c0c4854e807b 0x11a401e866894b7 0x2be616c8890807b))))) (q (q (q (q (w 0xb640954b21820a 0x2bac33481050572 0x177416485fb0272 0xb0c1638619035e) (w 0x1942095c469007a 0x4140ad85dd15f2 0x4ac17c81550bf6 0x1e1c3348469007a)) (q (w 0x1e1c0858afa807b 0xbdc3518137146e 0x81430c82c30536 0x1ecc356412b8416) (w 0x41415c86510cd2 0xf409587c70bf6 0x2bea57cc4690cd2 0xbe451b81370f0e))) (q (q (w 0x1f1c2fd810515f2 0x11a4334803d0256 0x4ae1638618807b 0x11ec23e83350639) (w 0x1eb41b78312863b 0xcc277433589d6 0x8c416c82b088d3 0x1d44403845c8563)) (q (w 0x201a3d6c4350872 0x1f1e22d845d0872 0x13da57cc5010fa1 0x5941e7c4f3079e) (w 0x15cc2bc857b0b42 0x4ae161812a82cb 0x258a279c3b51179 0xf6419a457382ba)))) (q (q (q (w 0xadc0dd86a8866b 0x13b22bdcb0305b2 0x15ec31c45a1874a 0xf601e86690e9e) (w 0x13ac27684bd1219 0x15ee0608462897b 0x262413480431409 0xb64474474f832a)) (q (w 0xb6441886ac917b 0x243616c8a6491d3 0x1ab24adc04312b5 0xd1c29b4a058a16) (w 0x299648f8503094e 0x14e2441c1b51105 0x108614b849b0842 0x2bee121824904d1))) (q (q (w 0x1f1a581c06f01bd 0x16ec34983a702a6 0x42c0988aff00de 0x1892591c2d90d4a) (w 0x2caa312c6a70e2e 0x7dc1388a0d0396 0x18940ca89890f12 0x37c231805d0182)) (q (w 0x1aa401e866905b2 0x19f435785690d46 0x133c2b488e88c4b 0x19f435786a90cd2) (w 0x242a312c6250c72 0x17406089570012 0x654474c0df08c6 0x1ab448686a71657))))))) (q (q (q (q (q (q (w 0x1a8c3548669007a 0x2c8c3ca82b4921b 0x1a8c0dd82d90216 0xad415f85fa8f2b) (w 0x159215ac10b1646 0x243431c84cf0f2a 0x1aa4334867d05b2 0x2b0430c47958c4a)) (q (w 0x11ec246891f1626 0x6540c586a708c2 0xf435688e9030a 0x11ee35186a90cd2) (w 0x18e40dd82d90569 0x154c2b586ab08f6 0x1a8c35487950aa2 0xad6312867d0cd2))) (q (q (w 0x291223dc18b1489 0xad2312c1e5030a 0x201c22c42b58f0e 0x1e561d9874a8c73) (w 0x19f2474c15913fd 0x1f1a15ac2b5163a 0x2bd2486c435102e 0xa1c14686190256)) (q (w 0x4aa4ffc03d056a 0x27fc17b82fb043a 0x1e7c367412b856a 0x133434f47198e32) (w 0x145437049ff8db2 0x16141194ac18a1e 0x16160c98a068467 0x8ca503c4cf14cd)))) (q (q (q (w 0x26f2056c163015a 0x210a0b1c3bd0806 0x128c29c42338a3a 0x74450744a38626) (w 0x194099484383b2 0x1ee03d81f8937b 0x1a72589c4c30d71 0xc258ec4cd0986)) (q (w 0x146432c434b8696 0x6b40fb4b238a3a 0x2cc602e8448965f 0x233e3e688cf0ba5) (w 0x1f363e687f10bad 0x1fc62ed84cd0bcd 0x2cce106818b03ed 0x14da566c00b1599))) (q (q (w 0x193259ac503053a 0x2fc07d4b3788ce 0x2ce618a8a60817f 0x2642387c27b0e1d) (w 0x132434e49918d92 0x9ec2d94b3b89aa 0x59c1344b3d8b92 0x2d06003800b167f)) (q (w 0x2d0e33d80690b6d 0x1af25a2c35306fd 0x119a5a3c60912f2 0x37c35d4b49820a) (w 0x2d360c88a449697 0xba40c2827304dd 0x14443044b4f83ca 0x125429c4b518be6))))) (q (q (q (q (w 0x1a8c066865296a7 0x2d5e0d181e096ab 0x1e125acc05d12f1 0x192a3c2c007001a) (w 0x140429b4b5b8216 0x2d7e0d58a4496bb 0x2cfa5a0c6271681 0x1c7c3354b3f82d6)) (q (w 0x1f3c36d471f8b6a 0x2d86285869e8f9f 0x1c3a5b1c2bf0b59 0x1c44159470f8ad2) (w 0x2b0450286ae8e23 0x193c13d86a0940b 0x183c13d859a9583 0x1a9c28d865096cb))) (q (q (w 0x342ca451b9646 0x2732328c00b000e 0x1b4a591c2cd0596 0x2d9e3d286a70a2a) (w 0x2c003800d0b25 0x128e38484a296d3 0x10a25b5c1fb1025 0x49e1de893f024e)) (q (w 0x16425b6c1cb1599 0x1c005800d0a2e 0x144c32c4b6f8c1e 0x2b5432f4b718a2e) (w 0x26ec0f24ad596e2 0x12cc21284f696e7 0x2dde1a9889896eb 0x2de63398aff0b85)))) (q (q (q (w 0x194a57fcaff0b71 0x166a5bdc6bd0a22 0x16225bec2c70586 0x6ec36b4b7f820a) (w 0xb0c4b34b818cea 0x2d060068b4092cf 0x2e0e0bc817d044d 0x19d25c2c06f0ccd)) (q (w 0x144c3674997932e 0x17d44bc866a970f 0x17144e085889713 0x16d408285ac9717) (w 0x19a25c6c9c10402 0x2de435b48239046 0x2e3e1cd84ea96f3 0x1945c8c13b12f1))) (q (q (w 0x2e5610c82f49727 0x2da24e7c00d139d 0x118c33a4b698d8a 0x26fe4df812e972f) (w 0x1ae25ccc06f0891 0x1acc4e74b9b9606 0x19fc06f8662939f 0x2e7e14586ec973b)) (q (w 0x2f23c2c5bf0f09 0x1942da40b18162 0x3244de40bd8266 0x2e8612d80bc937b) (w 0x2e8e10b822316d1 0x4c441680650b55 0x2bf657e85ba974b 0x18625d3c0c908c5)))))) (q (q (q (q (q (w 0xa3439f450f8a1e 0x2ea657d8a448e7f 0x11225d5c9990c4d 0xb7c2e18bad80ca) (w 0x199c2318694975f 0x236e16488da9763 0x26fa5d8c7651761 0x122a4dfc2df0eca)) (q (w 0x2ec25d9c26307f2 0xd942754bb185be 0x2de25dac8630e8a 0x42c2da4b7985be) (w 0x4cc09780650b7a 0x142c28686d2976f 0x2eee28986e09773 0x2ef62e3850b0b91))) (q (q (w 0xb7c3338aff0d29 0x24e447d870695ff 0x24e623b83271336 0x1b525a6c1791699) (w 0x2d325dccbb91776 0x142c36f4bbb851a 0x2d865b086a0977f 0x1b745e0c5130da1)) (q (w 0x1a64289869e9787 0x228c1ea87d6978b 0xc9c1ff4bc7864e 0x2e561638b949793) (w 0x29ee005800714f5 0x9a443a81a705e9 0x2f36193870c9797 0x291e0be82c3148d)))) (q (q (q (w 0x2ab63ec8aad0a11 0x209208fc151023d 0x89a412c02107ee 0x208c57e4bcf83aa) (w 0x41c335482385be 0x2644418859a95fb 0x2e0c12889069063 0x3e41eb824497a3)) (q (w 0x1f9606987e507fa 0x1592011c023033d 0x2a0443a4bd385be 0x211423185fc9503) (w 0x2f5e0d8848297ab 0x3ea328c5ff0ca1 0x14343604bd987ae 0x172403486a097b7))) (q (q (w 0x70e0e185c697bb 0x2e8a047c015011d 0xb6415b4ba3843a 0xabe16c82ae856f) (w 0x2bda4e4c6c11391 0x110c4564447888e 0x224616e8890915b 0x38a390c51d0e41)) (q (w 0x156c1f540e3853e 0x1bc616a86f087d7 0x2b5a3ceca850f39 0x52c4b54ad785b2) (w 0x1f7e18487de92d7 0x223a57bc14b1635 0xb6c387488f8286 0x292e0be8a4a8e1f))))) (q (q (q (q (w 0x2b9258dc4d503c5 0xb4c3e94ae58882 0x12f60bf84bc97bf 0x49a3b2c44b0ec9) (w 0x142c04341278882 0x11061858a4c810f 0x2b7a390c2dd0e41 0x110c4ba4a4d85b2)) (q (w 0x8ae28e822a8887 0x20aa4bac2df1731 0x15a45ef482b85b2 0xcd6542833495bf) (w 0x13ba043c567010d 0x260a1b7c36f06d2 0x2b323a4c749003a 0x2e0c53b4983839e))) (q (q (w 0x143c2cd4b998586 0x2f7e1008ada8a1f 0x2d7a519c21d1465 0x1644d08179051a) (w 0x16b44de85ca9343 0x26f40828ba0937b 0x208e41182df174a 0x133c2f38baf0d51)) (q (w 0x4dc5e9815d02b6 0x4dc41149bd940a 0x5744de877d02aa 0x26f60328bde9047) (w 0x6ec5c082010b85 0x117444f84229743 0x28a65148668913f 0x2e962de813f0bbd)))) (q (q (q (w 0x181a5d7c13f0b59 0xb7c2e386bb1726 0x2f7e09c86049727 0x2eba5f0c83b08b9) (w 0x23d2423c8470272 0x2f8e22c8baf882e 0x296a5f2c3190d69 0x2f4a5f3c4590fb2)) (q (w 0x2f4e0ee87af140a 0x19441de88a71399 0x2f9c217843b139e 0x1cfc3bf899105f2) (w 0x4244e74be9945e 0x2b240dd8beb959e 0xae416489cd0ca2 0x1dfc39f861917d2))) (q (q (w 0x2f4e4118a2f17a6 0xb1c52281a714f5 0xa443d5891d05f6 0x208e4118a2f17a6) (w 0x206c22e889d113d 0x22765bb866a9037 0x1b9436884d10d39 0x17a445a86048dcb)) (q (w 0x1b6426586d2916b 0x2fa6033844897a7 0x1e04109881510f9 0x22d433a487d8e7e) (w 0xb143ab48b58d56 0x2fb60d5895a8eaf 0x2fbe33984cb0ce1 0x2fc630084cb0c05)))))))) (q (q (q (q (q (q (q (w 0x2fce35a84cb0d6d 0x17225facbdf0bd1 0x3942914bf7827e 0x2161ca80850a4a) (w 0x20c03181030099 0xe5404284fb025a 0xc5446e404d80ce 0x20e2868a7880c7)) (q (w 0x21609b815d1715 0x199a072c17908f5 0x1bba081c5b5113a 0x4e4303412d8402) (w 0x200c3de447b8bd6 0x264a27dc3ad1402 0x672291c3ff1032 0x1f920cec2f903f6))) (q (q (w 0x25b2292c28f081e 0x1dc44dd47bd850e 0x212a3b8c05d149e 0x1f961938827074a) (w 0x392425c4cd0d31 0x269c03f489d851a 0x20de5dc883691bb 0x21b243ac8cb10e9)) (q (w 0x2ad4335486d845e 0x56c2ea825b0cee 0x159416c86790cd2 0x1622465c7170e32) (w 0x2dfc2e5496d85b2 0x82c17d49938b56 0xb6438b87009717 0x28d45b48a7f139a)))) (q (q (q (w 0x232c51788370eb2 0x29fc041859a8e03 0x28bc3ac8a35139a 0xc5423086ea8107) (w 0x13dc404847c8dd7 0xff41ff83b9062a 0x292c283875089ef 0x1c5e407874b08aa)) (q (w 0x13406180c5010d 0x7ec38b8667072a 0xa1452189cd14e6 0x123c44e872f04e6) (w 0x1844332866d0cde 0x12fc2a7404d8cee 0x1f64142c2c7010f 0x1ca459f44bf939a))) (q (q (w 0x1cbe06b80d507ee 0x199c397870504dd 0x12fc143866b11fa 0x134229844f1006) (w 0x17542fa85b508c2 0x4dc33786770ce6 0x22740ae815b02aa 0x29fa026ca79091e)) (q (w 0x59c52389c90eaa 0x1d441e083d51216 0x227422a83fd0732 0x1b0447287f70e96) (w 0xe5c01383388783 0x10b41dd87610922 0x200c1c5835d069e 0x163417e83c108a6))))) (q (q (q (q (w 0x17c35a85710ada 0x31434c813100ba 0x4bc2c480c10186 0x17943d485c105b2) (w 0x1afc36086d30ce2 0xf9c02686210d1e 0x56c0aa81370e32 0x20dc3808bb902ba)) (q (w 0x11f40c28956804f 0x1c341c5831506ae 0x17422984071006 0x304098804d89ee) (w 0x4142c4812f0d42 0x18242e4846105b2 0x1b5437086db0cf2 0x1c645dc80270d9a))) (q (q (w 0x55409b88370e02 0x40c339402782ba 0x40e4a682b280bf 0xace06b80d50e99) (w 0x81415987dd07fd 0x118444e89cd1486 0x29ca159c6730cee 0x19bc15982870e2e)) (q (w 0x1c6447e866a8567 0x2ee415986670ce6 0x20dc38080270806 0x123c53c815d0b6a) (w 0xf02159cbb90e32 0x162406086991182 0x1ea42e082d9025e 0x30427b42fd8ce2)))) (q (q (q (w 0x118416c8105025e 0x1b8436d86790c12 0x1c645dc82fd0566 0x55409b88370e02) (w 0x20c013840302ba 0x132013c8370e32 0x2114098869d0182 0x55430289c1010a)) (q (w 0x19d416c86c5026e 0x2da2026c6d708c2 0x1b740268a2f0eb2 0x1b7c368850d113a) (w 0x20dc3808719004e 0x2e4c24686ea804f 0xe9402c824f16f2 0x5740aa81370f02))) (q (q (w 0x55409b8781137e 0x20e4228600809b 0x20c02688450c11 0x268406080d7017a) (w 0x4dc3c0882315a6 0x9c057815d02aa 0x21a41fb86fc809b 0x8bc30b873b1022)) (q (w 0xd3c4e7882b06a6 0x2b4c4c884610966 0x273456481bb14fe 0x13439f8a2f0efe) (w 0x13601387811046 0x216539889d13a1 0x13410989eb150a 0x17c33a4027804e)))))) (q (q (q (q (q (w 0x4c45c681e2809b 0x1e044dd87830376 0x180c5bf85c280bf 0x13402f80bd8d36) (w 0x1ebc01381831272 0x1e0c0ae8155026e 0x132159c7811046 0x273416382f9042e)) (q (w 0x17e423805e809b 0x10ec1648be705f1 0xce61638af485fb 0xce4423805f0179) (w 0x13417e85251062 0x60c5dd89390f06 0x1e044118a2f0f5e 0x29c2026c0270566))) (q (q (w 0x9c0268183113a 0x2bc56b871e809b 0x4dc0aa815d0ee2 0x9c02687811046) (w 0x17c3a588f680bf 0x125c23887811046 0x17e013804d00b2 0x223400e80931555)) (q (w 0x122c02181f70efe 0x84c0ca8a7313a2 0x2eec0c1847100be 0x9e013804d00b2) (w 0x242a026c31510b9 0x1a5202fc271016e 0x19ea05ec6670de6 0xace342867f0fd2)))) (q (q (q (w 0x1a121aec3190d3d 0x213a1cbc6830996 0x132c2d143bb8092 0xd7436943c18b0e) (w 0xc4a1aec93f07e2 0xd943ff44918e4e 0x22c41c28307061e 0xc341cd84908967)) (q (w 0x91c121854e897f 0x2dc43f44f78472 0x15b642586ce8a4b 0x1a6a2b8c7d10709) (w 0x15b62b684cb09a2 0x1a522c6c2cb0a9d 0x2c2a225c4450896 0x5042ed41938326))) (q (q (w 0x1a3e22286b48b47 0x2012375c4450d65 0xca60028329078e 0x112a37ec0050e91) (w 0x1c063c380d70652 0x1ae238bc4450c39 0x26f42de4727888a 0x111435b863b0cd6)) (q (w 0x1cbe022838c8c77 0x1d2655387550015 0x1fca31dc63b0e4d 0x1ada3a6c7f713e6) (w 0x10345714755888a 0x1dc6205880e8ec3 0x1c0a3d4c4450d75 0x9aa3eec7090ea2))))) (q (q (q (q (w 0x22e41e380b7103a 0x1c5a05bc4070806 0x1c04394840101aa 0x1d44026844b0f0e) (w 0x101c375844b1006 0x1ea43aa8461016e 0x291205bc7870d1e 0x11842ad855f0e0a)) (q (w 0x1ca634787a90eaa 0x1ca2256c55f0959 0x1fba2afca4705da 0xa0c17481fb03ea) (w 0x12d42a7855f0fea 0xd3c0228049095a 0xe9c24785630aaa 0x118422c81370732))) (q (q (w 0xf5434787a90eaa 0x112c22a875107f6 0x1c0406a87170dd6 0x2dc1ff80d3158a) (w 0x18ea247c7870e4e 0x35438b848f12a6 0x11541d3878707fe 0x1c9c05b87010896)) (q (w 0x1ea43aa8461009a 0x1bac3a587270d1e 0x2de3c3844b0ee2 0x2dc3cb840d0fb9) (w 0x1e1c22586eb0ee2 0x101c2058490816f 0x1c0a247c3a5081a 0x2dc1d2848f101e)))) (q (q (q (w 0x139a05bc6eb0f0e 0x9b2256c47108e6 0x2dc2254245848a 0x25f40b68826816f) (w 0x1f920b6c327126e 0x654136cbb50122 0x60c38388f7104e 0x5b4206840b1256)) (q (w 0x1d14193838d008a 0x2dc23b87011336 0x112a2aac44b0f0e 0x14da2afc555074a) (w 0x18ee45189391766 0x200c1ff8bc70306 0x2dc23b899b064e 0x155422583990abe))) (q (q (w 0x220c5a640b78f0e 0x157e1398a4c8aab 0x13aa380c15b0fe9 0x2f344318365127a) (w 0x194a38bc745104e 0x19aa394c0b7088a 0x1c045624445888a 0x9f6394827d04f6)) (q (w 0x7c380c0e901b1 0x24dc41383ff0a6e 0x112c05b8327178e 0x24e23f2c787081a) (w 0x1c9a38bc1830e2e 0x1c5c347848f0f76 0x116c201840704fa 0x1bac3c380b708aa))))))) (q (q (q (q (q (q (w 0x1e1c43987970896 0xe940268726816f 0x19041ff404d8896 0x158c2228231009a) (w 0x1d0c13e87290ab6 0x1bac3c383991006 0x1ea43aa84610896 0x60c3c389390d1e)) (q (w 0x112c05b83a50f2e 0x1343f287dc809b 0xe7c1cc88030e86 0x1e1c0c180b7074a) (w 0x1d2a026c6eb0896 0x1e1c02680b78ee2 0x1d2a026c6eb0896 0x5242d6427d863e))) (q (q (w 0xc1ad4445828a 0x156e46782e88897 0x6040bd82a70f55 0x190624a89148ac7) (w 0x492347c40f08b1 0x21842a746eb830a 0xf7c45188708e2f 0x1c9e2068ae307a6)) (q (w 0x1d2a394c6c50625 0x1342b2475591f2 0x1e1e3e6864c8acb 0x1e5e58e84c70dad) (w 0x13aa3d4c1bb1635 0x641ff47bb92ba 0x1345ea47cd803a 0x110e08584428fbb)))) (q (q (q (w 0x1f960a1813d0b59 0x1bcc09980670b79 0x2f602680bd009a 0x18ba379c04d10ed) (w 0x4e42eb462f809a 0x5042e547e98bee 0x1fd606384628fdf 0x201633d84cd0d09)) (q (w 0x202635b84cd0d29 0x207633d84d10d05 0x248221fc43f07f9 0x1e5c34d48238942) (w 0xecc22e4797963a 0x20c60268a789057 0xce1b483710065 0x1fba1b8c1550f8d))) (q (q (w 0xa7c5c547ef827a 0x10a60268428906f 0x1172425c94d0b11 0x16e2427c3b302b2) (w 0x1a8242ec67b0286 0x19fa434c67b0ad2 0x1a1a43bc6bd0ad2 0x1e023bcc77915da)) (q (w 0x24223c0c04d1606 0x21fe237817b08e2 0x4ba441c9031311 0x22e6060812f809a) (w 0x1b32460c2bf161d 0x6ec41f48cb97b6 0x1a842b3869c907f 0x1b6c2b386d691fb))))) (q (q (q (q (w 0x1af42b386b89207 0x20ae0ae882a926f 0x25f636a85670da1 0x1d64108896513a1) (w 0x102c3a5496592ce 0x26fe13d87ca9343 0x17d44ef88870b69 0x1fbc3f449c98cce)) (q (w 0x249e16a89268fd3 0x182433081071121 0x16d24f9c04d0bda 0x199c339867516ee) (w 0x1d60cb8074946b 0x10fa098c04d0261 0x534155443f809a 0xf4c1ec886e829b))) (q (q (w 0x29e603385b4948f 0x4c2448c04d1121 0x1344294aab80de 0x1cc6026873090a7) (w 0x16ca562c13d0bfd 0xed43f24aed8b12 0xcc257ac13708ba 0x1b82523c86f148e)) (q (w 0x1982585c5110a2e 0x2c3e585865f0a16 0x2c6e35084cd0db5 0x280e21e8a0311f5) (w 0x97c0fd805d03e1 0x7c602682e90266 0x9c44f780d502d1 0x4ce026813293df)))) (q (q (q (w 0x10aa09ac04d0269 0x1341f8442b809a 0xfce02683f287e3 0x10b21f7c04d07dd) (w 0x1341bd442d809a 0xdf6026837c86f7 0x211237dc04d0df5 0x13445e4845809a)) (q (w 0x69602681a4917b 0x299a453c04d114d 0x13456b4a67809a 0x2c760268b2095af) (w 0x223a503c04d140d 0x134428488f809a 0x2136026884c90a3 0x2bfa590c04d16f1))) (q (q (w 0x1344734aff809a 0x22d602688b491cf 0x21f25a6c04d176d 0x1345d8487d809a) (w 0x9e026802696f3 0xd72159c04d0565 0x134041435d809a 0x20e00c8aba809b)) (q (w 0x8541d788070dc1 0x56436e823f08be 0x17ac1c88393066e 0xefc1f480c90c46) (w 0x15dc2cf858f060a 0x2ac0d285750002 0x171c21783cd0862 0x10b4037806b00da)))))) (q (q (q (q (q (w 0x4bc4bc8589107a 0x18a434886c70d92 0x225a000c353020e 0x10bc1dc887311f2) (w 0xd4c083883d085a 0x1b4c3d286bb0d3e 0x4f436980011772 0x235a000c69f0d76)) (q (w 0xe94275886706ca 0x1b61a7842a80d7 0x41c0368b590715 0xe942ab873b026e) (w 0x1aec21e8607085e 0x190c403406d8d92 0xe94364806d081a 0x2ae598838a80db))) (q (q (w 0x4dc1d2855706ca 0x181c1aa85ea847f 0x74433b89910596 0x13ac250852b0a9e) (w 0x1ab42f5823f09ce 0x116c4398807083e 0xe94364806d0fda 0x127c42b87ec80db)) (q (w 0xe94036841b0f7e 0x140c0d6899080db 0x127c0ea85330a72 0x1b2420d87df0f7e) (w 0xc163648702847f 0x197a19bc5571059 0xd7406080cb04d6 0x153c0e889910486)))) (q (q (q (w 0x1aec250852b0a62 0x17ac27384eb114a 0x100c403841f0972 0x1d2c43986ad060a) (w 0x1b43648551047e 0x153c1658990847f 0xc164148861144a 0x10541d8843d0a02)) (q (w 0x6921aec6c9102e 0xe4e02e806903ea 0x1aea1d7c29b0a09 0xed42e385571722) (w 0xd7611f835d0c0e 0xd721dfc1050261 0x8fc1da85c700ce 0x2d12036c06d0d3e))) (q (q (w 0xfba11fc3190aa6 0x32c1f7435d8aa2 0xf362a885d70c9a 0x205a1f4c9c70c95) (w 0x4fc224443188de 0x15d657583f08a0b 0xdfa2c7caeb0265 0x4fc2db459f8632)) (q (w 0x219c00189b48c47 0x42456746439446 0x14cc24f874a8da7 0x1e962ab81328e07) (w 0x1a9e35382330cb1 0xd723efcad71711 0xc641f8483d8196 0x19c411886a690c3))))) (q (q (q (q (w 0x6c0fa46a78cb2 0x2b94354401b83e6 0xd4c32d46a986a6 0x4bc2318ae6938f) (w 0x2aee03281329447 0x109a572c0650b75 0x16f2213c3bd06a6 0x6437e4ae780ca)) (q (w 0xca400c89608dfb 0x94c56a8a83064e 0x103458543298006 0x2c7c4704b319506) (w 0x114024855d0aa2 0x2c2c5e381830336 0xc9c598832902da 0x23861298ad51506))) (q (q (w 0x4dc09e811d0c0d 0x5b401f804711c2 0x104436489330652 0xc9c3eb83d71616) (w 0x94c56a8b311146 0x10340b648e19506 0x287c1d78748963f 0x60c48783130336)) (q (w 0x104458f8357008a 0x1b2419488e10d12 0x2b5454183271616 0x60c4ca419b84a6) (w 0xc0cd832712a6 0xca61298ad51506 0x1e621d7c7cd02d9 0xca41d74749830a)))) (q (q (q (w 0x2a0c0cd87fb1662 0x1a220cdc25315aa 0xca60fd81ff1232 0x181a3fdc25116dd) (w 0xc541be48e195ee 0x79412c8764963f 0x15742e3820104b3 0x66c34f806f0ab2)) (q (w 0x15642ae82589663 0x2cc40ab832900de 0x2d4c36e819b0d3e 0x2b5454184130546) (w 0x1fea0abcb0b04a6 0x17c448c82f7042e 0xa8c29b825315aa 0x1b245858a830826))) (q (q (w 0x4dc3918157026e 0x2d4c2f881dd02ae 0x2c2c54184130546 0x1fea0abc25315aa) (w 0x17c448c82f7040a 0xa8c29b825315aa 0x56c5858a830826 0x15743648157034a)) (q (w 0x1e4412b884482af 0x19dc2ae85510c0e 0x19c5a5867684af 0x52c2e3819b0d3e) (w 0x95c344414b826e 0x52e09b814b02ae 0x148a031c06306f9 0x1d5422e415787a6)))))))))) (q (q (q (q (q (w 0xca6364825988b2 0xca2291c3151159 0x2a0c58584130296 0x17c63648a028297) (w 0x11640a988510b8d 0x94c56a855d0be2 0x504063819b0d3e 0x2c2c206814b0bd6)) (q (w 0x17ac0a082571506 0x154417442578296 0x93415347fb8aba 0x19c09f81329233) (w 0x2d2e08388909663 0xca412b815d0d11 0x2c2c20685c71506 0x1a7c2ae8b311506))) (q (q (w 0x52c2f580c70336 0x95e1d587628337 0x205c3b1c4bb1149 0x222c41185011322) (w 0x125448f8257100e 0x2a0e0cd865f0d92 0x181c52f80010db1 0x1b24439843b0e96)) (q (w 0x151c344855d0aa2 0x1dbc14589910976 0x2a0c5b3840d1046 0x57a000c19b0cbe) (w 0x205c2288501060a 0xa5c00083b50762 0x1b242a383290ede 0x197c5418b67081a)))) (q (q (q (w 0x22e41fe40018336 0x5e40db80be860b 0x2c3439c84a707aa 0xa5c00487f707fa) (w 0x1f340af807d01a6 0x10dc3a640bf881a 0xe9c2c8887301aa 0x66c32f86c900e6)) (q (w 0x2912541c40d0f9a 0x104451882911126 0x103405f88af17a2 0x21c429f8872817f) (w 0x3543a684110732 0x2a0c05f80790b22 0x40cd865f0d92 0x22ba05fc40d0f9a))) (q (q (w 0x1d140af875107aa 0xffc022807301a6 0x2fc19388a3075e 0x10340cd865f0d92) (w 0x2f1c457815e817f 0x1c2c1c680d3074e 0x66c32f86c9064e 0x1d4205fc0bf081a)) (q (w 0x103400086c90e12 0x1d2a05fc0bf075f 0x21cc208874d8d92 0x40409740bf817e) (w 0x1b2420889428f9b 0x238c4514a83881a 0x80c5418751075e 0x5540a986890b8e))))) (q (q (q (q (w 0x15443648137017e 0x103400086dd0aba 0xe7c3938750817f 0x2fc22c845d075f) (w 0x2fe00086c9081a 0x4ec34482730de9 0xf7c30388af0a6e 0x1d4422c85c7086a)) (q (w 0x154436481c9074e 0x1b740cd865f0aba 0x1d3c0d244358002 0x238e13981fb0e4f) (w 0x181c2f588c30d75 0x10d422e87c7083e 0x1c9a21ac55d0d92 0x191a393c1fb0402))) (q (q (w 0x241c3a78ba912f6 0x197c14885590aba 0xd5433b497b8336 0x197c3be85eb0d5a) (w 0xb92541c0bf0336 0x238e173892711c6 0x181c54186890f22 0x66c32f855d0aa2)) (q (w 0x10d409b80010dba 0x249e05f86ad16ce 0x2a0e0e581831551 0x1e24554c05d0df5) (w 0x1152585c19b0cbe 0x7dc21e8a1d0702 0x244439a848b0e9e 0x65458581831506)))) (q (q (q (w 0x197c00086890d92 0x223c3234a838336 0x17ac2e380c91506 0x5540a781530d12) (w 0x2d9c21a8137124e 0xdf205fc0bf0d5a 0x1b742ac8a8907d6 0x2fc34f806f0002)) (q (w 0x5644ba85ea87d7 0x2fc34f813707d6 0x10dc22f44358d5a 0x3e41f18a010626) (w 0x107c58687650182 0x25d42f58421052e 0x66c32f855d0d92 0x10d435680bf0d3e))) (q (q (w 0x4f447085ea81f3 0x3e636480f90282 0x3e42e3814307d5 0x17c430340f98d5a) (w 0xfae09b813d08b2 0xca607c840d0651 0xc541bf803903c5 0x31406183ff0aee)) (w 0x15642ae86fb0182 0x3980de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136905371869298),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,5963300801112129927959924936359976),(11,569517707961641409315949715604),(13,8597218666330316988586),(17,1035937327380496551),(18,6124994650490130194503),(19,136352395354240),(25,70428083376767420421308561),(28,4560796432789948312353411256894328464249978905),(30,14362787926),(33,96768768655499),(38,8486204891527316242454),(39,4353954082181329248306),(43,4787153802823830214726680507973770),(44,16175136961),(47,116010759012502),(49,65289926854581615318982670),(53,8892366589103936438448),(54,136905371951218),(58,1040428282691068039),(61,932341341542989959),(65,824254950485975175),(66,8412584592956764577964),(67,1098999269116313773),(71,114910240563337),(85,62871780481782190484750361),(86,282270278373146871828672757766),(87,16174817343),(88,954862089062776981),(91,125359158386895),(94,7600707110803496763414),(95,136903090167922),(110,117659959230615),(111,50031738748942),(113,118760209195161),(114,101167352111273),(124,75264155630608468788387887),(129,85765933981746),(134,1278107),(135,475423985564098357048937594902),(139,66801121396443998319747208),(143,66498041368780108440174737),(146,517946396499173414),(147,4243165518152600313889),(149,117658482778198),(150,4169459590705384341521),(151,34087008157718),(152,34087008157710),(153,34087008124942),(154,34086605471758),(163,4722659249284238778385),(165,84120626413623),(166,614076596982460083579682824349),(171,571997215075997497177148752022),(176,111606604980283),(177,977344347165614135),(178,163355144567727868511113725296057621217314),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,8523368657784717525126),(183,14794739135668052885538),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,227),(196,15906513073),(201,932345739924816007),(205,7986888759),(206,58337607492812340682154001),(207,1035923583082487942),(208,1425454),(210,11677450286),(215,106114684625049),(223,11678351531),(224,11544125578),(225,927820695726317583),(228,1121521666105155791),(237,124806650757288),(248,29080310734375971270834815960336302102),(276,1080969475564880016),(277,4280162589091381600311),(281,47832514355250),(283,12215287987),(284,12081062034),(287,38991805749724359965663246),(290,64079857665644473118539925),(295,7674777888649368436870),(299,136905372786893),(300,125358822842528),(301,117657945194519),(310,4888632711090444262899068058214543),(318,1026942225505444039),(322,1098999269116354733),(343,270248416591036442),(344,517946946456313898),(345,927847081858039834),(346,14362869846),(347,32438948806682),(360,4722659249834732945440),(377,869295894964731965),(382,1116998822540869789),(385,136355079839911),(386,7969961829215292882970),(397,9187541526327286505660),(398,7301964598591474088643648282755110),(404,75264155387414088910381103),(408,69521204589671502350762184),(409,69521130766659259036942470),(410,1085489020795486384),(411,581012182834298905),(412,106114483224721),(421,1049431081818857606),(424,2028466290842674116885172300431366),(426,47832715468825),(430,581012736281559062),(431,4243215057748501389391),(437,517964540790104138),(438,923341288442667156),(439,1085495068377850032),(440,1121521665501044893),(444,14564319433),(445,495439944778072078),(446,495439944778039310),(447,495439394686681102),(451,936862535503896711),(457,6494019569317285339151),(459,126456723005504),(462,1026937277300465809),(465,33249260347934903160397866),(471,75264487735108272215695567),(477,114363102224523),(479,279255614637711374),(480,1035908187906162799),(486,475423986818769702332698083392),(487,112434528974226188065472562),(498,1085473625686335657),(500,69519949891262831195979823),(501,8523368657778475802657),(502,4353827965996922167366),(503,531473140380483606),(504,531473140380385302),(505,531472590289027094),(520,136903627759817),(528,1121523314298642585),(531,4243233072696968011855),(532,50583642456090),(533,50583642390554),(534,50033282596890),(536,132506386596049),(542,125359158263965),(543,7969961796231957798986),(544,132504641339545),(545,481935743771074619),(546,702640711069343769),(547,463918595744325646),(548,391847254589382670),(549,13691871367),(561,50031738748950),(562,544971292731129894),(563,47832447057946),(564,596758433233548811791408177292),(565,1044962122311327951),(566,68915892985502365178314899),(572,35667554925223303713710150),(573,85772108447777),(583,8892366596801189044431),(584,74962293182703809685225672),(585,1080982672120594589),(593,616566683599825468032627966121),(594,1117024664621465768),(595,1080992019110232232),(596,1117020816129196200),(597,1117024664621220008),(598,16175112400),(599,5313175762413703004207),(600,486447588594638895),(601,9150670554527931424966),(603,69823878608786598065922194),(606,9187564032779745624237),(607,74962293182703809349656776),(608,131957301805228),(620,35667554893689309155221583),(633,132505916383377),(635,129757137494162),(637,8412683686441143943313),(638,8486479672687237652682),(639,545000429789265945),(642,391847254119555086),(644,136355885252788),(647,9150548929847785488503),(653,126458199982199),(655,123314861355260900778098742),(657,896275155826376783),(658,116010826260627),(659,4722911482202070376473),(675,16712081601),(682,127008761110697),(685,614073271218727776875710906400),(687,833229156942012438),(689,1121522214183026840),(690,70376663924798),(694,15436726383),(695,8486466158039661658246),(696,8892357580805170086086),(697,120960172171409),(698,64684246648837511576215622),(700,15089887040847405711394),(701,83019235287072),(702,1226679837741495606097674426274549346397913122),(703,531455546046693398),(704,127008761258150),(705,3350823),(706,828762948562706567),(707,1035908187906162790),(708,355818457570426897),(709,100067235586094),(710,1099008066215911581),(711,7896026202246914244622),(712,80273610948722),(713,1080944184179867760),(714,702641815480746012),(716,1040450275608019079),(717,1116991675178483832),(719,4058747614811778531342),(720,132506722099376),(721,927825091357057057),(722,50583642390587),(723,64685206127272410331078795),(724,48384350666807),(727,517964540790104090),(743,684627416971264024),(759,118761216123083),(760,1040453024387145842),(773,1035927975893532719),(775,819754099772031030),(777,4243215040154167599151),(778,864771402066083904),(779,927840490828922958),(780,963869287847886934),(782,80273610948698),(783,7822338331537795268742),(785,864770297587572761),(786,455617249454590607030151929870),(787,1026919683100868776),(789,648581022463950895),(791,481935743771099215),(792,15503769766),(793,9187582063123053093072),(795,72846340947973834312122568),(796,1121521666306441376),(797,4949502224333669549936963355074711),(798,972895730972352647),(799,1121523863249158325),(800,75264524642109967430238414),(801,8486497687085747134664),(804,770176016668516450),(808,810742502202245148),(839,120960708771993),(851,8486466144289927512120),(852,569517099661317876882403319822),(873,409860555399315485),(881,1035943925054292115),(882,131956832059503),(883,125359158403281),(884,113812943519882),(885,752164363649351735),(886,136903694680245),(887,4058562945784431853585),(888,4722659247634904252433),(889,50583642456123),(890,38689795484596856347164689),(891,105565331505215),(892,15435874331),(893,35736275566606),(894,14429577351),(895,1035907085977903119),(896,6826115050925536198790),(897,9187577559522888884440),(898,6161744005855139651682),(899,74962256293719262832951494),(900,1121528264047395029),(901,8523422700980246069390),(902,8412692695292820635790),(903,4464621008333423632416),(904,6789226010846232264727),(905,12886392895),(906,864790096045736000),(907,75264635367607107359219900),(908,16108011631),(909,409861654910861326),(910,126456051998839),(911,5756032703432474615840),(912,47832514355238),(913,72542670448848202592682128),(914,113812742217870),(915,69822255308784818331197457),(916,1080980472493310064),(917,34156212980577554080808998),(918,118211527385238),(919,936862535571259531),(920,279253415614423054),(921,132506990739663),(922,1044962122311065775),(923,559606930624056423382736355374),(924,1121523864993988761),(925,132505648357536),(926,125907034644600),(927,1085473625350676640),(928,132505648308384),(929,125358822776992),(930,1040449725382910154),(931,125358218412185),(932,752161614132011022),(933,15302631624),(934,14832697458),(935,1040432681274704047),(936,125358554357967),(937,954878032853188672),(938,125359158386897),(939,869290946961080477),(940,106114617548960),(941,1040432131183337622),(942,1121530462063755417),(943,824241204979908742),(944,16711983319),(945,1121528813870252205),(947,136352327721024),(948,117660630048832),(949,1085473625686343855),(950,132506453778641),(951,136905372663992),(952,14430101705),(953,1121531012692148424),(954,1117010363989803073),(955,132505983918158),(956,136355549544577),(957,132505111470256),(958,136902151168153),(959,132504104575136),(960,783676368243613728),(961,1425471),(962,810742502202146832),(963,9150449851754151936057),(964,1040432130981970062),(965,1121528813669023904),(966,126450683011155),(967,1035913683047817277),(968,85769557909565),(969,12886327359),(970,125359158337681),(971,16107815023),(972,495422350444249102),(973,972895731307430035),(974,9150670557827942449320),(975,16107036775),(976,16443138194),(977,869295345141883022),(978,70920647655438),(979,1035913683047768091),(980,32341680539510592244146190),(981,16711983288),(982,9187505490932324892829),(983,16107552879),(984,1116994424628682904),(985,517946946456313882),(986,1116998273120780461),(987,6530642832140206948366),(988,477901680581132207316355334158),(989,1085481871218172070),(990,869295345544462493),(991,1121528814205796553),(992,6161744005855072501830),(993,1116998267818156087),(994,936862533691826311),(995,1121521665500774557),(996,11879669898),(997,596758433233301061579059953696),(998,85216312164374),(999,136351119769643),(1000,1085492868750647503),(1001,38690090632502035633012768),(1002,96216797241383),(1003,118761685942470),(1004,136355885293748),(1005,531455546046693401),(1006,85765866651670),(1007,85766067978254),(1008,103915594293390),(1009,96218677321870),(1010,85771571175457),(1011,58336906516558436010918024),(1012,105563586494497),(1013,1085497268072218825),(1014,132505916866767),(1015,85772108046369),(1016,113259899117592),(1017,8412683686994054316182),(1018,409860005374984217),(1019,118211393167510),(1020,1062970470956474549),(1021,535964093543481376),(1022,8412710711340798935190),(1023,74962293209726508034818248),(1024,1103507267595632840),(1025,125358889951436),(1026,113262583472192),(1027,136904500256972),(1028,13825335386),(1029,1116998273120706712),(1030,68916926151810173283926151),(1031,118761685901513),(1032,132505044336838),(1033,43433930907686),(1034,106115020226720),(1035,132506453704913),(1036,14497194144),(1037,9150548945243297022104),(1038,1035941176878686272),(1039,106115221528736),(1040,14765596832),(1041,1121528812863414441),(1042,119310837670039),(1043,1040455773166624934),(1044,136905573990569),(1045,118760746262673),(1046,391847254589390873),(1047,120960037953681),(1048,70376663924795),(1049,4058747597217511890961),(1050,1121528813870252208),(1051,869290946692645017),(1052,409875398537773085),(1053,125358889861273),(1054,4759656335618532106265),(1055,3948044634570407501871),(1056,409860003361636369),(1057,1121528813870096557),(1058,32437740740630),(1059,85772108693537),(1060,1040449725517127830),(1061,5755739969456762519569),(1062,576527280139722814),(1063,118760745934993),(1064,355818457570394129),(1065,355820106837835793),(1066,1085494518957547718),(1067,1121526614914212056),(1068,1085494518957400233),(1069,1035925232752582790),(1070,927847086018904097),(1071,125358218682521),(1072,4353895520541424082966),(1073,1040449725382910156),(1074,118761685926023),(1075,8486466158589753508040),(1076,1117005970171502670),(1077,106115490029721),(1078,806203161198420015),(1079,8486475169637500305608),(1080,75264635363109006095343816),(1081,136903963369680),(1082,8486331036855090684078),(1083,136352327802970),(1084,1117024664621359281),(1085,15906570445),(1086,8892199938872944361518),(1087,127008962429102),(1088,1121523315976634537),(1089,4685689757393953524971057977983008),(1090,1121523315976364201),(1091,3357663239872708845585),(1092,1040455772629557383),(1093,1121530463808970968),(1094,132505111232685),(1096,30238516133913),(1097,1080992019110232231),(1098,1121496924475826311),(1099,9187514494833246453960),(1100,62127709175825),(1101,35667370430758769427931215),(1102,106115154436265),(1103,9150548945242827260056),(1104,1049444828667314345),(1105,1040450275608510671),(1106,1121528814205984976),(1107,414381199000559645),(1108,116009685147786),(1109,4722659247085215547417),(1110,481935193277063238),(1111,1121530462130938039),(1112,114363102494918),(1113,819750800968704143),(1114,8855401011472950493216),(1115,972895730904776839),(1116,83017288908826),(1117,113261912383542),(1118,576523981604839483),(1119,13758603409),(1120,4722659249284775673885),(1121,409875399007510553),(1122,118210788794518),(1123,391848905870098457),(1124,47832447057934),(1125,136354878759031),(1126,725127372923420697),(1127,1116992773347090489),(1128,4353954082181329248338),(1129,355818457369100305),(1130,69521130771167260804972683),(1131,69521130771167260872106184),(1132,8486466158589753524424),(1133,106115221397649),(1134,8523413688828961087626),(1135,508942495779250208),(1136,1026904837411717148),(1137,571983611228968481653965422624),(1138,8412683685340961161351),(1139,409845160223096846),(1140,125359090770065),(1141,1085473625686147217),(1142,1049457474863268041),(1143,1121523315976626377),(1144,132506990485703),(1145,132506990485680),(1146,1085492869287542944),(1147,1085492869287567520),(1148,14430118089),(1149,127008090284233),(1150,1117024662808698958),(1151,534854176828936409132123234440),(1152,4058765631409378418702),(1153,136355549028458),(1154,1085473625417711761),(1155,1121502422705299632),(1156,8560329705972183711912),(1157,100616455241874),(1158,9187564041576710930589),(1159,1121521666105204940),(1160,1121523315976560841),(1161,1040450275608289415),(1162,8560329705974532849870),(1163,1121521666105114777),(1164,9039769388963176186008),(1165,9187518998982964994201),(1166,1121502422705299616),(1167,136904768413877),(1168,1121523865061089449),(1169,1121523315305275561),(1170,4058639514674745696298),(1172,9039872971204916986007),(1173,1026942225639629000),(1174,8855486620551492485288),(1175,972895731106373779),(1176,409875398806396960),(1177,1026942225236975816),(1178,14564352146),(1179,136355549028442),(1180,9150666051479267893455),(1181,1121523315305160857),(1182,100067437764751),(1183,517963990832963606),(1184,517963990832963609),(1185,1026939476256555165),(1186,131953610055734),(1187,1067467474789294278),(1188,136904500183200),(1189,119309226336310),(1190,10469466139),(1191,819705163584634902),(1192,1085463729074946190),(1193,932356186829086859),(1194,119311374639250),(1195,96218408665226),(1196,8486322025257252274310),(1197,96768768704678),(1198,130303940485286),(1199,1085463728604979342),(1200,932356736584630410),(1201,120960171901073),(1202,8412584588557644144785),(1203,106115020095641),(1204,106115020071065),(1205,1026934525031293073),(1206,355816808302985233),(1207,4169256928722756698144),(1208,1040428282691272873),(1209,1085497266528559277),(1211,869296444452053046),(1212,409861653098897422),(1213,616563962151438033149499932686),(1214,1117024664419311718),(1215,4058765635257266298927),(1216,9150670557827942441133),(1217,1067478468093370536),(1218,7637780809464317075622),(1219,16616688737389691836617105506075492358),(1220,1040432681274695830),(1221,6161892629038070423602),(1222,788210208669253766),(1223,7342335626572483805222),(1224,98967590600818),(1225,386283236751202113364898873368),(1226,69823804979453883109982342),(1227,1080943079298834479),(1228,15369437304),(1229,125908511481958),(1230,35667554925223303713710118),(1231,15369633904),(1232,125359158403287),(1233,75264635255000071962632344),(1234,495422350444249105),(1235,127008760782983),(1236,972895729025728659),(1237,1121528813870399654),(1238,8412710711890353062045),(1239,1026939476525047968),(1240,1121521666105139360),(1241,1040456873080905927),(1242,14832722058),(1243,576949579437753854169768378502),(1244,1035947225669755014),(1245,113259361722383),(1246,508965585724760081),(1247,596758433233301061579059945504),(1248,131951865233435),(1249,927847080649941007),(1250,797233348962942992),(1251,819705165262708790),(1252,62266763962518419779567648),(1253,68915892971992665942253714),(1254,98967590600762),(1255,98967590600794),(1256,8412526042313250930856),(1257,819754099772031039),(1258,12214329398),(1259,1491007),(1260,12416393279),(1261,12215238719),(1262,12885426239),(1263,1572927),(1264,864749957629435968),(1265,34760676079558595959185450),(1266,8523413693231168536710),(1267,101716571013289),(1268,121510397894802),(1269,1117025214175502509),(1270,1085495068847669424),(1271,64986515114354248252702858),(1272,9187505475537685807239),(1273,9150404801464227528795),(1274,7084360467906450227263),(1275,8486321992267675230262),(1276,1121502421899878560),(1277,7969961829223346929810),(1278,1040455770549117063),(1279,13825359983),(1280,125358554357905),(1281,1040456873080971421),(1282,16644751479),(1283,4722884455656503885871),(1284,9187577558973266985127),(1285,1040428282691289257),(1286,12416573609),(1287,1121528814205984944),(1288,1085492869287575764),(1289,136904768684213),(1290,1121526065158389941),(1291,62264992867876677941059626),(1292,1103507267193020623),(1293,1117024664621359272),(1294,131957033476281),(1295,1121523315976298665),(1296,113813010899089),(1297,702611573809872918),(1298,1099008064873668765),(1299,1121502422369714342),(1300,1117010365533331514),(1301,1117024664621293736),(1302,648550785088839695),(1303,106115154485408),(1304,1121523865061171383),(1305,869295344739156113),(1306,1080977169931001914),(1307,136902151209113),(1308,1080981022584717456),(1309,32342566113845914806902847),(1310,1103483076057931942),(1311,8597218685024632193230),(1312,106115221553325),(1313,106115221545133),(1314,101167352152230),(1315,8486497688185728516296),(1316,1099010264769462444),(1317,9002952466407603216561),(1318,517946396499173398),(1319,132505177284623),(1320,69517477788854081183932474),(1321,918845935957803149),(1322,8412706208841018761376),(1323,1026938926500774048),(1324,68916594078870756385980584),(1325,1098999267975372960),(1326,927841582420713487),(1327,1121528814205788361),(1328,517963990832963654),(1329,409875400350056474),(1330,75264487744095128357609640),(1331,576523981604708414),(1332,131957301805227),(1333,824254949143756935),(1334,963879731866034322),(1335,128106460790951),(1336,74962256293718160435437736),(1337,106115154485424),(1338,68915892985501815422681256),(1339,869298094457921712),(1340,79170139275279),(1341,1026919682631073959),(1342,8412526040113757872262),(1343,1035926881885814886),(1344,8486331036855224877224),(1346,16175112368),(1347,8523413690482456576143),(1349,614091105974070521880817033383),(1350,101167351849095),(1351,75264635363083714307678375),(1352,69521130766643865874161798),(1353,75264635363083714307678358),(1354,62871780211568413543907354),(1355,9150666051479267508390),(1356,1117024664486740134),(1357,828762948831158441),(1358,1121530463808970936),(1359,517963990765748250),(1360,828762948898177171),(1361,127558852468911),(1362,564555066033151200969620537478),(1363,8412584591307564245134),(1364,78619443724310),(1365,355818458577109018),(1366,1117027412192166038),(1367,1121502422705234089),(1368,4243161012903638130713),(1369,8006783227888810475654),(1370,4464630029828476837910),(1371,136903225057464),(1372,1121515614361501830),(1373,279249017567887377),(1374,968375087236792467),(1375,1040432681274720431),(1376,9150512902143969075257),(1377,10201063448),(1378,125904550895649),(1379,810742502202212376),(1380,98967590600810),(1381,409871000759697425),(1382,1026919682631098536),(1383,32989308600346),(1384,125358822719648),(1385,15435948079),(1386,15436529783),(1387,85765866651662),(1388,75264524642109965081100456),(1389,481917598943272974),(1390,117657945169943),(1391,544971292731113504),(1392,100059182391339),(1393,16711983320),(1394,963849490866233359),(1395,79170877382671),(1396,13825335343),(1397,117659959230487),(1398,55011437810577314846867482),(1399,995414824928854044),(1400,1035911484024561697),(1401,869298093920878737),(1402,1085486267921604641),(1403,125354862911633),(1404,9187582063122516156623),(1405,103916131229862),(1406,3892551707),(1407,927820693310398496),(1408,78621188775968),(1409,409871000759820320),(1410,932341891634380939),(1411,8523413693231168536719),(1412,70126220951324129169359015),(1414,136905573728409),(1415,16644489335),(1416,132506990280849),(1417,131948845293658),(1418,132506721845393),(1419,118761148645521),(1420,1026939473034977425),(1421,136353267253359),(1422,32439284244505),(1423,896276804355612686),(1424,79171951124512),(1425,103915124400186),(1426,96768768655375),(1427,1026939476524662929),(1428,1026940026079535257),(1429,8523220016998996467744),(1430,1026941675816779983),(1431,833262149673730190),(1432,355818457100632081),(1433,824254950418817166),(1434,136903694655641),(1435,7084369427269700288538),(1436,896279553872953431),(1437,131955220668463),(1438,9150404794861318774800),(1439,828762946549137542),(1440,8412544060560386654376),(1441,7600923328665922953231),(1442,4058765631409311236110),(1443,9150287688076666077198),(1444,391845606865502237),(1445,50031470288921),(1446,648552434356191254),(1447,30409133081966396258690910418658131982),(1448,1116992773615968284),(1449,1121528813870317752),(1450,117659958722583),(1451,33247747692399012482465833),(1453,100061665476635),(1454,136903694917816),(1455,1049439880529477801),(1456,136353267245134),(1457,5756032705081943482384),(1458,74960116241692341310070841),(1459,15436791927),(1460,1080962878159519856),(1461,97312081043494),(1462,1026919682966642856),(1464,126456051982451),(1465,62264992867876677941059622),(1466,2393609092689340831525873215946779),(1467,508965587872505873),(1468,113252852039702),(1469,136351656632410),(1470,1116998823144915064),(1472,131948911910955),(1473,1080963428250927248),(1474,113253590360079),(1475,126451824091242),(1476,702595630622834702),(1478,8855139796090580492315),(1479,1085497266461581488),(1481,85771571576879),(1482,132504104665261),(1483,1080925489327243286),(1484,8855306450726129352848),(1485,8854941601973519376416),(1486,105557411495950),(1487,136903694672053),(1488,8855085706165807865899),(1489,869293696008462448),(1490,83572548124705),(1491,409875398806208537),(1492,103916198355110),(1493,6789212565475876470904),(1494,3210012717843029893137),(1495,8892357585203887341721),(1498,8892371093253386789040),(1500,16644882551),(1501,127006546518185),(1502,136349106495504),(1503,1117024656970113136),(1504,1080990362393010288),(1505,131956831346800),(1506,126457662595150),(1508,1040450275608486038),(1509,69520355917831526730317998),(1510,69823878775441777262977166),(1511,8855504605810728960144),(1512,616568195125877223662843969680),(1513,15435972719),(1515,1040455770616176806),(1516,65289853522526062416937096),(1518,9150512881256066572303),(1519,1080949679992348697),(1520,1026935077941280921),(1521,1085492869287116953),(1522,1035877398157582407),(1524,3210089287283032399889),(1525,54408008319257395654377501),(1526,1049435481946030249),(1527,15435948090),(1528,126454307086364),(1529,15435948122),(1530,1080949682677350433),(1531,1116971880478416921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42f581591725 0x1a7c31486910be2 0x436e81ff017e 0x66c29083e70a3e) (w 0x3e420683eb08ee 0x91407d44358652 0xffc0188a3908fe 0x34c14b81590e72)) (q (w 0x1a4401c85eb0842 0x7fc05f869f0c52 0xf9c28f80010dba 0x248c48984770a42) (w 0x10341f5819b0cbe 0x3e421a88730652 0x440e382e68073 0xba413f82810af2))) (q (q (w 0x53c2f5858303fe 0x147c1f583290072 0x1b1c07c83e7081a 0x15642ae85510c52) (w 0x436e85210336 0x304428401188ee 0xba413989890073 0x66c32f85510b8e)) (q (w 0x440d280bf0d3e 0x24a429b40f98aba 0x26a20e3c1951312 0x7cc2c889ef01aa) (w 0x9160cd865f0086 0x71c103828b1321 0x248c12281fb01f2 0x6940ca840d1226)))) (q (q (q (w 0x66c32f855d0022 0xa2c51e853681f3 0x1d40c189e4838f 0x1f240414075840e) (w 0x1d3c20f80db0006 0xa2c55081c71312 0x157400881a5032a 0x91607c819b0cbe)) (q (w 0x264414a820d0e9d 0x66c32f819500ea 0x8360ca8a4480eb 0xa5c42980c90bd5) (w 0x91403a85c7041a 0x66c32f80f90d5a 0x440d280bf0d3e 0x81c4c840758aba))) (q (q (w 0x107c49d874f038e 0x50c2f585c7052e 0x6940ca80750282 0x66c32f855d0022) (w 0x30459889c48023 0xa442ae89890e9e 0x1d60cd865f0d12 0x2043938b8312f5)) (q (w 0x197c14886dd0aba 0x61440940818336 0x247417d8afb03f6 0xa4404085c702ba) (w 0x17ac03a864700de 0x66c32f86890efa 0x2fc34f80010022 0xbec0e889908103))))) (q (q (q (q (w 0xa440ae8a33123a 0x61401c826e81f3 0x1c9c09f806f03ca 0x191c04080f90b8e) (w 0x2fc34f829100ea 0x15742ac80010dba 0x44344877d0bd6 0xf1a008c19b0cbe)) (q (w 0x22bc1ea82910a4a 0x66c32f8b67081a 0x66c32f8a31147e 0x445b3840d017e) (w 0x1d61ea83c68073 0x2adc44985031489 0x14e429b819b0cbe 0x21cc476874c8103))) (q (q (w 0x14e451f83d50102 0x103405f80010a6e 0x23b2040c01116ce 0x2d9c206874d0612) (w 0x14fc29940f98022 0x2d9c20680f9048b 0x30442940f98022 0x9fe1d9872d0b8e)) (q (w 0xf5450086f50b8d 0x21cc13f889710e2 0xa5c2f5814101f2 0xe4344808104e6) (w 0x2fc34f801116ce 0x197c2ae85510d92 0x600086dd0336 0xc9c08285890d3d)))) (q (q (q (w 0x53c06988c50c0e 0x1a240a18bb90aba 0x15440008a05004e 0x4633b819b0cbe) (w 0x2124156807f165d 0x17c12080050012 0x6544c482711216 0xe437886468073)) (q (w 0x17ac14181431772 0x154450280270d12 0x2ef4370819b0cbe 0x118c35d40398002) (w 0x4401c80818182 0x1a245de81430cee 0x197c2a88001004e 0x55c1fe40118336))) (q (q (w 0x2fe069840f08b2 0x50c01c80810ced 0x40138689177a 0x2fc0cd865f0aa2) (w 0x28145dc86c90022 0x460cd865f0002 0x2ee43648159017d 0x66c32f8001140a)) (q (w 0x2c5436e40398022 0xc0c17481fb03fe 0xa0c0a080110aba 0x1b842a880270d12) (w 0x45dc81950c8e 0x1b72040c19b0cbe 0x1a240fd81ff0ef6 0x6543238551004e)))))) (q (q (q (q (q (w 0x200c0cd865f1772 0x1b2400884071402 0x28142f5808107fe 0x5043fd80390002) (w 0x1a2401c85eb0506 0x43708551004e 0x1a7a05fc19b0cbe 0x3e602e806f0e4a)) (q (w 0x4ca0abc0730719 0x20405f80c101f2 0x2ee42ae81950c8e 0xe42f581410022) (w 0x197c2a880270d12 0xb92040c0010336 0x5042ae85510f22 0x154401386890506))) (q (q (w 0x4370819b0cbe 0x9c457d80b0817f 0x404060811d0242 0x200c02981310266) (w 0x54c2f88457080e 0x445dc855d0d92 0x1a2401c85eb0282 0x197c2a88a05004e)) (q (w 0x2fc04080010336 0x4ca029c0390bd6 0x1a7c2ac855d00c6 0xe4450083a7080e) (w 0x1b2402e805380a6 0xe42f581410022 0x154450280270d12 0x2c6000819b0cbe)))) (q (q (q (w 0x50400886c900a5 0x9c34480390bd6 0x66c32f8551140a 0xc9c34f40398002) (w 0x2a62029c06f01f2 0x69459981f7042a 0x204058803900a6 0x2ee40cd865f0aba)) (q (w 0x60088001140a 0x2af2008c33508b9 0x3543cd4039846a 0x20606b88b680a7) (w 0x2642058c0c10df5 0x1b9c18d40bf9486 0x486554895681f3 0x2a720cdc1ad01c9))) (q (q (w 0x36a138c28b147a 0x261a13fc0030012 0x2a401b80130346 0x4cc09881e503c6) (w 0x4e17482e7047a 0x222a01bc4bb12e5 0x2d5c2be40a98a02 0x8f626485648347)) (q (w 0x1592140c0010ac9 0x1f9c4c842ad89aa 0x44e16282c10226 0xc6e14f82991321) (w 0xca607b86e7014d 0x46a1f5c05d0269 0x1592044c08905d6 0x20ac21e44218ace))))) (q (q (q (q (w 0x454050443588b2 0x28621e8349089a 0x191c16f806f0269 0x4dc2b9869f15e6) (w 0x44c0d98990822b 0x40405081150582 0x2863648137086a 0x2e42d480250b21)) (q (w 0xb044c882370352 0x47408f8051012e 0x116c50083dd07a2 0x197c40186ad0806) (w 0x201c3708567004e 0x1b2445f8137086a 0x3743d880a10876 0x1ab40648567004e))) (q (q (w 0x201c37085eb1006 0x1b2445f8137086a 0x2941a4889e804b 0x9436e8223076a) (w 0x4dc21a88071006 0x116a012c6c9117e 0x14611183b5066a 0x25e053811905f1)) (q (w 0x224050c1010269 0x25c10e89910496 0x32444f845b0692 0x1744eb85eb0d5a) (w 0x159c01387b1004a 0x1b8440180510dba 0x22fc09b8435100e 0x28408e40898d92)))) (q (q (q (w 0x280404586e707ba 0x324012805d0112 0x9c4eb85eb0d5a 0x200c02886dd0ace) (w 0x22fc21a88070dc2 0x9646d81370d92 0x171a028ca31004d 0x962f58025027e)) (q (w 0x11ea044c54d09dd 0x10843704025804a 0x4ec17e86068117 0x38c2e3841f012f) (w 0xbec0128179043a 0xb0c4c840dd826e 0xbec17b81d101ba 0x181a071c13701bb))) (q (q (w 0x85c1b685c70276 0x20ec18d813705d6 0x40601280ef0d92 0x4ec2e3832911d1) (w 0xbe40eb82c50c0e 0x1b2407780f50202 0x94071831b026e 0x16440b0804a81eb)) (q (w 0x3dc05c808f0052 0xf841e986bb021a 0x181c09d85c71402 0x7341628677046e) (w 0x10bc09b86c903ae 0x85c04b85c68053 0x116422e802905f2 0xa8c14c831b01ea))))))) (q (q (q (q (q (q (w 0x4dc071828f053e 0x28408d4029804a 0x171c09d80650c0e 0x81410b81d30c8e) (w 0xc6c4ec80c105d6 0x9409b802901ce 0x171c1f5809e811f 0x19dc30381050276)) (q (w 0x23c17c81d7058a 0x4dc4ec831b01da 0x37401480c1004a 0x50c3444025826e) (w 0x2382014c5c7004a 0xa40128689027a 0x131c2b240298d92 0xa40a085ea811f))) (q (q (w 0x2642012c0250d12 0xb6414040298512 0x27e1c88454812f 0x181a050cbd30ac9) (w 0x132409640b98da6 0x4fc2eb40dd85be 0x20e04180da81c7 0xdf2073c961071d)) (q (w 0x19c47340ed872a 0x3de55a868a81eb 0x234a080c1950915 0x155c2c441138aae) (w 0xac14b80fc822b 0x17a432e85c502b2 0x230c41c85890182 0xeb422f402b825e)))) (q (q (q (w 0x17143a5872902b2 0x230c2c4802b0bd2 0x4ba015c6c50aae 0x60c48a40fd826e) (w 0x46e0f281a48233 0x47e00580071549 0x6920b0c3911159 0x155c42842378c26)) (q (w 0xa2614b815e8497 0xb161ab853f06e9 0xe943f684ad016d 0x164c2b58614816f) (w 0x18f41c68385008a 0x1d441fd83ff016a 0x115413e877915c6 0x2dc3bc8ae30ea2))) (q (q (w 0x268c0be8a4884fb 0x60c31d831b854e 0x140429b80e91052 0x1c245e483110e86) (w 0x2de13e80b70ef2 0x2da13ec0370449 0x7b43184329881a 0xdc3ec854e8693)) (q (w 0x12641a4822502fa 0x2f3425c84eb09ce 0x12443a58313064e 0xe94203840b095a) (w 0x2de05b83290ef2 0xca633c85690cc5 0x1d2c47887eb0965 0x1de43f683a5095a))))) (q (q (q (q (w 0x1a242b486e087a3 0x1fb42a183d087bb 0x15ac39443d18ef2 0x140429943e18ea6) (w 0x20a40e68acc87d7 0x29a42a785370492 0xc03c8a90886b 0x153a0dfc1bf0382)) (q (w 0x1a220e0c4bb039a 0x22c222bc6dd0ad6 0xe94256445f9366 0x12e424f88d888f7) (w 0x12ce275883509da 0x138429686430a9d 0x147e259849f092a 0x1d2c52f849f10ad))) (q (q (w 0x14961e8847b0fda 0x14da2a6c5ef06b5 0x15761e884550a7e 0x15de5b4856b0e29) (w 0x10ec22e82890ab9 0x19322aec3d108aa 0x19fc2fb855d1072 0x115421d80b70cfa)) (q (w 0x19722aec45d026e 0xcfc458457d9072 0x1ca41e885838a66 0x10cc21b855d0ad6) (w 0x115429f852508aa 0x140414485368abb 0xf84188874307a2 0xddc2ae839f0732)))) (q (q (q (w 0xc6c29b45ef8a4a 0x19d22f8c5011052 0xd3c54f46138462 0x18142f7857c8c53) (w 0xf841888743026e 0xddc2ae839f0732 0x15ac35c80b70d56 0x3245cb457d8a4a)) (q (w 0x1ae42be814f0bd2 0x4dc05b856b0d56 0xe641f083110e86 0x14941bb855d073e) (w 0x16dc42086628afb 0x2dc33e80c90cfe 0xc443a1814f0bae 0x15741cf839907c2))) (q (q (w 0x17be2be852506ee 0x1d0c1448137166d 0x19f429b85ef0622 0xf4428080b70afa) (w 0xe641bb839f07c2 0x198a1e8c5250aba 0x17bc2fb83d10212 0x1de21e8c57d0cfe)) (q (w 0x15a434245258836 0x15a438a455d8db6 0xde41e8457d8b36 0x17b42b485d68bdf) (w 0x190e1de883c8c77 0x1b82345ca610d11 0x100c345856914c2 0x204418a887707a2)))))) (q (q (q (q (q (w 0xc4a345c0b7056a 0xe9420a886704ae 0x2dc1e885ef08f6 0xe641f0468b8d16) (w 0xc4a363c37707c3 0x1bc6394856b0d02 0x15ac33e80ab0bad 0x4dc20f80b70aae)) (q (w 0x1bc4363830f1292 0x17bc3bc83d1082a 0x4dc05546f58d16 0x1ce64a084568e4f) (w 0x1bd435587270bd1 0x1b1c378830f1292 0x1a2c3bc8415083e 0x17bc1e880b70aae))) (q (q (w 0x11844bf86628d17 0x1a2c1a7855308ae 0x128413e854e8d8f 0x12e425984e70a56) (w 0x9f61e880b70736 0x17bc340892b100e 0x1b1c0ee83d10d16 0xe9446b46c78d06)) (q (w 0x1bd63bc84bf897e 0x1a2c2f780b70d8e 0x1ce42eb46c78d02 0x2dc33e8403083e) (w 0x1632393c3d10cfe 0x139c38a815f0a56 0x1ac25c8209041e 0xe9420f880708b6)))) (q (q (q (w 0xf44345892b016e 0x1a1436381a50bde 0x1bd439385570d02 0x1a2c2f780b70d02) (w 0x1de436684be8b1b 0x15a434585ef016e 0x250456344bf8b1a 0xad4201815f0596)) (q (w 0xf442598209041e 0x57a363c0b7097e 0x153c36389cf0596 0x139c104820f0a56) (w 0x107c03684b304fa 0x25242f7892b016e 0x12fc1e8880706ca 0x1ce42f4427d8d16))) (q (q (w 0x2dc13e86ab0d72 0x107c2c6856b0806 0x15ac4cf84bf07a2 0xe941f0427d8b1a) (w 0xddc20a827d07c3 0x9f625f85ef07a2 0x12fe1de810b14c5 0xf7415a858d8652)) (q (w 0x2dc20a86c790ee 0x1bd6345834f07a2 0x1a2c1a780b70d8d 0x19d42b586628d8f) (w 0x18142b585f68e4f 0x19fc2b586b88e73 0x115c39384bf0e9b 0xd3c1e8880704ae))))) (q (q (q (q (w 0xad4363827d0d16 0x12b42bb40b7816e 0x2dc0c0817b02fe 0x17bc1bb83e0816f) (w 0x175a05bc0b70dea 0x1d3213ec5e90ad6 0x15ac35543d1820e 0xf4419b83e18cfa)) (q (w 0x201c12b873904fa 0x54c09b8455081a 0x12fe05b845b02b2 0x13ac21180911799) (w 0x15de183830d0972 0x23322f7c3370c75 0x54c39c83d10aae 0xf8405b815904fa))) (q (q (w 0xe9c05b43d1881a 0x23c4048838c8c77 0x1dd433e468b89d6 0xc3c1e889488d8f) (w 0x18ec29284150de2 0x160c3a5430f8ef2 0x1154571853f086e 0xc3e31d8779061e)) (q (w 0x150c58b868b0e95 0xc3c23d863b016e 0x13f21e8c63b08aa 0x22c448789b90896) (w 0x8448585748897 0xc544dc8023000a 0x88410a8091071a 0x154424782b500d6)))) (q (q (q (w 0x23a41e883790806 0x18ec22d830f08f6 0x42c2f74023816e 0x218c43b8329056a) (w 0x4dc01184bf0aee 0x18ec05b88e908b6 0x1d2c1e8830f08f6 0xc3c23d83d106f2)) (q (w 0x7d402e837a8047 0x154c4f1406b8aa6 0x886403855c816f 0xc3e011880710d1) (w 0xd4c05b81b900d5 0x2de03683dc80d7 0x1a0c2b488070da9 0x1ac403887687a3))) (q (q (w 0xc3c1c88221016e 0x17b21eec3ab150a 0xf342b48661107a 0xfb418a848b1516) (w 0x200c41d82b5077a 0x2dc1e8849510ee 0x13a418783dd0306 0xeac2018551150a)) (q (w 0xfb418c83d0879b 0x2dc0c183bd122a 0x60440182b510ee 0x8c2a888690afa) (w 0x29fa1eec3ab0806 0x185c32089cf09b2 0x105450a82b50862 0x83c1ee806d081a)))))))) (q (q (q (q (q (q (q (w 0x15441e684e50412 0xf3622684030046 0xeac1e68473100d 0x137c011811887bb) (w 0xeac1e684731006 0xfb61af86c68233 0x21dc08c83d1016e 0x11cc18783dd1006)) (q (w 0x4661d58403079a 0x154c2b48bdd06f5 0xf345a1837a879b 0xc3c110887706a6) (w 0x8c2a98311082a 0x6941da83ab0722 0x2a121e6c5570232 0xf760bd817f044a))) (q (q (w 0x4641ee83cd102d 0x163405b4119876a 0x1b1c110887706a6 0xc342038415061e) (w 0x6ec49242218622 0x8c43485570aa6 0x13ac0fd855d0652 0x93451e430f8232)) (q (w 0xc460ca8afb0a9e 0x16cc2db8adf0b91 0x45609b8114879b 0x1eca1eec8cf0f0d) (w 0x4544344431857e 0x7ec10a83cd0046 0x46422d813709d6 0x694104857d0622)))) (q (q (q (w 0x13ac27381b1061e 0x2452187c1190aae 0xc461898803068e 0x10dc25c810b061d) (w 0x12b411080230622 0xc3e43b83290232 0xc1c20583ed07a1 0x60c43b830f0922)) (q (w 0x88408c8403095a 0x8860118869016e 0x6040bd817f0af9 0xc464038220861f) (w 0xd4c16587a70859 0x1ad436786710f1a 0xf36011869914fe 0xc641af84790d6d))) (q (q (w 0x2bea1e8c5530aa2 0x20f432743ed8e0a 0x176c1de846107da 0x15441e886950d36) (w 0x273a1e8c0230aa6 0xf341e8861706be 0x6c4295854f006e 0x12e427584e7091a)) (q (w 0x60c1888641086e 0x103420f84ad056a 0x100c01180b70442 0x32413e40b78232) (w 0x1de420683e1083e 0x15441de83ef016e 0x1de420683e10806 0x1d3405b8457016e))))) (q (q (q (q (w 0x15ac34e40b7816e 0x116208cc0230cf6 0x9f2110c43b02a6 0x1d2c42783119186) (w 0x88439c86810aae 0x23a4188435f816e 0x155c110873906be 0x44a188c681016e)) (q (w 0xc442db835f820e 0x53c224827c879b 0x116409b83cd0e72 0x16dc03380b70aae) (w 0xd7c39c43cd8622 0xc442db83cd0876 0xd7e08384288623 0x4dc1af83b90609))) (q (q (w 0x23e439c8949020e 0x155c217874b0876 0xc441f08681016e 0x155c182435f8ef2) (w 0x116409b831107c2 0xc1608380b706be 0xc141dc80230565 0x4542db42b3820e)) (q (w 0x1164159873902a6 0x1c9a08ac0b706be 0x4563a681150216 0x53c2e288870e71) (w 0x15ac362855711d2 0x2dc22c8137022a 0x155c5f442b38e9a 0x2dc22c8137060b)))) (q (q (q (w 0x15ac2e282b304fa 0x1a41bd4311822a 0x230c39c435f86a6 0x2dc2ab83110442) (w 0x9f6159827d0e9a 0x11541c888ad0dad 0x4542b5874d016e 0x244c02585928623)) (q (w 0x17c41ac843500a6 0x28042808709021a 0x88404c8093075a 0x115436287790046) (w 0x1f5a029c0b708b2 0x14c51c8311062a 0x8c159827d0d56 0x2dc22a81150ad6))) (q (q (w 0x24e2968a4480a7 0xf844e0813d0055 0x15ac2198779016e 0x10ec39c874d022a) (w 0x22e43fe402b80a6 0x4dc21b85570772 0xac3a588f91292 0x15ac4e087790d8a)) (q (w 0x10a4029843b022a 0x10ec3a6842f1382 0xae02981150ad6 0xf0a029c74115a1) (w 0x45628080998662 0x9f64528475102d 0x14c194813701bd 0xace01580b7061e)))))) (q (q (q (q (q (w 0xc3e2e485690b6d 0x13aa159c2b310ed 0x85422a83118a86 0x19c0d2830f076a) (w 0x2dc2ab82b300de 0x19c2e142b38056 0x912187c455076a 0xca6571874b093e)) (q (w 0x14cc2e084e500d5 0x16f440b85010152 0x293c0d280670b7e 0x11541878391076a) (w 0x2dc2ab806d0652 0x13ba035c2b30056 0x60c440430f90ae 0x20a42808a108653))) (q (q (w 0xacc05b802b02f6 0x23e40d6830e8663 0xca42508a470a72 0x14e4152858e86b3) (w 0x208c250806b0aae 0xac159833106b2 0x14a152c023016e 0x2dc0bd82a5026e)) (q (w 0x2bd434042a58056 0x2dc22c80530876 0x20fa198c1370056 0x10fc35389c908c2) (w 0x14e4074829704e6 0x86c104815f034a 0xc3c3b1842f0876 0x127c1d887411422)))) (q (q (q (w 0x2dc01185570612 0x5fc159806d0662 0xdea187c3530056 0x154c1acc4550722) (w 0x1d2c1a9806b016e 0x180a187c17f061e 0xf3621d83c392f2 0xc3c198806b0aae)) (q (w 0x140451283c287a3 0xc3c1e88a110612 0x2dc2ab817f0976 0xac159833100d6) (w 0xf0e124876e861f 0x2844280854f1592 0x137c5098ac887a3 0xf8457183d087c3))) (q (q (w 0x17d21e6c3cd08aa 0x4c41e8c1070216 0xf862398a110876 0xd4c2a9843306b1) (w 0xa94198830f079a 0x2dc01582b300d6 0x1ac19883e10aae 0xd662ab80b70056)) (q (w 0x9f644580a904f9 0xcc413e80df0ce1 0xac159835900d6 0xcc406f43e1816e) (w 0xec444b43ed80d6 0x8fc13e8455056a 0xc3c1e6835907c2 0x155c01182a50662))))) (q (q (q (q (w 0x2dc159806b0056 0x153c1d88114847f 0x10ec5918455047e 0xfb409881070bea) (w 0x8c2ab835904fa 0xcc4152806b016e 0x1c5a035c02b0566 0x45628184550786)) (q (w 0x1acc15985030e06 0x8fe05b802b00d6 0x14c3a584510f7d 0x8fc4e784bb0d66) (w 0x2dc01582b3054a 0x212c335430f80d6 0xec428085bd144a 0xc3c22a8a11076a))) (q (q (w 0x1acc11f89cf0976 0xacc152833100d6 0xae05b85570056 0x1a64327801b046d) (w 0x28940e082730512 0x139430b876f0cce 0x14c2ab83eb0942 0x11541da83b1022a)) (q (w 0x1a5c50880a90a02 0x8c434806d016e 0xb8a035c02b0232 0x19244f341c183fa) (w 0x14ec13981c1034a 0x12d425d84df0c2e 0x1a6c15c846100d6 0x2a42dc87170d32)))) (q (q (q (w 0x284408a83b50a02 0x19ec2ab855308aa 0x14c09b886900da 0xac08c80230d2e) (w 0x215c3df406b816e 0x1ac3a5849f08a2 0x21a434b80b700a6 0x8e01581190046)) (q (w 0xca430b84bb04f9 0x187a015c88b0a06 0x2c00384b91222 0x1d8c45281db001a) (w 0x11d4281802b0fa2 0xae44580a90652 0x14ca035c9f50ac9 0x1aa036c4e70a7a))) (q (q (w 0xf044c8851313a2 0x34005800714fe 0x12b401184bb09c2 0x1592035c06d0942) (w 0xf044c8851305ae 0x2c003871514fe 0x12842568023001a 0x2b542b240a980da)) (q (w 0x277c0d28ad30046 0x2a42758209016f 0xb14189411580d6 0x19409841198a02) (w 0xa5c42382e88383 0x46429b8a2504e6 0x86c0fd8023022a 0x5cc27589df03a6))))))) (q (q (q (q (q (q (w 0x1b424f806b0152 0x144c2b24115895a 0x2b4c08a86830d12 0x82401189df034a) (w 0x45603584eb0152 0x2914371892f0a3d 0x159208cc4eb10b6 0x46405b421b8046)) (q (w 0xdc104806d022a 0x2de03584eb0152 0x4560d28ad30ac9 0x13ac10480230dee) (w 0x2a405b863d16ce 0x147c43a411980d6 0x13ac31e8209006e 0x2dc00281190472))) (q (q (w 0x1ae036806b0152 0xe5a054c5430fd9 0x8c3f4821b05d2 0x7ec21e8ad50e26) (w 0x2cd405484eb0a9e 0x14dc124828b04e6 0x1b424f806b0a06 0xdac335406b895a)) (q (w 0xac035406d8cee 0x1f74511866a80d7 0x1ae1d2806a8153 0x69205bc47515f1) (w 0x22f434f41198dee 0x8c34c86670ada 0x22aa015c02b00d6 0x2b0433d42378282)))) (q (q (q (w 0x8fe09e85f88473 0x86a144c15505f1 0x1aa41bd42a593be 0x62c021807e8567) (w 0x1ef2162c5850f46 0x4dc09542e382aa 0x159c013803c8257 0x2bbc35788f50d56)) (q (w 0x4dc352841f082e 0x10ec22c430f8222 0x50c33e830f0663 0xc3e09585bb026e) (w 0x16ec187813b0bf5 0x4fc2ee430f8256 0x4ae09585bb061e 0xc3e220843d17c5))) (q (q (w 0x14e21acc2490c7d 0x25c21b5c5331232 0x213a1e0c18d17ae 0x23a43a583c3883a) (w 0xf862618564879b 0x121203dc19700f5 0x65e0fb84ed0702 0x27b21f6c4e10905)) (q (w 0xfbe3a58433092e 0xc3a21ac4cd0ac9 0x95418e430f829e 0xc7649e838c84ab) (w 0xe8a21fc4cf0ac9 0xa643b543a389a6 0x11d6478874a88af 0x265a23cc3630709))))) (q (q (q (q (w 0x7960f281e71742 0x11ee19c897705f5 0x24aa248c2e10435 0xe2c1c6833d867a) (w 0x1f840d48acc892f 0x7d40fb82fb102a 0x1714322821115e6 0x8c362806700de)) (q (w 0xcf422e44a180ba 0x1a741c5838d08b6 0xcf602e86c50942 0xc7c35589c1066d) (w 0x56c2f48155026e 0x1286362874b0046 0x1b744ab84610f81 0x200c36883570dae))) (q (q (w 0x270419b86ab064e 0xe3418a84a108aa 0x19c322869d0716 0x56c2e285e900ca) (w 0xcf409b815d02aa 0x154c2a883910d8a 0x116a19bc05d0046 0x1b144d0433d8876)) (q (w 0x155c5ef84488943 0x12d61c8833d066e 0x3342e28ba308f5 0x259c09881350276) (w 0x181425a85e91382 0xcdc0118557067a 0x128422e433d8722 0x207c011447b88b6)))) (q (q (q (w 0x11ec19e86aa8943 0x21c5b4433d8722 0xbb4143828d0fb2 0x11ee18a8b44810f) (w 0x4c225ac2b9159d 0x27042ab8337026e 0xcde011833d02aa 0x23400a80f1005d)) (q (w 0xd34244838d0352 0x126c190845d0a72 0x269c3c440158836 0x2360a08132805f) (w 0x3c606a80d70b25 0x290c5b480fd145d 0x62c16c80c104c6 0x1a7207ec6750216))) (q (q (w 0x10041c686ab060a 0x292c2e283c7131e 0x5740f685e91492 0x29cc4358247026e) (w 0x2da411a82c3145e 0x62c0c2826b1486 0x1b5c23086b901fa 0x1b4438c86dd1786)) (q (w 0x73e0e7854e8353 0x11845e1871908f9 0x98e36b86d10dba 0xffc40189a1010d) (w 0x98c18a88b50d8a 0x2da43ac813702aa 0x6140d48287051e 0x21e35c80fd0316)))))) (q (q (q (q (q (w 0x9ac521824716d1 0x3f40438291151e 0x2da2043c6b90316 0xa445478a430a06) (w 0x21e0c58087004e 0x198a07ec497162d 0x10aa0d4c67904f6 0x944644263820e)) (q (w 0x42c33a43058cbe 0x12ec3ce433d8d72 0x145c418434d82ee 0x10062898000878f) (w 0x20c220dc70b0d59 0x245c5a9447d899e 0x9e413d85eb0dc2 0x106a25fc6c904e6))) (q (q (w 0x106e36480c1019a 0xfca25fc4bf05d1 0x424844d9819a 0x1496082812e8a3f) (w 0x1b6229dc8450c0d 0x19dc16c800107c2 0x5740aa8b928a7b 0x15a613c87da8abb)) (q (w 0x15d61468287139d 0x36a19ac6e70669 0x4ca2bbc40d161a 0x2d9c2b2457d85be) (w 0x161620085648b07 0x22c6c2090c4d 0x164e2b2858f8a2a 0x10f445f81530c71)))) (q (q (q (w 0xd9e1b38a528b77 0x1c222eec9b10e85 0x1ada2f7c7510392 0xe32027c6bb009e) (w 0x163c1f845f188a6 0x13d41de804e8c3f 0x24d403a8536809f 0x18e620a8b5c8c4f)) (q (w 0x290a2bbc5770a6d 0x2ee42b2463b8522 0xa444cc8b408c7f 0x2b8c59346418a42) (w 0x19264e388988c8b 0x1a2e14b841f0a71 0x279400189a712ad 0x84417d46a7832a))) (q (q (w 0xb7409a46a982ba 0x1b8e40385388d8f 0x1bc60758ab30be1 0x277c2ab8a27004d) (w 0x2ae40e487c48deb 0x261405989cb038e 0xb64333866f0dea 0x155c01382910f06)) (q (w 0xfdc4dc46f593be 0xa442818a8e8def 0x2bc3c18557004e 0x290c4e6470393be) (w 0x1bd40c587030e0b 0x1e0c16c80270522 0xb64325855713be 0x62c38246f585ba))))) (q (q (q (q (w 0x2a4c137826b048e 0x275c3c180270522 0x155c4ef80af0dea 0x290c5d546f585b2) (w 0x9ac549818b048e 0x9c148852104de 0x18ee31d80268e07 0x1bd409b80bd0ccd)) (q (w 0x94453b891d0422 0xa440c58a8f0c2e 0x18ec38180c1004e 0x1c1631884a68c77) (w 0x91c4128535068e 0x1eac10589cb038e 0x9c51380b30522 0x1c245d482f48e13))) (q (q (w 0x1c0c01382910c76 0x27440c5895a8c77 0x2ea42a08a8e8e13 0x1c4e013829105ea) (w 0x1bc62f880210de1 0x129c245882714d9 0x71c48f80eb068e 0x2ea452280b3123a)) (q (w 0x60c0138291144e 0x7b42818aa68e4f 0xa443d58727151e 0x18ec389820b004e) (w 0xd841c6463b8e06 0x11fc2f84361871e 0x9c14888af0a6a 0x187c57287988e07)))) (q (q (q (w 0x17c45e683150f5e 0x3040d2840307b6 0x11fc1b087728be3 0x1c0c2f880510936) (w 0x29f40e88217123a 0x1eac0fd8875034e 0x7c0c280270522 0x211433a405184ca)) (q (w 0x29022f8c1370c0a 0x64453e80270522 0xa4402887ab003e 0x15045044713804e) (w 0x14417a87130a83 0x1c8a028c0270522 0x9c1488bd10e06 0x3f42b9470382f2))) (q (q (w 0x67c381815d074e 0xa443d5805102f2 0x2f2a028c01f004e 0x3f613282910a82) (w 0x9fc3a28a191145 0x1143be8ab90aee 0xa443d5807d0012 0x247207ec0fd003e)) (q (w 0x116a132c9070122 0x205404a83851256 0x22bc1a3847f02ba 0x5e40cf825106b2) (w 0x99400f82910f56 0x256013805101fa 0x28cc17d81d114f9 0x99404a815d033f))))))))) (q (q (q (q (q (q (q (q (w 0x1eac00f805101fa 0x2912028c0270522 0x2ea448e40958522 0x9c0ae80fd8522) (w 0x241c5c18a4484cb 0x14413280270522 0x14401382911752 0x78451681e480a3)) (q (w 0x9964d285b483cb 0x7445d5435983ca 0x172c5d685fa870b 0x2e3415747038b5a) (w 0x2472157c1e51742 0x792389c1550592 0xabc15c890703f6 0x9ac1178185034a))) (q (q (w 0xa44028826f0f5e 0x2eaa117c0270e26 0x5745198339145e 0xbec0d38722855f) (w 0x8bc4cb82648e4f 0x69429087af055e 0xa44137818504d6 0x992028c051004e)) (q (w 0x8be33a89970992 0xbec51982430709 0x90e1488521123a 0x5542fc89bb077d) (w 0x144333813704cb 0xe1637a863b034a 0xe1448e87271751 0xe16013863b0522)))) (q (q (q (w 0x22bc20685930d25 0x28cc0e8861704a2 0xe140ae891d05f6 0x18ec0d280511676) (w 0x14637a80270522 0x67e517819f1239 0x94614887ab02ba 0x67e14887ab033d)) (q (w 0x289c135801f04a1 0x159c2cd42518522 0x28bc19c838596d2 0x241a31dc15d1466) (w 0x90a39cc2c7042e 0x14431d825102ba 0x6442a082f48487 0x946146826f034e))) (q (q (w 0x80426d84b10b85 0x201c1ba834f03ca 0x114c13f822f00aa 0x5ec0bb8553081a) (w 0xb242a5854901d6 0x1c9c17a8a091242 0x69c0c881ab034a 0x90c37a81850316)) (q (w 0x29141288051051a 0x291202ac28d02f2 0x1aaa0f2c28d02f2 0x17a455c80d506aa) (w 0x946302867501d6 0xb24128886d04d5 0x1c9c17a89210572 0x63c0d381ab034a))))) (q (q (q (q (w 0x19d436b81e50316 0xa3412186f500aa 0x6943e780dc80ab 0x6943e7812c831f) (w 0x154c2b385c9113a 0x7963db82fa825b 0x9460aa83bf0c09 0x6ec09f806503ca)) (q (w 0x17a444e8903034a 0x4b433a85c510be 0x5ec146805511fa 0x90c02885530dea) (w 0x194128867480ab 0x1b1442f85e9027e 0x2e0416380650f72 0x6942a98b690b8a))) (q (q (w 0x63c2e4412d9732 0xbf2096c12d0ace 0x166a0c7c1550f7a 0x37a0f2ca2f0eb2) (w 0x73c0fa4251827e 0xa1c178859b155a 0x12a0e7c1e516fa 0x59c260837306ca)) (q (w 0x9bc0f4846d09ee 0x73c17a8a4304d6 0x1abc3fb88e50e96 0x1743ee88c30182) (w 0x17b409f860904a2 0x1b345be85c910be 0x43449b85670cf2 0xa12025c12d031e)))) (q (q (q (w 0x1fcc0068aad1342 0x242c355828707fa 0x304064826f00be 0x2114362885f0bd2) (w 0x19d42e280870276 0x29c40c7804b0c0a 0x206a025c12d0306 0x1f6452d844d1342)) (q (w 0xbe43a18747145e 0x1bd402588fc810f 0x12e02a824300a2 0x1bc441381eb0105) (w 0xd1c0758aa1094e 0x29cc3768a93151e 0x2e645178503123e 0xd62041c1830522))) (q (q (w 0x29f4163890703f6 0x291454081850332 0xa445cc81a50f56 0x15412185530dea) (w 0x1c12028c0510096 0x2a4c5478347104a 0x3ae281891f0dda 0x4361488a430c2e)) (q (w 0xa440ca80831489 0x20c5328b408107 0x90c0288a43021a 0x12c14887ab00aa) (w 0x36c1fb824e8097 0x96c1df870280a3 0x269c03e40558266 0x5e45af80588107)))))) (q (q (q (q (q (w 0x4b61ad838a821b 0x26d41c18573049d 0x12a42b9808282cf 0x59c408833f0e96) (w 0x12e4003800b025a 0x151c2d084eb0976 0xa1c1d284ad0306 0xbac0434083851a)) (q (w 0x12b42a3808305e2 0xde43a54083874a 0xe94256874308b6 0xe406b8050810f) (w 0x1f64123842304d6 0x164270854f07b6 0x13aa028c54705de 0x1fb402882f50a8a))) (q (q (w 0xe94256885f0e96 0x146043815d0106 0xe9435180ab0bbd 0x19a451489408157) (w 0x19da096cad70baa 0x114055812d0c56 0x2b9a055c1a500ba 0x19a2096cad70b4a)) (q (w 0xe2c1a7812d00da 0x36c133816b0156 0x1ba2036c3a5034a 0x7ec036800900fa) (w 0xc8c18f84ed10b6 0x10bc458833f0642 0x14418383790fda 0x20c043813702ba)))) (q (q (q (w 0xe940c784ad10be 0x14602586f50a8e 0x69409b815d04c9 0x1b602886670dea) (w 0x1cfc3bf8a2f0c2d 0x146028804b00da 0x2742036c711025d 0x1aa45218a73058a)) (q (w 0x12c0288213150a 0x10c0c188dc8107 0xd34545815d03ee 0xa344e884bb0efe) (w 0x2a1404182870522 0x20e02580510426 0x6540c18a8703ed 0xa344e8834d111a))) (q (q (w 0x84c54282870522 0x2a145218a748157 0x1c22055c2130156 0x2a14055817902ee) (w 0x12c02880830426 0x14623f88928097 0x8c041c6f50ac9 0x4b61d385b68157)) (q (w 0x1aa0b3c7d30db5 0x260a0b5c377121e 0x55c12741cf88e6 0x7960ff8b8082af) (w 0x1f942fb813b0b6d 0x2be05789de83d3 0x6920a5c5170295 0x151c01542438b16))))) (q (q (q (q (w 0x561cf80148057 0xe8a128c63b0045 0xb5c463426585b6 0x9ae16c83be84cf) (w 0xfaa076c4c701d9 0x5643a34285882a 0xb1616a872a851b 0x1ffa16dca850669)) (q (w 0x235443342ef895a 0xc8651d86f4863f 0x2d32191c2df03c5 0xb74097433585be) (w 0xd9616c87a886b3 0xfc21b9c2df1575 0x146443043758a2a 0x55e00181568747))) (q (q (w 0x213216fc2df0e3d 0x15ac47143bf8ace 0xbf60aa82fc87d7 0x7c220ac2d91105) (w 0xb5c00941f185a6 0xb5616a8b4e8027 0xb5e170802305cd 0xb12173c0210ded)) (q (w 0x67c07e42c58992 0x67e1458a6481fb 0x2c921dfc4c9077d 0x194191446d83f6) (w 0x12c60aa84588647 0x171226dc06704d5 0x2122a0c5c90ace 0x1b5a042c21313d6)))) (q (q (q (w 0x1a8a19bc3371202 0xace159837d17ca 0x15162ba871b1399 0x15262ab80550349) (w 0x1f5a134c74904d1 0x13dc227843308ea 0x4dc2a4803904d2 0x154c0ae815502b6)) (q (w 0x7ec2ab81a508e2 0x2d0402c82f509c2 0xf9402c8471172a 0xa1c09b854484d3) (w 0x154c58f848a850f 0xfec02a44758722 0x2423a80750606 0x11441d5854f00ae))) (q (q (w 0x12ec1a6888d08a6 0x69413482f1050e 0x5540ad81370096 0x1640c1855702ba) (w 0x1bf403f405587ca 0x65402181f70d4e 0xddc02a8213010a 0x11c40c1815d0096)) (q (w 0x43453d405580b2 0xb0c16382ed148a 0x15602c847100aa 0x159c02a8337126d) (w 0x155c5a385530096 0x1560138155026e 0x27440fb81950699 0x150410987a314e6))))))) (q (q (q (q (q (q (w 0x19c2d885bf004e 0x57402a805d00de 0x1dfc43e40558096 0x21f202bc0550a82) (w 0x15c57982510fc2 0x12c0378067034a 0x15e2ab805d00aa 0x9a042c0670f09)) (q (w 0x110c564405780ae 0x12c22d842f139a 0x15d440a83b50e7e 0x43602a822305f6) (w 0x4340eb81d908d1 0x88c47582fb051e 0x1dfa086c055076a 0x30409a41d780aa))) (q (q (w 0x9a60fd836483b3 0x6ec36982b905f2 0x273c32889cd1592 0x21f439f8057145e) (w 0x15e025805503ae 0x21f40dd84b50339 0x15c171810d0f0a 0x42c0eb80550e7e)) (q (w 0xb8c4e789cd1592 0x75c02a873f00ae 0x18242b3860480ab 0x4364a68afc80af) (w 0x67633a85670cf1 0x15c08481130a81 0x12c128819d031e 0x9e0138055126e)))) (q (q (q (w 0xa4402aca431501 0x11dc0bb817d004e 0xe5422485aa8227 0x1df409b85570096) (w 0x2a6a0c7c15d004e 0x75e0bc80270522 0x63e025818f088d 0xbec51781d71681)) (q (w 0xa442908999031e 0x44e089818f804e 0x1e92128c18b0349 0x2eec2f280c9026e) (w 0xa3e3208026850f 0xa3c013877d050d 0xb8e4128630850f 0x5745cc8a93151e))) (q (q (w 0x5e428186ed033e 0xa440258377050e 0x75c1474287804e 0xcde17d8303945e) (w 0x44c0138291050e 0x6940fd86248227 0x154c1638a4305ea 0xa44089817d0aae)) (q (w 0xcfc0284113804e 0x14e45cf8a450fae 0x9c1488639081a 0x144135866880a3) (w 0x252028c113026e 0xc0a04ac02714e6 0x144089c2fb0942 0x44a028c0270522))))) (q (q (q (q (w 0x692143c0270522 0xa440258a4300de 0x26ec1284303804e 0x12c1bb815d012a) (w 0x3ac0d2425183ae 0x57412889bb010a 0x9c148804b06ee 0x29cc44e828e810b)) (q (w 0xc0c04240eb8422 0xa4419b40858aae 0x2140894251804e 0x14602880270522) (w 0x692042c0670095 0x171439c806f01d6 0x155c013804b010a 0x21409b826a810b))) (q (q (w 0x46a028c0510cea 0x155c2a981fb040a 0xa440288112810b 0x2a3c5cc4051804e) (w 0x3ae01382910a06 0x24840c7840d0bf5 0xa3c0c881ab0c02 0x12c2d68067004e)) (q (w 0x574028815501d6 0x2dac0d24113850e 0x44c1638a4305ea 0x155c01382910096) (w 0x2141474113830a 0x3ac16482f5034e 0x18140a885c500ce 0x12c0c282870226)))) (q (q (q (w 0x21602880270522 0x9c148817d1489 0x1bb4171819e81d7 0x9bc025837702f2) (w 0x92a089c0270522 0xabc2d68251026e 0x1484025871301d6 0x9bc0608a2700a2)) (q (w 0x1460138291010a 0x15dc0018a8d12ad 0x2afc4c480b30f42 0x9c1488783032a) (w 0x26ec56b822e810b 0xa3c0c2818b0342 0xb1c09b815d012a 0xa4448382fb14e6))) (q (q (w 0x12c1bb80270e26 0x67c02a828e812b 0x254013829103ae 0x5740428b7280ab) (w 0x13540fd805506ee 0x1c8a025c04b0342 0x6140cc804b01fa 0x75c02a80270522)) (q (w 0x3ac15782268097 0xa44290804b144e 0xa3a025c1d7004e 0x12c52181950226) (w 0x154013829103ae 0xb1c5dd828e8097 0x154025890714e6 0xb642c2404b804e)))))) (q (q (q (q (q (w 0x21616c80bc80ab 0x12a04ac15d1209 0x1e32013c0270a8e 0x2bfa025c4f5009e) (w 0x13e56989bb0566 0x2ce06b80d502e5 0x194a05ec29905f5 0x1fa06bc5df018e)) (q (w 0x199a075caa70422 0x15f207ec6950216 0x2c0c3384113818e 0x1fd42ed411b8d6a) (w 0x62e063835882a3 0x1fe002800900fd 0x98412f823b0159 0x63e0d4864a815b))) (q (q (w 0x1974343827b0dbd 0x277c01389d68323 0x67e06080a88333 0x1a5432781510ccd) (w 0x69e0cc87de82a3 0x19ec2db8acb0cc5 0x1f3409141a98cfe 0x6ae107858c8247)) (q (w 0x75e34384c50d05 0x18da016c02d11fd 0xf2117c3d90dce 0xe8a11dc2b5004e) (w 0xecc2dd424b880a 0xed424942518f8e 0x208440042879402 0xa1a147c43b0442)))) (q (q (q (w 0x22fc52b8803074e 0xa46319854e850f 0x1d12157c54309cd 0x228c1e987510e5e) (w 0xa5c58642b3864e 0x2fcc1318bf0856b 0x98e1a7843b085e 0x1745f9897917e1)) (q (w 0xe94043838b026e 0x1c6413185610876 0x4ec2ff42638ada 0xb8e42387470b7e) (w 0x4f405182110d01 0x125c0bf85ff06ce 0xe9c03b8a21162e 0x1082051c43b05c6))) (q (q (w 0x9c39e89d30e3a 0x4e409e85e30d02 0x5ec0bf85ff0d8a 0xc0e131843b0302) (w 0x294053807100b5 0x25945638a010366 0x84435487590586 0x10dc219843b15e6)) (q (w 0x4ac533868880b7 0x8c4ef8a0114ae 0x10cc09e813900b6 0x16e1818263086e) (w 0x19444fc824b0c11 0x8443ac80c90586 0xf343f485cb15e6 0x18045008a570256))))) (q (q (q (q (w 0x10cc21d805b0bf2 0x16e18180a3086e 0x1942051c2c310d5 0x28c3c280a58276) (w 0x211c0f48759106e 0x29202dc43b00b6 0x7a44238227017a 0x20ec016874a814b)) (q (w 0x10ec0bc817b053e 0x1e12016c4370866 0x211c11380a5017a 0x23e452b40a583d2) (w 0x29e0bf874b086e 0x2f62e084470b71 0x6ce09d84470c01 0x2f40d9813b0bf1))) (q (q (w 0xe4422e40bd9376 0x20ec053812b017a 0x69401680a502fe 0xb8c0f4802713b6) (w 0x16c21b843b108e 0xd0c27284a680b7 0x29e43d84c0814b 0x92411685bb059d)) (q (w 0x11c4296854f05d6 0x3ac11640bd8362 0x2c500875114b2 0x11540d88471000e) (w 0x1d2c05e86ed0c72 0x1e24d849508e2 0x2e51a89bb15ad 0x17f42de810d0b11)))) (q (q (q (w 0x90c005c00b0d2a 0x4dc258820513b6 0x2f622a8459013a 0x194c33f85170921) (w 0x2d8a075c1990d76 0x1ecc06f81a900ce 0x197432485b2821b 0x37c03385c68353)) (q (w 0x1f7a086c10b021a 0x6640d4810d14f2 0x193c0a58564821b 0x8c3cb80eb021a) (w 0x83405240eb8332 0x57c075868b052e 0x8a409b817702fa 0x225c2c1410d813a))) (q (q (w 0x66401187970132 0x65404987348297 0xe6418381830296 0x8a40be830d0a12) (w 0x1fc03a89fa8127 0x122c0fc801d065e 0x1f5c2c9803c803b 0xdac052801d14de)) (q (w 0x664086814f0126 0xc1c0c181cb02ee 0x1e5c0be830d0a12 0x27411480230732) (w 0x19ac1908670803b 0x2d9c2b282d90ce6 0x7422c407f8476 0x7440ea84550a9e)))))))) (q (q (q (q (q (q (w 0x7401380bc803b 0x28aa00ec4550732 0x5fc0bb83430ee6 0x156c575810e8127) (w 0x288a05ec02307ba 0x2f40a780fb0182 0x2a2086cb0f026e 0x2f4086814f16aa)) (q (w 0x61410280310552 0x120c48488a30656 0x5dc0be81fb0e0e 0xc2409b818302fe) (w 0xa1458783e307aa 0x1bd42a7801d0126 0x116404e8a3906ee 0x2f60e881d508aa))) (q (q (w 0x1744ac800301cd 0x4dc0a780170fbe 0x1a2200bc3770dea 0x2bac2eb867f01ee) (w 0x1bd409b80170ab6 0x5e01e802306ee 0xfec432838112b1 0x7ec10282a9002e)) (q (w 0xc240e5817702fa 0x24c14283e307aa 0x27451c854f003a 0x7440ea845508b2) (w 0xefc0264017817a 0x13609b85f113e6 0x13406083fd15d5 0x182c258815b07d2)))) (q (q (q (w 0x2f400b82430452 0x24c14283d503f6 0xddc37a854f003a 0x115422c809d1472) (w 0x48a00bc1d103aa 0x13609b815f15d6 0x1340a7819f01f5 0x130c339404d826e)) (q (w 0x59c32d40bd8cea 0xc402640f78d0a 0x228c102807b0552 0x1bd400b87190f5e) (w 0x28e414283e306ee 0x5dc0be830907aa 0x116404e81cb03a6 0x153c22a801d0126))) (q (q (w 0x3aa00bc1d103aa 0x1b8c17882a7029e 0x5f400b85090ea2 0x27409b817f02ee) (w 0x115400e809308b2 0x5e0e881d50a9e 0x5fc18988f900fd 0x20a018c0230722)) (q (w 0x28e414283771772 0x8a439a87190062 0x24c00b80270046 0x2740c1854f003a) (w 0x7440ea845508b2 0x4dc437804e802f 0x6145b9401d8342 0x684574801d0906))))) (q (q (q (q (w 0xec41d283d50f26 0x284427282090432 0x153c0bf81fb002e 0x116404e83910306) (w 0x5e0e881d508aa 0x10cc0bf849b0625 0x299a00ec017086e 0x118c1f440318dea)) (q (w 0x574102824315d6 0xc4011805102b6 0x117409b83e703f6 0x294317801704c6) (w 0x10bc00e874b093e 0xef40bf801702ee 0x10a408486728063 0x10ec1de80310c06))) (q (q (w 0x692018c017085e 0x81432985bd1066 0x7ec0118051042e 0x127c131858f0aca) (w 0x7435a817f0e96 0x1bd2026c0170062 0x1ad4230804d1136 0x98c24680310d6e)) (q (w 0xc62c78017003a 0x19da026c2d90ced 0x10bc1a9842b0212 0x5c21d86070d76) (w 0x13c458869e809f 0xc436c8017086e 0x743a5833f014a 0x760bf801702ee)))) (q (q (q (w 0xcfc00e87d70475 0x5c219817f0e96 0x741228016803b 0xc65a48652803b) (w 0x13e33888d10ce5 0xc94028c2630c7d 0x1ed406983ff0e96 0x1ee0bf80231016)) (q (w 0xbc422e817f0ea9 0x1ee00e801700f6 0x1d2c3b8800b0349 0x81410b843b02fe) (w 0x1ec10c82f7026e 0x142005c1d1002e 0x8c0bf874b11f6 0x2e00b801d0016))) (q (q (w 0x1d2a00bc6810e95 0x19aa028c43b0bfe 0x172a03dc94d07a2 0x32412d85d71182) (w 0x1fa44ef8023025e 0xafc33d407f8476 0x9cc03640938bf2 0x296576864e80db)) (q (w 0x25b2075c1990151 0x50c2d940fb8286 0x50c2de410d8c9a 0x2d6c329410f8cfe) (w 0x52e09e86048247 0x11720b3c80311f5 0x11020d9ca1b1456 0x1f742fa41cb82b6)))))) (q (q (q (q (w 0xe34022816c83a3 0x19ea0e9c63d0e8a 0x118433841d58b46 0x27dc32d420d8ce6) (w 0x8a60dd82648433 0xd2a121c26b0bed 0x50c2e241b7836e 0xc3c07142458d0e)) (q (w 0xc3a071c6810b6e 0x5040a185ab0b7e 0xef437940e381c6 0x92e54581f68493) (w 0xe3a142c0270ed1 0x56458b429f86b6 0xb3e085842c854f 0x8c1bb86f5087d))) (q (q (w 0xbae01382e38d0a 0x1bd417581930349 0xa14013861506ee 0x179c26585e4850b) (w 0x7f4032801285d7 0x1ab413385ea8027 0xc0e1c3826e85e3 0x1cea055c0270155)) (q (w 0xc8625284a9068e 0x2aa08ac2090229 0x72422c40ab86ee 0xcae3e381c98f5a) (w 0x64a197c4031281 0x9cc4b741938006 0xd2e0c18888866f 0xa5c58687a11129)))) (q (q (w 0xcbc3644353800a 0xcbe2f18ae30d66 0xc0a1adc00514d5 0x54c1a7807f04e6) (w 0x16ac1d385dd153e 0x3041ad81a50382 0x42c178812f105a 0xa1401383770dea)) (q (w 0x1fe11d8003000a 0x1ec19a815304a1 0x2d9c05541c1825e 0x1fc35a40ab8696) (w 0xd4c11d832f0696 0xff 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,974962),(3,75264340183679178301120684),(5,972895728891699262),(6,1026919682631073939),(7,657604719695413264),(8,1085489020191244448),(9,2596420806301637351269001584705553),(10,136904701501641),(11,121509458214976),(13,8597218666330316988586),(14,136903694622893),(17,1572993),(18,933921),(19,1581239),(20,6826119560573618430066),(21,136905372663886),(22,995401631863668889),(23,8523413676186657964167),(24,6715020214629455626269),(25,70428083376767420421308561),(27,132505111339181),(28,968375087236817043),(30,14362787926),(33,96768768655499),(37,8486033762441816105010),(38,933951),(39,8486033762441816064058),(40,14832697372),(41,132506453737632),(42,70376126996539),(43,1117024659453255708),(44,16175136961),(45,8855473104801653456929),(47,116010759012502),(49,65289926854581615318982670),(53,9187564034978701901902),(54,55310643913882841787924506),(58,16443400338),(61,1277979),(63,616558824733245039032054276128),(64,972895730905047175),(65,70376663924814),(66,927820692035207190),(67,16174932128),(68,8892375600151548895408),(69,9150116547995714306110),(70,292768062317445134),(71,576525631073411134),(73,7600923335263932358715),(74,132504104665233),(75,70376395489339),(76,8486475167988299972808),(79,14765719633),(80,1035898290959171646),(81,12953493657),(82,62266394973548667600109594),(83,131957301903532),(84,85766067978262),(85,963884131992789102),(86,160632220024415445743237026504871474446342),(87,1974335),(88,83017490235406),(89,968374536809668746),(91,1121531013564604623),(92,5755897611386706419754),(94,16107036730),(95,7121271973751115022450),(107,100065759412247),(110,62125561430033),(111,50031738748942),(113,1085473073849827361),(114,101167352111273),(115,113812742193290),(117,10469244950),(118,508950193299922958),(120,8855405529915917942896),(122,3357663223379833045009),(123,614076294640081480411209138208),(124,75264340183677529101050044),(125,355820108649807889),(126,13825064987),(128,1040455772025577647),(129,85765933981746),(134,864791193677381665),(135,105562780680225),(137,247723820176318478),(138,72846266931287564561072190),(139,66801121396443998319747208),(140,105565331505198),(141,1035883994690215968),(143,8412526041763293757582),(144,6457108099207151222806),(145,12214255643),(146,517946396499173414),(147,4243165518152600313889),(149,14362001441),(150,941366134459334672),(151,34087008157718),(152,34087008157710),(153,34087008124942),(154,34086605471758),(163,4722659249284238778385),(165,1080949679992610849),(166,614076596982460083579682824349),(168,927841588997636128),(171,936862535235518603),(176,941311152100073542),(177,977344347165614135),(178,163355144567727868511113725296057621217314),(179,1040456872678228169),(180,94018043199622),(181,75264524628593120563003584),(182,8523368657784717525126),(183,14794739135668052885538),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,227),(196,15906513073),(197,30238717460505),(199,1116998272918437945),(200,9150666030035837517881),(201,113811735830663),(203,596757225156504630374375481510),(204,63),(205,100617193644201),(206,136355549028410),(207,85772040912928),(208,1425454),(209,1226679837741495613525919272475096149085470754),(210,11677450286),(211,10469244942),(212,8855256889683710959670),(213,8892357563211104788655),(215,106114684625049),(217,1117024664620957856),(219,128102769434758),(223,1035945575932330155),(224,9187505403510412017686),(225,927820695726317583),(227,1121515066753458342),(228,9187505484335255126173),(229,132504641609881),(231,130304208887976),(232,85764054679574),(233,8523368657784785199302),(234,927847086555775009),(235,1080990367291924544),(236,83017288859662),(237,124806650757288),(242,1080899647985541163),(244,105563586428961),(248,3549842618942379305518529517977622),(262,126451555524666),(268,1035927977571672118),(269,105561036013630),(272,14496800913),(276,3948067134974747607087),(277,4280162589091381600311),(279,8892375604000712237256),(281,47832514355250),(283,576496490122706969),(284,9150512907648506642489),(285,1753174),(286,576525631073271855),(287,927827290380312609),(289,7084252321034669391886),(290,1080969473349779489),(292,517964540790104123),(293,614091105974070521880817033358),(295,7674777888649368436870),(296,1121521662279524497),(298,490026549179689826174310537080593212399656),(299,136905372786893),(300,125358822842528),(301,117657945194519),(305,15436849263),(306,463901001410535466),(307,47833118097433),(308,6530629330687979020302),(309,32437740740622),(310,4888632711090444262899068058214543),(312,9187564043223428407462),(318,1121528814205984984),(319,117657945956491),(320,70376395489342),(322,7896138809285666750528),(323,1026938923279163537),(324,106115489988765),(326,125358218354833),(327,9039931528993645502609),(328,75264524664624667032158396),(335,932357286340444298),(338,12885868654),(339,118761148588177),(342,576525628791570479),(343,132506722214096),(344,517946946456313898),(345,69823878793456725729599627),(346,136905573720217),(347,32438948806682),(354,508942495175229478),(359,50033282596923),(360,4722659249834732945440),(362,3712052378169726105789533627088910),(363,292768064666468384),(365,132505983983792),(367,702640710599696416),(369,932350683901329455),(371,126458401448087),(373,126454038650904),(375,9150670557827942711496),(376,963853890791940122),(377,869295894964731965),(382,136352395329693),(386,100063209250830),(391,132506453254297),(392,132505983910064),(397,338961783775439308899401138612782337630360),(398,7674777888649905578151),(399,8486466158589753491595),(400,9150634525730845032608),(401,495422350444281873),(404,136904701575337),(405,1121521665433665693),(407,136904566833239),(408,14496825501),(409,69521130766659259036942470),(410,79167991578646),(411,6825804249768716009504),(412,106114483224721),(414,16107044891),(420,1040440377453437071),(422,1117025214175510701),(424,2028466290842674116885172300431366),(425,136901479833735),(426,47832715468825),(428,30238717460502),(429,100617059221639),(430,581012736281559062),(431,33249408052505628006277137),(432,113813212414094),(437,75264192533143952200892568),(438,923341288442667156),(439,1085495068377850032),(440,1121521665501044893),(441,25840670916625),(442,517962341498273814),(444,14564319433),(445,495439944778072078),(446,495439944778039310),(447,495439394686681102),(450,9150666023438097121409),(457,6494019569317285339151),(459,126456723005504),(462,1026937277300465809),(471,75264487735108272215695567),(477,114363102224523),(480,1040455770481967273),(481,13490135185),(483,576523981604479031),(486,15302074513),(487,112434528974226188065472562),(494,1116998272919207993),(496,576525631073640510),(501,69822218100018308717183008),(502,8892398123648451748006),(503,1085494519091929264),(504,531473140380385302),(505,531472590289027094),(512,974951),(520,136903627759817),(522,4685689757393953524971057843757088),(525,8523328085249654972439),(528,545000433682071614),(531,4243233072696968011855),(536,4243043903368260198426),(538,576525630670757950),(542,125359158263965),(544,132504641339545),(546,702640711069343769),(548,391847254589382670),(549,75264118800224598531629260),(555,8892199941622327533721),(559,8523422704278848528588),(561,50031738748950),(562,544971292731129894),(563,47832447057946),(565,1044962122311327951),(566,96218407903247),(572,995409880751382726),(573,7342299596125391937550),(574,576525630670594095),(583,8892366596801189044431),(584,64878568546366),(585,1080982672120594589),(587,8412710712440176369806),(593,616566683599825468032627966121),(595,1080992019110232232),(597,1117024664621220008),(598,16175112400),(599,5313175762413703004207),(600,120960776151197),(601,9187564033879257505968),(602,103907808591898),(603,69823878608786598065922194),(606,9187564032779745624237),(607,40047679114757260067908356668534423584),(620,531472590289027127),(621,355816808303009809),(633,132505916383377),(635,129757137494162),(637,8412683686441143943313),(638,8486479672687237652682),(639,545000429789265945),(642,391847254119555086),(644,136355885252788),(647,9150548929847785488503),(653,126458199982199),(655,62679545290814),(657,896275155826376783),(658,279255614637711382),(659,4722911482202070376473),(669,702624217992265750),(670,8590868593),(672,1117024658647949328),(675,16712081601),(678,118761216106634),(682,127008761110697),(685,614073271218727776875710906400),(686,106113677541423),(687,833229156942012438),(689,1121522214183026840),(690,70376663924798),(692,531460493849018393),(694,15436726383),(695,8486466158039661658246),(696,8892357580805170086086),(697,120960172171409),(700,15089887040847405711394),(701,83019235287072),(702,25840670916622),(703,531455546046693398),(704,127008761258150),(707,1035908187906162790),(708,355818457570426897),(712,80273610948722),(714,702641815480746012),(716,1040450275608019079),(719,4058747614811778531342),(720,132506722099376),(723,64685206127272410331078795),(724,48384350666807),(727,517964540790104090),(743,684627416971264024),(750,136904500175008),(759,9187559539077065351375),(775,819754099772031030),(777,1080927140004159539),(778,864771402066083904),(780,963869287847886934),(782,80273610948698),(783,48384350666774),(785,864770297587572761),(787,136903359135890),(788,914293952382427162),(792,15503769766),(796,16711852216),(801,38992100843584694522404889),(802,1121515068699443345),(808,810742502202245148),(839,120960708771993),(852,106115221545105),(867,30238314774542),(882,131956832059503),(883,125359158403281),(885,752164363649351735),(886,136903694680245),(887,4058562945784431853585),(890,639039),(892,15435874331),(893,35736275566606),(894,14429577351),(895,1035907085977903119),(896,6826115050925536198790),(901,8523422700980246069390),(902,8412692695292820635790),(903,4464621008333423632416),(906,864790096045736000),(907,75264635367607107359219900),(908,16108011631),(912,47832514355238),(913,72542670448848202592682128),(914,113812742217870),(916,1080980472493310064),(918,118211527385238),(920,279253415614423054),(921,132506990739663),(922,1044962122311065775),(923,559606930624056423382736355374),(925,132505648357536),(930,1040449725382910154),(931,125358218412185),(933,15302631624),(935,1040432681274704047),(936,125358554357967),(939,869290946961080477),(940,106114617548960),(941,1040432131183337622),(942,1121530462063755417),(943,824241204979908742),(944,16711983319),(945,1121528813870252205),(947,136352327721024),(948,117660630048832),(950,132506453778641),(951,136905372663992),(955,132505983918158),(957,132505111470256),(959,132504104575136),(960,783676368243613728),(962,810742502202146832),(964,1040432130981970062),(965,1121528813669023904),(967,1035913683047817277),(968,85769557909565),(970,125359158337681),(971,16107815023),(972,495422350444249102),(975,16107036775),(981,16711983288),(982,9187505490932324892829),(983,16107552879),(984,1116994424628682904),(985,517946946456313882),(989,1085481871218172070),(993,1116998267818156087),(995,1121521665500774557),(997,596758433233301061579059953696),(1000,1085492868750647503),(1002,96216797241383),(1003,118761685942470),(1004,136355885293748),(1006,85765866651670),(1007,85766067978254),(1009,96218677321870),(1010,85771571175457),(1012,105563586494497),(1013,1085497268072218825),(1014,132505916866767),(1015,85772108046369),(1016,113259899117592),(1018,409860005374984217),(1020,1062970470956474549),(1025,125358889951436),(1026,113262583472192),(1027,136904500256972),(1028,13825335386),(1030,68916926151810173283926151),(1031,118761685901513),(1032,132505044336838),(1034,106115020226720),(1035,132506453704913),(1036,14497194144),(1037,9150548945243297022104),(1038,1035941176878686272),(1041,1121528812863414441),(1042,119310837670039),(1043,1040455773166624934),(1045,118760746262673),(1046,391847254589390873),(1047,120960037953681),(1048,70376663924795),(1051,869290946692645017),(1053,125358889861273),(1056,409860003361636369),(1057,1121528813870096557),(1058,32437740740630),(1059,85772108693537),(1064,355818457570394129),(1066,1085494518957547718),(1068,1085494518957400233),(1070,927847086018904097),(1071,125358218682521),(1077,106115490029721),(1081,136903963369680),(1084,1117024664621359281),(1087,127008962429102),(1090,1121523315976364201),(1092,1040455772629557383),(1093,1121530463808970968),(1096,30238516133913),(1104,1049444828667314345),(1105,1040450275608510671),(1107,414381199000559645),(1108,116009685147786),(1110,481935193277063238),(1112,114363102494918),(1113,819750800968704143),(1117,113261912383542),(1118,576523981604839483),(1119,13758603409),(1120,4722659249284775673885),(1124,47832447057934),(1125,136354878759031),(1135,508942495779250208),(1138,8412683685340961161351),(1140,125359090770065),(1141,1085473625686147217),(1143,1121523315976626377),(1144,132506990485703),(1145,132506990485680),(1146,1085492869287542944),(1147,1085492869287567520),(1148,14430118089),(1149,127008090284233),(1151,534854176828936409132123234440),(1152,4058765631409378418702),(1153,136355549028458),(1156,8560329705972183711912),(1157,100616455241874),(1158,9187564041576710930589),(1159,1121521666105204940),(1160,1121523315976560841),(1163,1121521666105114777),(1165,9187518998982964994201),(1167,136904768413877),(1169,1121523315305275561),(1173,1026942225639629000),(1174,8855486620551492485288),(1176,409875398806396960),(1177,1026942225236975816),(1179,136355549028442),(1180,9150666051479267893455),(1181,1121523315305160857),(1182,100067437764751),(1183,517963990832963606),(1184,517963990832963609),(1185,1026939476256555165),(1186,131953610055734),(1187,1067467474789294278),(1188,136904500183200),(1189,119309226336310),(1190,10469466139),(1191,819705163584634902),(1192,1085463729074946190),(1193,932356186829086859),(1194,119311374639250),(1195,96218408665226),(1198,130303940485286),(1199,1085463728604979342),(1201,120960171901073),(1204,106115020071065),(1205,1026934525031293073),(1207,4169256928722756698144),(1214,1117024664419311718),(1216,9150670557827942441133),(1220,1040432681274695830),(1221,6161892629038070423602),(1222,788210208669253766),(1224,98967590600818),(1225,386283236751202113364898873368),(1226,69823804979453883109982342),(1227,1080943079298834479),(1229,125908511481958),(1230,35667554925223303713710118),(1232,125359158403287),(1233,75264635255000071962632344),(1236,972895729025728659),(1237,1121528813870399654),(1238,8412710711890353062045),(1239,1026939476525047968),(1242,14832722058),(1243,576949579437753854169768378502),(1244,1035947225669755014),(1245,113259361722383),(1246,508965585724760081),(1247,596758433233301061579059945504),(1249,927847080649941007),(1254,98967590600762),(1255,98967590600794),(1256,8412526042313250930856),(1257,819754099772031039),(1258,12214329398),(1259,1491007),(1261,12215238719),(1262,12885426239),(1263,1572927),(1264,864749957629435968),(1266,8523413693231168536710),(1268,121510397894802),(1269,1117025214175502509),(1271,64986515114354248252702858),(1272,9187505475537685807239),(1276,1121502421899878560),(1278,1040455770549117063),(1279,13825359983),(1280,125358554357905),(1281,1040456873080971421),(1283,4722884455656503885871),(1285,1040428282691289257),(1286,12416573609),(1287,1121528814205984944),(1288,1085492869287575764),(1291,62264992867876677941059626),(1293,1117024664621359272),(1294,131957033476281),(1295,1121523315976298665),(1296,113813010899089),(1297,702611573809872918),(1298,1099008064873668765),(1307,136902151209113),(1308,1080981022584717456),(1311,8597218685024632193230),(1313,106115221545133),(1314,101167352152230),(1318,517946396499173398),(1320,69517477788854081183932474),(1322,8412706208841018761376),(1323,1026938926500774048),(1325,1098999267975372960),(1326,927841582420713487),(1328,517963990832963654),(1331,576523981604708414),(1335,128106460790951),(1336,74962256293718160435437736),(1340,79170139275279),(1341,1026919682631073959),(1343,1035926881885814886),(1346,16175112368),(1354,62871780211568413543907354),(1355,9150666051479267508390),(1359,517963990765748250),(1360,828762948898177171),(1361,127558852468911),(1364,78619443724310),(1365,355818458577109018),(1366,1117027412192166038),(1367,1121502422705234089),(1368,4243161012903638130713),(1371,136903225057464),(1375,1040432681274720431),(1377,10201063448),(1378,125904550895649),(1379,810742502202212376),(1383,32989308600346),(1384,125358822719648),(1385,15435948079),(1386,15436529783),(1388,75264524642109965081100456),(1389,481917598943272974),(1390,117657945169943),(1391,544971292731113504),(1392,100059182391339),(1393,16711983320),(1396,13825335343),(1397,117659959230487),(1400,1035911484024561697),(1403,125354862911633),(1407,927820693310398496),(1408,78621188775968),(1409,409871000759820320),(1410,932341891634380939),(1411,8523413693231168536719),(1412,70126220951324129169359015),(1415,16644489335),(1416,132506990280849),(1417,131948845293658),(1419,118761148645521),(1420,1026939473034977425),(1421,136353267253359),(1422,32439284244505),(1424,79171951124512),(1428,1026940026079535257),(1429,8523220016998996467744),(1430,1026941675816779983),(1432,355818457100632081),(1436,896279553872953431),(1437,131955220668463),(1438,9150404794861318774800),(1439,828762946549137542),(1445,50031470288921),(1448,1116992773615968284),(1449,1121528813870317752),(1450,117659958722583),(1456,136353267245134),(1458,74960116241692341310070841),(1459,15436791927),(1462,1026919682966642856),(1464,126456051982451),(1466,2393609092689340831525873215946779),(1467,508965587872505873),(1468,113252852039702),(1469,136351656632410),(1474,113253590360079),(1475,126451824091242),(1476,702595630622834702),(1479,1085497266461581488),(1482,132504104665261),(1485,8854941601973519376416),(1486,105557411495950),(1487,136903694672053),(1490,83572548124705),(1491,409875398806208537),(1495,8892357585203887341721),(1498,8892371093253386789040),(1500,16644882551),(1503,1117024656970113136),(1504,1080990362393010288),(1506,126457662595150),(1508,1040450275608486038),(1510,69823878775441777262977166),(1511,8855504605810728960144),(1513,15435972719),(1516,65289853522526062416937096),(1520,1026935077941280921),(1525,54408008319257395654377501),(1526,1049435481946030249),(1527,15435948090),(1529,15435948122),(1530,1080949682677350433),(1531,1116971880478416921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69403f84d30155 0x1fe1bb86f50326 0xcbc03f825b0381 0x64c0d283530476) (w 0x1fa203fc3770dea 0xcbc03f81370656 0x1fe1a980270476 0x1fe03f840d0101)) (q (w 0x13ec055cac50d01 0x103c0f4813708ba 0x9c3f480d30fd2 0x1fa405583cc8383) (w 0x4f42ca40ab83d2 0xf343f2425b8c2a 0x2622181c7ef0bfe 0x6d454b432b81a6))) (q (q (w 0x2ca422c432f8906 0x17fc12c434b88b6 0x268447b805684b3 0x9662ff8259081a) (w 0x181c1a9c3bd06b9 0x23d420b85cb0196 0x17ec01385f30bfe 0x72c02880230806)) (q (w 0x172a065c02302b6 0xf9c06586071562 0x8c20180270be6 0x1ec1ac40cb8bfa) (w 0x4dc1aec5cb018e 0x32c2fd8259081e 0x32e01180270be6 0x26aa12cc39110e5)))) (q (q (q (w 0x120a0edca7b03b6 0x145c00043659612 0x209c272831c86cf 0x239218ec32708d6) (w 0x209c4ca88b3003e 0xe1e1b08312803f 0xe1a1cac40d08b9 0x242a1c3c3271336)) (q (w 0x18c44f280050042 0x1d5c4e640058306 0x734421801a8747 0xa1e0a98286839b) (w 0x10d2144c2c90511 0x1f621d8c0230002 0x296c17b824d0a5e 0x12c416481550512))) (q (q (w 0xa02144c43b0762 0x31c1b94281809a 0x116441788068763 0x159c2ee86e0877f) (w 0x19439843d18d92 0xf962ae808687c7 0x1a7c35d80251605 0xf96323867707ca)) (q (w 0x6ec15c82c90171 0x191c33b86bb0db2 0x5740fd84ae8173 0x171a1f4c2f705ea) (w 0x9a220bc15d137a 0xbe419c869f0386 0xa6c4c8841707a2 0x1b6405c83e90542))))) (q (q (q (q (w 0xf9436e85670dc2 0x37a05cc6770c8e 0x171c35d8065004a 0xab20e1c6470cee) (w 0x125a134c001009a 0x2c5c2b980251602 0x574134869f074e 0x19dc32386c90386)) (q (w 0xa0205cc0b90d76 0x4422d41c38046 0x1b6426781c28023 0x65a05cc0b90c8e) (w 0x65e24c818d041e 0x1b740cb82091321 0x60c36c89ff0986 0x17413541978172))) (q (q (w 0xbb405f80b884d3 0xa0602e8130817f 0xa02156c15b0695 0x125c22e4281809a) (w 0x13420d812e85db 0x62c2f542818502 0x27fc1408bd28317 0xbc2140c0270cbe)) (q (w 0x27fc5e983a5176a 0xbc63c886c9061e 0xa0617882810d11 0x1f4421e85070a9d) (w 0x12fc32f42f18742 0x138c17889fe8673 0x83c10489910d92 0x26fc32f42f18172)))) (q (q (q (w 0x140c1238abf0dc2 0x1342a78bd3049a 0x1fac5e942478172 0x1a243648247087a) (w 0x83c10489910426 0x1cd419c42478172 0x138425c818317a6 0x1a243c882f1048e)) (q (w 0xae414081fb0426 0x25c05c804d159e 0x91e0bb8bec812f 0x264416184570315) (w 0x62e013865f0172 0x290c3ac815b0f61 0x84c02c82470316 0x25c01180270a8e))) (q (q (w 0x8c29e40978172 0xa0604b86dd0317 0x197c178c7f50d75 0x264405185eb004e) (w 0xa0405c820b040a 0xa614980288503 0x1840fb81850159 0x1a44099805d006a)) (q (w 0xd6000804d0172 0x17ac32f80291311 0x2e406080c9019a 0x186120875a8053) (w 0x2b61c7804901cd 0xe32149c05d0609 0xc1627681f714de 0xa0c32f832b0bd5)))))) (q (q (q (q (q (w 0xa0e13980b904f6 0xa0c370840d16a5 0x8c34482e904e6 0x9405c804d0426) (w 0x5b2141c1fb0d5a 0x11641db82b3101a 0x1a159c80314ae 0x10341c6801d0312)) (q (w 0xc9c23589390692 0x1c25541898306 0x1e00588fb014e 0x1e003840d10f1) (w 0x9420787f50bd5 0x2745bb85c6814f 0x1d2c053845908aa 0x1cd4240865f064a))) (q (q (w 0xa040dc83c1000e 0x1a7c14486070212 0x1b6433b86bb0312 0x1b2414186dd0306) (w 0x1ab405c8025009a 0x27e04f88ac814f 0x1d2c04f840d0115 0x120434f8315064a)) (q (w 0x13400086c908d6 0x130c35686bb0306 0x286a045c6d90dba 0x1c0431c4189881a) (w 0xffc1fd87d7016a 0x1a7c04f83150202 0x1aec0c189fd0db2 0x23ec3a584590956)))) (q (q (q (w 0x29c12381890d92 0x27e356808b0172 0x5b4582804912a5 0x91c0c4809f064e) (w 0x60c4fe86ad0116 0x181a045c0a70172 0x12dc04b82cb0212 0x9405c86c90372)) (q (w 0x25c1c980de812f 0x137c05a80750a9e 0x120424583ff07f6 0x19dc0c18025009a) (w 0x1ab435d87ed0d3e 0xfbc22a83b50b8e 0x148c04586c9014e 0x1fb422a869f0722))) (q (q (w 0x29c1f786bb0db2 0x1dea03ac08b0d92 0x23dc03a880308a6 0x1ab4364808b07de) (w 0x6143904075814e 0x1b7418786068117 0x94364853d108a 0xb840c540978bd6)) (q (w 0x3340128462813f 0x12053c6bb00ea 0x122c0fb87bb0702 0x1b74053865f032a) (w 0x1d41f380b9013e 0x2fa002c6770306 0x27e17d82f50586 0x63404f82730e41))))) (q (q (q (q (w 0x197c03a80b9030a 0x27e0028689004e 0x9c04f829303ed 0x2e4002868900ea) (w 0xb042928606800b 0x14ea04fc025009a 0x33404f82f702aa 0x9c32f8075004a)) (q (w 0x1410582051322 0x29e33b82730172 0x334012810506b1 0x181c013865f00ea) (w 0x121205fc67702aa 0x101430f83150116 0x17ac14d86e10366 0x19dc04f886b05ee))) (q (q (w 0x60c03a80cd017e 0x8144c880270cbe 0x1405c82130416 0x29e0e1809f814e) (w 0x7ec33b8237012d 0xa404f86890046 0x14053819702fa 0x9cc3e5402980ea)) (q (w 0x1b842d385911542 0x2224138858109c2 0xa432f81950e6a 0x65c4ff86dd074a) (w 0x9402680a70986 0x60c03a83e70172 0x27c34480050db2 0xa6026851e800b)))) (q (q (q (w 0x28c2f582f10ced 0x1a2410582051322 0xa601280b90052 0x13409781050069) (w 0x17ac2e380c7004a 0x5540ad815d0c0e 0x28344c840258052 0x2e417d88150eb2)) (q (w 0x410d8029004a 0x56c5f04025809a 0x145e980248053 0x13400080a0804b) (w 0x197c0138023000a 0x12e41774001804a 0xe042754005860e 0x1d3c0ca832f0202))) (q (q (w 0x944028564804b 0x18d40c189dd0046 0x27841bf4025804e 0x40418a86850cf6) (w 0x1cda01ac0270c6a 0x94c012852107c2 0x1a1423b89dd0046 0xd2012c0270306)) (q (w 0x942ac8769104e 0x65402e81eb12ba 0x9601386350306 0x4040ca8825038d) (w 0x209c533867c806b 0x148439b84c3006a 0x11dc4ee802304a6 0x6540c180010d0a))))))) (q (q (q (q (q (q (w 0x175a01ac0270c6a 0x19ec4f280d31662 0x85427285b70716 0x242c0608035152e) (w 0x2db400180090092 0x155401281f712ae 0x1cd40ca868113ba 0x2601386350306)) (q (w 0x9609980770c45 0x279442880e30381 0x1e244ee80790cf6 0x8542db80c1005e) (w 0x7cc0c183c1152e 0x9c31a81950012 0x19f428285d6806b 0xd40ba80d5019e))) (q (q (w 0x85410485b70e2a 0x6540f989dd152e 0x1740c1802f0782 0x9c31a80090f12) (w 0x279401285d6806b 0x9c4ee80d5019e 0x96060805d032a 0x1c433d80ed0b6d)) (q (w 0x1cdc012861500f2 0x11dc12980350a42 0x60c0178101062a 0x18d4004878900ba) (w 0x141433e4025804e 0x175c076867b104e 0x1a1c19785b7052e 0x90438a81ab040e)))) (q (q (q (w 0x17401289890eb6 0x243c481f30782 0x27740c18101062a 0x9c31a81950d02) (w 0x135c26481d70013 0x133c0f681a4804b 0xe1c0c185e7104e 0x132c041402f88ee)) (q (w 0x17a42b3850d0bce 0x17b42f185db091e 0x175a01ac5e5081a 0x9c0d2802305aa) (w 0x3540fd802f026e 0x2ed447b893d03da 0x1bf449c88270b9e 0x1bd4206840b0306))) (q (q (w 0x2f3402e836306ae 0x101c3a880350e8a 0xbe2f188030bb6 0x174201ac4cd0841) (w 0x13ac09b82131606 0x17a440b84b911ee 0x9c2e98511006a 0x10342f684071006)) (q (w 0x1754561802f0bce 0x102c2f1874b0bbe 0x42858830806b 0x1754266840d0bda) (w 0xd401185e7005e 0xe9419381d2805f 0x1f5c19f82ae806b 0xbc50888170e96))))) (q (q (q (q (w 0x42c2ea404d8bc6 0x14c09b85df0262 0x16ac03380af0bc6 0x1fb42ed8455076a) (w 0x136017804d0866 0x1162038c4c30bcd 0x178c09b87e91406 0x1c44184075805e)) (q (w 0x20e011804d0bd2 0xba40d282730e9d 0xa1c2d582030026 0x178c2f085d90b9a) (w 0x175c011804d0bd2 0x2e7c563800b00ea 0x25e0178ac31246 0x25c2e582bf07d5))) (q (q (w 0x174c2f285ed00ea 0x156428b85130a16 0x2b0c02685e90106 0x1d62ea80010bae) (w 0x18e033806310a1 0x12c409b815d1325 0x176c561802f08b2 0xeda041c5d500ea)) (q (w 0x1d2a04bc36911f2 0x178c04180971056 0x20e0268075005e 0x5742e584db0b55) (w 0x20c22e8371026e 0x1d401785e30bb6 0x203c3a540838baa 0x178c01784550106)))) (q (q (q (w 0x13404185ef013f 0x67c5e440a18bc6 0x116425881370142 0x178c041809f075e) (w 0x1d4561804d005e 0x4dc23185de8107 0xe9c5e482b30182 0xbc2f1839f0732)) (q (w 0x2b4204fc04d0baa 0x178c1848a3902ba 0x28603a804d005e 0xd0c396898b0911) (w 0x4dc03140a78676 0x16ac05383b71032 0x411880a11402 0x1754561802f0bc6))) (q (q (w 0x174c04185ed0a22 0x131c1c88075004e 0x1342f4809f0bb6 0x17942628054813f) (w 0x17a42b385d5013e 0x13604185ed009a 0xff42ef83b9114d 0x10bc561812f0182)) (q (w 0x172c082813708aa 0xbc026845d02aa 0x1fc2017c5d500ea 0x24fc2ef404d810e) (w 0x16cc033864e80ab 0x172403386a080eb 0x27e37a81308107 0xef42ef84050d79)))))) (q (q (q (q (q (w 0x28618a83f107e6 0x29e09a810b0d6d 0x5744a480871205 0x19434d85c3074e) (w 0x2242057c6c300de 0x55430180b98216 0x2fe01180270cb6 0x33e02989a111ed)) (q (w 0x100c06786430079 0x196c36180bf00a6 0x435b8023004e 0x14c3a58bae817f) (w 0x179c0ad80d58882 0x1b0c0118673017e 0x2bc13540bf8dae 0x19cc09b81550c06))) (q (q (w 0x31c05340ed8046 0x9c32d8557015e 0x29e2f380230ce6 0xf3422c802d0e45) (w 0x3b405382a3083e 0x1b0c05f84d71206 0x17d2053c1dd0046 0x2be21d8b890272)) (q (w 0xe441da835f0b69 0x21c333855308b6 0x88c04440bf8cd6 0x1a4057408991d6) (w 0xd1c2ea80890b6a 0x10dc3a5844d1076 0x21c0298667017e 0x19bc0118557033a)))) (q (q (q (w 0xf2044c0a70376 0xcec3eb8001084e 0x10cc3a5844d0cd6 0x19aa057c66f085e) (w 0xefc2da80691202 0x25243338391015e 0x154c33780890bba 0x29c0dd8023004e)) (q (w 0x19742b3866080d3 0x16d2044c023004e 0x56c0ae85d507c6 0x8c013855715c2) (w 0x1a409b80a70376 0x10dc25c854e80d3 0x2be063802e814f 0x119a05fc5570fbd))) (q (q (w 0x4ec13540ed80f6 0x31c2ea418980ca 0x6361d2838a8317 0x1d2c458854311e1) (w 0x26ec0894197886e 0x1d2c029882b026e 0xa42ed80270c9e 0x44e3bb84370046)) (q (w 0x7ec11186ef0b71 0x154c0cb811305b6 0x1ddc03480230aae 0x162089c777095a) (w 0x8a0cbc02308e2 0x12d42a7419f80b2 0xf6c26f80fd0cce 0x65c029845b11ea))))) (q (q (q (q (w 0x176c1d885b88357 0x6ac09b815b02ba 0x8c03480270c9e 0x7a0d5c19f0226) (w 0x9c24784990306 0x7063f68023032e 0x154445880a10001 0x108c18680230a8e)) (q (w 0xd1c0e0803d15d6 0x6ac42f83a50fda 0x9c0898197033e 0x286011854703ba) (w 0x5dc5ca814d0efd 0x44e2a3802702fa 0x5362a985511339 0xbd40cbc15b0555))) (q (q (w 0x67e011802705f2 0xf20d5c0230a8e 0x19ac2ea88031282 0x7062018023004e) (w 0xf457583530061 0x7044018023004e 0xc622a84030196 0xbe426f813702aa)) (q (w 0x6ac02c854310d6 0x12e423980010046 0x155c2a98a168197 0x6ae050837700d2) (w 0x8c065822303f6 0x8c0ae88ea8197 0x67c22887f88383 0x16427282f505f2)))) (q (q (q (w 0x70e06580230a8e 0x13ac0fd81c10355 0x2732065c0cb0386 0xb1c161865117d6) (w 0x1a406582b90592 0x1bc05f40cb8046 0x1640da82fb026e 0xb24065821f0142)) (q (w 0x6242f940a18046 0x228402c41898b66 0x32c0508023043e 0x192c51b818a8143) (w 0x32e0118027033a 0xada0c5c109126d 0x6ae2a9855116ea 0x14ac17b844f0a9d))) (q (q (w 0x2f3c113801d0a62 0x8c0138365093a 0x1a413286fe803b 0x2840c1801d03f6) (w 0x155c2a981e303ba 0x279200ec1fb00d2 0x27c453d85dd000e 0x99453f887f06ca)) (q (w 0x85c10e82f70536 0x7ec0c1801d02ba 0x77401180270aae 0x26ea003c0a100d2) (w 0x119c05f803d003e 0x77443f8183020a 0xa841ae8023004e 0xada00ec0230546)))))))) (q (q (q (q (q (q (q (w 0x804132401f820a 0x7c30286010b5a 0x2840348231003a 0x5540ae82f5026e) (w 0x76011800705f2 0x2842da80cb06e5 0xbe40ae8137003a 0x1e0008023000e)) (q (w 0x5744a48795077d 0x197403480dc803b 0x195c050801d0b66 0x1c00fc023004e) (w 0xae403482b0800f 0x1e0038001003e 0x154c2da89970645 0x1e00380a100d2))) (q (q (w 0x61c13284dd0299 0x7436186c50d82 0x7c01180a100d2 0x21fc00e401f800e) (w 0x7740118027003e 0xada003c001000e 0x8c403480570316 0x7e0448001033a)) (q (w 0x5e417e80a1000e 0x6aa05fc0070046 0x24dc4be823108c2 0x8c0138909033a) (w 0x240c044806903ba 0x1c0d980010306 0x7a034c0bf0142 0x8c003806902aa)))) (q (q (q (w 0x152c4d140078142 0x7e0118027089e 0x42034c5670bd1 0x17b2050c223076a) (w 0x157c17d406980d2 0x32e10f81ae817f 0x3763d5890f0945 0x69417a8a0d033d)) (q (w 0x5360118557000e 0x49604481250339 0x29c02c84df0061 0x25740008185024a) (w 0x5340c0824d0a9e 0x56c09b82f504e6 0x1c0d282f902aa 0xc42018c0230aae))) (q (q (w 0xc401182f908a2 0x15c5a589368063 0x554018808900d2 0xc601182f902b6) (w 0x67449b80c71081 0x15041c280a300d2 0x82c10282110112 0x1c0d280310426)) (q (w 0x2b72018c0230aae 0x24fc01e4057815e 0x1bb2034c403081a 0x211c09740a38536) (w 0x15c1088111020e 0x1c0d28031146e 0x12c2053c0230aae 0x2abc05186510876))))) (q (q (q (q (w 0x155c00381a50062 0x15c05380690046 0x28dc0008205004e 0x155c00381a50062) (w 0x2e9c01e40698046 0x4fc051840d0c96 0x9c2e985b30c1e 0x28dc1088205155e)) (q (w 0x155c00381a50062 0x2cb2034c0690046 0x288a051c53f0a02 0xbd409b82a300ae) (w 0x1a417c81550062 0x14ca053c0230aae 0x114422f89b5125a 0x73c2a78437089e))) (q (q (w 0xc42a38aaf037a 0x155c00381a50046 0x2bc13481f4815f 0x17cc32b864b026e) (w 0x2abc17a829b0c1e 0x5540ae81a90c9e 0xc42a3806905f2 0x6940538023004e)) (q (w 0x28a057c557000e 0x195c17a80af0a5e 0xbe40ae81a90c9e 0x9c018854700d2) (w 0x177a034c0a70046 0x194c2fe866b163a 0x1f72051c023004e 0x35c14d82f702aa)))) (q (q (q (w 0x745d280270cd6 0xc451b80690d66 0x55405140a78046 0x28dc05389cf0eb2) (w 0x1c0d28031155e 0xc603480230aae 0xf2034c94f0ca5 0x8c408140a38456)) (q (w 0xc416482b90002 0x91c02c40a78046 0xb0c163860f0416 0x69401180270062) (w 0x292057c557000e 0x103400f8639165a 0x7415081af007a 0x27e408281370cae))) (q (q (w 0x69410580af0112 0xb1c3078557000e 0x9c05385f30586 0x22601180310592) (w 0x6bc04483550ba5 0x29c30785f30416 0x155c00381a5004e 0xc416182c9058e)) (q (w 0x82c50540898046 0xb0c1638089139a 0x1c0d280230062 0x6fc3f140a58aae) (w 0x2144464866700ba 0x16d409b80a507ce 0x27e40ad805702ba 0x155c00381a50416)))))) (q (q (q (q (q (w 0x192c16182c7139a 0x8c01880270112 0x2cb404c8a3e814f 0x7c31c8539060e) (w 0x29c01e840d01ba 0x151c4fc82a102b6 0x2734105866f004e 0x1c0d282c3058e)) (q (w 0xc404480a50aae 0x15c099401f8046 0x168409b866700ce 0x6bc12382fb0b6a) (w 0x7c0ce8a0d012a 0x22432589cd0416 0x9c01882c70586 0x8c2ab8007034a))) (q (q (w 0x117a00fc565000f 0x8fc33d4023886e 0x17040a186828063 0x23e003808e8113) (w 0x2560a181410b55 0x20c204cc007078d 0x26433340a5800e 0x1c17440a78c9e)) (q (w 0x35e0038528815f 0xb4206ec00705c9 0x1c2934103800e 0x44600388bc820f) (w 0x281a092c007028d 0x1c20a4147800e 0x61e003855a829b 0x299a0c5c00703e1)))) (q (q (q (w 0x1c460419d800e 0x6a6003847c833f 0x45207bc00701ed 0x1c0094115800e) (w 0x1e003823c8027 0xb120d5cb3d0b6d 0x19ac35c86b70376 0x6ce285801e835f)) (q (w 0x27720dac513003d 0x70600f81bf85a6 0x7a0e1c517003d 0x19ca0e7c1bf099a) (w 0x78e33381d3899a 0x6720f5cb0f003d 0x1bd400f41f19296 0x8160f1801e8403))) (q (q (w 0x692103c3ed12b9 0x2d52108c561099e 0x10c210bc0c10eb6 0x2c4c35b41098212) (w 0x8760ad80568437 0x65433f81af0341 0x1af20d7c185004e 0xb6410d80010366)) (q (w 0x6c412341b38cd6 0x86c0e180008363 0x16f2113c66b05b2 0x5140a485fd04a2) (w 0x177c33f86b3026e 0x86c0888000828b 0x29433541118cd6 0x187405989a88293))))) (q (q (q (q (w 0x10e0f9804313de 0xb6402181fb12dd 0x8ec1968a1d0cd6 0x51424181490a2a) (w 0x6cc14589cf052e 0x9c33f82730aaa 0x1ae410d82270ca6 0x1ad400081830916)) (q (w 0x237c0d040438222 0x9cc33f86b90086 0x194c0138297028a 0x194c0d781b3044e) (w 0x10e08886b5044e 0x1ad411381af0ca5 0xdd411d41458222 0x3040e3840307ee))) (q (q (w 0x122c1378a45062a 0x44435a8043028a 0x60c0d982270ca6 0x2ce424540438002) (w 0x10c11d84030306 0x6c425341118002 0x14540274145868e 0x8c410c404f877a)) (q (w 0x13c52284f10096 0xef428a84f90a06 0x1c6400f404b8002 0x13e000823b0a2a) (w 0x129c0bc8a4513b6 0x12c29a8347028a 0x12e11d80430222 0x12c50e8483009d)))) (q (q (q (w 0x294437a404f8306 0x2874241804f05b2 0x40c1823b0096 0x2021c4030086) (w 0x1034021404b836a 0x103458780a48087 0x7c2027c64b1296 0x13e027803d13aa)) (q (w 0x17ca088c3cd0b65 0x174c21d81458272 0x195c09d81108293 0x10ec2f941118292) (w 0x195c1e641118222 0x5240a285d28293 0xa3c52d82f8828b 0x50432688bf0592))) (q (q (w 0x195c0a485d3028a 0xdb20a2c111026e 0x116417b883b01de 0x43409f82c90ba6) (w 0x16cc08881370cae 0x4ec2f940ef828a 0x3be0a285b301de 0x2086c1531631)) (q (w 0x44632b810d009e 0x12c20a2c3770401 0x295a0a4c15514aa 0x52421e8439073e) (w 0x80c0c3414982aa 0x12c43f6864d0cba 0x1bd408885b301de 0x5e621d894b06ee))))))) (q (q (q (q (q (q (w 0x5e60bc8b0f0289 0x7a0c3c9ad08b1 0x19644ea865d098a 0xd4432941af96e2) (w 0x30c1bd837d062e 0xf2c2688133018a 0x28441c8864f00ea 0x195421d84550fda)) (q (w 0x275407786570c1a 0x13c0a785d30222 0x13c19881af0cb2 0x3164ea801e8187) (w 0x250c0a7801502f1 0x30c027865708ba 0x14dc101833682f3 0xd459683d50cba))) (q (q (w 0x6be07786571146 0x19340d780630c9d 0x21cc2d984b10722 0x145401e81111406) (w 0x3bc32b80c5161e 0x18e061804f13aa 0x18a061caeb10a1 0xe940bc41119176)) (q (w 0x18e03189450222 0x7241b841118002 0x53c347417982aa 0x4dc0bf8052835f) (w 0xd04157854e8363 0x12ec51282cd068e 0xaba0e4c17d0fb2 0xf6421b8313068e)))) (q (q (q (w 0x1320f8c17f0dce 0xed441d8805088a 0x7c40b830d074a 0x7240f8854f006e) (w 0x5fc0be81b10fb2 0x1dfc0df83670976 0x5fc06a4037826e 0x1e2c3b68948809b)) (q (w 0xde0bf8037026e 0x140440b82911421 0x12ec0bf843b0a9e 0x82456c40d5859a) (w 0x7220d8c177141e 0x23c442a41c981aa 0x7c40bf843c83e3 0x29320f8c4bb0306))) (q (q (w 0x228c0e0880504f6 0x5843e542018182 0x198c0c786730cce 0x228c0df82530402) (w 0x584404801e82c3 0x5860df83fd1146 0x41c115830f0ba9 0x7c42a784f902fe)) (q (w 0x1a52083c4bb059a 0x1fb418785bd0186 0x94c1f381070442 0x44c0df803702fe) (w 0x582061c1f10392 0x30c01e83fb062a 0x44c01b836704a6 0x5f428483d50392))))) (q (q (q (q (w 0xb340f8854f01aa 0x2c6c00f40c38976 0x19e405181bf1146 0x14241ea80c30d7a) (w 0x94c0f8854f09f2 0x44c25d836702fa 0x28e0e480d5059a 0x30e33c82290da9)) (q (w 0x2b7c33182290d05 0x4640fd80f70186 0x6fc05189eb069a 0x35401b82530226) (w 0x253423340a38002 0x1dfc0cb8b948187 0x5dc0be82530a8e 0x3de5ec83fc81ab))) (q (q (w 0x411881bf04b9 0x16640db80f6820f 0x16d407a866681ef 0x3040e881070cd6) (w 0x13a401a881701ee 0x2c588834d09d6 0xd9c25d817f081e 0xaa40df80a3006e)) (q (w 0x3540bb825302fa 0xb7c0d48b2081eb 0x464051803706ce 0x41e0ac80d504a6) (w 0x60c1d2808b13c9 0x27f42758253007a 0x60c25d82091302 0x762045c10701ea)))) (q (q (q (w 0x205c11c80f700ce 0xd3427584e9006a 0x30c01e840f0016 0x5fc0ac81ab129a) (w 0x6fc05180370976 0x63c0bb817d0552 0x2e12980d50116 0x70201ac1a90231)) (q (w 0x17e2033c0d506ce 0xe940f18805033e 0x1334108820909d6 0x28c01b84bb00ce) (w 0x354129800b07ba 0x1a140cf867280cf 0xf74033808b8c06 0x28c01b82530016))) (q (q (w 0xafc1ae400b81aa 0x28c06a81bf01ba 0x35412983dd006e 0x17dc05c85d680cf) (w 0x28c06a80670cfe 0x6fc1b3820480cf 0x35a033c06701aa 0x21c03340b9891a)) (q (w 0x2c02640678016 0x82401a400b80ce 0x1a140848672809b 0x35405186b70c06) (w 0xeac27540678002 0x3e401540a38976 0xd9c0bf81cd039e 0x19c129800b01aa)))))) (q (q (q (q (q (w 0xd425d84e909d6 0x19c12980d506ce 0x94c06a8367009a 0x9541e7403580ce) (w 0x5bc2bc859d0b2e 0x1c5a026c27504ee 0xc4c2808433100e 0x23cc27582b90146)) (q (w 0x834026811501ba 0x19b4308867117de 0x14840d880350cc6 0x135c00081830016) (w 0x12ec0e2817f04a6 0x3540df803706ce 0xd609b80868017 0x1b0440384b9171d))) (q (q (w 0x1b3c266802b0ada 0x153c15c8102806f 0x247c270867104c6 0x15b401a82790cb2) (w 0x83c53f850303f6 0x151c34180370412 0x2bc36782110e32 0x7ec2b680350ac2)) (q (w 0x1c642a38683006e 0xdc20f85e4806f 0x1b3c26687190056 0x13616e81c2806f) (w 0x17d2033c4c90131 0x15204cc5fd0492 0x20ac20180990272 0x9c0778057108e)))) (q (q (q (w 0x10bc3a587e90256 0x178c09c85fe80ab 0x1545008a568133 0x211c21984370132) (w 0x121a02ac43b026e 0x9cc39081850306 0xd140b388ff0256 0xa402d83430676)) (q (w 0x5fc3bf874b1076 0x10cc02a813702fa 0x7a401380ef086e 0x273c12489cc8133) (w 0x59c09581170532 0xc2c0e5834500b6 0x4dc0168437085e 0x113404c81e900aa))) (q (q (w 0x1d2c09d85be80b7 0x16c014409980a2 0x10dc0f480990616 0x23c394402980aa) (w 0x2c5c22e8697076a 0x2734124812b081e 0xf340c0817f0d66 0x10dc219842f005a)) (q (w 0x3bc28b813713ae 0x14409e8017004e 0x5e01480550786 0x76a014c4c70ce9) (w 0x8245a9888b049a 0xca41b5402d841e 0x15603885e880a3 0x1e1202dc7330d2d))))) (q (q (q (q (w 0x7ec0fe84ef076a 0x11c40bf817b0302 0x1c60ff86c508e6 0x19bc0378adb0d85) (w 0x604287846b0d2e 0x11c40bf817b08de 0x1454364407180e2 0x69403887610c32)) (q (w 0x1c54238846f0e6a 0x6040bf817b13be 0x14643b086a480e3 0x6040388a7f1196) (w 0x1b12038c17f02f6 0x11c426284d100b6 0x29fc152805b88e6 0x1c40bf818102f6))) (q (q (w 0x2a141da82248133 0x11c40bf817b09ce 0x1c36240a388e6 0x26439a81a50146) (w 0x277c238846f00e2 0x9cc3d58b6480e3 0x2660bf817b0302 0x28e2b1841f15c5)) (q (w 0x266c34b84cd0d85 0x1c84352801f00b6 0x5ec38a809913be 0x1b34288817f0302) (w 0x26603886570146 0x28c36685110549 0x1b02038c0710cae 0x11c4237805b0906)))) (q (q (q (w 0x16e04c818500e2 0x16436284c30d85 0x274c00f805b08e2 0x5ec0c0802702fe) (w 0x9c32b836700b6 0x2d41e4405980b6 0x185404685ce80b7 0x1bd41c7805d00e6)) (q (w 0x9c05a80c106ee 0x1c606983f50102 0x5c4059822d03e5 0x2d403c88a902d2) (w 0x2361fa8081004e 0x15f402c8137135d 0x1bd42b8808d034a 0x1c41fa80c106ee))) (q (q (w 0x7a2046c05900ba 0x4cc04cc137023a 0xddc37a80410076 0x17403880270182) (w 0x23604683d307ae 0x23430a80950df5 0x9c05a80c100ba 0x1c406983f50102)) (q (w 0x188c0174071871e 0x9c19a808d812a 0x1ad2051c0c101a6 0x12e1bb86f50096) (w 0x118c15284010ce1 0x1e240258027011a 0xfd4040898d0092 0x1bd405181a5016a))))))))) (q (q (q (q (q (q (q (q (w 0xddc060807101a6 0x12c1d287188097 0x6944c680490f12 0xddc37a838d0146) (w 0x2d41fa808100e2 0x11437d86148097 0x304046804b00ba 0xfd40408027016a)) (q (w 0x1a022c07101a6 0x4078804b8a26 0xe344c683a9034a 0x5b42c383770dea) (w 0x2aa405a83f50102 0x30430a85cf0282 0xfd40408027016a 0x19c2038c04501a6))) (q (q (w 0x1c92025c6750096 0x116038804500e6 0x69419a83a708a9 0x36c0c983770dea) (w 0x2d44f489550182 0x118c4e64071808a 0x5c40b981750c3a 0x2d4060807101a2)) (q (w 0x2544aa810c80e3 0x1ce02c80b50fd2 0x34412d896b001d 0xa14038814300e6) (w 0x1640228027016a 0x10401d809880e3 0xfc023811c8077 0x27a409b8458807f)))) (q (q (q (w 0x53c054404192aa 0x3041bb86f508b2 0x27a44aa827f0082 0x10603880b5008a) (w 0x16a01fc14f007d 0xa7a020c04107f2 0x38400c80210006 0x2d41e2830d0082)) (q (w 0x2fcc248867e8043 0x62c331404588c6 0x1160348045031e 0x7e2023c4630435) (w 0x5242ca405b815a 0x4cc0a1813b0c2a 0x17400c8077001e 0x2d406083770dea))) (q (q (w 0xfe407380590042 0x15341c4400f8042 0x1a41cc829e80d3 0x364153807c80d3) (w 0x2d400780690032 0x841fc83f50082 0xe943d78144801f 0x3c1fc8157161e)) (q (w 0x55a00cc0210082 0x1a6010800f07f2 0xf4c31380e908b1 0xfd400c80690ea2) (w 0x3c00180d90042 0x6602c80b50082 0xec0f4803f071d 0x2c3c49c80448077))))) (q (q (q (q (w 0xec22c80e90eba 0xf5c1ea82ad0306 0xe9c3a883a51266 0x254c1c68049073e) (w 0xc06c801900f2 0x841fa83f9001e 0x3041bb86f50082 0x250a001c059016a)) (q (w 0x66400f400f80b2 0x7e02c82868033 0x1d1a010c0590625 0x1643a5403b80b2) (w 0x10602c8802807f 0x201a022c0590e19 0x16441d406980b2 0x3602c800c80e3))) (q (q (w 0x23da039c059121d 0x16448b407d80b2 0x23602c843c8103 0x217a04cc0590e15) (w 0x16450040a380b2 0x2b602c892a8153 0x1eb2059c05913a1 0x16447440b580b2)) (q (w 0x34602c87c68187 0x123a06ac05915ed 0x16408f40d780b2 0x36e02c844a81b3) (w 0xc3a029c05900a5 0x16452b40e180b2 0x3c602c828c81d3 0x2db207ac0590799)))) (q (q (q (w 0x1641ce40f780b2 0x41e02c8a7a81f3 0x5aa084c0590bdd 0x164117410d80b2) (w 0x45602c82508227 0x76a08bc05905d9 0x164125411980b2 0x47e02c834a823b)) (q (w 0x33a0a2c0590f15 0x16400e40cf80b2 0x55e02c8a02803b 0x8a0acc0591219) (w 0x1640a4402380b2 0x58602c81868293 0xb20b3c05902f1 0xc5e4402d80b2))) (q (q (w 0x16603980039146 0xb3a039c2150021 0xa0b4c30105fe 0x5a4346416b881a) (w 0x8c22a41698cca 0x2bc236813282db 0xc203804482df 0x99c3494045864e)) (q (w 0x188c2eb41718bb6 0x16a401e4095812a 0x1020b9c315064e 0x33449f4175905e) (w 0x5e62b6801882ef 0x1b60cc806d01b9 0x2e206ecaa11489 0x104c49c40b98806)))))) (q (q (q (q (q (w 0x1c6400c417b8006 0x47c20e808c82fb 0x16ba08fc14f02c2 0x8c42bf414f885e) (w 0x116a0b0c5170cea 0x4ba0bfc0e9086e 0x6640f0412f8332 0x61e0cc81e68303)) (q (w 0xb5a057c199015d 0x664099418b8332 0x4c60cc81308267 0x97a09ac1990269) (w 0x66413041978332 0x6960cc882c833f 0x16220d8c1990f95 0x66422441b78332))) (q (q (w 0x51e0cc8146837f 0x6720e0c19910a1 0x6640d1419d8332 0x70e0cc83ea8347) (w 0x4a0e2c1990921 0x664003401382d2 0x23e0cc808e800f 0x7aa0b4c1991555)) (q (w 0x6640da41c98332 0x12e0cc804a836b 0x920b7c19902dd 0x151c0864025804e) (w 0x66628e819e821b 0x6a20a2c1590289 0xe9408441598a2e 0x38e07181e88213)))) (q (q (q (w 0x66e013819b0459 0x25120cfcbb90031 0x3243ee41a9819a 0x72e5b380188193) (w 0x9140a080d50bd1 0x620a5c6870296 0x5820e6c5170f3e 0x8ea0e7c279018e)) (q (w 0x119c0e8c0c10132 0x1b420b0c33d02c2 0x1e5c0e241cd839a 0x60c28b81cd02f6) (w 0x119c11d81cf0bd2 0x205405941c5867a 0x736268859e8167 0x620e7c6130cb9))) (q (q (w 0x131c35c41d98a16 0x1844c441db8d2a 0x11943ea82b680c3 0x17404180750462) (w 0x13fa03ac67b0262 0x1bac0fb41e18462 0x193c11c813100ba 0x7ae5b0801883cf)) (q (w 0x7c633f810b0cc5 0x620f9c1690341 0x1c0d041fd86ce 0x87c3a28320800f) (w 0x102c2068113015a 0xe9439d807d0022 0x10401f84588023 0x4dc0bf83ad0766))))) (q (q (q (q (w 0x1724288808e8083 0x84c3c285c50536 0xb2417c82f70416 0x9c077813f0b72) (w 0xbc0a481370eae 0x1c056c041108e 0xbc09c802716a2 0x5d422c4007803e)) (q (w 0x1bc03d86c682eb 0x1c2068b170bf2 0x3bc06380ad0342 0x7c09b8139004e) (w 0xcc1b74007805e 0x2fd411183b501d2 0x4dc00f8175000e 0x10e447c80e8800f))) (q (q (w 0x1c4238137011a 0x144459d80188067 0x116403e840d17ee 0x1c42381490066) (w 0x4dc01780ad0342 0x232003c02701de 0x103c22c845d11f2 0x103c00b84588067)) (q (w 0x409b80070066 0x5e4ab81a0800f 0xce207813708b9 0xcc3f4801f0129) (w 0x1e5c00c4033800e 0x7e40d680f680df 0x20641db407d83ee 0x91426381fc815b)))) (q (q (q (w 0x217404a81e901c2 0x2b2074c0070082 0x3a407780d30e5a 0x2540f4840f01c2) (w 0x10600381370082 0x7a2056c1fd01dd 0x1041d38095023e 0x1dc0d04007800e)) (q (w 0x1e00380328083 0x6aa019c2150341 0x5642f340d38286 0x2b4c00c40e98baa) (w 0x56626180188273 0x9220bac2090341 0x7c40d2417f885e 0x444064864a835b))) (q (q (w 0x682064c1ad004e 0x155453841ad92a2 0x806498821a83f3 0x2622102c19d0255) (w 0x75c00c420b80fa 0x61c0f28798841b 0x654030820a830f 0x1744af808283cb)) (q (w 0x1b6c23d81008107 0x1740f2420b8306 0x83e09781310182 0x82a10cc1d90cf1) (w 0x142c1bb81950106 0x29410c8781161e 0x100c09340838432 0xed422d845d085e))))))) (q (q (q (q (q (q (w 0x4dc003812b01c6 0x2041c0010106 0x20e04186bd03b2 0x2afc5228aa109ed) (w 0x2ab42a74127832a 0x53403089e50572 0x9cc0b780c106b6 0x1604103803f024e)) (q (w 0x2433981950306 0x13540d084cd06ee 0x74c04140618106 0x22c07085e6829b) (w 0x2c6c45d87c303c2 0x20c266855906ee 0x1ca030c061029a 0x18409b80e3076a))) (q (q (w 0x404184d50342 0x2640ce823a80c3 0x118c06f80c100ba 0x22e03081ea8107) (w 0x298404684030fd9 0xc5411d820f00f6 0x6540808581104e 0xe941368044811b)) (q (w 0x2a7c1a7818c8133 0x26411d80df00ba 0x23404382190216 0x122a045c1830116) (w 0xe3425c84eb127a 0x100c02781731162 0x60c05383a502da 0x792045c0610116)))) (q (q (q (w 0x199c04f805d0af6 0x3f40458ae90342 0x13941dd408d80c2 0x6543c4811d12ae) (w 0x6fc0d885ec813f 0x49c02e827301e6 0x209c103809f0476 0x7740ca87350012)) (q (w 0xe940b680230306 0x179c0788b208047 0x19cc11d810b034a 0x8c0d082110132) (w 0x22c04680870306 0x79c10a80748047 0x199c07e8ae90342 0xe945da407580c2))) (q (q (w 0x252a046c183063a 0xe940b6840302ee 0x8c03a808d0476 0x1740e840238116) (w 0x22e498823a80eb 0x2046c4791161 0x169c09040238046 0xea40fd8bb48133)) (q (w 0x4c0dd85bd0302 0x40410881850342 0xc9c0c186b7104e 0x262009c6b10c36) (w 0x8240068235042e 0xe0403c87bb0c3a 0x1cd41038581013e 0x64c0c188590202))))) (q (q (q (q (w 0x363358013032a 0x340d081470d6d 0x19fc33580130476 0x403080230d2a) (w 0xc05c846a801b 0x4c119823a8027 0x2dec03086950306 0x8c433f86bd04f6)) (q (w 0x8c335800d0ca6 0x384018400d8002 0x18401a801383aa 0x2cac0f9400d801a) (w 0x23c33a40238216 0x18658786670063 0xc204cc1c50cb9 0x3433386790a16))) (q (q (w 0x3d400f81708063 0x24c10781a11376 0x1a7408580df0386 0x8e00680310046) (w 0x2c3c047800d0132 0x10ec0d740318046 0x119c04985db0476 0x1a8432787b303c2)) (q (w 0x2c3c030810b0062 0x1af2011c00d0046 0x3401181db03b2 0xc605e82188047) (w 0xc2030c18303f1 0x1840d04031801a 0x1eba04fc4c90133 0x1865df801900c2)))) (q (q (q (w 0x27c01180830061 0x340d9800d00c2 0x64458081608063 0x8c006865d0cea) (w 0x8c40b240618062 0x15fc03a81308107 0xaec041827708ce 0x11dc101818b057a)) (q (w 0x2ba03ac2310216 0x130c0e440838406 0x18b43658b0f00ea 0x15fa03ac6610cf2) (w 0x3d41ee80a780ae 0x198411880750b92 0x136203acb0f0cf2 0x11418a823b077a))) (q (q (w 0x16d41d38077071a 0x63c38781a10106 0x18403a8b0f0c96 0x17ca057c0230062) (w 0x18c05cc203024a 0x1d603a827b0356 0x13c2078231014d 0x2e42d940a78006)) (q (w 0x29c11d846700c6 0x18e0858b0f00ea 0x1141c586290475 0x1d608580df00ba) (w 0x1840578063074e 0x1ae2030c0310046 0x2d5452640638106 0x18c2de8077008a)))))) (q (q (q (q (q (w 0x194c13d870f0342 0x18433586bd0d72 0x8e00680230062 0xc6011800d0295) (w 0x812030c4c70339 0x2172031c023000e 0x18c26381d501ea 0x17a2018c0310046)) (q (w 0x18a041c24501e2 0x5040068083013e 0x1752031c0230062 0x293204fc5b501aa) (w 0x2a52053c0ef01a6 0x68405383a700ee 0xc0c04f810b00ce 0x18c07780cd0106))) (q (q (w 0x50c095800d077a 0x8c0038141027a 0x3c42ef40638062 0x5040188063021e) (w 0x23c33d40238046 0x1d4032812c8063 0x18e331800901be 0x17406680450475)) (q (w 0x18c32680df08c6 0xc6331867f0062 0x1c09580610cf5 0x940ce40458062) (w 0x1a1c01880070256 0x960118767001a 0xd3c510803b0129 0x3bc0338a9f0342)))) (q (q (q (w 0x1c0958045004a 0x1d9c3438031026e 0x8c33f81f10cc6 0x7940d0400d801a) (w 0x3600680008047 0x17a012c1010341 0x37459f403187f2 0x252022c1950077)) (q (w 0x17e09b811f12c6 0x1792030c00d033d 0x2fca031c60101c2 0x8ec17581a50216) (w 0x1fb400280d700e2 0x15b45f78263074a 0x182002c00d00c2 0x1600680050e32))) (q (q (w 0x682032c40f0475 0x134403140678326 0x50409e86e50026 0x2240788af08027) (w 0xe9c03940638026 0x1c609b80950bd2 0x1c438c80f101c5 0x18c26284d30342)) (q (w 0x50400680610026 0x10941f94013800a 0x682031c319039a 0x134c07183a900e6) (w 0x1a0c03081d7103a 0x3400281370026 0x193c09181b6800b 0x1f4522400d8b66))))) (q (q (q (q (w 0x2e7c0ca8183160e 0x17405883fc8027 0x291403e848b0062 0xe2018c1950306) (w 0x2dc400c40398516 0x1c614a80e480c3 0xa7450784bb0c1d 0xca45a9802d06d6)) (q (w 0x3aa016c495009e 0xfc22c84b1043a 0x9cc354407391f6 0x72203ac085149a) (w 0x1034039407d804e 0x1d408a85b480e7 0x3f40aa81a10382 0x33423380eb16f2))) (q (q (w 0x1ce03e80730476 0x1cc013801d0019 0x9aa00ec00100fa 0xe1a039c5f314ba) (w 0x1d623b80030812 0xc11d85150189 0x9c00e807d809e 0x199a00ec001009a)) (q (w 0x9c4a240298052 0x7411d8201003a 0x7401388ba8107 0x23e3d7801c8113) (w 0xc3f6814f0475 0x9c4a586530246 0x13fc05180e8813f 0x156433986db0462)))) (q (q (q (w 0x23c04f82110342 0x55440d408f803a 0x204fc3a501c2 0x28c2e9408f811e) (w 0x252c001823b0192 0x22a001c02705c2 0x86c0c180bd1272 0x2042001c01d0006)) (q (w 0x1eec275847f128e 0xc10983a50b42 0x743cb8003811e 0x22600180888117) (w 0xc00e89311011 0x1dfc059408f8112 0xbc109815b0196 0x2c6c57481e10342))) (q (q (w 0x224047823b0ab2 0x78c00e80030116 0xe0008003003a 0xbe001816b0105) (w 0xbc325816701d9 0xc013816b0476 0xc2a3801d0f2e 0x7601380ad0007)) (q (w 0x662017c51d0149 0xcf4066813503be 0x4ac00e84c9039e 0x9c00180ef000e) (w 0xbc077401d8342 0xbe003812b004e 0x1dc2b983a7022d 0x20e0518ba480ef)))))))) (q (q (q (q (q (q (w 0x3bc00381630255 0x2240bf84588113 0x1c09581370117 0x47c2fa408f804e) (w 0x16d409f813b0baa 0x28c04780828147 0xc09b801d00ee 0x4dc04581da803b)) (q (w 0xbc01380070256 0xe8a03bc003003a 0x17542fa883712d2 0x20e09b813f0276) (w 0x7403b80290339 0x7600180070256 0x13540d08213017d 0x1a5404480528053))) (q (q (w 0x4dc0178029006a 0x4ac01380ef019a 0xa600e8003000e 0x4dc49f840300a5) (w 0x19ac01380ef019a 0x1c0958029003a 0x9cc17940038006 0xe0018000803b)) (q (w 0x9c32c840102fa 0xc38c81fd0006 0x2b3c00e81968053 0x7d40fb81b9030a) (w 0xbe04185b4803b 0x168418281ef0035 0xc01382130f76 0x334032401b874a)))) (q (q (q (w 0x2b5400c403580ae 0x1de10e812e80cb 0x27a041c43b09e5 0x2260aa81450292) (w 0x544099808514f1 0x1be403180fc810b 0x18e003812b0252 0x684109801d005d)) (q (w 0x1b1c02e801d9376 0x2240428ba500c6 0x3841b380570106 0x9c001811102aa) (w 0x284014402f8052 0x45c1c184fc80af 0x4439d845b011a 0xd40294011874a))) (q (q (w 0xa4017807b025e 0x440138057001a 0x7201ac0030052 0x334363805d0142) (w 0x1c09580ef0a36 0x9c0018011006a 0xe017807b0052 0x68403b81890c95)) (q (w 0x1ec01480270036 0xc0ae8137005e 0x1c03b800c800f 0x1ec001813702ba) (w 0x682001c027005e 0x6540d0400783ee 0x460f681a0801b 0x68200dc0790341))))) (q (q (q (q (w 0x774127401d837a 0xa60ee87ae804f 0x682017c7890341 0x1cd40d04035936e) (w 0x15e50f81a080a7 0x682031c0d90341 0x2a8c0d040778336 0xc601881a080f3)) (q (w 0x682038c0710341 0x16c0d040138026 0x11602281a080b7 0x2aa016c02d0341) (w 0x83203dc1370662 0x22fc3f440838006 0x1ec20f8069012a 0x2160a9811480f7))) (q (q (w 0x17e09b80b500bd 0x462044c03f08a9 0x2045a9893b053a 0xc02f80aa8103) (w 0x22e28b817c80bf 0xc34381590d09 0x15a402a408d8a2e 0x60c3cb851702f6)) (q (w 0xf40d4804680ab 0x23405e823100aa 0x11e02682530116 0x11c001807b0009) (w 0xa400c40478002 0x13600180048033 0x31c01e84130bcd 0x8c41298a4d0466)))) (q (q (q (w 0x4268802b17de 0x11c02680370996 0xf40bb86b680ab 0x15413c85e70826) (w 0x132c01584030002 0xc1cb803709a2 0x7f4026804704a6 0x1a40408050806f)) (q (w 0xc01b849504ae 0x134023800b04a6 0xde0ba84bc8017 0x3fa01ecbb902f9) (w 0x2ec04d809d0832 0x3dc03b80f9052e 0x1c00e83bb04fe 0x1c4011802f002e))) (q (q (w 0x1e0068183104e 0x5e02c830700e9 0x103420881090111 0xf438c81cb003b) (w 0xbe19980e68047 0x2c4a2807d0045 0x8c04c803d8002 0x3c0af845c808f)) (q (w 0xe0402282970a62 0x9402980410036 0x19c0018183000e 0x8c0238015007a) (w 0x3e027802a800f 0xc1bb8007000a 0x41a002c0010016 0x16c0d68035123e)))))) (q (q (q (q (q (w 0x15bc01789b90092 0x1d7a00ac00700ce 0xb9c03183570072 0xe6c1b080370716) (w 0x1c00a810d0812 0x14c401d401580ce 0xc7c25c84e70022 0x7406d80150966)) (q (w 0xc0358379074a 0x1c4003806706ee 0x26aa008c005009a 0x34003804d0306) (w 0x2002c0050022 0x1340058377001e 0x12c0024007807a 0x1a0c2898082801f))) (q (q (w 0x6400240118006 0xaf40d188de802b 0x188435f81030576 0x2e1c28981ff0376) (w 0xa400580151782 0x4008800f000a 0x1400182e2801f 0x5c02e8b9c8023)) (q (w 0x44001804d0ed2 0x1740c34011801e 0x8ec4138075030a 0x1340c185151222) (w 0x4400a80050052 0x132007c001001e 0x153a007c00f00be 0x12ec3b18843016e)))) (q (q (q (w 0x60c4d58885020e 0x1ac48f83790226 0x9a008c49506ee 0x1a44dc83610122) (w 0x1ac043801d0966 0x3c03f83a506ee 0xc002804d000e 0x13400380030022)) (q (w 0x1e0378005801e 0xc33380930205 0x1b940da400f800a 0x7c3c74011800a) (w 0x1a0c0db806d0b82 0x1434c86710006 0x1b9403080110df2 0x1437281cb000a))) (q (q (w 0x270c12140118002 0x5600280030cc6 0x14289811b1789 0x71c0188012802f) (w 0x2400680050086 0x140418d40098022 0x21cc22c80a90c72 0x15c47780f5007e)) (q (w 0x13c28a823b0306 0x4402680070006 0x3ec2d980010016 0x44432785f3020a) (w 0x2c001864d0c96 0x260268009000a 0x2c325811100e5 0x21400a400d800a))))) (w 0x145c281a68027 0x544a68168802b 0x21400981ff001e 0x7c04d0012)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,193),(2,207),(3,1966198),(4,16106504224),(5,55),(6,12214198304),(7,131951127044128),(8,16108011552),(11,1035893342954971168),(16,14228750536),(22,616566985868011711553083981870),(25,132503030603822),(38,248),(50,15436529774),(52,16711885004),(60,127558852468782),(61,16711680033),(66,16711393425),(74,105563317993505),(75,8855432569109761081488),(97,14765203601),(103,16174997664),(104,136903157612701),(119,12214255649),(138,136899936362641),(140,9187564043223227007144),(156,15436005423),(171,127008425828509),(188,15436726390),(219,43432856993809),(244,105563586428961),(285,1753174),(299,136905372786893),(300,136903963369553),(318,1121528814205984984),(346,136905573720217),(446,495439944778039310),(458,136903627767968),(585,1080982672120594589),(694,15436726383),(802,1121515068699443345),(892,15435874331),(951,136905372663992),(1003,118761685942470),(1012,105563586494497),(1036,14497194144),(1041,1121528812863414441),(1165,9187518998982964994201),(1167,136904768413877),(1245,113259361722383),(1308,1080981022584717456),(1343,1035926881885814886),(1371,136903225057464),(1407,927820693310398496),(1416,132506990280849),(1459,15436791927),(1485,8854941601973519376416),(1487,136903694672053),(1506,126457662595150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387277 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x10341ca809708b1 0xc541be8afe8027 0x145411d85590fae 0x124c12c80051376) (w 0x3c009815f02ae 0x145411d840d1236 0x1c00880050006 0x4004800d009a)) (q (w 0x1a745cd8008800f 0x1e00280070cea 0xad406183df0c89 0x2608a87e9083e) (w 0x28e455b88190041 0x254068841f052e 0x4dc002800303d2 0x2c00380ef009a))) (q (q (w 0x13409b80030012 0x1e005800701de 0x1c03282970edd 0x142b6804d083e) (w 0x3e00281788013 0x4604281b70b81 0x29fc01984bb1621 0x440678b9f02be)) (q (w 0xc5e285130df2 0x1944118009000a 0x3c2ac804d081a 0x3c5b38001000e) (w 0x2004c139000b 0x160028009002e 0x2c00180790059 0x260068007092a)))) (q (w 0x208c13e84bb0231 0x125448f825700d2 0x1c002804d0012 0xc03d40018002) (w 0x4d0002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h95 h97 h109 h112 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,(R (R Z2222 u111 111) u123 123),Z3955⟩,⟨Z353,Z1411,(R (R Z2641 u119 119) u123 123),Z4072⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u126 Z3003 126),Z618⟩,⟨(R u82 Z914 82),Z1991,Z3498,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2269,Z4005⟩,⟨Z401,Z1438,Z2691,Z4112⟩,⟨Z721,Z1778,Z3071,Z721⟩,⟨Z967,Z2043,Z3849,Z967⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),(R u63 Z2394 63),Z4028⟩,⟨Z512,Z1538,(R Z2802 u117 117),Z4142⟩,⟨(R u15 Z783 15),(R u98 Z1836 98),(R u126 (R u125 Z3210 125) 126),(R u15 Z783 15)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2094,Z3912,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u15 Z305 15),(R Z1367 u155 155),Z2499,Z4048⟩,⟨(R Z564 u79 79),Z1606,Z2898,(R Z4165 u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R u63 Z3245 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1151 u151 151),(R u98 Z2161 98),Z3932,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1212,Z2252,Z3959⟩,⟨Z382,Z1423,(R (R Z2645 u119 119) u123 123),(R Z4076 u121 121)⟩,⟨Z628,(R u98 Z1736 98),(R Z3015 u121 121),Z628⟩,⟨Z941,(R Z2007 u119 119),Z3632,Z941⟩⟩,⟨⟨Z172,Z1232,(R (R Z2299 u61 61) u173 173),(R Z4011 u121 121)⟩,⟨(R u1 Z417 1),Z1442,Z2697,(R Z4119 u117 117)⟩,⟨(R u15 Z726 15),Z1790,(R Z3096 u188 188),(R u15 Z726 15)⟩,⟨(R u82 Z998 82),Z2047,Z3868,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R u63 (R u15 Z2401 15) 63),Z4032⟩,⟨(R u15 Z519 15),(R u126 Z1542 126),(R u63 Z2815 63),(R Z4148 u121 121)⟩,⟨Z794,(R u98 Z1840 98),(R u126 Z3221 126),Z794⟩,⟨(R u18 Z1083 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3916,(R u18 Z1083 18)⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z4054 u93 93)⟩,⟨Z597,(R Z1631 u160 160),(R (R Z2907 u119 119) u128 128),Z597⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),(R u63 Z3271 63),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1156,Z2174,Z3936,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1216,Z2257,(R Z3985 u93 93)⟩,⟨Z387,Z1427,Z2664,(R Z4097 u121 121)⟩,⟨Z671,(R u98 Z1742 98),(R u63 Z3025 63),Z671⟩,⟨Z952,Z2011,Z3756,Z952⟩⟩,⟨⟨(R Z190 u66 66),Z1248,Z2338,Z4017⟩,⟨(R u65 Z440 65),(R (R Z1469 u61 61) u157 157),(R (R Z2724 u61 61) u181 181),(R Z4125 u109 109)⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1795 u97 97),Z3117,(R (R u15 Z748 15) u143 143)⟩,⟨(R u82 Z1009 82),(R u112 Z2054 112),Z3900,(R u82 Z1009 82)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R u112 Z2476 112),Z4039⟩,⟨Z546,(R u63 Z1557 63),(R u63 Z2823 63),Z4154⟩,⟨Z817,Z1854,(R u63 Z3233 63),Z817⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3922,(R u82 Z1113 82)⟩⟩,⟨⟨Z329,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z4059 u93 93)⟩,⟨Z608,Z1649,(R (R Z2933 u61 61) u185 185),Z608⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),Z3319,(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),(R Z2195 u171 171),Z3943,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1223,Z2265,Z3996⟩,⟨Z394,Z1432,Z2680,Z4108⟩,⟨Z717,Z1763,(R u63 Z3035 63),Z717⟩,⟨Z963,(R u112 Z2039 112),Z3813,Z963⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1286 u93 93) u121 121),(R u112 Z2370 112),Z4023⟩,⟨Z455,Z1500,(R u126 Z2793 126),(R Z4129 u109 109)⟩,⟨(R u15 Z778 15),(R Z1824 u164 164),(R (R Z3122 u123 123) u128 128),(R u15 Z778 15)⟩,⟨Z1023,Z2064,Z3906,Z1023⟩⟩,⟨⟨(R Z296 u66 66),Z1361,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4044⟩,⟨(R Z559 u79 79),(R u63 (R u15 Z1569 15) 63),Z2871,(R (R Z4159 u117 117) u121 121)⟩,⟨(R u112 Z821 112),(R (R (R Z1899 u97 97) u109 109) u117 117),(R u63 Z3241 63),(R u112 Z821 112)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3926,(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1400,(R Z2615 u179 179),(R Z4063 u93 93)⟩,⟨Z614,(R (R Z1656 u95 95) u128 128),Z2965,Z614⟩,⟨(R u82 Z907 82),(R Z1979 u167 167),Z3328,(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2211,Z3949,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,Z2223,(R Z3956 u117 117)⟩,⟨(R Z377 u136 136),Z1413,(R (R Z2642 u119 119) u123 123),Z4073⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1669 1) 34),(R u126 Z3004 126),(R u15 Z619 15)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1997,Z3506,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1228,Z2273,Z4006⟩,⟨Z403,Z1439,Z2693,(R Z4114 u109 109)⟩,⟨Z722,Z1779,(R Z3092 u188 188),Z722⟩,⟨(R u18 Z972 18),Z2044,Z3854,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R u63 Z2396 63),(R Z4029 u117 117)⟩,⟨(R u15 Z513 15),(R u126 Z1539 126),(R u63 Z2808 63),(R Z4144 u117 117)⟩,⟨(R u15 Z785 15),(R u98 Z1837 98),(R u126 (R u125 Z3211 125) 126),(R u15 Z785 15)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3913 u117 117),(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨Z307,Z1375,Z2511,(R Z4050 u93 93)⟩,⟨Z573,(R Z1627 u160 160),Z2901,Z573⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R u63 Z3246 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1153 u151 151),(R u98 Z2163 98),Z3933,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1213,(R u112 Z2254 112),Z3982⟩,⟨Z383,Z1424,(R (R Z2646 u119 119) u123 123),Z4077⟩,⟨(R u15 Z634 15),(R u98 Z1737 98),(R u63 Z3019 63),(R u15 Z634 15)⟩,⟨Z948,(R (R Z2008 u111 111) u119 119),Z3641,Z948⟩⟩,⟨⟨Z185,Z1233,(R (R Z2300 u61 61) u173 173),(R Z4012 u121 121)⟩,⟨(R u1 Z421 1),Z1444,Z2699,Z4120⟩,⟨(R (R u15 Z745 15) u143 143),Z1791,Z3111,(R (R u15 Z745 15) u143 143)⟩,⟨(R u82 Z1000 82),(R u112 Z2051 112),Z3895,(R u82 Z1000 82)⟩⟩,⟨⟨Z244,(R u82 Z1328 82),(R u63 (R u15 Z2402 15) 63),(R Z4034 u93 93)⟩,⟨Z522,(R u126 Z1545 126),(R u63 Z2817 63),Z4149⟩,⟨Z814,(R u98 Z1841 98),(R u126 Z3222 126),Z814⟩,⟨(R u82 Z1103 82),Z2117,Z3918,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R (R Z4055 u93 93) u109 109)⟩,⟨Z598,Z1643,(R (R Z2909 u119 119) u128 128),Z598⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),(R u63 Z3273 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1158,Z2190,(R Z3937 u121 121),Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1217,Z2259,(R Z3986 u93 93)⟩,⟨Z388,Z1428,Z2673,Z4103⟩,⟨Z705,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3029 63),Z705⟩,⟨Z960,Z2017,Z3765,Z960⟩⟩,⟨⟨(R Z191 u66 66),Z1260,(R u126 (R u112 Z2367 112) 126),(R Z4018 u93 93)⟩,⟨(R u65 Z446 65),(R (R Z1470 u61 61) u157 157),(R (R Z2726 u61 61) u181 181),(R Z4126 u109 109)⟩,⟨(R (R u15 Z749 15) u143 143),(R Z1796 u97 97),(R (R Z3118 u123 123) u128 128),(R (R u15 Z749 15) u143 143)⟩,⟨(R u82 Z1010 82),(R u112 Z2055 112),Z3901,(R u82 Z1010 82)⟩⟩,⟨⟨Z288,Z1341,(R u112 Z2479 112),(R Z4040 u109 109)⟩,⟨Z548,(R u63 Z1560 63),(R u63 Z2824 63),(R Z4155 u121 121)⟩,⟨(R u112 Z818 112),Z1866,(R u63 Z3234 63),(R u112 Z818 112)⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3923,(R u82 Z1114 82)⟩⟩,⟨⟨Z330,Z1394,(R u98 (R u82 Z2586 82) 98),(R (R Z4060 u93 93) u117 117)⟩,⟨Z610,(R Z1653 u95 95),(R (R Z2934 u61 61) u185 185),Z610⟩,⟨(R u82 Z902 82),(R u98 Z1950 98),Z3323,(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2196 u171 171),Z3944,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1224,(R u112 Z2266 112),(R Z3997 u109 109)⟩,⟨Z398,Z1433,Z2681,(R Z4109 u117 117)⟩,⟨Z718,Z1765,(R u63 Z3036 63),Z718⟩,⟨Z964,Z2040,Z3823,Z964⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1290 18),(R u126 (R u112 Z2371 112) 126),(R Z4024 u109 109)⟩,⟨Z501,Z1501,(R u126 Z2794 126),(R (R Z4130 u109 109) u121 121)⟩,⟨(R u15 Z779 15),(R u98 Z1826 98),(R Z3123 u128 128),(R u15 Z779 15)⟩,⟨Z1038,Z2070,Z3907,Z1038⟩⟩,⟨⟨(R Z298 u66 66),(R Z1363 u155 155),(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z4045 u117 117)⟩,⟨(R Z560 u79 79),(R u63 Z1571 63),Z2874,(R Z4160 u117 117)⟩,⟨(R u112 Z822 112),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3242 63),(R u112 Z822 112)⟩,⟨Z1126,(R u98 Z2157 98),Z3928,Z1126⟩⟩,⟨⟨Z345,Z1401,(R Z2616 u179 179),Z4067⟩,⟨Z615,(R (R Z1657 u95 95) u128 128),Z2969,Z615⟩,⟨(R u82 Z909 82),(R Z1982 u167 167),Z3488,(R u82 Z909 82)⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3950,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1210,Z2233,Z3957⟩,⟨(R Z378 u136 136),Z1414,(R Z2643 u119 119),(R Z4074 u117 117)⟩,⟨(R u15 Z621 15),(R u34 (R Z1729 u2 2) 34),Z3007,(R u15 Z621 15)⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3560,Z917⟩⟩,⟨⟨Z139,Z1229,Z2294,(R Z4008 u117 117)⟩,⟨Z404,Z1440,Z2695,Z4117⟩,⟨Z723,Z1780,(R Z3093 u188 188),Z723⟩,⟨(R u18 Z974 18),(R u112 Z2045 112),Z3857,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R u63 (R u15 Z2398 15) 63),Z4030⟩,⟨(R u15 Z517 15),Z1540,(R u63 Z2811 63),Z4146⟩,⟨Z789,(R u98 Z1838 98),(R u126 (R u125 Z3212 125) 126),Z789⟩,⟨Z1076,(R (R Z2112 u97 97) u109 109),Z3914,Z1076⟩⟩,⟨⟨(R u15 Z308 15),Z1381,(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z4051 u93 93)⟩,⟨Z585,(R Z1629 u160 160),Z2904,Z585⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1154 u151 151),Z2166,Z3934,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,(R u112 Z2255 112),Z3983⟩,⟨Z384,Z1425,Z2647,(R Z4083 u109 109)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1739 98),(R u63 Z3023 63),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z950,(R (R Z2009 u111 111) u119 119),Z3644,Z950⟩⟩,⟨⟨Z187,Z1234,(R (R Z2302 u61 61) u173 173),Z4013⟩,⟨(R u1 Z423 1),Z1446,(R (R Z2721 u61 61) u181 181),(R Z4121 u121 121)⟩,⟨(R (R u15 Z746 15) u143 143),Z1792,Z3112,(R (R u15 Z746 15) u143 143)⟩,⟨(R u82 Z1007 82),(R u112 Z2052 112),Z3896,(R u82 Z1007 82)⟩⟩,⟨⟨Z249,(R u82 Z1329 82),(R u112 Z2472 112),Z4035⟩,⟨(R u15 Z531 15),(R u126 Z1546 126),(R u63 Z2820 63),Z4150⟩,⟨Z815,Z1850,(R u126 Z3223 126),Z815⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3920,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1391 u123 123),(R u34 (R u18 Z2561 18) 34),(R Z4057 u93 93)⟩,⟨Z599,Z1644,(R (R Z2910 u119 119) u128 128),Z599⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),Z3317,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1161,(R Z2191 u171 171),Z3938,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1218,(R u112 Z2261 112),Z3988⟩,⟨Z389,Z1429,Z2678,(R Z4104 u109 109)⟩,⟨Z706,Z1746,(R u63 Z3030 63),Z706⟩,⟨Z961,Z2021,Z3795,Z961⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R u112 Z2368 112),Z4019⟩,⟨(R u65 Z447 65),(R (R Z1471 u61 61) u157 157),Z2753,(R Z4127 u109 109)⟩,⟨(R (R u15 Z750 15) u143 143),(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128),(R (R u15 Z750 15) u143 143)⟩,⟨(R u82 Z1011 82),(R u112 Z2057 112),(R Z3902 u93 93),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1343,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4042⟩,⟨Z554,(R u63 Z1562 63),(R u63 Z2826 63),Z4156⟩,⟨(R u112 Z819 112),Z1867,(R u63 Z3235 63),(R u112 Z819 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),(R Z3924 u93 93),(R u82 Z1115 82)⟩⟩,⟨⟨Z332,Z1395,(R u98 (R u82 Z2587 82) 98),(R Z4061 u93 93)⟩,⟨Z611,(R (R Z1654 u95 95) u128 128),(R (R Z2935 u61 61) u185 185),Z611⟩,⟨(R u82 Z903 82),Z1955,Z3325,(R u82 Z903 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2200,(R Z3945 u93 93),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1225,(R u112 Z2267 112),(R Z3998 u109 109)⟩,⟨Z399,Z1436,Z2682,Z4110⟩,⟨Z719,Z1772,(R u63 Z3037 63),Z719⟩,⟨Z965,Z2041,Z3847,Z965⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1299 18),(R u126 Z2374 126),Z4026⟩,⟨(R Z509 u66 66),Z1502,Z2795,(R Z4131 u109 109)⟩,⟨(R u15 Z780 15),(R u98 Z1827 98),(R u126 (R u125 Z3208 125) 126),(R u15 Z780 15)⟩,⟨Z1052,Z2076,(R Z3908 u109 109),Z1052⟩⟩,⟨⟨Z300,(R Z1364 u155 155),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4046⟩,⟨(R Z561 u79 79),(R u63 (R u15 Z1572 15) 63),Z2877,(R Z4162 u121 121)⟩,⟨(R u112 Z823 112),Z1905,(R u63 Z3243 63),(R u112 Z823 112)⟩,⟨Z1129,(R u98 Z2158 98),Z3929,Z1129⟩⟩,⟨⟨(R Z347 u79 79),Z1404,(R Z2620 u179 179),Z4068⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),(R Z2990 u62 62),Z616⟩,⟨(R u82 Z910 82),(R Z1983 u167 167),Z3493,(R u82 Z910 82)⟩,⟨Z1190,(R (R Z2219 u111 111) u123 123),(R Z3951 u109 109),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1211,(R u112 Z2250 112),(R Z3958 u121 121)⟩,⟨(R Z379 u136 136),Z1421,(R Z2644 u123 123),Z4075⟩,⟨(R u15 Z622 15),(R u98 Z1735 98),(R u126 Z3010 126),(R u15 Z622 15)⟩,⟨Z935,(R Z2006 u111 111),Z3613,Z935⟩⟩,⟨⟨Z159,Z1231,(R (R Z2297 u61 61) u173 173),Z4010⟩,⟨Z405,Z1441,Z2696,Z4118⟩,⟨(R u15 Z725 15),Z1789,(R Z3094 u188 188),(R u15 Z725 15)⟩,⟨(R u82 Z997 82),(R u112 Z2046 112),Z3866,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u63 Z2399 63),(R Z4031 u121 121)⟩,⟨(R u15 Z518 15),(R u126 Z1541 126),(R u63 Z2814 63),(R Z4147 u121 121)⟩,⟨Z791,(R u98 Z1839 98),(R u126 Z3220 126),Z791⟩,⟨(R u18 Z1081 18),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3915 u121 121),(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),(R Z4053 u93 93)⟩,⟨Z594,(R Z1630 u160 160),(R (R Z2906 u119 119) u128 128),Z594⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),(R u63 Z3269 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1155 u151 151),Z2170,(R Z3935 u117 117),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1215,(R u112 Z2256 112),Z3984⟩,⟨Z386,Z1426,Z2652,Z4091⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1740 98),(R u63 Z3024 63),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨Z951,(R (R Z2010 u111 111) u119 119),Z3703,Z951⟩⟩,⟨⟨(R Z188 u66 66),Z1235,Z2329,Z4014⟩,⟨(R u65 Z434 65),(R Z1468 u157 157),(R (R Z2722 u61 61) u181 181),Z4122⟩,⟨(R (R u15 Z747 15) u143 143),(R Z1794 u97 97),Z3113,(R (R u15 Z747 15) u143 143)⟩,⟨(R u82 Z1008 82),Z2053,Z3899,(R u82 Z1008 82)⟩⟩,⟨⟨Z261,(R u82 Z1331 82),(R u112 Z2474 112),Z4038⟩,⟨Z541,(R Z1547 u93 93),(R u63 Z2821 63),(R Z4153 u117 117)⟩,⟨(R u112 Z816 112),Z1852,(R (R u126 Z3229 126) u128 128),(R u112 Z816 112)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3921,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z4058 u93 93)⟩,⟨Z607,Z1646,(R Z2911 u128 128),Z607⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3318,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,(R Z2193 u171 171),Z3942,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1222,(R u112 Z2262 112),Z3994⟩,⟨Z392,Z1430,Z2679,Z4107⟩,⟨Z716,Z1752,(R u63 Z3031 63),Z716⟩,⟨Z962,Z2030,Z3800,Z962⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1283 u93 93) u121 121),(R u126 (R u112 Z2369 112) 126),Z4022⟩,⟨(R u65 Z452 65),(R (R Z1473 u61 61) u157 157),(R Z2779 u62 62),(R (R Z4128 u109 109) u117 117)⟩,⟨Z777,(R u34 Z1811 34),(R (R Z3120 u123 123) u128 128),Z777⟩,⟨(R u82 Z1012 82),Z2060,Z3903,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1351,(R u112 (R Z2483 u111 111) 112),Z4043⟩,⟨Z558,(R u63 (R u15 Z1563 15) 63),Z2859,(R Z4158 u117 117)⟩,⟨Z820,Z1882,(R u63 Z3236 63),Z820⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3925,(R u82 Z1119 82)⟩⟩,⟨⟨Z336,Z1399,Z2594,(R (R Z4062 u93 93) u121 121)⟩,⟨Z613,(R (R Z1655 u95 95) u128 128),(R (R Z2938 u61 61) u185 185),Z613⟩,⟨(R u82 Z906 82),Z1958,Z3327,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2205,Z3946,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1226,(R u112 Z2268 112),Z4004⟩,⟨Z400,Z1437,Z2690,(R Z4111 u121 121)⟩,⟨Z720,Z1777,Z3042,Z720⟩,⟨Z966,(R u112 Z2042 112),Z3848,Z966⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),(R u126 Z2375 126),Z4027⟩,⟨(R Z510 u66 66),Z1503,(R u126 Z2799 126),Z4141⟩,⟨(R u15 Z782 15),(R u98 Z1828 98),(R u126 (R u125 Z3209 125) 126),(R u15 Z782 15)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2088,Z3911,(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1366 u155 155),(R (R u112 Z2487 112) u128 128),(R Z4047 u121 121)⟩,⟨(R Z563 u79 79),(R u63 (R u15 Z1573 15) 63),Z2897,Z4163⟩,⟨(R Z824 u79 79),(R u34 Z1917 34),(R u63 Z3244 63),(R Z824 u79 79)⟩,⟨Z1148,(R u98 Z2160 98),(R Z3930 u109 109),Z1148⟩⟩,⟨⟨(R Z348 u79 79),Z1406,Z2630,(R Z4069 u109 109)⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),(R Z2991 u62 62),Z617⟩,⟨(R u82 Z912 82),(R Z1984 u167 167),Z3496,(R u82 Z912 82)⟩,⟨Z1191,(R (R Z2221 u111 111) u123 123),Z3954,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
