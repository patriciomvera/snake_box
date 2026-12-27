import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3408241) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 113813212455051) (lf 1080994218401956012)) (node (node (lf 25840603750411) (lf 100065759117336) (lf 25840603750411) (lf 25840603750411)) (lf 132503030833297) (lf 12470512450370236071954) (lf 1135043461982617780)) (node (node (lf 963870385950048390) (lf 14631067738) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279136297) (lf 120960977617098) (lf 8658067553)) (node (node (lf 6509813777) (lf 128655746220096) (lf 6509813777) (lf 6509813777)) (lf 35738222010417) (lf 128108608643271) (lf 3473729))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 7315628109) (lf 13577380161132188991568)) (node (node (lf 97316511015053) (lf 10469269532) (lf 97316511015053) (lf 97316511015053)) (lf 102816619602099) (lf 7852466261) (lf 113643749955258445145505848)) (node (node (lf 972878684850667656) (lf 102266258800686) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3350935)) (node (node (lf 417827) (lf 119860592590926) (lf 417827) (lf 417827)) (lf 696393) (lf 108807751456828358694338600) (lf 3408207))) (node (node (node (lf 900812294115631238) (lf 3383707) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 12322848423588720590862) (lf 111830139851395719213367346)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094074931) (lf 972895731106496662) (lf 8255332443)) (node (node (lf 120407060603019) (lf 12214362166) (lf 120407060603019) (lf 120407060603019)) (lf 94905178124558541550600218) (lf 6376087631) (lf 3227941)) (node (node (lf 56628003282983) (lf 14630559834) (lf 56628003282983) (lf 56628003282983)) (lf 127008023109831) (lf 13355992207901063921738) (lf 3244381))) (node (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 117108525703317) (lf 16241279006) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407757334) (lf 136903762026649) (lf 16980476124)) (node (node (lf 120956816408716) (lf 119859250413626) (lf 120956816408716) (lf 120956816408716)) (lf 68723839311917) (lf 133056612294818) (lf 3408183)) (node (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 14564335817) (lf 68726792478797) (lf 3539303)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 129207314800843) (lf 1974447)) (node (node (lf 43433863667727) (lf 113259898847256) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607889) (lf 133605361361107) (lf 7986896999)) (node (node (lf 119307280507029) (lf 15435874339) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023577) (lf 120410617757850) (lf 8658034753)) (node (node (lf 6509797401) (lf 138551351017536) (lf 6509797401) (lf 6509797401)) (lf 96718788228421268288241712) (lf 15504007335) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 13758980237) (lf 16175177961)) (node (node (lf 114910844559501) (lf 102265050841116) (lf 114910844559501) (lf 114910844559501)) (lf 133603213615283) (lf 14295916693) (lf 136904835801273)) (node (node (lf 50029859676187) (lf 14362722350) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184553) (lf 121510733389981) (lf 3514795)) (node (node (lf 1466531) (lf 128656685744206) (lf 1466531) (lf 1466531)) (lf 1745097) (lf 136904835915945) (lf 3539279))) (node (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (lf 11142112670088899674126) (lf 13893198023) (lf 134706483716275)) (node (node (lf 10403111059) (lf 12214255646) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 118211594469526) (lf 8255135803)) (node (node (lf 981870491076804746) (lf 12214599734) (lf 981870491076804746) (lf 981870491076804746)) (lf 12550815914) (lf 6510321753) (lf 3211559)) (node (node (lf 56628003266567) (lf 133055537627226) (lf 56628003266567) (lf 56628003266567)) (lf 1035941177416278150) (lf 15906726115) (lf 3440993))) (node (node (node (lf 112709673787531) (lf 9664503824) (lf 112709673787531) (lf 112709673787531)) (lf 62126769446929) (lf 114912858316945) (lf 112434676543674628493180980)) (node (node (lf 17044108140563) (lf 11678277678) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 1794139) (lf 1056887)) (node (node (lf 4228112411) (lf 128655343566906) (lf 4228112411) (lf 4228112411)) (lf 4362592315) (lf 958565) (lf 3211577)) (node (node (lf 3825606697) (lf 138553901154406) (lf 3825606697) (lf 3825606697)) (lf 15638012041) (lf 110016382146554406048989228) (lf 3359083)))) (node (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 1053955576194228362) (lf 1892559)) (node (node (lf 113809185431687) (lf 10201374744) (lf 113809185431687) (lf 113809185431687)) (lf 32439284441139) (lf 133605361344659) (lf 66528440393833)) (node (node (lf 101715094446217) (lf 16107044899) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974297) (lf 68725987057755) (lf 3162371)) (node (node (lf 4362280977) (lf 786499) (lf 4362280977) (lf 4362280977)) (lf 1581232) (lf 66528037642343) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 15906611405) (lf 132507057856721)) (node (node (lf 936845489248256140) (lf 119857237147676) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213598867) (lf 14832803989) (lf 1121530463204868280)) (node (node (lf 32437673615371) (lf 126455514972206) (lf 32437673615371) (lf 32437673615371)) (lf 9150418326558640242840) (lf 1135028616763703500) (lf 3244315)) (node (node (lf 1417379) (lf 138552290541646) (lf 1417379) (lf 1417379)) (lf 56630151028807) (lf 1080992019110232232) (lf 3211609))) (node (node (node (lf 9597722763) (lf 9663922192) (lf 9597722763) (lf 9597722763)) (lf 11745452199) (lf 1712209) (lf 134156727894194)) (node (node (lf 14161240211) (lf 13825064990) (lf 14161240211) (lf 14161240211)) (lf 12416622741) (lf 66526963769369) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 1859683) (lf 3408175)) (node (node (lf 100616656707719) (lf 15435874400) (lf 100616656707719) (lf 100616656707719)) (lf 5973286983) (lf 15772442827) (lf 3162467))) (node (node (node (lf 112710479126669) (lf 133050571571216) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 132505178579089) (lf 139104664576213)) (node (node (lf 100615582834835) (lf 12483584058) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135830) (lf 104576584825608357357961290) (lf 1007711)) (node (node (lf 2080612377) (lf 138550948364346) (lf 2080612377) (lf 2080612377)) (lf 4228341815) (lf 65427989127239) (lf 3391803)) (node (node (lf 12416524455) (lf 138554169589866) (lf 12416524455) (lf 12416524455)) (lf 58829174317131) (lf 132507057873101) (lf 3506539)))) (node (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 5436448843) (lf 1974385)) (node (node (lf 927837190414786694) (lf 133051108442136) (lf 927837190414786694) (lf 927837190414786694)) (lf 63225878470707) (lf 1089990970819895442) (lf 66528305946681)) (node (node (lf 828746454143238280) (lf 16643981347) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184567) (lf 68725987057741) (lf 3260675)) (node (node (lf 10625756967207180632080) (lf 16241279043) (lf 10625756967207180632080) (lf 10625756967207180632080)) (lf 614467) (lf 66527500754985) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 3473789) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 44535523139599) (lf 1990771)) (node (node (lf 3422740499) (lf 128653330300956) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 119311441748119) (lf 8389615723)) (node (node (lf 85231410240267290920763402) (lf 136351119769646) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064422427) (lf 1135028616360984732) (lf 3522847)) (node (node (lf 1482925) (lf 16242098290) (lf 1482925) (lf 1482925)) (lf 118211393167559) (lf 67627280851043) (lf 3440987))) (node (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 62127843434569) (lf 68727597867123)) (node (node (lf 86321931657363) (lf 827422) (lf 86321931657363) (lf 86321931657363)) (lf 65424767508531) (lf 119311441764505) (lf 139104664527069)) (node (node (lf 121506572181645) (lf 105565599039546) (lf 121506572181645) (lf 121506572181645)) (lf 33539064438813) (lf 106994141370980030466244642) (lf 3522863)) (node (node (lf 127005875298439) (lf 16643981408) (lf 127005875298439) (lf 127005875298439)) (lf 14027399367) (lf 1941613) (lf 3408231))) (node (node (node (lf 1171471) (lf 10200793112) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 1728595) (lf 1135043461982863572)) (node (node (lf 118209782161559) (lf 13825064995) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 121510733439179) (lf 778303)) (node (node (lf 2080579601) (lf 119859653066816) (lf 2080579601) (lf 2080579601)) (lf 4228309023) (lf 13208400238713586335782) (lf 3244349)) (node (node (lf 11879653513) (lf 136355683172466) (lf 11879653513) (lf 11879653513)) (lf 99739700883462732043010058) (lf 139104396091597) (lf 3309933))))) (node (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 129207314784459) (lf 1974507)) (node (node (lf 25840603750407) (lf 102264782405656) (lf 25840603750407) (lf 25840603750407)) (lf 106114751733905) (lf 120410953392339) (lf 8121147507)) (node (node (lf 1253401) (lf 786467) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 990912328639266970) (lf 8658067521)) (node (node (lf 6510092319) (lf 131954281152576) (lf 6510092319) (lf 6510092319)) (lf 4362575929) (lf 15638257863) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 14027432139) (lf 13577380161132188991536)) (node (node (lf 97316511015049) (lf 10940022812) (lf 97316511015049) (lf 97316511015049)) (lf 100617462112403) (lf 14564368595) (lf 136905641238745)) (node (node (lf 972878684850651272) (lf 105564793733166) (lf 972878684850651272) (lf 972878684850651272)) (lf 136902151184565) (lf 139103053766869) (lf 3416479)) (node (node (lf 811043) (lf 13825212494) (lf 811043) (lf 811043)) (lf 696397) (lf 108807751488355205353373736) (lf 3440975))) (node (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (lf 34637904994347) (lf 12322848423038629232654) (lf 111830139851395719213236274)) (node (node (lf 10403094675) (lf 286750) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 118761685926038) (lf 8255332411)) (node (node (lf 120409073885339) (lf 113261912113206) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124557991190806554) (lf 6376087583) (lf 3260709)) (node (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (lf 118211393151111) (lf 13355992207901063921706) (lf 3318163))) (node (node (node (lf 13624500363) (lf 14362476560) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 62128917192777) (lf 68727597867093)) (node (node (lf 954862087250813074) (lf 16643981342) (lf 954862087250813074) (lf 954862087250813074)) (lf 93696104730988573316399126) (lf 136903761928345) (lf 139104597410012)) (node (node (lf 120956816359564) (lf 12483035194) (lf 120956816359564) (lf 120956816359564)) (lf 68723570810909) (lf 827491) (lf 3424567)) (node (node (lf 3288670247) (lf 131956831289446) (lf 3288670247) (lf 3288670247)) (lf 15638077641) (lf 68726792478765) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 120410416439435) (lf 1925351)) (node (node (lf 96216999387275) (lf 14362542104) (lf 96216999387275) (lf 96216999387275)) (lf 8855301943827497320616) (lf 133605361377491) (lf 7986896951)) (node (node (lf 101715094462601) (lf 15436374118) (lf 101715094462601) (lf 101715094462601)) (lf 94298575369917379513745432) (lf 1810525) (lf 8657969249)) (node (node (lf 4362313745) (lf 13825065027) (lf 4362313745) (lf 4362313745)) (lf 12953518256) (lf 127008828350631) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 14832771277) (lf 16175177937)) (node (node (lf 114910844559497) (lf 105563585773596) (lf 114910844559497) (lf 114910844559497)) (lf 102816619585683) (lf 14832836821) (lf 136905574121688)) (node (node (lf 50031738724379) (lf 119858445107246) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184537) (lf 139103053766813) (lf 3547567)) (node (node (lf 1859747) (lf 131955220676686) (lf 1859747) (lf 1859747)) (lf 1745101) (lf 136905372803273) (lf 3162451))) (node (node (node (lf 5033287691) (lf 3539327) (lf 5033287691) (lf 5033287691)) (lf 11142112670088899641358) (lf 13893197967) (lf 134706483585203)) (node (node (lf 12013723795) (lf 12482723870) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 1777753) (lf 2072701)) (node (node (lf 981886983818403986) (lf 12214640694) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550815898) (lf 6510321745) (lf 3244331)) (node (node (lf 56628540137479) (lf 136354072559706) (lf 56628540137479) (lf 56628540137479)) (lf 1035945575462789254) (lf 15906726059) (lf 3473761))) (node (node (node (lf 95118293049483) (lf 126453501706256) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783085) (lf 132505178595529) (lf 139104933028083)) (node (node (lf 30238650343447) (lf 12214255651) (lf 30238650343447) (lf 30238650343447)) (lf 100617327796375) (lf 51133398278219) (lf 1056863)) (node (node (lf 2080563215) (lf 131953878499386) (lf 2080563215) (lf 2080563215)) (lf 4362592311) (lf 1892455) (lf 3277113)) (node (node (lf 7046832169) (lf 131957099724906) (lf 7046832169) (lf 7046832169)) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 3391851)))) (node (node (node (node (lf 2617368583) (lf 3473779) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 1053962173263995018) (lf 1892527)) (node (node (lf 113811198713999) (lf 126454038577176) (lf 113811198713999) (lf 113811198713999)) (lf 63225878454323) (lf 1089990970954121427) (lf 66528440393817)) (node (node (lf 119307280490633) (lf 16107462768) (lf 119307280490633) (lf 119307280490633)) (lf 136901614297269) (lf 53332555816989) (lf 3187075)) (node (node (lf 6509764625) (lf 15435874371) (lf 6509764625) (lf 6509764625)) (lf 12953518256) (lf 62129454243913) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 14832738445) (lf 132507057856689)) (node (node (lf 936845489248256136) (lf 10469769244) (lf 936845489248256136) (lf 936845489248256136)) (lf 6863008549520194945170) (lf 16443416725) (lf 136904768684216)) (node (node (lf 50029859659787) (lf 128654538260526) (lf 50029859659787) (lf 50029859659787)) (lf 9150449853405299277976) (lf 995415378645057692) (lf 3359007)) (node (node (lf 1482915) (lf 1753184) (lf 1482915) (lf 1482915)) (lf 56630151012359) (lf 1117020816129196200) (lf 3342681))) (node (node (node (lf 10403029131) (lf 9663963152) (lf 10403029131) (lf 10403029131)) (lf 11745452175) (lf 53331750412365) (lf 134156727763122)) (node (node (lf 14161436819) (lf 1753118) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 12691792317210304249880) (lf 114852675792889672658419772)) (node (node (lf 86322065875085) (lf 133053121708086) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311931) (lf 63229100089443) (lf 3440943)) (node (node (lf 127005875314855) (lf 15704342624) (lf 127005875314855) (lf 127005875314855)) (lf 7047028807) (lf 15772442795) (lf 3309923))) (node (node (node (lf 112711552966797) (lf 136349106503696) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 132505178546321) (lf 139104664576181)) (node (node (lf 118207768879251) (lf 12885426211) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 104576584825608357357961242) (lf 1007679)) (node (node (lf 2080612369) (lf 12885450816) (lf 2080612369) (lf 2080612369)) (lf 4228341807) (lf 65427989127207) (lf 3473723)) (node (node (lf 11342766217) (lf 133057014022256) (lf 11342766217) (lf 11342766217)) (lf 58829979639883) (lf 139104127639757) (lf 3539307)))) (node (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 7315497035) (lf 70926084186217)) (node (node (lf 927837190347636870) (lf 136349643374616) (lf 927837190347636870) (lf 927837190347636870)) (lf 63225610002451) (lf 1744981) (lf 113643749955258445950943320)) (node (node (lf 972861642219094152) (lf 16644333688) (lf 972861642219094152) (lf 972861642219094152)) (lf 101717107875993) (lf 68725987057693) (lf 3285391)) (node (node (lf 1335331) (lf 16643981379) (lf 1335331) (lf 1335331)) (lf 680003) (lf 66528037642313) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 43435743043599) (lf 67627817787491)) (node (node (lf 5570224147) (lf 131951865233436) (lf 5570224147) (lf 5570224147)) (lf 8929061901273685835922) (lf 119311441649815) (lf 8389615707)) (node (node (lf 102814874558611) (lf 138550143057966) (lf 102814874558611) (lf 102814874558611)) (lf 32439015923739) (lf 6510338139) (lf 3277089)) (node (node (lf 98967590600866) (lf 16644751480) (lf 98967590600866) (lf 98967590600866)) (lf 113812943986823) (lf 59930565173323) (lf 3473755))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 62125695688749) (lf 62128917192783) (lf 66528306159701)) (node (node (lf 117108257235091) (lf 15435874334) (lf 117108257235091) (lf 117108257235091)) (lf 65424633258007) (lf 136903762043081) (lf 139104597410012)) (node (node (lf 86321998758028) (lf 12482797626) (lf 86321998758028) (lf 86321998758028)) (lf 68723570860077) (lf 133606435250403) (lf 3162419)) (node (node (lf 6715398561535624495238) (lf 16912449632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14564270279) (lf 68727060930667) (lf 3424615))) (node (node (node (lf 25840603766799) (lf 10200834072) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849681) (lf 63228026200147) (lf 1135043461982863540)) (node (node (lf 118209782145171) (lf 13825761358) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 121510733439131) (lf 14093889000144529768510)) (node (node (lf 4362330137) (lf 12885688384) (lf 4362330137) (lf 4362330137)) (lf 4228243487) (lf 13208400238713586106406) (lf 3309885)) (node (node (lf 15637815465) (lf 138554706460786) (lf 15637815465) (lf 15637815465)) (lf 99740291179273090748661770) (lf 139104396091565) (lf 3342701))))) (node (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 120410282221707) (lf 1974503)) (node (node (lf 43432789794823) (lf 105563317338136) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607913) (lf 133605092925651) (lf 8121147495)) (node (node (lf 84122774184073) (lf 1335392) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 120960977617050) (lf 8658034801)) (node (node (lf 1946361873) (lf 133053792796736) (lf 1946361873) (lf 1946361873)) (lf 4362575921) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14832738507) (lf 13577380161132188794928)) (node (node (lf 97316510998665) (lf 95667980976156) (lf 97316510998665) (lf 97316510998665)) (lf 133602945179827) (lf 14832804051) (lf 136905641238713)) (node (node (lf 1269787) (lf 11677491246) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 121510733455517) (lf 3449251)) (node (node (lf 1368227) (lf 13825253454) (lf 1368227) (lf 1368227)) (lf 11953940565911115726914) (lf 136905372803303) (lf 3457359))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 900812294652559497) (lf 900812294652559497)) (lf 25841409253391) (lf 114912858300615) (lf 111830139851395168316571698)) (node (node (lf 12013707411) (lf 1335326) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 972895731106496662) (lf 8255266907)) (node (node (lf 120409073868947) (lf 14362787894) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 6375989279) (lf 3309861)) (node (node (lf 30239724199943) (lf 128657491050586) (lf 30239724199943) (lf 30239724199943)) (lf 127008023044231) (lf 13355992207901063725098) (lf 3375457))) (node (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 62128917192721) (lf 68727597867061)) (node (node (lf 954862087519248530) (lf 16912449566) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 1117012018962530504) (lf 139104597410012)) (node (node (lf 2080595991) (lf 12483076154) (lf 2080595991) (lf 2080595991)) (lf 95507501207548606221221916) (lf 860261) (lf 3473719)) (node (node (lf 3825541159) (lf 133056342933606) (lf 3825541159) (lf 3825541159)) (lf 15638143177) (lf 68727060930637) (lf 3309929)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 129207314768011) (lf 1925327)) (node (node (lf 113809185431691) (lf 119856968712216) (lf 113809185431691) (lf 113809185431691)) (lf 8855234388183685070992) (lf 120410953375891) (lf 7986798647)) (node (node (lf 119307280507017) (lf 15704342563) (lf 119307280507017) (lf 119307280507017)) (lf 94300641436780481642561560) (lf 53332555817045) (lf 8657969217)) (node (node (lf 6509797393) (lf 1753155) (lf 6509797393) (lf 6509797393)) (lf 12953518256) (lf 1044962122311188646) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 15906513101) (lf 16175177905)) (node (node (lf 792713258540826760) (lf 10469531676) (lf 792713258540826760) (lf 792713258540826760)) (lf 133603213631667) (lf 16443449557) (lf 136905574121656)) (node (node (lf 32437673615379) (lf 11677728814) (lf 32437673615379) (lf 32437673615379)) (lf 136901614182553) (lf 139103053717661) (lf 3383707)) (node (node (lf 10773348927599370633250) (lf 133054732320846) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 14228750536) (lf 136905372803241) (lf 3277139))) (node (node (node (lf 2885902347) (lf 83572547584016) (lf 2885902347) (lf 2885902347)) (lf 11142112669538808283150) (lf 13893165199) (lf 133605898215603)) (node (node (lf 14161207443) (lf 12885426206) (lf 14161207443) (lf 14161207443)) (lf 12148170901) (lf 66526963769429) (lf 68727329366109)) (node (node (lf 981886983818403978) (lf 126456051843126) (lf 981886983818403978) (lf 981886983818403978)) (lf 12550750362) (lf 6510288977) (lf 3326251)) (node (node (lf 88858040197222780681601030) (lf 138553095848026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1646665) (lf 130307900334283) (lf 3490145))) (node (node (node (lf 112710479093899) (lf 128652524994576) (lf 112710479093899) (lf 112710479093899)) (lf 97318524526737) (lf 114912858284177) (lf 136905641320661)) (node (node (lf 30238650327059) (lf 12215148598) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 51133398278171) (lf 1056831)) (node (node (lf 17044242358287) (lf 133053390143546) (lf 17044242358287) (lf 17044242358287)) (lf 4362592303) (lf 57731273482311) (lf 3309881)) (node (node (lf 7046897705) (lf 133056611369066) (lf 7046897705) (lf 7046897705)) (lf 1663051) (lf 110016824881924623227781164) (lf 3441003)))) (node (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 1053962173398212746) (lf 1695919)) (node (node (lf 783705509597364358) (lf 128653061865496) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225475784723) (lf 981902380739747986) (lf 66528440295513)) (node (node (lf 119309428007061) (lf 16241279011) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719529) (lf 68725718605853) (lf 3195139)) (node (node (lf 6510092313) (lf 15704342595) (lf 6510092313) (lf 6510092313)) (lf 12953518256) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (lf 15906218155) (lf 8707854109071898132620) (lf 132507057660081)) (node (node (lf 936845489248239752) (lf 10469810204) (lf 936845489248239752) (lf 936845489248239752)) (lf 8929061901273753084066) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (node (lf 50031738740763) (lf 131953073193006) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 1135028616763703452) (lf 3408159)) (node (node (lf 1417385) (lf 15436791910) (lf 1417385) (lf 1417385)) (lf 12027628456416746422278) (lf 1117024664621220008) (lf 3359067))) (node (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (lf 11745419407) (lf 62127843434573) (lf 133605831098546)) (node (node (lf 7748434236364146507923) (lf 14630469662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1098979476296319124) (lf 12691900403601361141784) (lf 114852675792889672658288700)) (node (node (lf 121506572230805) (lf 136351656640566) (lf 121506572230805) (lf 121506572230805)) (lf 33539064504349) (lf 106993846205060452603936802) (lf 3457327)) (node (node (lf 100617059360903) (lf 16107044960) (lf 100617059360903) (lf 100617059360903)) (lf 5973352521) (lf 129207851638955) (lf 3342691))) (node (node (node (lf 918828891648401546) (lf 138548129792016) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 1080978823360118984) (lf 139104933028053)) (node (node (lf 100615582834823) (lf 12886237248) (lf 100615582834823) (lf 100615582834823)) (lf 101167352037526) (lf 104576584825608357357895706) (lf 974943)) (node (node (lf 4362330141) (lf 113262583201856) (lf 4362330141) (lf 4362330141)) (lf 4228341791) (lf 65427854876743) (lf 3506491)) (node (node (lf 15637749927) (lf 136355548954736) (lf 15637749927) (lf 15637749927)) (lf 50033081278475) (lf 139104127639725) (lf 3178861)))) (node (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 6241787981) (lf 62129722695761)) (node (node (lf 5435957263) (lf 138548666662936) (lf 5435957263) (lf 5435957263)) (lf 92487031301390908245950482) (lf 5973385299) (lf 113643749955258445950943288)) (node (node (lf 972878684850667668) (lf 16912769148) (lf 972878684850667668) (lf 972878684850667668)) (lf 136901614297257) (lf 68725718556701) (lf 3293443)) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (lf 811075) (lf 66528037642281) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907596) (lf 12322848423588720623686) (lf 64329148555347)) (node (node (lf 5570256915) (lf 133051376877596) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 118211661586583) (lf 8389615675)) (node (node (lf 120407060603027) (lf 102266795671606) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 6510338127) (lf 3178789)) (node (node (lf 1368103) (lf 16913186940) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 59930565173291) (lf 3490139))) (node (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 53331750412305) (lf 66528306159669)) (node (node (lf 99516339626131) (lf 15704342558) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730989123407855654) (lf 119311441666201) (lf 16980541676)) (node (node (lf 990878240020267148) (lf 113262180548666) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570860061) (lf 128658297348258) (lf 3277107)) (node (node (lf 8486285992611741450374) (lf 15704342629) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15638012103) (lf 62129722712141) (lf 3457383))) (node (node (node (lf 43432789811215) (lf 10939990040) (lf 43432789811215) (lf 43432789811215)) (lf 106114751766673) (lf 63228026183699) (lf 1117027414004367540)) (node (node (lf 118209782145159) (lf 1753251) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558553) (lf 121510733373595) (lf 8658067577)) (node (node (lf 6509813785) (lf 12885729344) (lf 6509813785) (lf 6509813785)) (lf 1581121) (lf 13208400238163494748198) (lf 3350935)) (node (node (lf 12416524425) (lf 138555109113976) (lf 12416524425) (lf 12416524425)) (lf 99740291233316286277107722) (lf 139104127393965) (lf 3285391))))) (node (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 129206375243915) (lf 1974479)) (node (node (lf 43433863536647) (lf 10201096216) (lf 43433863536647) (lf 43433863536647)) (lf 132503030800529) (lf 118211795902611) (lf 8121147447)) (node (node (lf 101715094462613) (lf 1335397) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023593) (lf 120960977551514) (lf 8658034785)) (node (node (lf 4362313753) (lf 136352327729216) (lf 4362313753) (lf 4362313753)) (lf 4362543153) (lf 15504007367) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 15906480331) (lf 13577380161131920359472)) (node (node (lf 114908697043081) (lf 100066027552796) (lf 114908697043081) (lf 114908697043081)) (lf 102816485367955) (lf 16443416787) (lf 136905641107641)) (node (node (lf 32437673631771) (lf 113261375242286) (lf 32437673631771) (lf 32437673631771)) (lf 106115288604825) (lf 139103053766861) (lf 3482023)) (node (node (lf 1400995) (lf 126457662455886) (lf 1400995) (lf 1400995)) (lf 1679561) (lf 136904835915977) (lf 3490127))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (lf 11142112670088899674150) (lf 14027448519) (lf 134706483716307)) (node (node (lf 14161191059) (lf 11677319198) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 118761685827734) (lf 8255266875)) (node (node (lf 120409073868939) (lf 119858981978166) (lf 120409073868939) (lf 120409073868939)) (lf 102816283967642) (lf 53332690018385) (lf 3326245)) (node (node (lf 56628540203047) (lf 131956025983066) (lf 56628540203047) (lf 56628540203047)) (lf 963883583378350214) (lf 13355992207350703931434) (lf 3408225))) (node (node (node (lf 86321394720907) (lf 9664462864) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 132505178595533) (lf 112434528969722038816768052)) (node (node (lf 1237015) (lf 11677319203) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 1117012018828214424) (lf 1056891)) (node (node (lf 2080595983) (lf 126456320278586) (lf 2080595983) (lf 2080595983)) (lf 95509714830349899516968988) (lf 893029) (lf 3522871)) (node (node (lf 7046766631) (lf 136354877866086) (lf 7046766631) (lf 7046766631)) (lf 14564270217) (lf 68727060930605) (lf 3342697)))) (node (node (node (node (lf 89070240874630) (lf 3391859) (lf 89070240874630) (lf 89070240874630)) (lf 58827831894059) (lf 981897982156300426) (lf 1925295)) (node (node (lf 96216999387271) (lf 10201333784) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 133605092909203) (lf 2039929)) (node (node (lf 119309428007063) (lf 15704809578) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719541) (lf 53332555817037) (lf 8657838145)) (node (node (lf 6510092317) (lf 14630469699) (lf 6510092317) (lf 6510092317)) (lf 1581240) (lf 1908841) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 14027432077) (lf 16175145137)) (node (node (lf 936828446616682632) (lf 113260167282716) (lf 936828446616682632) (lf 936828446616682632)) (lf 133602945163411) (lf 16443482325) (lf 136905573990584)) (node (node (lf 50029859659795) (lf 11677769774) (lf 50029859659795) (lf 50029859659795)) (lf 7084382990303170461848) (lf 139103053652125) (lf 3490067)) (node (node (lf 1384611) (lf 136353267253326) (lf 1384611) (lf 1384611)) (lf 1630279) (lf 136904835670185) (lf 3342675))) (node (node (node (lf 5033385995) (lf 85771570872336) (lf 5033385995) (lf 5033385995)) (lf 11879702699) (lf 936862535504150670) (lf 134156727894226)) (node (node (lf 12013756563) (lf 548894) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 66526963769417) (lf 68727329366077)) (node (node (lf 981886983751221386) (lf 128655075131446) (lf 981886983751221386) (lf 981886983751221386)) (lf 102816283967642) (lf 106390194929471084095537232) (lf 3359023)) (node (node (lf 100617059377319) (lf 827488) (lf 100617059377319) (lf 100617059377319)) (lf 5436416071) (lf 130307900334251) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 132505178595473) (lf 136905641320629)) (node (node (lf 30238650327047) (lf 12482723875) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135846) (lf 50033349713947) (lf 1007735)) (node (node (lf 86441664369572064459407374) (lf 136351925076026) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4362592287) (lf 57731273482279) (lf 3359035)) (node (node (lf 11879653543) (lf 136355146301546) (lf 11879653543) (lf 11879653543)) (lf 50033081294923) (lf 139104396091627) (lf 3457387)))) (node (node (node (node (lf 2617434119) (lf 3539315) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 1679437) (lf 1080992568866095278)) (node (node (lf 927837190414786698) (lf 131951596797976) (lf 927837190414786698) (lf 927837190414786698)) (lf 32439284424723) (lf 1089988771796639890) (lf 66528306077785)) (node (node (lf 119309428007049) (lf 16241680498) (lf 119309428007049) (lf 119309428007049)) (lf 106115288719513) (lf 68725987057749) (lf 3227907)) (node (node (lf 6510092305) (lf 16107044931) (lf 6510092305) (lf 6510092305)) (lf 581699) (lf 66527500755017) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 1695823) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 119311441748167) (lf 8389615731)) (node (node (lf 50031738707987) (lf 133052584837166) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487979) (lf 1135028616763637916) (lf 3490079)) (node (node (lf 1482921) (lf 16107880560) (lf 1482921) (lf 1482921)) (lf 12027736542807803314182) (lf 1925227) (lf 3391835))) (node (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 53331750412361) (lf 2007157)) (node (node (lf 46731190542357) (lf 786462) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 136903762043093) (lf 114852675792889672121417788)) (node (node (lf 121506572230797) (lf 138550679928886) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860085) (lf 106994141352965631956762658) (lf 3506479)) (node (node (lf 127005875364007) (lf 16241279072) (lf 127005875364007) (lf 127005875364007)) (lf 7047159881) (lf 1062978719843958954) (lf 3359079))) (node (node (node (lf 918828892453707914) (lf 85772107743256) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783057) (lf 1080978823225868432) (lf 139104933028021)) (node (node (lf 118207768879239) (lf 1335363) (lf 118207768879239) (lf 118207768879239)) (lf 100617260679318) (lf 104576584825607806998102042) (lf 974911)) (node (node (lf 6509813789) (lf 14362869824) (lf 6509813789) (lf 6509813789)) (lf 4228309039) (lf 13208400238713586335814) (lf 3522875)) (node (node (lf 12416589993) (lf 138554572243056) (lf 12416589993) (lf 12416589993)) (lf 58829979607051) (lf 130307900154029) (lf 3244397)))) (node (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 7315529805) (lf 62129722695729)) (node (node (lf 5436219409) (lf 10469228572) (lf 5436219409) (lf 5436219409)) (lf 92487031319405306755432466) (lf 7852433491) (lf 113643749955258445950812216)) (node (node (lf 7969822186296669536392) (lf 100067235512366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 68725718491165) (lf 3326211)) (node (node (lf 352291) (lf 14362984526) (lf 352291) (lf 352291)) (lf 630857) (lf 108807456308923179341512744) (lf 3359055))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 12322848423588720623630) (lf 111830139851395719213367378)) (node (node (lf 5570453523) (lf 136349911810076) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 118761685926086) (lf 8255332459)) (node (node (lf 102814874558603) (lf 105565330604086) (lf 102814874558603) (lf 102814874558603)) (lf 94905178124558541550665754) (lf 6510338079) (lf 3195173)) (node (node (lf 30239724216359) (lf 14630518874) (lf 30239724216359) (lf 30239724216359)) (lf 118210990497927) (lf 67627280851019) (lf 3539291))) (node (node (node (lf 11476885643) (lf 9664225296) (lf 11476885643) (lf 11476885643)) (lf 62125695688745) (lf 62127843434513) (lf 68727329415253)) (node (node (lf 99516339658901) (lf 16107044894) (lf 99516339658901) (lf 99516339658901)) (lf 93696104730989123407855638) (lf 136903762043033) (lf 16980541660)) (node (node (lf 120956816408724) (lf 14362820666) (lf 120956816408724) (lf 120956816408724)) (lf 68723839311925) (lf 133056343859362) (lf 3359031)) (node (node (lf 8486322021408760414342) (lf 16107044965) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13490512009) (lf 62129722712109) (lf 3506535))) (node (node (node (lf 43433863553039) (lf 95667712540696) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607917) (lf 12470404363979179180050) (lf 1135041812513849524)) (node (node (lf 819738705199775878) (lf 14630469667) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023607) (lf 120410684874907) (lf 8658067569)) (node (node (lf 4362330129) (lf 126456722931776) (lf 4362330129) (lf 4362330129)) (lf 35738356228145) (lf 15638257891) (lf 3375425)) (node (lf 15637881001) (lf 120410416455883) (lf 1135039063399415980) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b24ffc48b097d 0x17aa500c86704c6 0x14f421e4a038ace 0xe742bb4a0588b6) (w 0x68c2bc4a07872e 0xf841d64a09833a 0x283634285769417 0x1f5a507c07b0491)) (q (w 0x60c46f4a119082 0x1cca50ac9d51427 0x60c46d47339082 0x28664138752942f) (w 0x16444ec4a1b8fb6 0x13444494a1d93a2 0x28860c188e2943f 0x1f7434e87271051))) (q (q (w 0x1e0e39587829447 0x287e4f38a1f13a1 0x200a512c8271049 0x139a513c825104e) (w 0x13741d64a2987c2 0x1d3e420874e9457 0x28b61b6836b123d 0x28be41288270f91)) (q (w 0x28c62c886850d35 0x28ce396883f0df5 0x1f1251ac8411041 0x210441f4a379082) (w 0x15dc50888209473 0x28ee34285911462 0x21aa51ec8410edd 0x214251fc9e308ca)))) (q (q (q (w 0x1f72520c8df08ca 0x29162be8a438e4e 0x1bec51cca391041 0x29263428a479462) (w 0x234a51aca350ebd 0x10242804a4b8306 0x288e5118578949b 0x2252527c18311b9)) (q (w 0xbe41784a51832a 0x29562118a0a94a7 0x20fc52bc8410ffd 0x11a423683ac94b3) (w 0x1ce6395873894b7 0x1d0452ec81f0fed 0x29743c54a5f8bd6 0x91a52ec3a50bd6))) (q (q (w 0x75417a4a61838e 0x1d3c3ff4a6381ea 0x299e42486fa94cb 0x2332534c3731245) (w 0x131a535c93f06f2 0x1b1c4b04a6d81ee 0x1a144da4a6f8d8a 0x1a1c4a24a719376)) (q (w 0x1a1c4a649bb9376 0x1a344f34a738d0a 0x2352539ca7312aa 0x235a53ac53b0a7e) (w 0x29d653a89bf0a86 0x232c53bc20f0491 0x5fc4334a79918e 0xda44904a7b8306))))) (q (q (q (q (w 0xf044354a7d86da 0xac40074a7f90c6 0x20bc3ad4a818352 0xa760d6829d0e7a) (w 0xe223adc2ff05b9 0xb4c3404a8386a6 0x19941ab86d2950b 0x16743114a878dfa)) (q (w 0xf842634a8984be 0x295c3eb4a8b87b2 0x2a3e16582b2951b 0x1aca548c2350db9) (w 0xc840dd4a9389be 0x2a5e47e800e952b 0x1f3254cc31b0231 0x201c3d24a9b8f9e))) (q (q (w 0x2a7614283928f4b 0x235c54fc70f1199 0x2214387888e9543 0x1e9e3e787a69547) (w 0x1c943b14aa58eae 0x2aa61b888ca954f 0x2aae09e8141001d 0x1f14556c8410f69)) (q (w 0x258435d8970955f 0x1dd639487749563 0x1ef2559c8370ee1 0x1c3c4b147758eea) (w 0x1c0c4ed4ab592b2 0x26fc3878978956f 0x23c455589609573 0x2406480800e9557)))) (q (q (q (w 0x2aac0a1813b027e 0x2aee55688329557 0x3a55ec91d001d 0x241400748f591ea) (w 0x23c6478800e957f 0x1d1c1d287210f21 0x211642286fa9583 0x1b84561c2390721)) (q (w 0x2a561938a94958b 0x2b1e29383ff0a0d 0x1d52515c4d91455 0xbe41704ac98e4e) (w 0x534004814a9597 0x25d430a89228297 0x2b36420875e829b 0xcfa51aca3505c1))) (q (q (w 0x1cac4054acf851e 0x1a1c4a14ad18c4e 0xdd44664ad3935e 0x1d4c1254ad586d2) (w 0x23b6476800e95af 0x1d5456cc807108d 0x2b6e12587558df6 0xe4256ec72b0eb1)) (q (w 0x149c1d64adf84d6 0x2b8e41b883495c3 0x1aba394c7290e6d 0x7d40dd473789be) (w 0x25ec17f89d895cb 0x20c439f4ae79292 0x6ea574c1ad0ed2 0x1adc36a4aeb84d6)))))) (q (q (q (q (q (w 0xa7c38d875c95db 0x23f40dd429f8e86 0x1d763c383a48e37 0x2a540d381a90691) (w 0x247648e81ba91fb 0x2a5648f8379118d 0x2a541bd83771191 0x2bc634388e295df)) (q (w 0x1c843a34af39192 0xdac4644721835a 0x2bd633586ae8e8f 0x2b92575c27115d5) (w 0x69435786b30cde 0x2bde24684c295cb 0x2be60d281a905ed 0x261257dc3771245))) (q (q (w 0x261a57ec9870d06 0x276257fc93f0d0e 0x6b2580c9490d0e 0x2acc3b04a5f94be) (w 0x2c1633586509607 0x1f14583c8410f3d 0x2c2e41b87b69613 0x2c3638186fd130d)) (q (w 0x261a587c66b0d55 0x2762588c7050e1a 0x238a589c7010dfa 0x276258ac8d70e0e) (w 0x261a58bc7050e16 0x276258cc97b0e0e 0x2c6658c870f0e12 0x2c6e4a4870712a9)))) (q (q (q (w 0x24144968aeb0721 0x286650c876295d7 0x271258ec27f0721 0x29be53789690d92) (w 0x2c7e46383751241 0x2c7c1bd83731195 0x2c8e41387a29643 0x2c964938545118d)) (q (w 0x231a593c40b0a01 0x248a594c8cd06da 0x2ca6594836f06f6 0x189a595c5910af5) (w 0x23a40074b2d951a 0x2be657c800e965f 0x30c258815501c9 0x23ee47d800e9663))) (q (q (w 0x2cce4d9853f11a5 0x2cd64e8853f11b5 0x2cde470855311b9 0x275c59cc55313a5) (w 0x231259dcb370a7e 0x279a482c9050a7e 0x130a59ec9d10e0e 0x77259fc4d9090e)) (q (w 0x1c1c4fa41dd834a 0xd2258bcb1713aa 0xaac1784b418542 0x1c9c4024b4381e2) (w 0x276c28a89be968b 0xeac23b4b479166 0x21043f444778752 0xd025a5c8211693))))) (q (q (q (q (w 0xcc25a6c35d041e 0x188a5a7c1b50372 0x209c4084b5194ca 0x15402d80ac96a7) (w 0x2d5e52b87e896ab 0xc2406c8411019 0x20343ff4b598786 0x203c41b876096b7)) (q (w 0x2d7e0ff83ea96bb 0xd2a5b0c8210d41 0x20bc3884b638596 0x6b4000873d16cb) (w 0x2da60b9886696cf 0x1a7a5b5c65b0d3d 0x19644714b6d89a2 0x2dc641b880e96df))) (q (q (w 0x19045b9c80d1041 0x203c41b87d896eb 0x2dbe5b788e496ef 0x25bcc28f05d9) (w 0x1712388c7130e22 0x2b8c40047138fd2 0x1c4e39687128fd3 0x226a5bdc8370ea1)) (q (w 0x24e25bec2fd05fe 0x248a5bfc96f041e 0x223a5c0c91f05fe 0x62444f4b8382e2) (w 0x2e1e1d784c0970b 0x1be437882990685 0x1cae39587769713 0x15f23bbc30316d9)))) (q (q (q (w 0x6ac2af4b6d838e 0x2e2e1a989748abf 0x258a51eca3d1065 0x98c3134b8d869e) (w 0x2e463758b8f88ca 0x1e7a5c9c5910d41 0x1c9c3c0479f94ae 0x14f429f88d08f03)) (q (w 0x268c2a288d694af 0x29d4204854594ae 0x295e32b86da8813 0x258a3c0c7811009) (w 0x17bc36d4b958532 0x21e429f888e972f 0x2e6e17f88cc9733 0x2e764a4853f1191))) (q (q (w 0x1404570c52315c1 0x28045a88248973f 0x2d4637c86eb125a 0x2e860a2848d0a11) (w 0x19f2482c905001d 0x63c4664ba3895a 0x2e9e0b888b2974b 0x2ea651580f30981)) (q (w 0x21425d5c58f07d5 0x219a5d6c89f031a 0x2dec4074baf82f2 0x18fc2ec8a56901f) (w 0x2ece27d834c9763 0x2ed642881971199 0x231a5dbcbaf11ad 0x1b7a5dcc92d0a7e))))))) (q (q (q (q (q (q (w 0x5142824bbb8cae 0x2efe1dc8ae0977b 0x2f064e9853f11b9 0x1dcc5e1c8070fdd) (w 0x2f1e10785c4978b 0x2f262e28bc50681 0x1d845e5c8370fd5 0x2f3e32b86dc979b)) (q (w 0x2f161a08bc50b85 0x18025e8c3150719 0x176437046358c6a 0x204441387ec97a7) (w 0xcf2408c63f0b82 0x29941244bd58e56 0x1fae5bd87ea97af 0x1b825bdc1c705b9))) (q (q (w 0x20bc3d54bd9895e 0x1e5a5edc7870f57 0x9643124797905e 0x1bd43758b9297bb) (w 0x2f7e2ed86d69727 0x261a5f0c6810ca1 0x122c2844be38606 0x2f9e2ed862497cb)) (q (w 0xbc25f4c8270fb5 0xeb25f5c1dd03e2 0x111c25f4bed8772 0xac01784c897df) (w 0x2fce25583ac97e3 0x2fd62158a8b0986 0x2fde013802f089d 0x130a5fcc02f098d)))) (q (q (q (w 0x188a5fdc3c907b6 0x16f612385790b7a 0xbda5fec3c30991 0x6d41994bff851e) (w 0x175c305855e9803 0x300e25283ac8abf 0x1aac35982d30cfd 0x91c2b785c2980b)) (q (w 0x1ffc3a887ef0c46 0x1dcc39687230e4e 0x176c1a0876f0ee2 0x1be437886eb06ba) (w 0xd2c4ac456f841e 0x1be43788bc48e47 0x1dc6147834e8edf 0x17023b9cb0305bd))) (q (q (w 0x1f742de4b039762 0x1c9439387ff0ea6 0x1d7c3b187650e5a 0x1bac181859105c2) (w 0x16f60e386f90dea 0x16c2197c2cb065d 0x1c9635586af03fe 0x16f2393c1fb0d65)) (q (w 0x2b443ac45bd84c6 0x1d7e0f881dc8eb3 0x33c3b1cbeb05ed 0x21f643e800e95a3) (w 0x12fa5d8c2590725 0xa643b94bc5894a 0x1dce37c86f51712 0x1b5a603c8030c4d))))) (q (q (q (q (w 0x1e1a396c72d1066 0x2d961d2800116ca 0x1572604ca8f071d 0x2d9a605c6130c1e) (w 0x15e2606c291052e 0x2cb62c881c7165a 0x2cb2035c06b02b5 0x3a596c6f50dd6)) (q (w 0x7dc19841af835e 0x1dba607c391071e 0x1544328476f841e 0x304e15682f69823) (w 0x6b260ac2ad069d 0x12b436d4ac19582 0x306633586da982f 0x306e380870f1311))) (q (q (w 0x14da1e3c3db078d 0x202229ac5350756 0x122c26145378f9e 0x149c2018506983b) (w 0x29b65158a6c983f 0x1414610c4af0c9d 0x136c3554c238912 0x7fc3574c258b5e)) (q (w 0xa7c0d64c278d56 0x14242128504853f 0x1dde34387769853 0xbc2615c2ad0ca9) (w 0x20dc39a42a38546 0x1bec51c869e985b 0x30be34186591473 0x13c4618cb0b1085)))) (q (q (q (w 0x1c042888c338df6 0xfd45b24c358a76 0x1842084c3787de 0x19f261cc5050a02) (w 0x1bea61dc2cf0c96 0x191261eca2d0e1a 0x1ed219dc5c70676 0x153a396c4f10e5a)) (q (w 0x1ed622d843f1612 0x2c2635c85db0b81 0x13d23dbcc2d0f6d 0x30b636283f30252) (w 0x1fbe3f788070f75 0x21da61fc2cf0691 0x10a620c84d02e6 0x10e05a80b1003a))) (q (q (w 0x13d2621c3c10991 0x1e72622c6bb0a22 0x41fd871f0efa 0x14de29b87cc8f3b) (w 0x1942623c2670c45 0x118c3104c49855a 0x16746234c4b8b26 0x248c19481ba988f)) (q (w 0x313e22d8620989b 0x3052628c06700c9 0xa0c1c94c538442 0x315e42186fa98ab) (w 0x74462cc31b05e9 0x20d441b884298b7 0x1b4462fc6fb18bb 0x1e463c883a498c3)))))) (q (q (q (q (q (w 0x231a631c0330231 0x319e43f8c6582fa 0x283437d8ad90fb9 0x21fa3eec9350b22) (w 0x6544914ad981f2 0x1ffc2a6862098d3 0x12b42e4864e98d7 0x153a637c4bf18db)) (q (w 0x15da51bc83f146e 0x116c638c621151a 0x317436b4c738b22 0x8845404c5d8df6) (w 0x31de395884a98eb 0x24a263cc6fb0686 0x31be30683c918de 0x16445188a270c41))) (q (q (w 0x1d9a513c931126a 0xb7c42587678f0a 0xb426147858df6 0x24a46368c7b897e) (w 0x116c5134c6d98de 0x14dc2a74a27926a 0xbe41c945378c42 0x7fe0ff839298df)) (q (w 0x31f641b88350dad 0xb8a636c60b18d9 0x132c3594c7f8ece 0x116c310854f0b1e) (w 0x248c194860d124e 0x320648f868d187a 0x320e63d83c9097d 0x249c22d854f0996)))) (q (q (q (w 0x20dc3e389290c1a 0x193c32b86d1106a 0x319a642c93b0dfe 0x1aca643c4bf09be) (w 0x17246424c89863a 0x1aec2f889350bb2 0x17cc49d85110a76 0x1892642cc6d075a)) (q (w 0x30f46264c8b88b6 0x1f3c35688490596 0x153c29b87cd0b1e 0x24d447487250996) (w 0x30f6498891f0d1a 0x1ab4265858f0a6d 0x24b2626c725063a 0xac0ee4c85990a))) (q (q (w 0x323e17782f1191b 0x3232648c13518f1 0x323617782f1036e 0x24aa649cbe90aed) (w 0x10c42138c850a02 0x31b63058c6d075a 0x24d4385864b1879 0x1f1c4008c80987b)) (q (w 0x6ec41a88371086 0x23a432b866f0da2 0x30f432848018e16 0x249c22d88010b92) (w 0x24c463685d90c1a 0x31340dd4801926a 0x210e385864b054a 0x1f1c61ec4cb0a9d))))) (q (q (q (q (w 0xc7441b82ef15ca 0x19bc36881bb106a 0x116c42186510cae 0x23a42e4860d124e) (w 0x24d43858c6d0bb2 0x20de0c188c6906b 0x1aec28888351001 0x14ec2f985f71276)) (q (w 0xeb424289288bef 0x17de63685f71003 0x1bec2798169118d 0x201440388470f76) (w 0x1834493845b0c42 0x144435d870b0a76 0x11e42ec85f31276 0x24e42c8868518da))) (q (q (w 0x24c449a892d0bee 0x20020b4cc6d1002 0x5a663681690be2 0x5a4495848b1251) (w 0x296437d416998da 0x1f4441787868bef 0x1f0c40d4787874a 0xb1c1d286690f1e)) (q (w 0x188434d86a108c2 0x1c2c3ff88211896 0x164450648018b22 0x5a63058168900b) (w 0x1b423c5c78b0749 0x1a4c403c6210fd2 0x1f142a748358d2a 0x29662d286aa9087)))) (q (q (q (w 0x31a2572c3c9190d 0x313607e82f50632 0x1a3448f8ae517e2 0x320c26f887f1262) (w 0x2b963068ae498d3 0x212437d8c4d1529 0x1aec2a787cd0f9e 0x2fc422d853b0a22)) (q (w 0x14bc0c488a49093 0x212449d866b0db6 0xeb40b48c6915ca 0x21fc2658935124e) (w 0x21263068c8309be 0x23a400780f318cd 0x2b960c4887e952b 0x22943068c8309be))) (q (q (w 0x24ac20185010a52 0x212649683ad1092 0xd0a5f8c6a705e1 0xcac1c74c4d826a) (w 0x60c43f892318d3 0x1c2c4964c6d82fa 0x321601980ae9903 0x15da0fac1f50b61)) (q (w 0x4d427a4c878aa2 0x32044248928992b 0x3e42734849926a 0xe92640c4bf0992) (w 0x1f0c1d8878f8f1e 0x6b42a88745141a 0x198c33281e90c9e 0x28c435086270cae)))))))) (q (q (q (q (q (q (q (w 0x1f3c41587df1012 0x14dc2a785e70f9a 0x116c2c886850e0a 0x24ac20185008f9b) (w 0x132c3e6850b0a22 0x18344938b251906 0x24bc4738925125a 0x24d41d684171262)) (q (w 0x193a404c8491272 0xb3c3404c978aa2 0x24a264cc64f0caa 0x8bc60348099012) (w 0x20942f58827180f 0x20bc34d8a270fea 0x156432787d10cae 0x24bc47389250aa2))) (q (q (w 0x1a1438285b70c72 0x24d422d89310b22 0x153c28586da8bd7 0x1f5c32b88410f8a) (w 0x16443828a0d1476 0x24d422d853b1262 0x28c42858a568faf 0x1c143e288210a9e)) (q (w 0x1b7432483488feb 0x248411085d70c93 0x210441f86fb0d92 0x231c20383790fea) (w 0x3dc079891f001e 0x1f5c1d784c91902 0x116c26584e70bd6 0x14ec30689271906)))) (q (q (q (w 0x105c0b488e9125a 0x24e43428705075a 0x24ec49889351092 0x100c5cf45eb9012) (w 0x24ac2f589288faf 0xeb4404893b0fae 0x1f5e1178a5c8bd7 0x195c2a78a2f0d35)) (q (w 0x1fd637086dd0a16 0x21fa2f5c6030bd5 0x132c26884c301e6 0x209651b86fa9013) (w 0xe92413c8371245 0x1834641483f97b6 0x1f3c3de484189ae 0x17ac42089288f7b))) (q (q (w 0x21260a385089083 0x15da474cc770df5 0x291c49a4a0d8b1e 0x24c434287dc945f) (w 0x24c43428a2e8fbb 0x18346418928945f 0x291e2f584ad146f 0x14443e685e50a6d)) (q (w 0x140422d85911256 0x249430185d1126a 0x1834493892f11ce 0x24c44208939125a) (w 0x1b6c49d84cb0c9e 0x5a452385eb0956 0x17ae1b889208ba3 0x12d22e8c5d1146d))))) (q (q (q (q (w 0x148c36d44b581c2 0x17443068b248f9b 0x23a6474833e8ba3 0x28de49888051269) (w 0x248c5c0830915b1 0x2b660ca887e948f 0x28143edcb230fb5 0x24b2591c935146e)) (q (w 0x1b6c49d4b818e0e 0x17425edc50b0a22 0x174642089391702 0x13ca420c12509e5) (w 0x12fa618c6fb1862 0x182c2e84c778782 0x326e18c86ae8ba3 0xae22aec1ab0ab9))) (q (q (w 0x6940ed42b98352 0x15860d5856083b7 0x88a15bc1a9056d 0x6940ef4223834e) (w 0xaee0d482ba83bf 0xaca15ac1a90569 0x6a454742b38352 0x302e0d58c0a951f)) (q (w 0x28c210ac19f0429 0x15942cf4a318e0a 0x19a62b486688b3f 0xeda543c6bd150d) (w 0xe641fe43b7872e 0xfee1cc83fa87fb 0x16821fcc39907f1 0x15942d145a18aca)))) (q (q (q (w 0x199e2b486668b47 0x17b20e6c19d0399 0x159c2f445ed8ace 0x11fe1cd847e8bd3) (w 0xed2240c39b0901 0x68c2ab43b5872e 0x15560d185548aaf 0x2cfa2acc1a30ab1)) (q (w 0x1c1c3bb4b3f81e6 0x316e07a8c5a8eef 0x2a22622c53b1889 0xda45414a898e0a) (w 0x28ee3828a3a9507 0x2daa3adc36b0eb5 0x6a46044b6b8d06 0xa760d0829c9813))) (q (q (w 0x1ed25a6c6bd1699 0x1aec61a47b58e16 0x1e761cc879c986b 0x30da53ccb2114f1) (w 0x1aec3964c378732 0x31ce3858c728e5b 0x1fd229bc70b0a6d 0x1c7400047f58e0e)) (q (w 0x1c7e38f80008e3b 0x238ac7150001 0x1c6400047178e2e 0x30639780c08003) (w 0x6b238cc73d0359 0x1d040d6472f8e7e 0x1cfe3a181ac8e7b 0xe920d6c7450359)))))) (q (q (q (q (q (w 0x1e341d247418f12 0x1d0e42586fa874b 0x30237dc8470df5 0x20bc3e840c18f9e) (w 0x1c5641887148e8b 0x1d02397c8310e5d 0x207c38b47419062 0x1cf640f873c8e2f)) (q (w 0x23c4c81f0f15 0x1ff439f40018ffa 0xe963fe83a48e7f 0x1c723c5c7c30f35) (w 0x1f0c3c7471d8f86 0x1d363be874c8f1b 0x3a38fc77d0e3d 0x6cc00741a5834a))) (q (q (w 0x6ae0d5800e8367 0x3a0cdc19b001d 0x6a400741a7834e 0x6c60d8800e8353) (w 0x3a3bec8f7001d 0x2314007478f920e 0x1f0e485800e8f37 0x3a3e7c917001d)) (q (w 0x228c00747d19226 0x207e48d800e8ffb 0x3a417c90f001d 0x1c0dd400f90aa) (w 0x2e00581ba800f 0x155a006c00d0375 0xe742aa41bb873a 0x155e1ce85588aab)))) (q (q (q (w 0x15520ddc5630375 0x158c2ab45558ac6 0x15662538c3a8aaf 0x2a0a2b1c42d0c69) (w 0x1a1c3ad46358e06 0xdce1b98b4c8eb7 0x31ca3dac53d0f69 0x1c1441a48318d0a)) (q (w 0x211e58587a0906b 0x193a425c2e7151d 0xe0434e48558aba 0x2b8c41086230da6) (w 0x1bec62b8a33168a 0x228e06986508703 0x231600580070351 0x228e32788a30929))) (q (q (w 0x2b021eac3d51581 0xe3247bc5970b32 0x17c11149078d4a 0x243e3af82f69217) (w 0x244e00280cd0ec5 0x171248bc5f70c49 0x1d9c16f491b8672 0x2d362528c209507)) (q (w 0x308632884a70ca9 0x1bea61dc587097d 0xd843904c739786 0x16742cd8ac0993b) (w 0x32865858c56993f 0x1702651c479192d 0x33424a4ca58aa2 0x32a602d8222994f))))) (q (q (q (q (w 0x249a655c7e90da5 0x1c7c3d74cad8c22 0x340038b2e995f 0xc8413f8cb18016) (w 0x32ce1c78391064e 0x304265ac4790ca5 0x176c62e4c11851e 0x170262ec933126a)) (q (w 0x176c48b4cb79796 0x25602c8094922f 0xbba65cc0f90985 0xc641c74cbb83de) (w 0x32fe1e284c8997b 0x30da660c2590721 0xebc21e4cc388fa 0x331e41986d4998b))) (q (q (w 0xe3a664c60b1265 0x32dc3d04ccb85f2 0x176c1f9872c996f 0xc8c1948cb08e5b) (w 0x18843cf843c999b 0x334647e838e999f 0x1b7c45284b302bd 0x2f72259c1250252)) (q (w 0x8b45604bdd8bb2 0x1b4c543859b0b3a 0x1ffc41986210c4a 0x334e32b863e950f) (w 0x1fe23f2c78d0fc9 0x17a611885e90f1a 0x154c5188b4b1611 0x3245974b4b8cb2)))) (q (q (q (w 0x2cba66ac4c318f6 0x140428280c900c2 0x2b0266bc4c318f6 0x188266cc5e70bca) (w 0x176c3104cdb8bee 0x337e33a86de99bb 0x1402670c6750db5 0x14542794ce387da)) (q (w 0x34c4894ce58252 0x1ee65a987b89227 0x247c673c317071d 0x1322674c3791652) (w 0x142c36f4ceb8052 0x33be1d6867119db 0x2f42408015195d 0x13c427a843f0426))) (q (q (w 0xfcc2e3843d1242 0x194c4998551055a 0x247c24285d10c9e 0x2d2451986871252) (w 0x153c3e28b07155a 0xeb424d867119de 0x24dc49c88e7124a 0xeda109c93508b6)) (q (w 0x166c00a87410f26 0x1e9c34d8a05087e 0x116c4228a67144a 0x248c673887e995f) (w 0x247c463818302fa 0x14346578cef8d0e 0x105c49a8925125e 0xfcc49c8a2f0ad6))))))) (q (q (q (q (q (q (w 0xe842404cf19256 0x1c7c3ca87af076e 0x13d400a8049017a 0x2ab43d7ca0509e2) (w 0x153c3da87c5160e 0x239c49283f319e2 0x24ac109893508b6 0x332449c8a2f0ad6)) (q (w 0x33c64938939145e 0x299c54d8ced0a9d 0x12fa679c93508b6 0x33de1d78cf588f2) (w 0x2ab467cca0509e2 0x153c3e28cfb960e 0x24d422d83f319da 0x1a1449489311992))) (q (q (w 0x24e4678865719e6 0x17b2676c92b124e 0x33c62e385c10456 0x33f628585f90dc1) (w 0x2f6c32785d91949 0x33f41d68671090a 0xa2452384c2994b 0x19c43274a478c6e)) (q (w 0x17e42e083ad0aa2 0x117442b8a470bb2 0x13c42a7847908a2 0x2a6c34d858f194a) (w 0x28e45128b0b1796 0xfcc4228c5714ce 0x2b6656c8922994b 0x24c241fc83f0901)))) (q (q (q (w 0x33fe3428cfd8c0a 0x24ca652c937194a 0x24e46528d018c06 0x12143028854994b) (w 0x2f6c5cb85f9075a 0xfcc27848558a16 0x24cc5edc479172f 0x315c3018b0b1906)) (q (w 0x215430289310d0a 0x329432b8939124e 0x24ac4938ced1252 0x1b8242ac9371276) (w 0x16443fa4ca58a16 0x24d422d860b1262 0x24cc30181691272 0x249c42a86ef0d8a))) (q (q (w 0x1fd649b893b1256 0xeda42ac3f31865 0x10fc50283b7802a 0x142c5dd4c3388b6) (w 0x33b4275863e99db 0x1f4c61983f30aaa 0x166c3a0878d0f26 0x249449786210b22)) (q (w 0x2d4c22d850d0a1e 0x1ffc53387a7108a 0x13ae36086831466 0x142c49c8ced97a6) (w 0x17042a98cfc9a07 0x33f61f986c10bb2 0x2f2c65285ef1266 0x1b0449c868318ae))))) (q (q (q (q (w 0x249c4968d03126a 0x341654d854e9a07 0x167a412c45b1049 0x167e51c869b03da) (w 0x211451285530c7a 0x1f8c3fb8cf10d06 0x215423d87410f12 0x1b0462b8bcb07e6)) (q (w 0x115c2298d010d06 0x299c31eca9b0a9e 0x209449a8925125e 0x340c49c86830d82) (w 0x1fd449d8927125a 0x1e523fac92b125a 0x134678c0150e3e 0x281421f8c3308fa))) (q (q (w 0xfcc42a85c509ea 0x1e9c62b8bcb1616 0x13622d86c114ce 0x30cc23e804919e1) (w 0x13c427a8a05087e 0x5ba024c45b0d82 0x231c04284410032 0x18fc23e84ef186e)) (q (w 0xfbc3c687d30aaa 0x1a5c2c8804d0092 0x239c492892f0c42 0x1d0c39c84cd099e) (w 0x315c585884516a6 0x28cc3ff8a670f4e 0x6622d86c10d06 0x136296852f0759)))) (q (q (q (w 0x231c0bb88a50dc2 0x33c600c85d909df 0x30b4259852d1149 0xfcc27a88c70967) (w 0x17e42f783ad1266 0x249c678893509de 0x1a0c3608c571616 0x9641c88922985b)) (q (w 0x116c2c88627106e 0x24ac2a48c2c99e3 0x59c4634c2d9272 0x1e9c27a843f1a07) (w 0xfcc62b8a671616 0x131423c84f09a0f 0x3e43ff83af155a 0x1a5448f8621199e))) (q (q (w 0x24cc1f98d070d0e 0x134443f85d902d2 0x342649584ef08b6 0x1fc43de84b309e9) (w 0x193c2a888c70b82 0xeb41f98671090a 0x17640b485f91266 0x342449a892709de)) (q (w 0x24ea259c92b124e 0x1b14499816909de 0x24e4494892b0966 0x12ce49d8c2d126e) (w 0x12d633884850969 0x12ca616c2010241 0x12ce49687f50a92 0x1fd634186c114cd)))))) (q (q (q (q (q (w 0x13c41d784790991 0x182c49983f3140a 0x247c1d584e701f2 0x1a1c49482131262) (w 0x2ab458388250d0a 0x153c54d87f50f8a 0x24d449684cb08b6 0x1c843fd42139272)) (q (w 0xb1c0f48a5e9a13 0x14dc3508627045e 0x182c4988a310b22 0x174425183ad082e) (w 0x84c37786c51266 0x2d1451287f5126e 0x153c3e587c91536 0x24ec49c88e7125e))) (q (q (w 0x24b449a845b0996 0x24e4275892c8427 0x142c5e98927126a 0x200432b8cae89d7) (w 0x24944978a3319e6 0x32da400c9351276 0x1e4c3e98c330376 0x200252fc7410f1a)) (q (w 0x24cc36283f319de 0x24dc49c85d902d2 0x30ce1f98cc89003 0x1b820e9c1d318b1) (w 0x143c28684eb1002 0x249c49682130a16 0x33f2109c4cb1276 0x17bc4998c571796)))) (q (q (q (w 0x24bc31e87f489d7 0x305a31ec619124a 0x18f449648018956 0x170231ec4cb1272) (w 0x1b1462b8bcb192e 0x19c42518cff07e6 0x5a42fc8933075a 0x24dc27789390bb2)) (q (w 0x24ec493892d0c7a 0x18f649584b30426 0x1b84360868309d5 0x19c436f44eb9272) (w 0x24ec49b85f9075a 0x18f428584eb0dc2 0x24ac49384b30426 0x7a434e42139276))) (q (q (w 0x1552259c59d0c4e 0xb14320869d0b22 0x1f4c25981ad0582 0x2bb42f385e50f1a) (w 0x2d1426784cd0da2 0x20945a98a2515c6 0x19644228c570df6 0x24c2160c45b0d06)) (q (w 0x176c36844eb8c16 0x144432c82c10c7b 0xb063418c5715c6 0x305e27484370425) (w 0x249447389390582 0x33d431f4c59925e 0x1a5c4988555077a 0x280c11786270b22))))) (q (q (q (q (w 0x1e243c687f70fa6 0xf343418925125e 0xfbc67c47f78996 0x1334265845b0fee) (w 0x1223fbc9391252 0x1e9c3fb83f319e2 0xb044228b530f7a 0xf34497892511ce)) (q (w 0x209400c87f518b2 0x24e434186fb168a 0x642858cec8033 0x239c49c82c11276) (w 0x126200cc92f124a 0x12626384bf019a 0x32cc49142c1877a 0x24d262cc8370fef))) (q (q (w 0xa241c84c978c06 0x64c4918857195f 0x32de43f8cb3832a 0x6600c893518b2) (w 0x24cc310859109d5 0x116c37d8d07168a 0x33b607c84c689d7 0x182c677ccf11261)) (q (w 0x341c5a2893319e3 0x24e449a845b0df6 0x305c1de84c699e7 0x1a1c498891f01f2) (w 0x24a42658cf30d0a 0x305e49c84d110fe 0x6b433282fb0d39 0x15e431381e3039a)))) (q (q (q (w 0x24c43ee85910766 0x28945f488e7125e 0x24d437d8b45108a 0x1d243e985570c16) (w 0x179c2f287410f1a 0x24bc683893309d6 0x6426684cf124a 0x305c49a845b1272)) (q (w 0x24c42ed8cc889d7 0x305c2758685106a 0x13ae49a845b1272 0x231c09787ad0901) (w 0x2c2c22984f5074a 0xfcc42a8c571a0e 0x32c260bc925125e 0x3402679c3270642))) (q (q (w 0x13ac26784cd182e 0x10f260bc9390032 0x305a1dbc43f076e 0x13ae275893919fe) (w 0x24cc1f987af0f69 0x24c45838aad0c16 0x20942a786850f8a 0x24e4473892508b6)) (q (w 0x110a3d7c4eb0032 0x1814498856d1a06 0x114c41f849f0d36 0x17042a780bd08ae) (w 0x2f2c3d38a9b09ea 0x315c5338a251616 0x24cc1f98855108a 0x249449785d90c06))))))))) (q (q (q (q (q (q (q (q (w 0x325e3d78c96982f 0x163c31b8289104d 0x20fc42b849f0d36 0x114422b845308ba) (w 0x2a6c27a854f017a 0x315c5338a251616 0x24cc1f98855108a 0x24944978c17192e)) (q (w 0x24d427580191272 0x156c64c44538f5e 0x24d467f845289d7 0x1524229c9390f5e) (w 0x24c461983b68f5f 0x1d043c9893508b6 0x19a21dbc925125e 0x28c4334c6a1058e))) (q (q (w 0xe9440c83b70b22 0x28943d38213079a 0x24bc49a884514ce 0x13a449c8437124a) (w 0x114c288850d0a1e 0x193a1dbc7af0032 0x18141db4827890a 0x209e3388826982f)) (q (w 0x10f2334c6690d35 0x2064334856d0a96 0x209c1d683cd074a 0x24cc2ae83f30b82) (w 0x24bc2ec85ef0bf2 0x14342878937124a 0x211451285111276 0x299c3d38c571796)))) (q (q (q (w 0xedc60b86e11262 0x144449d850b1272 0x24a43d7801908a6 0x1ebe49c8cff076f) (w 0x24bc4988a5f1991 0x19cc3284a5f924a 0x297a64bc2a5182f 0x176449883cd1866)) (q (w 0x6427484370426 0x114c288850d0a1e 0x24d449c83b70d0a 0x144449d86e10f5e) (w 0x1fda00cc4530a16 0x84e659887f031e 0x1f8c4228a250b3d 0x8b436943b78e82))) (q (q (w 0xafc0d685e70c4a 0x1e343e985550c82 0x30bc259869b0b36 0x21145128b530cb2) (w 0x1bec5a28c5715c6 0xb141168364857f 0x30bc3698a87070e 0xe3c49143658cb2)) (q (w 0x1f042904453831e 0x2fc23f45218f12 0x1b8223fc6410c7e 0x504597459f8bde) (w 0x1ebe2808507091a 0xff23e0c0f70991 0x12e220843d0096 0x152c23f856d0aa6))))) (q (q (q (q (w 0x1e243ae87990f56 0x24bc32c869b0b2e 0x21145128b53124a 0x145c28c8a670f4e) (w 0x11fe21480ae87fb 0x5f41d787c110fd 0x231c597854b087a 0x14141f68061027a)) (q (w 0x2294285848b0a02 0xff41db47ab8a36 0x2494497845708b6 0xede32c85170a32) (w 0x24e430283fd1261 0x299c3d387ab126e 0xff600c892b1252 0x176c3bc83650c49))) (q (q (w 0x28c42cd82bf0f12 0x1a6c1db83fd126a 0x145c3d589370cb2 0x2494497851b0a32) (w 0x64495893911ce 0x21145128a331252 0x299c3d38c5715c6 0x148215fc6fb168a)) (q (w 0x170432d83f10426 0x181449885530c7e 0x11e424183ad079a 0x17bc2fc89331872) (w 0x249449786e10bb2 0x24a42858939086e 0x315c5e5884516a6 0x6449582bf1276)))) (q (q (q (w 0xe1c1ca892286cb 0x10841dbc62504b2 0xbe42cd84530a42 0x24944978a390d36) (w 0x1bec5a28845144a 0x248c679887e87e3 0xff60c7818908a6 0x24ec2858bbb07e1)) (q (w 0x17641db43f188b6 0xfc45b586e105f2 0x24e41b2893508b6 0x2d144228a250a16) (w 0x6415f893b0df6 0x2a5407b8c66857f 0xebc1dbc4c906cb 0x1842a5843d07e3))) (q (q (w 0x122c280850507da 0x299c3d382bf126e 0x6449589290a16 0x114e07e8cbe857f) (w 0xbcc2148117015d 0x215c52a8c3909ce 0x12b42ad83db0b16 0x194c32a84c90302)) (q (w 0x33c07d88c70136 0x18466a8453165e 0x24dc24585010a0a 0x1a1c3418931123e) (w 0x24e421b82bf0d0a 0x6449589290a16 0x189c21087d6857f 0x131a210c5910c42)))))) (q (q (q (q (q (w 0x152415f4517875e 0x14662458cd6857f 0x1f9a290c2890729 0x1484491458b8e42) (w 0x28e436a82f90706 0x14e2290cc5715c6 0x15723bccbe50282 0x193c3d5c6050c06)) (q (w 0x196449b848b0fc7 0x30e2290c5210cae 0x231a3f3c6e10bf2 0x14ac3fbc8a502ee) (w 0x18fc23c87e714bf 0x2d4c30189330aa6 0x1f9e3028931108a 0x2292543c5fb0db9))) (q (q (w 0x195c36f852b0426 0x17e427742138fce 0x21fc28c8c3909ba 0x291a3f3c48b1966) (w 0x1f9c57086d909ba 0x163c301855d0c9e 0x289451c86050d36 0x122c659887f108a)) (q (w 0x291e1de84be8fcf 0x122c3f386570fc5 0x148449d8213126e 0x153c228845d10ae) (w 0x209449a8a671536 0x24a415f8939086e 0x1742109c0191256 0x1b42275c4eb0752)))) (q (q (q (w 0x24cc2ed86210d22 0x1f1c5a28ae309d6 0x24d422d854f0f96 0x24c415f86cb19fe) (w 0x1a0c49b848b0d0a 0x24ac49489390426 0x331464044eb8032 0x14041d383ab07da)) (q (w 0x319a290c4371872 0x149c1de84bf1456 0x2c1c305852115c2 0x24d422d854f0f8a) (w 0x122c275893b0c0a 0x1a0c498891f126e 0x24a410986850d0e 0xafc00c892b1272))) (q (q (w 0x134462c887e8427 0xe9c1d4877889d7 0x148624585d1081a 0x84a3bccb4d1931) (w 0x24e2275c93909d6 0x24d437d8b4519e2 0x196431e47e389d6 0x28145708ce28c7b)) (q (w 0x1f9e25f83af077a 0x14ac54ac06702c1 0x24844528857028e 0x231c14c81770302) (w 0x2dae07c8365123e 0x1ebc2fe83fd1149 0x2b841d683ed0dc2 0xebc1e283bd140a))))) (q (q (q (q (w 0x1e1434c86428f5f 0x39c07c8b6b123e 0x11e424187af098e 0x24ac49484cb0fce) (w 0x84c268887f0032 0x299c3d3884516a6 0x1f8c499863d1276 0x24d462b8ae3126e)) (q (w 0x33bc49c82bf09d6 0x24d437d8b451272 0x5045f242bf89d6 0x5dc1f688a50f5f) (w 0xd941d788c7140a 0xafc24584c3097e 0x13ac49a8a670f4e 0x6449589290996))) (q (q (w 0x3e460e42bf8426 0x1a1c341891f126e 0x24a4268887f057e 0x6449582130996) (w 0x103428340199272 0x192c1a54213828e 0xea434042bf8dbe 0x1a045428c8c89d7)) (q (w 0x1f8e0a1834a8d03 0x14143f3c1430fed 0x30ce35f8cc896d7 0x1b842ec8bbb144d) (w 0x24cc2cf8c331272 0x24dc35b893b0d7e 0xf14263459f8032 0x30ce1df84c6944f)))) (q (q (q (w 0x1adc49d85f3075a 0x24841098b2f0996 0x24dc35f89330d86 0x319e1df83ac98b3) (w 0x2cbc07b8c590dc1 0x21fc5b5848d0906 0x24cc109859f09a2 0x1b0c35f893b1242)) (q (w 0x6449c89370d6e 0xf6c1db42139252 0x167e36389330ba2 0x1842cf87e71241) (w 0x122c28c85050a02 0x84e49480190426 0x207450183a30cd1 0x7a416387210ff6))) (q (q (w 0x189c51886a1045e 0x1f2c3e48b45144a 0x167e2c8854f0a6e 0x1af43e4ca5f1275) (w 0x1fee14782de8fcf 0x84c49b86b70f91 0x2a041a747c98032 0x2f942ea83b7077e)) (q (w 0xea464c85390286 0x24cc2e88521074e 0xede245893b0d72 0x207625f84dd196d) (w 0x51c5f280630699 0xef42ae86551502 0x20742458603077e 0xede24583b715c2))))))) (q (q (q (q (q (q (w 0x2f941f683f11645 0x326429c85510286 0x182c29083a70752 0x24ec35c89330ba2) (w 0x2b921f8c48b1272 0x2c8a290c4bf09ba 0x167c29b85bf0b72 0x116c37788e7125e)) (q (w 0x14de49a89310b22 0x2c8c66785b91265 0x51c5f283ed081a 0x164429b8809165e) (w 0xebc1df83bd1262 0x2b8429588a50a42 0x24d422d83f10d96 0x1f2431c848b076e))) (q (q (w 0x84c28587e71242 0x84e49480191272 0x200c40d8a250cd1 0x143c28684210f1a) (w 0x1e1a1dbc5910b3e 0x20c4667855707de 0x2f4c1f8c45b0b22 0x132c26684bf075e)) (q (w 0x24c449a845b076e 0x174430583cd0c06 0x24ac4738925125e 0x143e49b89331276) (w 0x28dc5018be9180d 0x24cc0b486e08a43 0x24dc35d893b0d8a 0x64109892b0d82)))) (q (q (q (w 0x215c09f8a9482d3 0x17d41fe8181114a 0x1aec49d86c91242 0x1b8446386c51266) (w 0x1aec49d8a6d165e 0x24ac3608937091e 0xd3a1fec4d110fe 0x191c32585d700c2)) (q (w 0x2cbc2ec86db0442 0xff41d783bf07e2 0x182c49883b7099a 0x116c0b483a7079a) (w 0x143c2478603126a 0x24e44738925125e 0x1b2449089290dde 0x1aec49d86c1126e))) (q (q (w 0x84c49586c51266 0x14bc3fb41698032 0x24ec2e88485075a 0xd321dbc9371266) (w 0x143e11083fd827e 0x21fc2478a6d165e 0x167c26584d1097e 0xea430585331262)) (q (w 0x239c49783b7074e 0x180c49a850b1272 0x14821dbc9371266 0x1e343e987f90aae) (w 0x133c266841707e2 0x24c429b83ad0b22 0x24bc2e8860b090a 0x24cc35d8939124a))))) (q (q (q (q (w 0x116c36089370d8a 0x123c40443f1926a 0x14cc29b850f165e 0xe9c1d4860b077e) (w 0x116c1db83af07e2 0x1bbc49c8603126a 0x24cc35d86c91242 0x24ac36089370d8a)) (q (w 0x142c49480190426 0x36406a401982d2 0x194c0928ace82d3 0xc1c31a42138a0a) (w 0x8cc48543b784ce 0x99c1c443f18696 0x19943318cd9060e 0x1882290c6d70daa))) (q (q (w 0x115622a85378bca 0x167e1d483d90091 0x190a160c3a90581 0xbba2dcc28f08f2) (w 0x6449645bf855a 0x14a429283ac8033 0x1cf43a582148ba3 0x1d2e18c838c8cd3)) (q (w 0x141c23c83ed1605 0xb2c15c47878a0a 0x131a3e4c2f705ea 0xeb23f3c3bd09b6) (w 0xeb23fbc4db09ae 0xe4a270c4e309c2 0x12bc60247f98656 0x20762d28a591013)))) (q (q (q (w 0x20c6255842b1415 0x231c4968c6d0031 0x1b842f983ac8033 0x282e19586b29407) (w 0x1616263858505e9 0xe5251bc13d0a09 0x2de21cac6e117ba 0x17d43704a5985f2)) (q (w 0x2b9633b86de94bf 0xada581c5f30dc1 0x2c8e1a4834d019e 0x2dae57084db1251) (w 0x2de61d483e31809 0x301e4228b530c7d 0x31b44634c598aa6 0xbda640c92d18db))) (q (q (w 0xec0904c8d8556 0x16c40db867e9967 0x330e23d8cc2997f 0x1b725f8cbf10ca1) (w 0xa0431b4cc58bea 0x333e2ec86dc9993 0x335621884270a01 0x1fda66bc5271831)) (q (w 0xeb266ac48b19aa 0xab41a54ce38856 0x337622d8cdc99df 0x33c633782a90ca5) (w 0x33563fb8cd519ad 0x32c4666832515b1 0x335e03780ac95b3 0x333e3ff8ccf0c41)))))) (q (q (q (q (q (w 0x175a67ac66b0db9 0x7ec2d84cf98aa2 0xea433a872499fb 0x2440468b2e99ff) (w 0x1d743cb83fa965f 0x1e5e33a83ac87f7 0x32b256cccc515b1 0x129c5264cad8032)) (q (w 0x337c1d64d01895e 0x11c14d871e99bf 0xd943ca8645123e 0x131c1da847901f2) (w 0xebc1e8801b097e 0x239c49285770af2 0x33841d643659252 0x17442834ce195c2))) (q (q (w 0x6430689269a07 0xea41dc80489a0f 0x343606d80d49a17 0x1402576c65915d9) (w 0x1e4c1da4d0f888a 0x196c2bc87410036 0x28bc2c8846308c2 0x249449789350fba)) (q (w 0x21145f489310032 0x249c2a786070d06 0x28cc3e285530032 0x1afc49c86831262) (w 0x24d42c883649a23 0x2d4c5f485530032 0x1afc3418931108a 0x134443f84cb126e)))) (q (q (q (w 0x644938d110c0e 0xd9649989371272 0xd92688c7410f25 0x32044968d07195a) (w 0x1a84665892286cb 0x344e1d485329903 0x1c82452c18d1149 0x15e2132c26504ce)) (q (w 0xe3a0e1c5990386 0x206c333459999e6 0x31b449c481b8f1a 0xf0c01d81dc98db) (w 0x3e426382f50242 0x319443f84df063e 0x31b6636892c99e7 0x2b663578c2715b1))) (q (q (w 0x345633584f90dbd 0x28cc41b88211901 0x249c30689330d8a 0x24c42c886850032) (w 0x9f447e4c81926a 0x215c68bc38f0722 0x20dc232887f1246 0x248454d854f18ca)) (q (w 0x28bc51886c71056 0x24cc2ae864f0cae 0x3204495848b0c1a 0x24c449a8019124e) (w 0x299c3de84f49057 0x20ac4944a2f826a 0xd944968c6d195a 0xb24250881a9057))))) (q (q (q (q (w 0x123c07d84c29037 0x1214336864e98db 0x20dc65e89229903 0x1b5c40d86d09a33) (w 0x1a3468c891e9037 0x1cfa68cc9311272 0x189440c8595045a 0xb2423086670c42)) (q (w 0x312c368881b0942 0x28cc62e87ff1066 0x341c49986b90bb6 0x24ec65689311a32) (w 0x24b44738925125e 0x20ac49a83650c72 0x19ac56c892c8ccf 0x20ac26583650cce))) (q (q (w 0xb9c26348199272 0xf74328891f11cf 0x24c4392855d0d1a 0x1aac3578929195a) (w 0x132c1b286670cd6 0x2b6640c89391056 0xfb468a84f11255 0x119442b8b2f089e)) (q (w 0x28cc5338ccf0f7a 0x19ac49a8019124e 0x2ecc36f4b2f88f2 0x1b1c49589211767) (w 0x32c45488b2f0d8a 0x193c32880d30596 0x1c942ae83dd07c6 0x20644998ad9195a)))) (q (q (q (w 0x1abc3558c270b1e 0x24b449c86670cd6 0x199e41584cb06ca 0x24c448f83c119d9) (w 0x31aa40cc6850d0e 0x24cc35c85db1466 0x21fc40c893b1a0e 0x249c265892909a2)) (q (w 0x32b449885910032 0x199c49a892d1056 0x12fc1dc84ee95b3 0x15e400d83b489df) (w 0x11e427885bb0fba 0x17743a0879309de 0x249449786210bb2 0x1ffc49a89310b22))) (q (q (w 0x2fa453387bd1466 0x644938819108a 0x133468389330a9a 0x24a4268887f099e) (w 0x1462277ccad0996 0x13ba28cc9ff177e 0x24cc28c892b0d8a 0x199c4948ad91a0e)) (q (w 0x64493882b0996 0x5ba1b2c365125a 0x13be09a84f50f6e 0x64493860706c9) (w 0x14662128c0286cb 0x1942333c5a70d55 0x124451b47b7851e 0x206625184988fbb)))))))) (q (q (q (q (q (q (q (w 0x20ae2d4832d0d65 0x231a497c3ab0c01 0x33cc49c4a378302 0x1a343428929123e) (w 0x1fe449c4ad99262 0x1884312859104b2 0x248c56c8a330ffe 0x24d446385db0306)) (q (w 0x1ae430886071262 0x28dc42b860d1266 0x249c49d8c6510fe 0x24b41b2854b0032) (w 0x21fc56285988033 0x166641b8c651246 0x6241bc327071d 0x24b41b2850b0b32))) (q (q (w 0xd9624784be8033 0xd022ccca810695 0x19dc35747758eea 0x1b7c2fc8796924f) (w 0xeb23cbc5ab0dc2 0x1e5c21586dd095e 0x1b72318c3e30c62 0x18a6314862f120e)) (q (w 0x333465886770d59 0xe32317c27f050a 0x241e31785fb199a 0x24c636d88310d55) (w 0x1c3c49186a70725 0x24a2499c7071272 0x1b8421583ad0b3e 0x24c433586751266)))) (q (q (q (w 0x18a431789070c6e 0x248c49c89351276 0x1c3c383870b0e02 0x19cc36f459f925a) (w 0x24ce33986dc9253 0x6251bc72b0681 0x241c31b459f8b3e 0x241e3cb862f8c5e)) (q (w 0x1c1c49c84e3196d 0x241c570870b126a 0x1c1c49c870f1246 0x1c0449d870b126a) (w 0xeb42518c3889c7 0x20c437085f90bde 0x24d449d84e307c2 0x167c00c870b0e02))) (q (q (w 0x1c0449644e3925a 0x24d45b5890695b3 0x24ec387870b1246 0x167c00c8ad9125a) (w 0x12b466686ac920f 0x1e5c67083ad0bf6 0x248c49a893b08ce 0x24b4387870b0e02)) (q (w 0x6448383e11062 0x24e2233c4e30b3e 0x6423384e39702 0x24ec314862e88cf) (w 0x1c044918939126a 0x24b438787070e16 0x2b6449d46298032 0xca4359462f8032))))) (q (q (q (q (w 0x17ec66686b28f2f 0x2292318c6310dc2 0x2b8423988570a56 0x119c38789230c62) (w 0x24d4314859f0c5e 0x138c49680190e16 0xb4c1c740198032 0x167e11c86dc89c7)) (q (w 0x215a314c4ad0cfd 0xc3c0c98cb104fa 0xde4674891f10fe 0xe4446381f70032) (w 0xf940fd85b48c5f 0x19943318cd88c63 0x229609584f290af 0x18be496862f071d))) (q (q (w 0x241e01580cd0349 0x253a48fc3c3098d 0x8741a649238d8a 0x24e61848954926b) (w 0x336249dc35d0dad 0x2f7a2cdc59b0b3a 0x1b2464a4ad98d72 0x4bc099871c965f)) (q (w 0x3400588ec825f 0x2dae0c1893e8267 0x4ca5c0c1430699 0x2efe1938133800e) (w 0x2f7e25684a30c9d 0x252262ec1831191 0x22025b5c8c916d6 0x156c5ef4c65832a)))) (q (q (q (w 0x3256251849498d7 0x329a656c17d1101 0xaa41a44ca78946 0x33361938392996f) (w 0xc841c74ccf8506 0x33a613e839099c3 0x58a679c2b10695 0x10a683c1610186)) (q (w 0x345605a820107d2 0x3466154866f0ca1 0x2c2268dc6970da1 0x33c1a44ca39946) (w 0xc845df4d1d869a 0x347e02c8904977f 0x3486459817511ad 0xbf457384df111d))) (q (q (w 0x83c30a8bb885fb 0x24145fe80e70ee6 0x4940c4889f027a 0x238c18184ff0816) (w 0xffc5158b990fee 0x14fc5998a750a8a 0x2e123b9c4091782 0x2e643b988cb0286)) (q (w 0x29d42a283ff1456 0x2a0a3b9c53f1666 0x1ddc5fe882d01ce 0xa3c0678657120a) (w 0x1dcc47086550c9e 0x1bd437c856b0aba 0xc0c27f840b0812 0x28ac5cc87f711c6)))))) (q (q (q (q (q (w 0x2ccc53a854507fe 0x184446d47738a7e 0x14fc2a287731507 0x348e30885448ee7) (w 0x50c692c18d113d 0x2e72694ca791a4f 0x2e241a18bff97fe 0x2ee437886f9041e)) (q (w 0x15143068bc10c2a 0x45c0fe80449713 0x45e69388ca808b 0x122c47088d71712) (w 0x4945998a7517fa 0x2e26395854510a2 0x6f4123820f022d 0x235c37c8add1712))) (q (q (w 0x98c53a860d1782 0x237c30a8bb910a2 0x239208bc5450c0e 0x205c5f3863f14ae) (w 0x98c08b8a579016 0x11a4216850710a2 0x1bd437584511062 0x11e41e184c70de2)) (q (w 0x2ee430388df11c2 0x183459d8bc10c2a 0x2ccc53a8bfd0916 0x45e2a28611166a) (w 0x1bc437a86eb14ad 0x295c56e8d2894af 0xbdc5ce4a5788ca 0x19140e38bfe9713)))) (q (q (q (w 0x1ffc56e880d0496 0x1bc437a86f91016 0x2b8452b8ac697ff 0x2f9c31288e50bb2) (w 0x2144232826317fe 0x113c5fb80790122 0x235c37583a7022e 0x237c47084790786)) (q (w 0x2f0430a8bb90c0e 0x2ff4245860d1676 0x184459a8b3314ea 0x2ffc5c841178a8a) (w 0x1e4048885104c6 0x28a42c8844f17ee 0x45c3fb8a2b11c6 0x237c59a8bb91676))) (q (q (w 0x181c30886150c1a 0x11e41e184c711ae 0x2ff424588e10906 0x45e5998a750a8a) (w 0x28a62648bf51a1d 0x120c28084ab17dd 0x2ccc2a28a75075a 0x241407e8b9c94af)) (q (w 0x20c428280c90ee6 0x295c2058445097e 0x120c46b85451452 0x11b453a8b33075a) (w 0x2412222c54508d2 0x151c6384a298192 0x1bac2a98b6f1476 0x151e47185910dea))))) (q (q (q (q (w 0x29d252bc60d1781 0xd743b74bef8a02 0x2ff4012844e8edf 0x2cec3b74bf78786) (w 0x51406788cb0caa 0x343e2db812514ea 0xd741b98a3d15b1 0x24140a388cb147b)) (q (w 0x16dc2ed855d1a1e 0x49459a8a750dd6 0x174444f850914ae 0x18545dc8bef0a16) (w 0x184453a8b9f11ca 0x15142228bf711be 0x28a42844a579666 0xee4264844f011a))) (q (q (w 0x15145998bf714ae 0x334a52bc44514ea 0x2fbe3f686df16a6 0x83c3b785c311ca) (w 0x10d4465889f0bb2 0x49427d81470282 0x334e23c86f10dea 0x30143f6858f1925)) (q (w 0x23942ed85470b86 0x334c0328ac7040a 0x2ee45e08b3b00d2 0x12dc30a860d075a) (w 0x23422783af0772 0x2cd446b86f10dea 0x237c22285450c22 0x295c24588e10906)))) (q (q (q (w 0x113a034cb3314ea 0x295a2a3c3c30122 0x151453a848d0c0e 0x181c0344a579666) (w 0x2ccc2a38a57120a 0x1512034c4450a8a 0x6f41254a578c0e 0x71c51a8b92958f)) (q (w 0x184430a8b351772 0x28d62a286f50df2 0x1dcc282852b1709 0x1a459984bf11ae) (w 0x3f44824c9394ea 0x2e72669cb3301f6 0x13745cc8cd31926 0x1a420584bf0992))) (q (q (w 0x2ccc2a283b914ea 0x2f2c5b887869927 0x238a687c6f10dea 0x163c2c883eb0fee) (w 0x34a66698b9c9a4f 0x15e40de81c716b2 0x2cec68787d91a4e 0x184430a8b351772)) (q (w 0x24144708091006a 0x123427f848b09f2 0x2ccc37a83b91926 0x29d420583ff088a) (w 0x1a42048bc10a8a 0x34a25acca5711be 0x2ccc25f84c90ee6 0x324e2a28a750816))))))) (q (q (q (q (q (w 0x28444108a531725 0x209c59d85910aee 0x132c37a856b0aba 0x29d459984830986) (w 0x2e4c1e088da9727 0x135c3b988e3173a 0x241406480cf0986 0x141464983af0786)) (q (w 0x2d641d68ae10906 0xffc20488d71666 0x151453a80690816 0x15125acca5711be) (w 0x2382694c0690892 0x32c4718b4b0caa 0x12fc26484cb0fee 0x308c64c4d2b891a))) (q (q (w 0x13445a588e10916 0x15e2611c8e511c6 0x71c696c7ed17d2 0xeb45ce8d271612) (w 0x120c669801f1676 0x1fdc25f84c713fe 0x2e6430a8bb91846 0x1574695890514da)) (q (w 0x235c59986f50ad6 0x102c1ff83ed088a 0x10245e0854514ea 0x239452b88df00d2) (w 0x324a222cd2916b2 0x348c59a844509fe 0x235c53a80691a52 0x11160c98b9880d3)))) (q (q (q (w 0x214459984bf1456 0x2525acc8d700d2 0x1424418844f17ee 0x25625f86150a02) (w 0x15145998b5907fe 0x2eb25acc06914ea 0x235c53a8503027a 0x15141e1890500d2)) (q (w 0x3492611cb3316b2 0x29d46118d278ba2 0xee4034885111ae 0x308e2a28b3316b2) (w 0x349a404c8090d55 0x2ccc2a28b590772 0x1a442888d714ea 0x140c0a08d249a4f))) (q (q (w 0x235c53a8c231a4e 0x1112611c06910a2 0xee41ff83ad167e 0x29d4611840b120a) (w 0x15145998b590786 0x2d6646b806910a2 0x308e6028cbf0e49 0x164431f8b5b0c41)) (q (w 0x1bd437588e316de 0x2ddc31f4cbf8de2 0x34a632b86b09a4f 0x2de61d687f716f1) (w 0xe9c61184df0889 0x1a442888d716f2 0x2ccc53a848b0906 0x2ffc56e8ac696f3))))) (q (q (q (q (w 0x12e41318be71016 0x185403c8c231772 0x1bac1d383ff089e 0x11e42b585450df2) (w 0x29d459984830916 0x7041048720958f 0xed43ca86151772 0x170c31f801b0cc2)) (q (w 0x28445a4880d0af2 0x1bac63886210ffe 0x151421b86f10dea 0x214423288d91186) (w 0x2ffe2ed88d700d2 0xf345ff858f1809 0x2de456383ad0fee 0x119465f84830ad6))) (q (q (w 0x176c46b806910a2 0x295c46f8bc111ca 0x29d424588e11676 0x2b1e5ac84791666) (w 0x2b1c1dc84b71845 0x237c23285db197e 0x120c4708b3b14ae 0x2f045ac84790916)) (q (w 0x235c53a85451666 0x23942b5806910a2 0x2d663068544958f 0x2b1e2a2860d158d) (w 0x34925bcc2cf056d 0x1cf43cc4bff8a56 0x17742ef83f90586 0x171c31f86450382)))) (q (q (q (w 0x2d2440682470b86 0x1be440587ff15ba 0x1912602c6f10dea 0x301431247718ee2) (w 0x232c10786e10bb2 0x11c5ff8507028e 0x230c27484370dd6 0x122c470847911b2)) (q (w 0xb82602c26308ca 0x195c17c863f16ba 0x15e25aec6ab0d66 0x2d742c78b91151a) (w 0x2e740e385bd11c6 0x3f407384b91732 0x3014482811701ee 0x181c30a88df1772))) (q (w 0x151437886f50df2 0x2f04034885111ae 0x2cec470848d08f2 0x2d645998a750916) (w 0x117958e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,95663820357678),(33,62871522110316104501043340),(34,977391082718494857),(36,8929206035155875692742),(37,6775141880085588885621298107613254),(38,139103053611165),(52,9731563550),(53,779209057533853835),(74,66196621669722377181249680),(96,129660319644891343849947155),(139,950370578962571294),(151,122407096840658888262115334),(153,819754099772031030),(165,119859250954395),(166,105558351282222),(180,63475173277808086433841299),(205,80273610948643),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(221,194621209362531),(225,108203325499056536303362089),(230,10846928735012546469894),(233,1040432130579177622),(237,819750800968704134),(238,1035923583082487942),(239,1035927981128999046),(250,1080992019110232231),(255,128106058088617),(265,52177148344206597112451215731802472507),(266,10994736874783114616842),(273,1053937981860438154),(306,123616834470152191827386402),(334,282280554095039643588122443794),(335,2312442300355490579888528234397714),(337,828762948898046099),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(349,1089973376620322962),(351,9335146996966924705946),(352,8929264583050610270409),(382,537330963897028757841930297399),(407,7084382990303103352984),(413,503678053084544353624383816285146531192859),(434,1094493471136858259),(441,94905289007684416478355482),(448,1427417854162601749760938860226742028457222206),(458,911200341589567195945001427024),(466,14794739153262386675778),(474,1468216364308684806),(475,96718677800186443045756969),(483,977398780709625990),(490,16617155289764583561958767352223170594),(504,8633918497494803005611),(508,12175256455500821782538),(509,2150183031385254387290908018622474),(510,102815746990219),(516,15772246111),(528,33615965075103633936962293803352315611877976113218),(546,83569394049041),(553,1040449725516931207),(554,111225898334040836526432333),(563,977376782959755310),(571,131955691233424),(575,7674768884196946591880),(576,1522279351851835410),(601,7627097173532032990508998829146153),(602,626471110239484295984830455961),(624,136903761952921),(625,16443252917),(629,1135043461982527668),(631,20272633710031183340106490629643747342),(647,129205166907531),(651,118761685434439),(652,121510196502728),(656,2329632686237818421138839405581404890183520599456237453346),(666,138553297944732),(667,111225898334040836526440525),(674,1687647),(675,7933036814230610911367),(682,194620672491619),(683,194621209395299),(684,136355885244595),(686,15705358563),(687,1090000867967975594),(688,16242262243),(689,1067481768574460076),(695,20771479611374824904953459660200058906),(706,70428452361209932601024662),(709,13318999609771288756258),(716,1094477524124123270),(717,20771641885508748347590385332159676450),(719,139104596926637),(720,13282196222757367775272),(721,13282196226605859799080),(732,111833423646563715519512691),(735,1094477526137757862),(744,121510733349021),(756,2271899778577775247328590166507581),(757,837765192430837806),(758,13429788193594314162220),(763,13614273654228081426494),(788,1135041812513890484),(791,106114549792814),(792,1117024664621359281),(794,11806479192865622130736),(798,7707632599821125231960260919255132),(804,9335147005764091469994),(819,1121530463137759433),(820,2150183021712667094620374800023562),(832,623996742240588306150480822446),(893,15643415502336132104254),(904,14351864145614343323654),(905,15237560103419437989930),(906,14499438098204019736582),(907,14647012050793696149510),(908,14315123789751604543522),(909,117659825176744),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,864788995325296698),(914,9187577558973267247304),(915,1121515066820534441),(916,3514655),(917,3547451),(918,21270183513565901537836806884918157372),(919,14499591230488700059682),(921,3383583),(923,1121530462063755417),(924,3547423),(926,14647165183078376472610),(927,14794739135668052885538),(928,14499591248083033849922),(929,15938563407515484930110),(930,3187043),(931,100059920719902),(933,136902151168176),(934,3350827),(935,3383599),(938,11179303436498420613182),(940,11179303431549678649392),(941,11437526296992653131814),(942,14315123807345938333762),(943,1035929630799093894),(945,8486326530506415587462),(947,3547447),(951,2535568627847326109536965464662042),(952,7504954594310840269383771158757458),(953,8006801243932963102775),(954,104878816136379232241926170),(955,13872496542762679066649),(956,9298276039463033086162),(958,80273610948675),(960,3023169),(961,3547457),(962,2596450522303779392823708514402326),(963,503678055741792582904572271427788129263714),(964,14647165200672710262850),(965,3318091),(966,14942313105852063088706),(967,80273610948709),(968,15052993570294320398402),(971,1121523865061171369),(973,80273610948638),(974,262466865186225991416331452422),(975,3023183),(978,3481935),(979,3514703),(981,1974499),(983,8966104026352293486731),(986,34155733486843123370377230),(987,134156727894067),(988,3039579),(990,3514715),(992,968389381894381703),(993,1035908187906162790),(996,8929061901822569136274),(998,1139544861982810325),(999,1089951383434608754),(1000,1080944184179867760),(1003,2515288693821595292415957181939761),(1005,2941263),(1006,1094495670428213395),(1009,120409074057373),(1010,13318999627365622546498),(1011,1121523315238314134),(1012,3121521),(1013,2973999),(1015,2974043),(1018,129359785610246974478180414),(1019,136903762043084),(1020,136902151110809),(1021,93698355485970993707933718),(1022,702641815480746012),(1024,139104060383445),(1026,13208413754460270772294),(1027,2596457951153752811171401891020880),(1028,9298280542513307295960),(1030,3383667),(1031,3039535),(1032,2474746160557867147875230319001674),(1036,1089990971155439762),(1037,34712091304463106888794960173574668351694030045250),(1038,76171514204273961841959128),(1039,1116972981198831736),(1042,21270122678718304475098231927588118590),(1043,1139544311555875029),(1045,1121523315305160857),(1047,1053922586415644778),(1048,14832836817),(1050,2535603294400441313178694900719696),(1051,12953395353),(1055,282280555201983913344918634514),(1056,104577802436819111333552210),(1057,124524082223690521716129872),(1058,15495841549746455691326),(1059,2842959),(1060,986403780672577675),(1061,837771247530205330),(1066,21270122678716490975679337792155541566),(1067,20771641895413477735266988153133924386),(1086,684627416971264024),(1105,9003105606939157643476),(1106,856691382891383663476418764829),(1122,810746350761476242),(1139,7969961822626478743731),(1140,2596450522303779392825907806093338),(1142,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1147,20106703344301110340738612848971055138),(1149,927821796849270862),(1150,869297544836251801),(1152,981864992377716826),(1154,80273610948703),(1155,116009685147786),(1157,1053937981860438171),(1159,69520060747405050101547142),(1161,1035943925054292115),(1163,21270183535852147492021422507839438896),(1165,896305464665092210984210620443),(1166,1135006073687965820),(1167,972895730904776839),(1169,1053942376617959478),(1171,1139547609419415733),(1172,139104530170037),(1175,1080994218402029740),(1176,9335174031760506552529),(1177,139104530301109),(1178,102816082509963),(1180,9150404751430072582169),(1181,940873120095352194018654511133),(1245,136353804632183),(1279,1094495120471548102),(1280,783705507583754289),(1281,1139539913106686152),(1282,12322934001327489499206),(1283,1612353544764842051),(1284,1612353544764842019),(1285,1121523865061171353),(1286,13208918160367315337286),(1287,91276186993368266130579473),(1288,3383655),(1289,131948912320577),(1290,16107044929),(1291,126450683093057),(1292,2548015),(1293,2941231),(1294,1117019159009239136),(1295,1117019161626460249),(1296,136347495702593),(1297,2596448046424512667979427694968870),(1298,3449209),(1299,1040450275608019079),(1300,698140964632445023),(1301,119311441690777),(1302,100067235602495),(1303,21270122678712561892974101005680992287),(1304,13872496542763753201752),(1305,15237587132714521968702),(1306,36574175435393537763893270),(1307,130870721258093759498108954),(1308,2596450523211359444465491267534904),(1309,36574286196931022469922886),(1310,2596457948433337581042625440620570),(1311,8855473062466563088465),(1312,1080943081916342302),(1313,3481959),(1314,15680263944040574664742),(1315,1040450275608510665),(1316,2596450523211285643983345752408126),(1317,14362091585),(1318,1058466873409683663),(1319,128649974784065),(1320,1053925882802741313),(1321,100617260548153),(1322,119311240405195),(1323,1974367),(1324,824250001340702771),(1325,116562259992721),(1326,2515288693821595292415957181939756),(1327,139103993299117),(1328,91277699689437103546294314),(1329,828762948495417479),(1330,3023151),(1331,15790989454925808517182),(1332,864786790262235195),(1333,105565330604095),(1334,968386083359498375),(1335,128657491705979),(1336,136354878636151),(1337,136354878374007),(1338,1785951),(1339,91277847263391892245962766),(1340,91280762353385084899541006),(1341,9664208927),(1342,102266258858047),(1343,932354533937168400),(1344,1094477525801844870),(1345,13892370462),(1346,1135043461982617785),(1347,139104597450925),(1348,13577348635934796931113),(1349,118211527385238),(1350,3023207),(1351,837771247731761298),(1352,139104596893867),(1353,1121523864993988761),(1354,990878240020242571),(1355,117657543196806),(1356,6752269523437428572296),(1357,3514721),(1358,132504104665257),(1359,105561774104606),(1360,12885958686),(1361,105563317870616),(1362,2744623),(1363,3449143),(1364,102258809692190),(1365,707150362641645626),(1366,3383643),(1367,2892123),(1368,1135026965348048954),(1369,3416379),(1370,105565599572026),(1371,138547122929729),(1372,119859653386330),(1373,3121499),(1374,1134987379708313724),(1375,80273610948704),(1376,2028448957264014187371642338213922),(1377,15906381997),(1378,139102986444973),(1379,138545378091038),(1380,3481903),(1381,93698576846899878155304982),(1382,3383607),(1383,94907281323600021660590106),(1384,69519986919883712622649478),(1385,1117005969500332110),(1386,12885418043),(1387,15495544271484353822734),(1388,114852675792884724251983932),(1389,2596450522303779392819309930921998),(1390,3547439),(1391,12953444525),(1392,139103053766856),(1393,3416445),(1394,139104932823221),(1395,1116998272918749241),(1396,11548112178695171801122),(1397,106114952462382),(1398,114852675792889122835365948),(1399,12215238719),(1400,136347428249630),(1401,136351656632350),(1402,1139547611231617208),(1403,986407080079573139),(1404,824241204979908742),(1405,864786790262235191),(1406,1117025761380720704),(1407,1116998272918937664),(1408,136351656632416),(1409,139103993299149),(1410,1139547611231699122),(1411,3383631),(1412,13356005721448725102666),(1413,3416411),(1414,136352327803005),(1415,1139547611231748312),(1416,136352327802993),(1417,16644055165),(1418,16644055070),(1419,16644964481),(1420,16644571265),(1421,136351656714294),(1422,16174817453),(1423,102266258841646),(1424,12483674175),(1425,1089973926376145066),(1426,113261375381550),(1427,990912328639307915),(1428,12886327359),(1429,108203325499062034197168166),(1430,2454451367624186462040841685172271),(1431,104575551798932479471476767),(1432,121508115734677),(1433,1753183),(1434,15435874399),(1435,1089999759597133854),(1436,1053905541636317280),(1437,1089999759597133919),(1438,136354877939814),(1439,118211795427475),(1440,102816619602090),(1441,842274297670213779),(1442,3481969),(1443,1135026963334561885),(1444,3383659),(1445,309521584070648513799190675530),(1446,133605831188693),(1447,1116994424628682904),(1448,3529495831922844212546332300492814),(1449,3449203),(1450,792727552393306248),(1451,3023211),(1452,1925215),(1453,3039601),(1454,2776758595145195844368274513369763050655367190),(1455,65289669010057027776749704),(1456,124524082331790107717861432),(1457,102816753819802),(1458,2028448957264014187361744988487686),(1459,2028404384168011861222355525255174),(1460,79171279904797),(1461,12886392886),(1462,108203214751035348977377327),(1463,1135043453391888414),(1464,3416435),(1465,3088755),(1466,113945760035721320269103154),(1467,3039591),(1468,1103514961828012178),(1469,767558491468922935149192429615),(1470,1116976274834137143),(1471,9150422825756194070571),(1472,120409073991837),(1473,83569326415901),(1474,85768416772121),(1475,972895731106103367),(1476,801732003204161590),(1477,7600923318221502128187),(1478,801734202495860794),(1479,111225898279992692725637137),(1481,344404639563472819249135329629635605160006),(1482,837732759052410931),(1483,856691383371008017142481829967),(1484,10201325592),(1485,864757652734271518),(1486,12214591542),(1487,1139531116342493384),(1488,986406529451647123),(1489,1117027414004408500),(1490,105559626072093),(1491,85768349671449),(1492,7933045819780329840787),(1493,7969930299079226622057),(1494,85771571437598),(1495,79171279904793),(1496,12953518129),(1497,9335151500016796262570),(1498,105562780737566),(1499,9664462873),(1500,11677720622),(1501,16980344949),(1502,990912328639144083),(1503,7121276478450052571190),(1504,15704342623),(1505,3481963),(1506,995414279334830278),(1507,109412288167125514036142127),(1508,2474721399035485505931348510326810),(1509,3416427),(1510,2974007),(1511,16980476021),(1512,106115154444457),(1513,16980344941),(1514,130870721258093759498174506),(1515,13613976375965979590670),(1516,139104664518869),(1517,856718282523955312747640217679),(1518,13577871088677286715472),(1519,133605831155925),(1520,76171477315281166437613746),(1521,9150449786876590481433),(1522,1094495120404332698),(1523,111225898334040836727767088),(1524,3449191),(1525,69519986937908557633470598),(1526,968390482010407111),(1527,898820941196393601337710624850),(1528,75264598406563314047271062),(1529,121510599164104),(1530,995413729243439254),(1531,7933045821979957477511),(1532,972895728220422279),(1533,69521167673662057454157958),(1534,968389382498336903),(1535,9335047917217715044369),(1536,9150449853405299318936),(1537,121510196510920),(1539,2596450522304591288276824347000894),(1540,869296994879168658),(1541,1859759),(1542,16616688732438838669006218255830958086),(1543,1116998822675251352),(1544,134156726853683),(1545,1094477526070509718),(1546,1094477526070542490),(1547,1139544311555596466),(1548,1139547611231781084),(1549,138551351058529),(1550,1094495120471548054),(1551,1139539913039519898),(1552,133605831123122),(1553,623997044361407791259610415304),(1554,1121530462063894697),(1555,136905573990569),(1556,120410617782426),(1557,1094498968359362743),(1558,8597155617034575487126),(1559,2596457951153937287611640585895992),(1560,2596450522303779527950940601040922),(1561,972895730502123655),(1562,37783285731457754301284414),(1563,2028466290842674116885172300431366),(1564,8634067138824709456076),(1565,1040456322989613266),(1566,106393478589529442245902416),(1567,134702725243050),(1568,702645114417438744),(1569,1040449725517127830),(1570,12765709902292852490266),(1571,111225898316026438285271081),(1572,1099011914909311159),(1573,111225898279994892151955529),(1574,777463220266303735857462722591),(1575,111225898279994892219064399),(1576,61057026490673648194666635),(1577,8966176068551893532811),(1578,106115221495953),(1579,15348267597156779278398),(1580,21270122678719211833604282395885453374),(1581,100616656593031),(1582,100062068219958),(1583,14056995511997110665278),(1584,2596457951153826611658494940250174),(1585,6789090952341408063623),(1586,819738701575233590),(1587,968390481809039495),(1588,16711688345),(1589,1094503917571219669),(1590,1094493471136735379),(1591,12953452601),(1593,13392912725343566807102),(1594,8966176068551625236614),(1595,1040450275608510671),(1596,2596450522303779392825357446234138),(1597,118761685926023),(1598,126035239624324991987449916),(1599,130870573684138420438614038),(1600,1121529913046393045),(1601,8486475169637500305608),(1602,7674534665130284777607),(1603,13208891138769618264134),(1604,1121523865061089449),(1605,111225898279994891749154864),(1606,842273746773524627),(1607,8486331036855090659496),(1608,21270122678712561855950000221925490719),(1609,7748546850544421707871),(1610,981904030141407378),(1611,1139544311555612853),(1612,9298276039463033012434),(1613,1121530462130938039),(1614,1012672734756945604285477224482),(1615,20106865608529699711243525526577840162),(1616,12802616914984861155390),(1617,896342341883292443312474710090),(1618,16980475997),(1619,981904030141407383),(1620,1053937981860438159),(1621,111528129788949442427977788),(1622,819738701575143455),(1623,16174817425),(1624,810743601982406702),(1625,7969822195092963901585),(1626,134156727500883),(1627,133603213615274),(1628,972895731106373785),(1629,828762948696940713),(1630,16711688375),(1632,1581105),(1633,2332724719933924086383570313297926),(1634,139104597401773),(1635,124524082349806706055938108),(1636,8892393620597372199057),(1637,1581113),(1638,106114684625049),(1639,106114214731921),(1640,106115422847129),(1641,100615448510559),(1642,9335174031209609765079),(1643,6494033123002691993736),(1644,20771479616325677961960456857401491490),(1645,2596450522304480576290483232964670),(1646,911162559152462534475478999119),(1647,1139547609688015048),(1648,12953493657),(1649,121510263660744),(1650,856692290618775049775289196573),(1651,12953510041),(1652,12953428113),(1653,968389378673074311),(1654,972895730301067417),(1655,133603213631642),(1656,1121529911972421813),(1657,133603213394067),(1658,139104933011692),(1659,118761684885575),(1660,1062978718233084003),(1661,562182363670296690680491524056165521154122),(1662,1080992019110232241),(1663,9335174029561080512725),(1664,1103511116020621519),(1665,986399382491603098),(1666,129662016957052695708631120),(1667,120956816351372),(1668,13466573562360965169186),(1669,8929206035155875651785),(1670,64383048328715367900954771),(1671,8458391268881625415531563850678367),(1672,12064621030353373036610),(1673,995415378108162204),(1674,8597119583838369095820),(1675,106115422691473),(1676,1121529913046163637),(1677,7707632599821125231956412091564121),(1678,12550750355),(1679,698138216188919903),(1680,10469769281),(1681,1892447),(1683,108505593847455488982925394),(1684,1121523865061097589),(1686,13392867679450681851942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24141dc8a6d0889 0x45c1ff840b075a 0x1514599848d0906 0x29d4034885111ae) (w 0xf0c51484c2822f 0x14042828c930ee6 0x29d42a28b33164e 0x33c5c988e2888b)) (q (w 0x334c4828cdf075a 0x2e741d783c30772 0x141422283ff1926 0x15145998b270a02) (w 0x2b1c5ac8a7511ae 0x295c5ff88df022e 0x1a442888d714ea 0x1a62a28a83158e))) (q (q (w 0x258c0a381451209 0x142c2e888b3147a 0x142428089db024a 0x2ff41dc8449173e) (w 0x29d459986eb0992 0x1a429f860713aa 0x18345e086151772 0x20c463d41178a8a)) (q (w 0x3240a3890517ee 0x29d42a28b3309fa 0xc0c51a4445822e 0x28ac2dec9d91732) (w 0x12fc5ce84cb0fee 0x1424205844919a6 0x275453a8b331852 0x1a429f85450c0e)))) (q (q (q (w 0x24123b9c11701ce 0x113c5fb8a29811a 0x2ccc25d8831012a 0x13f408b80c90a8a) (w 0x276a04ac77314ea 0x174457088b3147a 0x258c04a84bf0772 0x2ccc375850b088a)) (q (w 0x14fc30389d514ea 0x2f0430a8bb900d2 0x1dcc09285450c1a 0x132c3fb85bc812b) (w 0xffc5ce8c7b01ee 0x2c9c2808cd3120a 0x39c3b980c9012a 0x2ccc30389d5022e))) (q (q (w 0x1a429f8a750a8a 0x45e37089da812b 0x18fa222c5d90bb6 0x1bc437a8a3116e6) (w 0x196436f89da8b7b 0x11e44ec85bd0cae 0x132c034853f13ae 0x254245860d1676)) (q (w 0x184459a8b3314ea 0x151c5d745bd8a8a 0x25427f86db085a 0x14fc3fb854514ea) (w 0x16f426f8b9900d2 0xa5406047739666 0x1cf438b80d701d2 0x50c3cc88b30f12))))) (q (q (q (q (w 0x844104896307f2 0x1bc42e085c3041e 0x273c4c884e9086e 0x14fc4eb84791206) (w 0x18545dc812500d2 0x122c3068b3b1782 0x2cd45998a75012a 0x2f0c40a85450c22)) (q (w 0x164c5e980c19026 0x15143088b350b2a 0x71c17a8b9c81af 0x290c06b8579037a) (w 0x195c353863f1026 0x11e437886f50ee6 0x18545dc84b913ae 0x254245860d1676))) (q (q (w 0x15143088b3514ea 0x14fc3fb84170022 0x16f426f8b9900d2 0x9042e140d79666) (w 0x290c5e186230af2 0x1bc437a86eb168a 0x6f40e38b8881d3 0x18545dc8611166a)) (q (w 0x11442a342958a8a 0x1ffc31186211402 0xa3c14a85791422 0x1bac07488130c8a) (w 0x275c23c86f10dea 0x18545dc80690a7e 0x122c3068b3b1782 0x2cd45998a75012a)))) (q (q (q (w 0x91a1fcc5450c22 0x96c10485c30fd6 0x197c14a87910e42 0x191431f828f0586) (w 0xfe42ca85930182 0x2e6406b89db0bb6 0x16f43fb84df082e 0x1bc437a86f90022)) (q (w 0x11e448189cf1322 0x12e4034853f13ae 0x2f0430a8bb909fe 0x254245860d1676) (w 0x184459a8b3314ea 0x15bc08b40118a8a 0xeb421684691402 0x113c4b188b307c2))) (q (q (w 0x241402c81470282 0x2cd45dc8bc10022 0x151430886150c1a 0x120c24680690a7e) (w 0x13fc0928b33096e 0x141a008ca75012a 0x92a060ca750812 0x5e45cc40d78eb2)) (q (w 0x15142258506822f 0x34b214ac01114ea 0x111401885c1037a 0x1fdc48283e7143a) (w 0xfb41ff840b075a 0x2cd459d82950a0e 0x440608bc11a46 0x14fc2a286f10dea)))))) (q (q (q (q (q (w 0x120c245848d00d2 0x2ccc25c84b714ea 0x181c4ea4011812a 0x14fc2a280110183) (w 0x83c5eb401180d2 0x5cc459429597ce 0x195c36e89da87f3 0x170c31f8be70bb2)) (q (w 0x1d3c5e58b710ffe 0x1bac10782490ea2 0x11e437886f50df2 0x29d404a848b13ae) (w 0x1116034853f1666 0x71c5968b5d13b1 0x258c0a38cd3173a 0x219c500807b088a))) (q (q (w 0x1be422883e308da 0x275c23c86f10dea 0x14fc53a80950916 0x131c0738bb900d2) (w 0xf8e59985450772 0x112e22780251a3d 0x15141dc84c707c6 0x2ccc53a8095091a)) (q (w 0x151425e844a87c7 0x2ccc53a8095091a 0x170c5f789da8897 0x22cc2ec820f0ede) (w 0x51c0a0843512c6 0x131c1e1890500a6 0x11e437886f50896 0x4945dc89d7091a)))) (q (q (q (w 0x122c59d83e3075a 0x184459a860d1782 0x1854283860713aa 0x25424180110a8a) (w 0x1a429f8a751666 0x258c0a183f88897 0x219c500807b088a 0xeb4225845108d2)) (q (w 0x2ee45e08b3b07c6 0x183428389d5166a 0x151430386110c2a 0x120c24580690a7e) (w 0x4453a8b33012a 0x2e642368bae87c7 0xee4246890514da 0x25424183ff075a))) (q (q (w 0x102c59980690a7e 0x11162a28a7507c6 0x2f2c6878b0913b5 0x2cec0e385790fb2) (w 0x163c4ea8b351772 0xfac30386110c2a 0x334c00f8b9d088a 0xeb448283b9098e)) (q (w 0xffc20584ff1782 0x441f183ed0812 0x120c24685450dea 0x29d404a848b13ae) (w 0x46034853f1666 0x814107828f1719 0x24451443e38c8a 0x29d404a848d0a8a))))) (q (q (q (q (w 0x113c5b484099666 0x2b8429583b91166 0x13e42a280690a7e 0x2ccc53a80950022) (w 0x204c3b88962888b 0x2d440748205041e 0x275c23c86f10dea 0x2cec5e0801109f6)) (q (w 0x122c034853f16b2 0x2cd45998a75012a 0x112e20480791772 0x287440484df022d) (w 0x219c245844b0b1e 0x11144ed85db0812 0x15143088b591782 0x2545998a750022))) (q (q (w 0x151406080690a7e 0x20e2060c0690a7e 0x28742ed863d01d2 0x181c61189d513b2) (w 0x30422783b9096e 0x120c37886eb1772 0x2cec5e0850b13ae 0x184459a848b16b2)) (q (w 0x25400884f90a8a 0x11144ed8b3314ea 0x151430a80690a7e 0x276c29583f88183) (w 0x280422886eb17ce 0x11b4433846b13aa 0x10ac1d6860d1782 0x25424180110182)))) (q (q (q (w 0x2ccc034853f14ea 0xf8c12440e98a8a 0x202c3ff8add101a 0x2cd45e08b3b01d2) (w 0x280403d86110c1a 0x1bc437a86f91772 0x13ec24589d708f2 0x11b4433846b13aa)) (q (w 0x120c008842b075a 0x30453a8b33012a 0x1854034853f0a8a 0x206426340118a8a) (w 0x25606581a880d3 0x142428384a519c5 0x193c16782b28183 0xf6c1e440e98caa))) (q (q (w 0xf8e5fd84c8822f 0x19521fcc48b0ca9 0x1026245864f059e 0x132436f83bf15c1) (w 0x191432084790cae 0xacc32a44458aa6 0xbd2204c48b0812 0x654446444b83ae)) (q (w 0x14fe10789d288d7 0x62e433818b1165 0x131a17ec2fd1291 0x15161e18bfd0946) (w 0x171a29fc53f12c5 0x182c4e8456f8aa2 0x197e0ca88888b7b 0xeb2375c29911e1))))))) (q (q (q (q (q (q (w 0xae417846f1877a 0x1f240ee81b703e2 0x7240e08b668deb 0x1b7421885328e7b) (w 0x32ac311474f8dbe 0x1acc357858f0cae 0xe5c68883b48eb3 0x1dc65b886428edf)) (q (w 0xb723b9cadd048d 0xf7426347898532 0x71c2aa479987ca 0x130c01481168fb3) (w 0x132c28b41178992 0x202e29585068a2f 0x212424b84a50a0d 0x28a632b8a30920b))) (q (q (w 0x274251ac4a5092d 0xd5c19e4a3d838e 0xf2a1b8c3710522 0x19ac62443cb87b6) (w 0x29d62f986dc94af 0x2a3c36e85cb1765 0x1fdc1f288a30d5a 0x193c0698a75075a)) (q (w 0x228e5ef866b0ca2 0x309c1658cc51189 0x193c06988a30d5e 0x2142451c66b0ca2) (w 0x218253ac07f0112 0x29d653a88d100f6 0x25d2541cb250031 0x2b1e4d188d10306)))) (q (q (q (w 0x28b65168afb127d 0x217251eca3d1291 0x25ec4668afb8302 0x119e5bd8466964b) (w 0x2234593c17d11a9 0x22740be88e4965b 0x153c59685111667 0x2c9259ac70b08b6)) (q (w 0x27da59dc0b514f6 0x1bfc3104b518e1a 0x2dce071816296b3 0x25d25c4c45b087d) (w 0x1884311845b04c2 0x2e463858c4e971b 0xd4c5c9cbd50e85 0x2244664b998d7a))) (q (q (w 0x9dc4c24b9d92ea 0x1c3e74baf90e2 0x9ac0034bb38016 0x9ac4624bb984e2) (w 0x1c4784bc184e2 0x1c3cd4bd58016 0xde45ebc00d0016 0x2aa44644bdf8266)) (q (w 0x17ae1bb85ea9553 0x2fbe12b861303bd 0x1bcc27a8847087d 0xdd449e4bf78df2) (w 0x345ea4bfb86f2 0x2c006879a97ab 0x9ac09983791772 0xe441938321062e))))) (q (q (q (q (w 0x22a25fec31715de 0x2aa25ffc85b031a 0xdbc3a34bfb97f6 0x129424c474794d6) (w 0x1e7c21f4a6b89f6 0x301622f83f317ce 0x234a627c19711ad 0x2dd434e4c71822e)) (q (w 0x238459b8b6f16eb 0x1bcc376828f055a 0xd24649c8e30dee 0x95a655c8e30b22) (w 0x1b7c11c8a6b18e2 0x195c5ba4c718dba 0xb944708b3718e2 0xd3414782ad05ce))) (q (q (w 0x164465583491a3a 0x184c30488db11be 0x2f5c10b860f0c2a 0x1bcc37688cb11c6) (w 0x2ca456a82f90dee 0x1d1c18d831f0622 0x3e44bb4c7197fa 0x19040de828f05ee)) (q (w 0x1bdc37985530af2 0x34400388f4997f 0xd241a58217043a 0x32fc4c28c2b055a) (w 0x32fe3078c0b1302 0x1c669c00d11e9 0x32fa66fc217043a 0x1a744108a11101a)))) (q (q (q (w 0x32fe37b86ed0b22 0x32fe65f861312fd 0xc6c18f898705f2 0x2b544ac8b290622) (w 0x2ff4638836f0e8e 0xa4536897699c7 0x16436e88f50bfa 0x338c32b859f04ae)) (q (w 0x34741a682e5118a 0xc4418d8cdf0692 0xdbc4ac8b290e8e 0x338e5fe8ad518e2) (w 0x334e003800b19a5 0x338c687c6091305 0x2ff4638836f1652 0x182465f898299c7))) (q (q (w 0xd2415689850cb2 0x337c18f898705f2 0xc6c5948ad512b2 0x338c4c487470622) (w 0x2ff6638836f17fa 0x301637c86ed1809 0x31c63288c211509 0x217265fc60f1301)) (q (w 0x1c8a0c6c8ab031a 0x29a44ac47238596 0x338e252849494d3 0x46a5eccbd90cf9) (w 0x182430040398072 0x1b7411184311a23 0xd22548ca910dbe 0x7c412b4d1f8596)))))) (q (q (q (q (q (w 0x2f6433d4d2383ee 0x117423289aa8cf7 0x144428988c097b3 0x45e22981169a4b) (w 0x29a2229cc0b0ca1 0x175c30b4a6994fa 0xc426d804494fb 0x144c4544045898e)) (q (w 0x1f540dd4d2b92c6 0xfcc21e47d58e42 0x34be24783e29a5b 0x10462848c290821) (w 0x1a698c1d505ed 0xd2a699c3230652 0x251a69acb63056e 0x273269bc92b06ee))) (q (q (w 0x146e69288b10a36 0x1da692c65913d9 0x34e605680b3085e 0x1802127c24f1a3d) (w 0x1b7410f8d3b8862 0x34f61698d1f0dbe 0xe3a69fc1771291 0x350e4408d4197fa)) (q (w 0x35163a38d4110f1 0x1d1c6a283791a85 0x22041bc88789a87 0x32d632b8cb49a8b) (w 0xdae4a3836b12f1 0x1d1a28dc51b168d 0xca41c94b478722 0x35262ed88dc9a8f)))) (q (q (q (w 0x9c45ef824f071d 0x2bbc3a38b4704d6 0x1b7469d86de849f 0x9dc0bc8858968f) (w 0x1d1c1bc8d4315de 0xe3a5efc7470722 0x31ec07f4d3b9a7a 0x22c3cd4d3d8986)) (q (w 0x9bc5eb4d43811e 0x2b84299426f84ea 0x9d6257804d0856 0x1ab435783e503e9) (w 0xb1420e83d483eb 0x1b44310822d03d2 0xf5637f86230da6 0x1e6a20ec1410a0d))) (q (q (w 0x188a6a5c08d0122 0x353e1308d4d8b22 0x3546140828717ad 0x1b826a9c03d0235) (w 0x234a13ac6dd04ea 0x22926aac479097e 0x18142d948a58d92 0x19dc36e45b38c6e)) (q (w 0x1abc1918ba49aaf 0x35665a98644974b 0x13a429984ab1749 0x242c5b144e982a2) (w 0x2e9630486ad1a3e 0x235444f84e911ad 0x2e942d58ae1009a 0x17bc57284310cee))))) (q (q (q (q (w 0x65446644e99aae 0x65443c4ae590f2 0xca41968ae4974b 0x235c2d686b31aaf) (w 0x355e6ab88d69ab7 0x18dc6a882851769 0x20c46ab86ad0db2 0x2ed646b85ad1ab6)) (q (w 0x17e46adc7f711a5 0x1b826afc6db1abb 0x35526b0cbb51aba 0x71c2be863f075e) (w 0x236c5218b71166e 0x181437d8c57118e 0x1a2c46e86bf0c12 0x65446b4d5591c2))) (q (q (w 0x1aca6b1c8cd10f2 0x2f5c2d68d611aae 0x2a7c6aa44e989d2 0x1acc32b866b0652) (w 0x23240088603184e 0x13a42d68c891552 0xc946b144e991ae 0x17bc36e4a9f8646)) (q (w 0x19dc54f86ae9553 0x357a274c4e917ae 0xe3c4664a9f8d46 0x227c46b8d55831e) (w 0x16ac3548a9f009a 0x357436e46a989d2 0x2ed45eb4a9f8cee 0x18da54fc4e9153e)))) (q (q (q (w 0x18b43704bb59aba 0x64c43c4bb5976a 0x214446984df1aaf 0x200446b83ad08e2) (w 0x13a45da83e10c56 0x21e2274ca9f0d52 0xfcc27a462b970a 0x200613c83908d53)) (q (w 0x236a54fc4730759 0x50c2824b858b4a 0x1a246938576976b 0x12400283c89a4f) (w 0x176c66d4d5d8932 0xf942da4cdb8dfe 0x358610785c29abf 0x1bea6b1c51111a9))) (q (q (w 0x1840a74d658d7a 0x232c35e88e49acf 0x276c38389fc9ad3 0x2adc4bd4d6b9626) (w 0x291437d4ab79836 0x2fea522c6bf0aa6 0x134443c4c1b866a 0x192c06982b89adb)) (q (w 0x1ffc3104d6f859e 0x35ce06884c29ae3 0x35d625f83dd1905 0xe326bbc55d0ca9) (w 0x32c15c4d7984d6 0xe2a6bdc2f505de 0x3dc0904d7d84fa 0x9fc5eb4d7f806e)))))))) (q (q (q (q (q (q (q (w 0x1a345c24d81850a 0x2f5a5c2c8c915e6 0x236a6c1c3290646 0x344174d858c16) (w 0xca41918d330016 0x12fc1ee86b29b0f 0x362e1ef80409b13 0x29ee53d8c4f10a1)) (q (w 0x1ffc2858bd30c49 0x2f4e22d8a33104a 0x313e13e82830265 0x48a277c6c909dd) (w 0x13841928d8d81be 0x158e11c85629b1f 0x29aa653c4b9194d 0xc5c5df4a6b81a2))) (q (q (w 0x29ee53d8b24977f 0x2cba3e6c6710f99 0x1bfc5f34b258a86 0x231600688c4965f) (w 0x2bb21b8c6bd06e1 0x1bfc56c4aed8dfa 0x2f9e07e8d3095b3 0x339225ac4d90969)) (q (w 0x1a1c0e14ce58a86 0x18be008862e8387 0x358217ec37d05f9 0x1c146a74d318d8e) (w 0x358626d8d889a9f 0x18f241fc39b107d 0x1c2c66e463d8d7e 0xfee1cc83fa99bb)))) (q (q (q (w 0x45a69dc1b91a75 0x1c145244117804a 0x13be1ba84ee9493 0x201a617c6fd185d) (w 0x1c2c41248078dfe 0x21563628854904b 0x3362259c7050965 0x15942cd4cd98ace)) (q (w 0x215e2b388568b37 0x2e625c6c70b1719 0x67439e436986d2 0x23de2b288f68e7b) (w 0xe0219dc6c30675 0x14f459a43818dfa 0x1d6637f8758966b 0x2d723c3c6bf0f0d))) (q (q (w 0x14f45e94b5d8d16 0x25c00180989733 0x2663858c4a812f 0x339225ac52d0969) (w 0x1bfc22a4bd38d76 0x312e26d8d0a88ab 0x18f25c4c53d1711 0x150c277463d8e0a)) (q (w 0x30be35b8c2e89df 0x2152412c53d1049 0x1c0c1b448558a82 0x336e35c8cda86d3) (w 0xa52522c6891489 0x1c1421042958dfe 0x2e663858b988843 0x104a672cb4f0719))))) (q (q (q (q (w 0x230227ec06109fa 0x2f826c4c9db02ee 0x946754be19842 0x36462c8857699d7) (w 0x21d26c9c5530af1 0x32c26cac9b108ba 0x7726cbc315061e 0x131a6ccc2b9000a)) (q (w 0x9417a4d9b8792 0x367e0eb81f49b3b 0x1f6c2204da185ea 0x368e07d88d28fb7) (w 0x1da639787690615 0x27f26d2c39115a9 0x27426d3c9e90b22 0xcd45904da988b6))) (q (q (w 0x7363a481cc9643 0x268a2c5c58b0b41 0x238a2d0c86708be 0xc3c1c747498b22) (w 0x9ac6d6cbd71b57 0xdd46d28b2104e2 0x27e21bacad51836 0x207a56ac9e50b22)) (q (w 0x2c86003800b001a 0x13da60dcb2f1311 0xfcc2e34da587e6 0x36c625384c29b5f) (w 0x36ce6c0837b1961 0xd2a6dac0c90695 0x2d060dc8b411216 0x1406481dd05d9)))) (q (q (q (w 0x18246d58aee85db 0x2f461428bd09b6f 0x36ca6dcc0f905e1 0x36dc304827f050a) (w 0x365c1bd8bd69b67 0x2bbc1c98b1d062a 0x365e6d98db70c12 0x171a638c2ad18e1)) (q (w 0x17ec37047ef8fde 0x17ec33d8a869b67 0x36de27c84be950f 0x147428f8363193d) (w 0x1bb436886d30c46 0x19645d943638de6 0x2c006881f157a 0xb941a4451d800e))) (q (q (w 0x207e02c851f84ae 0x1c005800d0355 0x36ee15088c4993f 0x36f64fb865913e5) (w 0x188a138c2710725 0x154c2c8864116b6 0x2d6e37b86f30dda 0x36fe46a8379128d)) (q (w 0x308a6e0c65912a9 0x164434e4c23895e 0x3716245864e9b87 0x141a6e3c48b18f5) (w 0x93c5fd4dc98286 0x32e623c8cb89b97 0x235c43c8bfd1aa9 0x2d0c531879a9b9b)))))) (q (q (q (q (q (w 0x2b643f48b2e94c7 0xff610e83fc8fd3 0xdd44658d411652 0x35066e6889f10f2) (w 0xdd44658a631b95 0x298e6a0887917fa 0x298c6a0c38f1651 0x2ca2531c87917fa)) (q (w 0xa0c6d64dcd8722 0x37340c9885104fa 0x2ca453188d71b96 0x36b6156834894c7) (w 0x88c6e6c2330721 0x16fc01582f09b9f 0x36ec1784dd1855a 0x23526e9c02b03a2))) (q (q (w 0xfb41f9879b1092 0x234c2e080fd0972 0xdd446586f31692 0x375e13287909bab) (w 0x6465fe819110f1 0x9be6cb826f1651 0x234a6ecccbd1651 0x85c1a486af11ce)) (q (w 0x1e6a473c3751196 0x376e01280c900b2 0x239a6eec2f7069e 0x184c2d883e507ba) (w 0x232a473c1b51bb2 0x23326ecc3751bba 0x153c46b41918322 0x190426588151536)))) (q (q (q (w 0x238c28586570d66 0x163c2c886e10dba 0x1bb4597862711ca 0x237c37c86f70de6) (w 0x1ab240ac8dd0aa6 0x195c36e8b6f11ce 0x20543ff880d0c82 0xa3c2a9845f0322)) (q (w 0xd2446e88db11a2 0x1bcc30786130c2a 0x237c11c82590dee 0x9b442881b904de) (w 0x9ac3a38dad11c2 0x37761ba88cb042e 0x45c4694ddf9652 0x45e21b80590f36))) (q (q (w 0x6f40fa87490af1 0x11e408b82570a3e 0xa3c32086450cae 0xd241a68d1d166e) (w 0x186437b86f30c1e 0x232c6d688e10ad6 0x28444068ddf06ea 0x232c59482170e8e)) (q (w 0x64440a411786ea 0x94c12a8dd9051e 0x238431285d90c32 0x237459788e514ae) (w 0x2ca460587470c1e 0x9a4313859111c6 0x232c376845f119a 0xb4c328419186ea))))) (q (q (q (q (w 0xdd412788ca84a7 0x9a633d86dc84ab 0x1bdc37986ed16e9 0x1d2656182688cf7) (w 0x2b8c31e851111ad 0x20566cb88df1046 0x15662ac8a6b0dbd 0x130c26483db17e5)) (q (w 0x37346d6874896eb 0x232c1878bd70632 0x90c2e2474986ea 0x227c280836307da) (w 0x2354321814308f2 0x2d244068ae3168a 0x20844118829102a 0x1bcc46c88c3119e))) (q (q (w 0x176c1ba88cb0dee 0x235a121cd9711be 0x231c121869f09a2 0x237465588db0c26) (w 0x21e417c86f70dda 0x238c6cb88df17fa 0xa3c1a688e5044a 0x36b44708b6f0692)) (q (w 0x89618c83751196 0x896112860f14c5 0x12ac121c3db09cd 0x234c1b1c4c30992) (w 0xd24173822514d6 0xc645fe8dad069a 0x1d246e683751196 0x227a112c30f17ae)))) (q (q (q (w 0x36b44654187830e 0x2f9c46943db86ea 0xbdc3a4c0c90f36 0xd2412882f6902b) (w 0xdd446582251652 0x64408b87fe9047 0x207c3cd808f10a2 0x18246ee88df0a3e)) (q (w 0x184c468834d11b6 0xaac6dd8615042e 0xdd446582251652 0x208c10e87488323) (w 0x2ca40c883490696 0x6461ba88cb044a 0xdd446588150695 0x64418a8b2903e2))) (q (q (w 0x2a4432b867a844b 0xab464988e1166e 0x232c10e8225051e 0x164430782f906ea) (w 0xc74471861311b6 0xc54594860911be 0x10c45dd42258322 0x2cdc14786010cf6)) (q (w 0x36b41a4826911c2 0xdd446582251956 0x183c0da81b705f2 0x238c30988db0b22) (w 0x2ca430488df063a 0x12520c8c191062a 0x24bc33e422589f6 0x93a28fcb4704d2))))))) (q (q (q (q (q (q (w 0x6461ba88cb0322 0x1343a4cd55113d 0x6446aa48158322 0x205426d88d2903f) (w 0xe3c6ef823c9047 0x227a11ec19102ae 0x36ec11e881f903e 0x1acc35785af0db2)) (q (w 0x232c1a683491046 0x20540c8825506ea 0x20563098d40847b 0x235a11ec23d11ad) (w 0x3f4469481f903e 0x17f46e9882385ea 0x9540c883751196 0x24be0138d9c9053))) (q (q (w 0x8e43ff874b022d 0x237c6dd88d71722 0x1acc2c785ab0b5e 0x1e6c41483ad0bb2) (w 0x236c40f834d027e 0x19d468e83490dc2 0xdd4465823d0dbe 0x20a46ad819104aa)) (q (w 0x34741a6813f0f36 0x232c11e86e1103e 0x312c469411786ea 0x20a41d6811711a2) (w 0x207c5c0813f0f36 0x34741a682551b5a 0x8f436f86750dc2 0x205208bc3751196)))) (q (q (q (w 0x19fa08bc1170322 0x1d2211ec2ad0542 0x12b411e8347027e 0x45c46b879b0d5a) (w 0xdd4465819104aa 0x6e46e982ee8e93 0x1ab42568629047a 0xdd446587491ba2)) (q (w 0x8f608b82550322 0x7640fa8d971651 0x7ec6a341f583aa 0x2ca46cb88e717ae) (w 0x1a8c0fa82ef0542 0xdd446582550322 0x95c1378cfc8e93 0xbbc15087490c26))) (q (q (w 0xdd4465892f03ea 0xf9435182550322 0x37543ff41f5847a 0x21442ed845f0c42) (w 0x183c04588dd166e 0x236c2d881fb04ae 0x16fc1f2858f0dda 0xdd446582550322)) (q (w 0x16a45eb426f91be 0x234430488e704de 0x1a8c08b88e50c2a 0xbd40fa879b047a) (w 0x9540c882ef0542 0x7d653183751196 0x1a8c0c886091b3d 0x7d412a823d14c6))))) (q (q (q (q (w 0xea41ed867e83eb 0x1acc35785b1187e 0x6441ba88cb0c26 0x7d4304811704aa) (w 0x129c6ba88d2847b 0x185435986af0cfe 0x6dc0e785bf0c26 0x6441ba88cb047a)) (q (w 0x298c0fa811704aa 0x7d66d182f0822f 0xdd446581170556 0x7d208bc2550322) (w 0x232c12a82ab0322 0x24bc3cd41f586ea 0x365c3048b28847b 0x16441edc8df04df))) (q (q (w 0x232a33fc11711c6 0x9a23a4c3750692 0xe3a134c51f0472 0x2056466874b8322) (w 0x2ca240fc26310a1 0x1cbc0e648298c1e 0x15e46c885df0036 0xc141838a4316b6)) (q (w 0x190433d881306fe 0xdb441488dd166e 0x1d24147881506fa 0x230c33f826f11be) (w 0xb5c37b86f311b2 0x36b4470811711c6 0x6e1ba88cb04aa 0x9540c880590479)))) (q (q (q (w 0x6440ec8822839b 0x8f612a801b11b6 0xc1659481910719 0xfcc1bfc61111a1) (w 0x18f44198aad09ea 0xc1413488e50a2a 0x4fc0a3889f11aa 0x494309823d0f36)) (q (w 0x1bcc1a4834d0542 0x7d408b88e30df2 0x237400d88db11c2 0xdd446582551b5a) (w 0x9bc46f860b0c32 0x234a00dc01b11b6 0x95c0ea82eb07c6 0x18540e682690ab2))) (q (q (w 0x20a430c82a103ea 0x1d2c59486130692 0x238400d8b6f069a 0x232c08b82551b5a) (w 0x1e6a00dc3db06ea 0x75441141178192 0x9540c881f50f36 0xdd44658b29043a)) (q (w 0x3ec178401b8036 0x6e3a5801a8323 0x1bf435b8c5f15d9 0x13cc65a86d4839b) (w 0x28cc3de883303eb 0x73211ec6bb14ce 0x28cc66341cd8d06 0x182c46e42558d76)))))) (q (q (q (q (q (w 0x1ab431486b284d3 0xc1614c82de85d7 0xf6e189831d193d 0x14563fa87a70885) (w 0x1c005800d10f9 0x2c003882e8ab3 0x1c0d34629801a 0x1c47d467f801a)) (q (w 0x250a37cc00d0016 0x92a397c9a7038e 0x2c7c00c47499436 0x205609388b08e97) (w 0x203e320880f048d 0x2f22356c66b0d59 0x208e1ba86c7041e 0x20a64d183f3137d))) (q (q (w 0x239e1ba83771279 0x351a40ac1351029 0x2f3416e48fb850a 0x1a2c2a981c71a62) (w 0x1f92497c29906ee 0x7ac2d1841b093e 0x171c322864107a6 0x24bc12385790afa)) (q (w 0x2b2435f8553041e 0x2dc43b28bc31486 0x71c14c82dd0ec2 0x361a1e9c3770d1a) (w 0xd245ea83d30c06 0x1df43e18b051766 0x18640d481a70f1e 0xc6409982f90d1e)))) (q (q (q (w 0xe3c1918329193e 0xe3c1948323000e 0xe3c19183290016 0xe3c1948323001a) (w 0x182465843d38c0a 0xe3c194832307a6 0x168e6018c7a87a7 0x25a21e9cb1d07a5)) (q (w 0x27923b0c6c30d7e 0x83c4a7477d8d1a 0x39c26147e5927a 0x340038abe925f) (w 0xdd43c44a638016 0x4ac09a889e8f13 0x71c075889295db 0x5e40be8866963f))) (q (q (w 0x2f26005800e96b7 0x2f3626887070a9d 0x2c00680070f85 0x2ece0068bb29807) (w 0x2a961248aa5087d 0x279a3b9c7730e85 0x141262fc955038e 0x324e2458c2916ea)) (q (w 0x32ae1ee83e513fd 0x32c61ec83e113fd 0x32d61ba86ff1ac9 0x15e2474c37511d1) (w 0x195c608463b8c76 0x2fa434e875b0af2 0x305a3adca25154e 0x5ec4474c118552))))) (q (q (q (q (w 0x86c6d64cc791ae 0x79416381ac99fb 0x3dc0d34d418ad2 0x16a43cb4d5581e6) (w 0xc9418980fe8b53 0x2c626adc0090006 0x268a6b2cab70cee 0x12b433c4d878112)) (q (w 0x56c03885308cf3 0xdbc00d4d9182be 0x367e1bd801a9b3b 0x27826d1c52b0dbd) (w 0x92c53b894f038e 0x374e0fb828a9b9b 0x3756386870913e9 0xa2a6ecc5db1a61))) (q (q (w 0x377605880af03f2 0x25726efc2770721 0x194a6f0c375049e 0x32c2614de3855a) (w 0x302c2e982229bcb 0x30060dc8c009bcf 0x1dd6364877509e9 0x1b526f4c50b02c1)) (q (w 0xd7c64e4deb8a92 0x3276331883e86bf 0x1eda29bc4610a6d 0x1f4c0dd47b78cae) (w 0x196433287d49bdb 0x37be153834a8fab 0x1c8268dcd1b0a9d 0x56a17dc30105f6)))) (q (q (q (w 0x4ec1a54df180ce 0x245e35c89169be7 0x1c426fac2fb0f21 0x28dc3a14df78262) (w 0x234c0c189b2946f 0x308424a4df992ee 0x2c2c0fa4dfb8caa 0x6f412b41f595c6)) (q (w 0x19bc19186ae9bfb 0x380607787109bff 0x402701c23702b5 0x144c4524e0581b2) (w 0x381e33586de8a27 0x370a704c6d90d55 0x1b0c4dc4e0b8e0a 0x383e191838e9c1b))) (q (q (w 0x2d9a708c5f519e9 0x2d9e07680ef0602 0xb82709ccc10491 0x5b41714c6f98de) (w 0x4b46fb416d849a 0x385612c87f89bef 0x7140df8df70e31 0xcf41b8816d06b6)) (q (w 0x1cac3b38add18f2 0xdc61ba86bd0e86 0x153a700c0ed1c01 0x83c5c94e17899e) (w 0x97c42b4b9386ea 0x156e2ad88a29c33 0x20604180810e39 0x381c2188ac30c01))))))))) (q (q (q (q (q (q (q (q (w 0x15842c6460199ea 0x4d40fa45618c16 0x4d456786bd0a22 0x2c920fac6bd06ea) (w 0x1ec426a4ac387e6 0x97412344d58e82 0x2a7a12ec29d0e7a 0x1bc058429d88e2)) (q (w 0x1cf616986dc88e3 0x1ab470383e50099 0x34242f646ad95ea 0x1b241f98bc68bdb) (w 0x1ec61888d8c8e83 0x2a7e35c86bb1389 0x272a567c6b71391 0x36ea5e3c9fd0a22))) (q (q (w 0x1aec36a4d09842e 0x1aec5674dbb8a22 0x1ae435b89ec959f 0x38762d786b29c37) (w 0x21ba1f4c3e90081 0x2f665ec886108b6 0x2b3c4e686c113f5 0x387e37f89d4959f)) (q (w 0x220212ac51104a9 0x221249ccb7d1272 0x19fa5becb7d17c6 0xc94357467f8016) (w 0x1b144f64be38cee 0x17dc3134e218d82 0x1a340e38ada8bef 0xa0414388c495b7)))) (q (q (q (w 0x389636289d29c47 0x389e34186c10e85 0x38a64d086c51351 0xbba645c2611915) (w 0x1fc42e4e2b834a 0x9845ce4e2d92ea 0x358e6b188e49c5f 0x38c645d8129138d)) (q (w 0x2652262c3c90989 0xe6e1cd898f10aa 0x38ce4d9870f12ed 0x23a23a4c7490af5) (w 0x1af44e64e35851e 0x229c34388be9c6f 0x16962d286b29c73 0x1b4436a841f0bd1))) (q (q (w 0x11c61408470883f 0x38844e286bf1391 0x388622880ae8bd3 0x52271dc06f02c1) (w 0x2f220a4c003000a 0x53a5e4c007001a 0x11c271ec003000a 0x1c40ae447188de)) (q (w 0x10d46838d669c7f 0x390e01e80b49c83 0x1494722c0e102b9 0x392606f81189c8f) (w 0x38da715c1a91c55 0x2dfc4f74e378d92 0x32ce18d8cb296ff 0xa9618882a51b71))))) (q (q (q (q (w 0x2afa6f9c2ab1be5 0x2ba725c13f0276 0x39040b04e4d80ce 0x1a2c14c88e89c83) (w 0x1c5c39881389c9f 0x1c5e35f88e08273 0x65e0c78197109d 0x1cc62ae81d90355)) (q (w 0x163c5c28cdd11bd 0x36163468d84970b 0x13ca70bc4571c2d 0x1aba661c4f51986) (w 0x27c2728c3250cde 0x2a7e54f89cd0d8a 0x394e25584b10235 0x39564f586c5138d))) (q (q (w 0x395e4fb86bb138d 0x39664d485db1355 0x396e4a182ff135d 0x25164da868d1289) (w 0x2c003800d0ff9 0x238c34288da936b 0x1c00687d09cbb 0x265c5604e5f8016)) (q (w 0x2a3a560c91113be 0x3986327865101a6 0x1e12574cae90619 0x324217dc28f05f6) (w 0xa3c1568959041e 0x5dc4554c918d8a 0x31361078c4c9cc7 0x1fbe10787ef1649)))) (q (q (q (w 0x1b42732c6c312b1 0x4fc47a4e679576 0x39ae119867e9cd3 0x2c006868b0f9d) (w 0x2322736c133000e 0x39c64708e6f8d16 0x39ce34586891299 0x1df6739877d12a5)) (q (w 0x18a273ac1c71b25 0x27b273bcbd50d8e 0x27b63b0896d0d8e 0x22ba73cc6bf13e1) (w 0x232a73dc8d102ee 0xa0c5ea4e7d82ee 0x27ac1e989ee9cff 0x5dc45c4e8193e2))) (q (q (w 0x5dc4584e8391ba 0x370c4f74e8591aa 0x2c82743c9e113d6 0xc841938bbf0d0e) (w 0x272c34389469d13 0x38e60bb8e389d17 0x3a3646e86c71195 0x3a3e0bb8181109d)) (q (w 0x272a748c1b9168d 0x21b2749c9ef0d8a 0x1b144e14e958302 0x207c46f4e9793c2) (w 0x38e671c8af2903f 0x22fc471812706e5 0x25a21b9c96f13fa 0x60442d4e998d7a)))))) (q (q (q (q (q (w 0x2ac05284349d37 0x1b1c35c89709d3b 0x1c2c38089f69d3f 0x3a8e6c488e49d43) (w 0x3a964b5820f13d5 0x3a9e4ab868713f9 0x3aa646e86b911c9 0x232a5d6ce8f1759)) (q (w 0x2392747c95d0112 0xa5446f4eab965e 0x393a756c8cb11ca 0x1b0c4704e4f8d86) (w 0x2ac671b8ab09d5f 0x23526c2cd851191 0x27ea71bc8cb0d92 0x25b2758c6c30d7a))) (q (q (w 0x3ac675889710d6e 0x2b4211803d08e9 0x2da44594eb38162 0x21825b4cbad11ae) (w 0x219275ac8d10302 0xd3275bc8750d76 0x260a75cc205024a 0x25b275dc897032a)) (q (w 0x221275ec6c10d92 0x272275fc18302fa 0x3b0675e89610d86 0x27d25d2c1831749) (w 0x224a761c9510d0e 0x2402762c8810d1a 0x3b1e006800b000e 0x5f4426827d0ab1)))) (q (q (q (w 0x5dc43b4ec98302 0x18ae3158ecb82fa 0x1aa238bc71711b9 0x19fc1a446a98d8a) (w 0x9f41448e5e9d9b 0x3b461418d469d9f 0x21326abc1811aad 0x3b4e6ab885102fa)) (q (w 0x3b564d0807f10c9 0x219476a82630495 0x396436b4ed7938e 0x12c40714ed99362) (w 0x2f6276dc15b02c2 0x3a6276ec27d04fe 0x187434d4e999d3e 0x3b7e4228a2518c2))) (q (q (w 0x2a1a770c8c51609 0x946094a878372 0x386c73c89fa9dc7 0x3a7c74c89f093f7) (w 0x132401783e29c37 0x98c14a4e7985ea 0x2152232c07b08ca 0x10940324e998d0a)) (q (w 0x25c409a89cc9d3f 0x259c342896e9dcb 0x3ec07e81aa9dcf 0x1a0c34289e49dd3) (w 0xdce1b989ee9dd7 0x140a776c68913f1 0x83c4f84eef8282 0xbc37a4ef192e2))))) (q (q (q (q (w 0x279a779c9130f92 0x2d024f3ceeb1dda 0xf042634b418542 0x231400387628783) (w 0x2d865198b609dd7 0x193a2cfc59f168d 0x3bb63358af5194e 0x90e26182430991)) (q (w 0x258277ac59116c1 0x36c433e4d2b9a56 0x1b346b84db19746 0x164452488251466) (w 0x2f5a6b8c45b0d0a 0xc3c18a8ef799d2 0x355c428817d071e 0x153a77cc17d0206))) (q (q (w 0x3b7e5338a9b1dbe 0xf1e01684bb078d 0x2f260c08ce11791 0x1da277dc2390519) (w 0x3c41514efd83da 0x3bfe0c0884c8547 0x2625c7c591171d 0x1dac39f83a50bce)) (q (w 0x2d8433186650616 0x164429b88211462 0x2663428a330ffe 0xc2e34285910bed) (w 0xe966478d991af5 0x4622fbc5db1a49 0x2b74709476b81b2 0x15646748efe9a4b)))) (q (q (q (w 0x21e41c7830f062a 0x257a673cef919ce 0x154c3c3495f9c1a 0x36662ed8c608f0f) (w 0x2922706cad9138d 0x109427e4e138cb2 0x35060ce8d4089fb 0x3b3a744c32b1d11)) (q (w 0xdd419f4ecf8506 0xd061ba8340867f 0xcf21a1c3750685 0xdd453b433d86ea) (w 0x1e2634587889df3 0x144a696c5411a59 0xf4c54345138a76 0x36d60658db49dff))) (q (q (w 0xd2a182c68b0609 0x1bfc29b4f018542 0x35363828d4c8a6f 0x3afa70bc7071c2d) (w 0x1c145c74ec99d92 0x24ee35e893a971f 0xa522c5c5650b15 0x33c176429586ea)) (q (w 0x1f560d187d485db 0x2e4a3bac3750ee9 0xddc56d4b938d8e 0x31363628c4c95b7) (w 0x17b23f7c6c90fdd 0xdd463c45ed8ace 0x37361ba8dcc98f3 0x952606c1a11819))))))) (q (q (q (q (q (q (w 0xdd451b42558e02 0x119e3468466946f 0x3ab228ac5410a29 0xdd41094ead8036) (w 0x5b61bd816c8427 0x330a1bdc7071a35 0x14ec0fa4cc38d82 0x1486386852083eb)) (q (w 0xc12222c6bf0889 0x14f470b430586ea 0x346e3808dba8a7b 0x1f52354c5410d51) (w 0x1c3464547d58ad2 0x31361ba8c4c9917 0x95248bc6ff122d 0x150466142558a76))) (q (q (w 0x7d638081f48a77 0x10fa2a0c5431921 0x23141a4454388ba 0x33ac01480689923) (w 0x8d611a867e80d3 0x150a661c8c51d99 0x150e42d895d00fe 0xe426ddc2330445)) (q (w 0x2e3c4e34e178c5a 0x3b364e188651396 0x1a6a781c5db13a5 0x1b0c42d456d8ada) (w 0x1b0c4414f0590e2 0x1b1c4414f079132 0x1b244324f09912a 0x2d146a64f0b90b6)))) (q (q (q (w 0x347409f81a89e1b 0x213a68ec34d0692 0x310443c417982f2 0x23940b888c0909f) (w 0x213c0b881789883 0x213e15581a882f3 0x386a1eac3d50d39 0x2ccc4ed4f0f8c1e)) (q (w 0x3c4e35b89f69e23 0x2f8278ac6b713f9 0x2d06156855d1682 0xe9278bc17d1135) (w 0xed21d2cd7b03de 0x1ec46f47958f2a 0x189c70c86209af7 0x16445038a090d3a))) (q (q (w 0x3c662428c829c33 0x140278dc3ed00c9 0x117c7564f1d8916 0x237440f885111a2) (w 0x2b7477c4ead94ea 0x3ab675688de9e3f 0x276a523ca470759 0x6144284f2199ce)) (q (w 0x5e60bc889f10f2 0x238c46d801b1491 0x29e446e418591be 0x32ee65d8c8e94f3) (w 0x270a791c28f1899 0x1942792c9670d92 0x3c9e6628c9f118a 0x298c447827d16b5))))) (q (q (q (q (w 0x36ac673839111ae 0xc561c78315062e 0x2eca18bceaf1195 0x275a6d5cbd50d86) (w 0x274a757c9630d86 0x2762794c9630d8e 0x1aa2795c9d10d0a 0xaac0c84f2d8256)) (q (w 0x220c0be88ca8323 0x3cc607d8af69e5f 0x772572cebf15c9 0x384c4c241dd83e6) (w 0xc545724f339312 0x91c717824c9e6b 0x25fc79989829c5f 0x3cde18a8b289e67))) (q (q (w 0x3ce64ac81951105 0x2f842df8251187d 0xab4605845318e2 0x15747808be0987f) (w 0x304a629c2ad18a6 0xd325f5c2ad17d6 0x3cee0a38f018442 0x3cf615580fb0ec5)) (q (w 0x3c6a79fcd9d1305 0x4fc0458b4b00ce 0x23d44c088ab043a 0x5dc4bf8989130a) (w 0x183c00d8a7b06de 0x2ca479f8bfd1686 0x349a5a5cf35062a 0x19642a983af08f2)))) (q (q (q (w 0x3e426384c30b22 0x25fc4c489851302 0x183c00d836f12ee 0x132c5948f3f0de6) (w 0xdbe79a83151696 0x26244c286b71e65 0x349e35b8e129697 0x3c45a1875f1919)) (q (w 0x238469388e48ebf 0x2d2c5a1c18311b6 0x284c18a836f1a4f 0x384e18a836f1696) (w 0x3e426185b90ec5 0x26144bb86590b73 0x3e457c4f1b9312 0x2b3c3af8f3b152e))) (q (q (w 0xd7c3c84a9793f6 0x17940e689091326 0x2b542c88da70b3a 0x98431386250aca) (w 0x16762658f1a86bf 0x13342a4854d06bd 0x28cc3ff8019099e 0x279c62b8b710b3a)) (q (w 0x16e44db435f862a 0x2dc41af8dbd13e6 0x279c79a8a9718ae 0xd7e70984cb06de) (w 0x164432c85db07a9 0x25fc4c489851302 0xf564b9897d11e6 0x26644f28dd71a99)))))) (q (q (q (q (q (w 0x19642fb8537122a 0x133c26685690d2e 0x167630789fa8ad3 0x33622b4c6650ad1) (w 0x24344ca85b9858a 0x1b4425986d51d0e 0x133c26685691b32 0x28cc41988210ffe)) (q (w 0xf540c188e513ce 0x1ffc2a68549099a 0x279c51988331042 0xf5618a859d0c1e) (w 0x130c4f5847918b1 0x27cc4db860f01f2 0x16741ea89e31b7a 0xdbc70984cb06be))) (q (q (w 0x22aa1afcf3513ce 0x23d40bb8c53027e 0x4fc629436f919a 0x63c0c1879b113e) (w 0xd7c61f875f06de 0x284a1afcf35062a 0xc545348b4b1686 0x6f452c436f86be)) (q (w 0x2cac32c86430d3a 0x25fc4c489850b22 0x15a6509898287ab 0x3e42638ef30985) (w 0xc541b784cb1bf2 0x25621b7c35f1e6a 0x17de1ba859d9b3a 0x242618a835f1a4e)))) (q (q (q (w 0x242418a8a131695 0x242618a835f0bee 0x26de17b80d30f91 0x27941a986591bd5) (w 0xf5459589e912ce 0x20844198b7117d2 0x279c5198c57108a 0x131c1d784791d62)) (q (w 0x132c26189b7037a 0x17dc18a8df901f2 0xd7c18a89091e6a 0x291430789ea87ab) (w 0x6f41ea89e313e6 0x130c26383af136e 0x24242658df901f2 0x3cd418a836f0bee))) (q (q (w 0x18344c0436f86be 0x25d45a28a890bb6 0x1af46b88cb50132 0x25fc4c489590d0a) (w 0xf564b9897d11e6 0x3534313846310ad 0x16445038a091492 0x21145f48a330ffe)) (q (w 0x3bd418388e51213 0x60c46d83078d0a 0xc5408183d504c2 0x35a2503c74b05ae) (w 0x1d2c1ea8a070306 0xd7c2fb810305ae 0x3c321eac3151e6a 0x3bd465a85db03d2))))) (q (q (q (q (w 0x25644c080990d0a 0x25f4479897f1312 0xe1c183409992e6 0x236c34281831dea) (w 0x183c78780990306 0x17dc08182d707aa 0x26618a8f3506be 0x15a20f4c1411a05)) (q (w 0x1c4204cc3150132 0x13cc3ae81c9026e 0x290c3de85371656 0x11c2888a67168a) (w 0x25e43428591196a 0x25fc4c4895911ea 0x2ac44b9897d11e6 0xc1e18588da8393))) (q (q (w 0xf56130854d0306 0x133c266874b0392 0x131c1d7847918da 0x3e4261848b1562) (w 0x2642658df90bee 0xc5479a835f06de 0x144442a814c8393 0x26244bc89810d0a)) (q (w 0x2b62503c23f12fe 0x270c4f083530a22 0x336c46e4a5992ce 0x29642c8854d0306) (w 0x201a52cca331066 0x278428885db0a9a 0x1a1434986951386 0x116c696469394b2)))) (q (q (q (w 0x299c3d386151362 0x27a44f889cd0d0a 0x7243078a070d26 0x2ac426383af08f2) (w 0x17dc07c84c30916 0xdbc04c84cb1bf2 0x72618a8f3506be 0x8bc20d81c11581)) (q (w 0x199436b857b0c6a 0x20cc5f486970d32 0x28cc42282550efe 0x133c266874b186a) (w 0x25ac1a989e30d0a 0x16ec2bb441b8a22 0x20cc5f486970dae 0x30d4519884504aa))) (q (q (w 0x144420d860f13d6 0x25ac4e3868506a6 0x7244c189f713c6 0x122c1d78ab10bee) (w 0x3e426184c708f2 0xdbc04c84cb1bf2 0x26618a8f3506be 0x7261fe8df311e9)) (q (w 0x72445581770035 0x167479b8d9d062a 0x25e21afc375062a 0x86428f436f8d8a) (w 0xa8415681a90a1e 0x106e1a6834b0556 0x147e46681771156 0x5dc455813b1cd1)))))))) (q (q (q (q (q (q (q (w 0xc5428f859d919a 0xaac0d3451f8132 0x227a2ddc34d0696 0x60c0c780990836) (w 0x4fc44f441b8a3e 0x227c09d879a8bef 0x63c0c1841b0bee 0x13471d441b8a3e)) (q (w 0x2bc6ee803d0a3f 0x13472283ac8bef 0x2342fb846d08d2 0x143421045f780ce) (w 0x39c61e84c68843 0x25dc1d883f30842 0x116c2208b89075e 0x17dc5ce897502de))) (q (q (w 0x23340bb81351156 0x1e9c5c7885d15ca 0x299c3e287ff0e52 0x25e434286c91466) (w 0x25cc4be897f12b2 0xc1a210c0190d96 0x38dc2fb88d108b6 0x60c5728a7b113e)) (q (w 0x642108261031e 0x964363830a860f 0x1034759845b1302 0x17dc283897500ba) (w 0x5dc455852b00ce 0x25645728a7b119a 0xc2a210c30712fe 0x2344206845b1d1a)))) (q (q (q (w 0x227c29585f70a0e 0x60c5728a7b11b6 0xc1c2108261031e 0xd7c00c8099062a) (w 0x3e457b43078836 0x132c2688df9110a 0xf4026815e8843 0x34037815a89a3)) (q (w 0x134408c83110636 0x3c40bb88ab01b2 0x23d45728a7b119a 0x14361838099062a) (w 0x17de47886c91201 0x1dac349c0d909a1 0x2b9453d889f01e2 0x1a145b082f90f36))) (q (q (w 0x1a66185854d0b22 0x38dc18b852b0fb9 0x240434c88da9203 0x63c0c1879b113e) (w 0xc54183850d04c2 0x106c1af80190132 0x132c2618df8860f 0x1a6602686e28a1b)) (q (w 0x11442ec80af007a 0x28cc3ff830b1a9a 0x96c3b446e38d0a 0xb1c32b86e304be) (w 0x25f416b8b611492 0x2174081859111e6 0x1a1451987ff171e 0x13ca503c97f0032))))) (q (q (q (q (w 0x132c2a48df91972 0x1a1453387bd140e 0x1b240bb88ab12fe 0x5dc455814112f2) (w 0x14c02c8ae5119a 0xbb2503c959024a 0x2b940a5876b0076 0x398c46642ed8192)) (q (w 0x217254bc13d14b3 0x1ffc17c8b8f05da 0x25e43648a3316c2 0x324068850d152e) (w 0x1a142c88a0711ea 0xbb600c897f12b2 0x236c0c286570dc5 0x9845728a7b0296))) (q (q (w 0x106c17681830032 0x14c18a809906be 0x62371c30700b2 0x50444f43d587aa) (w 0x60c0c786e3140f 0x26418382ed07aa 0x1b8e18a835f0836 0x13d4279849f07f5)) (q (w 0x227c09e88d4952f 0x8341078a970f36 0x118423187bd146e 0x299c1c1854b08b6) (w 0x23640c28ef50616 0x1b8c46d8e5d1196 0x64130812507aa 0xc1c1768183031e)))) (q (q (q (w 0xc5404c835f0836 0xf565038e36830b 0x38dc3cd813d113d 0x63c0c1818507aa) (w 0x26418a830705da 0x1b820c2c41b06be 0x6142b442ed8b9a 0x1b1c65f4185862a)) (q (w 0x183c746430792b2 0x173607d8c8c8837 0x1b8e0d481a7069d 0x23c4363860f105d) (w 0x1b244bc46e38dc6 0x15445114a0792b2 0x195432b81bd05f2 0x288e32982f705e2))) (q (q (w 0x29640c78183113d 0x29660c1879a913f 0x72644f81c907fa 0xae41668df1113d) (w 0x2a5e29585048573 0xbe42bd85171de9 0xae43e482f1037a 0x1a144228be90b22)) (q (w 0x2b5628f8cd29583 0x2b540c1851f17ad 0x15ec1d784c709ba 0x227c53d81bd039e) (w 0xf2228fcae501f2 0x96405886151516 0x132c2a684c70c4e 0x147c17a82f91dea)))))) (q (q (q (q (q (w 0x37e407c8ac1054a 0x28cc42287ff17d2 0x2b940e486850b22 0x29ec44f80670116) (w 0x285e50b897e854b 0x296447a42a5854a 0xbd2152c2a51583 0x2b9407882a30a3e)) (q (w 0x143463689b68547 0xc4477a851f0996 0x2fa46fc82a305f2 0x3c43428591108a) (w 0x16ec50b831515ca 0x26418a82a50012 0x227a151c18506be 0x36944ba42a5827e))) (q (q (w 0x232a28fc98112f2 0x147c0c1838311d2 0x132430a860f08f2 0xa3c0de857b075e) (w 0x3e417c8db905ea 0x37f42bd49b795ca 0x131c31383af04b2 0x26dc77a84cb0a9a)) (q (w 0x1ef45f48df901f2 0x28cc53388450ffe 0x285c57286850b22 0x17c152889f0282) (w 0x29624dbc12500b2 0x167644f859d0276 0x285c3428a531de9 0x33c06480d10a1a)))) (q (q (q (w 0xc5415189b71582 0x288a151c18506be 0xd7e7608f250b22 0x72418381830835) (w 0x60c18341c98012 0x72437185bb1202 0x60c50341c9913e 0xa940a083d5060f)) (q (w 0x4f41af42a582a2 0x2b0406780c901a2 0x227c0e482a50b3a 0x26418a82a30dde) (w 0xf40574099830a 0xc5404c8568830b 0x7264238d2c8133 0x264151ca21130d))) (q (q (w 0x128c6cd4099862a 0xa961f184990752 0xd7e4c085411199 0xf5615789130ca9) (w 0x24121e7c3cf0af5 0x16ea20dc0630012 0x106c1a6450d926a 0x1e1c4c0441b8b76)) (q (w 0xb3e16786de8a83 0x15064bf85411309 0x19522ddc6090de9 0x25da371c0cf01a2) (w 0x1aa446849019496 0xc54480493591ba 0x3e430382a49203 0x364453d49b795ca))))) (q (q (q (q (w 0x181c4684a07913e 0x232c10785c707e6 0x17a446a8b3711ba 0xc6c26e8ad49447) (w 0x13443b5811b0622 0x288a268c0d901f2 0x180c0c18c571796 0x2cfc50384d11d82)) (q (w 0x24044db8f3d01b2 0x2b9453d889f142e 0x26418a8b290032 0x4fc2ce44d193ce) (w 0x3e42dd859d913e 0x37e407c8ad115ca 0x26418a84d115ca 0xc1e1838e3689a3))) (q (q (w 0xf8a2ddc3151bf1 0x144427984790c0e 0x11e46f484f29203 0x2c2c2ae835f0caa) (w 0x180c466813518ae 0x26de033895912f2 0x83c5c985e304b9 0x180c46e425d86a6)) (q (w 0x1b5c09b866504ba 0x23941a9890104aa 0x28cc41986391ac6 0x315c585874315ba) (w 0x236446a80470d0a 0x195c2b6425d919e 0x15242a586db087a 0x21542e385d90a16)))) (q (q (q (w 0x234423c83f30e82 0x2374107860707c6 0x315c5e58a331042 0x235434286fb0f4a) (w 0x60c465825d0c06 0x16ec07c89b704bb 0x2b9404c82d71582 0x285c342889f14f6)) (q (w 0x37e22b6c315060e 0x3c406c80d5091e 0x227c677856d055e 0xc54594801915ca) (w 0x11e428f456d89a2 0x15741af86070caa 0x26418a860312f2 0x2b042dd80f904ba))) (q (q (w 0x2b94092809905ae 0x285c3428c571616 0x97618a859d060e 0x243c17981dd0231) (w 0x97406780c90186 0x15b45728b290032 0x340a061c31509a2 0x97626e8a2b080a)) (q (w 0x3bac179c2190699 0x1d8c150825d1966 0x29ec560841b01f2 0x1d8a12ec89f15ca) (w 0xae45728df901f2 0x30c53d8ac104ba 0x1d7c572425d862a 0x14ac30185408573))))))) (q (q (q (q (q (w 0x1dac0ee82f486bf 0xd7c4c48c2f05f2 0x211462b8b531796 0x25644c284210d86) (w 0x3c45948a170d0a 0x97415c889f15ca 0x77618a80990186 0x14ac301878711b9)) (q (w 0xffc281435f91c2 0x3cc4515850b07c6 0xd4c6fc81cd091a 0x2d4c5e5835f11ca) (w 0x232c18b884518ae 0xae40ee818311c2 0x2b9404c825d01e2 0x2ca450b8685113e))) (q (q (w 0x32620eec3150186 0x1424295840d0aba 0x122c6fc425d8a0a 0x2b940338e4704ba) (w 0x5a212ec89f14f6 0x2b0424882af01e2 0x227c57281dd04ba 0x2b02078c3150186)) (q (w 0x227c0788141027a 0x632061c3150186 0x106447b40f1832e 0x1994331854f188a) (w 0x28e45b087c51616 0x14443428a3318ae 0x26430480c282d3 0x2acc1a981f48187)))) (q (q (q (w 0x65e26584c2831b 0x319a0eecc711ba1 0x97663d84c70906 0x1572034c00500d1) (w 0x51c48242b98c1a 0xf741e4435f8012 0x106e2468bbc8833 0x26a43c682090359)) (q (w 0x81438942099316 0xd7e205835e8843 0x1c92248cbb10c45 0x122461c44d19846) (w 0x1bc44ff45418756 0x309c19786508adb 0x3304597432f8d5e 0x16ee3c083888b3b))) (q (q (w 0x69a311c0c701c5 0xb4407246f18442 0x1d2a072c11b0242 0x1a1c4a747138c26) (w 0x7260e486a88ebf 0x27da3c0cb7d127d 0x27323c3c7050dfa 0x1e364f889b10d52)) (q (w 0x131a480ce0d1389 0x27d2482c029004a 0x2372487c6fd0dfe 0x26de46a88d110aa) (w 0x27fe008813509e5 0x281e21f807d10e9 0x269a511ce5d136d 0x2602525c9af0d0a))))) (q (q (q (q (w 0x25fa528c9d314a2 0x2152529c93f0d1a 0x3ad44d14a598d1a 0x3b4c5db888e95a3) (w 0x2bde0448ada95ab 0x2be64e981831301 0x72259bc18312f1 0x11ac4bc41c9826a)) (q (w 0x2d0e0c1898888d7 0x2b625a5c9db11ca 0x235c1a98b251576 0x27544df89d31052) (w 0x2cdc46a4abb92f6 0x2df657c88dc966f 0x3b0a5dbc1831195 0x2c2c4198c5715b2))) (q (q (w 0x23325dec011155a 0x308e455888502e2 0x21da61ec1751171 0x3a9c62b487782f6) (w 0x2b6261fc3151616 0x20cc2e286a90672 0x299c5198bc30f7a 0x176c37f8375196a)) (q (w 0x6545294c538022 0xd4c4804a539d8a 0x341441d490192f2 0x271c480845b1077) (w 0x20ec56c4c598022 0xd4c0c188df08b6 0x2abc2a7483b8022 0x260c466845b164a)))) (q (q (q (w 0x2df400883f31076 0x1d7c4f7483b98b2 0x237a557c3150ebf 0x1aa2633c9c71586) (w 0x2d2455683f31236 0xdd471a823c9237 0xea4298423d8022 0x11e452c4c71874e)) (q (w 0x26c464189e9191b 0x232434689b6996b 0x1d541264d0591b6 0x1d5600881c70d1a) (w 0x349e29e85e1107d 0x131c09080230791 0x341457280f9063e 0x1dd26cdc8d71446))) (q (w 0x2be409a83f3041e 0x320c54184791b36 0x142c1a986050c12 0x2b1c55b8c7106ea) (w 0xd9b8022 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,95),(12,95663820357678),(13,516126),(28,7969898747490334834823),(33,62871522110316104501043340),(34,5050852365374812762992500056113287),(36,8929206035155875692742),(37,6775141880085588885621298107613254),(38,139103053611165),(52,8929206034601757237383),(53,779209057533853835),(64,122406174417886809864421391),(74,98416425255046),(75,113261375783055),(76,614090803521052000414520320094),(96,986403230916870298),(97,614087779472288341232139903070),(107,2596428235151315378489095767769102),(114,65289816381322892860866696),(116,8966135548799832473746),(120,105563586429025),(139,698140964632444958),(151,122407096840658888262115334),(153,819754099772031030),(156,1338782645162543749576811622776838),(164,119857237680263),(165,119859250954395),(166,105558351282222),(180,784731264173423593211338535380785385622742638093695991834),(182,51513710416536266725746101328833404955),(188,10470228112),(194,7674750842310646415500),(195,85766269288473),(197,85771571429441),(198,1032515439619671655611617468447),(200,968376736571383955),(203,118211594076249),(205,80273610948643),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(221,194621209362531),(225,13208413748962376736809),(228,264946977058590268120166260767),(230,37783396492988639789695036),(233,1040432130579177622),(237,819750800968704134),(238,76171477315281164759916679),(239,1035927981128999046),(244,986399382491603083),(250,8458542304514273450104985848602655),(255,128106058088617),(260,2609467597515479623713346385846942370609037346),(265,6369280803736156874078517545369659),(266,10994736874783114616842),(273,1053937981860438154),(274,8154424767462272884882),(282,130304208887976),(286,40377896829917973465956702211768016922),(289,9150553451042148909206),(295,12550848575),(297,1094498966681591986),(298,37783285817029446360088636),(302,8080646800015487058055),(306,123616834470152191827386402),(308,15503015966),(311,1974335),(312,106115221545129),(314,139104060317896),(330,309519165923712734181814820878),(334,132505379938449),(335,2312442300355490579888528234397714),(337,136352327729249),(338,599232500292500697545736077446),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,15436898511),(349,1089973376620322962),(351,9335146996966924705946),(352,8929264583050610270409),(359,139102986346675),(373,9298280542513306992820),(374,1139539913576513739),(377,102815948292235),(381,37361631695211319382272820361142197328540942483478),(382,8006855301971831169081),(386,11437499272096421175318),(387,981890284366291041),(389,2596450523211174918477958479331376),(394,1581239),(395,133053390217246),(407,616567893005251421378190950552),(413,61484137329517490863202840530167226395),(414,11585104750433446281258),(415,11585104750433446281242),(416,11585104750433446215706),(417,11585104749883086422042),(431,8929210537655454359691),(433,9150580474289180573846),(434,1094493471136858259),(436,37783285717932660224311338),(437,981890284097585215),(439,981890280138301504),(440,11693407055852025952916019509374313392929077739551),(441,777502516148493539412450148399),(442,516155),(445,517287686287244295162772619581169108484176),(447,15502786590),(448,170161456641868702652890777246892074475582),(458,911200341589567195945001427024),(461,579421829565624924151323582526),(466,599232499111769452597506089134),(474,1468216364308684806),(475,96718677800186443045756969),(480,1040450275608486038),(483,119310837670039),(485,1035947225669755014),(487,108203214755541698122162214),(489,139104932995265),(490,8966153571994233585811),(493,1121521114201645228),(497,8486470663288824971398),(500,1049431081818857606),(504,8633918497494803005611),(508,1094498968963571890),(509,262473514573395310948597170186),(510,102816082534539),(516,73450582456316567458594962),(520,8634062630277010899082),(524,1049465170840576134),(525,990912328974688403),(526,990912328102027403),(527,34712091304463106807660369394347935324742397526082),(528,15237780787497827917898),(546,503659944320735686646582926196433734131762),(549,1040432681274695830),(553,134156727500975),(554,13577366650333038239821),(562,2535581007247681921232779333591057),(563,6288084295701141292350960977764402),(565,981890282084376666),(568,8892262983769162653838),(571,131955691233424),(575,7674768884196946591880),(576,1522279351851835410),(584,111228296676491043724427368),(601,931042135182654066981213962281),(602,9335146994218279608473),(610,569517707998579937309006938246),(616,623997044361407791259945992392),(618,297135835857880420980431011864),(624,136903761952921),(625,16443252917),(628,1139547611097038878),(629,1135043461982527668),(631,27808651491856696255627278),(638,128657693171867),(646,842273747377537158),(647,129205166907531),(649,12765583798204147130397),(650,2596448045516895853458834854494222),(651,118207567044679),(652,121510196502728),(653,138553096110173),(654,76171477310752275358351477),(655,57493857441348989886204027413998338074),(656,284378989985809742634159955213967892797199856072884258),(666,138553297944732),(667,13577366650333038387277),(669,57491443542417847953778846112267059206),(670,12987052816778924777545),(671,1053944573828915243),(672,8966171583096624423118),(673,6774834895136207209545971211386927),(674,968391031765778567),(675,7933036814230610911367),(682,194620672491619),(683,194621209395299),(684,810742502202212376),(685,9335174031210683621558),(686,15705358563),(687,1090000867967975594),(688,1089998668676251814),(689,130307833077937),(692,131954281152609),(694,73450766923757856256327884),(695,13356465093558519021610),(706,70428452361209932601024662),(709,297137347494716228791800496162),(716,1094477524124123270),(717,2535600816102142132265419658395682),(718,13577672901705373409360),(719,1139544862251368625),(720,927820695659610193),(721,8154433776310325674119),(722,1121528813870317752),(724,1121523315305357481),(729,74962293209714411527602344),(732,20771479616320841815933116225465679906),(733,111528129518700475678392368),(734,15771418720),(735,1094477526137757862),(742,968376736504135827),(744,121510733349021),(756,133056612221051),(757,102266258841655),(758,307042983687456028022492430370),(763,8043618165941666365563),(768,9335174031211019190465),(785,954879131560116373),(788,1053941280395296874),(789,10470228065),(791,12953436206),(792,1117024664621359281),(794,11806479192865622130736),(797,886402246951244012455650451494),(798,114852565094406983399596124),(804,9335147005764091469994),(815,927825092632232001),(819,1121530463137759433),(820,2150183021712667094620374800023562),(828,1135043461982863577),(829,299616552599050415966396022834),(831,98967590625448),(832,623996742240588306150480822446),(841,76470351061902905220145289),(844,1139544861982654621),(852,12765628834750780792858),(854,1139547611231355037),(881,133605830647955),(885,56220437682920203387068467),(888,1058448728246075526),(890,599232499111764944048062873734),(892,927840490828922958),(893,15643415502336132104254),(904,14351864145614343323654),(905,127006076026926),(906,14499438098204019736582),(907,133056611442718),(908,14315123789751604543522),(909,117659825176744),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,7084382989751668965434),(914,9187577558973267247304),(915,1121515066820534441),(916,3514655),(917,3547451),(918,21270183513565901537836806884918157372),(919,8486430115490425069607),(920,8634098644228005576842),(921,3383583),(923,1121530462063755417),(924,3547423),(926,139104060121269),(927,14794739135668052885538),(928,109411771653779054783848495),(929,15938563407515484930110),(930,3187043),(931,12886392895),(932,2393581855891491147619543585964046),(933,102266259095598),(934,3350827),(935,1139544860774793372),(938,316949526094864129164793167886),(940,5050854837021437157634275610689584),(941,573075883791680385716032233651719182409766),(942,14315123807345938333762),(943,1117021362663121002),(944,128655343706227),(945,8486326530506415587462),(947,3547447),(948,2028399433919380983149711151349784),(949,6789108968389319221384),(951,30226244894692669781499910),(952,126035018231867612016033842),(953,2596450522303779392819309930954790),(954,232760536037143348928926007322),(955,13872496542762679066649),(956,9298276039463033086162),(958,133056343490679),(960,9150449851754151936057),(961,3547457),(962,2596450522303779392823708514402326),(963,138554572284025),(964,11437499272096421175334),(965,3318091),(966,856730678146176996341057290266),(967,80273610948709),(968,15052993570294320398402),(970,1837511533753065478),(971,1121523865061171369),(972,128107534688406),(973,80273610948638),(974,262466865186225991416331452422),(975,3023183),(978,3481935),(979,3514703),(981,1974499),(983,8966104026352293486731),(984,7969817698090674757768),(986,34155733486843123370377230),(987,133605830336563),(988,3039579),(990,3514715),(992,968389381894381703),(993,1035908187906162790),(996,8929061901822569136274),(998,1139544312226996437),(999,1089951383434608754),(1000,1080944184179867760),(1002,37783396502000237560561704),(1003,2515288693821595292415957181939761),(1004,13060772240176380764199),(1005,13245185627274198171662),(1006,1094495670428213395),(1009,120409074057373),(1010,8633913996085943459883),(1011,1121523315238314134),(1012,37783101309053563100954672),(1013,2973999),(1015,264948790484262715057731133471),(1018,129359785610246974478180414),(1019,136903762043084),(1020,136902151110809),(1021,93698355485970993707933718),(1022,702641815480746012),(1024,16174817455),(1026,13208413754460270772294),(1027,309521886338996906153726410832),(1028,9298280542513307295960),(1029,1139531115805253786),(1030,3383667),(1031,166077403523400067532851748251877536776230),(1032,2474746160557867147875230319001674),(1034,981870484633411611),(1036,1089990971155439762),(1037,34712091304463106888794960173574668351694030045250),(1038,76171514204273961841959128),(1039,1080943078694838302),(1041,32644945066126123295170586),(1042,302093037066712479041694851134),(1043,1139544311555875029),(1044,981897975645864011),(1045,1121523315305160857),(1047,1053922586415644778),(1048,14832836817),(1050,2535603294400441313178694900719696),(1051,12953395353),(1053,326709956585018334975510148523381001674811),(1055,34458075586179676921987090),(1056,104577802436819111333552210),(1057,124524082223690521716129872),(1058,15495841549746455691326),(1059,2842959),(1060,986403780672577675),(1061,837771247530205330),(1063,842273747645841542),(1066,316948317316753594907674402878),(1067,2535600817311215543840439949131810),(1083,702645109115838492),(1086,684627416971264024),(1103,12886179937),(1105,9335174031210683580598),(1106,104575551798932480008347677),(1122,98968060395688),(1139,102266795712559),(1140,316949526648410569313740013594),(1142,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1147,2454431560583041301546289728946210),(1149,136905372475561),(1150,869297544836251801),(1152,7707909931336695836263705259753531),(1154,118761685377159),(1155,116009685147786),(1156,11693407061300033534034180480021335969982612635688),(1157,1053937981860438171),(1159,136355549028477),(1161,1035943925054292115),(1163,309520677302469797786337919024),(1165,8376937256322670665085250527797307),(1166,1135006073687965820),(1167,972895730904776839),(1169,1053942376617959478),(1171,1139547609419415733),(1172,139104530170037),(1175,118761685925911),(1176,9335174031760506552529),(1177,139104530301109),(1178,104580717400684026562592794),(1180,1116992773347090489),(1181,114852675792881974466011165),(1186,126458199982199),(1199,133055269781627),(1242,810742502202245148),(1243,4746623651376021913115124029702174),(1245,136353804632183),(1267,136355684073591),(1270,133056611958907),(1277,138554707361915),(1279,104576584816600607743238175),(1280,783705507583754289),(1281,1139539913106686152),(1282,12322934001327489499206),(1283,6774948772925362475296212086505503),(1284,1612353544764842019),(1285,1121523865061171353),(1286,13208918160367315337286),(1287,91276186993368266130579473),(1288,3383655),(1289,131948912320577),(1290,16107044929),(1291,126456722931809),(1292,2548015),(1293,2941231),(1294,1117019159009239136),(1295,1117019161626460249),(1296,136347495702593),(1297,41210814522697958679976215972787240990),(1298,3449209),(1299,1040450275608019079),(1300,13873054991866326212696),(1301,119311441690777),(1302,105565331505215),(1303,21270122678712561892974101005680992287),(1304,13872496542763753201752),(1305,15237587132714521968702),(1306,1089992620221554834),(1307,316949526648410569313739948058),(1308,2596450523211359444465491267534904),(1309,36574286196931022469922886),(1310,1035927976296177703),(1311,8855473062466563088465),(1312,1080943081916342302),(1313,3481959),(1314,316947410622438425180156444710),(1315,8523368657785053659340),(1316,302093943871829718097587798078),(1317,1117019165250478158),(1318,1058466873409683663),(1319,128649974784065),(1320,128655746596970),(1321,8486367065100608528481),(1322,119311240405195),(1323,9335174031210079281335),(1324,2596413379569055351502991752937527),(1325,116562259992721),(1326,2515288693821595292415957181939756),(1327,139103993299117),(1328,91277699689437103546294314),(1329,98967590600800),(1330,3023151),(1331,15790989454925808517182),(1332,105565599940671),(1333,133055739748507),(1334,968386083359498375),(1335,128657491705979),(1336,136354878636151),(1337,136354878374007),(1338,113259361722383),(1339,91277847263391892245962766),(1340,91282533294896190184472590),(1341,1573008),(1342,594282553966859995758321844394),(1343,932354533937168400),(1344,1094477525801844870),(1345,113261375111214),(1346,1135043461982617785),(1347,1139547061408899245),(1348,13577348635934796931113),(1349,118211527385238),(1350,3023207),(1351,837771247731761298),(1352,1139544861848199306),(1353,1121523864993988761),(1354,990878240020242571),(1355,1139531116342124698),(1356,6752269523437428572296),(1357,3514721),(1358,132504104665257),(1359,138554170359931),(1360,12885958686),(1361,105563317870616),(1362,1906744597028558015456429025345550),(1363,3449143),(1364,139104597450987),(1365,707150362641645626),(1366,3383643),(1367,1117021363401318506),(1368,138553096355963),(1369,3416379),(1370,105565599572026),(1371,16913006721),(1372,119859653386330),(1373,4868357726708844552031505830608955),(1374,1134987379708313724),(1375,80273610948704),(1376,864771402066083937),(1377,104576031414278396255363103),(1378,139102986444973),(1379,13825998926),(1380,3481903),(1381,93698576846899878155304982),(1382,3383607),(1383,138554707230843),(1384,13825605710),(1385,1117005969500332110),(1386,1245328),(1387,15495544271484353822734),(1388,14020088508102268911676),(1389,316949526095008244352936173582),(1390,3547439),(1391,12953444525),(1392,139103053766856),(1393,3416445),(1394,12886147169),(1395,1116998272918749241),(1396,2434136759790973803798492227059736),(1397,106114952462382),(1398,85768014356507),(1399,12215238719),(1400,136347428249630),(1401,136351656632350),(1402,1139547611231617208),(1403,2596450517770307645829492548952095),(1404,128655746220063),(1405,864770299802419231),(1406,1117025761380720704),(1407,1116998272918937664),(1408,136351656632416),(1409,139103993299149),(1410,1139547611231699122),(1411,3383631),(1412,13356005721448725102666),(1413,3416411),(1414,136352327803005),(1415,1139547611231748312),(1416,136352327802993),(1417,16644055165),(1418,16644055070),(1419,16644964481),(1420,16644571265),(1421,136351656714294),(1422,16174817453),(1423,69518842685763405895426071),(1424,1116991675178483832),(1425,1089973926376145066),(1426,12765561280205473407007),(1427,119853277724697),(1428,12886327359),(1429,108203325499062034197168166),(1430,119856968769626),(1431,13577366650333239574576),(1432,121508115734677),(1433,138548666663009),(1434,871585958027008460576632012879),(1435,119859653124186),(1436,1053905541636317280),(1437,7674710322558048206879),(1438,136354877939814),(1439,118211795427475),(1440,623996742166819354150025224366),(1441,1135012667535925279),(1442,3481969),(1443,1139544862251368620),(1444,3383659),(1445,16913006716),(1446,133605831188693),(1447,1116994424628682904),(1448,1135039056150757441),(1449,3449203),(1450,792727552393306248),(1451,3023211),(1452,13577366650333306880080),(1453,9663930393),(1454,338959789446435038688415008854764773752854),(1455,65289669010057027776749704),(1456,2596450523211359390422295739088952),(1457,102816753819802),(1458,2028448957264014187361744988487686),(1459,164713282278461703394822068178980731805706),(1460,1278096),(1461,12886392886),(1462,108203214751035348977377327),(1463,1135043453391888414),(1464,3416435),(1465,66498742309026112249938060),(1466,995413729243398294),(1467,3039591),(1468,1103514961828012178),(1469,767558491468922935149192429615),(1470,15705047146),(1471,9150639005139001606187),(1472,120409073991837),(1473,83569326415901),(1474,7464503669212858717691932341559326),(1475,972895731106103367),(1476,12322934001327489499150),(1477,7600923318221502128187),(1478,911186135677808726171221499951),(1479,111225640025575111036100625),(1480,13577312604388730871887),(1481,316948317316762585062955171887),(1482,837732759052410931),(1483,856691383371008017142481829967),(1484,5131751722760939329735496642838576),(1485,864757652734271518),(1486,927847080649941007),(1487,1139531116342493384),(1488,986406529451647123),(1489,1117027414004408500),(1490,10201342017),(1491,85768349671449),(1492,7933045819780329840787),(1493,7969930299079226622057),(1494,10470162529),(1495,8929021365024385925136),(1496,12953518129),(1497,1089970077414260850),(1498,990912328639144093),(1499,102261091475514),(1500,869293696008708231),(1501,16980344949),(1502,472353136222360873420163216486112122355772),(1503,869296444452053046),(1504,7121253958802984001682),(1505,3481963),(1506,995414279334830278),(1507,9298276025712023183453),(1508,58337017233056073467568159),(1509,3416427),(1510,106389936675054052161749017),(1511,16980476021),(1512,132504104657065),(1513,12765709898993713274909),(1514,837768498281513018),(1515,98967590600734),(1516,1080977169931051089),(1517,856718282523955312747640217679),(1518,13577871088677286715472),(1519,12214329375),(1520,9298276039463032750258),(1521,1139547609419391129),(1522,1094495120404332698),(1523,968374537145409671),(1524,3449191),(1525,73450729886136376067539078),(1526,968390482010407111),(1527,55012618834602977764950150),(1528,75264598406563314047271062),(1529,121510599164104),(1530,995413729243439254),(1531,227808473242741080245412249614),(1532,972895728220422279),(1533,12483739711),(1534,12416393279),(1535,837755302262349882),(1536,1116998273120706712),(1537,1035926881885814886),(1538,2535581007247460636867287574519822),(1539,2596450522304591288276824347000894),(1540,869296994879168658),(1541,1859759),(1542,2028404386284037923462673126735878),(1543,1116998822675251352),(1544,1139544311555645621),(1545,1094477526070509718),(1546,1094477526070542490),(1547,1139544311555596466),(1548,1139547611231781084),(1549,911200038324734293855363924016),(1550,1094495120471548054),(1551,1139539913039519898),(1552,133605831123122),(1553,105563586494528),(1554,1121530462063894697),(1555,136905573990569),(1556,120410617782426),(1557,1094498968359362743),(1558,8597155617034575487126),(1559,37783396492988639521259576),(1560,2596450522303779527950940601040922),(1561,972895730502123655),(1562,37783285731457754301284414),(1563,2028466290842674116885172300431366),(1564,8634067138824709456076),(1565,1040456322989613266),(1566,1053928081825734687),(1567,7038620129207451304616636285960254),(1568,138548935098393),(1569,1040449725517127830),(1570,12765709902292852490266),(1571,111225898316026438285271081),(1572,1099011914909311159),(1573,9187568539678377894089),(1574,94904624852840169098043423),(1575,7121262966551994310710),(1576,61057026490673648194666635),(1577,20771662180298961391685178004559446075),(1578,106115221495953),(1579,15348267597156779278398),(1580,2676407964344470200119379136703538265835823163),(1581,100616656593031),(1582,100062068219958),(1583,9150620988537844391975),(1584,2596457951153826611658494940250174),(1585,6789090952341408063623),(1586,819738701575233590),(1587,856727050777944906106353082427),(1588,16711688345),(1589,1094503917571219669),(1590,1094493471136735379),(1591,767581161521517549085480239126),(1592,138553297944777),(1593,13392912725343566807102),(1594,8966176068551625236614),(1595,1040450275608510671),(1596,316949526648410568763380154394),(1597,118761685926023),(1598,126035239624324991987449916),(1599,130870573684138420438614038),(1600,1121529913046393045),(1601,8486475169637500305608),(1602,7674534665130284777607),(1603,13208891138769618264134),(1604,1121523865061089449),(1605,111225344855148633803726895),(1606,4279905371363125635154957587431479),(1607,8486331036855090659496),(1608,842272097908900008),(1609,1094495120403939478),(1610,981904030141407378),(1611,1139544311555612853),(1612,9298276039463033012434),(1613,1121530462130938039),(1614,2535600817311252396802238707204114),(1615,124806650757288),(1616,12802616914984861155390),(1617,896342341883292443312474710090),(1618,16980475997),(1619,119861331779735),(1620,1053937981860438159),(1621,1094502817254269129),(1622,819738701575143455),(1623,16174817425),(1624,1094495120404390089),(1625,7969817691493336531089),(1626,23021215667699244184118457827482524334197639200823),(1627,133603213615274),(1628,972895729294188627),(1629,8486331036855090684078),(1630,16711688375),(1631,105564861186112),(1632,1581105),(1633,102816418201768),(1634,139104597401773),(1635,10201333825),(1636,8892393620597372199057),(1637,1581113),(1638,106114684625049),(1639,106114214731921),(1640,106115422847129),(1641,864790096045736000),(1642,9335174031209609765079),(1643,6494033123002691993736),(1644,2535581007851665260734022372622370),(1645,309520677302469803284835729470),(1646,111225787599529900205940815),(1647,58035339234529919429312576),(1648,12953493657),(1649,995415378779332754),(1650,9150454355355390812312),(1651,12953509985),(1652,12953428113),(1653,118211594018951),(1654,972895730301067417),(1655,133603213631642),(1656,1121529911972421813),(1657,133603213394067),(1658,139104933011692),(1659,118761684885575),(1660,1062978718233084003),(1661,562182363670296690680491524056165521154122),(1662,1094503914618151085),(1663,9335174029561080512725),(1664,1103511116020621519),(1665,986399382491603098),(1666,38884584370721752689961171805129916446),(1667,120956816351372),(1668,6899906540717217243304),(1669,8929206035155875651785),(1670,64383048328715367900954771),(1671,105564861235264),(1672,1067481768238899372),(1673,995415378108162204),(1674,8597119583838369095820),(1675,106115422691473),(1676,1121529913046163637),(1677,14020088509750865256508),(1678,102815746990214),(1679,102816753819818),(1680,10469769281),(1681,833262149740863630),(1682,15975749596648569126926),(1683,32154429982570381664149159862776176885068049539090),(1684,1121523865061097589),(1685,981886983817895994),(1686,12322906976431257542726),(1687,73450730012249808406995078),(1688,13355929156955920621615),(1689,1121502422503882887),(1690,8929066406522781909138),(1691,981884786002575423),(1692,53199082445646305766228104),(1693,9335133471323024957615),(1694,7969961829223346929810),(1695,100059182260253),(1696,1819518574713471015),(1697,788210208870621214),(1698,100065759191064),(1699,136902151110825),(1700,1053911039865626654),(1701,932325396946477086),(1702,13577348635934797389872),(1703,111225640025577860217970735),(1704,1085466478122246174),(1705,7969898747490334834833),(1706,968367938397724810),(1707,10201341969),(1708,127243944051481690294075442),(1709,1121498024188764299),(1710,4908912642396202648349303235002568),(1711,1117024664621359272),(1712,1121514518809747640),(1713,1135026959375114270),(1714,134703060787329),(1715,981896331680506002),(1716,138550948356126),(1717,16913465473),(1718,684613670324084766),(1719,134704335896755),(1720,174245343525708219894727645031777610358846),(1721,972895727415115923),(1722,8597218685024632193230),(1723,1094503367748239538),(1724,106115221545133),(1725,1080925486374330383),(1726,106115221528721),(1727,7969961814928823361671),(1728,1085473625149415454),(1729,1121502422503882782),(1730,129204831051806),(1731,927794302950825999),(1732,138548935098399),(1733,896308694488260742),(1734,7969822201690302128264),(1735,9187397382547679944840),(1736,76170370370987218372296849),(1737,108203214805083494590242854),(1738,9298086833846011830353),(1739,16174817343),(1740,21270183535852147602728915695626321982),(1741,23021338346299163685278699952440076217115415683131),(1742,532543),(1743,516143),(1744,75264635363083714307678358),(1745,139104597270685),(1748,1035890043547951183),(1749,8929061900173704495227),(1750,133603213631658),(1751,109412288162616967747461162),(1752,9150688575523980214422),(1753,139104395952301),(1754,12550594707),(1755,8154447287659701821638),(1756,968375087236792473),(1757,1053939631262097546),(1759,119858981978175),(1760,9150404784419448447030),(1761,930969599633477189230731780152),(1762,1099011914909573335),(1763,1094495120471548039),(1764,990912328102273181),(1765,1491007),(1766,747786514375139103323181146126),(1767,1053948427355119754),(1768,1094477526137757831),(1769,8855301948225745174700),(1770,136355549028417),(1772,109412398870107956040917039),(1773,85222285762590),(1774,594274090083935937876026572940),(1775,12953444497),(1776,113261912113215),(1777,1099011913835569335),(1778,972895731106341011),(1779,124806113878154),(1780,86321998692445),(1782,222109000056931),(1783,102816485163155),(1786,20106601885204116591857456178595725346),(1787,117570471193471488694116358),(1788,1753280),(1789,8966135553199758000274),(1791,1121529912375124149),(1792,117570471175457090184601610),(1793,797232252337733780),(1794,64684246671374755394920582),(1795,139104933011676),(1796,9335174027911947329752),(1797,113643491687329515422146616),(1799,16711688373),(1800,1139547611231772845),(1802,136902150922289),(1803,16175177921),(1804,34349392301698367826761892087960688742586007355439),(1805,138554170097787),(1806,1121515067961442473),(1807,131950053400672),(1808,653100020690649169),(1809,1085466478256726161),(1810,128651115626587),(1811,130568711429861603652886590),(1812,1053962173397557326),(1813,828762946549137542),(1814,7600923328665922953231),(1815,747778050492138504591944007718),(1816,8855419025868774957083),(1817,14362869889),(1820,1116992773615968353),(1822,119859250946183),(1823,8117490716677812420753),(1824,584374197506495571929278423180),(1825,7674750854955567030412),(1827,8080633257327412322444),(1828,6789217056979600720008),(1829,842259452384034912),(1830,7674552679528794251400),(1831,38689869402176441069002778),(1832,1121529912375025817),(1833,995412625906122888),(1834,1080992568060108912),(1835,1135039062123438192),(1836,8855491110951476633678),(1837,9150512902143969075257),(1838,136354877857822),(1839,1080962878159519856),(1840,9003105606937009922230),(1842,864793391291850816),(1843,104879037781068981967093852),(1845,98967926169768),(1846,8929043885775195013239),(1847,100063545024542),(1848,133053121749022),(1849,126456051982451),(1850,886400735683243987683269599279),(1851,8633913994994351669371),(1852,69521167673662056447795350),(1853,113260167438414),(1854,102261091418141),(1855,58337533795946528882434106),(1856,8633945489401927565418),(1857,128653330301025),(1858,119857237205082),(1860,869296444452053111),(1861,1117012566570098778),(1862,128655343706142),(1863,927843781712404495),(1864,1139544862251368629),(1865,1117021365079072888),(1866,1053921484756230175),(1867,1053968771272630374),(1868,2596448043099486994643487344418878),(1869,837748702038147103),(1870,71334740848004539675189385),(1871,66800715464475091397607563),(1872,138554572284001),(1873,16912711804),(1874,8855491099955487432747),(1875,1135043457754038391),(1876,138554169581598),(1877,111230473072524620821037086),(1878,623994323983012606583194902558),(1879,133053390217312),(1880,138554706968699),(1882,113259362132046),(1883,1135026962529476624),(1884,12549709851),(1885,1080969473886650465),(1886,133053390217307),(1887,105563317608479),(1888,133055538217083),(1889,1117024661198004336),(1890,1035927980054863896),(1891,981883686357368922),(1892,6641625096038661234719),(1893,85772108308511),(1894,7464540824947335925644485429248047),(1895,869293696008462448),(1896,136902151053457),(1897,10201727073),(1898,8043708236831480209423),(1899,6125881977415719326687508350492710),(1900,63143441561285572801942744025963020348),(1901,6641535016349532831884),(1902,7600927850414807457873),(1903,1427417854162601749760938860177196934863978558),(1904,76473745663672969002844328),(1905,8965959893569615552647),(1906,9298140900131283918875),(1907,1117019163908300858),(1908,1022435325195247754),(1910,76473745663672971553079447),(1911,8117553796212875042955),(1912,9298212957725321977899),(1914,21270122686147456458421375718314721336),(1915,869293695404482590),(1916,11142315338119512449038),(1917,8855504605810728960144),(1918,2129900615736198756450881027457048),(1919,1139543762806513837),(1920,129205166882955),(1921,1053911039865626720),(1922,1089973374069727248),(1923,1089973374606598168),(1924,1053944577587634200),(1925,981886983012835344),(1928,16912679036),(1929,1135039055748030576),(1930,1135043453794582643),(1931,1116976278525452319),(1932,73450730016758360065032392),(1934,1094495670428688586),(1935,15975362285431414972430),(1936,138551418609788),(1937,94907281256061970101428255),(1939,9335151513212546351272),(1940,128655343706208),(1941,136354877857888),(1942,104576031414278396255363101),(1943,102264782725178),(1948,864793393237860410),(1949,129207314636939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e743f785750885 0x1814304897f1506 0x1eec58587a518ae 0x260409a83f30d52) (w 0xdd42858d9b119a 0x2b1c55b83351562 0x2cdc4df4d9b8022 0x366e3018d9b1b4b)) (q (w 0x4dc3318d270dad 0x8f412a8ae31536 0x18e462b8a67136e 0x4446e88d906ea) (w 0x369e3428ca09a4f 0x32623bcc5510ef1 0x15745118b4d08f2 0x36f61ba850b0c0a))) (q (q (w 0x320c23c8ce71a09 0xdd428588d70c0a 0x21626ebcd9b18e2 0x29cc62b4deb995e) (w 0x11e44ff8b0b062a 0x18142ae8b4d1932 0xcd455883750a16 0xa245684df18022)) (q (w 0x5f43fc888895a3 0x2522568c9a315a2 0x315c6f9c68d197a 0x274c4e886a91616) (w 0x1a346014dfd8022 0x2c2c3288c570cde 0x339c4ff8deb1812 0x23ec58e8479091e)))) (q (q (q (w 0x2b446fe81811906 0x4d46f886050aba 0x2ac41ba850b1bae 0x446cd8c71066a) (w 0x2a0c03e8a7695a3 0x964144827910ce 0xe4446b89a306ea 0x235c59287bf15ba)) (q (w 0x2b4438089d31052 0x29de3018d9b0a16 0x37ac3468caf10d5 0x383c5314ad199ce) (w 0x13126ebc8fb163a 0x1d52262c0050196 0x37ae4a38089041e 0x270c30483151506))) (q (q (w 0xcd455883750c0a 0x2a0e4e289a111aa 0xa2431b87f91a29 0x1fe621984310856) (w 0x2a0a68ac68d128d 0x29dc4df87010c06 0x16b46444a779b36 0x2d0e5a189da9507)) (q (w 0x1e32644ca771695 0x2ac41ba850b187e 0x30fe0088d6b066a 0x30fa262c4c5151d) (w 0x273447281350c06 0x21d261fcc8914ee 0x366e29881810ff2 0x14c43fc8d95140d))))) (q (q (q (q (w 0x1eec2ae87a5169a 0x27c43c6860507e6 0x27344d889db0a16 0x13143574a078022) (w 0x129425786531936 0x281c3058d9b098b 0x239409a8c89187e 0x31c453b89db139a)) (q (w 0xd4c76c4a07866a 0xd4c4c04a7792ea 0x315c585823d0d52 0x314a61fc01106ea) (w 0x260c4c08c5387e6 0x1cb6008872c9913 0x2e2a6cac479148d 0x1c4a5c5c23d187e))) (q (q (w 0x1edc36a47138112 0x1a144bf47b7867e 0x1edc1a98c3f930e 0x1efc556872b1066) (w 0x14823dbc13513fe 0x24344f589ef0a7a 0x243c36b856713a6 0x366c2ed88de9b37)) (q (w 0xe6c64483530dae 0x2b8c54d813514ee 0x315c5338b8b0f06 0xcd455883750e86) (w 0x34b2644c011121e 0x20cc25f8b07075e 0x116c3968ad908f2 0x2c04761875f1b37)))) (q (q (q (w 0x2ef45614dfd921e 0x243c1ba8af30ebe 0x176c22d88349587 0x60c46e88df11c6) (w 0x2ac45638abb1076 0x142c644890f066a 0x176c41a883a977b 0x260c4c3898108b6)) (q (w 0x32245de897512f6 0x243c19a8ab10a16 0x2d1434a8cdc906b 0x316441988391466) (w 0x271c48089cb138a 0x142c41a89bf1342 0x243c19a8ab106ea 0x26da34ac011140e))) (q (q (w 0x377c430483593fe 0x1544698874b0302 0x23444ff84790c9e 0x39644d48c610cae) (w 0x2f2c58583351346 0x441ba890f18ae 0x2ef66298c669203 0x31e40b780890429)) (q (w 0x1e4405f80bb0e9a 0xfd41f7835b107e 0x2c944ff81f5099a 0x2374412853d026a) (w 0x274c4ee89eb13de 0x2a6c480839b177a 0x299c39c872b1616 0xdd431c874318ae)))))) (q (q (q (q (q (w 0x4448783351562 0x268c6738ad28177 0xdec48c858a817f 0x188459783d703d6) (w 0x1f143ff88330a9e 0x116c2b585db1236 0x3b0c3af835706b6 0xc546fe8b0114e6)) (q (w 0x2ec05f8011121e 0x281c19a8ab10a16 0x1a5c66d40bb8d2a 0x4422d88251b32) (w 0x2fc6738e8a817f 0x271c4e589c5137e 0x142c34a80bb1342 0x243c19a8ab106ea))) (q (q (w 0x14f442b40bb940e 0x72e0e58b2a842b 0x235c46788c30429 0x233210ac13511a2) (w 0x4d446f8215076e 0x1e0c11e86d70daa 0x2a6c62b8ae30e86 0x856008837514ce)) (q (w 0x133466c86cf0965 0x116c412853d1722 0x260c4bf897b0b22 0xd5c479897512e6) (w 0x1ffc410821506a6 0xdd45338a331536 0x285c4e842158022 0x2ac410a86850737)))) (q (q (q (w 0x276210ac90f066a 0x182c10a82a38546 0x85605d8a070a16 0x72a259c48f0565) (w 0x14f42668c370766 0x234446188c91ae2 0x235c46f88d911b6 0x27fc27984f1026e)) (q (w 0x142c18a8c8308f2 0x315c5858c71042a 0x21145f48a671536 0x281c48780bb0c16) (w 0x441ba83351562 0x23440be88888397 0x30da34bc9a30d2b 0x27fc47143b38766))) (q (q (w 0x2c2c0e58c8308f2 0x2ac41ba850b18ae 0x182c638890f066a 0x72e0088a070176) (w 0x182c0e5831514e5 0x12a0e5c0bb042a 0x6b44e1878b0762 0x11642f386650c16)) (q (w 0x148436b86d5073e 0x1e0c57187a7076e 0x142c3a18c5714ce 0x27044c785b706ea) (w 0x441a989a111fe 0x1a1430589c28097 0x243c19a8ab10096 0x1a72025c9cb138e))))) (q (q (q (q (w 0x215c66c86d5058a 0x1d142ab857903c6 0x14f431384cd0eba 0x26fc22d8d711722) (w 0x1ffc4108be908aa 0x28cc4228ae31536 0x18e42858c5714ce 0x16dc19a8ab106ea)) (q (w 0x268447f89c1131e 0x2ec30589c30b22 0x272c50389c7121e 0x270c34280110396) (w 0x2ec0e589cb0c16 0x29dc5de88dc8177 0x315c09a8b0b15c6 0x2ac41ba850b1716))) (q (q (w 0x182c0088a07066a 0x78e09a823c8397 0x8564ba88d106a6 0x9541cfc6570e49) (w 0x27fc46688d706a6 0x2ac41ba850b08f2 0x31c46418c71066a 0xdd40e58c571616)) (q (w 0x2ec50383351562 0xf5c2c541cb8022 0x2cbc2a78cdd03d6 0x246c22d87c50ffe) (w 0x260c4c0897b0bb6 0xd5c1ad88f312ea 0x15a21dbc01106a6 0x293c4c044559b36)))) (q (q (q (w 0x2aec563845508b3 0x142c2b5860b076e 0x1a3c50383351562 0x1a344a143b78176) (w 0x1a344a74455934e 0x399c354455793c2 0x15d450b458b8bb6 0x2c1c5a48d2d0b82)) (q (w 0x2b642ed845b1066 0x2aec22c83f31426 0x189a22cc3351562 0x1d2c71782610ae6) (w 0x235c307820508b6 0x27fc2eb88db11be 0xdd428584790c8e 0x36e22b9c011066a))) (q (q (w 0x179e5728575863e 0x2ab45a285731905 0x20e4218842515ba 0x1b54298883d1066) (w 0x11646388657095e 0xedc19a8ab1158e 0x1c942858a070396 0x281c63883b70176)) (q (w 0xcfc14785e688b3 0x195c36a883d0e56 0x1c9419a8ab10a16 0x25ec09a868d127e) (w 0x2ec22c88cd12fe 0x281c63883b70396 0x35bc2ba8ebe88b3 0x25ec6388c83066a))))))) (q (q (q (q (q (q (w 0x25fc346893f0e4a 0x31c422c8353119a 0x2ec50381cb076e 0x1bfc38189828397) (w 0x72e50381cb076f 0x1aac604857f0ca1 0x160c1b244599936 0x2e121b2c6ab08b2)) (q (w 0x314c2ed874116ae 0x116646f88d711ba 0x15443958f230ca1 0xfcc35487ef0f7e) (w 0x5f444a4573826a 0x1a5c22c857313a6 0x15ce35786ab0656 0x11941958d7d10c1))) (q (q (w 0x23444d486f90d2e 0x11961ba89a31356 0x116413e8a0b0085 0x10e19a8ead17ae) (w 0x1cac62b82db1899 0x13bc4a887bf1616 0xdd41f9858b0d52 0xb6e0088089026a)) (q (w 0x22541958d7d1d29 0xb6c4e9862902fa 0x10ac21984650086 0x195c257866f0a62) (w 0x184c3a58cbd0ae6 0x16a419a8ab10a16 0x2b52021c01118e2 0x352446f42db99d2)))) (q (q (q (w 0x281c305804288b3 0x12ca021c0bb0396 0x1abc32786510646 0x399c4ff44659936) (w 0x3412277c8d11cb2 0x1a344a84573997a 0x155c2c5857593c6 0x27fc5858c57197a)) (q (w 0xdd42778573026a 0x115465044ef8022 0x268c4688ce713fe 0x91a2b9c01106ea) (w 0x2fa421d857b0c3e 0x30d40e3875515ba 0x23243a1884518c2 0x237c46b8ce71b0a))) (q (q (w 0x1efa2bfc01111b6 0x15fc4ff80891a4a 0x814307874b0ae6 0x11e432384ef0bae) (w 0x195c19a83751906 0x351a277c0110e4a 0x13ba2bfc3290e4e 0x13141d68431084a)) (q (w 0x2ac4285804318e2 0x2ec0e58a07066a 0x10c3808e1e8087 0x72e6d28043940e) (w 0xa52277c9051909 0x5f4044888d1c2a 0xcd4309874b11aa 0x182c4e2801108b6))))) (q (q (q (q (w 0x26844df80bb0396 0x160e5038043138e 0xe4456f823314f9 0x320c323857f1d8e) (w 0x281c392866f0086 0x131429884250862 0x2ec0e58c710b06 0x4467d4043866a)) (q (w 0x72e0218b4a8177 0x1e94262c7131711 0xfcc4728b250f76 0x142c4ed860b13e2) (w 0x281c4fb89cd066a 0x160e00880431362 0x255a2d4c78713f9 0x2c2c62b868d1e42))) (q (q (w 0x3a8423c88e513fe 0x27a463889db1906 0x2ac41ba850b0b06 0x10c50389cd066a) (w 0x2472021c0110396 0x72e6748ccf19c2 0x349a2c1c17510ed 0x233447188d706a6)) (q (w 0x187e4198d1a8bcf 0x2b1c302883b1575 0x182c55b84cb0a16 0x4d42f346cf8086) (w 0x28844ec45e79716 0x1c9e32f89748e27 0x3c0c4ea474d9346 0x268452582148f0f)))) (q (q (q (w 0x85655b83351562 0xdd451187b70bcd 0x1a144f145e78aba 0xcd455885e68f17) (w 0x11e410a8da5156e 0x78a10ac55d1932 0x78e4e888d70d0a 0x237a2f3c97b06a6)) (q (w 0x35c462b8983031a 0x180c2f38a170d0a 0x4455b82a306ea 0x636265850b158e) (w 0x6344bc86030095 0xcd4558850b042a 0x12e36780430956 0x23720c6ccc712f5))) (q (q (w 0x2b940c64215972e 0x2b9426f818c8bcf 0x10c02586cf89be 0x1ede18a8b008097) (w 0x18143a587870e81 0x444e983350c26 0x1fbc6f989d08fdf 0x2c2c5e18c570f6e)) (q (w 0x142c46b8b250f76 0x268c4e983f306ea 0x375c4ea47ef8022 0x26fc3f786ff1626) (w 0xbea3f7c3351562 0x1d743c886531c02 0x198c1fb847908c6 0x2c944ff854f0cae)))))) (q (q (q (q (q (w 0x2c2c54d835b1dbe 0x315c533823d1356 0x2b4c4a181351be2 0x23e44d789a911a2) (w 0x14c420b89a51316 0x1fbc38084ab062a 0x2ac402184cb0096 0x442858375066a)) (q (w 0x1c046f88dbc85f7 0x27aa1fbc04b0fde 0x315c4128b0b177a 0x1d76008870106ea) (w 0x176c22d891b1085 0x1d74761875f1586 0x1c0418a82fb07ee 0x10c265804b0fde))) (q (q (w 0x4428583351562 0x16cc01d80b485f7 0x271c0c088650512 0x268446a8e8b104a) (w 0x142c273831505f6 0x31c42658ab106ea 0x14c421984310856 0x12c02187ef0956)) (q (w 0x1fc00742fb866a 0x1c10781330eaa 0x1d2c6738c030c52 0x182458e800d0016) (w 0xdd430287f911f6 0x1d02099c011066a 0x1fe456a43f78bb6 0x1f1c48d8c7c8c53)))) (q (q (q (w 0x116c2ed854f0f8a 0x4438085570aea 0x225c0be88de8ebf 0x22540be88dc9077) (w 0x153c3e28b4907ee 0x184c3a5883b08b6 0x4438083350ebe 0x1a54314875d197a)) (q (w 0x14c42658ab10a16 0x137c19a87ef0956 0x1f2c5a2859c87ef 0x4cc4e3845b0a9e) (w 0xcd4558850b1c1e 0x268400889c50e02 0x132c3f782fb07ee 0x12c02184ab0a62))) (q (q (w 0x5bc03e81988267 0x1cfc38c873b1c02 0x11e464c85510386 0x27fc1ab835b07ea) (w 0x235c0f18135164a 0x2114585872917d2 0x27644a48c5714ce 0x264448189a313a2)) (q (w 0x2ac41ba89bf139e 0x29cc081837d066a 0x6660088d6b062a 0x96414489091355) (w 0x5a417c83010716 0x8f40c0835b10c2 0x4d447c898b06ea 0x23444d389430022))))) (q (q (q (q (w 0x5ba0f1ca73135e 0xfd421c816916ce 0x7d4592835706b6 0x265c4f18951026a) (w 0x237c4fa89df1222 0x2c2c55981e3104a 0x2a6c2a7872918ae 0x441ba8a7314ce)) (q (w 0x268441289c682d3 0x29cc0cc860302d2 0xdd42738d6b062a 0x54426583351562) (w 0x2c413b874a82d3 0x2d6c0b780790112 0x1a340758a670e52 0x274419a83751292))) (q (q (w 0x10ac65e8011026a 0x66646b888f0866 0x66437f862913a9 0xcd455889bf1346) (w 0x4cc305816909be 0x12ac29a8c710a62 0x666025850b0086 0x383c7688ce91805)) (q (w 0x209441d41e390d6 0x36140be8ec483eb 0x1a54314823d83ea 0x142c1ba84cb09be) (w 0x5a40cc8ab119ce 0x14d463885310c16 0x4cc28580430956 0x9c2025c3350096)))) (q (q (q (w 0xfcc5844133864e 0x66668a89c282d3 0x9c6412860313ed 0x239217dc04b1695) (w 0xdd418a8ea7145e 0x27c41f983351562 0xc0600889b1139a 0xc541808ea704e1)) (q (w 0x2ac41ba850b1ad6 0x276c4d884cb066a 0x9c617d80430096 0x276c13884df1665) (w 0x22e2021c0430096 0x441ba8855114a 0x441ba8c571616 0x2c446ea89828097))) (q (q (w 0xbee1df8a6c84e3 0x22ca180cf2d1165 0x4ac1d788bb140a 0x1e9c23c86a9097e) (w 0x315c533804b1616 0x12e00883f306ea 0x268c4d08513115d 0x227c690897a87eb)) (q (w 0x20a459288d687ef 0x32c32a443993a6 0x2bfa289c4c301d2 0x144a314caf30306) (w 0x1a5623c84c301f2 0x1cee342860513a1 0xcd453783751069 0x444ff82148e7f)))))))) (q (q (q (q (q (q (q (w 0xef4676888e842b 0x25ec46b804d02f6 0x3e4314475d9602 0x2b9402683bd098e) (w 0x8545858c570eba 0xdd42858a4708f2 0x44296852f1632 0x1cfc34a8ae48ebb)) (q (w 0xdd462b8b0b0872 0x1a56008833514de 0x397461f81831e55 0x2b1c3ae855d0d2a) (w 0xcd453780430a16 0x1a566d283f71632 0x29bc1ba8ca10871 0x27d221cc011066a))) (q (q (w 0x3cc08d475d8f16 0xe9c689475f81b2 0x234422d88de8f17 0x1fbe07e8c328f97) (w 0x229241ac6c913fd 0x276445989d11b4e 0x20f600886c906ea 0x3e41d78c870a25)) (q (w 0x11e444784c3097e 0x287446b883502f6 0x1ef45f4860313aa 0x27443428a67108a) (w 0x142c4ec897b0c16 0x1b2434a833506ea 0x180c138483f8022 0x210c41f89be9087)))) (q (q (q (w 0x1f5c313483f8d2a 0x20942c884cd1722 0x22ec45b853d08b6 0xfd445f88b5115a) (w 0x1f143ff87bd114a 0xdd43648a3314ce 0x227c41f43f58022 0x215e0458ac08faf)) (q (w 0x17641c38bcf0d39 0x1ffc4108b910c4e 0x237c3e58a330b22 0xdd40c188e31cba) (w 0x21de0088a17158e 0x2c9411783ef14b9 0x1ef42668b910c4e 0x116c41285910ffe))) (q (q (w 0x30fc4c18a3314ce 0x25f44b988cd130e 0x21dc00886c906ea 0x142c3648ac7142e) (w 0xf3442185b70d96 0x1f5c301804d0c16 0x2cdc0218695107e 0x123c425422f907e)) (q (w 0x1e642ae8d750ca2 0xcd41fb804d0b4e 0x8bc33586ab15ea 0x180c39243ef8086) (w 0x1a56305866b0f16 0x1f5e385870f1305 0xc7c62b868d1291 0x5ec41a888f1616))))) (q (q (q (q (w 0x275446b86c90e1a 0xdd44df897b13a2 0x384464f483f8022 0x2b94192831f1146) (w 0x1a5402685ab107e 0xfbc3058d7508f2 0x1aac6138af50a16 0x8be021822f0cd6)) (q (w 0x12a1f7c20f0685 0x2c5c4e989a31602 0x114c259864e8d2b 0x1572259c6130aba) (w 0x37ac4e1483f948e 0x1ef439f89a1138a 0x29bc1ba8d0514ce 0x1b7239fc011066a))) (q (q (w 0x210e021822f1c2e 0x210c425c59f0721 0x26ba421c043045e 0x18da43bc9a30e0e) (w 0x2c820ffc5b303fe 0x298a452ca630e0e 0xa245b448bf82ee 0x210c36c827503fe)) (q (w 0x9d63c5822f0086 0x39ec71c804b1d05 0x26fa025cb170d2a 0x29bc02586959d0a) (w 0x8bc2858315066a 0x20fc289404b84ea 0x2dfc38389d284eb 0x4419a874b041e)))) (q (q (q (w 0x272c38389be8db3 0x1d445858835107f 0x2240e386d9049a 0x2c5459e88771636) (w 0x18143a58a730e7e 0x4419a83750c12 0x2b4c65088348e7f 0x441ba89a111a2)) (q (w 0x3b0c1f984c491f7 0x1edc5578a7315e6 0x1eec58587a518ae 0x2c5c19a8375042a) (w 0x330477c42158022 0x21946ef874b0112 0x3a2c3a18add0302 0x8544df89c511aa))) (q (q (w 0x11e439f8b1711f6 0x29bc1ba850b04ea 0x14bc3388335045e 0x4442180430096) (w 0x85613f86368097 0x12e11783150095 0xfd658b83f51079 0x13167668a651dad)) (q (w 0x14cc20b83f50d29 0x29cc6418479094a 0x142c301878b0c16 0x10c02585b70d96) (w 0x237c40288da87eb 0x20144d3473f91c6 0x5bc04489af1356 0x1ca45f4873f026a)))))) (q (q (q (q (q (w 0xdd43648a67108a 0x1f6c402473f8022 0x23544e1808908b6 0x26844e589bf138e) (w 0x39c1d785510e7e 0x1d2c26184bf0a26 0x29cc3018b17066a 0x44025860f0c16)) (q (w 0x13341d9857a8e7f 0x4dc4128591038e 0x237c46d88c911ae 0x13cc47188d91186) (w 0x1ef45f489ff09e2 0x1b242b98a67108a 0x445398b1706ea 0x17643ff8b90826f))) (q (q (w 0x191c2bc86dd1422 0x2a3c6c643b38aa2 0x7dc76345738566 0x305c1c8838f19d2) (w 0x131401e83b30ae6 0x5f40e38591111a 0x271c46a89471386 0x4dc4d089cb137e)) (q (w 0x29cc39f8479091e 0x180c1d683cd0c16 0x142c1fa852f0a5a 0x12c307874b06ea) (w 0x4419a8043045e 0x2c02025c22f062a 0x2e0c46b41379c72 0x26d21d9c62b1166)))) (q (q (q (w 0xfd66708adf199e 0xeb22b9cddf15a9 0x10c42d38581178a 0x327c6628cf50aba) (w 0x1aac61384650646 0x8bc025866b15ea 0x15ba025c043066a 0x195c3a5864f041e)) (q (w 0x28e45e5860908f2 0xcd41ba8c5710aa 0x274c41489a30d92 0x223c184873b0022) (w 0x142c4ec897b1456 0x2c64297804b0996 0x2b92117c04307ee 0x10c117852f1456))) (q (q (w 0x11aa117c3f70096 0x8bc184c9bf1456 0x10c1fb852f0c06 0xc044d1422f8096) (w 0x142c62b8b0b13a6 0xc0600886c906ea 0x331a21cc50b0871 0x14bc025897b1456)) (q (w 0x1c9a232c04307ee 0x132c5158ebb104a 0x30fc0c18e5c88d7 0x2e743da456f8c26) (w 0x2e944c0898307e6 0x142c393856f0e96 0x28ac00884cb066a 0x12c1ba850b08d6))))) (q (q (q (q (w 0x10c1fb852f045e 0x39722b7c4650d92 0x1f1423c8aad106a 0x116c07e854f16ea) (w 0x29cc3ae8a4b0132 0x9c4265850b0c16 0x11942b7846b0022 0x12c1ba850b0d92)) (q (w 0x10c1fb852f045e 0x10c1fb852f0612 0x1edc180422f8096 0x298c13f85b284e3) (w 0x19cc3a085ed03c2 0xd543dd874f1786 0x4ac3ba86a906b2 0x1b6441484170862))) (q (q (w 0x274c3c585331166 0x9c441889031346 0xcd428586090e96 0x8bc02584ab0d96) (w 0x4ae00886190086 0x303a138c7b70871 0xc061c78e170e7a 0x298a10ac5fb0429)) (q (w 0xc042ae8bd1192e 0x20c41f282150c0a 0x4ac2978a2b075a 0x10c117804b0956) (w 0x4ac58b82708257 0x1764248412b845e 0x195c17c87ff0dba 0x1a145248ef51466)))) (q (q (q (w 0x275430589d1143a 0x4ac4ec8603162e 0x8bc02584cb06ea 0x4ae00886c90086) (w 0x4ac1178caf1759 0x22bc41288ba84e3 0x2bb449a830982ee 0x1b241ba8c571616)) (q (w 0x2c5c18a81370022 0x12c265850b04e2 0x2b5209bc12b045e 0xc541804271995e) (w 0x14bc515822f0086 0xf9602581370086 0xe4460786730b3d 0x28ac1f283150873))) (q (q (w 0x8bc02581370a5e 0xc243e541378086 0x29cc5338a9b0a9e 0x180c0088b17062a) (w 0x132c1ba850b0c16 0x4ac364822f0096 0x1724328412b826e 0x303c339873d0596)) (q (w 0x14bc5158315071e 0x12c02181370256 0x4de34a812b845e 0x28ac4468b27137d) (w 0x10c02581370a5e 0x2f6c327412b8256 0x442ae855708aa 0x15747768da0826f))))))) (q (q (q (q (q (q (w 0x3a4425986130632 0x1d3a117c66b07a6 0x4ac021866b0956 0x136c021804d0096) (w 0x2622021c04b0256 0x12e58689fd0e12 0x1a02095ca6910a9 0x21e2184cc49055a)) (q (w 0x61e6118583030e 0x21545e586571945 0xc661f98c571b32 0xf966098bf917d5) (w 0xc6222ac1751311 0x243c2d443198022 0x27c465a895688cb 0x25fc3aa893e88d7))) (q (q (w 0x2312259cd9f173a 0x34f22b7c2a9042e 0xff42cc45839bca 0xd342b7834a8b53) (w 0x76407e8c128adf 0x17c09d81a68b67 0x258a2f6cdad19de 0x4e230cc959176e)) (q (w 0xb8402384430026 0x39c0798ac1075e 0x2b942618c7b097e 0x4e00888c3119e) (w 0x28ac51c84171939 0x14f405e80130996 0x2a9c3d284790d52 0x1bec42a8b0b0f8a)))) (q (q (q (w 0xbfc62b8a33108a 0x23644648af307e6 0x60c47288dd11c6 0x3a62009c01115ca) (w 0x25ec4ec89d11b3a 0x215457c40bd93a6 0x25a4773812a8d03 0x1a04511412b92ba)) (q (w 0xc245398a2d158e 0x326423c86090256 0x2d34021850b0096 0x1862095c6050aba) (w 0x29644a446818086 0x119a34ac9d313a2 0x195455382fd051e 0x1a3423c88451906))) (q (q (w 0x25ec4e889490d2a 0x235a354c0110aba 0x444e8894915ee 0x2be452c893e8e4f) (w 0x320c23c8d050306 0x1aa450b8ae509be 0x2a7c2858ac71652 0x4ac55b8c710c12)) (q (w 0x329c5f846a98c0a 0xf9407e85ec8e77 0x1aa41568c2b0e76 0x14d409586090d02) (w 0x4ae6d286050aba 0x326423c8d9710a9 0x18142ae8ee7169a 0x25a44b8896f0dfa))))) (q (q (q (q (w 0x4ac021850b12ba 0x13cc75c82488d53 0x315c37d8b0b1592 0xa246cb862f14ea) (w 0x10ac21881ff04b2 0x11e46388d6b0a62 0x2d045a68c9914e6 0x142c35486050aba)) (q (w 0x440958609153e 0x268c38089b08d53 0x1fe46348ad48e7f 0x18142ae8b4d0a62) (w 0x2b6a354c12b0d52 0x7fc12c82891daa 0x31c4298842b0862 0x18244958b41128e))) (q (q (w 0x18142ae89c3169a 0x273454f89cb0dfa 0x4ac02186a912c2 0x355c43247418022) (w 0x2d344df85310ff2 0x1d0463486050aba 0x1f52095c12b0d52 0x20cc0b486d1188e)) (q (w 0x1eec5568b451786 0xfcc39684f106c2 0x33721b0c0110bb6 0x2a6c3ff883306f6) (w 0x116c2ed87f11692 0x1de40b446a98022 0xd8423c89630d52 0x25c44ac896b12de)))) (q (q (q (w 0x15ac285895d12d2 0x2c2c42043618096 0x2b4c62b86a98696 0x16cc2f647418022) (w 0x1dd609d81aa8ebb 0x274c4ea8b010631 0x2bfc18c477993b6 0x12c4c489811306)) (q (w 0x28b456387790026 0x12c0a886390a16 0x14d454f812b0c26 0x4ac1b0875d0086) (w 0x4e0218535153e 0x2d243ff8385165d 0x39642e1404b88b6 0xd221b0c9b11352))) (q (q (w 0x1f56540813b034e 0x1fa21fec3fd0b52 0x5a4130845b0096 0x25644b589630e96) (w 0x444ae896912e2 0xd3409f8a808097 0x4fc76d41698692 0x4ec67945a98356)) (q (w 0x4fc3ba45a98b52 0x137c67885a88eeb 0x29ea2d4c7f70866 0x13243edc01f015e) (w 0x10cc2d483c519d6 0x12c61d87f71062 0x14d400986130aa2 0x16a628580430256)))))) (q (q (q (q (q (w 0x1f6a3bac7750695 0x276a3edca27120a 0x170457287e98f0e 0x1eec5e18a5107e6) (w 0xd2c008812509e6 0x1dd43ed84df0e9a 0x1934298842b0866 0x2a7c2d48479094a)) (q (w 0x4c30985510096 0x142c021812b0a6a 0x3ce426f80ba8097 0x98422d8b2f0ffe) (w 0x25ac4b1874b07e6 0x25744b4897112b2 0x4fc3ea40bb8022 0x34f4325832e8aa3))) (q (q (w 0x2a0410c867f1056 0x1544679834b069a 0x1f6c28580bb1a32 0x2ec3ae84330856) (w 0x15442cc40bb8a16 0xab439d8c2a8b53 0x14c436780ba8e77 0x4c309804b169a)) (q (w 0x4ac54f85350086 0x12e74580be8027 0xc62009c0131b49 0x1d2c49e88e70d0e) (w 0x25a44b8896b12de 0x2ee008846512ba 0xd345b182190015 0xe3c0fb85510b32)))) (q (q (q (w 0x339c05d45998722 0x31cc1b040bb92c6 0xd86008846515a6 0x13cc0b681c5025d) (w 0x2c2c5538ac90fa6 0x315c42286fb0376 0x2b4c468894306c2 0x44232898b11f2)) (q (w 0x184c2cc80ba825f 0x142c0218a9f0256 0x4ba1b0c5350026 0x1d04231828f0412) (w 0x132426584790a9e 0x29b407b8417144e 0x199433186971512 0x28cc63087c50ffe))) (q (q (w 0x26bc72c89ab15a6 0x268c4d288f91362 0x441e284650ad6 0x7c0578ed2825f) (w 0x289c482842b01ee 0x11943bc8c710b46 0x139a104c50b153e 0x31ec26484ab01ee)) (q (w 0x153c76e8e8888c7 0x1f1462b838f0722 0x2ab458584cb09ce 0x1de409284f30412) (w 0x11942d98639025e 0x10cc23c850b153e 0xf1423184a50a62 0xd32097c01118e2))))) (q (q (q (q (w 0x64001812f1b9e 0x2a7c05d85b315de 0x184c008850b0086 0x2ee1b0812b0026) (w 0x184c6738d370095 0x27144e389cb137e 0x119405d89a1139a 0x4c0958a9f0a16)) (q (w 0x33a458385428097 0x7dc5978bd50ffe 0x383c1c8838f04b2 0x18bc008895d08b6) (w 0x25ac4b183f30c26 0x2ee4ae896912e2 0xd2c02a82a91db5 0x15442d4834d19e6))) (q (q (w 0xb6c699412f98d2 0x4be0978c69071e 0x31a459640bb8176 0x12c05d8209937e) (w 0x4ac29a80430026 0x2d1466e89628027 0xfcc2c884f10f76 0x25c44b5896f12ce)) (q (w 0x44285895d12d2 0x29ec0478c848097 0x1d3457280bc8177 0x119428583fd0176) (w 0x4ac64c84790096 0x10ac0218535153e 0x15745a685310866 0x4ac00986170026)))) (q (q (q (w 0x2f046668eda8177 0x4941a5856f0552 0x372c62b8b0b09e6 0x15741fe81dd14e6) (w 0x250a05ec01108ca 0x253a0b6c72f02da 0x215404489e10eaa 0xd2c102828f02da)) (q (w 0x2b242798125069a 0x211437d8b0b154e 0x372c4db801918ae 0x2ec05e830914e6) (w 0x142c02585310866 0x119454f85350086 0x326424784790256 0x44009855d169a))) (q (q (w 0x195c6248dbe8097 0x26fc05f845b100e 0x270c2ed85910d0a 0x25844e289c71396) (w 0x119402589a1139a 0x4ac54f80430a16 0xc62025c0130aba 0x1bfc49e868d17f6)) (q (w 0x259c4b1861919ce 0x25744b4897112d6 0x33dc22140bb8a16 0x2f600883f310aa) (w 0x2fe1db8b511311 0x5b6641864b0e49 0xb6e18c8ebb13a9 0x49441984210699))))))))) (q (q (q (q (q (q (q (q (w 0x176c1f9858b0da2 0x1a543e28b348633 0x193c09b8479155a 0x4de265855d153e) (w 0x15d409b86570631 0x1d1c05f8a9f05b6 0x274c2ab81f4826f 0x255c346882483eb)) (q (w 0x4dc4f489f713b6 0x2a7c26584df03ea 0x15c450b41378e8e 0x2d143d28d2d0c42) (w 0x15d43dd85db08b6 0x1d1c1f9885509e2 0x1a546828af90022 0x4dc641846b08f2))) (q (q (w 0x2b1c05f8c710e8e 0x4c02580430176 0x2fe2858a9f0256 0x17b209bc17d112d) (w 0x185c0fac2ad17ce 0x2a7c09580bb017e 0x2fe00980430a6a 0xb6e1fe8bb90721)) (q (w 0x10c05d812f017d 0x4c0958a9f0a6a 0x164c40d40bb8096 0x315c4128cdb15c6) (w 0x263c1b589470d1a 0x116c2ed86ff1382 0x26fc20b81f50022 0x18e428582db0a62)))) (q (q (q (w 0x1a3c5a68a9f0a6a 0x271c4e289cd1342 0x258468c89c30256 0x157402580430176) (w 0x4ac00986170026 0x320a025c60f0027 0x37d205dc4a50956 0xc2c70c84cd04b6)) (q (w 0x180c4b5845b104a 0x14f405d8531082e 0x2a6c3ff882117d2 0x239c5338a33108a) (w 0x259c7738ce7127a 0x1a04638860b12c6 0x25bc37e804b0e96 0x25944ad89711562))) (q (q (w 0x10c28588ef12ba 0x260a05fc0110026 0x1aec5a5412b942a 0x7d617f875a825f) (w 0x236a16dc6030025 0x1e1416e81c7163e 0xc660088845154e 0x24e418c8c651291)) (q (w 0x1e045bd431994e6 0x2a9c18c897f127e 0xc660088a73108a 0x5c05b819d0271) (w 0x2114553878505ba 0x174c64c40b78022 0x494279834908f2 0x4e6008850b0696))))) (q (q (q (q (w 0x5443c28165016d 0x35fa05bc01114e6 0x31d433f80b705f2 0x175c1cc804f0436) (w 0x11e432684f109e6 0x315c585850b1906 0x44154828f14e6 0x28b4233839a809f)) (q (w 0x20944fa40b78022 0x2dc17e8e5b05fe 0x2114553804f0996 0x64147831914e6) (w 0x13e008850b145a 0x4e205bcc5d1291 0x2dc62b8b0b009e 0x2ec5398a2d1ad6))) (q (q (w 0x33e42bc404f8022 0x12cc2c881c7040a 0x260c4bf8987127e 0x35ac4228be9009e) (w 0x44516801914e6 0x14c42188425025e 0x2fc29a80430176 0xb6c009860b18e2)) (q (w 0x1aec788404f8096 0x8c25d81188273 0x194c23184e7150a 0x154427984791906) (w 0x142c1a5812502aa 0x21aa0aac0110176 0x71c39388db0302 0x211455382dd0e5e)))) (q (q (q (w 0x2e3c4a6419d8022 0x21644aa89511292 0x964003827d033a 0xe3c1c882f9064e) (w 0xa3c1548a81181e 0x28cc58587ff02aa 0x143c5398d6b18ae 0x5560088aef0032)) (q (w 0x23f413e81811d6d 0x5f444e838f0722 0x55435d89db11ca 0x4c30582db18e2) (w 0x12c29a80bf009e 0x5562e98dac809f 0x182c63880bb0612 0x12bc6f1419d8026))) (q (q (w 0x67402742db894a 0x1aa2025c0bf0096 0x1a341cd404f8022 0x12cc0278c57016e) (w 0x11e432385d7040a 0x2adc641872502da 0x71c4a8404f8022 0x1b3c02740bf93c6)) (q (w 0x4451680190a16 0x320c3238724809f 0x180c097804e833b 0x183c21284310096) (w 0x182c05d85310d02 0x3b6a027c01318e2 0x13cc092838f0656 0x1c9423c848f0cde)))))) (q (q (q (q (q (w 0x315c2658b0b1906 0x180c4b585eb104a 0x24f44b1868d0e02 0x25744b88ab112ce) (w 0x10cc29a80430a16 0x31c430580bb0a62 0x4c027804b0c1e 0x15fc003412f8022)) (q (w 0x19bc1a481a70436 0x320c392816d091e 0x1c9a0b6c50f0c06 0x2bbc34b823d1982) (w 0x3a8470f89da847b 0xbf409c823c85fb 0x180c317816d0996 0x13c307812f18d2))) (q (q (w 0x31c402585350a16 0x175a027c0130c16 0x67463680fd0de2 0x55439d412f87ca) (w 0x10942188c71025e 0xb6c29886030c1e 0x4c025860b009e 0x258a097c6810097)) (q (w 0x4bc025813999ce 0x3694025c043009e 0xc9c6708ec6809f 0x13144468ce9071e) (w 0x180c49581c702fa 0xe42097c9c30c1e 0x4bc4df416d850a 0x13c46a8dcb0c16)))) (q (q (q (w 0x4e02589470026 0x12c0098209009d 0x26fc673804e8027 0x193a009c04b0026) (w 0x25a42ae8967191a 0x258c0c788a88097 0x258a097c959009f 0x67602188a91cfa)) (q (w 0x28ac412830112d5 0x215423c82750996 0x1c1c49e868712d2 0x14bc2968bfb12de) (w 0x29bc4b1850b033a 0x1a04021895d12c2 0x39fc05842098026 0x2ffc219807919d2))) (q (q (w 0x132c3fb88310f6a 0x8bc2f5804b06ca 0x25844b483f30a16 0x1c2c3358e9112ba) (w 0x10c00983d312d6 0x1fdc333804a845f 0x8bc297804d17f6 0x19ac1e9896b0e16)) (q (w 0x4c28586810412 0x258c49e895d12c2 0x10c097404b8086 0x189c0fa88028413) (w 0x56a117c59104c2 0x2a2c02c823d820e 0x9641c580b5015a 0x1d7c478806701ae))))) (q (q (q (q (w 0xbec0c0885b007a 0x3a3c0be888309ba 0x259c0e385911196 0x1d2c4b5845b0c16) (w 0x24f44ae860f0c06 0x258c4b787070096 0x2fec021804d0a5e 0x440098681033a)) (q (w 0x2bd41928f38833b 0x38443fb8c25193e 0x258c097852f009a 0x220a097c8a30cd6) (w 0x22a439284df0312 0x258c1e9866b0f16 0x1ab41918f2684eb 0x4bc13a804d184a))) (q (q (w 0x12c0ce866b0ab6 0x2f2025c0130086 0x1fea05ec6fb0f4a 0x2dd432a876701ce) (w 0x215436284790e86 0x274a097c0110a16 0x7d20cec8b9031e 0x4bc4e942758b22)) (q (w 0x13740c64301937e 0x274c42a8479148e 0x36520c6c50b137e 0x60c57289b709ba) (w 0x2b1c2858687031a 0x13458c852d0a5e 0x4c1fb80b70e26 0x2cdc09788dc831b)))) (q (q (q (w 0x6342ae83010306 0x1a1c5638b190a5e 0xfdc38980b705fe 0x9d456b412f8026) (w 0x235c0e382610112 0x63634389d113aa 0x1f2c46f81c7045d 0x182c0c68183142e)) (q (w 0x4bc301860f0032 0x2b1c38980b70d0e 0x2f2097c0111632 0x260205ec0110d8a) (w 0x23d45ce80bd0a1e 0xf41fe875f0032 0x29ec57284dd05f6 0x25d44bd8aff009a))) (q (q (w 0x14bc285812f12f2 0x4c1fb8b190096 0x69a05ec7470022 0xd241a5821d0292) (w 0xe42097c48f0c96 0x4bc32a82b11782 0x302c05d8c110e9e 0x4c02580bd0c26)) (q (w 0x2d1c2cf8ce4825f 0x2254362888c831b 0x9d64918946845f 0x330a180c6050871) (w 0x10c40ff828504fe 0x185c60885330856 0xc26009855d0176 0x181421c8d1716d1))))))) (q (q (q (q (q (q (w 0x12c05e812f0612 0x1922097c78b0026 0x30c2184c5d30b92 0x334460743198022) (w 0x10c421285d70436 0xc2460888270a66 0x4c05e804b025e 0x23f41198168825f)) (q (w 0xc041c782fb0722 0x303a0b4c04d0a5e 0x5a42ae83019822 0x12c00980bd025e) (w 0x23f41198d1c82d3 0xd861c782fb0722 0xd840b483090601 0x2f4097852f009a))) (q (q (w 0x3b8205ec0130096 0x3c9c425412f993e 0x2bd461381698646 0xf4c36e84310fee) (w 0x4c05e866b07ee 0x6a409f815a8603 0xac43cc82fb020e 0x157411d8b05065e)) (q (w 0x169c2d586ad168e 0xac633587f70d56 0x17d42e78d1f193d 0x1ab461282b11146) (w 0x5a4026866b0a5e 0x1ab461286ab0b56 0x14bc67a804d0fee 0x12c05e866b0602)))) (q (q (q (w 0x33b479c404b8026 0x1c243f780c3077a 0x2f6008896f12b2 0x258c05e84dd1e71) (w 0x4c0218209009a 0x17c6d640bd8096 0xbec600416999de 0x2f9c6e883ad0446)) (q (w 0x14bc2f68dad02d2 0x2f415682db07ee 0x29ea104c04b0026 0x8401382b1815a) (w 0x3f46e88c131ba6 0x183c67785ed02ae 0x2f467e860307ee 0x258a010c04b0412))) (q (q (w 0xc5401040bd8e0e 0x5a40d540218096 0x378c2478a570b66 0x329c17842098cd6) (w 0x157467e83db15ea 0x295c1568de30412 0x4e434042098cd6 0x4c02580210412)) (q (w 0x2ec6ae40138086 0x27e2010c0131906 0x2552021c6870d16 0x12e02189530d06) (w 0x13d209cc01102dd 0x44279416f8022 0xb6e00884f08413 0x13da180c0110a9d))))) (q (q (q (q (w 0x4421f43098022 0xd860088440865f 0x110a1b2c0110879 0x44617436b8022) (w 0xf6e0088784876f 0x28e21f2c0111465 0x441c044218022 0x10e600887428703)) (q (w 0x315a21ec0111089 0x44533443f8022 0x110e00886fa8883 0x1fd2231c01118f1) (w 0x4400c44658022 0x119e00884668033 0x336a1b4c01106d1 0x44522446b8022))) (q (q (w 0x12ce0088c06895f 0x2a92262c0111491 0x4463044e78022 0x13ce008874a89e3) (w 0x23a20e6c0110399 0x445e644f58022 0x14d60088b9289ef 0xdc22a1c011122d)) (q (w 0x441bd43718022 0x153e008877286f7 0x2b6a2a8c0111c4d 0x4451b455b8022) (w 0x15be0088e4e8ad7 0x36622b8c0111de9 0x446b845798022 0x16660088b608b17)))) (q (q (q (w 0x147a061c0110185 0x4404c451f8022 0x46008830a8133 0x259a185c5ad0f2d) (w 0x1a21aec8b706ba 0x31a402145a3804a 0x1726033815c8b53 0x2614738818313ad)) (q (w 0x139a2d4c2d70b52 0x275a273c3f3041e 0x33a473645d3832a 0x64c4388e0f1da2) (w 0x10c2e9898513ae 0x10e2d4889905ae 0x1f2412b831d1a11 0x3f40ea8be705ea))) (q (q (w 0x3f448f45a9800a 0x17ae04483608ba7 0x10c4a98ce713ad 0x60c4704043930a) (w 0x10e02189d70bdb 0x18be002891307c5 0x14b4026829d0309 0xc340f5854e8c93)) (q (w 0xed4518820f0af6 0xe8424e849f0f3a 0x1e4c3d684810746 0x20438a80010eda) (w 0xb8c17082970522 0x26b430889e5038e 0x4e40b780890106 0x1ef43b388211486)))))) (q (q (q (q (q (w 0x10e41f284430e52 0x339c4a983190882 0x261402189151332 0xdd409288e101ce) (w 0x42c1c940018e16 0x26145d781eb815a 0xa0c5d9430d90e2 0x41c06f80ad1afa)) (q (w 0x142c0b143a1820a 0xe8414489f30002 0x24dc0f589851132 0x25b476089c9061a) (w 0x19c02c813f0282 0x21c444c8985008e 0x7ae1908bb28003 0x20c413e82830246))) (q (q (w 0xe8405780ad02c6 0xe8e6708bb2861b 0xed645e806f0506 0xe2c0f5c32703d5) (w 0xc3403783b50903 0x43e78025003e 0x21c444c89850192 0x1bc2404001917a)) (q (w 0x363451589b8861b 0xc3414180a51766 0x22f4037807103d6 0xc341d0815a861b) (w 0x20c4091430d917a 0x37c0ad43a182ba 0x2841418bb3076b 0x8f46be44818902)))) (q (q (q (w 0x4186848100de 0x5dc44c8871117a 0x2614470817d0302 0x31545d940018bda) (w 0xec1d1423d81be 0x7ac11e81eb0232 0x46c41880b483d7 0x22f467481ea847b)) (q (w 0x26140c0817710e2 0x647080010bda 0x444c817d11c1 0x7ae05481628003) (w 0x10e2186c1250271 0x157a1d1c1390e72 0x20cc2904481885a 0xd4c21c83e50f06))) (q (q (w 0x393224ec70306ea 0x2b8c21f4521811a 0x600089d68bdb 0x283a331c20f08c5) (w 0x1c8a332cd9f04c6 0x337c1a3466786ea 0x64415581cf0cce 0x1d1c59481d5034a)) (q (w 0x61a0e7c37512b2 0x73c0c8813b17fa 0x7541ba8959034a 0x2bea0e7c7471652) (w 0x20343224667811e 0x1a5666f8b808d03 0x201234bc847065d 0x14343a346a996ee))))) (q (q (q (q (w 0x2ca41ba89590006 0x1ab409f81868d5b 0x1432356c37512b2 0x3e435646cf828e) (w 0x25da378c9770e8e 0xc2237dc4791cf2 0xfcc37d86450f72 0x25e430789810aa6)) (q (w 0x1bdc3798125028e 0xa3c225897f086e 0x25644c286f105e2 0x14343a38b2906ea) (w 0x25643a38b290006 0xa944bb444b86ea 0x157407c8dfa8a1b 0x51c00485b70d5a))) (q (q (w 0x8743a382ad069e 0x32fc1ba89591652 0xab42df82f103ae 0x2ca41ba89590896) (w 0x6444bb444b8e8e 0xdd44ac81d511ea 0x75622587471652 0x25640c880fd11e9)) (q (w 0x112c3a3897706ea 0x6440ea82f48323 0x6466cf814d0e8e 0x1d1c17b81cf12ed) (w 0x1a842c88d0e839f 0xbe459486f70dda 0x1a0441041d58322 0x261c4c081d50aa6)))) (q (q (q (w 0x11e434a831d0c1e 0x24140348ceb0996 0x261414786f70de6 0xaac0d4861312fe) (w 0x6440e782ad0542 0xdd44ac8b290e8e 0xebc354406992ee 0x11e401889870c8a)) (q (w 0x1a5420881fd063a 0xa3c37b86f30286 0x154c30489830c2a 0x25fc034860f1302) (w 0xb9415581a90c26 0x261459481910542 0x25643a381cf055a 0x19644c441d586ea))) (q (q (w 0x1644691867b1522 0xbe44c38db10666 0x18244c18977051e 0x25fc30789810aa6) (w 0x6445fe82a10c26 0x73c15689851652 0x7f61ba89590e8e 0x30145fb8ca51311)) (q (w 0x2174092807d08be 0x96411c826d069a 0xc742d4800719be 0x7544bc83f303fa) (w 0x18240a689811306 0x367c46680690c1e 0x64415082ad1652 0x1d1c0e782ab0352)))))))) (q (q (q (q (q (w 0x1a64bb837512b2 0x2dc43ff84451835 0xebc1b087a1160e 0x1140a4807d08be) (w 0x964136834d10ba 0x16a44c1800719be 0x18240a68981063a 0x233437b860f03fa)) (q (w 0x25fc4c2828f1b3e 0xb9415581a90c26 0x6440e782ad0542 0xdd44ac8b290e8e) (w 0x25ea022c06912ee 0x6445fe88850326 0x6a4022808f10ba 0xdd44ac81cf0556))) (q (q (w 0x1d1a022c7471652 0x2ca402280030d9e 0x1432034c37512b2 0x184c0048003055a) (w 0xdd44ac80450e8e 0xd240348b290c2a 0xdd44ac8045043a 0x1ab447a40459652)) (q (w 0xdd44ac85cd01fa 0x1d1c02282e917fa 0xcba022c9770322 0x183427e40698f3e) (w 0x1b9c408407d889e 0x1094207414d8dd2 0x334c3878a628323 0x2754386897a839f)))) (q (q (q (w 0x7f630381d58fae 0x25fa172c6dd156d 0x2602174c9d10e1e 0x2c8a207c9d30e1e) (w 0x1c3c49f44119a3e 0xc9435a44459292 0x1c3c4c243259aca 0x1fdc719444b93ae)) (q (w 0x1c3c4d1445f8bf2 0x25f227ec1fd12ea 0x38ca286c9cf0e1e 0x2d922d4cb1909b6) (w 0x15f410880870762 0x2b745f482470496 0x5343f987ed08f6 0x1ba437383f30b82))) (q (q (w 0x1b82043c5530dda 0x21c4bc814d95c2 0xba428684fd12e6 0x64301840f0c0a) (w 0x17e420b86ed0c12 0x84612c8ab703aa 0x21c0a6c14d1571 0xa6c108870f1322)) (q (w 0x103c28684fd0342 0x2adc2fc84170c06 0x181417481c704b2 0x1bb40ea86090032) (w 0x15f421d85c0810f 0x2b745218bc30496 0x21c32088171026 0x1b9c65d8445038e))))) (w 0x182400c84fd0dd2 0x181417485530dda 0x9640ea8603081e 0x10f))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,316949526759176625789826744368),(9,1094496220117393614),(12,11677450286),(13,516126),(16,69521389070625237620080840),(28,7969898747490334834823),(33,16241320050),(34,12885426239),(36,8929206035155875692742),(37,136355683680375),(38,139103053611165),(39,102265050898490),(52,1661872248267030542),(53,779209057533853835),(62,8154397743114857177230),(64,122406174417886809864421391),(67,34065524349333791818371242174171734124),(74,98416425255046),(75,113261375783055),(76,74962256289190918019350625),(91,12214345782),(93,8486497687635838484680),(94,102263239417914),(95,8855473083357954695207),(96,986403230916870298),(97,74961887142613322904313953),(107,2596428235151315378489095767769102),(114,65289816381322892860866696),(116,8966135548799832473746),(120,105563586429025),(139,698140964632444958),(149,16107700336),(151,9335174031206992150696),(153,106114617516185),(155,1080947480969617439),(156,10551816850382935736334),(164,119857237680263),(165,119859250954395),(166,9335115460773141291098),(170,1094503917302538423),(180,133603213631627),(182,16174817449),(183,12765696388745191309338),(188,10470228112),(194,7674750842310646415500),(195,12886179992),(197,85771571429441),(198,626472622282310626644432699544),(200,995415378242396298),(203,118211594076249),(204,1035947773277429850),(205,80273610948643),(206,128653330300993),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(221,194621209362531),(225,13208413748962376736809),(228,264946977058590268120166260767),(229,1135013219238289532),(230,4612231017210392854588),(231,864790096045736065),(233,1040432130579177622),(234,16107700353),(237,819750800968704134),(238,76171477315281164759916679),(239,1035927981128999046),(241,1121522764005294096),(244,986399382491603083),(245,8117508742071639507089),(250,69955552220664109584476591021938368550),(254,13893107841),(255,74962293209714411527741616),(260,12765696388745191374874),(265,6369280803736156874078517545369659),(266,9335137996364538454189),(273,1053937981860438154),(274,8154424767462272884882),(279,1053962169773678616),(282,130304208887976),(286,547222695745580433061920735368),(289,9150553451042148909206),(295,12550848575),(297,1094498966681591986),(298,37783285817029446360088636),(302,8080646800015487058055),(306,123616834470152191827386402),(308,15503015966),(311,1974335),(312,16174817432),(314,1053962171786944566),(330,309519165923712734181814820878),(334,132505379938449),(335,2312442300355490579888528234397714),(337,16644571256),(338,599232500292500697545736077446),(344,864787895008985224),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,15436898511),(349,1089973376620322962),(351,9335146996966924705946),(352,8929264583050610270409),(359,139102986346675),(365,12765696388745191374922),(370,134156257853569),(372,126456723152998),(373,9298280542513306992820),(374,1139539913576513739),(377,102815948292235),(381,968386083560824967),(382,16913399937),(384,12987084341976316444752),(386,11437499272096421175318),(387,981890284366291041),(388,12765696388194831515674),(389,1121528812863496361),(390,10552235702191046967310),(394,1581239),(395,133053390217246),(396,316949526648401579158459105306),(402,75264192533143952133660801),(407,1504246261309063182),(413,61484137329517490863202840530167226395),(414,11585104750433446281258),(415,11585104750433446281242),(416,11585104750433446215706),(417,11585104749883086422042),(430,8486340029207381065789),(431,8929210537655454359691),(432,1504246261309030414),(433,9150580474289180573846),(434,1504246261309063238),(436,4612217478921505357866),(437,1504245711217672206),(439,981890280138301504),(440,1427417853497561692503810820003325882524778527),(441,777502516148493539412450148399),(442,516155),(445,63145469517485875874361892038716915792),(447,15502786590),(448,20771662187728113116807956206895767614),(458,911200341589567195945001427024),(461,15436611686),(463,9187559539076259971189),(464,517514552801962505459857457288),(465,316949526648266438180530733070),(466,599232499111769452597506089134),(473,1278104),(474,815237854552858764),(475,4612231017210124419128),(480,1040450275608486038),(483,119310837670039),(485,1035947225669755014),(487,108203214755541698122162214),(489,139104932995265),(490,8966153571994233585811),(493,316949526648266451926372466710),(497,8486470663288824971398),(498,1860057023036440638),(500,1049431081818857606),(503,94905178327219974422519834),(504,8633918497494803005611),(506,7121231428158852571164),(507,1573020),(508,1094498968963571890),(509,262473514573395310948597170186),(510,1094477525533565062),(516,73450582456316567458594962),(519,128655746408554),(520,1089973926577488042),(524,1049465170840576134),(525,990912328974688403),(526,990912328102027403),(527,34712091304463106807660369394347935324742397526082),(528,316949526759199150935326048312),(540,1945625415956480062),(542,1891582220428034110),(543,1873567821918552126),(544,1927611017446998078),(545,1909596618937516094),(546,105565331136566),(549,133053792919666),(553,134156727500975),(554,1135012667535384605),(556,1080992561818869790),(559,76473745654671819545247873),(561,38690127764679313699717146),(562,15790989454375851352126),(563,767588415002580706571346960434),(565,37783285803524145908678718),(568,8892262983769162653838),(571,131955691233424),(575,7674768884196946591880),(576,8929282592500579123370),(584,111228296676491043724427368),(590,1393962652810188404700911412140569739947106338),(599,38689869460746876463071270),(601,316949526648509678744729436222),(602,9335146994218279608473),(610,36876702132791713634910270),(616,623997044361407791259945992392),(618,297135835857880420980431011864),(624,136903761952921),(625,16443252917),(627,2170443156859309931684232843091982),(628,1139547611097038878),(629,1135043461982527668),(631,65289927295974515405848711),(632,316950433490457350055968604222),(633,12483674158),(634,38690127764679864059576346),(635,12987052816778924785689),(638,12885958734),(647,129205166907531),(649,73450582442805770187129014),(650,2596448045516895853458834854494222),(651,118207567044679),(652,121510196502728),(653,138553096110173),(654,76171477310752275358351477),(655,7018293144695921616968264259731482),(656,7674777866107433869448),(666,38689980141187678482087983),(667,13577366650333038387277),(669,57491443542417847953778846112267059206),(670,12987052816778924777545),(671,1053944573828915243),(672,8966171583096624423118),(673,37783285803524144297918512),(674,968391031765778567),(675,7933036814230610911367),(679,316949526648266447527789019174),(680,15938563406965527765054),(682,194620672491619),(683,1053968768856678506),(684,810742502202212376),(685,38690127697123120131727374),(686,15705358563),(687,1090000867967975594),(688,1089998668676251814),(689,130307833077937),(692,131954281152609),(693,38690127764679864059510810),(694,73450766923757856256327884),(695,4722884429816101527578),(696,2596450523211359430959640187748408),(697,12953444504),(698,1080990366620901488),(700,2596457951153826611661244591734846),(703,136903694753961),(705,7969961829223347151000),(706,70428452361209932601024662),(709,21270183535853054186368120731015438398),(716,316949526759199144338256281656),(717,2535600816102142132265419658395682),(718,13577672901705373409360),(719,1139544862251368625),(720,927820695659610193),(721,1089990971020664967),(722,1121528813870317752),(724,119310502068353),(729,8966158069546815512711),(732,20771479616320841815933116225465679906),(733,111528129518700475678392368),(734,15771418720),(735,1094477526137757862),(740,8117274542246028517515),(744,121510733349021),(745,972895730905047175),(755,1573016),(756,133056612221051),(757,12322785372643577421855),(758,1715941834960584766),(763,8043618165941666365563),(768,9335174031211019190465),(780,12886425658),(783,15200680130468276559932),(785,954879131560116373),(788,1116998272918937697),(789,10470228065),(791,69521167655635012883234963),(792,1117024664621359281),(794,11806479192865622130736),(797,886402246951244012455650451494),(798,114852565094406983399596124),(804,626470505813202230350223360140),(815,927825092632232001),(817,316949526648469115558536011802),(818,11142342353119804121105),(819,58034896346016968987901983),(820,2150183021712667094620374800023562),(828,1135043461982863577),(831,98967590625448),(841,76470351061902905220145289),(843,1562793056464879630),(844,1139544861982654621),(876,9150638998538911440939),(881,133605830647955),(885,56220437682920203387068467),(890,599232499111764944048062873734),(892,927840490828922958),(904,14351864145614343323654),(905,16643981377),(907,133056611442718),(908,14315123789751604543522),(909,117659825176744),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(914,9187577558973267247304),(916,3514655),(917,3547451),(918,2596457948433337581060219975884860),(919,8486430115490425069607),(920,8634098644228005576842),(921,3383583),(923,1121530462063755417),(924,3547423),(926,139104060121269),(927,138552290582606),(930,3187043),(932,2393581855891491147619543585964046),(938,316949526094864129164793167886),(940,5050854837021437157634275610689584),(943,7969961800084342595720),(944,128655343706227),(945,8486326530506415587462),(947,3547447),(948,2028399433919380983149711151349784),(949,6789108968389319221384),(951,30226244894692669781499910),(952,126035018231867612016033842),(955,13872496542762679066649),(958,133056343490679),(963,1080992561818869856),(964,11437499272096421175334),(966,856730678146176996341057290266),(967,80273610948709),(968,15052993570294320398402),(970,1837511533753065478),(973,80273610948638),(978,3481935),(979,3514703),(981,1974499),(983,8966104026352293486731),(984,7969817698090674757768),(987,136352394829920),(990,3514715),(992,968389381894381703),(993,1035908187906162790),(997,1080977166776803358),(998,1139544312226996437),(1000,1080944184179867760),(1004,13060772240176380764199),(1006,1094495670428213395),(1009,120409074057373),(1010,8633913996085943459883),(1011,1121523315238314134),(1012,1135039063197065312),(1013,2973999),(1019,136903762043084),(1022,702641815480746012),(1024,16174817455),(1026,13208413754460270772294),(1028,9298280542513307295960),(1029,1139531115805253786),(1031,166077403523400067532851748251877536776230),(1034,981870484633411611),(1036,1089990971155439762),(1038,76171514204273961841959128),(1039,1080943078694838302),(1041,32644945066126123295170586),(1042,302093037066712479041694851134),(1043,1139544311555875029),(1047,1053922586415644778),(1048,14832836817),(1050,12765561280206010277919),(1051,12953395353),(1053,131951596798049),(1055,136354072633434),(1060,986403780672577675),(1063,842273747645841542),(1066,316948317316753594907674402878),(1067,58034896359533268515733601),(1083,136353267327054),(1086,684627416971264024),(1103,12886179937),(1106,1116991675178483841),(1119,810742502201221149),(1122,98968060395688),(1142,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1147,2454431560583041301546289728946210),(1154,118761685377159),(1155,116009685147786),(1157,1053937981860438171),(1166,1135006073687965820),(1171,1139547609419415733),(1172,139104530170037),(1175,118761685925911),(1176,9335174031760506552529),(1177,139104530301109),(1181,114852675792881974466011165),(1186,126458199982199),(1199,133055269781627),(1242,810742502202245148),(1245,136353804632183),(1267,136355684073591),(1270,133056611958907),(1277,138554707361915),(1280,783705507583754289),(1281,1139539913106686152),(1282,12322934001327489499206),(1284,1612353544764842019),(1285,1121523865061171353),(1286,13208918160367315337286),(1290,16107044929),(1291,126456722931809),(1292,2548015),(1293,2941231),(1294,1117019159009239136),(1295,1117019161626460249),(1298,3449209),(1299,1040450275608019079),(1300,13873054991866326212696),(1301,119311441690777),(1304,13872496542763753201752),(1306,1089992620221554834),(1309,36574286196931022469922886),(1310,1035927976296177703),(1311,8855473062466563088465),(1312,1080943081916342302),(1313,3481959),(1318,1058466873409683663),(1321,8486367065100608528481),(1322,119311240405195),(1325,116562259992721),(1327,139103993299117),(1328,91277699689437103546294314),(1329,98967590600800),(1333,133055739748507),(1334,968386083359498375),(1335,128657491705979),(1336,136354878636151),(1337,136354878374007),(1338,113259361722383),(1340,91282533294896190184472590),(1341,1573008),(1343,932354533937168400),(1344,1094477525801844870),(1345,1121528812863414441),(1347,1139547061408899245),(1349,118211527385238),(1350,3023207),(1353,1121523864993988761),(1354,990878240020242571),(1355,1139531116342124698),(1356,6752269523437428572296),(1357,3514721),(1358,132504104665257),(1359,138554170359931),(1360,12885958686),(1361,105563317870616),(1363,3449143),(1364,139104597450987),(1365,707150362641645626),(1366,3383643),(1369,3416379),(1370,105565599572026),(1371,16913006721),(1372,119859653386330),(1374,1134987379708313724),(1375,80273610948704),(1376,864771402066083937),(1378,139102986444973),(1379,13825998926),(1381,93698576846899878155304982),(1382,3383607),(1383,138554707230843),(1384,8892366577553157922832),(1386,1245328),(1388,14020088508102268911676),(1390,3547439),(1391,12953444525),(1392,139103053766856),(1393,3416445),(1394,12886147169),(1395,1116998272918749241),(1396,2434136759790973803798492227059736),(1397,106114952462382),(1398,85768014356507),(1400,136347428249630),(1404,128655746220063),(1406,1117025761380720704),(1407,1116998272918937664),(1408,136351656632416),(1409,139103993299149),(1410,1139547611231699122),(1411,3383631),(1412,13356005721448725102666),(1413,3416411),(1415,1139547611231748312),(1419,16644964481),(1420,16644571265),(1421,136351656714294),(1422,16174817453),(1423,69518842685763405895426071),(1424,1116991675178483832),(1425,1089973926376145066),(1429,108203325499062034197168166),(1432,121508115734677),(1435,119859653124186),(1436,1053905541636317280),(1437,7674710322558048206879),(1438,136354877939814),(1439,118211795427475),(1441,138551351017503),(1442,3481969),(1443,1139544862251368620),(1445,16913006716),(1447,1116994424628682904),(1449,3449203),(1450,792727552393306248),(1452,13577366650333306880080),(1454,338959789446435038688415008854764773752854),(1455,65289669010057027776749704),(1457,102816753819802),(1460,1278096),(1461,12886392886),(1462,108203214751035348977377327),(1463,1135043453391888414),(1464,3416435),(1465,66498742309026112249938060),(1466,995413729243398294),(1468,1103514961828012178),(1470,15705047146),(1471,9150639005139001606187),(1475,972895731106103367),(1478,911186135677808726171221499951),(1479,111225640025575111036100625),(1482,837732759052410931),(1484,5131751722760939329735496642838576),(1485,864757652734271518),(1486,927847080649941007),(1487,1139531116342493384),(1488,986406529451647123),(1489,1117027414004408500),(1490,10201342017),(1491,85768349671449),(1492,7933045819780329840787),(1493,7969930299079226622057),(1496,12953518129),(1498,990912328639144093),(1501,16980344949),(1503,869296444452053046),(1505,3481963),(1507,9298276025712023183453),(1508,58337017233056073467568159),(1509,3416427),(1513,12765709898993713274909),(1514,837768498281513018),(1515,98967590600734),(1516,1080977169931051089),(1518,13577871088677286715472),(1519,12214329375),(1520,9298276039463032750258),(1521,1139547609419391129),(1522,1094495120404332698),(1524,3449191),(1525,73450729886136376067539078),(1526,968390482010407111),(1527,55012618834602977764950150),(1529,121510599164104),(1530,995413729243439254),(1533,12483739711),(1536,1116998273120706712),(1537,1035926881885814886),(1540,869296994879168658),(1541,1859759),(1542,2028404386284037923462673126735878),(1543,1116998822675251352),(1544,1139544311555645621),(1545,1094477526070509718),(1546,1094477526070542490),(1547,1139544311555596466),(1548,1139547611231781084),(1550,1094495120471548054),(1551,1139539913039519898),(1552,133605831123122),(1556,120410617782426),(1557,1094498968359362743),(1558,8597155617034575487126),(1562,37783285731457754301284414),(1563,2028466290842674116885172300431366),(1564,8634067138824709456076),(1566,1053928081825734687),(1568,138548935098393),(1569,1040449725517127830),(1570,12765709902292852490266),(1573,9187568539678377894089),(1574,94904624852840169098043423),(1575,7121262966551994310710),(1576,61057026490673648194666635),(1577,2535603293493525560508444580634683),(1581,100616656593031),(1583,9150620988537844391975),(1585,6789090952341408063623),(1588,16711688345),(1589,1094503917571219669),(1591,767581161521517549085480239126),(1595,1040450275608510671),(1597,118761685926023),(1599,130870573684138420438614038),(1600,1121529913046393045),(1601,8486475169637500305608),(1605,111225344855148633803726895),(1607,8486331036855090659496),(1608,842272097908900008),(1609,1094495120403939478),(1610,981904030141407378),(1615,124806650757288),(1620,1053937981860438159),(1621,1094502817254269129),(1622,819738701575143455),(1623,16174817425),(1624,1094495120404390089),(1625,7969817691493336531089),(1627,133603213615274),(1628,972895729294188627),(1629,8486331036855090684078),(1633,102816418201768),(1634,139104597401773),(1636,8892393620597372199057),(1637,1581113),(1638,106114684625049),(1639,106114214731921),(1640,106115422847129),(1641,864790096045736000),(1642,9335174031209609765079),(1643,6494033123002691993736),(1648,12953493657),(1649,995415378779332754),(1652,12953428113),(1653,118211594018951),(1654,972895730301067417),(1655,133603213631642),(1658,139104933011692),(1662,1094503914618151085),(1663,9335174029561080512725),(1664,1103511116020621519),(1665,986399382491603098),(1667,120956816351372),(1669,8929206035155875651785),(1670,64383048328715367900954771),(1672,1067481768238899372),(1675,106115422691473),(1677,14020088509750865256508),(1679,102816753819818),(1684,1121523865061097589),(1685,981886983817895994),(1686,12322906976431257542726),(1687,73450730012249808406995078),(1689,1121502422503882887),(1690,8929066406522781909138),(1692,53199082445646305766228104),(1693,9335133471323024957615),(1694,7969961829223346929810),(1695,100059182260253),(1696,1819518574713471015),(1697,788210208870621214),(1698,100065759191064),(1701,932325396946477086),(1702,13577348635934797389872),(1703,111225640025577860217970735),(1704,1085466478122246174),(1705,7969898747490334834833),(1706,968367938397724810),(1708,127243944051481690294075442),(1709,1121498024188764299),(1710,4908912642396202648349303235002568),(1711,1117024664621359272),(1712,1121514518809747640),(1713,1135026959375114270),(1715,981896331680506002),(1716,138550948356126),(1718,684613670324084766),(1721,972895727415115923),(1722,8597218685024632193230),(1723,1094503367748239538),(1724,106115221545133),(1725,1080925486374330383),(1726,106115221528721),(1728,1085473625149415454),(1729,1121502422503882782),(1730,129204831051806),(1731,927794302950825999),(1732,138548935098399),(1733,896308694488260742),(1734,7969822201690302128264),(1735,9187397382547679944840),(1736,76170370370987218372296849),(1737,108203214805083494590242854),(1742,532543),(1745,139104597270685),(1746,14631305306),(1748,1035890043547951183),(1749,8929061900173704495227),(1750,133603213631658),(1751,109412288162616967747461162),(1753,139104395952301),(1754,12550594707),(1755,8154447287659701821638),(1756,968375087236792473),(1757,1053939631262097546),(1760,9150404784419448447030),(1761,930969599633477189230731780152),(1762,1099011914909573335),(1763,1094495120471548039),(1764,990912328102273181),(1765,1491007),(1766,747786514375139103323181146126),(1768,1094477526137757831),(1772,109412398870107956040917039),(1773,85222285762590),(1774,594274090083935937876026572940),(1775,12953444497),(1776,113261912113215),(1779,124806113878154),(1780,86321998692445),(1782,222109000056931),(1783,102816485163155),(1787,117570471193471488694116358),(1788,1753280),(1789,8966135553199758000274),(1791,1121529912375124149),(1792,117570471175457090184601610),(1793,797232252337733780),(1794,64684246671374755394920582),(1795,139104933011676),(1796,9335174027911947329752),(1797,113643491687329515422146616),(1799,16711688373),(1804,34349392301698367826761892087960688742586007355439),(1805,138554170097787),(1806,1121515067961442473),(1808,653100020690649169),(1809,1085466478256726161),(1810,128651115626587),(1812,1053962173397557326),(1813,828762946549137542),(1814,7600923328665922953231),(1816,8855419025868774957083),(1817,14362869889),(1822,119859250946183),(1823,8117490716677812420753),(1824,584374197506495571929278423180),(1825,7674750854955567030412),(1827,8080633257327412322444),(1828,6789217056979600720008),(1829,842259452384034912),(1830,7674552679528794251400),(1832,1121529912375025817),(1833,995412625906122888),(1834,1080992568060108912),(1835,1135039062123438192),(1838,136354877857822),(1839,1080962878159519856),(1840,9003105606937009922230),(1842,864793391291850816),(1845,98967926169768),(1847,100063545024542),(1849,126456051982451),(1850,886400735683243987683269599279),(1851,8633913994994351669371),(1856,8633945489401927565418),(1857,128653330301025),(1862,128655343706142),(1863,927843781712404495),(1864,1139544862251368629),(1865,1117021365079072888),(1866,1053921484756230175),(1867,1053968771272630374),(1869,837748702038147103),(1870,71334740848004539675189385),(1871,66800715464475091397607563),(1873,16912711804),(1874,8855491099955487432747),(1876,138554169581598),(1877,111230473072524620821037086),(1879,133053390217312),(1880,138554706968699),(1882,113259362132046),(1883,1135026962529476624),(1886,133053390217307),(1887,105563317608479),(1888,133055538217083),(1889,1117024661198004336),(1890,1035927980054863896),(1891,981883686357368922),(1892,6641625096038661234719),(1893,85772108308511),(1895,869293696008462448),(1896,136902151053457),(1901,6641535016349532831884),(1905,8965959893569615552647),(1906,9298140900131283918875),(1908,1022435325195247754),(1911,8117553796212875042955),(1912,9298212957725321977899),(1915,869293695404482590),(1916,11142315338119512449038),(1917,8855504605810728960144),(1918,2129900615736198756450881027457048),(1919,1139543762806513837),(1920,129205166882955),(1922,1089973374069727248),(1923,1089973374606598168),(1924,1053944577587634200),(1925,981886983012835344),(1929,1135039055748030576),(1930,1135043453794582643),(1931,1116976278525452319),(1932,73450730016758360065032392),(1934,1094495670428688586),(1935,15975362285431414972430),(1937,94907281256061970101428255),(1940,128655343706208),(1943,102264782725178),(1949,129207314636939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0c2e083f30299 0x21c14786411026 0x112c2fc85530c6e 0x19ac35186a7075a) (w 0x1ba437386570cea 0xba427e8b19156e 0x754301840f0c0a 0x117c17240878b52)) (q (w 0x75458c8ab7010e 0x18dc35182e4810f 0x21c2ec81d51632 0x71c14c880e829b) (w 0x68637686e90dce 0x83c0d083a50889 0x9643768019156a 0x846174844b0aa6))) (q (q (w 0x1fc716870f10cd 0x190440b8add0492 0x1ba4373828f1c46 0x13f40ea81fd0dda) (w 0x136c5cf41fd84b2 0xfb455c84791c66 0x2dc42e38daf0c7e 0x71c12387511796)) (q (w 0x1b9c0fe8cbb088a 0x182400c84fd0dd2 0x19dc32b82590dda 0x19ac22585530d4e) (w 0x21c2ec814d05ca 0x18141748b19156e 0x7f60ea8603081e 0x8440fe82051645)))) (q (q (q (w 0x103c32b866b0d4e 0x75430286090c06 0x17640a682e50cee 0x7f655b8b19010e) (w 0x7f465d8e2314f5 0x53417286770d4e 0x181430480870bb2 0x21e0ea8b19156e)) (q (w 0x38ca0a6c281039d 0x75458c829d09ae 0xd02043ca7b010e 0xb8a0fec2310456) (w 0x357424942118532 0xba6704863685cb 0x2a8c572817b12f5 0xac70243a59542))) (q (q (w 0x2a4c10181230242 0x2a0c143832d0076 0x29ec1fb83a50b5a 0xae58c81d5010e) (w 0x11cc192814d05d1 0x21c55b804d0b56 0x29ec0158b1903aa 0x73a0a6c3a507ee)) (q (w 0xe940a68db317c6 0x2c640ea8087156e 0x156c49e402b8056 0x112043cdcd12ce) (w 0x62c4bd414d9b3a 0x6544d140f181e2 0x73e5a284428317 0x4e20eac771087d))))) (q (q (q (q (w 0xcc05942038112 0x5f446942e9811e 0xe3c190888b1366 0xe961418390864b) (w 0x37e467483250e36 0x26cc0c088d2864b 0x2a62192c32510c6 0x46a207c03701ea)) (q (w 0x2cc0a98417804a 0x38820a9c033016a 0xb41f5443b80f2 0x6dc0dc828a888b) (w 0x8e467a84108517 0x19dc5a3444b8466 0x1e9c220445f8372 0xd2c48583488927))) (q (q (w 0x1954371822489fb 0x34424a42258696 0x13f2286c4a509f6 0x16a615481b90c06) (w 0x1b5a2d6c3f30611 0x93c49e45b78bda 0x7dc73545cd86ea 0xf922f6c391071e)) (q (w 0x16da31fc3750d86 0x13c22dbc3530d7a 0x1f42278c6b70cb2 0x30aa33dc13b027e) (w 0x16fc0eb89070aba 0x10fa340c21d043e 0x256234ac02b029a 0x25ea351c96f05fe)))) (q (q (q (w 0x3cc19246a99d7e 0x1ad6245877c8d5b 0xda2367cc7f0871 0xa6423146f1840a) (w 0x17044ca44638d16 0x6a37dc399073a 0x14403b401b86f2 0x1a603486248e1b)) (q (w 0xc5a23fc42308fd 0x183c00c470f8306 0x257422d80690112 0x1b9c5cf8a4d07da) (w 0x964760852b0de6 0x27b42f7896b0bb2 0x1a4241895e80d3 0x43618ec1062e))) (q (q (w 0x3abc760852b0dc2 0x1c562958a0280d3 0x1c6e760852b0dc1 0x3c140be81531e0d) (w 0x2aac75783170302 0x3404256850508ea 0x3b042958ebd094e 0x1b7c4f685ef0756)) (q (w 0x27b438a80690e36 0x43618ec10a56 0x334063811e80d3 0x13841968a93092e) (w 0x16bc1d483a7007e 0x1c3c6708958807f 0x19f400086c31d5e 0xc5a08fc0690752)))))) (q (q (q (q (q (w 0x3abc08f8f0702fa 0x3abc0be8f06823f 0x35844af4153862e 0x36ac0a9803f065a) (w 0x1a452f811f0cee 0xfe4f68ec10a56 0xfe01f8da31d81 0x1a676083150821)) (q (w 0x46408e83e717e5 0x54e09d815a823f 0xc5e2f685cb0e79 0x1a41c785e9159e) (w 0x2241b54069871e 0x1b040348da4865b 0x60c55f40698002 0x150a1b5c8f50f36))) (q (q (w 0x1c2c46b43e788b6 0x3f419245af91be 0x5f444945ef909e 0x274233ec8db13a2) (w 0x1adc44c46c19672 0x108c240470f913a 0x11041b680448903 0x129c24c436d8056)) (q (w 0x42470e804c8e2b 0x1c6e0ad81611db6 0x1c8e40c87150d5d 0x1722393cd6311ad) (w 0x1cee1fb8a7b027e 0x16865ec85a113a9 0xbac10081fb0561 0x231402a805b055a)))) (q (q (q (w 0xa8417385ef0432 0xbac38d83f685d7 0xd1410c8055118a 0xe3c2f782a10556) (w 0x4fc1fb42a185ce 0x17bc1c782a1069a 0x2e9c44742a185ce 0xb9e36489be8557)) (q (w 0x2f65bf86d90179 0xbae43b83d30e7d 0x37821a2c01b0745 0x24821d1c2d70c2a) (w 0xb5c1bb83a3049e 0x53418a85cd06ea 0xe8e335859e849f 0x21ca2f7c12502b9))) (q (q (w 0xbd236cc8670e0e 0x13ec00942a18542 0x17ec3708cef044a 0x1c6e1568c211856) (w 0x1c6c5f0831f0cbd 0x16a430281b5191e 0x181c4ba89a30c12 0x197e15687ab062a)) (q (w 0x181c18a818b12e9 0x15405688608317 0x234460a817f1952 0x38ac6fd81f3028e) (w 0x316c6dc85bf1976 0x1be40c588890636 0x16a41ea89750cbe 0x182430286070f56))))) (q (q (q (q (w 0x15615683150c06 0xbe017802d1825 0x69a0bfc0271dc5 0x2faa0c5cdad1b6a) (w 0x33bc3718c0b0b12 0xab40028db505ee 0x16240aa855c83e7 0x2b520aac2ad05ee)) (q (w 0x113c0ee8a5b063e 0x37ec28684ff0dc2 0xbc1568c2b1842 0x14bc0a441dd82fe) (w 0xccc5f08a6d0dc2 0x7742e9848b0d4e 0x36b467e82350c2e 0x7cc01781d9000e))) (q (q (w 0x30ac17b81f119de 0xab4178865105a6 0xbc0b481a4805f 0xbdc0f98055062a) (w 0x36b2017c2ad02aa 0xab417b802f04a2 0x1560a18186805f 0x62c07e8615133d)) (q (w 0x1b820a4c02f02d2 0x2f842e58c21044a 0x6d418e84fd1bce 0x36b40b482ad036e) (w 0xccc6f3825282ab 0x183437c41a59802 0x50c6fd41b589fa 0xab430881870aba)))) (q (q (q (w 0x267c07e80f503e6 0x69418981b519fa 0x3d407e814902aa 0x5a46d6818b1ba2) (w 0xc54156802f19de 0x52621386e0805f 0xada0aac31507ed 0x6e45914187859e)) (q (w 0xc7415082ee836b 0x164431d41dd83a2 0x2be438b41f39462 0x89600086bf062a) (w 0x17a40a18c3d0e2d 0x94600086bf13da 0x17a44fd852b0339 0x61a0cec0010d7e))) (q (q (w 0x674282834b01a6 0x27b44fd85e904a2 0x17b45914187844a 0x8944fd86df09c6) (w 0x435f81871302 0x5dc38b418793da 0x61c29588b913a6 0x435f85e913f6)) (q (w 0xc4c18881a4830f 0x36b40b481b7061e 0x1a04178419d830e 0x61c6d684fd033a) (w 0x17b457c419d8372 0x23740c3819d1b5a 0x5a60b4818a833b 0x62e0c38dd105e2))))))) (q (q (q (q (q (q (w 0x26f20d2cdad030d 0x6de07e819d0d72 0x6e460b8c0b0445 0x152112c1870006) (w 0x88c6058dfb062a 0x3d40c380050006 0x300202ac1a501fa 0x3d40c580550bda)) (q (w 0x1560d281b7044a 0x1540ee823519e9 0x6940c381b7044a 0x61c0b4818719de) (w 0x230422a8ea880ab 0x1ae454f8143062a 0x3f60c38cef033a 0x13ec6d682350dc1))) (q (q (w 0x5143988c2b1822 0x304c0f88cef028e 0x3f40c5818700aa 0x19fc2ae8c16834b) (w 0x304c0f8821703ae 0x3f40c5818700aa 0x1b140d28da480ab 0x88c0dc85ed033a)) (q (w 0x33bc6d6805f00aa 0x1b1c4c04055830e 0x122432940fd92b2 0x2a5c1fb418b8ce2) (w 0x60c3638962833b 0x21b20d2c0fd15f2 0x6920dbc85b0d8e 0x15602a8e8d062a)))) (q (q (q (w 0x61a0ebcf1d0649 0x62e5378e1b0316 0x61c1d68cb10649 0x108c0eb41dd94de) (w 0x62c537818703ba 0x22a436388b88317 0x7760bb8e8c83af 0x7740eb852b0315)) (q (w 0x62e7948a6f1c36 0x35f405a811102c5 0x333c73b827d0476 0x61c37086df0ce6) (w 0x7c65378e1b0a56 0x75c0f881a51d19 0x60474641a583ba 0x303a0d2c1a5036e))) (q (q (w 0xe3c36f8e0705a6 0x694784819501fa 0x61c0ee81d70a56 0x62c7948a6f1c36) (w 0x33a427e418b80aa 0x1f8c5b483f71bbe 0x38944df41a58316 0x2cdc3628b7c836f)) (q (w 0x6940db81a503bb 0x17b413c8d3a834b 0xe441a5805f1b76 0x7c60c581a50692) (w 0xc8427e8ddf02f1 0xd242f682330286 0x2a7c1c783910696 0x5e60d2818b03e2))))) (q (q (q (q (w 0xaa0c5c66b0c9d 0xddc53041a585d6 0x30e38380c283e3 0xbea10bc6c51b5d) (w 0x1a142b84225874e 0x8ee37f872c846b 0x139a05dc3a90175 0x67c334425186ea)) (q (w 0x34e06984c284a7 0x16da13cc68309e1 0x1bfc2bc42a186ea 0x463828010859f) (w 0x7d2175c70b0b15 0x1af424e41f58e12 0xbde37e8e1885df 0x30a17dc6851655))) (q (q (w 0x1c1411a40c38d1e 0xc3e1bb8754846b 0x39d2069c0cb01a5 0x1bf413c43138d1a) (w 0xa8638182a084f3 0x18ba18dc6bb18a5 0x1a340fa40fb81f6 0xc9c190800683eb)) (q (w 0xcce1b78980863b 0xdbe0c383d30c01 0x23221bac6111871 0x1b1446a43d59736) (w 0x1b14458442391ba 0x33842f644279172 0x3c740a4837488ab 0x24140d841498916)))) (q (q (q (w 0x34421bacca900b6 0x1fac12644899af2 0xab4537449d8b8a 0x1a5c0b7405580aa) (w 0xb6c0928de889c7 0x1af44b144e78612 0xc5453d44f193b6 0xaae31582aa89f7)) (q (w 0x372a286c62b11ad 0xf6a2b8c14d062a 0x223c4ec830301d6 0x3b943c6457991ae) (w 0x14c0b1458991ca 0x2b920a5c14f0296 0xc0c210458b981e 0x4d42d645a98d0e))) (q (q (w 0x252458085788b5b 0x16de03780b48af3 0xcba2dfc059029d 0x144416745c582ce) (w 0x18060b083f68bd3 0x24f2317c3d511c5 0x370c471463b8d46 0xc545fd465f91b6)) (q (w 0x1a344b3414d829a 0x3cc3b54669927a 0x19fe0388a2a8ce3 0x235a340ca2b0ebd) (w 0x3c5c47146979b0e 0x35607980d48d47 0x1a9e46a86bb11c9 0x3a5a0a5c14b02bd)))))) (q (q (q (q (q (w 0x1b7a35fc1c70c22 0x1a40bc8a9f0c96 0xe3431686168d8b 0xbe417f83330912) (w 0x1a40bc82ad04ea 0xff4213438d94de 0x108c2f581770032 0x1e94410869f0a9a)) (q (w 0xe3416f8765159a 0x193c74986570dc2 0xf742ae8e29161e 0x1bcc37383bd0772) (w 0xab413a828f0dde 0x130c0738c7b036e 0x2a7c36284bf075e 0xe360348a6f02f2))) (q (q (w 0xeb441385870ab9 0x2a7c36284bf071a 0x1afc00c438d80d2 0xab413a86f30c2e) (w 0xf76537806902f2 0x1d9452182fb1d2d 0x185400c86bf05c6 0xa3c37786f31906)) (q (w 0x130c07382ad04ea 0x29bc0bc84bf075e 0xc9c1ca43fd80d2 0x322c3bb8333045e) (w 0x1d945668b451042 0x5e415682750dce 0x1a47038e9314de 0x1b842ec86df0cae)))) (q (q (q (w 0xcca1cac45b153e 0xb7c17c82ff071e 0x184400c8e29072a 0x231407383fd0c26) (w 0x17e42fe84c31caa 0x1b7c3708e930c96 0x1bcc1c683a71c0e 0xaa454f828f0dde)) (q (w 0x1a40bc82ad04ea 0x31da1c6c1b714de 0x3a4a1cac55d0c9a 0x1b7467a864b07fa) (w 0x18440bc83a70862 0xe3400986071caa 0x12fa1feca9f00d2 0xeb42cf83b90c96))) (q (q (w 0x181c0ee83fd0722 0x4c1ca8827036e 0x1a454f8179071a 0xe3c1938c0e871b) (w 0x2b1436f88c50cd6 0xab41548a9f03ba 0xe56537806902f2 0xe3c1c881f71189)) (q (w 0x4c1ca43fd958a 0x109e0db8069072b 0x184430a860707b9 0x28a474943dd884e) (w 0x20841c8836f0b3e 0x1bcc17c82dd159a 0x9d41478a9f0dde 0x29bc0348179055a))))) (q (q (q (q (w 0x9d674b838f1caa 0xe520eec1dd036d 0x1a40ee82750c22 0xf741c684cb036e) (w 0x774303839483bb 0x14220dbc1b700d2 0x2b520eec507146a 0x16e468d427599c2)) (q (w 0x7a21b7c4cd099e 0xfc75841e98816 0xe362708a0a807f 0xe5637786f30e91) (w 0xf764c1845b12e9 0x1952213c40d0f5d 0x141404a80c90356 0x122c63d840d0986))) (q (q (w 0x2a3440240959e3a 0x3ba453941ab9a9a 0x28ac3fb84ad0486 0xfe42ae80950806) (w 0x184092833f051e 0x122c78e85050426 0x29cc3fb8dc68427 0x10340658ee90352)) (q (w 0x4945f28c931852 0x194c2ae828f067e 0x142c36a86570c9e 0x1ba435e848b0426) (w 0x130a0d4cae31566 0x54a08bcc7b022e 0x32c15d415381b2 0x3e418f85848427)))) (q (q (q (w 0xcbe1f9832e881b 0x46a218c5db16b1 0x22a2244c12105a2 0x20544b0812915da) (w 0x138638680b2895b 0x18922c2c315181d 0xb4c36f45878b76 0x16ee5f280128b73)) (q (w 0x17b22fec0051a5d 0x185e1a5834d0552 0x18b624284d90985 0x7c234fce610d5d) (w 0x3dc47a46bf841e 0x199c46646c581e6 0x19fc300466792f6 0x4a4455867f8bce))) (q (q (w 0x131c4bc88cd024a 0x4c3338097004a 0xc62094c02912ee 0x2c0c4c486bb0a22) (w 0x1a3409485e71456 0x25fc015817f127e 0x11e401284c712f2 0xa4305897b19d6)) (q (w 0x1164bb8013008a 0x11471e867f07ed 0x9426380970026 0x116333802912ee) (w 0x116022809114f5 0xfa204bc48b19d5 0xc544bb41298402 0xfa618a85e68403)))))))) (q (q (q (q (q (q (q (w 0x21ba0e7c1cf0c4d 0x15403446679af6 0x4450b8a1c80ab 0x1c4c0158261039e) (w 0x137c1f4467f942a 0x151a2e9c3250ba6 0xf0c5368a5b08fe 0x3d42a280330122)) (q (w 0xc461888e488a8b 0x38408d84ab03d5 0x335c03780af14b6 0x3841dd84e48dfb) (w 0x7442078cb30062 0xfdc18886fd000e 0x13ec04880330a8a 0xc607a85d3062a))) (q (q (w 0xfa20e8c6150031 0xb9c4b140318062 0x223435d889c85cf 0xbe21b802e8777) (w 0xbc207c60d030d 0xabc3068178805f 0x1b1c306882e855f 0xc401782af11e2)) (q (w 0x5d40eb4031881e 0x183407e81759d1a 0xbc18a85070282 0x14ac0ba41d78816) (w 0xbc18a80fd1c36 0xbe306803103ae 0xbe017860d00a9 0x3a02018c30705cd)))) (q (q (q (w 0x15601587070e02 0x75207ec5c502dd 0x2046f6417588f2 0x75e1078ef903e2) (w 0x1d14040830f0375 0x96c12f8719035a 0x2061078dd903ae 0x6b6346817711b5)) (q (w 0x174426d87ab0a25 0x6b44e841bb8916 0x6a43e341d78d1a 0x75c45b41a986ba) (w 0x29cc34683350376 0x10c16b83250c0a 0x181c00941bb8d16 0x1a2c02183250376))) (q (q (w 0x2ab41a9861e8377 0xfcc18582db12fe 0x19bc0cc8c030a22 0x1a7c23c848b0cae) (w 0x180c3d585570a26 0x10c3778e0713d2 0x181c4d383350d16 0x29cc0dd832513a2)) (q (w 0x6ee346860505ae 0x3a432a80cb0bf9 0x64c0f18a5283af 0x64c5688a5283c7) (w 0x27440dd84df1d8a 0x181416b8a73064a 0x35f443541938d1a 0x19f450b81810656))))) (q (q (q (q (w 0xb5c53989d111b6 0x64e0c9868d0c0a 0x6ee1d484d71e31 0xc02157c18113a1) (w 0x3c7428585290352 0x1fdc66a840313d2 0x269c22d86e90996 0x15740c985750d1a)) (q (w 0xcd4539848b03ae 0xb5c192868b0086 0x1f1458383648353 0x1f0c079867c860f) (w 0xe9c5878539084e 0x371c04a8c831aea 0x75c2ae81a9183a 0xc942458a73066a))) (q (q (w 0x2744345804305ae 0xae428940958d1a 0x6b445b41a98916 0x1fdc1ff8f1d0ba2) (w 0xcd404a81a909b6 0x10c16b832514e6 0x25634689d10d16 0x2540dd82b91901)) (q (w 0x10c16b832514e6 0x35f460140958d16 0x19f450b832b199e 0x274446d818110d6) (w 0xcac11b8b728353 0xe442bf838f1806 0x19bc34681a8835b 0xb5c539868b0086)))) (q (q (q (w 0x25fc19587368353 0x22dc0c4818f1d8a 0xb5c53983250d1a 0x35d424781ac831f) (w 0x285c0dd8dff0d56 0x4c4e881a9031e 0x1a2c0218325012a 0x63e34682d714e6)) (q (w 0x3b1434681e313a1 0xb5c1928a7309be 0x1a7a0c7c18f0353 0xcd40d481ad8572) (w 0x1a2c021866b031e 0x285a0ddc2d714e6 0x6b402141d78d1a 0xb5c53983350d16))) (q (q (w 0x19f2021c1a9031e 0x29cc35981d70656 0x6b634682d713a2 0x75e2ed860d0aad) (w 0x27a40c781930aea 0x78e16b868d0376 0x1b4441c8b450921 0x15d437786e903c6)) (q (w 0x1a942c786570326 0x14440218a73035a 0x27a416b80950332 0x74204ac68d0376) (w 0x1bbc37b875904c2 0x75c16b8a730aea 0x15d404a897f06a6 0x6ec4f4818f0326)))))) (q (q (q (q (q (w 0x29cc0d686a50d1a 0x1a344e8804305ae 0x85c48640438352 0xd1a04ac19f0346) (w 0x383c2f6418f88aa 0x67e2958dc88333 0x34b20d1c1350271 0xe1c31341a98926)) (q (w 0x152c0b741ad8d3a 0xc1c18041d786ca 0xae65d2888e83c7 0x202183c20f06e1) (w 0x2f0c14c8291052e 0x10e4221830715ba 0xc1e1fc80008103 0x1c2c44d83d3112d))) (q (q (w 0xa0c764430b8e0e 0xe4436f834785a6 0xe421aec52b071e 0x21e41a3c38f068e) (w 0x103e44782b9110a 0x3022248ced10ab1 0x2dd432980cb0552 0x90a249c3150916)) (q (w 0x84e10982bb091a 0xb5407382f907b5 0x14a424680dd16ea 0x1834412888881bb) (w 0x5d469e44d78996 0x220c14c821301ba 0x142c26b80010a4a 0x223c440889b0d0e)))) (q (q (q (w 0xa3c0ba858281bb 0x135c06e81430696 0x1c3c32c82cf112a 0x1c046a284930002) (w 0x32bc44b888f113a 0xc54440889b0d0e 0xdea06ec5290a16 0x15342a484cd0b36)) (q (w 0x1f1432c83b70d3a 0x1c041f288331042 0x221c43d8ccb02eb 0x32bc44b889d1a8a) (w 0x418a88810d0e 0xae4442835d0e1e 0x2ed46044213911e 0x84c24587dd0ca6))) (q (q (w 0xd7418a889b01ba 0x2214207888f10f2 0x221470782bd0572 0x3b241c840dd8572) (w 0xc5406e8c0f1da2 0x223c15c888510f2 0x376447862b15aa 0x84e380830b1139)) (q (w 0xc2e18a860b1d89 0x132c0738b870bd5 0x20941a284790f4e 0x225418583190882) (w 0x22422d84e307e6 0x21e410983151102 0xb7416287188617 0x8346068e0109ea))))) (q (q (q (q (w 0x156c187825f044e 0x3bc6218893163e 0x221c43d834501ce 0x89e21c87671122) (w 0xa64000860d1aed 0x224c0e382e3051e 0x11e4113816b0c22 0x220421c83190ece)) (q (w 0x221410983151a8a 0x223409a888f0572 0x383c2ac422781ba 0x22221aeced119d2) (w 0x3514447830b044e 0x4d415c8885062a 0x89e43c80dd111a 0x89c185ccaf112d))) (q (q (w 0x22041ae889b0d0e 0xdee15c8885062a 0x21fc15c85731109 0x225c5ee86e4881f) (w 0x227465783470722 0xdec28585110a96 0x1b241f287ff081e 0x223444782131a8a)) (q (w 0x226c343887901ba 0x221418a888106ba 0xd421d437b8572 0x55c124887d0c4a) (w 0x81409d85d9009a 0x2d8c39e86df0a1e 0x2d1c44b8d1f04b2 0xd742c2834710fe)))) (q (q (q (w 0x33a4657838f0722 0x84c7658ad50ae6 0xc544408379111e 0x25443858948806b) (w 0xe442258c0e82af 0x84e0dc8315071e 0x238c439818113b1 0x271c38589be868f)) (q (w 0x3a94385853e86bb 0x2f627980bd07a6 0x1564e9870b00a9 0x2f44b187011de1) (w 0x154107823f0056 0x298c380891c817b 0x347c0fb8cc286f3 0xac58e838f0722))) (q (q (w 0xe441d18b22881f 0x103c17e8b1708be 0x8140158315017a 0x7c450d8312817b) (w 0xe3c16588c4881f 0x10ee015828504fe 0x383c15a444b85fa 0x2de40048dba856b)) (q (w 0xc542cf845f1646 0xe8c15a83a30056 0x8fc0158315162e 0xaa15ac44b0876) (w 0xad615a843b8722 0x25ba0d2c6070349 0xaa225c9630e0e 0xa2413f837904ea))))))) (q (q (q (q (q (q (w 0xde6015843b050a 0xaa249c6550001 0xfe4192416d82da 0x170a1fcc3f3107e) (w 0x71c2a9824d0fd6 0x2266c6ed0dce 0x71c266849d07f2 0x1bb4373855d167a)) (q (w 0x1540d282b5017a 0xac1e983151636 0x1b621fcc60506f2 0xac03f843b0512) (w 0x13f40d0844a893b 0x2cf42a986dd0cae 0x15415a823f0c0a 0x2f412c83151636))) (q (q (w 0x9fc45289330002 0x69424e83f90bb2 0xde401583d302da 0xfc41a4416d8876) (w 0x25ac3858962834b 0x22ec38588b286f3 0x3134093835d152e 0x190c09284790b5e)) (q (w 0x41bc82990686 0x15458b81570746 0x195c18a86e90dce 0x2dc4559816d0b3e) (w 0x1bb412c82490ea2 0xad421d81a5017a 0x21a1c02b047e 0xd0c17e435d8746)))) (q (q (q (w 0x1c2c531434382da 0x5b458b43799cbe 0x9f414183788747 0xfe621d83f18056) (w 0x103c5e5861b0b85 0x7c400087510d82 0x18442ae89d1160a 0x2804433807f1346)) (q (w 0x2f411f86e70e16 0x55c02a8343056a 0xbf422f83f9062a 0x112e0b683a30056) (w 0x195c0d081a512d5 0x17641d7844f1262 0x171c2e1857d07da 0x1d4c2c78bcb17d2))) (q (q (w 0x964123840f0ea2 0x2c1400085530876 0x18442ae80bf13c6 0x112c437807f1356) (w 0x55c17e845f07f2 0xd0c03c83a300aa 0xc5437686e90dce 0xad405e823f0056)) (q (w 0x19cc748405582da 0xd54149833e80ff 0x2fe3018054817b 0xde20abc2851999) (w 0x2240d1416d8646 0xac194816c8343 0x68e0098c1882db 0x249c35981fb06f1))))) (q (q (q (q (w 0x17cc0b687f703f7 0x2fc17e80550bea 0x5b40fd82fc847f 0x5b60b6838e83f7) (w 0x380a15ac02b017e 0x1c546ba838d01c6 0x2403087f70a66 0x19d42af8191084a)) (q (w 0x6e466282330dc2 0x10ec11f81a3056a 0xbf4015860d0c16 0x2b52071c0bf00aa) (w 0x157c27c8d75071a 0xfc426d81fb0466 0x33d433b8ae10a4e 0x10ec11f86dd0dc2))) (q (q (w 0xac071860b0c1a 0xc9402a80bf05fa 0x15405f8b1680ab 0x644008b1680ab) (w 0x2fe01586ed00aa 0x1bb402a8adf0031 0x2fc1e9816d0056 0x6430482fd0056)) (q (w 0x12ca015c6ed00aa 0x2f0c2e088550d9a 0xac1f985710886 0x2fe2fe800080ab) (w 0x1aa2071c3f301f9 0xae444240fd95be 0x6465e48bd682db 0xcfa0e7c02b039d)))) (q (q (q (w 0x31420fdc13506a6 0x1744777423f8116 0x91436742b58816 0xddc231868b0532) (w 0x182c60142458056 0xbf613e8a748573 0x21a1cd6d11c5 0xaa400043798916)) (q (w 0xe3632880008553 0x21d1c64f0001 0x2a0400043f18ca6 0x103e326800087f3) (w 0xe2221dc6470001 0x18e415b43898056 0x112e31c8498856f 0x1a8222fc66b0001))) (q (q (w 0xac34d448b8056 0x1276015869c8933 0x125a242c4850001 0x123c00044978c72) (w 0x13363258000891f 0x188226bc02b0c49 0xac36b44db8056 0x13e601586d289c7)) (q (w 0x1b52180c02b0601 0x18e415d44fd8056 0xab615680008577 0x189a287c66d0001) (w 0x18e457e45398056 0x15165f280008a7f 0xf6a2abc6391745 0x18e402443db8056)))))) (q (q (q (q (q (w 0x15d641380008093 0x10821f2c02b07c9 0x12d400044218056 0x10e60158438896b) (w 0x10fa21ec02b0879 0xac220443f8056 0x110e01584428883 0x11922bfc7cd0001)) (q (w 0x18e440e44658056 0xb0631c82c08b37 0x22d7ccd50001 0x18e468542bf857e) (w 0x171631c8c4a8b87 0x22e3cc6b0001 0x18e437a44098812 0x17d631c88088ba7))) (q (q (w 0x12ba2fec63914d5 0x18e469a44af8056 0x12ce01584b28c37 0x230fcb050001) (w 0x2f84000445388a6 0x18966e380008c43 0x2a1a313cdc50001 0x374400046478c72)) (q (w 0x147631c851c8c97 0x13d2074c0e90001 0x32c400044f58056 0x193e64980008c9b) (w 0x157a28ac02b0a29 0x32ac000455f8c72 0x14d601585348ca3 0x153a1b8c02b06e1)))) (q (q (q (w 0xac2a8454f8056 0x156e015855a8aa3 0x15aa20fc02b083d 0xac2b7456b8056) (w 0x194e31c89e68adf 0x3bfa32ac6391d61 0xac2cc466b8c72 0x19b6015893a8b33)) (q (w 0x262337c6391d5d 0x18e42d140998056 0xa9631c82a48b47 0x21afc63906bd) (w 0x18e402546738dc6 0x4e00980008097 0xc3a2d9c5b30001 0x144c000430f8056))) (q (q (w 0x15062a080008a27 0x233acf1d0001 0x7d4000456d8ada 0xc66015831883eb) (w 0x35a268c63909a1 0x18e42b040d78056 0x104631c84108ac3 0x21a33bc6391645)) (q (w 0x18e417240878056 0x62e0c5800085cb 0x118a34dcb0f0001 0xac31f44638056) (w 0xd1601583448c7f 0x233cc6390cf1 0x18e439141498292 0x5a60b480008d3b))))) (q (q (q (q (w 0x1a2240c6390901 0x18e40c340698c72 0x1a7e31c870e830f 0x20eac02b03a9) (w 0x18e438a417f82fe 0x6d631c81b48d43 0x20eec63903b9 0x16ec000412f825e)) (q (w 0x1a9649480008b77 0x198a30bc6170001 0xac32f46638056 0x16a601585a88cbf) (w 0xfa2bcc02b0af1 0x109c000403f8c72 0x161e0158586884f 0x231cccb70001))) (q (q (w 0x381c0004045808a 0x1b2660e80008d53 0x2316c62d0001 0xac0d44097812e) (w 0x6b601581ac8353 0x2020f1c02b03c5 0x1fc000402b8056 0x2060d1800080ff)) (q (w 0x161a000ce510001 0x27544ed87e906a6 0x85e2a982168347 0x2a366c8011a75) (w 0x259a139c27304da 0x110a367c969095e 0x53c0b046d19786 0x364a36acd070da7)))) (q (q (q (w 0x24f236bc6830b22 0x1b664b489670626 0x198a36ec29907b5 0x21409c46e38532) (w 0x2a6c29e853a8dcf 0x232229dc4650f7a 0x220229ec8a71a7e 0x31c24b817d1456)) (q (w 0x14ac46484a302be 0x50c4ab8c1f152e 0xfc03486b7030e 0x2162063c9490a7a) (w 0x60c0c0893f1a2e 0x44c05744979292 0x32b424b88c88947 0x24fa24bc8c91292))) (q (q (w 0x5f40c1888118d2 0x1bb646489490dd3 0x7b41ad83570ed1 0x37041db81cd0932) (w 0x255426588eb1296 0x137419241ed8096 0x7b44ab804d0deb 0x20840be81831102)) (q (w 0x142c376804b07ca 0x31c2e689490a7a 0x31e24b893d1192 0xe3c0f6cce9177d) (w 0x60449f888110b2 0x23244a480b702fa 0x25240c088c8892f 0x1bb651583248b9b))))))))) (q (q (q (q (q (q (q (q (w 0x1bde1d584b1023d 0x2daa376c6ed0245 0x1bfe06f86fd989e 0x2bc05980710dda) (w 0xe2c5b546ed8a7a 0x7aa381c0a90e03 0x1bfc29e81231062 0x14f43768703015a)) (q (w 0x1bfe0ad853c8ddb 0x24fc37f80a10715 0x9447680c9016e 0x16ea050c6ed0232) (w 0x164080815d018e 0x24033808d00ba 0x48c08c80250142 0x1c02050c6ed0a7a))) (q (q (w 0x14f405080df0dfa 0x28605b893f03da 0x2dc49f81ed0715 0xe3a051c0a10146) (w 0x2dc49f810b8216 0x7b408e46ed8142 0x1bb405b893f018e 0x47437b84e4818f)) (q (w 0x338462741ed83da 0x4c3168a5b0162 0x1ba405180c703da 0x2dc49f89491192) (w 0x28401e853d0ba2 0x2efc08f40a38dda 0x14f4051807100de 0x28e37680b7127e)))) (q (q (q (w 0x37c0888c4f0715 0x2efc1c540c78a7a 0x28c0b1806f014a 0x28405b893f018e) (w 0x173442c40a18a7a 0xa3c1f840a18142 0x2de20186748147 0x12e4dd804b0025)) (q (w 0x35a063c4031b91 0x35e12f85950382 0x85431b828101e1 0x2b8419286510c9a) (w 0x4466d9852b0bf6 0x16ac07884731991 0x19ac29585fb15c2 0x191c2fd86e10222))) (q (q (w 0x181c00940f18222 0xc942fd86470dc2 0x1ec2ad40f181e2 0x2e4161829e8223) (w 0x29ea05cc2dd05c2 0x1a0419241c184ea 0x179c53d804d007a 0xa042db41ed8a5e)) (q (w 0xc84193800c842b 0x56c0648275823e 0x32bc56a807501b2 0x14bc0f683d301e2) (w 0x390c1d640c98012 0x7fa0f6c289053a 0xf4c1d385f90856 0x1ab413a41ff8512))))) (q (q (q (q (w 0xaac06dc1ed01b6 0x245b481ff00ee 0x3241fb83d301e2 0x235c06d862a84eb) (w 0x3c40ff807704ea 0x3241fb8b6907a6 0xcc09140c98012 0xc9c00540db863a)) (q (w 0xa061c582758642 0x12ac25880db0f36 0x7b401e84e081b7 0x18ac06d829d075a) (w 0x7fc14480c911ae 0xfdc1e980f116d2 0x2afc0bb87fc81b7 0x394c0128d38853f))) (q (q (w 0x1dc14f803303da 0x3c406d82ab0502 0x2da41e9828903fe 0x3a03bc0c907ee) (w 0x1a06dcabf0302 0x37c06d831d153a 0x53c657807502b6 0x3344297852b0192)) (q (w 0x1d61e980f100ee 0x1d40f6c275071d 0x1d613883d301e2 0x946a984dd12ed) (w 0x2cc0ac80671582 0xf403b80c91676 0x7fe0c18a7b0bce 0x285a16ec6f50bcd)))) (q (q (q (w 0xb841de8473838e 0x10e401687670202 0x5e431983eb005b 0xb2c39e80e71552) (w 0x125c31482f905a6 0xb743d881230236 0x6466980df1b1e 0x60c0ff827b050e)) (q (w 0x854064852f04de 0x1dc53d85e7007a 0x46c07b8abe83ff 0x16fa255c15900ce) (w 0x12240ad80f71c96 0x19241438a6301be 0x85429584ab1676 0xa740ff85e7007a))) (q (q (w 0x14bc06483ad14f6 0x12ae03a80770a5a 0x1cf408086330889 0x298c3d884891b1a) (w 0xf410a80c9050e 0x9455f444580ee 0x2cc0ac80670236 0xf425584451676)) (q (w 0x29ec14e81ff0bce 0x14b429780c9075a 0xeb437a807500ee 0x14bc29680750bce) (w 0xb741d6407580ee 0x7fe03b852d0a5e 0x352c6a184170135 0x2d4059815900ce)))))) (q (q (q (q (q (w 0xfac314802c82b3 0x1cf455481790c66 0x18bc07382d30596 0x1ec42448d8d092e) (w 0x56413d8d510032 0xf410a84e903fe 0x9bc53d85e7053a 0x1d41d688d70192)) (q (w 0xb603b852d0a5e 0x1e6a03bcce11b01 0x1dc140838b063a 0xb41e9827101e2) (w 0x2dd2016c0c900ea 0x754073832508f2 0x167c17c865707b6 0xa642978391071e))) (q (q (w 0xc5424b801b0d16 0x1d62958423005a 0x234c3fb85a70d35 0x2f5a03bc1bb15e2) (w 0x2b7c2b980c98266 0x2f5c30882fc81e3 0x16120acc8db064e 0x29e435f815906ba)) (q (w 0x641c7839104b2 0x1dc21c8add01e2 0x6c465807500fe 0x14bc1d68315092e) (w 0xb429584230a5a 0x133408b407591ba 0x6940da84dd027e 0x3c42f68213069a)))) (q (q (q (w 0x167c0fb82d317ae 0x1d41928391071e 0x14bc1d68315005a 0x183400940758a5a) (w 0x45e295832500ef 0x231c6ef81c101e1 0x71c665878881e3 0x1a400d84390ece)) (q (w 0x132c412837e82b3 0x236c1de80690092 0x237c1d6850b02b2 0x361446583250036) (w 0xc5c2084159862a 0x45c0788159071e 0xc5424b802d00ea 0x1d6297852b0a5a))) (q (q (w 0xe3c0fb82d10015 0x9141a240f18722 0x4d42b98019022f 0x179c4df866f12c6) (w 0x6320acc68b0a56 0x66439e82d30b96 0xe3c0fb841114c6 0x5f40ac82130722)) (q (w 0x2f7c24b802d01d6 0x56615585e7062a 0x1ffc01a82271105 0x225c21c83e515ba) (w 0x1a4016850b02b2 0x6424b868b0a56 0x179c18a8bdf0ae6 0x235a0acc3250556))))) (q (q (q (q (w 0x14342f3815900ea 0x5dc4df415982b2 0x1a2c08b418d9162 0x6fc12f824a822f) (w 0x6660b58e010e32 0xd641aa820d022e 0x10e42b7846315ba 0x258c0938ddf125a)) (q (w 0x273c4c889d50cde 0x125c34581771206 0x922093cd17062a 0xce41628367045a) (w 0x15546a08640834b 0x69419e8535040e 0x71438e87d30ef6 0x4c40b3812d038e))) (q (q (w 0xa6408b83db05c6 0x10e4395876715ba 0x1b0c345843d16a6 0x1e243ec8640825b) (w 0x6643e982c50592 0x118c103820d0e3a 0x3b40b286630ade 0x1d9c5a9812d01de)) (q (w 0x1a2c21c843d15ba 0x13ca096c2990d86 0x22a445d812d07ea 0x49c45088b5115a) (w 0xc5424b837d0d96 0x33841fb41279a2e 0x49c6678ef702b2 0xfdc18a84970036)))) (q (q (q (w 0x49e5b48159005a 0x11603480450665 0xc1c33980cb0c9d 0x195c05140cb8812) (w 0x4c63088e728147 0x57c16680c5056d 0xdc08c40c58696 0x2b64571843e806f)) (q (w 0x6d622d81e2834b 0x376a088c2630221 0x6ee03c80e7061a 0x70653d808d06d5) (w 0x234c0f1c0f907d1 0x23452d844e83ff 0x179c07a8abe8427 0xc5406682010306))) (q (q (w 0x30207ac1e303fe 0x70453d844f08da 0xc5420581550282 0x19fc4bd40c18006) (w 0x1c942288a710132 0x64303844f0c22 0x19c0ae861500c2 0x10dc12781c114f6)) (q (w 0xc541fb8003005e 0x15c030815c805f 0x12a4253802e80c3 0x325467184950752) (w 0x3340f180f50182 0xbc25e8324805f 0x21ac189886c805f 0x6e415b40c190b2))))))) (q (q (q (q (q (q (w 0x3d61a6834b0446 0x1e6a0f1c15f16d1 0x7ac1c841ff81b6 0x19141a686ea83d7) (w 0x69c47687c30aa6 0x11e401281bb105e 0x6ee7398187019a 0x1f443e18111001d)) (q (w 0x2b52007c79b11da 0x64007820181ee 0x113c30a8a5b001f 0x10f43948b530376) (w 0x93c3088e730882 0x61c01780cd086e 0x120c303860d06f2 0x2d720ddc325097a))) (q (q (w 0x154c0e388e30b1e 0x207c46d8b8f039e 0x214446b88df1482 0x89e0c388c911ba) (w 0x163c2598d2910e5 0x21b406085530dae 0x61c21e8be90222 0x6044ea40c1838e)) (q (w 0x2b2c060422d90de 0x61c21c8767038e 0x97e157886a8183 0x8b412f80c1092d) (w 0x4c41f287ff044e 0x84c30a80190c22 0x10dc12786070376 0x12e4017847901ce)))) (q (q (q (w 0xde40c38483097a 0x3a060c60d064a 0x93c30a8187019a 0x3042058611086e) (w 0xc941bc802f0c1a 0xcec371400f8c0e 0x20bc3e188f10aa6 0xc0c62f4131830e)) (q (w 0x71c32b88930d5e 0xc14171864305f2 0xfac2c786d90532 0x64098801f01ee) (w 0x2d4c5e5861501ea 0x10fc24b876717d2 0x3c52d8439087a 0x11e40738437049e))) (q (q (w 0x61c25e84b9019a 0xffc1d684ff07da 0x102c3088e730906 0xde4017860d0182) (w 0xb3c472400f864a 0x332c1ea40c19ac6 0x157430f88e30cbe 0x237c06083e51042)) (q (w 0x237446488db0d1a 0x742060c437049e 0x3d614782e3038e 0x1d9c46b80e70182) (w 0x232446d868d0872 0x93c306800f036e 0x306192802f086e 0x10dc12780f50719))))) (q (q (q (q (w 0x195c464868d01ce 0x10e43b3855d0182 0xbc46488db0d1a 0x93c306800f036e) (w 0x238a060c325086e 0x1b5c2c782f90d62 0x640e3831305c2 0x237c06086a10c2a)) (q (w 0x237425c80cd01ce 0x10f45f484390ece 0xbc46488db0d1a 0x1834192800f036e) (w 0x18443038437049e 0x113c30384768183 0x5742e4806100a2 0x8241228d2a80a3))) (q (q (w 0x144256818d0272 0x18621b824f092e 0x1c9418c8591178d 0x258c36c896b0dbe) (w 0x125c122896112ce 0x18409281390c0e 0x10f439487bd17d2 0x93c30a80190882)) (q (w 0x6dc23c80e7086e 0x33435085c30182 0x12f402484a50952 0x1844739800f0972) (w 0x186017860d064a 0x154c21e82991ab1 0x3d641787c311e2 0x10e4054876718dd)))) (q (q (q (w 0x179c00c81c702ba 0x151c30a867d0556 0x125c0f180f501ee 0x11e40738437049e) (w 0x129425480c1036e 0x104c01786111ce6 0x12e425e80490756 0x1840a7860d064a)) (q (w 0x179a030c00f019a 0x113c56a82ab03d6 0x1472054c02501ee 0x2b0425986df18d2) (w 0x6cc55f87c30aa6 0x3fc41781af0362 0x10dc12784130152 0x1a8406081b708f2))) (q (q (w 0x129425483ab019a 0x3c25c84bd0092 0x183419286111ce6 0x4fc02840a9805e) (w 0x38c4228859c80a3 0xfb43ff844f0c0e 0xb6c18c8bd31172 0x63428d8d89011a)) (q (w 0x1cec36f805116d2 0x93c22087bd07ca 0x39cc03080a9086e 0x1a8425484a50c22) (w 0xbc06684790092 0x3c0db84bd0972 0x146060860d064a 0x84c03381850a31)))))) (q (q (q (q (q (w 0x1992030ca5b011a 0x21d2054c9f71de2 0x21a4429886d0056 0x258a07ac85b10be) (w 0x2a413189d3052a 0x2a607a818100f6 0x1b8408385630715 0x2a411641318296)) (q (w 0x185400c843915ba 0x296c53d8b690262 0x6dc21b824f08a2 0x181c060860d001e) (w 0x3fc1928051090a 0xbc24b80cd0006 0x71c66582e08153 0x29ec30a801904be))) (q (q (w 0x10dc12784390ece 0x15c0c283ac8263 0x15e04682130802 0x39c05486110262) (w 0x304306800f036e 0xc9425e8051090a 0x125c066800301fe 0x100429940a9805e)) (q (w 0xe3a030c21300c2 0x20d44324131820e 0x3be44b1414f90b6 0x60403d826313a6) (w 0x1ef456e822d029e 0x185400c84410872 0x93c054850b00c2 0x3c0db8479086e)))) (q (q (q (w 0x121430380c10c1a 0x3fc19284bd00a2 0x186066802f0006 0x29ec5b4813f0c2d) (w 0x15e52d80568153 0x18440a7c0430cd1 0x125c02b80a900c2 0xbc066800301fe)) (q (w 0xc940288485097a 0x33410080da80c3 0x2a619280610182 0x3fc14f810502c5) (w 0x10a4212847f003e 0xbc066844f0826 0x184060800f097a 0x12140548a5b0c1a))) (q (q (w 0x23c200fc32500a2 0xd141078125069a 0x20bc3e1868d061e 0x7c03c802506ea) (w 0x39c21b824f0032 0x3c0db84b9019a 0x18430880c10c1a 0x18540178497064a)) (q (w 0x7e35a8944801f 0x19c03282191bb9 0xfe409f861714f6 0x157430a85130926) (w 0x11342248c770c1a 0x3c63d84bf088e 0x20bc0e384ae804b 0x1f92017c8ed0f86))))) (q (q (q (q (w 0x39cc36782470422 0x33a4670800a80a3 0x28f4239849680c3 0xa2c119867700a2) (w 0xec12c80611bba 0x19c69e85210162 0x2a9c223844d01ce 0x39cc21c8add087a)) (q (w 0xebc012802f036e 0x31ec30a8019097e 0x93c0078c770c1a 0x30653d80a9886e) (w 0x236c46481c700a1 0x12bc4364051903e 0x8b424b81c70222 0x10f4553805104be))) (q (q (w 0x146739843915ba 0xadc028813f031d 0x2a40608d3d19c2 0x6dc1d78025005e) (w 0x183425f8c7b0032 0x39c21b824f0c2a 0xd32012c00f18ee 0x137425f402f88aa)) (q (w 0x258a028c2b50772 0x71c17182991d36 0x10f4553825f092e 0x842054c0691ce6) (w 0x236c46488cb038e 0x1a421e8aa70152 0xc5401240a99ce6 0x3fc303800f00a2)))) (q (q (q (w 0x9618a80030202 0x3a2060c06d02b5 0x184430680a90aba 0x100410980c1027e) (w 0x12ec0848a2b09b2 0x185400c8051004a 0x39c21b800f049e 0xc5400180ff0202)) (q (w 0x146009814a804b 0x1b4057842b0295 0x30609f814100b2 0xc043c3827913b1) (w 0x52c285804d0b12 0x2a6c05480190c1e 0xc5453984410f7a 0x2a603485a1029a))) (q (q (w 0x15840f7861303b5 0xc18a838b0c62 0x50426580510152 0x137426f80c1027e) (w 0x28ac036815b1456 0xf1c084810f021a 0xc07f810101ce 0xe4a028c025062a)) (q (w 0xd8475a40a983f2 0x33622580128183 0xc54001810b01fd 0x48c035827481b7) (w 0xc5400180ff01b6 0x3a7c0b0405180a2 0x1cbc125406b80da 0x10e43d38add06c2)))))))) (q (q (q (q (q (q (w 0x4c4028406d8882 0x14618a800301fe 0xd141ed82991195 0x41c0a5801300d2) (w 0xe3c0a680e705f2 0x1440a0813f024a 0xc08080ff004a 0x36e18a8497062a)) (q (w 0xc545f7826b03d9 0x29d406d41018006 0x20dc080814d0032 0x16409f805f004a) (w 0xc5400180ff00a2 0xc07f883700c2 0x12c0a54061862a 0x4fc0a081070656))) (q (q (w 0xc07f802500a2 0x961c78061062a 0x941c78b1d04e9 0x9618a800301fe) (w 0x6c2025c03f0db9 0x14a4066405181ee 0x180c0c340618756 0xca407e8a6281b7)) (q (w 0xe3c1be83230656 0x1b345ca40fd91ae 0x3fe18a894900fe 0xedc7058613143d) (w 0x3fc4ed84530cb2 0x5e421e8579144a 0x6c19082d30596 0xc5458089d51292)))) (q (q (q (w 0x3f617c80fd13b2 0x3f607e8adf14c5 0xe3c07e81f70721 0x338406440fd8c12) (w 0x12dc1e540c995be 0x31dc00783c081ff 0x174409e815e8203 0xe6419688ce820f)) (q (w 0x71c2be87df0f4e 0x1a341cb839d124a 0x262a085c6051326 0x42e304810b0c0e) (w 0x43e1ce839716d9 0x48e46781831321 0x1e94098ca051321 0x48c4b9414d8886))) (q (q (w 0xe641cb81308247 0x149c2d7856c830b 0x176436d80810afe 0x6143d08bcb0b82) (w 0x262c1ce839908be 0x264c346810e831b 0x2fa458489950c16 0xe643d087a31796)) (q (w 0x6c60858997073a 0x1a3458486b90da1 0x18443068993132a 0x265c1bb839d0732) (w 0x4c44c541bb8216 0xe641cb81b10376 0x532098c10b132e 0x26420a6c399072e))))) (q (q (q (q (w 0x15b428584cb036a 0x6dc0a485230a4e 0x43c4c9860b030e 0xddc1cc8397029a) (w 0x265c0c287a317d2 0x6344ca41498216 0x1a1c4c9899b0c16 0x524377868d0d16)) (q (w 0x5260858997086e 0x266c51d84cb0d91 0xb8c0c5865701ce 0x6dc14783790c4e) (w 0x290c3b3844302f2 0x71c08784af0fc2 0x264c2ae89950d1a 0x5244c586110c1a))) (q (q (w 0xe5c098899d064a 0x42c4cb8377073a 0x4c630a810f924a 0x1bea0a4c60f030d) (w 0x15dc1b2861d0c1e 0x110c5f487a51786 0xe741cc8397087a 0x183c087414d821e)) (q (w 0x265c0a68992830b 0x536098898b0216 0x1ae4313845f1339 0x6144ca855d036e) (w 0x2fa4402899b0292 0x5344c88a050f46 0xe741cc83970036 0x42c4cb8993021e)))) (q (q (q (w 0x184c4c681311316 0x184c4c9401b821e 0x6e087801b0d1a 0x6c4a083150245) (w 0x25dc0408afe8037 0x42e34684968103 0x1a7a087c17d13b5 0x48e4ed88e502fa)) (q (w 0x1234098cabd01ee 0x4c20a4c6b700d2 0x43c47241318d6e 0x4c40798122829b) (w 0x340c75141858d6e 0x131c1df83ad0806 0x61c0cb84830996 0x123455e80690d6e))) (q (q (w 0x1adc0348185032e 0x21d401980e4830b 0x23040b88173113a 0x1adc26583ab01cb) (w 0x50c03484cb04ba 0x1a432a88e5028a 0x310434f41718d6e 0x2af40b8817381ee)) (q (w 0x1a40c28143028a 0x1a479d86b70caa 0x2d0a0a2c655030e 0x1adc47286b7062a) (w 0x6161a6865482e3 0x6140a186b71d45 0x131a0c2c0690caa 0x120c1d683bf0262)))))) (q (q (q (q (q (w 0x8840d3806918f6 0x4c60c281870caa 0x2e840988a2b0245 0x48e35b865500d2) (w 0x1a45d08173034d 0x6140c386550442 0x2e840d380e50d6e 0x61c32a822100d2)) (q (w 0x239409183ab030a 0x195403481430d6e 0x1342072c0690a0e 0x31ec1d38149144e) (w 0x8840348ba1034e 0x3940c281870caa 0x3960c386030246 0x2302098cbb103e1))) (q (q (w 0xc040c4850b018e 0x34cc09887571536 0x182c4f481951312 0x3c4c30689b108b6) (w 0x137c4ed869f01b6 0x5c44ab814501ca 0x87c00c821b040a 0x1a45d081a70de6)) (q (w 0x61c32a82210d6e 0x3c4a063c123030a 0x289437780db03e6 0x182c4f440db97d2) (w 0x1adc0a280db01cb 0x1d4c0638f15030e 0x36e0e380e4818f 0x640b88957018e)))) (q (q (q (w 0x61c35b86f3043e 0x255a063c655030a 0x87c00c817101b6 0x6140c386b70de6) (w 0x22447240db8caa 0x36c126860d1362 0x87c00c8205018e 0x61c32a86b70de6)) (q (w 0x6044ed4089830a 0xada063c6b710ea 0x28ac07b80330912 0x362444e81430696) (w 0x5c435b865502fa 0x61c03480890806 0x1adc4ed80c7000a 0x22746aa8b74818f))) (q (q (w 0x2af420d848d021e 0x100c32a8221018e 0x61c0348089030a 0x22635b88e50d6e) (w 0x31e0cf81270a0d 0x17cc2e785750759 0x130c24781a681b7 0xe9c5158d55044a)) (q (w 0x13241dc80be81cb 0x1a942f6410f891e 0x1a4009817b1306 0x183446f88971cae) (w 0x396110806901ca 0x395c06d80130dc1 0x36e30680e500d2 0x2dd2072c4871a19))))) (q (q (q (w 0x17a2091c531094a 0x25e44c489810cb2 0xc92093ca9f130e 0x5162ae81318196) (w 0xd220a4c17713a9 0x17542a2417181b6 0x36e1a780db060e 0x52646f81491175)) (q (w 0x36e0b880db0286 0x4aa0b8c60d1ca9 0xaa40098e5707fa 0x3954034817101b6) (w 0x225c0be89d481b7 0x20ea0b8c0f711be 0x15c461a8ec309be 0xc2409282be82e7))) (q (w 0x1aa476184410f7a 0x16cc06d817313ee 0x5c42648479144e 0x27ac4e383f3078a) (w 0x15c421b80130c16 0x17193aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121515066619011186),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14161666199),(8,36876702119275415650943024),(9,995415378846400626),(12,11677450286),(13,67),(15,1035948324979916919),(16,69521389070625237620080840),(18,869281049879920779),(21,11419342047736844119066773673977670690109711990815),(22,16980517085),(23,106115422699673),(24,119859653853307),(26,911215152148342585668099366936),(27,6789163011584847675527),(28,7969898747490334834823),(31,102265118482547),(33,126451823632439),(34,8043645185889961730112),(36,8043753311868605218931),(37,3772916935119101017284637163446294),(38,139103053611165),(39,102265050898490),(40,7932879158553416450186),(42,2535603293493599347488037953749071),(43,7822351841237635571851),(48,66801084584032741841150098),(52,14630740083),(53,7563930768479567855755),(54,313094008879855488870485034783920273874958),(58,9335047902928090963998),(59,1058467423098429554),(62,8154397743114857177230),(63,1139542662825025650),(64,5132034003316473409095257318899776),(67,6125867125761287662359525789655054),(68,138552894513267),(74,1630431714076123171),(75,986406525491798130),(76,9150666050926625734753),(80,12215066678),(81,115456573587507),(84,106115221495945),(91,8670960626972464095346),(92,28317910126524048593295362654833362307201632616482),(93,1035949424760234190),(94,94905178363248771642662938),(95,8486470661086043594866),(96,100952906644951582447812622),(97,1035928528602734689),(98,8117409665628616474739),(99,9335038900678652280947),(100,106114617384990),(101,8338914727845095194738),(102,66801195282514881545879698),(105,118761685672083),(106,64987511238522682488291475),(107,34155954793714516557635598),(109,8855419058309401895024),(110,120410952892440),(113,7018540703685906116568544099033119),(114,64987621918987124745617555),(116,8338874179505261527154),(120,106114416025739),(122,2810212430217768385310559173095644951522566160),(125,8486470661088258408595),(126,128655813894240),(127,1035947225468428422),(128,127008090284239),(131,986398280094220435),(133,12214788199),(135,8486470658337264525426),(136,36876406926307849530499089),(139,302092128379910232181995421718),(143,8154379716068944035988),(145,9298154428528460398742),(147,343045836670798950707554218393285771657278),(148,128102769434758),(149,16107700336),(150,11327920135987659663918201597774435037508725366812),(151,9335173996571838972018),(152,1017933924792713330),(153,106114617516185),(155,1080947480969617439),(156,10551816850382935736334),(162,8634112174819372351602),(164,16107405424),(165,8117549279416088166546),(166,16912449561),(167,1035930181091385399),(169,842259452249923724),(170,1499292),(171,132504104542361),(172,139103053217907),(180,842273745766760562),(182,12886147096),(183,12765696388745191309338),(184,4868350299068940858630683837202511),(186,1393962652810188409656600762636255324065398818),(188,15704932475),(191,842273745229897842),(195,15704481907),(199,869297544366342297),(200,58337312398983898271449185),(201,132499137585207),(204,27587103532848423718288243475398351234539247034378),(205,80273610948643),(206,1139531116342411418),(207,1139531115805499549),(208,708129208448498569317777137686),(209,41875550224914681954372209350250266672),(210,309521886412783881898003251260),(212,302093036845324521961742188606),(213,36574175493948582075613232),(214,7627097171416302116710106389938241),(215,92918531571846),(217,99515601338502),(219,128657491943547),(224,932350685781024902),(225,13208413748962376736809),(228,264946977058590268120166260767),(229,1135013219238289532),(230,4612231017210392854588),(231,36876591438811523149447216),(233,1040432130579177622),(234,36876591452328369479729202),(235,7018540703685537177176872808136730),(238,8080637785666051260531),(239,1035927981128999046),(244,986402131270672523),(246,106114416058507),(248,11142297321521979711530),(250,1042382087290659613793833115686),(253,777464128104497187087668625439),(254,11585104777371481120794),(255,80274013634694),(257,86441110967258649601458198),(265,7822351843439678726283),(266,8892267487368790024328),(267,109412029908202684592807978),(273,1053937981860438154),(274,118210990121095),(279,1053962169773678616),(282,36876702119275416187813944),(285,309519165923766794971811274812),(286,547222695745580433061920735368),(287,61057211016662830317445259),(289,9150553451042148909206),(296,264946674421302480245042307086),(297,262473513392659557448776220682),(298,37783285817029446360088636),(306,123616834470152191827386402),(308,15503015966),(313,810745251450986635),(314,869296444452053131),(316,4612231017211466842174),(334,132505379938449),(336,4612217502563220070459),(337,16644571256),(338,569518312461471699435135221875),(342,102816619585650),(344,864787895008985224),(345,837769598330101906),(348,1058444880022667366),(349,837769598262722675),(352,8523377665534265466995),(359,309521886412797395996427124798),(365,12765696388745191374922),(370,569518312498392242719450267763),(371,119859250684000),(372,7674638264415126954119),(373,2535603294400219907207766529925182),(374,1139539913576513739),(375,170161290427509616490580595336327041867810),(377,102815948292235),(379,4193041052453353184219531882097124371404881967),(381,13208413754460270542886),(384,1585320401323098192),(388,12765696388194831515674),(389,869278300697919512),(392,6752323568832181616776),(393,108203104088588605979025455),(394,1581239),(396,36876591344228784283303962),(397,309520677302469796687564628027),(398,869296444452053127),(402,214),(407,12322906976431257542670),(415,11585104750433446281242),(416,11585104750433446215706),(417,1116976276981882910),(418,36876591177562608963338254),(419,16644178040),(431,8080637788417044865139),(432,1504246261309030414),(433,9150580474289180573846),(436,4612217478921505357866),(437,105562915291270),(438,1927646201819086895),(439,34712057847899794159139143816845982177566975655970),(440,170160791601811445524850553830746142031903),(441,777502516148493539412450148399),(444,120410953375858),(445,968357492499636248),(448,20771662187728113116807956206895767614),(452,11806208975238779568176),(458,304564685535858085533243981838),(461,15436611686),(463,9187559539076259971189),(464,517514552801962505459857457288),(465,134155586912370),(466,12953395345),(473,1278104),(474,815237854552858764),(475,4612231017210124419128),(477,1135026963066347544),(487,108203214755541698122162214),(493,36876591209101552196665366),(494,8855365002463449587776),(497,8486470663288824971398),(498,227057339383870),(499,309520677302469799435538251824),(503,94905178327219974422519834),(504,134154512908402),(507,1573020),(508,842271545871089778),(509,262473514573395310948597170186),(518,75264229494199290384801945),(519,124808731189362),(524,1049465170840576134),(526,990912328102027403),(527,4237311749177358838688117838567301463753162818),(528,36876702141800561150246968),(531,8670956121169920614514),(536,13577366650333239771216),(540,237502699847742),(541,134705409843314),(542,230905630081086),(543,228706606825534),(544,235303676592190),(549,981901281160478835),(554,12953411737),(556,1080992561818869790),(561,4501523500381562552346),(562,1927607168686317630),(563,767588415002580706571346960434),(565,37783285803524145908678718),(568,8892262983769162653838),(575,923349533773119624),(576,1058460825155879027),(578,118211795902578),(580,972877035583225992),(581,13872496543862660726840),(583,118211661160562),(584,75262753524965619140796440),(587,1490998),(588,13872496543863466164312),(590,13872496543863466164280),(593,65591900248760962237186188),(599,4243233078742872473638),(601,36876591452328370553634878),(602,9335020892325443477618),(610,36876702132791713634910270),(616,623997044287575774020696080499),(618,297135835857880420980431011864),(619,1657386792527724592),(621,1657386792527921232),(625,14020088513050138345532),(627,104577876304875592560033866),(629,1135043461982527668),(631,65289927295974515405848711),(632,138550948356192),(634,4501537011730468978714),(635,12987052816778924785689),(636,14020088513050675347516),(637,1499280),(638,14020088513050675216444),(647,136905641074802),(650,299616249482039193586689884174),(651,118207567044679),(655,7018293144695921616968264259731482),(656,7674777866107433869448),(667,13577366650333038387277),(668,1657386792259289136),(669,164715775270654773023386222767866764279814),(671,1116998268691046464),(672,8634067138824910782578),(673,37783285803524144297918512),(674,986406529451376754),(679,36876591209097153613217830),(680,1945621567195799614),(683,1117027412326383731),(684,810742502202212376),(685,4501469454986541129742),(686,15705358563),(687,1062978718233084019),(688,1044962120431878259),(692,131954281152609),(693,4501537011730468913178),(695,517946946456313882),(696,63),(697,12953444504),(705,7969961829223347151000),(706,136352395329688),(707,279807092827397356973113933872),(709,1116992775226851425),(716,36876702141793964080480312),(717,76171514199764863985320051),(720,131955220938833),(721,981902925864427635),(722,1121528813870317752),(724,36876702132777966987829273),(726,856691383370994500845236084767),(732,139102986379445),(733,8154429267762761384050),(734,15771418720),(735,981886983751221391),(738,9187460451637516640371),(739,1058472920589443186),(744,121510733349021),(745,569508639874179046496250413171),(755,1573016),(757,12322785372643577421855),(759,990878239617548315),(762,9298280537015010918515),(763,8043618165941666365563),(766,121510196109427),(768,120959165218956),(779,106115422699634),(780,12886425658),(781,6899915549564329934963),(784,9298276030114096889970),(785,954879131560116373),(786,986407080079450226),(789,10470228065),(790,968391028141899890),(791,1116998272918429726),(792,1117024664621359281),(794,11806479192865622130736),(796,102816485294194),(797,9150449853955188408377),(798,114852565094406983399596124),(799,227057070923835),(805,842274297670066290),(806,986406529921523826),(807,986406526230118514),(809,136354877857907),(819,1080943082922696719),(822,14020088505352482938909),(824,7932928700348475007112),(825,124255217016946),(826,990912328974811250),(827,842273197957398643),(828,1135043461982658675),(829,8855279414832968810608),(830,15436284006),(831,41210936217147719473073217588970373167),(832,7933018772341022417032),(841,76470351061902905220145289),(842,228711304478838),(843,113256140496911),(844,1139544861982654621),(846,9187460449436949430387),(848,1103501769634365555),(849,136349643374689),(850,139102986346610),(851,138553095839774),(852,139104932823154),(863,91277847448039477437923375),(864,1053968764360220768),(866,7932964726946336424000),(868,986407080079573106),(873,66498963696976594126078090),(874,8117549279416088101002),(875,108203325485551235583762470),(876,7261682063565781206096727329161263),(881,302093037140544473188650049562),(883,86441110967249853172858887),(888,6309349488037636562994),(892,927840490828922958),(904,14351864145614343323654),(908,14315123789751604543522),(911,15089733908562725388294),(912,15089887040847405711394),(914,9187577558973267247304),(915,138553095594014),(916,3514655),(917,3547451),(921,3383583),(924,3547423),(943,7969961800084342595720),(944,128655343706227),(945,8486326530506415587462),(947,3547447),(951,30226244894692669781499910),(964,11437499272096421175334),(967,80273610948709),(968,15052993570294320398402),(970,1837511533753065478),(979,3514703),(987,136352394829920),(990,3514715),(992,968389381894381703),(997,1080977166776803358),(1011,1121523315238314134),(1012,1135039063197065312),(1026,13208413754460270772294),(1029,1139531115805253786),(1039,1080943078694838302),(1041,32644945066126123295170586),(1042,302093037066712479041694851134),(1047,1053922586415644778),(1048,14832836817),(1050,12765561280206010277919),(1051,12953395353),(1060,986403780672577675),(1067,58034896359533268515733601),(1103,12886179937),(1119,810742502201221149),(1122,98968060395688),(1147,2454431560583041301546289728946210),(1154,118761685377159),(1175,118761685925911),(1186,126458199982199),(1242,810742502202245148),(1280,783705507583754289),(1284,1612353544764842019),(1285,1121523865061171353),(1286,13208918160367315337286),(1292,2548015),(1294,1117019159009239136),(1298,3449209),(1299,1040450275608019079),(1301,119311441690777),(1304,13872496542763753201752),(1310,1035927976296177703),(1311,8855473062466563088465),(1312,1080943081916342302),(1322,119311240405195),(1325,116562259992721),(1329,98967590600800),(1338,113259361722383),(1341,1573008),(1343,932354533937168400),(1349,118211527385238),(1353,1121523864993988761),(1354,990878240020242571),(1357,3514721),(1369,3416379),(1375,80273610948704),(1376,864771402066083937),(1378,139102986444973),(1379,13825998926),(1386,1245328),(1388,14020088508102268911676),(1390,3547439),(1391,12953444525),(1392,139103053766856),(1393,3416445),(1394,12886147169),(1395,1116998272918749241),(1396,2434136759790973803798492227059736),(1397,106114952462382),(1400,136347428249630),(1407,1116998272918937664),(1408,136351656632416),(1409,139103993299149),(1411,3383631),(1413,3416411),(1422,16174817453),(1424,1116991675178483832),(1432,121508115734677),(1439,118211795427475),(1445,16913006716),(1447,1116994424628682904),(1450,792727552393306248),(1455,65289669010057027776749704),(1457,102816753819802),(1460,1278096),(1463,1135043453391888414),(1464,3416435),(1466,995413729243398294),(1470,15705047146),(1478,911186135677808726171221499951),(1479,111225640025575111036100625),(1484,5131751722760939329735496642838576),(1486,927847080649941007),(1492,7933045819780329840787),(1493,7969930299079226622057),(1501,16980344949),(1508,58337017233056073467568159),(1509,3416427),(1514,837768498281513018),(1515,98967590600734),(1524,3449191),(1526,968390482010407111),(1530,995413729243439254),(1537,1035926881885814886),(1542,2028404386284037923462673126735878),(1556,120410617782426),(1558,8597155617034575487126),(1563,2028466290842674116885172300431366),(1570,12765709902292852490266),(1585,6789090952341408063623),(1588,16711688345),(1597,118761685926023),(1601,8486475169637500305608),(1605,111225344855148633803726895),(1608,842272097908900008),(1615,124806650757288),(1623,16174817425),(1625,7969817691493336531089),(1628,972895729294188627),(1633,102816418201768),(1637,1581113),(1639,106114214731921),(1648,12953493657),(1649,995415378779332754),(1652,12953428113),(1653,118211594018951),(1654,972895730301067417),(1663,9335174029561080512725),(1667,120956816351372),(1675,106115422691473),(1686,12322906976431257542726),(1702,13577348635934797389872),(1703,111225640025577860217970735),(1705,7969898747490334834833),(1709,1121498024188764299),(1711,1117024664621359272),(1715,981896331680506002),(1716,138550948356126),(1721,972895727415115923),(1722,8597218685024632193230),(1726,106115221528721),(1729,1121502422503882782),(1733,896308694488260742),(1734,7969822201690302128264),(1736,76170370370987218372296849),(1746,14631305306),(1748,1035890043547951183),(1755,8154447287659701821638),(1756,968375087236792473),(1764,990912328102273181),(1783,102816485163155),(1787,117570471193471488694116358),(1792,117570471175457090184601610),(1793,797232252337733780),(1797,113643491687329515422146616),(1799,16711688373),(1805,138554170097787),(1822,119859250946183),(1823,8117490716677812420753),(1824,584374197506495571929278423180),(1827,8080633257327412322444),(1829,842259452384034912),(1830,7674552679528794251400),(1838,136354877857822),(1839,1080962878159519856),(1842,864793391291850816),(1845,98967926169768),(1847,100063545024542),(1849,126456051982451),(1857,128653330301025),(1862,128655343706142),(1863,927843781712404495),(1866,1053921484756230175),(1870,71334740848004539675189385),(1873,16912711804),(1876,138554169581598),(1877,111230473072524620821037086),(1882,113259362132046),(1883,1135026962529476624),(1891,981883686357368922),(1895,869293696008462448),(1916,11142315338119512449038),(1917,8855504605810728960144),(1918,2129900615736198756450881027457048),(1920,129205166882955),(1925,981886983012835344),(1935,15975362285431414972430),(1937,94907281256061970101428255),(1940,128655343706208),(1943,102264782725178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c60b886111355 0x5ce437818111bd 0x156a0bbc9d51a2e 0x6406d89e30cce) (w 0x9ac33d814302e2 0x96472f834d0cee 0xe4441b8ce108aa 0x36e2b8831512a2)) (q (w 0x5c62f587a706d9 0x2dd20bdc21b0ced 0x96405a418581e6 0x123c06a418988a2) (w 0x62e2b8824a81ab 0xe220c6c5710491 0x15c409c41958ae2 0x65e2b882de8273))) (q (q (w 0xb8a0d3c57105c1 0x15c41db41b18ae2 0x6ee2b883da836b 0x10820e8c57107c9) (w 0x15c41c041db8ae2 0x7ae2b8882483c7 0x10f20f7c5710871 0x15c421f41f38ae2)) (q (w 0x8062b8844083f3 0x1e42104c01b0e3d 0x6c38842118036 0x87e2b884648437) (w 0x119a00cc5710031 0x6c47b42278ae2 0x9162b8846a845b 0x12ca123c571095d)))) (q (q (q (w 0x15c45cc42498ae2 0x9362b884c48497 0x14520e6c5710399 0x15c42a1424f8ae2) (w 0x97e00d837084bb 0x3032137c01b1c01 0x6c6fb42718036 0xa2e2b8854e8503)) (q (w 0x154212ac57104a9 0x6c20f42958ae2 0x8d62b88234853f 0xbaa154c571059d) (w 0x15c42cc42ab8ae2 0x462b88010855f 0xbba15ac5710631 0x15c413c42b78036))) (q (q (w 0xafe00d84d484f3 0xdba0eac57103a9 0x15c42d442c98036 0xb3e2b88586859b) (w 0x68216ec5710cfd 0x15c401541a18ae2 0x15c41f3402b8036 0x73e2b881ce85bf)) (q (w 0x5d20d4c5710351 0x68a0bac01b0ae2 0x15c406b41a38ae2 0x1b62b8806c81af) (w 0x80a025c5710095 0x15c437342038ae2 0xb8e2b8853a85c3 0x2e20d2c5710349))))) (q (q (q (q (w 0x15c40cc40b98ae2 0x15c409641998036 0x15c407a401b8036 0x49e2b8812681eb) (w 0x4da096c6130031 0x4ac46f89d502ee 0x76c05181ba826f 0x53e16b814e8147)) (q (w 0x382a012c0090049 0x33467141778d0a 0x76e34586e2819b 0xbda0bdc1b902f5) (w 0x5041fb41b98d0a 0xbae2a2832485af 0xb5e18a82d70816 0x174a177c31f0b49))) (q (q (w 0xc284800f801e 0xbde16b840b0012 0x55430a86110282 0x274413081aa82ab) (w 0x27543f489d90d82 0x3fc268809912f6 0x13ec10983af0772 0x18440018019062a)) (q (w 0x212478084830c0e 0xd7c0a3840b0a0e 0x55630a82d702aa 0xb5c2058147018d) (w 0x184417b40c782aa 0xf8425f41ab818e 0x17f457083b900fa 0xbdc007850085ef)))) (q (q (q (w 0x102c00480030c22 0x164063815505ae 0x3e30a83250356 0x1664ac856f127d) (w 0x31e43780f510a1 0x214446d8b8f11c5 0x290475540f591be 0x60446f88dd103e)) (q (w 0x235c08889d082ab 0x31c3ff815513aa 0x14ac0178e1b03a2 0x6424b8ad516d2) (w 0x141c53d860d0c2a 0x3c308801f0c0e 0x258a00fc40b0a12 0x1fa44ed88b30cda))) (q (q (w 0x5562058508818f 0x3fc268863d06e5 0x84c75181491d06 0x174457080c70c22) (w 0x102c001850b094a 0x7bc39581550032 0x125c34581d11066 0x185400f8607001e)) (q (w 0x102c283860d030e 0xfdc0f683b2818f 0x31c1a681e90432 0x84c1dc81dc818f) (w 0x102c00480c70752 0x7e20582eb003e 0x31e73980cb1289 0x8242c98795048d)))))) (q (q (q (q (q (w 0x259c47786d9038e 0x5563b081db12d6 0x232c74681db0261 0x4c62ae88c911ba) (w 0x7c0a3860d0289 0xa6c0d84145801e 0x25a404181c702aa 0x1d9c08b834512ce)) (q (w 0x1d840f98be903de 0x96c05e81988107 0x24344ee89691172 0x3bc0b58155010e) (w 0x1cac5f4808301da 0x1d840f781f315ba 0x4c424b8149028a 0x18342ae8607018e))) (q (q (w 0x640078047086e 0x51c0a081250c2a 0x1412007c611003e 0x165c1e7401f86f2) (w 0xcc23f40838d0a 0x60c0e58988817b 0x60443a817d113a 0x742063c8e513b6)) (q (w 0xbea076c0690d12 0xbc2077c2350a2e 0x4c6156864b02d2 0x138a0a2c3b504e5) (w 0x21320a3c35b03fa 0x2a6c180845d195e 0x1a1c0f588970402 0xeec0b684971136)))) (q (q (q (w 0x52644e888d0a22 0x6420aac39102d9 0x2b5458e8ce102ae 0x5a6047885682af) (w 0x4720b5c06f02c5 0x19c560416d863e 0x227c57280b105d2 0x29ec14e8a7b02d2)) (q (w 0x64607381b082d3 0xad20d5c3d7057d 0x4d44ac41cb824a 0x144413c41db92f2) (w 0x9b41358a7a83bb 0x7a45e480c883d3 0x326099839104ee 0x4ce07b80330911))) (q (q (w 0xb320b4c27b02d1 0x50c06241ed9776 0x5640f68069007e 0xc0c31581b5029a) (w 0x1612062c315092e 0x31431580750d4a 0x5360be86a30686 0x35a435381430c2d)) (q (w 0x19f42e3854082b3 0x39c113824306c6 0xfc4051828f0b06 0x7bc3b3849706f2) (w 0x13dc65787ca8147 0x1f1432b80a30e4e 0x5340ac81d1059a 0xc0c3158ad50ae6))))) (q (q (q (q (w 0x2bc43518343018a 0x28e18a849702fa 0x193a062c60d036d 0x18340c38e8d0286) (w 0x236c46f8235018a 0x237a062c6110c0e 0x3120a6c2350c0e 0x1a8c181817d0686)) (q (w 0xc5424b80a30766 0x643078178818b 0x69c0cb81c7051e 0x1644245882d0ece) (w 0x5e6308867c82b3 0xc0c30388df02b2 0x5660738315092e 0x3140ac814d02f1))) (q (q (w 0xc0c0be834315e2 0xc5424b80a30d46 0x2b546748d828147 0x1a2c02540c5871e) (w 0x314051414d866a 0x8340cc40a382fa 0x15bc2318add06ae 0xdf400d811703de)) (q (w 0x31618a84970d16 0x6c062835b0add 0x31618a849706fa 0x28c56a8e0f0921) (w 0x35f20accad519d2 0xad20bcc315169e 0x1dbc0b38a31093e 0x152c22d8461002a)))) (q (q (q (w 0x15ec2ad80830a9a 0x20840e385910022 0x1a1c0f98be903a2 0x162c00986a4802b) (w 0xc541dd822f0c1a 0x20e0ac80a301ba 0x162c03f80770b71 0x28c06e8315195e)) (q (w 0x1de1c7815915aa 0x5f616982cb07e1 0x28c56a837b1105 0x5dc12d80b8832f) (w 0x184444981c7002a 0x223443d889103c2 0x2e617c868701ba 0x2d8c0ccc4790395))) (q (q (w 0x4dc05c833102fa 0x1d9c0cb8335195e 0x640e881ef1042 0x226c343887915aa) (w 0xe3c18a849702b2 0x1dc44e85110106 0x15cc05180dd111a 0x5f40cc815e8173)) (q (w 0x4946c8413785a2 0x11e42428623056a 0x320c27583f082fb 0x4dc305817d0b06) (w 0x1e9c3de80e3112a 0x52410084cb0a9a 0x21e405c88890026 0xc5424b889b0d0e))))))) (q (q (q (q (q (q (w 0xe3c56a862b02b2 0x1dc44e85110106 0x1de05180dd111a 0x5640bc83a50ab1) (w 0x552041cad50146 0x2244062801904ee 0x18ac0a88ad510f6 0x223409a807700d2)) (q (w 0xc2c051887901ba 0x227205cc0a315aa 0x5d43ff8add006a 0x32bc44b81d103de) (w 0xe3c17c80b91e5e 0x1dc0348083057a 0x21e40ac889b0d0e 0x21ec18a849715aa))) (q (q (w 0x3f201ac0a301ba 0x32a03bc0350c1e 0xb9c295867505da 0x69c3b381ef09e2) (w 0xcd40a6860b147a 0x3c40ad4083862a 0x37bc55f40a380ce 0xa0c5318e4b0146)) (q (w 0xb042da40b984fa 0x28f41e285611abe 0xa543b381a7037a 0xe3a06ec9d9137e) (w 0xc5406e81430c36 0xc0c3db88d701d6 0x376002888f13b2 0x28f40f88a19034d)))) (q (q (q (w 0x814111860b13a2 0x2e400180dd0c72 0x383c3db89d90606 0x235c0758259062a) (w 0x223c00c828914c6 0x7ba05cc27d0506 0x69c04187671e52 0x258c00c8315147a)) (q (w 0xac4ed40838f6e 0x240c4e98f2900fe 0x182c4b189d5139e 0x53470787b70106) (w 0x3ac05c89631996 0xa0c13e88d714c6 0xc5424b83910512 0x1dc00c8035111e))) (q (q (w 0xd1201acad50766 0x1de34581171d1e 0x1fe07b8025035d 0x235c4b18835137d) (w 0x9bc1a240838602 0x37666780348173 0x38e06c816b0019 0x3242075c4dd1aa5)) (q (w 0x318a078c27d1cd6 0x4fc051411781ee 0xc8406f81170366 0xe4413e80dd01e2) (w 0xa9c0c740a3806a 0xd4051813b001a 0x28e1c8827d01ba 0x1844306855d0ce5))))) (q (q (q (q (w 0x33c16a86790026 0x41c683815b0a5e 0xf405284df1456 0x37c0798671023a) (w 0x157407f80e8814b 0x4c30880570c1a 0x19e416a40cf89b2 0x50402680cf0576)) (q (w 0x56c0b184df09ba 0x6cc0128067023a 0xc8406f8117014a 0x156c15c40a5862a) (w 0xac062882f02ce 0x32c345803f0036 0x54418a849706fa 0x1e3c64f8bd504b2))) (q (q (w 0x1c006800b0336 0x327c63486208057 0x92c37c40cb918a 0xad460185490c22) (w 0x2c8423c8687002a 0x314065812f01d2 0xac76385f7026a 0x34531878f0336)) (q (w 0x2f5c64f800b000e 0x28c0528bd51d9e 0xc5424b803502a2 0x6413e825901ba) (w 0x2f5a00ac39104ee 0x752015c9b5117e 0x39c0d340a38532 0xaa052c1c701de)))) (q (q (q (w 0x5401a8ccf19d2 0xae3048018802b 0x5601a8ce10029 0x71438c82810171) (w 0x62c1068207037e 0x2e60f78add031a 0x1a065cce10069 0xde07b831d006e)) (q (w 0xd4079802503fd 0xe42067c01516d2 0x46206ec037046e 0x2ea2074c3270152) (w 0x3403986811b16 0x33c0ff80d101d2 0x57c0b1805301ba 0x32c00a8b69006a))) (q (q (w 0x1ce19380a880a7 0x2da40a0813d03fd 0x137407b80388153 0x7fc70182748073) (w 0xf7c260848d0722 0x33c054811f0236 0x174429484dd0072 0x14c00a8b69006a)) (q (w 0x13741ef84c68153 0x374039804081bb 0x1060678015006a 0x1ce13f815714c5) (w 0x3144e886110025 0x7a44b182350032 0x298c72582e713aa 0x54448189cf11ae)))))) (q (q (q (q (q (w 0xd1c26582f90152 0x10cc0ad81250656 0x2da4029811b1456 0x464193839100e6) (w 0x32c01a80cf0082 0x28fc18040c5802a 0x6dc0e882350f8a 0x37628586110c1a)) (q (w 0x1a40da81eb1361 0x3140b980dd0026 0x134343839100e6 0xcac26584dd068e) (w 0x46408d82f9064e 0xc5424b80cf0082 0x32c00a8b69006a 0x10605480530a16))) (q (q (w 0x5ec12e8e9508b1 0x142c00985a104f2 0x270a034c4970d0e 0x6dc17c8235056a) (w 0x1f400e860d0232 0x131c26581250a16 0x11e441880f70786 0xf0c26386110992)) (q (w 0x5ec3f4401d81ee 0x74009806904f2 0x31a406d83470d0e 0x8dc13f815b1c7a) (w 0x142c18a849704b2 0x31c06580370152 0x2da40298039009a 0xe4401a8041002a)))) (q (q (q (w 0xde1428072803b 0xe6003800b03fd 0x5406580370721 0x21d40c088e4806f) (w 0x1fc616404193b6 0x14e26f8a0b0656 0x48426380230251 0x8c01280508047)) (q (w 0xcac50580530072 0x7406c80cb09be 0x8e00a8b69006a 0x9601a80f7019d) (w 0x21ac028c18101e9 0x1a62e880b680a7 0x1ce0448ea90d4e 0x60475b806910d9))) (q (q (w 0x1b2c04486b900e6 0x168453a80c080d3 0x4040288a7e80e7 0x1d9c5f480a500e6) (w 0x7bc0f987ff0f4e 0xeb403481d10402 0x5cc1a3868716d2 0x6e40294051875e)) (q (w 0x2c1c5128be90ffe 0x29d475a83610f46 0xf341dc83bd0b42 0x125c26383af00a2) (w 0x8c1a380e1062a 0x5cc08a82f9004a 0xe456f8019006e 0x7406c838f064e))))) (q (q (q (q (w 0x545b480cb006a 0x28f41ca806c80a3 0x182c30689d1143a 0x280403d825d13a6) (w 0xd1c3438adf0032 0x235c18a84970046 0x131c1d789d510ce 0x364193803900a2)) (q (w 0x545b480370196 0xd400e838f022a 0x185400c4039804a 0x3c4df86bb0ab6) (w 0x4041e189d103fe 0x125c2d0809d013e 0x1442638867062a 0x545b4803701b2))) (q (q (w 0xd400e838f022a 0x7ba01cc039004a 0x274c79489631e3e 0xbc5988ac480a3) (w 0x142017c8371986 0x3f400c8a0100f6 0xde4264405390ce 0x6c1ca82e7075e)) (q (w 0x1ec1318111038e 0x240c012815106fa 0x27444b18867139e 0x235c029860b143a) (w 0x7401c8041005e 0x1a1c01a8b690196 0x5418a8497068e 0x2bac011803713aa)))) (q (q (q (w 0x4d415a40538196 0x2b1478588650a16 0x214c42d801b0d92 0x5441be818110d2) (w 0x125c01183470d0e 0x640b9802f062a 0xe442618479051a 0xdc19380530192)) (q (w 0xe3c08a80250196 0x5401c804116d2 0x1b8200ec035003a 0xc9c77d801d00ea) (w 0x32401b838f0722 0xe40208b6900a6 0x14200ac035002a 0x125c580855b0b7a))) (q (q (w 0x2cc21780ac803b 0x29ec05e8a2a8047 0x189400a86750bce 0x13742f34025812e) (w 0xfdc31280250ba2 0x8942e84025802a 0xbe00a85e707ee 0x176426b8d4d1b51)) (q (w 0x33ac2b084ff086a 0x1a01ac029004e 0x180c14380870622 0x3dc2b080350256) (w 0x7443ff8029004e 0x33ac27f84350472 0x24456381ef15ba 0xfc26f82a30d06)))))))) (q (q (q (q (q (q (q (w 0x23c00c8143004a 0xbc057807904b2 0xfdc5158071016a 0x5453d85e70066) (w 0x943198630804b 0xbc67584ff086a 0x1c405780b509be 0x179c01983f71456)) (q (w 0x1c40b0801514f6 0x29ec1fb802f1456 0x2d7a012c0150bce 0x1bc1d68007077e) (w 0x2414057402f80e2 0x46c09080e1005e 0x3dc01980250266 0x542f383f714f6))) (q (q (w 0x542778a7a804b 0x179a01ac0150bce 0x3840174037802a 0xcc09981210236) (w 0xd401b80f714f6 0xbe00a83f7002a 0xa1c00380df02c5 0x1c401980b5042a)) (q (w 0xbc53d83f71456 0x5fc3694007802a 0x1c405780050006 0x1d4a01aca7b07ee) (w 0x71c022818b03ea 0xe603c85910ab6 0x10d411c86df0bfd 0x182c2c684150876)))) (q (q (q (w 0xd424b80390736 0x18400386310256 0x140018ceb0b46 0x9c26f82a3004a) (w 0x6405a82590052 0xcc0578091011e 0x29ec1fb8a2b00e2 0x542f3802f002a)) (q (w 0x9600a8a7a800f 0x5401280330bcd 0xa8c18f8496804f 0x1ae412e80110d1a) (w 0xd2436a40298bce 0x12042eb8625081e 0x1b84063802916fa 0x289c1cd84510006))) (q (q (w 0x10b4217847f18f6 0x4840fb8e6b04b2 0x8941d680230266 0x38414e812b120a) (w 0x179c01380f70236 0x5453d800707ee 0x89463d83ad00c2 0x46c0708a5b000a)) (q (w 0xfdc2f3802701ee 0x8e003801514f6 0x9e00a87c10bcd 0x73c014c38712f5) (w 0x164434282ab046a 0xce3058b7c805f 0xfcc10087bd09cd 0x182c24b8b7d0d0e))))) (q (q (q (q (w 0x132423c844b0262 0x1aec017839b078a 0x1b846e480c71b4a 0x132c07b8451000a) (w 0x10b452a84df0546 0x296c563829d0256 0x58c08a8a7b09b2 0x1c515842f1062)) (q (w 0x542f3802307ee 0x125c051863a800b 0x158401381d908f2 0x12641cd858f078a) (w 0x20840da8659005e 0xfc37281d1018e 0x1b5433a85570d06 0x4ac0b180df000a))) (q (q (w 0x2954217842d158e 0x28ac151829d14b6 0x132c41884df09b2 0x179c1fb8a7b0046) (w 0x54001800708a2 0x123409e85028007 0x1420e836a800b 0x1600a83f70006)) (q (w 0xb1c1c380b90031 0x81427e804b047e 0xda4419816702ca 0xd4c14c863f09ea) (w 0x240c4e788d712f6 0x5453d861907ee 0x8e019839a800f 0x1e412c855b1df2)))) (q (q (q (w 0x5a405780b50032 0xc1b58067053a 0x29ec2f3803d07ee 0xebc5d54027802a) (w 0x1e412c83610a72 0x8a01ac0af016a 0xe600a855b05be 0x97c26382410321)) (q (w 0x98446688f312fa 0x2e7437880648083 0x19c020803900f2 0x545638a7b07ee) (w 0x2d5201cc1ef0ece 0xe400c823f028a 0x15a422d803507b2 0x1ffc3d38add004e))) (q (q (w 0x1c31f820103de 0xdac03386190532 0x179c01e83f70006 0x1e00a8ac714f6) (w 0x157c04c80510031 0x85403c808b04b2 0x2bc05a82330472 0x2a2c00583bd063e)) (q (w 0xc4465984c70242 0x142c003849701f2 0x19c2948a2b0a4a 0x29ec2f385d1007a) (w 0x504002800f0b76 0x541fb800306d6 0x125c07c87e6800f 0x1a2434582a30736)))))) (q (q (q (q (q (w 0x5042dd80070d06 0xc1b585d1001e 0x1400a83f70bce 0x17445158d52800f) (w 0x1c007c0f301b2 0xfdc2f380050a52 0x31a002c01514f6 0xfdc246813d033a)) (q (w 0x202c5a54007802a 0x14003836b0282 0x1600a83f70006 0x2bc1ec8db71529) (w 0x391c51583ad007a 0x179c033805d080a 0x9e00a8a7b07ee 0x3640af8529001d))) (q (q (w 0x179c001802706d6 0x3e00a8a7b07ee 0x3c0a0813d06d5 0xc00a83f7000a) (w 0xd840c4818a800b 0x8040f787a715ba 0x15bc1c1814c801f 0x16b439382da804f)) (q (w 0x34b41f987a11616 0x11443658033006b 0x2b1c0028da50c32 0xf6400183c9075e) (w 0x1a4a01cc479002a 0x139a020c75f01a2 0x34b41f987a11616 0xdac033860b16fa)))) (q (q (q (w 0x12dc01c8b4b0082 0x29ec1fb845108f2 0xebc56380051b4a 0x179c1ec80030792) (w 0xfbc00c4039802a 0x4546dc8613051e 0x14300814b024a 0x28ac217861907ee)) (q (w 0x13e2020c0150bce 0x4ac2ed84310d22 0x1161518b4b06a6 0x74c02086a501c5) (w 0x1cac57187ff008a 0x1ea43d08b070d06 0xfdc2288d2d0352 0x2b1c0028da50c32))) (q (q (w 0x136414e8bf5075e 0x130c26f82a314f6 0xf6400183c90072 0xcc00a85e701f2) (w 0xf6400183c9002a 0x1060d480328073 0x114426f82a30d0e 0xf241d78ac70bce)) (q (w 0x11600a83d90006 0xf64001860b0791 0xb3c133827080a3 0x275416c820b05c2) (w 0xd044e788d70fd2 0xfcc1a98c45067e 0x2b6446f40538326 0x11c029813509da))))) (q (q (q (q (w 0x130c07380f306d6 0x1ce43958b0b15c6 0x1ea43d0819308f2 0x2df469681a9006a) (w 0x2d2c1a9804500a2 0x369430c85e708a2 0xebc00a8ac7000a 0xd601c84970006)) (q (w 0x1a1c34586a90545 0x1340208045802a 0x2b1c22883af092e 0xf6400183c91b4a) (w 0xe4002801507ee 0x208c0964035806a 0x176c11d8727026a 0x36943058b7d07e6))) (q (q (w 0xe6c00a8b4b08f2 0x2d2c1a9812b005e 0x179c26f82a30996 0x114426486e1002a) (w 0x136453d829d1062 0x542f38a2b085a 0x3cc084814a805f 0x18641fb8005005e)) (q (w 0x179c4188035158e 0x121425f402f802a 0x12942f780268073 0xe426384bf01ce) (w 0x125c14e802781c2 0xfdc03385e719da 0x9c201cc01514f6 0x15940f38351038a)))) (q (q (q (w 0x9cc0e781950032 0xb72020c04704b2 0xcbc00c8b7d0c16 0x10405680790116) (w 0x4ac0a580df020a 0x19c6d286190bce 0x7443bf8a7b07ee 0x69c0dd82010f4e)) (q (w 0x125c07382a305fe 0x2b1c22881ef0ece 0x2ac6ad8d8c8083 0xcc0ef405184e6) (w 0x17c184825707e6 0xec082815d024a 0x179c0458051015a 0x29ec1fb8067158e))) (q (q (w 0x179425081aa8067 0x95413081cf0106 0x235c46f87271916 0xcc00c81a111b2) (w 0x1a3c3548b4b06a6 0x1ffc39487bd0082 0x11440e882010f8a 0x33b40818ac71b4a)) (q (w 0xc1b580390bce 0x11e426380e70c32 0xbc25f80cd0092 0x1060028035002a) (w 0x237c393823b04d1 0x18d416c81fa80a7 0x1ccc1308ab30efe 0x1c6202fc1a10e6a))))))) (q (q (q (q (q (q (w 0x68c10d820b04ce 0xb64148829716fa 0xb840fd83410c16 0xcc3df87390e56) (w 0x273c4ea805f0032 0x14c0c181351206 0x1141518b4b06a6 0x3340208687029e)) (q (w 0x2b1c0028da508a2 0x11c2f38ced092e 0x1864001836b0072 0x12fc23c84c701ce) (w 0x9c01a8015005e 0xfdc001836b00ce 0x33b424b861914f6 0x542f38035005e))) (q (q (w 0x9c07984c6804f 0x542f38035005e 0x10ac6b9815c804f 0x1d7c6a980a7075a) (w 0x58a017c0d901e6 0x364515842f1062 0xbc00a83f70bce 0x5453d83f70bce)) (q (w 0x441288022805f 0x9641398019173a 0x37c08985bf0562 0x18642f3814b0c02) (w 0xfdc0338ac71b4a 0x260c002845114f6 0xbc1b58027053a 0xa8c4188a7b0006)))) (q (q (q (w 0x4600a85e709be 0x1d9c12981e50361 0x8a40f781a9058a 0x1dc231868b0096) (w 0x3e424b80590532 0x25f422584c301ce 0x54466800503b6 0x147c65c80808047)) (q (w 0x1e842888b0b1696 0x2df40d48d2d0392 0xeb421680230c16 0x11441d783d90792) (w 0x369430c83f70bce 0x140ed897b158e 0xdac0238027119a 0x4400a8003005e))) (q (q (w 0xce082814a8047 0x6403c8051015a 0x1efc39c81a10272 0x1145a58511106a) (w 0x2b1c6d2861915fe 0x9c46681db12f6 0xc017836b00ce 0x33b424b8a7b07ee)) (q (w 0x1400980150bce 0x12fc23c84c701ce 0x62017c0230022 0x1ef45ce851f0c1e) (w 0x76c0178201068a 0x125c01388cd000a 0x39c00a85e719da 0x4425f8479098e))))) (q (q (q (q (w 0x4401180490046 0x840a54011800a 0x5400283f70012 0xdac2438ba88047) (w 0xea400183c90046 0x179c07084d90756 0x30da011c01507ee 0x39c23e84cf05c2)) (q (w 0x20d40b783010546 0x142c016859b0246 0x2a6c39480151b4a 0xd6002814a805f) (w 0xa8a01cc01507ee 0xb42cd802f043e 0x25ec6d286190072 0x140ed897d11e6))) (q (q (w 0x125a016c015119a 0x7e4345853f05de 0x8c59f802d1616 0x136424d83ab158e) (w 0x541fb85e701c2 0x4c59f814a8047 0xeac07084750046 0xfdc01380110752)) (q (w 0x114400280150bce 0x91429b83fa8023 0x2ba2011c591099e 0x6ec0d882bd03ca) (w 0x143c1f8828f0566 0xc040a380230546 0x2b8c3ff8767188a 0x7bc3de8a9b1566)))) (q (q (q (w 0x10c100869503a2 0x3e42888047092e 0x2cfc5a580e70d8a 0x114425a84850c5a) (w 0x369430c83f7086e 0xe6c52d849b0206 0x76c4be88f312f6 0x4044c188cd000a)) (q (w 0x11bc2f384691456 0x8e00a801114f6 0x33fc59f84d10295 0x141fb85e701c2) (w 0x18340934027802a 0xb61cd868912f6 0x52c0b180a70d01 0x8c013802d009a))) (q (q (w 0x11b423780051306 0x4041fb8a5b01c2 0x179c53d84691456 0x2d2a011c0150022) (w 0xadc2ec86570d32 0x152426784db02ee 0x74415787ff1042 0x26472e862f0b22)) (q (w 0x230c46c83f70546 0x9e1cd85690306 0xb61a9839f04a9 0x1a2405080f90c59) (w 0xb45a5402f8d1a 0x3694001802719fe 0x179c080839b005e 0x143c1f84027802a)))))) (q (q (q (q (q (w 0x3e40b6402d890a 0xa3c016856f0142 0x33fc5a5835303f6 0x2acc09a83f701c2) (w 0x4041cd802f0d2a 0xbea016c0150bce 0x1ecc0de84d307a2 0xb0c102826504ae)) (q (w 0xe1c27a856b055e 0x6b40498259070a 0xb7450e80190a72 0x20845f4802d0546) (w 0x4d40e881f30ffe 0x240c4e788d713aa 0xe6c011802f004e 0x296c515849b0202))) (q (q (w 0x40c234846f08da 0x179c53d86191b4a 0x442288005002a 0xbe46dc8ae68023) (w 0x9e06987628047 0x4ac01380a5092d 0x36408e82f90c0e 0xfdc00181c101e6)) (q (w 0x7cc5f481ef0ece 0x541cd82a30d0a 0x123c261402d8032 0xbe40e38789005f) (w 0x364013811d092e 0x9e00c800301e6 0x30c3b18f2311ad 0x96435f80a101f2)))) (q (q (q (w 0x19c30680b116fa 0x64016802706d6 0x2acc56e87670c2a 0x94001869503de) (w 0x369430c83f70022 0xe6c1518685000a 0x3e417a4027802a 0xc4c36b80a1037a)) (q (w 0x28c417c86570746 0x20845f48591046a 0x2df42ae80190256 0x185430381d103e6) (w 0x541cd86850c1a 0x5401382a30996 0x1ef441a8b6e805b 0x804124850b009a))) (q (q (w 0x123c068855302ba 0x18341b58b7d01b2 0xb423c80ff00ae 0xa8c1d6868500e2) (w 0xfdc30c8da50736 0x5401384d909ba 0x179c01280050006 0x78c4bd4025802a)) (q (w 0xb22013c65903ba 0x25ec5ce854d01ae 0xe607d85d2805b 0xb417f849701f2) (w 0xe6c001860f0032 0x28240138659002a 0xdc126859102ee 0x3b441988211b4a))))) (q (q (q (q (w 0xe6c0f98be9000a 0xa8c32c8653004a 0xd4c4bd4027802a 0xb632c81dd09f2) (w 0x2d2c01386030255 0x8c24e4027802a 0xa4c19b822d04aa 0x154320847b051e)) (q (w 0x154c2f085e3042e 0x2dc45e58b7d012a 0x5415186590d2a 0xa8c419802d004e) (w 0xe6c07688211696 0x146d28025158e 0xdc32980150c32 0x196c39082108047))) (q (q (w 0xa640e186410cba 0xebc1d88ced092e 0x154c2ee85df100a 0x7cc5f485911412) (w 0x154c1f985c10ace 0x2e346a7897a804f 0xe400e402d8b22 0x1a5c0d0826101ce)) (q (w 0x186400188d712f6 0x80439480051b4a 0x194c0128015158e 0x6c466401d8032) (w 0x30c22d849705ba 0x640168567003a 0x54430c80030c1e 0x1407687ff07ee)))) (q (q (q (w 0x164450480230d96 0x194c0f98be90546 0x541cd8025158e 0xa8c6d2802716fa) (w 0xe6c34a8b711796 0x5430c8653158e 0x4ac0028025006e 0x83c015401b802a)) (q (w 0x36943018b7d042e 0x2b1c1cd86951796 0x1764720401d8ca6 0x2df42a983f30b82) (w 0x29ec0388ac71b4a 0x28ac0268b0307ee 0x8c00e801b09ba 0x18641cd86951796))) (q (q (w 0x1400a865307ee 0x6e01b80250022 0x353200ec0f3017d 0x4ac15582350052) (w 0x17642f985f11696 0x7443ff8407086a 0x139a011c2a30d0a 0x28ac0118b7d07e6)) (q (w 0x1a1410087bd0996 0x29ec03382a30736 0x16fc54a4023802a 0x131c1e483df015e) (w 0xf8c23c8023004f 0x146d280130022 0x741b58067158e 0xfdc0018025006e))))))))) (q (q (q (q (q (q (w 0x8e00a8a7b0036 0x9cc03c855b0031 0x41405a80af04b2 0x58c014c06701be) (w 0x19c01180f9092e 0xc53d839b06d6 0x4c00a83f70022 0xdc00d801d000a)) (q (w 0xc7c085401b804a 0x16c432b86b30552 0x11c45a587250256 0xec01e800b009a) (w 0x234306852116fa 0xe6c53d83f70bce 0x3cc017401d8a16 0x4c000801d06d6))) (q (q (w 0x542f384df0006 0x13430384d0803b 0x179c26f83f70b8a 0x125a011c01d002a) (w 0x39c07c82f9029a 0x1a0420c82a50d66 0x2ec1d3803d0092 0xc00e80230042)) (q (w 0x179c26f8a7b07ee 0x35d4549401d802a 0x125c0a682f90d3a 0xc15280e701f2) (w 0x354c172402189be 0x3cc06c8b3f07c6 0x29ec1fb80030042 0x8600a85e709be)))) (q (q (q (w 0x130c1d680d11c7d 0x8e07980d9167e 0x1a841d78a0d0d55 0xcc34484c3098e) (w 0x2df42a981f317d2 0x8c1b5860d0a42 0xc34480210b8a 0x137c1cd8a7b07ee)) (q (w 0x5430c801d0bce 0x8600280110036 0x8e40708e9d0759 0x2a5400581631ace) (w 0x1484058803b007a 0x179c1b581c100ce 0x8a012ca7b07ee 0x125a011c0f3021e))) (q (q (w 0x52c01380f90052 0x8c1b5802500ce 0xc00e80210002 0x186453d83f7000a) (w 0x442f384df0736 0x56a000c01b002a 0x36407984c301a2 0x126405c8efc8037)) (q (w 0x208446688f3173a 0x159c118835706a6 0x9e40e681d104b2 0x6404d80b1036a) (w 0xa8c32c86830c26 0x4c00d84cb09be 0x18645a580710c22 0xc00a804d075a))))) (q (q (q (q (w 0x240818011000a 0x6e2858001167e 0x1e9c3de81d70d2d 0x125a00ec21f049e) (w 0x1c40b140218ade 0x3cc07583ad0036 0x5453d80d9167e 0x8200dc01507ee)) (q (w 0xa8a010c5f5081a 0x369409a8021039a 0x2d2c30c83530a16 0x40400982c1009a) (w 0x541fb8001000a 0x98413382528043 0x73c1b4822b0cc2 0xa641508255034a))) (q (q (w 0x163c20684971cde 0x23641a9850b0bea 0xa8c30285690f96 0xd4c01088d7039a) (w 0xdac0238da50c32 0x2d2c28580030036 0x40400982c1009a 0x541fb8001000a)) (q (w 0x11e449781388043 0x87c15a80850e52 0x2334151853f05c6 0x544be88f312f6) (w 0x17642c085d68047 0x5bc26d84bf07da 0x1ef43ff847916fa 0x74415a831b040a)))) (q (q (q (w 0x125c34584630402 0xf742fa858f081a 0x76c01186050ad2 0x2d2c01088cd12f6) (w 0x142c00982c1009a 0x146d2861907ee 0x40808015158e 0xfdc00d80348043)) (q (w 0x3902011c021002a 0xf400583ad0472 0x16fc05780b10076 0x8c06f80e10c02) (w 0x29ec1b580670042 0x14001801507ee 0x128a010c01b0022 0xfdc30081630b7e))) (q (q (w 0x115c14f402394f6 0x23344bd817108b6 0x159c1a98ae308f6 0x73434a82b507e6) (w 0x49400c801d04f2 0x13240ad8613075e 0x2b1c285810d0226 0x1345a586590c22)) (q (w 0xa8c34183f709ba 0x3a00ec01509be 0x76c10182e3002e 0xebc466897b11e6) (w 0x13242b3872906a6 0x42413c821f039a 0x22c2df801902b6 0x1a0c00e80af00f2)))))) (q (q (q (q (q (w 0x2d2c5638013019a 0x8c285804d0c22 0x137426c80010022 0xa8c0028da50c32) (w 0x6c1b5806709be 0x8453d83f70006 0x600a85e7002a 0xfc361804f1cc9)) (q (w 0x2df4213836a800b 0xc435e86c7000e 0x400283f70c32 0x3932000c003002a) (w 0xdac01e864d00ba 0x151461481850ba2 0xc0a18379003e 0x5453d83f70bce))) (q (q (w 0x36406a40058002 0xc1b583f90276 0x541fb85e70002 0x3e0098600800f) (w 0x1400180650382 0x19c000813f0012 0x5453d83f7000e 0x38452d800e8013)) (q (w 0x2d5405781f70742 0x86402d800b0076 0x29ec03383b5000a 0x179c1fb8007027e) (w 0x15a007c001002a 0x1ac00980e117da 0x2402e816102b6 0x1c09f8067001e)))) (q (q (q (w 0xfdc2f38001000a 0xbca002c01514f6 0x1bc0a9836b027e 0xfdc2f380010006) (w 0x2003c01514f6 0x3e46594009869a 0xfdc09f8008801f 0xb02004c001002a)) (q (w 0x71c5a5839b033e 0x125c345828b04ba 0x179c00083e1001e 0x1400a8a7b07ee) (w 0x10ac300400f88a2 0x4ac070800f075a 0x96414381f70742 0x645be8187015e))) (q (q (w 0x884031805b16aa 0xec0048205043a 0x409f83b50016 0x5453d83f70bce) (w 0x8f2002c007000a 0x3401d867103ee 0x3cc06c83b502ba 0xc002836b0276)) (q (w 0x29ec1fb85e70002 0x392002c007002a 0xec1d6800d054e 0x4ec07980d91aa6) (w 0x1c41b58a2b0d02 0x29ec003800500ce 0xc00a85e707ee 0x3250002))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h43 h79 h94 h95 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3827,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),Z1882,(R Z2802 u114 114)⟩,⟨⟨Z314,Z3923,Z314,Z314⟩,Z1224,(R Z2088 u43 43),(R Z3017 u114 114)⟩,⟨⟨(R Z564 u79 79),Z3998,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1403,(R (R Z2323 u111 111) u125 125),(R u63 Z3267 63)⟩,⟨⟨(R u16 Z786 16),Z4074,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1617,Z2623,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R u34 Z1922 34),(R Z2880 u55 55)⟩,⟨⟨Z382,Z3941,Z382,Z382⟩,Z1262,(R u34 Z2131 34),Z3096⟩,⟨⟨(R Z616 u80 80),Z4018,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1432,Z2354,Z3328⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4104,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 Z1720 34),Z2671,Z3682⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3881,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,(R Z1983 u55 55),Z2934⟩,⟨⟨Z429,Z3960,Z429,Z429⟩,(R u18 Z1293 18),(R Z2218 u111 111),(R u63 Z3136 63)⟩,⟨⟨Z653,Z4036,Z653,Z653⟩,Z1471,(R u63 Z2396 63),Z3491⟩,⟨⟨Z924,Z4125,Z924,Z924⟩,Z1789,(R Z2721 u55 55),Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3906,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2025,Z2972⟩,⟨⟨Z498,(R Z3978 u79 79),Z498,Z498⟩,Z1366,Z2265,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4055,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1515,(R (R Z2539 u97 97) u114 114),Z3574⟩,⟨⟨Z970,Z4153,Z970,Z970⟩,(R u98 Z1836 98),Z2761,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z1892,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z320,Z3928,Z320,Z320⟩,Z1228,Z2096,(R u63 Z3029 63)⟩,⟨⟨Z595,Z4005,Z595,Z595⟩,Z1413,(R (R Z2328 u111 111) u125 125),(R u63 Z3271 63)⟩,⟨⟨(R u16 Z790 16),Z4078,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1628,(R u119 Z2633 119),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u98 Z1938 98),(R u119 Z2886 119)⟩,⟨⟨Z395,Z3945,Z395,Z395⟩,Z1268,(R u98 Z2152 98),Z3117⟩,⟨⟨Z622,(R Z4023 u43 43),Z622,Z622⟩,Z1438,Z2364,Z3337⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4109,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1736 98),Z2682,Z3688⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3885,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1153 u55 55),(R u119 Z1996 119),Z2947⟩,⟨⟨(R u65 Z443 65),(R Z3964 u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),(R u63 Z3140 63)⟩,⟨⟨(R Z666 u79 79),(R Z4041 u112 112),(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u16 Z2448 16),Z3500⟩,⟨⟨Z936,Z4130,Z936,Z936⟩,(R Z1795 u97 97),(R u119 Z2727 119),Z3760⟩⟩,⟨⟨⟨Z277,Z3910,Z277,Z277⟩,Z1202,Z2041,Z2990⟩,⟨⟨Z513,Z3982,Z513,Z513⟩,Z1375,Z2276,(R u63 Z3233 63)⟩,⟨⟨(R u16 Z727 16),Z4060,(R u16 Z727 16),(R u16 Z727 16)⟩,(R u63 Z1557 63),(R u34 (R u18 Z2561 18) 34),Z3582⟩,⟨⟨(R u18 Z981 18),Z4157,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 Z1841 98),Z2776,Z3801⟩⟩⟩,⟨⟨⟨⟨Z88,Z3837,Z88,Z88⟩,Z1039,(R Z1901 u97 97),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z333,Z3932,Z333,Z333⟩,Z1236,Z2109,Z3073⟩,⟨⟨Z605,Z4009,Z605,Z605⟩,Z1423,Z2332,Z3317⟩,⟨⟨(R u16 Z794 16),(R Z4085 u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2652,Z3641⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u18 Z1094 18),(R u98 Z1948 98),Z2897⟩,⟨⟨(R Z403 u80 80),Z3951,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1280,(R u98 Z2161 98),(R Z3121 u123 123)⟩,⟨⟨Z632,Z4028,Z632,Z632⟩,Z1444,(R Z2376 u112 112),Z3445⟩,⟨⟨(R u82 Z902 82),Z4113,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1752,(R Z2696 u114 114),Z3726⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3897 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u119 Z1168 119),Z2011,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),(R Z3969 u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1328 82),Z2242,Z3198⟩,⟨⟨Z671,Z4046,Z671,Z671⟩,Z1502,Z2488,Z3538⟩,⟨⟨Z951,(R Z4135 u112 112),Z951,Z951⟩,(R u34 Z1801 34),(R u119 Z2738 119),Z3765⟩⟩,⟨⟨⟨Z288,Z3915,Z288,Z288⟩,Z1213,Z2053,Z2997⟩,⟨⟨Z541,Z3986,Z541,Z541⟩,(R (R Z1390 u95 95) u123 123),Z2297,(R u63 Z3239 63)⟩,⟨⟨(R u16 Z778 16),Z4064,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u63 Z1566 63),Z2602,Z3591⟩,⟨⟨(R u82 Z998 82),Z4161,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1855,Z2782,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,(R u34 Z1906 34),Z2859⟩,⟨⟨(R Z351 u79 79),Z3937,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1248,(R Z2115 u97 97),Z3087⟩,⟨⟨(R Z612 u80 80),Z4013,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1427,Z2343,Z3323⟩,⟨⟨(R u16 Z803 16),Z4097,(R u16 Z803 16),(R u16 Z803 16)⟩,(R u34 (R u1 Z1666 1) 34),Z2656,Z3665⟩⟩,⟨⟨⟨Z176,Z3877,Z176,Z176⟩,(R u82 Z1115 82),Z1962,Z2912⟩,⟨⟨(R u1 Z420 1),Z3956,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,Z2200,(R u63 Z3126 63)⟩,⟨⟨Z639,Z4032,Z639,Z639⟩,Z1455,(R Z2381 u112 112),Z3467⟩,⟨⟨(R u82 Z910 82),(R Z4121 u43 43),(R u82 Z910 82),(R u82 Z910 82)⟩,Z1777,Z2705,Z3737⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3901,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,Z2017,Z2966⟩,⟨⟨Z486,(R Z3973 u79 79),Z486,Z486⟩,Z1345,Z2253,Z3220⟩,⟨⟨Z715,Z4050,Z715,Z715⟩,Z1508,Z2513,Z3543⟩,⟨⟨Z963,(R Z4139 u112 112),Z963,Z963⟩,(R u98 Z1826 98),Z2753,Z3786⟩⟩,⟨⟨⟨Z300,(R Z3919 u79 79),Z300,Z300⟩,Z1217,Z2064,(R Z3012 u114 114)⟩,⟨⟨Z548,Z3993,Z548,Z548⟩,Z1394,Z2307,(R u63 Z3246 63)⟩,⟨⟨(R u16 Z782 16),Z4069,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u63 Z1572 63),(R Z2616 u55 55),Z3601⟩,⟨⟨(R u82 Z1008 82),Z4165,(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z1874,Z2793,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z1886,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z317,Z3924,Z317,Z317⟩,Z1225,Z2091,(R u63 Z3019 63)⟩,⟨⟨Z565,(R Z3999 u112 112),Z565,Z565⟩,Z1404,(R Z2324 u111 111),(R u63 Z3268 63)⟩,⟨⟨(R u16 Z787 16),Z4075,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u16 Z1618 16),(R u119 Z2626 119),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,(R u98 Z1932 98),(R Z2881 u55 55)⟩,⟨⟨Z385,Z3942,Z385,Z385⟩,Z1264,(R u98 Z2145 98),Z3111⟩,⟨⟨(R Z617 u80 80),Z4019,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1433,Z2361,Z3331⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4105 u112 112),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 Z1723 34),Z2673,Z3683⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3882,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1131,(R Z1984 u55 55),Z2935⟩,⟨⟨(R u65 Z437 65),(R Z3961 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),(R u63 Z3137 63)⟩,⟨⟨Z654,Z4038,Z654,Z654⟩,Z1473,(R u63 Z2398 63),Z3493⟩,⟨⟨Z926,Z4127,Z926,Z926⟩,Z1790,(R Z2722 u55 55),Z3756⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3907 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,Z2028,Z2977⟩,⟨⟨(R Z509 u66 66),(R Z3979 u79 79),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1367,Z2269,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z4056 u112 112),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z1519,(R u34 (R u18 Z2551 18) 34),Z3575⟩,⟨⟨(R u18 Z971 18),Z4154,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u98 Z1837 98),Z2762,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z1893,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z329,(R Z3929 u43 43),Z329,Z329⟩,Z1230,Z2102,(R u63 Z3031 63)⟩,⟨⟨Z599,Z4006,Z599,Z599⟩,Z1415,Z2329,(R u63 Z3272 63)⟩,⟨⟨(R u16 Z791 16),Z4079,(R u16 Z791 16),(R u16 Z791 16)⟩,(R (R (R Z1653 u80 80) u94 94) u95 95),Z2636,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R u119 Z2888 119)⟩,⟨⟨Z398,Z3946,Z398,Z398⟩,Z1273,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z628,Z4024,Z628,Z628⟩,Z1439,Z2365,Z3339⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4110,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1739 98),Z2690,Z3697⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3886,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1154 u55 55),(R u119 Z2000 119),Z2948⟩,⟨⟨(R u65 Z446 65),(R Z3965 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),Z2223,Z3177⟩,⟨⟨(R Z667 u79 79),Z4042,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u16 Z2450 16),Z3521⟩,⟨⟨Z937,Z4131,Z937,Z937⟩,(R Z1796 u97 97),(R u119 Z2730 119),Z3761⟩⟩,⟨⟨⟨Z281,Z3912,Z281,Z281⟩,Z1210,Z2043,Z2992⟩,⟨⟨Z518,Z3983,Z518,Z518⟩,Z1381,Z2281,(R u63 Z3235 63)⟩,⟨⟨(R u16 Z729 16),Z4061,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u63 Z1560 63),Z2594,Z3585⟩,⟨⟨(R u18 Z983 18),Z4158,(R u18 Z983 18),(R u18 Z983 18)⟩,Z1850,Z2778,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3839,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R Z1903 u97 97),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z336,Z3934,Z336,Z336⟩,Z1242,(R Z2111 u97 97),Z3074⟩,⟨⟨Z606,Z4010,Z606,Z606⟩,Z1424,Z2333,Z3318⟩,⟨⟨(R u16 Z795 16),Z4091,(R u16 Z795 16),(R u16 Z795 16)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2653,Z3644⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,(R u82 Z1103 82),(R u98 Z1949 98),Z2898⟩,⟨⟨(R Z404 u80 80),(R Z3952 u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1282,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z633,Z4029,Z633,Z633⟩,Z1446,(R Z2377 u112 112),Z3460⟩,⟨⟨(R u82 Z903 82),(R (R Z4115 u43 43) u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,Z1765,(R Z2697 u114 114),Z3732⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3898,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u119 Z1171 119),Z2013,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),(R (R Z3970 u43 43) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),(R Z2245 u43 43),Z3199⟩,⟨⟨Z702,Z4047,Z702,Z702⟩,Z1504,Z2499,Z3539⟩,⟨⟨Z952,(R Z4136 u112 112),Z952,Z952⟩,(R u34 Z1802 34),(R u119 Z2739 119),Z3773⟩⟩,⟨⟨⟨Z293,Z3916,Z293,Z293⟩,Z1214,Z2056,Z2998⟩,⟨⟨Z542,Z3987,Z542,Z542⟩,(R Z1391 u123 123),Z2299,(R u63 Z3240 63)⟩,⟨⟨(R u16 Z779 16),Z4065,(R u16 Z779 16),(R u16 Z779 16)⟩,(R u63 Z1568 63),Z2603,Z3594⟩,⟨⟨(R u82 Z999 82),Z4162,(R u82 Z999 82),(R u82 Z999 82)⟩,Z1866,Z2787,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R u34 Z1911 34),Z2870⟩,⟨⟨(R Z352 u79 79),Z3938,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1251,Z2117,Z3092⟩,⟨⟨(R Z613 u80 80),Z4014,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1428,Z2345,Z3324⟩,⟨⟨Z830,Z4099,Z830,Z830⟩,(R u34 (R u1 Z1668 1) 34),Z2664,Z3668⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,(R u82 Z1121 82),Z1971,Z2917⟩,⟨⟨(R u1 Z421 1),Z3957,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1287,Z2205,(R u63 Z3127 63)⟩,⟨⟨Z650,Z4033,Z650,Z650⟩,Z1464,(R u63 Z2385 63),Z3472⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z4122 u43 43),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,Z1779,Z2706,Z3738⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1186,Z2019,Z2968⟩,⟨⟨Z489,(R Z3975 u79 79),Z489,Z489⟩,Z1357,Z2257,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4051,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1509,Z2525,Z3553⟩,⟨⟨Z964,(R Z4140 u112 112),Z964,Z964⟩,(R u98 Z1827 98),Z2755,Z3787⟩⟩,⟨⟨⟨Z308,Z3920,Z308,Z308⟩,Z1218,Z2070,(R Z3013 u114 114)⟩,⟨⟨Z554,Z3994,Z554,Z554⟩,Z1398,Z2309,(R u63 (R Z3247 u55 55) 63)⟩,⟨⟨(R u16 Z783 16),(R Z4070 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u63 Z1573 63),(R Z2619 u55 55),Z3603⟩,⟨⟨(R u82 Z1009 82),Z4166,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1875,Z2794,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1887,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z318,Z3925,Z318,Z318⟩,Z1226,Z2093,(R u63 Z3023 63)⟩,⟨⟨Z593,(R Z4000 u112 112),Z593,Z593⟩,Z1407,(R (R Z2325 u111 111) u125 125),(R u63 Z3269 63)⟩,⟨⟨(R u16 Z788 16),Z4076,(R u16 Z788 16),(R u16 Z788 16)⟩,(R u16 Z1620 16),Z2630,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u98 Z1936 98),(R Z2883 u55 55)⟩,⟨⟨Z391,Z3943,Z391,Z391⟩,Z1265,(R u98 Z2148 98),Z3112⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1436,Z2362,Z3333⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4106,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 (R Z1729 u2 2) 34),Z2678,Z3684⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3883,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1141,Z1985,Z2938⟩,⟨⟨(R u65 Z440 65),(R Z3962 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),(R Z2220 u123 123),(R u63 Z3138 63)⟩,⟨⟨Z663,(R Z4039 u43 43),Z663,Z663⟩,Z1490,(R u63 Z2402 63),Z3495⟩,⟨⟨Z934,Z4128,Z934,Z934⟩,Z1792,(R Z2724 u55 55),Z3758⟩⟩,⟨⟨⟨Z244,Z3908,Z244,Z244⟩,Z1197,Z2031,Z2978⟩,⟨⟨(R Z510 u66 66),(R Z3980 u79 79),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,(R Z2270 u112 112),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R u16 Z725 16),Z4057,(R u16 Z725 16),(R u16 Z725 16)⟩,Z1521,(R u34 (R u18 Z2557 18) 34),Z3577⟩,⟨⟨(R u18 Z972 18),Z4155,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u98 Z1839 98),Z2767,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1898,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z330,Z3930,Z330,Z330⟩,Z1231,Z2103,(R u63 Z3036 63)⟩,⟨⟨Z600,Z4007,Z600,Z600⟩,Z1420,Z2330,(R u63 Z3273 63)⟩,⟨⟨(R u16 Z792 16),(R Z4081 u43 43),(R u16 Z792 16),(R u16 Z792 16)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2644 u123 123),Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R u119 Z2889 119)⟩,⟨⟨(R Z400 u80 80),Z3947,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1274,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z630,(R Z4025 u112 112),Z630,Z630⟩,Z1440,Z2374,Z3341⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4111,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,Z3703⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3895,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1155 u55 55),(R u119 Z2003 119),Z2958⟩,⟨⟨(R u65 Z447 65),(R Z3966 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1322 82),Z2235,Z3194⟩,⟨⟨(R Z668 u79 79),Z4044,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u16 Z2453 16),Z3525⟩,⟨⟨Z938,Z4132,Z938,Z938⟩,Z1799,Z2732,Z3762⟩⟩,⟨⟨⟨Z282,Z3913,Z282,Z282⟩,Z1211,Z2044,Z2994⟩,⟨⟨Z524,Z3984,Z524,Z524⟩,(R Z1388 u95 95),Z2283,(R u63 Z3236 63)⟩,⟨⟨Z735,Z4062,Z735,Z735⟩,(R u63 Z1562 63),Z2597,Z3586⟩,⟨⟨(R u18 Z985 18),Z4159,(R u18 Z985 18),(R u18 Z985 18)⟩,Z1852,Z2779,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,(R Z1904 u97 97),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z347 u79 79),Z3935,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1245,(R Z2112 u97 97),Z3079⟩,⟨⟨Z607,Z4011,Z607,Z607⟩,Z1425,Z2339,Z3319⟩,⟨⟨(R u16 Z796 16),Z4093,(R u16 Z796 16),(R u16 Z796 16)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2654,Z3651⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,(R u82 Z1109 82),Z1955,Z2901⟩,⟨⟨(R Z405 u80 80),Z3953,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1283,Z2166,(R Z3123 u128 128)⟩,⟨⟨Z634,Z4030,Z634,Z634⟩,Z1447,(R Z2378 u112 112),Z3462⟩,⟨⟨(R u82 Z906 82),(R Z4118 u43 43),(R u82 Z906 82),(R u82 Z906 82)⟩,(R Z1768 u43 43),(R Z2699 u114 114),Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3899,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u119 Z1174 119),Z2014,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z455,(R Z3971 u79 79),Z455,Z455⟩,(R Z1337 u94 94),(R Z2247 u43 43),Z3200⟩,⟨⟨Z704,Z4048,Z704,Z704⟩,Z1506,Z2511,Z3540⟩,⟨⟨Z960,(R Z4137 u112 112),Z960,Z960⟩,(R u34 Z1810 34),Z2745,Z3774⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3917,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,(R Z2058 u112 112),Z3003⟩,⟨⟨Z546,Z3988,Z546,Z546⟩,(R (R Z1392 u95 95) u123 123),Z2300,(R u63 Z3242 63)⟩,⟨⟨(R u16 Z780 16),Z4067,(R u16 Z780 16),(R u16 Z780 16)⟩,(R u63 Z1569 63),Z2608,Z3595⟩,⟨⟨(R u82 Z1000 82),Z4163,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1867,Z2788,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u34 Z1916 34),Z2871⟩,⟨⟨(R u16 Z362 16),Z3939,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1259,(R u34 Z2119 34),Z3093⟩,⟨⟨(R Z614 u80 80),Z4016,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1429,Z2348,Z3325⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4101,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2665,Z3670⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,(R Z1126 u94 94),(R Z1979 u55 55),Z2920⟩,⟨⟨(R u1 Z424 1),Z3958,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2211,(R u63 Z3128 63)⟩,⟨⟨Z651,Z4034,Z651,Z651⟩,Z1469,(R u63 Z2390 63),Z3488⟩,⟨⟨Z917,(R Z4123 u43 43),Z917,Z917⟩,Z1780,Z2707,Z3739⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3903,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,Z2020,Z2969⟩,⟨⟨Z491,(R Z3976 u79 79),Z491,Z491⟩,Z1363,Z2258,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z719 u80 80),Z4053,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1510,(R (R Z2537 u97 97) u114 114),Z3559⟩,⟨⟨Z966,Z4143,Z966,Z966⟩,(R u98 Z1828 98),Z2756,Z3789⟩⟩,⟨⟨⟨Z309,Z3921,Z309,Z309⟩,Z1222,Z2083,(R Z3015 u114 114)⟩,⟨⟨Z558,(R Z3996 u43 43),Z558,Z558⟩,Z1400,Z2311,(R u63 Z3265 63)⟩,⟨⟨(R u16 Z784 16),Z4071,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1606,(R Z2620 u55 55),Z3613⟩,⟨⟨(R u82 Z1010 82),Z4167,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z1877,Z2799,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z1888,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z319,Z3926,Z319,Z319⟩,Z1227,Z2094,(R u63 Z3025 63)⟩,⟨⟨Z594,Z4003,Z594,Z594⟩,Z1412,(R (R Z2326 u111 111) u125 125),(R u63 Z3270 63)⟩,⟨⟨(R u16 Z789 16),Z4077,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u16 Z1623 16),(R u119 Z2632 119),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R u98 Z1937 98),(R Z2884 u55 55)⟩,⟨⟨Z392,Z3944,Z392,Z392⟩,Z1267,(R u98 Z2151 98),Z3113⟩,⟨⟨Z621,Z4022,Z621,Z621⟩,Z1437,Z2363,Z3335⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4108,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1735 98),Z2681,Z3686⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,(R Z1151 u55 55),(R u119 Z1990 119),Z2946⟩,⟨⟨(R u65 Z441 65),(R Z3963 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),(R u63 Z3139 63)⟩,⟨⟨Z664,Z4040,Z664,Z664⟩,(R (R Z1494 u94 94) u95 95),Z2440,Z3496⟩,⟨⟨Z935,Z4129,Z935,Z935⟩,(R Z1794 u97 97),(R Z2726 u55 55),Z3759⟩⟩,⟨⟨⟨Z275,(R Z3909 u112 112),Z275,Z275⟩,Z1200,Z2040,Z2989⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,Z1370,(R Z2275 u112 112),(R u63 Z3232 63)⟩,⟨⟨(R u16 Z726 16),Z4059,(R u16 Z726 16),(R u16 Z726 16)⟩,Z1526,(R u34 (R u18 Z2560 18) 34),Z3579⟩,⟨⟨(R u18 Z974 18),Z4156,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u98 Z1840 98),Z2768,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3835,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1038,(R Z1900 u97 97),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z332,(R Z3931 u112 112),Z332,Z332⟩,Z1235,Z2106,Z3071⟩,⟨⟨Z601,Z4008,Z601,Z601⟩,Z1421,Z2331,(R u63 Z3274 63)⟩,⟨⟨(R u16 Z793 16),Z4083,(R u16 Z793 16),(R u16 Z793 16)⟩,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2647,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R u98 Z1944 98),(R u119 Z2892 119)⟩,⟨⟨(R Z401 u80 80),Z3949,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1277,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z631,Z4026,Z631,Z631⟩,Z1441,Z2375,Z3408⟩,⟨⟨(R u82 Z901 82),Z4112,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1746,Z2693,Z3706⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3896,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1159 119),(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),(R Z3967 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),Z2240,Z3195⟩,⟨⟨(R Z670 u79 79),Z4045,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1499 u95 95) u125 125),Z2456,Z3536⟩,⟨⟨Z948,(R Z4133 u112 112),Z948,Z948⟩,(R u34 Z1800 34),Z2733,Z3763⟩⟩,⟨⟨⟨Z287,Z3914,Z287,Z287⟩,Z1212,Z2047,Z2995⟩,⟨⟨Z529,Z3985,Z529,Z529⟩,(R (R Z1389 u95 95) u123 123),Z2294,(R u63 Z3237 63)⟩,⟨⟨Z750,Z4063,Z750,Z750⟩,(R u63 Z1563 63),Z2598,Z3589⟩,⟨⟨(R u82 Z997 82),Z4160,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1854,Z2781,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3841,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1905,(R u119 Z2855 119)⟩,⟨⟨(R Z350 u79 79),Z3936,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1247,(R Z2114 u97 97),Z3085⟩,⟨⟨Z611,Z4012,Z611,Z611⟩,Z1426,Z2341,Z3321⟩,⟨⟨(R u16 Z797 16),Z4095,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u34 (R u1 Z1663 1) 34),Z2655,Z3661⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,(R u82 Z1114 82),Z1958,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z417 1),Z3955,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,Z2198,(R u63 Z3125 63)⟩,⟨⟨Z637,Z4031,Z637,Z637⟩,Z1452,(R Z2379 u112 112),Z3465⟩,⟨⟨(R u82 Z907 82),(R Z4120 u43 43),(R u82 Z907 82),(R u82 Z907 82)⟩,(R Z1770 u43 43),Z2700,Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3900,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1176 u95 95),Z2016,Z2965⟩,⟨⟨Z472,(R (R Z3972 u79 79) u112 112),Z472,Z472⟩,Z1341,Z2252,Z3201⟩,⟨⟨Z706,Z4049,Z706,Z706⟩,Z1507,Z2512,Z3542⟩,⟨⟨Z961,(R Z4138 u112 112),Z961,Z961⟩,(R u34 Z1813 34),(R Z2751 u125 125),Z3784⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3918,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1216,(R Z2063 u112 112),Z3004⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,(R (R Z1393 u95 95) u123 123),Z2302,(R u63 Z3243 63)⟩,⟨⟨(R u16 Z781 16),(R Z4068 u43 43),(R u16 Z781 16),(R u16 Z781 16)⟩,(R u63 Z1571 63),(R Z2615 u55 55),Z3596⟩,⟨⟨(R u82 Z1007 82),Z4164,(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1872,Z2789,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,(R u34 Z1917 34),Z2872⟩,⟨⟨(R u16 Z373 16),(R Z3940 u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,Z1260,(R u34 Z2125 34),Z3094⟩,⟨⟨Z615,Z4017,Z615,Z615⟩,Z1430,Z2349,Z3327⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4103 u43 43),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 Z1719 34),Z2670,Z3680⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,Z1129,(R Z1982 u55 55),Z2933⟩,⟨⟨(R u1 Z426 1),Z3959,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),(R u63 Z3135 63)⟩,⟨⟨Z652,Z4035,Z652,Z652⟩,Z1470,(R u63 Z2392 63),Z3489⟩,⟨⟨Z922,(R Z4124 u112 112),Z922,Z922⟩,Z1781,Z2708,Z3741⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3904,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1189,Z2021,Z2971⟩,⟨⟨Z497,(R Z3977 u79 79),Z497,Z497⟩,Z1364,Z2259,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4054 u43 43),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1513,(R (R Z2538 u97 97) u114 114),Z3572⟩,⟨⟨Z967,Z4145,Z967,Z967⟩,(R u98 Z1829 98),Z2757,Z3791⟩⟩,⟨⟨⟨Z310,Z3922,Z310,Z310⟩,Z1223,(R Z2086 u43 43),(R Z3016 u114 114)⟩,⟨⟨(R Z559 u79 79),Z3997,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1401,Z2320,(R u63 Z3266 63)⟩,⟨⟨(R u16 Z785 16),Z4073,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1611,(R u119 Z2621 119),Z3614⟩,⟨(R u82 Z1011 82),Z1880,(R Z2801 u114 114),Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
