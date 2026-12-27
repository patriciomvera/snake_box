import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 5436416071) (lf 1135037413930401964)) (node (node (lf 113809185431687) (lf 12214255651) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 5436465169) (lf 68727329366109)) (node (node (lf 100615582834823) (lf 113262583201856) (lf 100615582834823) (lf 100615582834823)) (lf 100617327796375) (lf 8120901717) (lf 3309867)) (node (lf 18144022421519) (lf 139101174472885) (lf 57731273482311) (lf 3539291))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 50033081278475) (lf 1666395641519685682)) (node (node (lf 792721505079378060) (lf 1966115) (lf 792721505079378060) (lf 792721505079378060)) (lf 63225878454323) (lf 133605092925651) (lf 8658067521)) (node (node (lf 828750302635278484) (lf 1966147) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184567) (lf 120410617757850) (lf 3440955)) (node (lf 35736342749209) (lf 1499295) (lf 66527500755017) (lf 3457383))) (node (node (node (lf 1812062219) (lf 10940022812) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 981897982156300426) (lf 112434528969722038816768052)) (node (node (lf 12013723795) (lf 15436464230) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 7852433491) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 128657222615126) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001642) (lf 778331) (lf 3227973)) (node (lf 106113677861009) (lf 630857) (lf 1925227) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 44535523139655) (lf 1135043461982617780)) (node (node (lf 30238650343447) (lf 133053121708086) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 12617996333166656798742) (lf 3473695)) (node (node (lf 8043618172539877081226) (lf 16912449637) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738222026781) (lf 12987084340327048937504) (lf 3260753)) (node (lf 1417385) (lf 98531217785703672605851654) (lf 68726792478765) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 7047094345) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 12885426211) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 1728595) (lf 14020102025498824900668)) (node (node (lf 118208171532423) (lf 126456722931776) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136309) (lf 8120901657) (lf 3277107)) (node (lf 10551960966121102983182) (lf 139100905971869) (lf 1612345848116297766) (lf 3318163))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 99740291179273090748661770) (lf 134156727894226)) (node (node (lf 1543675923) (lf 16643981347) (lf 1543675923) (lf 1543675923)) (lf 63225878437907) (lf 133604958691475) (lf 3162371)) (node (node (lf 1269787) (lf 117661569302606) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 120410617757850) (lf 3178813)) (node (lf 4362346527) (lf 35738222010417) (lf 136905372803303) (lf 3342697))) (node (node (node (lf 5033385995) (lf 105563585773596) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 5436448843) (lf 136905641320661)) (node (node (lf 14161436819) (lf 16644423800) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 7852433429) (lf 3457297)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 12685107379) (lf 6376087639) (lf 3162439)) (node (lf 417827) (lf 1679561) (lf 1630362445917274154) (lf 3178869))) (node (node (node (lf 1171471) (lf 113260301500446) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 12322848423588720623686) (lf 13872528070710125199448)) (node (node (lf 47830836371475) (lf 12482797626) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 118211594469526) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 138553901154406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 1368103) (lf 113812943986823) (lf 13429788191944442740780) (lf 3441021)))) (node (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 13490512009) (lf 132506990739632)) (node (node (lf 113811198828687) (lf 14362001443) (lf 113811198828687) (lf 113811198828687)) (lf 106114751733905) (lf 63228026216531) (lf 16980541676)) (node (node (lf 7896026205551422750854) (lf 136352327729216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136297) (lf 51133398212635) (lf 3408183)) (node (lf 10805829783) (lf 1581243) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 10201374744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736873683535806474) (lf 113813212455051) (lf 2007157)) (node (node (lf 5570224147) (lf 12215238710) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 133605361344659) (lf 3260675)) (node (node (lf 32437673615379) (lf 128656685744206) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184553) (lf 6241869853) (lf 3408193)) (node (lf 4362346521) (lf 11806492703664571285536) (lf 136904835915945) (lf 3539307))) (node (node (node (lf 10403045515) (lf 10469810204) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 7315529805) (lf 134706483601589)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 12416622771) (lf 134154714497172) (lf 3522841)) (node (node (lf 120409073885339) (lf 16107913306) (lf 120409073885339) (lf 120409073885339)) (lf 12550824107) (lf 6376054815) (lf 3162443)) (node (lf 1466531) (lf 1630279) (lf 129207851638955) (lf 3252619))) (node (node (node (lf 43432789794827) (lf 126454441230366) (lf 43432789794827) (lf 43432789794827)) (lf 11745452175) (lf 113813078204559) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 12483076154) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 118211594469526) (lf 3326245)) (node (node (lf 720662262378037388) (lf 138554169589866) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723839311917) (lf 128658297348258) (lf 3473751)) (node (lf 10847144904496058220550) (lf 127008023109831) (lf 139104127639757) (lf 3408255)))) (node (node (node (node (lf 4764852231) (lf 136349106503696) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 50033081294923) (lf 64329148424243)) (node (node (lf 79724190736521) (lf 15435874339) (lf 79724190736521) (lf 79724190736521)) (lf 7084346957107568115856) (lf 102157552558725185994768402) (lf 1056863)) (node (node (lf 84122774184073) (lf 14630469699) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 12765570287955624935450) (lf 3211577)) (node (lf 720663361889681550) (lf 1532087) (lf 127558852821158) (lf 3228003))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 129207314800843) (lf 68727329415253)) (node (node (lf 10134659219) (lf 13825851470) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 1089990970819895442) (lf 3350935)) (node (node (lf 50031738740763) (lf 138552290541646) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487979) (lf 8389369933) (lf 3522881)) (node (lf 106113677910169) (lf 581699) (lf 136904835670185) (lf 3342701))) (node (node (node (lf 13624369291) (lf 138548935098396) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 13758980237) (lf 139104664330421)) (node (node (lf 117110136348821) (lf 12214640694) (lf 117110136348821) (lf 117110136348821)) (lf 12685090997) (lf 48934106488855) (lf 3490077)) (node (node (lf 120409073868939) (lf 15704342629) (lf 120409073868939) (lf 120409073868939)) (lf 846779546229620890) (lf 6241787937) (lf 3457359)) (node (lf 10773348927599370633250) (lf 56630687948871) (lf 129758144315562) (lf 3449251))) (node (node (node (lf 96216999387275) (lf 136350046027806) (lf 96216999387275) (lf 96216999387275)) (lf 35737416572945) (lf 113813011087502) (lf 136905574121656)) (node (node (lf 87421443301523) (lf 133053390143546) (lf 87421443301523) (lf 87421443301523)) (lf 12416639143) (lf 8120901719) (lf 3309863)) (node (node (lf 846764701413179532) (lf 136355683172466) (lf 846764701413179532) (lf 846764701413179532)) (lf 139100906021045) (lf 860261) (lf 3391835)) (node (lf 127005875364007) (lf 963883583378350214) (lf 139104396091565) (lf 3539327))))) (node (node (node (node (node (lf 1138823) (lf 11678122000) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 5973286983) (lf 1135039063399170220)) (node (node (lf 113810124972175) (lf 12215148598) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 5436448785) (lf 68727329366077)) (node (node (lf 118207768879239) (lf 117660629778496) (lf 118207768879239) (lf 118207768879239)) (lf 828762948696850582) (lf 5973385241) (lf 3211569)) (node (lf 52229017165847) (lf 106115557073053) (lf 57731273482279) (lf 3178845))) (node (node (node (lf 13355786375) (lf 11678187544) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 58829174300683) (lf 1666395090623021106)) (node (node (lf 792721505079378056) (lf 1966243) (lf 792721505079378056) (lf 792721505079378056)) (lf 32439284424723) (lf 118211795902611) (lf 1056889)) (node (node (lf 828746454143238280) (lf 16241279043) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107875993) (lf 14698561690) (lf 3473723)) (node (lf 2214846489) (lf 1433759) (lf 66527500754985) (lf 3178857))) (node (node (node (lf 2885804043) (lf 11678220316) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 1053955576194228362) (lf 112434676543674628493180980)) (node (node (lf 14161207443) (lf 15704899690) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 7852466261) (lf 3383707)) (node (node (lf 87421711769747) (lf 16107880534) (lf 87421711769747) (lf 87421711769747)) (lf 1414163272303001626) (lf 778327) (lf 3260741)) (node (lf 864779649745617040) (lf 696393) (lf 59930565173323) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 102265185058846) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 44535523139599) (lf 2039929)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 16443154581) (lf 12617996332616565440534) (lf 3490079)) (node (node (lf 1286173) (lf 16108011622) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 12987084340326780502048) (lf 3162451)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 59930564993069) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 2751782921) (lf 7047159881) (lf 132506990739632)) (node (node (lf 96217938911367) (lf 12886237248) (lf 96217938911367) (lf 96217938911367)) (lf 106114751766673) (lf 50033618231379) (lf 14020102025498824769596)) (node (node (lf 118209782210711) (lf 128655746220096) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 1794139) (lf 3309875)) (node (lf 10551960966121102950414) (lf 139100905906333) (lf 1612345848116068390) (lf 3375457))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 99740291233316286277107722) (lf 134156727894194)) (node (node (lf 1812111379) (lf 16644333688) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 133605361377491) (lf 3187075)) (node (node (lf 32437673631771) (lf 119860592590926) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184565) (lf 6241869909) (lf 3277117)) (node (lf 35736342732817) (lf 35738222010401) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 5033517067) (lf 113260167282716) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 6241755211) (lf 136905641320629)) (node (node (lf 7748434236364146507923) (lf 16912859260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639445) (lf 16443416787) (lf 3162391)) (node (node (lf 120407060603027) (lf 14630559834) (lf 120407060603027) (lf 120407060603027)) (lf 12685107355) (lf 6376087631) (lf 3211591)) (node (lf 811043) (lf 1745097) (lf 1630361895557480490) (lf 3277173))) (node (node (node (lf 17043571204107) (lf 117658348077086) (lf 17043571204107) (lf 17043571204107)) (lf 11879702695) (lf 12322848423588720623630) (lf 13872528070710125199416)) (node (node (lf 47832446984211) (lf 113262180548666) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 14430126230) (lf 3227941)) (node (node (lf 103914386186389) (lf 16108044394) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977629) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 56628540153895) (lf 127008023060679) (lf 139104396091627) (lf 3539325)))) (node (node (node (node (lf 1006706695) (lf 128652524994576) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 15638012041) (lf 1990771)) (node (node (lf 6420178585566483398790) (lf 14362632278) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132504104607913) (lf 50033618214931) (lf 139104597409980)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 50033349713947) (lf 3424567)) (node (lf 10805829775) (lf 1581239) (lf 128108608413863) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 129207314784459) (lf 68727597867123)) (node (node (lf 3422773267) (lf 12483674170) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 1089990970954121427) (lf 3285391)) (node (node (lf 50029859659795) (lf 16107814990) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184537) (lf 68725718605853) (lf 3440961)) (node (lf 4362346513) (lf 11806492703664302850080) (lf 136905372803273) (lf 3178861))) (node (node (node (lf 11476787339) (lf 128653330300956) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 5436448781) (lf 139104933028053)) (node (node (lf 99516339658901) (lf 113261912113206) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 1761367) (lf 3244315)) (node (node (lf 120407194820755) (lf 133055537627226) (lf 120407194820755) (lf 120407194820755)) (lf 12550824091) (lf 6375989279) (lf 3244363)) (node (lf 1859747) (lf 47834058006599) (lf 129758144512202) (lf 3375481))) (node (node (node (lf 43432789794823) (lf 128653464518686) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 13893189830) (lf 16712106216)) (node (node (lf 47832446984199) (lf 126456320278586) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 5973401685) (lf 3162407)) (node (node (lf 846764701413228692) (lf 16242311282) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311901) (lf 133056343859362) (lf 3490135)) (node (lf 127005338443943) (lf 118211393151111) (lf 139104127639725) (lf 3441023)))) (node (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 58829174317131) (lf 63228563054643)) (node (node (lf 97316510998665) (lf 15436374118) (lf 97316510998665) (lf 97316510998665)) (lf 1466419) (lf 102158438002440724053245970) (lf 25636634718)) (node (node (lf 101715094462601) (lf 827459) (lf 101715094462601) (lf 101715094462601)) (lf 94300641436780481642561560) (lf 12765570287405265141786) (lf 3277113)) (node (lf 1318945) (lf 1532079) (lf 127558852591782) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022219) (lf 120410416439435) (lf 68727329415221)) (node (node (lf 10403094675) (lf 14362722390) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 1744981) (lf 3449251)) (node (node (lf 50031738707987) (lf 119861129461846) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 6241755165) (lf 3547567)) (node (lf 88521223381137) (lf 614467) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 13624500363) (lf 10603487262) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 15906480269) (lf 1135043461982863540)) (node (node (lf 954862087519248530) (lf 126456051843126) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 47834326425623) (lf 3359007)) (node (node (lf 6862900449933387776138) (lf 1966181) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1548349) (lf 5973352481) (lf 3490127)) (node (lf 1384611) (lf 47834057990151) (lf 129207784521898) (lf 3506553))) (node (node (node (lf 113809185431691) (lf 138549069316126) (lf 113809185431691) (lf 113809185431691)) (lf 1369121227708629008) (lf 5436465229) (lf 16712007864)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 12416639127) (lf 5973401625) (lf 3326247)) (node (node (lf 1302559) (lf 138554706460786) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 893029) (lf 3440987)) (node (lf 127005338427527) (lf 1035941177416278150) (lf 132507057627309) (lf 83572547584016))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 7047028807) (lf 132507057856689)) (node (node (lf 113811198713999) (lf 12482723875) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 5436416017) (lf 68727329235005)) (node (node (lf 118209782161559) (lf 119859653066816) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 8120901705) (lf 3244337)) (node (lf 17044242358287) (lf 139101174472877) (lf 57731273252903) (lf 3244381))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 58829979607051) (lf 134706483716307)) (node (node (lf 792721505079361672) (lf 16241279011) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 133605361361107) (lf 8658034753)) (node (node (lf 828750302635278472) (lf 16643981379) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297257) (lf 14698496154) (lf 3506491)) (node (lf 35736342749201) (lf 864793395251757214) (lf 13282128667113555558440) (lf 3211625))) (node (node (node (lf 5033287691) (lf 100066027552796) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 1053962173263995018) (lf 112434676557187076642734132)) (node (node (lf 12013756563) (lf 1966254) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 5973385237) (lf 3178765)) (node (node (lf 87421711769739) (lf 133055269191766) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272302936090) (lf 778319) (lf 3293509)) (node (lf 319523) (lf 696397) (lf 1630362445917470794) (lf 3506547))) (node (node (node (lf 112711552966797) (lf 105563719991326) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 44535523106831) (lf 66528306077785)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 118211661586583) (lf 3522847)) (node (node (lf 33537319477275) (lf 133056342933606) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860085) (lf 1859683) (lf 3277139)) (node (lf 1482925) (lf 118211393167559) (lf 68726792233005) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 119856431841296) (lf 1335443) (lf 1335443)) (lf 7046766631) (lf 99135754527527676485877768) (lf 16175169712)) (node (node (lf 113810124955783) (lf 13825064995) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607917) (lf 63227757764691) (lf 14020102025498287898684)) (node (node (lf 118209782145159) (lf 16107700288) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558553) (lf 51133398278219) (lf 3326259)) (node (lf 10551960965571011592206) (lf 7084401006900703232156) (lf 1612345298024710182) (lf 3408225))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 58827831861259) (lf 120410416455883) (lf 134156727763122)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 92487031301390908245950482) (lf 120410953375891) (lf 3195139)) (node (node (lf 50029859676187) (lf 13825253454) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 6241869901) (lf 3350935)) (node (lf 4362346525) (lf 11806492703664571351088) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 10403029131) (lf 117658213859356) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 7315497035) (lf 139104664576213)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 14295916693) (lf 3211543)) (node (node (lf 102814874558603) (lf 126458467762266) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648939) (lf 6376087583) (lf 3342663)) (node (lf 1368227) (lf 1745101) (lf 130307900334283) (lf 3309941))) (node (node (node (lf 17043571204103) (lf 119857371365406) (lf 17043571204103) (lf 17043571204103)) (lf 11879702671) (lf 12322848423588720590862) (lf 13872528070710125068344)) (node (node (lf 30238650327047) (lf 117660227125306) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828646) (lf 118211594469526) (lf 3260709)) (node (node (lf 103914386137229) (lf 133056611369066) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311925) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 56628540137479) (lf 118210990497927) (lf 132507057873101) (lf 3359103)))) (node (node (node (node (lf 1543626759) (lf 16107307024) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 127556839325832) (lf 64329148555347)) (node (node (lf 1187857) (lf 14630469667) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 63227757748243) (lf 16980541628)) (node (node (lf 31338296188951) (lf 13825065027) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023605) (lf 12765570287955625001034) (lf 3506487)) (node (lf 10671579279) (lf 1581231) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 128653061865496) (lf 110510650499207) (lf 110510650499207)) (lf 129205167038635) (lf 120410282221707) (lf 66528306159701)) (node (node (lf 5570256915) (lf 12886327360) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 981902380739747986) (lf 3293443)) (node (node (lf 32437673615371) (lf 133054732320846) (lf 32437673615371) (lf 32437673615371)) (lf 136901614182553) (lf 8389369941) (lf 3473729)) (node (lf 88521357631641) (lf 12953526449) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 13624270987) (lf 16107405340) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 7315628109) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 117659958689846) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 48934106587207) (lf 3277083)) (node (node (lf 120407194820747) (lf 136354072559706) (lf 120407194820747) (lf 120407194820747)) (lf 12550758555) (lf 6241853521) (lf 3342667)) (node (lf 434217) (lf 56630151028807) (lf 129758144512170) (lf 3408249))) (node (node (node (lf 9961593089371192508422) (lf 16107421726) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1450033) (lf 13893189774) (lf 136905574121656)) (node (node (lf 84023517438318590189256710) (lf 128655343566906) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416639155) (lf 66526426882133) (lf 3211559)) (node (node (lf 846764701413228684) (lf 16644964472) (lf 846764701413228684) (lf 846764701413228684)) (lf 95509714816837451367415836) (lf 133056612294818) (lf 3539287)) (node (lf 127005875314855) (lf 127007486173319) (lf 130307900154029) (lf 3473791)))) (node (node (node (node (lf 4764917767) (lf 86871619387416) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 58829979623499) (lf 1666395641519816786)) (node (node (lf 6493974569610265067656) (lf 15704342563) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284441139) (lf 102158438020455122562727954) (lf 8658067577)) (node (node (lf 101715094446217) (lf 15435874371) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974297) (lf 120410684874907) (lf 3359035)) (node (lf 35736342749213) (lf 1532063) (lf 127008761233574) (lf 3342691))) (node (node (node (lf 1138699) (lf 86871887822876) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 129206509461643) (lf 68727597867093)) (node (node (lf 14161191059) (lf 14631157850) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 5973385299) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 14362124374) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064422427) (lf 8389369885) (lf 3178821)) (node (lf 106113677893785) (lf 680003) (lf 1117020816129196200) (lf 3482023))) (node (node (node (lf 9887797121271134789642) (lf 10940039198) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906250925) (lf 129756131049612) (lf 1117027414004367540)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 12617996333166656897094) (lf 3408159)) (node (node (lf 8043618172539944263826) (lf 16241279077) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738222026805) (lf 12987084340327049003088) (lf 3178833)) (node (lf 1417379) (lf 56630151012359) (lf 1941613) (lf 3539321))) (node (node (node (lf 87420906365063) (lf 1425443) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783085) (lf 5436465225) (lf 136905574121656)) (node (node (lf 87421443301511) (lf 138550948364346) (lf 87421443301511) (lf 87421443301511)) (lf 101717107859607) (lf 66526426882121) (lf 3162411)) (node (node (lf 18144022454295) (lf 138555109113976) (lf 18144022454295) (lf 18144022454295)) (lf 139100906021021) (lf 958565) (lf 3473755)) (node (lf 127005875298439) (lf 1035945575462789254) (lf 1135039063399415980) (lf 86871082516496))))) (node (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 5973352521) (lf 16175169768)) (node (node (lf 113810124955787) (lf 12483584058) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783057) (lf 12396576851988690042896) (lf 14020102025498824900700)) (node (node (lf 118208171532435) (lf 12885729344) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 5973286937) (lf 3162419)) (node (lf 10551960966121102983190) (lf 139101174472861) (lf 1612345848116297798) (lf 3342685))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 99739700883462732043010058) (lf 134706483585203)) (node (node (lf 1204243) (lf 16241680498) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 120410819158163) (lf 1056833)) (node (node (lf 828750302635262088) (lf 16912449603) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297241) (lf 120410617757850) (lf 3522875)) (node (lf 2214846481) (lf 1581121) (lf 13282196222757233557544) (lf 3309929))) (node (node (node (lf 2885902347) (lf 102265050841116) (lf 2885902347) (lf 2885902347)) (lf 3020251149) (lf 1679437) (lf 139104933028083)) (node (node (lf 14161240211) (lf 16241770610) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 7852499029) (lf 3244303)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 1414162721943142426) (lf 778271) (lf 3342661)) (node (lf 352291) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 3539315))) (node (node (node (lf 918828891648401546) (lf 10603749406) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879702699) (lf 43435743043599) (lf 66528305946681)) (node (node (lf 30238650327059) (lf 105565599039546) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796967) (lf 14430126278) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860077) (lf 63229100089443) (lf 3293523)) (node (lf 98967590600866) (lf 127007486189767) (lf 13429720636300764741676) (lf 3416479)))) (node (node (node (node (lf 89070240874630) (lf 9664503824) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 15638012103) (lf 16175136944)) (node (node (lf 113811198697607) (lf 13825761358) (lf 113811198697607) (lf 113811198697607)) (lf 132503030833297) (lf 63228026200147) (lf 139104664527037)) (node (node (lf 6715326495144419672198) (lf 133053792796736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023607) (lf 51133398278171) (lf 3359031)) (node (lf 10805829787) (lf 9298023808194401697964) (lf 128108608643271) (lf 3440993))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 10994520700901422022666) (lf 129206509478091) (lf 133605831098546)) (node (node (lf 3422740499) (lf 16912769148) (lf 3422740499) (lf 3422740499)) (lf 92487031319405306755432466) (lf 133605092909203) (lf 3227907)) (node (node (lf 50031738724379) (lf 126457662455886) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 8389369947) (lf 3375425)) (node (lf 2214797329) (lf 11806492703664571351072) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 13624254603) (lf 119857237147676) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 6241787981) (lf 139104664576181)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 7852236853) (lf 16443416725) (lf 3277079)) (node (node (lf 120407060603019) (lf 128657491050586) (lf 120407060603019) (lf 120407060603019)) (lf 103916399583387) (lf 6376054863) (lf 3424585)) (node (lf 1400995) (lf 14228750536) (lf 130307900137643) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 10604027934) (lf 43432789811215) (lf 43432789811215)) (lf 11745452199) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 47830836371463) (lf 119859250413626) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828630) (lf 14430027926) (lf 3309861)) (node (node (lf 6936696433977169445004) (lf 136355146301546) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221912093) (lf 133606435250403) (lf 3424599)) (node (lf 10846928731713944436742) (lf 127007083520135) (lf 132507057873069) (lf 3383707)))) (node (node (node (node (lf 2617368583) (lf 133050571571216) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 1663051) (lf 64329148555315)) (node (node (lf 82209907429036952849072140) (lf 14631067738) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607889) (lf 63228026183699) (lf 16980476092)) (node (node (lf 84628054252200188107210772) (lf 14362001475) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023593) (lf 12765570287955625000986) (lf 3522871)) (node (lf 10671546511) (lf 1581215) (lf 127558852821190) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 16107372568) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 129206375243915) (lf 66528306159669)) (node (node (lf 5570453523) (lf 1425475) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 1089988771796639890) (lf 3326211)) (node (node (lf 50029859659787) (lf 136353267253326) (lf 50029859659787) (lf 50029859659787)) (lf 7084382990303170461848) (lf 6241820701) (lf 3506497)) (node (lf 88521357598865) (lf 869298094524989600) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 11476885643) (lf 136349911810076) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 15906480331) (lf 136905641074869)) (node (node (lf 117110136316053) (lf 119858981978166) (lf 117110136316053) (lf 117110136316053)) (lf 16443154611) (lf 48934106587159) (lf 3293467)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 6241853473) (lf 3408207)) (node (lf 434221) (lf 56630687899719) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 87420906365067) (lf 133051511095326) (lf 87420906365067) (lf 87420906365067)) (lf 35737416605713) (lf 13893157006) (lf 16712106168)) (node (node (lf 84023517546404981246148614) (lf 16107651130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107957911) (lf 5973401673) (lf 3260711)) (node (node (lf 846763051944411276) (lf 16913399932) (lf 846763051944411276) (lf 846763051944411276)) (lf 95509714830349899516968988) (lf 827491) (lf 3359067)) (node (lf 127004935774343) (lf 127008023044231) (lf 139104396091597) (lf 3506559)))) (node (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 58829979639883) (lf 1666395641519816754)) (node (node (lf 720655664502898824) (lf 15704809578) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225610018867) (lf 120410953392339) (lf 1056893)) (node (node (lf 720660063086346376) (lf 15704342595) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614297269) (lf 14698561738) (lf 3391803)) (node (lf 2214846493) (lf 1499311) (lf 1908841) (lf 3424615))) (node (node (node (lf 1006739467) (lf 10469269532) (lf 1006739467) (lf 1006739467)) (lf 8633913990596238000266) (lf 129207314768011) (lf 68727597867061)) (node (node (lf 10403111059) (lf 1425509) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 6241820755) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 126458199326806) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 106113677893777) (lf 811075) (lf 1117024664621220008) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 11678236702) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 1695823) (lf 1135041812513849524)) (node (node (lf 17044108140563) (lf 16107618358) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 12617996333166656897046) (lf 3440927)) (node (node (lf 8043618172539944263818) (lf 16643981413) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026797) (lf 12987084340327049003040) (lf 3211601)) (node (lf 1482915) (lf 56630687883271) (lf 68726792478797) (lf 3187075))) (node (node (node (lf 96216999387271) (lf 1425571) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 44535523123217) (lf 2072701)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 12282388631) (lf 66526426882073) (lf 3244331)) (node (lf 18144022454287) (lf 106115557138589) (lf 1892455) (lf 3490139)) (node (lf 6715398561535624495238) (lf 1646665) (lf 1080994218401956012) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a4bfc4ab09cd 0x260639786db8fde 0x1fbc3974983830e 0x25d42848836930b) (w 0x262609c8186930f 0x1ce24c5c08508e9 0x1f643eb47398d82 0x19ac4c7c733131b)) (q (w 0x264e2b785969323 0x1f5c4cac7d90f1d 0x6a42a38562932f 0x266e36d878a9333) (w 0x267636187ed0d35 0x1e2a4cfc7ef0fa5 0x1fbc3f649a18fde 0x1a6c4d2c78b1347))) (q (q (w 0x1c724d4c563134f 0x1af43d049ab8fde 0x1f4a3d0c58d0d7b 0x26b634d89a39346) (w 0x147a4cfc99f0e1d 0x86c2df49af8872 0x26ce01284769363 0xfcc1e78431001d)) (q (w 0x10c41e749b587ca 0x26e636086e4936f 0x1fe24ddc7f70d35 0x1b96372869b0d82) (w 0x150c0d480f11311 0x26fe1b08854937b 0x13724e0c3d108ed 0x40c27749c387a2)))) (q (q (q (w 0x271e09c8188938b 0x151c43649c98352 0xaec00749cb8a82 0x1f7c38349cd83a2) (w 0x76415686e70e0f 0x274618782ec939f 0x274e20785930b79 0x19824eac3630759)) (q (w 0xd9434449d785ba 0x62a4ecc69d0c7e 0xaf24edc1a301c2 0x26ac39749dd85a2) (w 0xd8c1d7834113bf 0x181a4f0c69f0352 0x191c31649e38bd6 0xe5c1ca885e93cb))) (q (q (w 0x27a6449800e93cf 0x1e424f5c6c30fc5 0x27b639b87918f26 0x1d6a4f7c7bd0eb1) (w 0x1aec389475b8f26 0x27c64cd85608e27 0x27ce3f287e70e61 0x3a4fac54910d9)) (q (w 0x1dda4fbc14b029e 0x1afc39249f98fde 0x1c7e3f3871e93f7 0x27ec3bf49fd8dba) (w 0x221c4fb88ee93f7 0x225e44b800e93ef 0x27dc0a88149029a 0x5364fc87e28293))))) (q (q (q (q (w 0x3a4fbc8af001d 0x221c00749ff9116 0xf1c35c8746910f 0xfc42394a018de2) (w 0x28163f9869a9407 0x1492503c43b1201 0x150c4814a09885a 0x24a404888ba9417)) (q (w 0x240ae4a0d8a86 0x1544494415d82be 0x153c435415f90d2 0x3a0afc15f0aa6) (w 0x1c3a507c15302aa 0x263c3364a118fde 0x2856508872e9427 0x1dba50bc29b0685))) (q (q (w 0x286e36f8a198fb2 0x1fbc3b54a1d89c2 0x1b7a510c7d3143f 0x220c0074a238e26) (w 0x235418789469107 0x13e44714a259206 0x1f9c3f24a2791aa 0x1afe35f86e29453)) (q (w 0x76438c87e10dd1 0xabc35987088dc7 0x224c0f346b38dda 0x224e39e83c68e33) (w 0x1bc2457c8af03cd 0x1d1c35cc1d90d72 0x148a165c3c70596 0x191c33b46f18186)))) (q (q (q (w 0x28b627284789457 0x18aa517c0c5001d 0x15bc2ea4a318c8e 0x28d63f387789467) (w 0x19ca51bc3e508ed 0x16a449f4a398c8e 0x17dc3064a3b9286 0x1a9c3518910947b)) (q (w 0x29062d6859a947f 0x21aa521c3050ced 0x153449d49f593ea 0x147a4fac9f50aa2) (w 0xd8442c4a458876 0x26143f64a4786c6 0xdcc4c2c69b0762 0x210c1b988ca9493))) (q (q (w 0x293643f800e9497 0x21aa447c88f001d 0x21ca527c5430a8e 0x294e43b8a518ace) (w 0x175a52ac54710b9 0x295e21782330bea 0x80252cc4a309d5 0x86c3074201839a)) (q (w 0x1e4c3fb4a5b842a 0x2976372818a8fef 0x297e45d84f91191 0x1762530c5ab0829) (w 0x1f0a531c25504be 0x299639087c38fb2 0xa62533c7ef0f7d 0x27cc1d74299843a)))))) (q (q (q (q (q (w 0x29ae24f83ce94d3 0x29b63e087e70e21 0x1f4a3dfc9eb0f7d 0x1aec3f449eb9356) (w 0x3a35dc7d70d16 0x1f523f4c109020e 0x277c1a14a6f9452 0x1f7c3544a71875e)) (q (w 0x76400086e714e7 0x29de319887894eb 0x242a3e0c7e70f81 0x21ea53cc96f061e) (w 0x1aa40004a7794ee 0xb423b46a98d56 0x29ee31986208d57 0x267e178899f0cdd))) (q (q (w 0x29f6186830f1071 0x29fe458830f1169 0x1a32360c6c10e4d 0x74c2b947278bba) (w 0xd0c4d587e28ae7 0x15c02c85da9503 0x2a06540868a9507 0x176a542c43908f1)) (q (w 0xeca543c05300aa 0x17ac2ea4a89861e 0x15142a388689517 0x2a3e3188690951b) (w 0x1a6634c836114e1 0x29c6318835b0d29 0x1a62548c5eb0d21 0xc3c4324699854a)))) (q (q (q (w 0x2a5615286229527 0x13a252aca55001d 0x17745474a9781f6 0x18c434a4a8f8c3a) (w 0x1eb63de87ac9533 0x2a6e34b82e10d21 0x1a4254ec2a50685 0x1f9c3d54a9f8bba)) (q (w 0x2a8626584b68f57 0x2a8e07e80f9001d 0x181a552c6c10681 0x9d43074aa78bba) (w 0x1d8e3ef87629553 0x1f7c3a84aab8e7a 0x2ab631989388ea3 0x2abe04680911499))) (q (q (w 0x1a52558c4390a51 0xc4c4884ab38ca6 0x2ade1d188b4956b 0x1e7a55cc4ab0a51) (w 0x14423a4abb8fb2 0x2afe1f283ce957b 0x13a2560c3691091 0x11ca561c02b005e)) (q (w 0x2adc4324ac587ca 0x13aa564c553158f 0x281c4824acb817e 0x282a503c5410a8a) (w 0x8842de4acd89de 0x13c2567c6070c1a 0x26d42774ad187e6 0x13ac445849f095a))))) (q (q (q (q (w 0x26d65058ac91202 0x2b26482854d158d 0xb7432f49b5936a 0x1492569c6730cf6) (w 0x151c43283f3141e 0x150448289b51116 0x282c56685451202 0x281c0438a2c936b)) (q (w 0x151c432888b0fd2 0x14a44da85451202 0x21943f48a0702aa 0x222e4da888b0a8e) (w 0x26d648485671215 0x19ca503ca8f0b89 0x2a3e2cf8a0f8c62 0x2b36182859f0cf5))) (q (q (w 0x16ea56ac2d1066d 0x16ee33986770446 0x1722445c88b1591 0x222c5054ac98f5a) (w 0x2086410800e9117 0x1b0e36187e30d19 0xf1c0008a730e79 0xa741518a748e7b)) (q (w 0x76e0ed800e853b 0x1842500ca0103b1 0xd6c34b4a0b84ea 0x22e42a788ba94e7) (w 0x2b66360834295af 0x2b6e45d85491179 0x2b76458830d1045 0x244a56fc5451171)))) (q (q (q (w 0x13aa570c69f0d4e 0x10cc2924ae38956 0x2b9e252852295cb 0x2ba633982230ced) (w 0x762575c6951195 0x266c2af46b38d66 0x38c0c34aed830e 0x1f9c36e4aef8aa2)) (q (w 0xd0c4fe818895e3 0x19b24fec363034a 0x18cc4d1c69b1346 0x2bd64d3855e95e7) (w 0x145457bca350fe1 0x1a7c2978af98d36 0x108439e4afb8a82 0x15bc3144afd8832))) (q (q (w 0x147c02c844295ff 0x288c0c54b018a46 0x284c1d74b0385de 0xcfc3114a138d4a) (w 0x1b0c3bb4b058b96 0x13942684b078a2a 0x167c31886689613 0x1822585c5970c52)) (q (w 0x16a43074b0d8526 0x2bc65788778961f 0x2c4609c85191312 0x3a4589c48b0e79) (w 0x2c4a58ac4e109ba 0x1fd434d4b138926 0x2c662cf860e962f 0xc641d9866f04ea))))))) (q (q (q (q (q (q (w 0x107c09685189637 0x157c1d5866c963b 0x2c864cd8562963f 0x2c8e03784810312) (w 0x1102592c12b030d 0x13c2593c3cf093e 0x14bc28c4b2987e2 0x2af602c8abc9657)) (q (w 0x13e43198b1f0d15 0x1adc3968754963f 0x174a3aac0010852 0x2cbe2178b2d8be2) (w 0x19240f385ef0b7d 0x288c1774b318ca2 0x2cd62f588ca9667 0x79a59bc2971169))) (q (q (w 0x16ec1688b398bde 0x231259dc67715d2 0x2cf634e8b35966a 0x26563b789950abd) (w 0x61a590cb21030d 0x166250ec0f1143a 0x2d060fa8b3f8b5a 0x2cd25a1c47d0ac5)) (q (w 0x2d1657a8b358a5e 0x210a5a3c1a31045 0x1a24299835b02ee 0x1fdc3b94b498d0e) (w 0x2d2e27087f78d36 0x1a6a5a6c6e51311 0x2d344594b4f8fe2 0xdf44214b5190be)))) (q (q (q (w 0x14bc29888cb16a7 0x2bae2978aeb16ab 0x208c5abc0dd0241 0x2d6e2978af496b3) (w 0x1a6c3f287e70fe1 0x14bc5afc68716bb 0x2d86318864d1196 0x11ec3a3c747078d)) (q (w 0x2bf437d84690e5a 0x124c2d185a103de 0x1d6426e85870b1a 0x1f643de876f0f3e) (w 0x18a43f987f50aca 0x21f445b8b610d36 0x1d661ec84bb117e 0x66c3fac1211045))) (q (q (w 0x157c2708305022a 0x1f543c6876d0cda 0x14bc34387e50fce 0x18c432684cf1196) (w 0x2cd659a855e822b 0x2d8e3f787e30d11 0x79c30181f7167d 0x165c0178598967f)) (q (w 0x193459f81e11662 0xf342b786290ca2 0x15340d18b5096cb 0x61a5a8c39910be) (w 0x2d444114b678dca 0x13ac06e81050216 0x2d4608288228217 0x2ce65748b390b75))))) (q (q (q (q (w 0x277433b4b698566 0x3045b4cb6916d7 0x2db6324862d09d6 0x2dbe2ee854116c1) (w 0xbbc2af89a10e1d 0x2dc607081a31343 0xebc4f9c9f30d19 0x22d25b9c3630362)) (q (w 0x6a44d04b7593ce 0xe4445888b514fe 0x23142f588cb0a5e 0xb5426849a18a82) (w 0x217c4d08b77857a 0x22ca4d0c29b10fe 0xe5c1ce88b516e6 0x23142f588cb0a5e))) (q (q (w 0x268407f88230626 0x30406e88b10bba 0x1a423a49a189d6 0x22d453f81a91606) (w 0xe445bb4b799162 0x208c07f885f16f2 0x37406089a10a12 0x18b414d854109d6)) (q (w 0x21fc5b688c916de 0x11ca085c8bd0216 0xd8c45949a187fa 0x279c1ce8b6d916a) (w 0x42c4d04b6f90be 0x152c0d88b448217 0x161c2cf86729343 0x1fcc3ec879f168b)))) (q (q (q (w 0x2cec3164b778d36 0x1dca5bcc87f0c92 0x3c45a547738f26 0x1fb41b186c29697) (w 0xe7434d88b51166 0x2d2c361c85f13ce 0x14bc2a588b116f7 0xf6446285eb1196)) (q (w 0x1cc0c64b7d8bba 0x4e43ac86e501de 0x22cc2ee854b10be 0x2df417282b70742) (w 0x17742a58b610c5a 0x2df611d89cc8eb3 0x232445d8a5f0eb1 0x1fb41b18b6296ff))) (q (q (w 0x2b625b1c69b116a 0x22d43fc813906c6 0xe841c9869b10be 0x139c5bc8b7e9703) (w 0x22f408588b907f6 0x1b043fc410b9182 0x2dfe34d834716f3 0x3a085c51f0215)) (q (w 0x13ac1fd80c1087a 0x136c1794b8389ce 0x145445881150b0a 0x1ddc15c80c10cd2) (w 0x1fbc00787d50e22 0x1f943f1843d0fce 0x14bc3ac86871172 0x18c420b85dd10fe)))))) (q (q (q (q (q (w 0x1924464862f0536 0x1734314864d1196 0x1d661ce885e8b0b 0x297c45e85851181) (w 0x1734314864915b6 0x28bc29145859176 0x18bc5c18585087e 0x42e08585cd10fe)) (q (w 0x1fe42c2c73b0e2d 0x22d238bc69b05de 0xb427547d59636 0xf442394b8589ce) (w 0x2d862ee8b60970f 0x2e0615b8b811165 0x2b6c5b0862d0536 0x2d8608588bd170a))) (q (q (w 0x2e2623a802908e5 0x2e2445c83d916f5 0x2d8445885dd0a5e 0x22f45c288bb15b6) (w 0x2da25b0c8c10216 0x19da5b4c64910fe 0x208c3168b69064e 0x1452f84fb0c92)) (q (w 0x2da60858b851176 0x2d825bdc3050cd5 0xe4c5b64b6196d2 0x4e456c4b698732) (w 0xe8434d885f0ff2 0xd2416988b3057a 0xa6c43f869506b6 0x42c326862d000a)))) (q (q (q (w 0x2d844658b8515b6 0x1c5a56cc8bd0216 0xe4442f8a7f01e2 0x21fc15e88b1073a) (w 0x22ec56d8b810536 0xa6c5c288c91196 0x18bc32886490c9a 0x22f456c85cd0c52)) (q (w 0xd0a56cc10b000a 0x147c56c4b6186d2 0xaf41c98b6296db 0x2b5c43f83531166) (w 0x19443268b851196 0x18a43178ae70c62 0x2b645b685cd0872 0x42e08580050bba))) (q (q (w 0x180c0f38b410579 0xd4e2b7825916fa 0x7fa56cc2f31161 0x15bc59885990602) (w 0xbfc0f48ad88603 0x78430185ad0b32 0x1f943f387110602 0x176c02780591692)) (q (w 0x374060800f06a6 0x2d941e685dd09d6 0x133c328863110fe 0x1934465862f0536) (w 0xc06085856f0c52 0x7fc21e82b9001d 0x176c2cb859907f2 0x15bc0f082591662))))) (q (q (q (q (w 0x1fac2c282f286a7 0x14bc08a868701ba 0x7a40fa88b114be 0x16b42cb859907a2) (w 0x2b6c1a9860303ce 0x177445e83011176 0x18c443f8b65079a 0x2324317829b0ca2)) (q (w 0x18a432688cb0c92 0x28ba08ac10b0ade 0x454573851f00b2 0x42c2b78b650c5e) (w 0x15bc59d410b90fe 0x232432486290c5a 0x42e43f810b167a 0x4565c283fb09cd))) (q (q (w 0xc06401808310bd 0xd4e2398b8907f9 0x23123f2c3931169 0x2b661e78a2f8bda) (w 0x2df411e410b8216 0x6a442f4b3180a6 0x2d061938822967b 0x208c45a84fb1341)) (q (w 0xd4c196832b1172 0x1a7c43f86771672 0x268645d85eb1196 0x4a40b281731085) (w 0x1a3428b819b06b6 0x1e2c3f1877b166a 0x1dac3b787ef0fb2 0xd4c45c83d909ba)))) (q (q (q (w 0x132c45d89a114be 0x1a7c29784a1099a 0x17ac2f688cb079e 0x42c24485dd118a) (w 0x217a0b2c5411182 0x2343b5c803034e 0x10f423b800f0102 0x13741e883d91172)) (q (w 0x1db459d8a5f0abe 0x1de43f787e70f16 0x1a7c29785150eee 0x18ac46285eb1196) (w 0x12a425084cb1176 0x105c2e68457079e 0x122443f854102ca 0x61a046c8c10216))) (q (q (w 0x129456c416581e2 0x236085808d117a 0x210a4d0c7f709b9 0x2b660cd819f02e2) (w 0x190c3a287890f99 0xbd433b4b35878e 0x166410b867a9673 0x8f42ed4b3b8b62)) (q (w 0x16c40fa85989693 0x2d065a088b096c7 0xfe23a0c741078d 0x165c5b2c599005e) (w 0x2e061fa859c96db 0x26c62cb89b10b39 0x11d25c5c5a90ce5 0x3c21e85db1662)))))))) (q (q (q (q (q (q (q (w 0x9c23b4b8d8ade 0x2e461fa859d171f 0x2d225c6c56f171a 0x7fc2ce4b498882) (w 0xacc5a4800307f2 0x2db42d681e70562 0x21fc5c64b498ade 0x132c3158b490bde)) (q (w 0xf3c25484a50942 0x21fc46285ef0bda 0x236046856f0216 0x16a41e784cb0ce5) (w 0x145420b83528217 0x2d263b787d90ef6 0xd1c5c6c13916dd 0x191c3484b938682))) (q (q (w 0x2d1e5a3885e972b 0x21fc00787e901f6 0x69c0d98b74972f 0x147a5cdc8031733) (w 0x2e7e45e8b9d8866 0xd4a5d0c3d109d9 0x292c45a4ba3885e 0x2e961ce88b29497)) (q (w 0x2c5457e81370a31 0x1384249848b01de 0x1fc43f3877909ba 0x1de63f987d90ede) (w 0x1a1a3f3c6310d15 0x15942c347f18c62 0x2e9e09c8518962b 0x13aa5d4c745078d)))) (q (q (q (w 0x1fa643f885f0fd2 0x19825d5c54d0d35 0x2eb6314862f05ae 0x18b24d6c9ad0cdd) (w 0x94c0f38b310c96 0x2e24303860d0b6a 0x2cc621785d908ea 0x2ebe0d181b116e9)) (q (w 0x275416687cd0c81 0x22d434587891166 0x279c5b78745073a 0x1de41e3827510be) (w 0x137423e848b0c1a 0x22fc43e88b70aba 0x14bc34f854b0cc6 0x1fbc3f1878b0e5e))) (q (q (w 0x1fcc3ec876f0fda 0x163410685a68edf 0x1e9c2b687798b0e 0xf1c3a287890f36) (w 0x1e7c3b784f709e6 0xf6434d87f30fb2 0x22dc34f81151176 0x170430988bf10fa)) (q (w 0x152c4608663088e 0xf3c4628b311172 0xc023a2c87f011a 0x208a180c1a90366) (w 0x1dbe28484eb01f6 0x1fb6462808d159d 0x2e5456747458e8a 0x2343a288cb1663))))) (q (q (q (q (w 0x2d4c4594745918a 0xf1a5d8c139025a 0x1d145cf4aab9556 0xbfc5b54745879e) (w 0x2e0c00785d90476 0x21fc2758b850182 0x2ece32485ba973f 0x2ed645983991161)) (q (w 0x200a5dbc3b11169 0x6a40d388b5052e 0xff4011811e9773 0x210c23b8aa301aa) (w 0x6c40d683011046 0x2ee442f89e7116a 0x1452551c87f0336 0x1c3c3bb82ef09ae))) (q (q (w 0x22d41d9872f0fde 0xc1417a83b51162 0x10f45518b5b0cee 0x18341a98275082e) (w 0x22ec5d9829b0c92 0x14bc046850b15b6 0xd445c988b285eb 0xeba1dac29b0452)) (q (w 0x2dbc45a870f9486 0x167c303477793ce 0x1e7c551c5871487 0xf6434d87f30fb2) (w 0x22ec5d982f51172 0x2342858adb1182 0x1e7e3c9877e85eb 0x2e54465869f05e9)))) (q (q (q (w 0x15940468b9f011a 0x1d14324862d0c52 0x2dac0ac852885eb 0x30417d8b83001e) (w 0x1fce2758b850cee 0xd440628b3916d5 0x22ca56dc5d90a52 0x1a7c5bb47598eb2)) (q (w 0x10e445c83d915ae 0x21fc3f988bb15b6 0x2de434d47f39182 0x2e543f988ca95af) (w 0x18b404682f5117a 0x1d1432486290aca 0x1d1607882ee85eb 0x1d6217ac2f50fd9))) (q (q (w 0x13423acc12d025e 0x2b5c1a147ed81aa 0x2b5e34888ca8fe7 0x17542e9805b0881) (w 0x29fc18c8b5095b7 0x19343484b51916a 0x2dde2978ad696d7 0x15825bcc0f11161)) (q (w 0x26962978bab134a 0x2bde34d8af70a2d 0x2e0e13a859f0c11 0x8f25c9c3d908d1) (w 0x22ca1a6c34d04aa 0x2b9c0948357068e 0x19a21abc29b0452 0x23245b68a5f0b3e)))))) (q (q (q (q (q (w 0x1f643908356973f 0x3c5c28b9f0fae 0x18c443f8ae7018a 0x110431486490c5e) (w 0x2caa1abc3cd00b6 0x1f8c3bf868b171a 0x1c7439287ef0f26 0x15041a883b51166)) (q (w 0xfc427343b58a5e 0x10e41da88bc8e3b 0x28cc32688cb06ae 0x105c314862f0c62) (w 0xbd4046856f0ba6 0x1a5c1da88ca86af 0xd5c1e78433117a 0xd3420b86290c62))) (q (q (w 0x15bc31785d300b6 0x21fc04682f51466 0xed62d4860686af 0x1a7c46486471195) (w 0x15bc31483570d46 0x1bc0c442f585ea 0x1dfe1a288b286af 0xafa2b8c1d30ae1)) (q (w 0x7340ff42bf83a2 0x15d60e9857483ff 0x8fa11ec1cf0479 0x734101423f839e) (w 0xaf60e882bc8407 0x2aba3ebc1d113b9 0x7441a64087810e 0x8c60e38230869b)))) (q (q (q (w 0x190a2d2c5790b49 0x1a9c4cc46438afa 0xf8e1dc83e28fdf 0x10a2215c3bb0855) (w 0xeec21344298776 0x169e2bc85a6884f 0x1902322c57d0c89 0x72415746418afa)) (q (w 0xab60e482ac855f 0x7ba155c1c90555 0x15ec2f441ef838a 0x179e2bd85e68bd3) (w 0x126224ec3bd0939 0xef424d4499877a 0x8be0e3822e8937 0xf820f8c1c503e1))) (q (q (w 0x72c2b543e18772 0x15a60e585688ad7 0x276a2b6c1cb0ad9 0x2834527487f8a8e) (w 0x276e07d8a589333 0x26224eec3e714c1 0x150459549898a9a 0x27262a389c8941b)) (q (w 0x1d524e7c1c9139d 0xeec57e47558776 0x2abe2a98b2294c3 0x2c4a57ec54116b5) (w 0x151c5904b13877a 0x29263508a489643 0x2dc24d2c5471349 0x1c59f4b238a8e))))) (q (q (q (q (w 0x1ad635a80009657 0x235bc6b70001 0x1abc00046ad8d5a 0x635880008d5f) (w 0x762358c6e703b1 0x1bac0ec46e78dd2 0x1bae37681d88dd3 0xf1a0ecc6ef03b1)) (q (w 0x1d0c1e346ed8e7e 0x10363a7840c878f 0x103234dc7f90d35 0x1ef4364440d8fb2) (w 0x1b663c986d88d93 0x1e5a368c73b0da1 0x1f7c3a446ef8fbe 0x1b2e3ef86ca8e77))) (q (q (w 0x1bf2379c7df0de5 0x1f8435646fd8fbe 0x1b9e3f086e68d5b 0x1e62376c7e10dd9) (w 0x1f44357473f8fa2 0x1ba63e886e88d5f 0x1bda3a0c7d10e81 0x1eec3b046f78f76)) (q (w 0x63dd80008e87 0xf1a375c7bb0dd5 0x1e2436b43c78f76 0x1d263c487668daf) (w 0x2ea235ac7890d69 0x1cb437d474f8f12 0x1c36396870c8df7 0x3a35bc72d0d6d)))) (q (q (q (w 0x77c00741cd839a 0x74e0e9800e83bf 0x3a0e7c1cf001d 0x77400741d183a2) (w 0x1cb642e800e83bb 0x3a3b0c89b001d 0x228c0074767914e 0x1e4e420800e8f13)) (q (w 0x3a3cbc8ab001d 0x20040074799913e 0x1e00381e6801f 0x79a005c00b03cd) (w 0xefc2b5400d801a 0x15a61df856883cf 0x79a2b5c3bf0ad9 0x15dc2b441e78aee))) (q (q (w 0x15ae2bb856a8ad3 0x26622b6c21b13a5 0x1a844ea47bb8a8a 0x5962a881648f7b) (w 0x2aba3e8c54d1621 0x1a7c57e47d9834e 0x1f862a88b4a8fbf 0x1d3a3fcc69f1349)) (q (w 0x13d626e84fd09ea 0x13f623a80531499 0x146c271818508dd 0x2c5c51a8a1913de) (w 0x12d2400cb4f140a 0x210606481d107ee 0x1d5a42ec41f1725 0x16f43074757946a))))))) (q (q (q (q (q (q (w 0x16f6300825d03c2 0x1f5a44dc12f16c1 0x15c431442f785ee 0x2c00381d0913f) (w 0x229e1b083ae9147 0x18aa455c12f1085 0x1a424ccc4b50192 0x17dc56749a58bee)) (q (w 0x16842d18a0093a7 0x2abe4ce872e93ab 0x217a57ec33d0b91 0xe844584b118742) (w 0x1c2a5a5c85f167f 0x10d42924b5b8d6a 0x19b451084de96c3 0xd8409583429443))) (q (q (w 0x2e36216835296e3 0x2e4e31584cb0c5d 0x11125d4c18910bd 0x2eae23b847300aa) (w 0x181c307825d0c01 0x1a5412f85fe9767 0x3a435b4bbb8d22 0x1ae25dec18b01de)) (q (w 0x53428c4bbf86e2 0xda4299812f0d1a 0xf6c1e9873c829b 0x2f061fa8a4c8a67) (w 0xeca5e1c5650b89 0x27cc1d84bc5955e 0x270e24489c293e7 0x29325e3c6b70ed1)))) (q (q (q (w 0x2f26005800d000e 0xa6c5e5c4890c59 0x177413a89f2979b 0x27ce2d486070c1e) (w 0x2de64f3839316f1 0x2f3e27883f71499 0x148a5e8c6071189 0x2f560948bd38912)) (q (w 0x29825ebc3991165 0x145c28c8bd9892e 0x2d743454bdb8a96 0x2f7e2ee868697bb) (w 0x28825f0c739075d 0x2d9c42f4a2181ca 0xcac1988bc897c7 0x2f9e55783ae97cb))) (q (q (w 0x1a345f4c5dd0c19 0x2d3c5248a2904ea 0x2fae4f7846e9493 0x15400183fd08ed) (w 0x2fbe30c868a97db 0x26c43cd83d109e9 0x1dcc30e85650ad2 0x15fc5a789bb0f82)) (q (w 0x210c267817289eb 0x4a45d8812d0d2a 0x2fce265869497e3 0x180a5fac18710bd) (w 0x174c5fbc5db04b2 0x2d4418c87f497f3 0x13ba3fac8b5060a 0x39426f4bfb81ba))))) (q (q (q (q (w 0x28861898a2097fb 0x2b6a5ffc6b70f51 0x1d3c3db4c018bd6 0x30161288c038bce) (w 0x301e37387a50b49 0x2702604c0551499 0x2932605c4e100d2 0x30362758b85017e)) (q (w 0x303e28f852300b2 0x40408f4c11893e 0x293415280331162 0x4060a8814f1166) (w 0x147455e8b891499 0x30560788bb49827 0x293260bc38702e5 0x2f2260cc15502a6))) (q (q (w 0x1a542f98c1b85b2 0x194c57486770d22 0x1adc3a683e0983b 0x30863298bba983f) (w 0x1492611c1290a45 0x5945a04c258252 0x309e32986909683 0x1224614c4170a3d)) (q (w 0x2fe621c8bf89857 0x13aa1a7c34f0479 0x18c433b4c2d8912 0x13aa618c305185f) (w 0x18cc56b4c3385fa 0xb8434b4ad78c62 0x30de170865c986b 0x19a261cc02909e1)))) (q (q (q (w 0x1dec4c68a439486 0x30dc34b4c3b8a2a 0x12242734c378d22 0x30fe2fb8606987b) (w 0x1d3c0f383d709b9 0x18a40ec86ef0912 0x8ac2b283150d62 0xe1c2e485c5116a)) (q (w 0x1a5442185dd1166 0x14b42988b7715d6 0x231c43e88b7117e 0x15c42bf85a49883) (w 0x122437686290f4a 0x157428a840908f6 0xf3c25d864d1882 0x19a42cf8213187e))) (q (q (w 0x263451a87ab0f22 0x2d3c4dd89a31432 0x22fc461841f140a 0x231c45e88b9116e) (w 0xe2c11e85d49883 0x1a5c421862516aa 0x30ea621c53116ee 0x15bc5674c3b882e)) (q (w 0x310c61d4c45811a 0x311456d85d3086e 0x310404682f50912 0x22ec46388bd1192) (w 0x137409d85329883 0x18a414d84890686 0xf3c11685651726 0x22cc1ad85c90b8a)))))) (q (q (q (q (q (w 0x2bac34a85dd0bee 0x22fc29684c716ee 0x107c318887d116e 0x171412485e88a67) (w 0x1ed4623c5cb188b 0x11ec31487410aca 0x1574244848b08fa 0x1eac3c885330a2a)) (q (w 0x26ec3608a19146a 0x107c34d8a05169e 0x18c446588b7117e 0x14cc54888c28a67) (w 0x22e445d8c410c62 0x310646388cb117a 0x18a4624c5dd1785 0xf3c32684a116ee))) (q (q (w 0x19343144c4b987e 0x17dc2e283cf0aca 0x145424486070bba 0x1eac334859f1896) (w 0x28145a7898d146a 0x16b43034c4b883e 0x1a5c327838b1792 0x14c442185f716ee)) (q (w 0x6c418c8be0989b 0x171445a88230f62 0xd6c1c3856501aa 0x1a5431484d10bba) (w 0xf3c32684a116ee 0x1ec62988843189a 0x18342d6825b1791 0x126a5f0c6930c0e)))) (q (q (q (w 0x11f423d8c4f9556 0x145428c855d016a 0x17143d7879f0f22 0x312c4634c518bba) (w 0x189421b85d29897 0x2a4221bcb771886 0x30ec2e94c438c4a 0x12841e784371886)) (q (w 0x230c04682f50912 0x10de46388c91896 0x107c25087b1113d 0x2a442fb88c3079e) (w 0xb4c5f0489f96ee 0x15c420f8c510d26 0x18a431688c30aca 0xf3c25d84a105ea))) (q (q (w 0x10dc318889f134a 0x22fc4628c4109a6 0x22f445c88c9116e 0x1a5a21bc8c71196) (w 0x2b435b489f96aa 0x107c2e4851b008e 0xf6c296874716ab 0x137426f851507a6)) (q (w 0x2d3c50c8a350f56 0x230c25d841f140a 0x17742fb85eb079e 0x2f8643e88b7117e) (w 0xc1418c8b5909bd 0x22d450289a31432 0x1a5c42184cf070e 0x14c45bb8c3715ae))))) (q (q (q (q (w 0x23242488be10c26 0x107c57c4b599172 0x1454230855c95f3 0x286451a879109ba) (w 0x2f865028b4f1376 0x22ec24888c516b2 0x641f14b599172 0x268c1c387f487c7)) (q (w 0x30dc56b8697099e 0x7a42cc4c3b96ee 0xa9433789d10b3e 0x22c453f88b51166) (w 0x217c1d089e7073a 0x312e039873c9883 0x11a4237847d0086 0x19a42cf859707a2))) (q (q (w 0x2fc428d84970c2a 0xf3c2b388c11882 0x17742fb85c50b92 0x107c43e88b7117e) (w 0x314630985c10aea 0x210c46486131875 0x31444614c3b8a62 0x1eac3ad8c3b0bd6)) (q (w 0x26ec2c2898d146a 0x232434d8a05169e 0x22e4462852b0a5a 0x84c2d24c3b96b2) (w 0x268c629c66918a3 0x26342b3861518ab 0x1ed46238c57940a 0x123c37687410f4a)))) (q (q (q (w 0x2d3c3d5841f15f2 0x163c5a884ee98b3 0xa5c2cf8c410cde 0x18343038acf1772) (w 0x200c62c88c30bd6 0x157423e847b0902 0x2bd42c2898d0f22 0x22fc34d8a051376)) (q (w 0x232446288cb116e 0x22cc15288b09883 0x30ec6204c5b8742 0x2d6646588b916b2) (w 0x230c20f85670b89 0x2f8261dc5dd0bd6 0x2d6421b4c418922 0xebc45a4437917a))) (q (q (w 0xd6c1c387f516b3 0x2ddc61b8697099e 0x317629888431192 0x11ac234856707c5) (w 0x17ac461841f0b8a 0x1d6c62e85dd118a 0x2d3c4dd87390f56 0x1bb43a586130d36)) (q (w 0x22fc29685570aaa 0x13e42828a5f116e 0x13aa62fc8c90a02 0xe1c34b4c6181fe) (w 0x67c0d48843116a 0x4a4034819898c7 0x12241e8851708da 0x217c07f8c6109de))))))))) (q (q (q (q (q (q (q (q (w 0x2fc442f4c6598c6 0x2be428c848918c2 0x17ac1e788c3083e 0xb8c3494c678bee) (w 0xec41d9835b0fea 0xa5c1478bc9116a 0x18344018275052a 0x3192171c5610902)) (q (w 0x319c17187f58ab6 0x142441188b9118a 0x2d3c51a869b0e72 0x31964dd87910eb6) (w 0x3192633cbb10d2d 0x297c45e88b918be 0x5fc42f4c5f9192 0x11ac2b0817f98c2))) (q (q (w 0x1d6c3c884890a32 0x2d3c4dd8af9146a 0x1fd42b04c65883e 0x26ec51a875b0f22) (w 0x105c28a47f5969e 0x1224635c5d318d3 0x1462636c2f50ade 0x17143d7879f17e2)) (q (w 0x18a4630856510be 0xf3c20f864d0942 0x177404685f71186 0x1e442ad82e28f5f) (w 0x1a6c4dd87f50e72 0x22e428488230f5e 0x232452f88bd118a 0x1ebe4658c5f118e)))) (q (q (q (w 0x1fb632684a10fd9 0x30fc5a882250249 0x2f241ad83af060a 0x22d41c58b770c9e) (w 0x210c2fb8697070e 0x1fb41e78aaf0a62 0x155c2988843118a 0x208c62f88c70f5e)) (q (w 0x232421b8a5f0a12 0x13c221bc8cb117a 0x1ae43dc47af8912 0x210c1c486928feb) (w 0x22d433481ad0c62 0xa3c14b859f1792 0x200c3068607052a 0x1e444c6855d0902))) (q (q (w 0x232c4dd8a0515ea 0x2fc65d7855e955f 0x2f2261fcc6d159d 0x2c1428d4c5f851e) (w 0x11a43a583e298db 0x14142aa86ed08d6 0x31c60d8882298df 0x157423e847b18b1)) (q (w 0x31ce0d883ae98b3 0x12e263acb791169 0x31de27784e70186 0x2b6c2b98c7987d6) (w 0x10dc2f583c90796 0x2dea63dca5f1196 0x22d430483b70b3e 0xd6c5b781a91772))))) (q (q (q (q (w 0x18cc343868b0bba 0x28144c6861318f6 0x2dee4648b4f1452 0x179a171c5eb05c5) (w 0x31ee343868b04a2 0x1ed417188cb0c66 0x2dec2b0847b0e82 0x231422f88b7117e)) (q (w 0x2d3c514869b0e72 0x2324280850514be 0x545ed42e39186 0x217c0968b670312) (w 0x200c0dd81b71086 0x22fc0cd85610902 0x1ed42f341b790fa 0x2f6e2d5859696f7))) (q (q (w 0x1cc35b4c7d87d6 0x217c1e8813708de 0x21f445b8c6109ce 0x1e7c20f85190eb6) (w 0x2be424b84891376 0xb8c632847b0e8e 0x14042848823036e 0x22dc45f8a5f0a0a)) (q (w 0x1e443cf86bf0a16 0x2aba0dbc8c91376 0x2a9a171c8cb0bd6 0x19a43438aa78b3e) (w 0x26341718633155f 0xb8e5a78a29140a 0xb2410985e103b1 0x1d3c33486870d16)))) (q (q (q (w 0x3164247863315e6 0x11ec17188c315f2 0x28a40db855d08fa 0x28145a78791131a) (w 0x21f445b88bf1376 0x31e20dbc8c51192 0x2e0c1d942e38796 0x22cc1cc8a7f0cd6)) (q (w 0x13aa5c1c8b506c6 0x6e45254c5981ba 0x4140ff4a4b836a 0x230c20f8c6e98f3) (w 0x22dc45f85eb1876 0x14bc465852b0a5a 0x1bc4e44c7f89f2 0x22cc401885f116a))) (q (q (w 0x227c0dd81b5037a 0x210c29788cb18ba 0x208c2ab8a5f0a62 0x1eac63f88c90a12) (w 0x2d3c35f875b0e72 0x232430989bb0d36 0x208a0dec8c5036e 0x200c0dd81bf0faa)) (q (w 0x10dc0cd85630902 0x30ec2ba88c118fa 0x184c285845f0bd6 0x23244dd87911196) (w 0x30ee1e58c368fab 0x232c0cd8c5d886e 0x200c0dd8c5c98ff 0x117c63f85630902)))))) (q (q (q (q (q (w 0x2c6c59b4c5d9196 0x12044018b1b8c1a 0x31744118baf0ac6 0x1e44309850b0faa) (w 0x230a3eac8c91376 0x22dc2ee85eb16aa 0x2c6c4114b3790fa 0x158c24088030376)) (q (w 0x2cdc61d84370336 0x13741ed83d30e8e 0x1f5445d849109be 0x1e4439c898d0f56) (w 0x28145a787730f3e 0x22dc45f89bb0d36 0x2324309850b08be 0x14c4421852b0a5a))) (q (q (w 0x23140db852f1196 0xfac2cb41b7837a 0x1f5608284ee837b 0x145c3498bb110bd) (w 0x13bc244862501fe 0xfac2774b1b89ce 0x2d561e48ada966f 0x217c09987650935)) (q (w 0x11ec6308519078e 0x2d3c6328489146a 0x22dc45f841f15f2 0x31762b78c7c9877) (w 0xedc19783291791 0x1b0c5dc81a9116a 0x2d424d4c658336 0x118457d8a0d18ff)))) (q (q (q (w 0x1d943cd856b0b0e 0x158423d83c70e9e 0x1a34332835b18ca 0x28d451487910d0e) (w 0x28145a789bb1576 0x17bc2ee88b7117e 0x317446085eb1196 0x208c61d88c3011a)) (q (w 0x141427c85010a12 0x103c3034c65918e 0xf2456d8b1b1903 0x232c285819b086e) (w 0x2f2432786909637 0x181c4018221051e 0x2c6c2b084810c1a 0x2d3c4dd8a350f22))) (q (q (w 0x30ec46188c708be 0x13e428085091046 0x297c4628c650a0a 0x2c6e46588c9036e) (w 0x2ee442f80ff09dd 0x320e61f8c810c1a 0xec4104837103b1 0x22d416085890766)) (q (w 0xa5c4608bc90ad6 0x167c2db879b051e 0x1d3c4018c5d04ea 0x120461f860d0c0e) (w 0x1e44641856108f6 0x26ec39c8abb146a 0x22fc34d8a05169e 0x230c463887d116e))))) (q (q (q (q (w 0x140428488231876 0x2314632850509f2 0x2c6c46481b714be 0x30ee62e808c9637) (w 0x30fe5068c7f0a29 0xf8e23583e308d1 0x183a632c3f71389 0x321645a8c7f852e)) (q (w 0x167c2d181d906e2 0x30fc2b584610b0e 0x1d3c40187650f36 0x18f423d8481078e) (w 0x1a1c346855d0c7e 0x2aec51a8a290f22 0xffc5028b4f1376 0x30ec04688cb1182))) (q (q (w 0x22dc45f85c10bd6 0x177426988c710fa 0x1a1c2fb88ca987f 0x177425d84c1079e) (w 0x208c0bf846e990f 0x31f44608baf0b02 0x313c2608c870cd2 0x2d42b2847d08f6)) (q (w 0x1e4428c85c50aba 0x28d43d58a290eb6 0x26ec57a8489131a 0x107c57c8a05169e) (w 0x22fc2ee8c3f1186 0x2b720bfc4d3116e 0x22d43378c830742 0x2ee414b859f10be)))) (q (q (q (w 0x200c464860d0c0e 0x28d43c8855d0902 0x2d3c4dd8af5131a 0x23140bf88c7140a) (w 0x30fe46481b71636 0x11ec62784c11485 0x14642ae80b508fa 0x26ec4c68a350f22)) (q (w 0x107c57c8a05169e 0x134c0bf8c3f1186 0x6dc46488b7117e 0x2eb20bfc8c51636) (w 0x1042374c3f8ade 0x6c53086a90a32 0x1e6c2b584e10b1a 0x157423d874f1126))) (q (q (w 0x2aec51a875b0f22 0x28145a789bb1432 0xf645f0848b0926 0xffc61f88c11907) (w 0x17042f5808d0796 0x231c43e88b7117e 0x2f8424488c5036e 0x321e58d817f1176)) (q (w 0xf6c270801508dd 0x11f423d8b131913 0x14642e4855d008e 0x28d43d5875b0f22) (w 0x28145a789bb1432 0x177464388c3083e 0x22ec5f0887d117e 0x2302643cb1b02fe))))))) (q (q (q (q (q (q (w 0xffc56d8c830ade 0x22fc2e082f50792 0x142c22f887d116e 0x320e5f08489118e) (w 0x11bc2e583d903cd 0x32243548041008e 0x11ec3a788930f36 0x1e4428c855d08fa)) (q (w 0x286451a87ab0eb6 0x107c5028b4f1376 0x122c6438c831186 0x5fc45d8be10926) (w 0x6dc43e88b7117e 0x31845f1417f9636 0x2c6e244850f0162 0x217c0da80ff0331))) (q (q (w 0x2c6c28d81290266 0xf7403480430d6e 0x1724637846908d6 0x26ec51a87ab0eb6) (w 0x17ac461841f169e 0x232c43e85dd118a 0x13e429888430a5e 0x14143a385550aae)) (q (w 0x14ac29688b7117e 0x174a58dc5091046 0x4ec1564be18ade 0x76412183450682) (w 0xebc1d88315061e 0x81434d87390d82 0xe2445988b51792 0x227c1ad838b070e)))) (q (q (q (w 0x210c43e8b1b0d2e 0x155c29788cb0a62 0x1c243a781b714be 0x22fc4648505078e) (w 0x5fc295852d116e 0x19bc16686429637 0x320e250862897c7 0x17142b28c7d0f61)) (q (w 0x177461d88c3083e 0x166a3d8c52f1196 0x29fc1f58c3b83ea 0x2f244d183cf0b5a) (w 0xe1c1c486310c9a 0x1ec434b8b770716 0x14c44218b4f0f56 0x232429788cb189a))) (q (q (w 0x231458d81b7118e 0x193464147b182fe 0x2f8e5f186689907 0x1a54167838716b1) (w 0x232c4d186310c86 0x4925acc69b0e72 0xc6441181bb0072 0x2d4618288b516a2)) (q (w 0x6fc14b8387076d 0x200c5ac830516a2 0x160423484810ab2 0xffc1e387cb17c6) (w 0x107c2e28c83079e 0x17ac2fb88c30ae2 0x231c45b88bf0bba 0x14c4421852b0a5a))))) (q (q (q (q (w 0x28144c6852f1196 0x26ec3ad8b4f0f56 0x2d444014b599182 0x23240cd81b3086e) (w 0x282c1d84437916a 0x268c334859f086e 0xd6c1c38631116a 0x26345ac869716ee)) (q (w 0x1ec434d8a050e72 0x142c464845f118a 0x14bc46585311086 0x10de58d81b702fe) (w 0x1d3c1ff8533173d 0x17142b281e70f36 0x17742f588c3083e 0x14b422f88b7117e))) (q (q (w 0x231c29788cb0a56 0x10dc45d88c51182 0x26340db817f1636 0x14ce5a787ab140a) (w 0x16b453f8c811875 0x19345e489a3079e 0xe2c1c383890c62 0x210c299869716ee)) (q (w 0x232c4638c4d0a62 0x2c6c46288c10a5e 0x6de46481b702fe 0x17742f585c91185) (w 0x227c1ad877e8a67 0x2c4c02185330d2e 0x3224234846f08fa 0x1d6c26e850d0a1e)))) (q (q (q (w 0x26ec3608a190f56 0xf6434d8a05169e 0x10dc45d88c5036e 0x232c296887d117e) (w 0x5fe58d817f0a5e 0x18aa0dbc3eb0b35 0x17dc58044378c9e 0x117c3d8c5eb0eff)) (q (w 0x4c17581ee9417 0x11b42c5866f0416 0xf1c23e85a1081a 0x2aec45b88bf0dee) (w 0xdc463a4013931a 0x1684164874f03b2 0x2bcc33486890426 0x4c3b2849d0c66))) (q (q (w 0x177450588cb0a72 0x22f443e88b7117e 0x1d6c5a78a29131a 0x2c425f84891376) (w 0x281450c84dd09c2 0x112c23441ef87b2 0x18c4521420b889e 0x1ada175c8c90d22)) (q (w 0x11b42348045002a 0x232c3198a42881b 0x4c3b2849d05d6 0x12fc05881ef0416) (w 0x26343ad84dd09c2 0xf6450289bb1432 0x297c45d817f1192 0x84c32189a28027)))))) (q (q (q (q (q (w 0x1f345f185a503aa 0x2634376874f0f4a 0x2f0c2cb41d5940a 0x7be2d583d108c2) (w 0x12ec25f83cf09ba 0x230445b88bf03aa 0x2d3c3d58a051432 0xdbc18b81d88c87)) (q (w 0x2f241d883b30582 0x9d414b8295116a 0x171a1b7c87d117e 0x9ec12183410c2e) (w 0x22cc45a83b1062e 0x1a541ad83790702 0x19a43378bc90c62 0xdbc307859f0b5a))) (q (q (w 0x1d3c38187850a7e 0x22dc45f86ed0e82 0x165a1b7c67f1006 0xf3c26e85ab07a2) (w 0xdbc30bc4bb097e 0x230c32186130aea 0x19fc2fc85eb0bee 0x1a6c36087391182)) (q (w 0x1eac502898d1432 0x264a1b7c5dd169e 0x16ac5d98c3f1386 0x1272321c3c90796) (w 0x1bde26e84e10162 0x23446185c508c2 0x230446381e70c86 0x314c57946438bba)))) (q (q (q (w 0x1e6c3b186430c66 0x1bb43a788930f4a 0x15641b788cb0a6a 0x22fc23e847b0902) (w 0x22ec0bf88c9116e 0x263450c801314be 0xdbe5a787ab140a 0xffc1e784a51415)) (q (w 0x19fc45b88bf03aa 0x2d2a321c8c70bee 0x1ad44e1c0eb01d2 0x15943d385c50846) (w 0xf4410985970b4a 0x268c33485ab003a 0x131c1e784df09ba 0x190c25d83c3097e))) (q (q (w 0x2864460887d116e 0x2d3c3d58a05131a 0x17ac46185f70bba 0x67c0d68b748b4b) (w 0x138424a840c8c87 0x1e1c3a083d309ba 0x15d430b853f0f0a 0x22dc45f85a50c26)) (q (w 0x286446088bd10fa 0x17ac33f875b140a 0x1e442b186430bee 0x167c5f145a59376) (w 0x79c37785970f92 0x315a30bc5651182 0x6623c3c49517fe 0x6060c0885f028e))))) (q (q (q (q (w 0x185c3c384df01ba 0x17141e880690086 0x82c2358c890a66 0x16941e083c50896) (w 0x17ac46186431086 0x22f443e88b70cfe 0x1eac502898d1432 0x66c2ee875b169e)) (q (w 0xf164dd87910ac6 0x2c424e840d0ed1 0x17122d2c4dd09c2 0x2c2c2b788c31852) (w 0x1eac502898d0912 0xf4446388bd169e 0x2342d589928f0f 0x230c21185c49417))) (q (q (w 0x137c4e186b71416 0x1d1c3cd81e70f0e 0xf441e983db0e9e 0x22dc45f88c70b4a) (w 0x281450c88c110fa 0x26ec3ad8b4f0f56 0x2ee45b74a438bba 0xeac45a83b71617)) (q (w 0x2bcc344830506b6 0x14e429a8a430c66 0x158c0cd83c51196 0x22ec0bf88c906de) (w 0x2d3c514801314be 0xdbe2ee89bb0f22 0x118450585c51185 0x1d8c0f386f707a2)))) (q (q (q (w 0x11f43a788930f36 0x177446088b7117e 0xf4c2d243c5918e 0x1a141d84a4388fa) (w 0x9d414b8669116a 0x200c303860d0b3e 0x1a6c39c84810ab2 0x315258dca05131a)) (q (w 0x6025a5ca05131a 0x60606e819b00d2 0x1ada5a8c1470a49 0x2f8446184231386) (w 0x137c0c0846b082e 0x158c5a586810f0e 0x1bdc42183db1636 0x1e6c3b1853d03ce))) (q (q (w 0x1d1c44981d50f4a 0x230445f86ed0e9e 0x290c45e88c70f22 0x281450c89bb0eb6) (w 0x137a521c8b710fa 0xf440c086170f0e 0x82c421856308d6 0x14ec22a844f0896)) (q (w 0x230445e8a430a72 0x1d6c502898d1432 0x2d2a30bc9bb0f22 0x11b23c3c6ed0f4a) (w 0xf4c2b184e10302 0x18cc421878708fa 0xbac465853d0a72 0x232445b88bf0c2e)))))))) (q (q (q (q (q (q (w 0x297c45d817f117a 0x28144c68a190026 0xdbc4dd87910eb6 0x166c10a8bc887a7) (w 0x167c304838b0712 0x1374334869707a2 0x12fc26388431196 0xdbc1e985370a6a)) (q (w 0x23245028a19131a 0x4c4608a5f1176 0x16b464089928027 0x19342198bc9079e) (w 0x28cc5f0825505c2 0xdbe2f586970d22 0xf4e0a7843f0a49 0xf1a30bcaab0ded))) (q (q (w 0x12243b282f507fe 0x22dc45f84dd0dee 0x129417a4a43918e 0x51c2914b1b879e) (w 0x19b25bbc85f16b3 0x2dba5e1c66918a2 0x1e945e14be38352 0xe245e44bff8dda)) (q (w 0x1d043c2853e9877 0x30fe24486288f0b 0x314630e85650b2d 0x1262009c0131189) (w 0x314e30f861d016e 0x31562558c5d05e9 0x147c291843f1819 0x17b421985d298af)))) (q (q (q (w 0xfdc561859a98eb 0x148c21f814b149a 0x304461b4ac38a3e 0x17b45354c878bd6) (w 0x2932561c6071586 0x147c29284ad029e 0x15d42cb83f71917 0x101423484171586)) (q (w 0x19a41ff847d0b3e 0x22fc30986330f0e 0x1d6c502898d116e 0x30323c3c57f1376) (w 0x2b0e28f8523086a 0x231c2558c551602 0x4c464845f0f0e 0x14d429c817f117a))) (q (q (w 0xec23c3c53d1086 0x7641b88689049e 0x15644018c85062a 0x321643e88bf0902) (w 0x11b423480450855 0x314c2c085670857 0x224c3a98763190a 0x168c2d087410e9e)) (q (w 0x2bcc31986690b3e 0x1a6c39c88b7117e 0x28a4502898d0f86 0x14e44dd875b169e) (w 0x12ac6074c858a6a 0x1e1c64288c0981f 0x303c46384d31192 0x23140bf88bd0026))))) (q (q (q (q (w 0xfb401a80308f0f 0x217c60c810900fa 0x200c2c6818903d2 0x158c240846108c6) (w 0x14943c281290c86 0x171431a84170836 0x31f446085670c3a 0x122424f83cf07fe)) (q (w 0x17dc46185751602 0x22fc17585dd0bd6 0x4c464845f116e 0x1f0c55d869b1372) (w 0x2d3c3d58a05131a 0x1e1c46589bb0f22 0x2314309817f117a 0x22f460788c68063))) (q (q (w 0x4240818b46806b 0xc401a4787972e 0x322a018c17f0026 0x2304637841718ca) (w 0x140426988b7117e 0x293201ac5091046 0x315c4e28b47895a 0x40c6454b97887e)) (q (w 0x10ac1e884ef172e 0x155401a85671186 0x22dc45f87410ea6 0x142441185050a02) (w 0x14f44218539117a 0x26ec3e1875b18a6 0x18cc4498763140a 0x134c45b88bf0a72)))) (q (q (q (w 0xf3a01ac5010a0a 0x30dc2ba85f718fa 0x3fc5fa4c6f990e 0x31bc4624bf581ba) (w 0xd446588c11822 0x4c30988c90062 0x148a642c17f117a 0x132c12a843f069e)) (q (w 0x30dc34b85d30baa 0x232c46285eb1522 0x13ba1a7c57f0ae6 0x19945fa858707a2) (w 0x1224292861d0252 0x17dc2e28b01082e 0x23246088c370bba 0x22f446185670c26))) (q (q (w 0x1f0c55d869b1372 0x23145a787ab140a 0xd44658c85069e 0x22f4009845f0c26) (w 0x1424411855702fe 0x303c46388c90062 0x4e0bf88bd0026 0xeda018c5ad18bd)) (q (w 0xd61ad88b5052e 0x18cc3458b1f060a 0xdf4459434f95e6 0x18c435b8695045a) (w 0x22dc45f8bff0e8e 0x16ac628437d90fa 0xdf425d8635079e 0x118446085c91386)))))) (q (q (q (q (q (w 0x137c1e883d907b6 0x2c04421848909ba 0x17ac2fb88c30c86 0xd3c46582eb0bba) (w 0x11f423d84811006 0x28a43c8819b0aba 0x28643e1898d0f56 0x28145a789bb15ea)) (q (w 0x5fc45e88c908be 0xd3e00988c51176 0xb2410983ff180d 0x19a43368b9f04a2) (w 0x21f445f86870d16 0x2c6a1bec8c11192 0x282c2d58be10866 0x18f452149c39326))) (q (q (w 0x15bc4e1837d07a2 0x231c45d88bd1192 0x1ae21bec8c51182 0x84c3d485e10592) (w 0x2d2c343868b0cd2 0x28a4502898d1346 0xc5c45a49c3969e 0x18342cf82970cde)) (q (w 0x17142f081d90c0e 0x1d8c0f386f708c2 0xf143a788930f36 0x230c4e1863f0c7a) (w 0x21f445b88bf06fa 0x22ec0bf88c908be 0x263450c834f118a 0x2d3c51487ab140a)))) (q (q (q (w 0x1204401847b08fa 0x4c4dd87910aba 0xc141d5803483cf 0x2d3c51489a30d16) (w 0x18f430b40358336 0x22fc0f383d9006a 0x22ec0bf88c9116e 0x286457a834f118a)) (q (w 0x200c23d847d140a 0x26ec3c8855d0902 0x2c4453f41e78026 0x167c3078c7f1772) (w 0x26344d1866906fb 0x17740f749c3940a 0x269434884dd079e 0x230c4e186310982))) (q (q (w 0x23040ea836f0976 0x2bd446388b7117e 0x2d3c3d58a051432 0x1204401847b08fa) (w 0x232c4dd87910aba 0x30a423741d5918a 0x122432188430302 0x7541ec84dd09c2)) (q (w 0x1d6c5028a1915ea 0x22ec1a781e71376 0x4c0bf88bd1192 0x19a41be866c83ab) (w 0x3143c38bce83cf 0x2c0428f8523086a 0xd3e2558c5503df 0x18b41a78c570ae1))))) (q (q (q (q (w 0x18cc46384ab0c52 0xd657a80350c62 0xbaa1a7cc1118dd 0x1874244836f8efe) (w 0x167c4f188c30ace 0x26343e188c90cd2 0x184c1a788c1140a 0x14940b5810086fb)) (q (w 0x190c31184171086 0x177424484ad0b8a 0x66c175836f0d2a 0x159c4618baf1046) (w 0xdf43188a911186 0x1f0c309834f1182 0x2d3c3d58a05131a 0x18b40f785708203))) (q (q (w 0x270c3188a910c52 0x232c08088c70956 0x15742408803006a 0x23144dd8af50f22) (w 0x75400988c908be 0x157a01ac17f117a 0x2a02080c3af13da 0x210c4598369054a)) (q (w 0x14a4094814f02b2 0x2934082843f1162 0x208c3b784eb170a 0x314a0acc6330a12) (w 0x1d8c2b48c7b0f7e 0x1d3c449879b0f6e 0x7fc01d841483ab 0x2714277859b020a)))) (q (q (q (w 0x111c1e783eb0b56 0x17040ac849f03aa 0x13e428288b7117e 0x142441188bd0a02) (w 0x2e0a01dc57f0c66 0x1ce4319860d052e 0x200c502898d0d36 0x170c1f1855b0902)) (q (w 0x224c3a5876318a6 0x1a2c2ee85df0dda 0x1f0c514875b0d0e 0x230c5028b4f1376) (w 0x22dc45f857f0076 0x18cc28084f90a0a 0xfb45cb403b918e 0x5642568b27149a))) (q (q (w 0x10fc21985091046 0x1a1c2ee845f0ba6 0x2aac62941598c66 0x230c2b385df03ab) (w 0x1f0c514868702b2 0x23042b98a05169e 0x22fc46386330076 0x13e428288bd116e)) (w 0x297c0098c0f0a02 0x232401a817f117a 0x27 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,74962292930447249131683919),(24,72846377854950238275879057),(26,9150368757270153199695),(67,113810124980367),(70,1094505017351143598),(128,316941063208415556227702390816),(133,9187564043225307644104),(138,1035946125889749192),(164,707150362641645626),(166,316950432973840415854866948125),(174,981886983952629915),(175,117661569892447),(178,10551929453568162258970),(191,9150368757270153224271),(192,8080457616933823635471),(219,1044962121573015718),(222,1044962122311327945),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,503637179181652529255754080857739783372866),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,7626782750665586918241693273358369),(248,1324114368224616454),(255,819750800968704134),(256,1035923583082487942),(257,1035927981128999046),(261,12322848430735546228806),(279,1342104577746755594),(280,1342130966025822218),(286,837765199746654346),(287,1053944578930204810),(332,7084382987553988771984),(334,16616688732438838669006218255830958086),(341,11289668611578937106450),(342,11289920813158069854226),(343,11289920815357093109778),(350,837769598330101906),(351,1089973376486105234),(357,16617053857906804222971012032785301525),(369,1089998118048161993),(378,1094503916161794222),(379,837771247530205330),(384,932340789974409249),(422,851278747542053002),(423,626472622208528152301699522734),(425,1035945575932575944),(427,86441664446133808216096785),(474,136905372827879),(482,2219309479973021544785697662579515550937730798641958477900),(483,14794739153262386675778),(489,129207314391179),(496,12027736546106405347334),(518,67963555842068352477073370509482319890),(531,12175256455500821782538),(532,12175328513094859710474),(533,6775141880085588885621298107613254),(539,1139544311555596466),(588,12470404365078758055954),(589,12470512451469814947858),(590,12470512453668838203410),(634,1520415186962817106571511853606216649854713179204422828098),(638,7637861869309471637638),(665,109417121813123051345756202),(692,194620672491619),(693,194621209395299),(694,136355079839911),(696,15705358563),(697,16242229475),(698,16242262243),(706,3547447),(722,31243321877580584061201579937868077580969868541986),(723,1621361843598065704),(733,1121530463741853896),(734,623996742093045890855978238152),(755,1639370194860736556),(756,1639378441399271468),(779,3813582614325309221811945441273082303073534018),(800,13724918087124272185396),(801,11677212701),(802,13724936103172250435636),(844,2332712332674627857776404397793306),(845,28992077918),(852,14351864145614343323654),(853,113809588076679),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,13909421561056567459900),(862,3481959),(863,3514655),(864,3547451),(865,52592996082728572103131166),(868,3481873),(869,3186967),(872,3547417),(875,3318043),(876,3514653),(877,3383583),(881,11548112178695171801122),(882,19261292638),(883,14499591230488700059682),(884,14647165183078376472610),(885,14794739135668052885538),(886,14499591248083033849922),(887,3187043),(888,120406859243667),(889,3186983),(891,6937420966373282454330931436748870),(893,3350823),(894,3186987),(899,3186995),(902,3350835),(903,96723253146667723518345248),(905,3449143),(907,4722789852024635015190),(908,963869287847886934),(910,127008023134415),(911,3416379),(915,14020592919508079575100),(918,711649014735487006),(924,3547457),(925,3187015),(926,2028448957264014187361744988487686),(927,3252579),(928,14647165200672710262850),(929,3285329),(930,11437373169657520209951),(931,15052993570294320398402),(932,3318099),(935,14942313105852063088706),(936,3187019),(938,262466865186225991416331452422),(939,2842959),(940,95663618760731),(941,3514703),(944,1035908187906162790),(945,3187027),(947,1089951383434608754),(949,95668115996705),(951,7933045803284232609881),(953,3514711),(955,792356889777709191284121665566),(956,891425031574011810672575840326),(962,2515266406971510306941989988876316),(963,968369587530842145),(964,131951194357894),(968,3514721),(969,702641815480746012),(971,1116972981198831736),(972,1053922586415644778),(975,3514715),(976,1914086473058533414),(981,3416427),(982,3481963),(983,118210788769875),(984,9335137999114055860430),(989,14362468447),(990,11806479192865622130736),(991,3121523),(992,3416435),(993,3449203),(1000,27808651491856696322809878),(1002,118210789040281),(1003,837771247731761298),(1004,4722762843069643702289),(1007,68725584363552),(1008,4722762847470307696671),(1010,12282347584),(1011,14020628948305098539068),(1012,968389380283645982),(1014,9335146994218279608473),(1015,1585315452715278367),(1016,14020628948305098670172),(1017,4722789854223926706202),(1018,13466573562360965169186),(1019,23019389022),(1020,562999986569347103),(1024,2596381189501071964797173506818079),(1040,684627416971264024),(1056,69823509818040105039192202),(1070,826976288808761382545797021775),(1087,1288059732078305294),(1089,819735405792378934),(1091,837749804301860922),(1093,12885680192),(1095,927821796849270862),(1097,14315123807345938333762),(1099,981864992377716826),(1101,11585118278274758623261),(1103,9335115453625107456091),(1105,810746350761476242),(1107,96718788228419618752167965),(1109,783712103176822811),(1111,1135006073687965820),(1215,133605361377478),(1216,2629919),(1217,11843233051280771596310),(1218,4722789856972772868128),(1219,136355549216857),(1220,10551947470165694996502),(1221,113813010899089),(1222,3449209),(1223,3088705),(1224,11843386222602074521656),(1225,1094503917638443206),(1226,12655042947000277073952),(1227,3088737),(1228,73753441132045579415355603),(1229,2892063),(1230,27717009502),(1231,316949223900419807795522879510),(1232,4722789869618968805446),(1233,4722911482202540408888),(1234,139104597450957),(1235,23690477662),(1236,576512435256164384),(1237,3383611),(1238,4722911475605470642232),(1239,129207314825423),(1240,9150666051479267770566),(1241,113812742267015),(1242,8634112159971199967296),(1243,954876934080757899),(1244,3547423),(1245,28723642462),(1246,86441553801716306798895135),(1247,1080949676838461499),(1248,13892698183),(1250,118210788794503),(1251,86441664500191847218667534),(1252,10551947473466041819150),(1253,14631026783),(1254,1094477525801844870),(1255,282280554095039643588122443794),(1256,11437526296992653131814),(1257,9335169526511208865992),(1258,20106703344301110340738612848971055138),(1259,1135043461982617785),(1260,14020088512500382261301),(1261,118211795427475),(1262,1085494517682479240),(1263,2629947),(1264,37781330205429911647502367),(1265,139104396075240),(1266,1139547611231568050),(1267,1581086),(1268,963850593868234838),(1269,3088699),(1270,2892097),(1271,3481935),(1272,10589007610744807227424),(1273,5050916748228390501083606751346720),(1274,119861130018911),(1275,1134987379708313724),(1276,3383643),(1277,2842939),(1278,2535533952831065964220534805897230),(1279,864771402066083904),(1280,2028448957264014187371642338213922),(1281,127008023109834),(1282,28186771550),(1283,916185046192427001450292985930),(1284,120410416455834),(1286,1558314196654440474),(1287,16712007797),(1288,3383607),(1289,36574286084320138514333728),(1290,2629943),(1291,1414228693312036890),(1292,3449175),(1293,2810143),(1294,232759326963731764560974307354),(1295,3383639),(1296,2596448045819238029366478682644505),(1297,2547999),(1298,9150548936445525671993),(1299,1117010367546597430),(1300,3416445),(1301,139104933011640),(1302,7933050325029493072014),(1303,130307900154030),(1304,1139547611231699122),(1305,1094504467595583658),(1306,3416411),(1307,118211393167502),(1308,139104933011688),(1309,1121524414682021974),(1310,139104395829424),(1311,16644571265),(1312,1085494517078237350),(1313,465545327549641549699088304010208299548742),(1314,120410617798795),(1315,1134992872366907451),(1316,4888377664912509894731584713785373),(1317,9297942728006134079549),(1318,95667310641286),(1319,14362591327),(1320,8633787858466026315806),(1321,8929278060856559296542),(1322,711649014735487071),(1323,8670987641972487217325),(1324,118211795402899),(1325,16174620839),(1326,4722789838828884639758),(1327,136353804566617),(1328,2028466290842674116885172300431366),(1329,129206173802669),(1330,3039547),(1331,3383667),(1332,14056995480657136648224),(1333,986406530055766216),(1334,3039543),(1335,3121529),(1336,16979501117),(1337,16980475965),(1338,2028404384168011861222355525255174),(1339,9298275992726473170974),(1340,9150639008432972570679),(1341,13651153631026661179442),(1342,1116976274834137143),(1343,864791195691196473),(1345,129207784136843),(1346,1058466322848465038),(1347,129207784038539),(1348,96718788480624496352821280),(1349,1139543212648317098),(1350,13825720415),(1351,16711065705),(1352,139104597450987),(1353,7084261359569871495198),(1354,13651108582383788974135),(1355,968389381894381715),(1356,16980082805),(1357,16980476085),(1358,11585073225236054728730),(1359,16980541549),(1360,1103514963975757970),(1361,13208954254035520340038),(1362,1950091627960090666),(1363,16174129257),(1364,16175136817),(1365,12507342888122402275394),(1366,9298086821201158496334),(1367,7708246653139680928347438711537752),(1368,1058466323049865370),(1369,139104932765884),(1370,9150449786876590481433),(1371,12886204480),(1372,1094495120404332698),(1373,3449191),(1374,13892804747),(1375,968390482010407111),(1376,7084252354570109820987),(1377,986406529988665518),(1378,118211393175753),(1379,12885426206),(1380,1914089222441615402),(1381,118211594117267),(1382,16710967353),(1383,1117025214578606280),(1384,968389382498336903),(1385,1135044011537268948),(1386,7084382990303103352984),(1387,1062945177692184691),(1388,6420160573366794985503),(1389,8707921672962785788108),(1390,819750799894126649),(1391,13825851487),(1392,16913006721),(1393,133605361377430),(1394,129207314784410),(1395,133605361361050),(1396,16712106153),(1397,1098981125093302363),(1398,316941063208415538083814129686),(1399,10551929440923711389721),(1400,2842911),(1401,38690238458685344117882936),(1402,576512435524665376),(1403,4722789871818260496410),(1404,38689574254288856049926223),(1405,68725584314442),(1406,109411771653769707727052827),(1407,1099011915513651410),(1408,1053962723422486732),(1409,232749654376493142173167042574),(1410,7505387856700126030729720984199195),(1411,2596457946921700691196017059119164),(1412,9002979499001490104468),(1413,8892127876327949180961),(1414,1085497268139204777),(1415,136905372786864),(1417,2028466291749516060052333485178886),(1418,1612413468148555846),(1419,28455207006),(1420,16174678121),(1421,8966176086145489240238),(1422,856686849419560108616812060701),(1424,38688873214930670927953942),(1425,316940458597787675637133336601),(1426,86441664356061815668711446),(1427,64987548258139110620332170),(1428,1040449725517127830),(1429,623993417178057513059625566343),(1430,1139539913509281994),(1431,1139539913509298381),(1432,9335147008513474871496),(1433,1292563883072307222),(1434,2515308503280075497729613917339700),(1435,127008023060630),(1436,136905573720243),(1437,136904701657257),(1438,95668115349537),(1439,11678244918),(1440,5801385696703180876570825733652504),(1441,106390194915956985806004256),(1442,13208990287230585815110),(1443,8080642294214823067782),(1444,6957436011155763432541146084761682),(1446,38689094625413994817773590),(1447,27918336094),(1448,120410080534685),(1449,1139514622124343324),(1450,8707921672962785788105),(1451,828750302635261975),(1452,120410617405597),(1453,11326598117525976858630),(1454,25569525854),(1455,4722929496601989464156),(1456,120410281820299),(1457,1121523315976364201),(1458,70126220951341723301773511),(1459,4722789838828884672534),(1460,100616991907901),(1461,139104530301141),(1462,8560329705974331457736),(1463,95665900724254),(1464,11584848044704326213661),(1465,316950432973831394360954388505),(1466,11677466654),(1467,986403778793283614),(1468,106114549735447),(1469,1783485382936592428),(1470,8966176068551625236614),(1471,4722789853673566847002),(1472,1040455772629418119),(1474,14430126215),(1475,13893189703),(1476,13893189767),(1477,136905574195431),(1478,8486488679886425268424),(1479,113812742398087),(1480,127008761307271),(1481,133605831123122),(1482,139104933011692),(1484,11677212689),(1485,11678122017),(1486,129207314825421),(1488,118211594076231),(1489,8671005660219421860040),(1490,11678244922),(1491,104575551798932479471476767),(1492,86444616281004057234194446),(1493,1053962173465329862),(1494,9298276039463033012434),(1495,11677212697),(1496,9334903777290224918555),(1497,1135039612953886924),(1498,11677417526),(1499,96721149902591346377883680),(1500,1085464828652560415),(1501,1139544862251368652),(1502,67962582286409492337299852447543574538),(1503,1012672734756945604285477224482),(1504,8523328116589763641482),(1505,931039717589282765552942252104),(1506,4722789856972504432672),(1507,12507189738243388162054),(1508,98967724851368),(1509,134156727500883),(1510,134156726722611),(1512,15839592622),(1513,14698102867),(1514,14697521179),(1515,12282347578),(1516,19109680905699008494701080303833989126),(1517,1085494518957547718),(1518,4722929496601049923644),(1519,14020592919508079771740),(1520,1094504467595583690),(1521,783695059001778209),(1522,1121502422503899308),(1523,4722789856972772933664),(1524,16174678125),(1525,15680155844453767626766),(1526,8486466158039729242251),(1527,940873120095320660024565923891),(1528,106391892169537453822771225),(1529,139102516830396),(1530,708166688654197874973787553818),(1531,76171182140359338062610634),(1532,76171182131347190535807180),(1533,14430027799),(1534,103366625961301253300871193),(1535,511805949951482802665146345362475541135426),(1536,76473450479738995181469900),(1537,269902968788159846498022473772),(1538,269902968788159846498022473789),(1539,259998239548003133278107533346),(1540,914326391666892934),(1541,103370794952484059514847247),(1542,968389380283785354),(1543,133605361377454),(1544,120410953392302),(1545,8080624277617290469522),(1546,783674167810842647),(1547,9334921783996583198868),(1548,986383986577334406),(1549,851282046076944552),(1550,1139547610694721710),(1551,2068998919981883390543564107759622),(1552,9335174029561348923596),(1553,14698561563),(1554,14698496027),(1555,139104932954325),(1557,14697521227),(1558,14429634643),(1559,16711614581),(1560,16711065657),(1561,968389381022212263),(1562,139104664518837),(1563,1139547061408858324),(1564,968389378673074311),(1565,9334903777295661858973),(1566,14430027859),(1567,134156727894099),(1568,316947410142773538019747749967),(1569,9335147008513407738067),(1570,901329760961706433388141428779),(1571,110025605586145804856950858),(1572,1630433372470599754),(1573,136126905264829674339568550660943521112074),(1574,626471111014315095574866272347),(1575,2312442308819152052944432278290450),(1577,916177787583101432530488442964),(1579,1058466323385434286),(1580,14430126103),(1581,837765198873780275),(1582,8966203116541158547657),(1583,8892141388779387945105),(1584,118211594150041),(1585,1139540459774025759),(1586,127008022667399),(1587,9335115446472711331867),(1588,12766061181414587195474),(1589,856725842479827993193997885522),(1590,503678057627796674783938580335646133010491),(1592,95667712696353),(1593,11806492703664571351065),(1594,1085496717980950733),(1595,1089990971021230278),(1596,64986183027920525952475270),(1597,940944446829403436780087902284),(1598,1085494518957662409),(1599,132506721984657),(1600,132506990485703),(1601,1139544311555875029),(1603,626472622208528154500722778286),(1604,846851935645522180025751257095),(1605,8080642289267020898438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c62980b7178d 0xf433281ed0c3a 0x293445885870b1a 0x139c5c2810507a2) (w 0x21f445b876f09d6 0x1424411850109f2 0x106c2f185c48077 0x1adc35487470d62)) (q (w 0x293415381eb007a 0x13bc08281031162 0x161c2c483d107ba 0x187431186650c6e) (w 0x22fc01d8489095a 0x1404282887d116e 0x159c2848823117a 0x1f0c3d5834f1182))) (q (q (w 0x230c5028b4f1576 0xd452f88c7190e 0x232c0bf88bd1192 0x22f452f8c0f0026) (w 0x2ae2009c03502fe 0x4c4624035829e 0x5660d688428027 0x6620bfc037044d)) (q (w 0x200c07e814700fa 0x6b40d988231086 0x22d442f819b175e 0x15c2ed407d93ce) (w 0x103c2cc40fd8a4a 0x1c439e41ef8b3a 0xd3e1fb84ee85d7 0xeca1b7c9f1030d)))) (q (q (q (w 0x3ec526437d8e5e 0x33406543e38206 0x149406384b68bc7 0xf342198b9d0e97) (w 0x217c0ce83b08eff 0x270e1c983a1116a 0x148c3168129142d 0x282e1b1898493e3)) (q (w 0x2a0622080090969 0x1372588c0ef14c1 0x199c3454b1f87b2 0x14540998b109697) (w 0x2302588c51709c6 0x16ac5d94b839326 0x3746164b978792 0x148c2448620973b))) (q (q (w 0x28a44c68aae973f 0x2f3e20b8524955f 0x1492614c5f7186d 0x12dc00480c70886) (w 0x16ac4f144439602 0x31461bd8bc8896f 0x29c64d18a71075d 0x210a62acb9d0a2d)) (q (w 0x181c29e85cd16a2 0x27ce2d489f316da 0x185406b8b5709c5 0x1a241e785871792) (w 0x17bc2f6859f0b6a 0xc14306860f0bba 0x1ce41d883af04ea 0x1a6c50c8abb1452))))) (q (q (q (q (w 0x23041ec8a05169e 0x134c22f836313e6 0x35e42f8b750026 0x148c29284330215) (w 0x22d45b789f28217 0x2d6230ac85f13ce 0x14f426e88430912 0xf645028af51432)) (q (w 0x27cc30a88c093e7 0x117c06b882309f6 0x35e00984d310be 0x16cc5a8c3cb15a5) (w 0x232c06b801316af 0x35e42f8ba5118e 0x22d4421853d1491 0x208c0dc8a4b036a))) (q (q (w 0x185446089f309f6 0x134c465885f08be 0x2d4400941b58026 0x4c06b81b50b66) (w 0x60423740d7918a 0x1494244841709c6 0x6b460c88430a46 0x217c4f388b500fa)) (q (w 0x281458b8a1913de 0x2d44085418187b2 0x23042d4807d1832 0x231442f80130302) (w 0x8a41a040d781ae 0x22c42ee82a50baa 0xe741d086c31166 0x2d3c38f885f16de)))) (q (q (q (w 0x8c20c0c5730217 0x90c0dac6e90dfe 0xec4023820f060e 0x1ce41a08343075e) (w 0xa945a7869b0e3e 0xe741d088b31162 0x22fc4f388b516de 0x170442f88c710fa)) (q (w 0x103c56941b99196 0x13bc219843f164e 0x3fc62b85251822 0x2ebc03e88231832) (w 0x4c22f81b910be 0x6e64d3856081ff 0x35e06b80ff1175 0x2f2407fc21d0cf5))) (q (q (w 0x1a5c304865504b6 0x18562f58a910b52 0xf3c31085af141d 0x1bfe2918ae50912) (w 0x51c1a183611085 0x1c7c60e86ff0252 0xa945028b4f0f86 0xe741d088b31162)) (q (w 0x4c42f89e7116a 0x2c3413a8bb68dff 0xf3c5e485b30c1a 0x19541ad843304aa) (w 0x1a5c2e985d50ca6 0x224a4d3c5eb1522 0xd0a4f9c42b0ea2 0x22cc45882a506c2)))))) (q (q (q (q (q (w 0xe5c1ce83a1116a 0x1ce44d388c4941f 0x231c37f85730d36 0x231237fc013117a) (w 0x8f230ac0130c2a 0x10fc12a864316a6 0x17ac34b85d30baa 0x18542b988c51493)) (q (w 0x22f406b88bd0dfe 0xbc52d81fe81af 0x16a42cb85990742 0x4c525c8c50dff) (w 0xd0c5ea8622961b 0xe8445988b1054a 0x2d4642f8b6f073a 0x105c30e86810b89))) (q (q (w 0x51c29185250912 0x2d425a9c53d1086 0x28145a787c30e3e 0x22f458688c10ace) (w 0x231c46588c310be 0x7fa5a8c0d70aea 0xe7462d4b59805e 0x122420b8a06974b)) (q (w 0x165a503c5230a4a 0x23125acc59916b2 0x102c5004c578b52 0x51c507884298b7) (w 0x1c7c3d58a070252 0x159c5028b4f0f86 0x15d44638b0d1182 0x217c5a888bd1186)))) (q (q (q (w 0x1ce43bb40d781ae 0x2dbc34586310d36 0x2d623bbcb4f1452 0x18c43874a0f9676) (w 0x2e2c2658ad28e1f 0xbe45ac4b0d8b52 0x2d462cc8b3b0cf6 0x2c3428f85cd0c0d)) (q (w 0x181a637c5a916a2 0x31bc0094c858bda 0x3a42714c6f918a 0x18e463d4c87892a) (w 0x1aa43db88930a6a 0x1c40398c870d6a 0x11a4237847d08f6 0x10fc60688bb07b2))) (q (q (w 0x22fc28f8523082e 0x30362e0887d116e 0xb5c00282010605 0x132c32f8aa10b6a) (w 0x22c419386770cf6 0x13ec06e80f11046 0x22ec1ec84dd09c6 0x174a100c4891182)) (q (w 0x16cc1e74aa18bda 0x8046088ad318f7 0x230446588c7181a 0xbaa100c57318ea) (w 0x11bc246847d08f6 0x322464384dd08d2 0x80446242eb87b2 0x286451489ef18de))))) (q (q (q (q (w 0x4c5028b4f162e 0x8f2100c8bd01ae 0x135430e4c0d80ae 0x32262d7859698df) (w 0x15720dec5af0379 0x312a646c53509e6 0xbac23784f300e2 0x11ec23e83d9190e)) (q (w 0x30361aa8c0c85d7 0x1c3e1b1870f0d15 0x147a625c21d1791 0x298c34b474b8e96) (w 0x17c41e74c8f8be6 0x269e52489a69923 0x14946478c0d0bb5 0x1ce44d388c49493))) (q (q (w 0x269e00988bd0d36 0x269a606c3330cf5 0x80610086150ae6 0xecc5e4828d1169) (w 0xc143068275043a 0x2d6424f8c32934f 0x2b4c5b6867b0b32 0x30ce2d48b571676)) (q (w 0xeba5a3cb4709cd 0x52c2914c9386c6 0x293464bc4ad192b 0x2312645cc8b086a) (w 0x30ce009845f1866 0xec2645cc8b1085 0x15d46194c9986c6 0xf342658b009867)))) (q (q (q (w 0x1aa264dcad30ce6 0x29745b380b300e2 0x67c0018c8a993b 0x18e44498c9d0f0e) (w 0x37430e8623088e 0x30442778489079e 0xf741ea88bb09ce 0x167c2c383d107b2)) (q (w 0x22dc45f8b571936 0x232c009845f10fa 0x28143e18abb0ace 0x230c4638c331182) (w 0x80406b88bd118a 0x30ce2d48b509823 0x1dcc3ad82eb08d1 0x2bbc5a042eb87b2))) (q (q (w 0xbac20b85270252 0x19cc318861d0912 0xf642c3859f0cf6 0x1afc43e88b7117e) (w 0x1874547858685d7 0x13ac277848907a2 0x281c0948b6701ba 0x26ec00982eb1176)) (q (w 0x1eac50287c31576 0xeda175c567169e 0x208c45a83870666 0x68c0d48bb91086) (w 0x2304175819b033e 0x231c46280131866 0x804461857501ae 0x19d206bc8bd1822))))))) (q (q (q (q (q (q (w 0x1d1a100c655063e 0x10cc59642eb897e 0x19541bc8694863f 0x1bf637e822e86f3) (w 0x1f0c30e4a8f8d62 0x2e943114aef940a 0x6042e0857f0ad2 0x1f0c20c874f0f36)) (q (w 0x22dc45f8a0515f6 0x310427984f70922 0x217c46380d70a5e 0xf6c0998a608303) (w 0x1dcc3cf8b110a2e 0x22fc4dd8afb0302 0x13cc27b849110fa 0x35c465852f1882))) (q (q (w 0x12246304181918e 0x15945d786231046 0x217c0858ba50eee 0x14bc4638a050f86) (w 0x22ec465801301ae 0x2f7c303410b8302 0x16a45c586311623 0x26743f188c51196)) (q (w 0x4c06b88cb0a5e 0x4423e8a60965b 0x128c0d48a4d0ff2 0x1a1c1e788b50c72) (w 0x17742f6823b0722 0x4cc2e985db1166 0x2bec28b84170272 0x22fc5ab81150912)))) (q (q (q (w 0x232c297845f10fa 0x1e7c4ce87e30026 0x15cc46380d71376 0x22ec0858b2d118a) (w 0x31540c3410b8302 0x1fe659d8bc88303 0x2cb62f9838b0d2d 0x2d0634a8ae91875)) (q (w 0x182230ac6150215 0x17ac07fc5b501fe 0x304601b812497bf 0x94c61dc6551791) (w 0x2f7c2ea860d1522 0xcd46384c418bd6 0x31565f28bc9116a 0x210a638cc711169))) (q (q (w 0x31044624c8b965a 0x4c08586150ae6 0x11c2ef873c8217 0x172c2e283dd07aa) (w 0x16a446085670b0e 0x2aec3d58a0d118a 0x2d3c24784970f3e 0x22fc57c89bb140a)) (q (w 0x231c009887d116e 0x35c29788c3083e 0x17745e846158b3e 0x1f8c33986310d0e) (w 0x14bc0098c41933a 0x42c465861501ae 0xe241c58bc88c2b 0x327662b80129937))))) (q (q (q (q (w 0x31b411684970d6d 0x14ac44f87471166 0x21f445b88bf0a5a 0x327e2e285dd0b96) (w 0x22ec64f8c3d15f1 0xf441ec83dd07aa 0x327446085670b0e 0x1e7c55d87c30f56)) (q (w 0x231c4dd8a05169e 0x35c08588c3083e 0x217a1eac59f0c2a 0x17e43fc43dd98ce) (w 0x19543fccbd1118a 0x31cc45a4c3d8ce6 0x22c419383211046 0xc1430f8339054a))) (q (q (w 0x22cc339867b0c62 0x17142e585dd113e 0x1eac61e88c10ace 0x28145a7872f0f86) (w 0x107c2ba88c7133a 0x185406b810b1186 0x1fe261ec3d50026 0x19cc32a810b0aea)) (q (w 0x1fe630a801307aa 0x1b5c5d887590279 0x22cc117870106b2 0x18c430f829b067e) (w 0x8a412480470ce6 0x14642e285cb0252 0x1e7c3e187ab092e 0x26ec5028b4f15f2)))) (q (q (q (w 0x30f43fc88c10ace 0x231c009861507aa 0x35c08588c3083e 0x42e2478bd881af) (w 0x14c44218c9b0d29 0x8be2988c8a827b 0xd663fb8491163d 0x18321eac7c31409)) (q (w 0x200a30ac55f1772 0x1d66240860d051e 0x18ba3fcca690d15 0x15bc5a84a698962) (w 0x2f662fd8bc8963f 0x210c1c281ad1169 0x30f616c8c9b1792 0x158a633c4570a3d))) (q (q (w 0x208c45a84fb0362 0x1692190c3270642 0x1f8c5884c73991a 0x2e2c318899d0a5e) (w 0x2c4600988c50b52 0x230c2b88c3f15f1 0x2f941968c709917 0x5d44554c719792)) (q (w 0x298c11a82571166 0x66c63881290bb2 0x15942c384610ac2 0x145c28a84170ba6) (w 0x322c17a808d0912 0x19dc57488c50b66 0x1e2c297801301ae 0x2aec4dd879f133a)))))) (q (q (q (q (q (w 0x232c58888c1140a 0x189463542358b3e 0x452455c2f50912 0x22ac4618af90912) (w 0x1a1c2ee88c50b66 0x35c22f82350c62 0x1f8c45d852f0026 0x2c444dd879f133a)) (q (w 0x2c2c30642359196 0x35c009864b134e 0x200c10e8c5e934f 0x2312308c4810c22) (w 0x1a2c2ee89a7934e 0x19cc33d86310d0e 0x267439787e3046a 0x8d6465852f0026))) (q (q (w 0x13dc27984190e9d 0x1e6c24484dd0a2a 0x184c2e0856b0c52 0x5c39e4a638aca) (w 0x124c23e847b0082 0x2174506846f0916 0x1d6c297841f15f2 0x122e1ec89bb0f3e)) (q (w 0x177446285b31155 0x230c53186310d0e 0xf642c3858b0916 0x1f8c3b9879f1576) (w 0x26744dd8a051182 0x22dc45f859f193a 0x14bc00980d710fa 0x217633980128917)))) (q (q (q (w 0x1cbc00989a70cf5 0x18c434385dd0d16 0x26743f1848b10ba 0x8d646582350a5e) (w 0x35c11a8c0f1179 0xf6458a8c748917 0x16a42d988c11636 0x4c462885d8b3e)) (q (w 0x2aec06b8235117a 0x22ae24588bb140a 0x10341b6855b075d 0x22c40f580eb0d72) (w 0x208c1998327116a 0x13ec22382410e8e 0xf3c5e484f709e6 0x129416884dd09c6))) (q (q (w 0x18a431583050912 0x21f445b88bf0cee 0x8d445e88cb0026 0x11a24d3c3d901ae) (w 0x2f242ee85c30eb2 0x269c318864b0d0e 0x15c41ec85870b16 0x16a42da85b31182)) (q (w 0x167c45588c3118a 0x1cbc46580d70026 0x1dcc3ad899d0fc6 0x22ec5028abb1376) (w 0xf645c147598916 0x2f8c45a48ab87a2 0x158427d88230666 0x177430888cb0aba))))) (q (q (q (q (w 0x18c432586870d16 0x1d6446286730cf6 0x1e2c3f1848b1176 0x232c00980d7133a) (w 0x11a420b845c8917 0x232c29e884300ca 0xf3c3258bc90bf6 0xf642c589a70c92)) (q (w 0x2aec42e85710b3e 0x16d42d488c1140a 0x1dcc2458c0f1176 0x267439789bb0eb6) (w 0x16cc06b8235117a 0x185a032c013118a 0xf64032847d0aaa 0x22fc46285a91182))) (q (q (w 0x26ec3b98613116e 0x22ec46585390a6a 0x22f4009848b181e 0x1d02032c0d7046a) (w 0x10ac521875309ee 0x22dc45f85c11156 0x1554521442b8c26 0x10ae30988ab0856)) (q (w 0x18945808c670c0d 0x315446081e116b2 0x22dc639856307b2 0x22f4309845f10fa) (w 0xaba308c3210c96 0x81c17682f101d6 0xebc1b1836d0d72 0x2f2445a82410766)))) (q (q (q (w 0x208c38683350666 0x13dc27d85570e8e 0x22fc19088b10c22 0x1cbc309887d116e) (w 0x2814389899d0f16 0x19ec18286730c96 0x22ec032842b118a 0x232c29a8539181e)) (q (w 0x122c4dd875b0ee6 0x35c11a8013117a 0xf641e286068643 0x15541e387650dee) (w 0x194462832108fa 0x14d429c8c0f1176 0x2d3c24587730f56 0x184c45b88bf1376))) (q (q (w 0x35c11a88bd1196 0x8d6030809c80cb 0x181c30785ef1895 0xf16182867a8643) (w 0x30f4215c5f90d25 0xb64628448b98e2 0x1a5412f8c1a8c23 0x191c5748677172a)) (q (w 0x4e00980d700ca 0x2e1a032c9990c51 0x35e26e8515082e 0x1d2a30bca1f13f2) (w 0x16a42c78bf9079a 0x1d0621c835308e6 0x14a409481951751 0x26e450f84dd0912)))))))) (q (q (q (q (q (q (q (w 0x1a42af87950f16 0x21761f885968eb3 0x26ec3b9879f01ad 0x2ea206bc0131172) (w 0x1d2a455c069010e 0x124406b4999885a 0x4a460c8ba881af 0x1a426e84890a52)) (q (w 0x11cc23a8b8907a2 0x21c0838a58934f 0x1a41e789c710be 0x290e239847507ca) (w 0x145409c84890fd1 0x290c20b843d141a 0x1e543c589b913f2 0x1fa600988b90abe))) (q (q (w 0x14c521c2590479 0x22d42ed85d30722 0x11d450183010ae6 0x2bec3c38c2c94b3) (w 0x296652c8417087a 0xf4446085670b0d 0x2be62398a0314c7 0x122438e8a6309cd)) (q (w 0x2be420b8afb14c7 0x8ec4ed8a4c9623 0xf3c43f85db1046 0x280c1f280690ae6) (w 0x8ee23984751712 0x7ac0f6837114e9 0x2c8c17883af053e 0x3741f1882315ba)))) (q (q (q (w 0x122438e84eb1182 0x8ec20b843d0a2a 0x22d40c081370266 0xe741c888b110be) (w 0x26e42c289f90732 0x1e543c588b30e72 0x22dc45f855f0fd2 0x231c00988b910fa)) (q (w 0x15cc51785d28fd3 0x1c5a11dca030476 0xf8c2c38add0c36 0x13ac46083d101ba) (w 0x2bec244871d09ce 0x22d411d8417087a 0x22cc1cc83911162 0x29643bb81810272))) (q (q (w 0x4c45c8b111186 0x26ec3cf86bf0b3e 0x6064638a051576 0x2f945e486570ced) (w 0x1b9c381423b851a 0x26cc277470384f6 0x604465477787e6 0x16ea0c0c8cb1882)) (q (w 0x17ac1e789b38ca6 0xf942b985d30be2 0xf3a517c4731406 0x122427383e5183a) (w 0x28bc20b842f0a2a 0x105c5318514945f 0x92c62d4a5995f2 0x6a41d783b315ea))))) (q (q (q (q (w 0xa7c4598391116a 0xbec42f88b1054a 0x123c22384eb174a 0x187c1e7820d0912) (w 0xf441f2858d0c3a 0xc144608c770ace 0x19ec42e86310ca6 0x15d452c859f0ce6)) (q (w 0x22dc45f8a2f1186 0x142c00988b910fa 0x1e7c4ce872f0302 0x28143e18abb1376) (w 0xf2c4d94181918e 0x26ce03d847885f7 0x2932517c4cb079d 0x10a2040c08100f6))) (q (q (w 0x2dd2214c8930ea2 0xf44271817d0602 0x15843a8c47308ea 0x22fc2e084290892) (w 0x231c24888b9116e 0x2cfa531c049082e 0x2b442f86a901e6 0xf4403484e3177a)) (q (w 0x22dc23984750ea2 0x2b600988b910fa 0x187431182c70c89 0x2b7632983ce8ea3) (w 0x107444980ad0e8d 0x22dc45f8a631186 0x1e2c27984f70026 0x35c3b986bf133a)))) (q (q (q (w 0x145428b8049082e 0x231c24889bb0f3e 0x107627d8bf0815b 0x2b60c080ad1175) (w 0x4c45c843908e5 0x2aec2168af88303 0x217450283cf0b3e 0x6044618575037a)) (q (w 0x22ec38e83f1093e 0x298e00988b9118e 0x26ba588cc1d0e95 0x1d043398ad30996) (w 0x10e423983e71622 0x2c4627d8bfc8e83 0x22e217cc2f903fd 0x298c26980130e82))) (q (q (w 0x283a3a0c0ad117a 0x2c5662b867b064e 0x2cfe27d8b239046 0x2cfc57a8baf1645) (w 0x147c25380809647 0xf3a59fc4750e96 0xf344cc4b759842 0x16bc2d48b751333)) (q (w 0x2c8a5a8c57516a2 0x22f453187410aea 0xd542944741815a 0x14c526823d095a) (w 0x9641aac77708ea 0x298e21c85d30bb6 0x2b4c1e68bb31189 0x10ec1e88b469647)))))) (q (q (q (q (q (w 0x1ddc2b38af90b0e 0xf9456183ce95f3 0x194c30e848909ce 0x167c3398b230c62) (w 0x231c461856715f2 0x298c5028abb0f86 0x22f400988b91176 0xd4c1e5874a94c7)) (q (w 0x1a0c6374ac38872 0x22d418083b115ea 0xf3c30682750476 0x17145ab85b50bba) (w 0x11dc20b842d118a 0x167c2c383d108e6 0x4c45c88cb1646 0x2aec4ce872f0ace))) (q (q (w 0x2d3c3d58a050f86 0xf3a341c8c71186 0x16cc4624b23984e 0x10b42e285dd1646) (w 0x161c1e88473082e 0x159c00988b90b3e 0x2d3c3d58a051576 0x7ac0208a74968f)) (q (w 0x2d9c1788a5d03da 0xa7c42f80f10352 0x22c424a8ba50482 0x22d430e861f1792) (w 0x19541828327066a 0x19cc33d8c0d0c62 0x1a0c20e8823168e 0x159c43e88b7117e)))) (q (q (q (w 0x1f0c389899d0f16 0x2b0c46388c3140a 0x23042b98a6309a6 0x1d0400988b9117a) (w 0x302423b40ad815a 0xa7e1f88a030eee 0xf8220ec18b10bd 0x1a0e26f84dd003a)) (q (w 0xfc414f80c309dd 0x297c06b429f8e3a 0x65c20e47419176 0x30da20ec06901ba) (w 0x13ba531c3cf0be2 0xa7c45c4ac38f0e 0x2abc3c74b478026 0xf9463b4aaf8f1a))) (q (q (w 0x14c23a4b838796 0x2ea621e85db00a7 0x13ac3b787870fd1 0x232c5d48a4d0946) (w 0x2b3c2f685eb079e 0x4c45c88c90eee 0x22e45a38b830ae6 0x23143a088bd0026)) (q (w 0x1d0646380ad117a 0x4c45c83f10301 0x2e6459f88028303 0x11cc23a83d10eb2) (w 0x1d6645d80131172 0x4c45c843914be 0x17bc21c83548edf 0x6042b985d30bb6))))) (q (q (q (q (w 0x4c45c87410872 0x2b43a0876f118a 0x13bc1f188228303 0x10bc55043558a12) (w 0x1d060638c1287c7 0x1dbe21c89af0a4a 0x13bc411800318f1 0x22f23f4c50906aa)) (q (w 0x22ec3ac80d781ae 0x1f940ff4759918e 0x11dc10d80270602 0x5623f2c59d0b2e) (w 0x2de429188b50296 0x13742708a4d0912 0x1dcc3f283d107ea 0x4c45c8af51376))) (q (q (w 0x22e43ac843b01ae 0x15d445d80d70026 0x18cc34540d7918e 0x2d1c52f80d682b3) (w 0x157a06bc181015a 0x1e1c3d74759932e 0x11dc20b80550a2a 0x20c5cd47af88e6)) (q (w 0x2ee420b885f08ea 0x167c2ee860f0b8a 0xf441f28587159e 0x1ebe46087af132f) (w 0x4c45c8af5118a 0x2aec4dd879f0ace 0x23045a787ab140a 0x144c5fa84ea9543)))) (q (q (q (w 0x177430e85c50912 0x1ebc52c8acf0cca 0x14245c18823118a 0x4c45c88bd1542) (w 0x26ec3cf86bf0ace 0x1eac50287c31576 0x231c46488c1169e 0x11cc21d8ac28a27)) (q (w 0x2bd446289970f5f 0x2aec2b380131172 0x23045a787ab140a 0x18743328af8932f) (w 0x142c4cb803b0912 0x159c00988b90a26 0x230450287c31576 0x279a01dc8c71192))) (q (q (w 0x171445a85dd0c2a 0x11cc23b84170602 0x12c39e45139186 0x17742e285c70892) (w 0x6c2cf85a10c0e 0x13842c3848d092a 0x144c1e8858d09ba 0x297c57a855d118a)) (q (w 0x22dc45f803b1176 0x159c00988b910fa 0x26ec3b9899d0f16 0x2d3c3d58a051576) (w 0x231c46188c91182 0xee056818101ae 0x12e1c283811791 0x2b62d181eb0b11))))))) (q (q (q (q (q (q (w 0x35e42f81290311 0x11d20c0c0f10315 0xf9417a4513882e 0x296625483ce932f) (w 0xfd41f38a4d05ea 0xe8459e88b49543 0x1f343204ac38726 0x163c33946418e9e)) (q (w 0x26861e889a095f3 0x2cf600988b908ee 0x2025f1c4ab135d 0x32544214bf18962) (w 0x20c258885f033e 0x122457d4bf58102 0xb3c261864097f3 0x304e21e847497fb))) (q (q (w 0x18a260dc081149a 0x30b62508c278c92 0x2ff63468bfd0d0d 0x22f24cbc99709cd) (w 0xfa460d4c3d95f6 0x47a60dc08108ee 0x10bc23a40f981f2 0x306c0408c41879e)) (q (w 0x314622b86069897 0x2e2c38e862510b9 0x16cc5d94c558b52 0x1ddc27e4c57879e) (w 0x265c257808d0bb2 0x145420b8ac509fb 0x2e642af878b13f2 0x12842578c4b1006)))) (q (q (q (w 0x2f8c4cb88bd0912 0x312e25784ea97c7 0x316e03d80810f0e 0x10c43c38c4b1499) (w 0x315c3c3cc5b08ea 0x1ddc5cc8c2d1006 0x31545f1857115ea 0x4c45c88c50076)) (q (w 0x2c7e2d48b1e97c7 0xc825d1c3c91745 0xc86339867b0c96 0x1e2c23b83010abd) (w 0x2d2426e861707a2 0x22f411d88b51176 0x2c6c1e784890c1a 0x16cc2da82f5011a))) (q (q (w 0x22e458f8ba30642 0x8745ec46178026 0x181c3078bb30c96 0x2d262d48b8b0cf6) (w 0x18545b787e700c9 0xf341a98b8d08ae 0x129431447e78792 0x19241a98bed088a)) (q (w 0x1f9c5eccc570796 0x15c44ce878b0fc6 0x4c45c86171692 0x231401d8be31196) (w 0x16cc21e84fc8c2f 0x12bc3bb8321149a 0x12ac61e47e7932e 0x161c27585c30912))))) (q (q (q (q (w 0x11cc23a83d1083a 0x29c25e8c4e8b87 0x10c445e8a4d0a2a 0x167c2e18417085a) (w 0x101c5fe85dd0c0e 0x184c45b88bf0ac2 0x1f8c3c5877709a6 0x26ec3cf86bf133a)) (q (w 0x31544608a051576 0x22e446487e71186 0x200a2e1c4470026 0x1ddc2e18b990f0e) (w 0x315a2e1c0131172 0x15c446585c3185a 0x22e44648c550fce 0x2c2c1d645c38026))) (q (q (w 0x1e0418287390766 0x8ec28a8677116a 0x22f4324841704ea 0xf3c1a984890c1a) (w 0x16d417a808d1636 0x2c7c5d183210b66 0x1ada11dc0131172 0x2dbc458813703da)) (q (w 0x194318868b16d2 0x124c26a859f0b16 0x115c28a85190c0e 0xd4c3a388bd082e) (w 0xf241e68447171a 0x13dc43e88b7117e 0x2f6446088bb09e6 0x28143f1879f1576)))) (q (q (q (w 0x2d242b8899d1376 0x23242e188cb0476 0x1aa211dc0131172 0x8ec30b43218166) (w 0x8ee46288c90076 0x2bd22e1c21d0c1d 0x191c33b8ae90916 0x183412d86928917)) (q (w 0xb442fb8bc90c2f 0x15c4641862b079e 0x2e2c57486770fce 0x1e1e32386730b66) (w 0x2f243f3c5f90c2d 0x22ec27d8823065a 0x19dc574848b0f0e 0xec464823b0c8e))) (q (q (w 0x8ee00988b9118a 0x122e52680270b39 0x1e1e1e784a105e9 0x2eaa585c0f11311) (w 0x1e1a58dc3c907ca 0x11ca27ec4fd085e 0xf943bb84771812 0x13f64cb84af09fa)) (q (w 0x39c01e84470e79 0xbbc52683cf0036 0xa6c06484a105da 0x2da431586291162) (w 0x1a1c34686310cce 0x22fc56785dd0d86 0x1c4c331887d116e 0x1ddc5a78a29140a)))))) (q (q (q (q (q (w 0x15c42af85050a02 0xa7c27e899d0f16 0x16f2361c0131172 0x2b3c23a85bd88ae) (w 0x1b0c5cc880318b6 0x22e427e829f0cc6 0x2eaa361c8cb0026 0x1b0c1e483e512fe)) (q (w 0x13f600988b909fa 0x2a84254848b08ed 0x15bc1f18ba9079e 0x234245cacf05ea) (w 0x1b0e33180131172 0x2b623c3c2d30579 0x2eac300814b04c2 0x18344218457019a))) (q (q (w 0x22d442f8297033e 0x11cc18080810106 0x1c9c3034aa188ee 0x18a4078858f16de) (w 0x287c514863109c2 0xf443c5878d155e 0x18a451487f08e4f 0x13842c785dd0eda)) (q (w 0x279c5bc8c7f0c2a 0x1aec0f3478d87a2 0x2eca0f3cb991006 0x18c4314858f18a2) (w 0x6a423a8b6f03ce 0x1c9c3c688b50602 0x22c45cc88031196 0xd6c1db41e79586)))) (q (q (q (w 0x1774337868d060a 0x31fc14b86150b3e 0x2aa41d6461593ce 0x6a43378b6f0b3e) (w 0x1f4c30a88b514fe 0x287c39c8a290f1e 0x13743ba876d1432 0x2a841e881e70912)) (q (w 0x2b0c5d788031046 0x22e457a819b1732 0x198c52f88bb0026 0x2b3a0f3c8cb0d86) (w 0x22e40f383530b7a 0x79e36186630026 0x279c5bc8c0b0315 0x22f409c8c148b7b))) (q (q (w 0x1a421c81890316 0x2bd230ac47708e6 0x1b0e33186bb94be 0x2bc40c6472789fa) (w 0x2de445981390a32 0x22d442f88bd0722 0xc0404184170872 0x200c23b847300d2)) (q (w 0x33c07c478d9732 0x2ee414a8bc910be 0x103c640860f0bde 0xe40cd8c1b0f1a) (w 0x2e644018baf1046 0x11dc5f88baa819f 0x2ecc2b8840f175a 0x208c01c89dd019e))))) (q (q (q (q (w 0xf245cc8baf1006 0x22ec0f387270796 0x22e4462803b09fa 0x33e11d86630026) (w 0x21c45585f707b9 0x12ac25783cf117a 0x26e420e84f10942 0x1541aa855f0f2a)) (q (w 0x4c45c847708e6 0x15c464183ce81f3 0x2b3c04681e78bee 0x4c45c80f907e2) (w 0x17ac245408d8cc6 0x198c04686ba81f3 0x2042578a96811b 0x79c56743dd88ee))) (q (q (w 0x79e07c83dd07e2 0x2eac42f85f718c5 0xf7623b8bf50106 0x1834567864f0061) (w 0xc62fb89a50c0e 0xa545e482d30d29 0x163c303860f0bf2 0x122e326862d0c52)) (q (w 0x1db423a8a3518d1 0x129426e8081117a 0x15c227ec4890952 0x193427e86290916) (w 0xf741e88031079e 0x3e40f388bb14be 0x2ebc5cc88231006 0x4c45c8663011a)))) (q (q (q (w 0x26e420e84ee8063 0x1541aa855f0f2a 0xc41f2847708e6 0x18b2046c0131172) (w 0x2f24526864f056a 0x166c2fc8a5b004e 0x1b0a07cc5ab0c0e 0x17ac306408d811a)) (q (w 0x22d45d5829703cf 0xf2423b830117ea 0x193c61f8b3c852f 0xa5445a8bc90602) (w 0x183c63f85f90ae2 0x320445d8a5f13c6 0x277414b83e5081e 0x2e6441188030072))) (q (q (w 0x33c018808d175e 0x22e4462823b0cc6 0x2172018c03b0026 0x167c5d9403b8b52) (w 0x11d41e8842d0b0e 0x16b43f4408d88ee 0x33e1f8885d0b3a 0x22e211dc3f508f1)) (q (w 0x22f214bc0130ede 0x22e4018852f0ede 0x127c62b43558026 0x4a42928523085a) (w 0xf7604680690312 0x19a462984091555 0x158c1ee88c90c66 0x1f4c35f87c11576))))))))) (q (q (q (q (q (q (q (q (w 0x26ec5a78a050f16 0xa7c4608567133a 0x14e429a88b7117e 0x232c018852f117a) (w 0x4c45c88bb1186 0xec06788c8883b 0x18cc28281d48077 0x1f0455d83dd1192)) (q (w 0x26ec5a78a050d7e 0x107401d88c10ace 0x14d445b88bf1176 0xc429788bd0a72) (w 0x230c46580131172 0x7562ba8c32819f 0xf76334840917fd 0x10763c587d30ac6))) (q (q (w 0x293409484a70a45 0x1a401383cf0312 0x165c23b859d0b56 0x29342448c948917) (w 0x122c1e883f509ba 0x210c4d3843b085a 0x22e429788bd0a7a 0x107450f86db0026)) (q (w 0x14d429c857f0c66 0x232445f88b70062 0xd542ba80cf03aa 0x75646388c51196) (w 0x161c35484091125 0x62407784db0086 0x1224291812916ce 0x1a0430f861d016e)))) (q (q (q (w 0x269c20b85cb0b8a 0x1eac3e08abb0ac6 0x28143c586bf0ee6 0x159c4ce89bb169e) (w 0x22dc45f81d51182 0x22f429c853510fa 0x4c45c80310a5e 0xd542ba80cf1186)) (q (w 0x75646388c51196 0x29745b380410641 0x135426c83df0c46 0x28143e08abb0ef2) (w 0x30cc4608567169e 0x13dc449874f0f4e 0x134c0ea84f914be 0xd544618575019e))) (q (q (w 0x21f445b88bf118a 0x231c01885390a6a 0x8b42e540cf9196 0xf3c0438a3683ab) (w 0x10b4291849f095a 0x33c42f81470a4a 0x4c45c853d1086 0xc4465852f117a)) (q (w 0x299c5d286208643 0x1bfc4648633083a 0x15d445b88bf0afe 0x10e42918489118a) (w 0x22e445e81470a4a 0x231c067885f0026 0x14d429c853d1086 0xd5646580310a5e))))) (q (q (q (q (w 0x2d3c3d587c116a5 0x149421c88c30ace 0x22f429e8843028e 0x4c45c80310a5e) (w 0xd545258a5e87bf 0x15d419083df1182 0x217c0a385250872 0x14f442188c7019e)) (q (w 0xc4465852f117a 0x303c067c0131172 0xc4465852f117a 0xd562588c948643) (w 0xfd42d58b8f0b35 0x10b42528a4d079e 0x135629285230876 0x1074318868513e1))) (q (q (w 0x166c38f85a91192 0x22ac01386dd0db6 0x22dc45f84770e82 0x54445981290afe) (w 0x13540a78a4d07ea 0xd5429a8539118a 0x22f429e8843019e 0x22e401888cb0a5e)) (q (w 0x4d45eb44fd8026 0x217c0788bbd1162 0x1d1c03480871156 0x13741e883d708ee) (w 0x21f445b88bf09be 0xa6c0218b7e8d03 0xf3c3b28b930002 0xf441f480b10dee)))) (q (q (q (w 0x217c23b81870312 0x5440a388ab1166 0x1a0424485230252 0x10ec2168a4d0022) (w 0x26ec35f8773134e 0x13f446082970ae2 0x14e429a887d116e 0xd5419088bb0c26)) (q (w 0x210c00988b9019e 0x232c29788bd0a7a 0x315c46244fd8062 0x148c21c842d094a) (w 0x1a0600988b90a4a 0xd1c1a283650559 0x3a40c486b70086 0x2d9c35f871f01e2))) (q (q (w 0x4438689bb169e 0x51c4598a4d10be 0x1a040948151029e 0x13f452f84f70e8e) (w 0x184c19088bb06aa 0x14e445e8843019e 0x232c297853d0a6a 0xc443e88b7117e)) (q (w 0x271c43f8bb4819f 0x13bc061871c855b 0x2d1c45d432187e2 0x3340dd817286cb) (w 0xab40c488231762 0xab6034808310be 0x174c2ea843d0479 0x13f62f5822f113e)))))) (q (q (q (q (q (w 0x1ee424b801f0d6d 0x31b411685890b0e 0x924459859f0bd2 0x17142e5889f0c0e) (w 0x11cc5d584170bee 0x14b433f887d116e 0x1a064618567117a 0x24c58481430195)) (q (w 0x128c06886310536 0x22ac30e86230012 0x1444286809508ea 0x17141e78487082e) (w 0x1bb42ee85f70ebe 0x161c2cf84090c0e 0x1a041e883e507e6 0x1eac3e08abb0ac6))) (q (q (w 0x28143c586bf0f3e 0x159c4ce89bb169e 0x15cc46284fd1186 0x22dc45f83651182) (w 0x22ec463852b0a5a 0x33c45e85311086 0x24e00988b90062 0x15cc065c4fd1189)) (q (w 0xc445e829f01a3 0x19da0a1c0131172 0x86c01581ff05fa 0x31dc27784cb1362) (w 0xb8c2ce85970076 0x311a01dc3f10e3a 0x1de4332861d0a1a 0x102c3a787a70f6e)))) (q (q (q (w 0x231434083d10b0e 0x1e7c3d587c11576 0x159c4dd8b4f140a 0x230c2ba803b1182) (w 0x22fc45d80930286 0x19fc00988b9116e 0x231c295852d019e 0x166a01dc031117a)) (q (w 0x16bc20a8bc90432 0x30745a083cf0caa 0x24e2988843045e 0x287c31887d30cd1) (w 0x167c10d8683027a 0x224c2ce85970e76 0x298c61b83ff0b9a 0x14ac29688b7117e))) (q (q (w 0x23242bf88c70922 0x173456b84f48287 0x22fc0a183cb1362 0x1244018852d116e) (w 0x170445e88c70076 0x24c46480cf0026 0x4c45c8473085e 0x24e01880cf117a)) (q (w 0x20404180d70559 0x1cec341408380d2 0xe1c5db40d79126 0x2684049414386b6) (w 0x22f4463803b0922 0x8663b987c48127 0x1ce414fc2750285 0x18742d687c70c12))))) (q (q (q (q (w 0x159434b86311936 0x24c27e85eb1522 0x124401885311086 0x22e445e88c70076) (w 0x22e406880cf0026 0x22f401880cf0026 0x2f2410081fe8127 0x183c303821504ba)) (q (w 0x16a42cb859907ea 0x8561e68c2881a3 0x50c156c5ad1551 0x10743188695027a) (w 0x13743ba8a1f0e72 0x22fc10a8bab07a2 0x23242988843116e 0x14ac2bf88c501a2))) (q (q (w 0x24c2ba80310a5a 0xec46388bd0922 0x34600988b9019e 0x1a5c32c85f91791) (w 0x16ac64d813d079e 0xbf629888430b5a 0x1d1c64f84250d6d 0x188c00e83d7015e)) (q (w 0x1eac3e084df09ba 0x26ec5a787730f3e 0x230c06888c10ace 0x21f445b88bf0126) (w 0xc4295852d019e 0x22f4463803b0922 0x16c419a867a803b 0x8bc61d813c8127)))) (q (q (q (w 0x3442ba8b1481a3 0x22e2068c0310126 0xc406780130196 0x2d3c3e0875086cb) (w 0x15cc1b288c30ace 0x208c3e680d11182 0x297c27b84fb0e9e 0x134c248801d09f2)) (q (w 0x22f4296852b0076 0x19fc01888b7117e 0xa5c00ec8c7019e 0x3461f38c888077) (w 0x19d41fa8a5b05f1 0x16a432985970b32 0xbe60688b75079e 0x1c7c20e86190685))) (q (q (w 0x1b7436d83610a76 0x62445a88b31086 0x217c1c983990296 0x9c0ca81ff149a) (w 0x15fc45b88bf00d2 0x231c5a388bb091a 0x23242918129148a 0x122428f842d05f2)) (q (w 0x86c00e80cf0062 0x4c45c85970b3a 0x22e423b803b0aea 0x8b453a43658026) (w 0xd1410782c30486 0xd841d883af0686 0x16f40c388b501de 0x1ce44dc86c1143e))))))) (q (q (q (q (q (q (w 0x22dc45f87950f16 0x13d600988b910fa 0xd0c18286191425 0x22d41d283610606) (w 0x1b6c4d58a1f0b7a 0x12c1d245119166 0x18c418286950606 0x14443e9841d0cde)) (q (w 0x22dc45f859f0ada 0x2d1c45d848d0afe 0xbe44648129118e 0x147c01d8575085a) (w 0x31405f81571832 0x29340a588430a76 0x148c522836507ea 0x33c00988b90912))) (q (q (w 0xf7220ec031003a 0x26ac4c683430c32 0xd844e1872f0e66 0x2d6413a8393116a) (w 0x22dc45f841d0c1e 0xbe4464848d0afe 0x14ec4628575085a 0x55c45984f50ac6)) (q (w 0x2914526814b1086 0xd941fa8c1910be 0x122429181290a3e 0x230c24a80cf0062) (w 0x2d1c45d88c70076 0xd9600988b9003a 0xf762d68a5b0b31 0xec2ba88c506ca)))) (q (q (q (w 0x6240a9885e86cb 0x107603481291156 0x19a42ff825f1531 0x26741e587d3186e) (w 0x13d62cb859f1362 0x158c200844f01ad 0x28643c584bb09ba 0x16ac36f86db079e)) (q (w 0xe8442f84f50916 0x86c01388c903fe 0x22fc2ce859705f2 0x15fc0678031116e) (w 0xec2ba8b471176 0x10b421d847706ca 0x7400988b908e6 0xd945a388bb1342))) (q (q (w 0x35c5a88a5e81af 0x740678b470076 0x2f4201dc0131172 0x17741e885870b3e) (w 0x2aec20e85c508ee 0x2d3c50286bf0f56 0x105c46185671376 0x22e428f8523135e)) (q (w 0xec460801d0026 0x10e452440d7918e 0x1f043a08a0685f3 0x230c2b38b4f0f56) (w 0x22e400e80cf05f2 0xec46085730026 0x32a00ec0d7118e 0xc4067801d0ade))))) (q (q (q (q (w 0xee45e80131172 0x265c4628c4309f9 0x181c2db8c9a8197 0xbd446285eb0d2e) (w 0x14c442180cf003a 0x2f40b840d78062 0x19c0ca8193010e 0x1854041843d10be)) (q (w 0x13741e8847708e6 0x22ec5d180d70912 0x26ec35f87730196 0x14c442180131172) (w 0x33c00e8031045e 0xbd42db89e28107 0x2a4434b86251936 0x14c442184fd0bd6))) (q (q (w 0x22f401d80828197 0x143c50b862c8077 0x26ac50f84dd0912 0xd6c0a188b30e5e) (w 0xf3c326869515d6 0x183c1e883e704ea 0x210c00988b91756 0x231462682fd0a62)) (q (w 0x33c45e801d0076 0x20e5a388bb0062 0x35e1e785f71661 0x50e2b88c831636) (w 0x35c5f683cd0889 0x1ae20c9c14306a6 0x8141d882c9048a 0x14342e482751346)))) (q (q (q (w 0x17e430788c91792 0x191c32784dd0bba 0xf44640840f0c62 0xffc5d580650e8e) (w 0x22d40c983c90796 0x23140a188bb0b7a 0x1afc3b9872f0f56 0x15c44dd899d169e)) (q (w 0x21f445b88bf0106 0x33c00e80131172 0x230c018852b0a5a 0x4f201dc8bd0076) (w 0x297a041c64715d2 0x7445e8083168e 0x4f601d8031019e 0x4f446280cb0285))) (q (q (w 0x4c45c808314be 0xc445e801d019e 0x303c00e403b8076 0x1d0463340838076) (w 0x1d0428f413d9412 0x29020a1c42d1412 0xaf45e483f503fa 0xd2c06282d3149a)) (q (w 0x65652285230c5a 0x654258874109a9 0x65634886950bf2 0x165c21d862501f1) (w 0xf9c2d5847308ee 0x6543268143079e 0x22e401d80cf118a 0xa7a07cc01d0026)))))) (q (q (q (q (q (w 0x26741c6860f0e5e 0xaf45e483930b6e 0x12c41a482d3079e 0x17fc314862b094a) (w 0x97c00988b9027a 0xa5c2b886910d2a 0x3e401d80cf003a 0x1ae417584dc827b)) (q (w 0x14cc2e2822b0b02 0x113c2cf86070bba 0x269c2b18669082e 0x26343d58317062a) (w 0x268c35f87730f22 0x22d44dd8a05169e 0x22fc1cc83931166 0x4c45c887d116e))) (q (q (w 0x20c45d82971186 0x232431888c10076 0x193406b83ff0c8e 0x7407c88c5027a) (w 0x29fa01dc031019e 0x268c35f87730b7a 0xec00988b91376 0x232431880831176)) (q (w 0x33c00e813d0c8e 0x35e1f484768077 0xccc308825f0719 0x208c34a8c9b065a) (w 0x191c5ca8ae90cee 0xec45d8a5f09f6 0x76067801d0106 0x325201dc3f10f5d)))) (q (q (q (w 0x2934041c3cf094e 0x200c59f843b085a 0xec3f28b9907ea 0x23145cb876f0aea) (w 0x7429e88430ede 0xc4465852f117a 0x2f3a01dc0131172 0x177404085c50296)) (q (w 0x2aec3d5860d011a 0x217c5028b4f1772 0x230446283df0ace 0x231c3b7803b1186) (w 0x14f44218b991006 0xc4465852f117a 0xee00988b9003a 0x11d423b843b1781))) (q (q (w 0x204043876a811b 0x12945dc8b76819f 0xfa401183cf0146 0x11dc21d842d149a) (w 0x200c0cd88c508ea 0xec1aa80cf1732 0x14f442180131172 0xc4465852f117a)) (q (w 0x124426f403b803a 0x2fc04c811e819f 0x326a04cc17302f2 0x3e6050809f043e) (w 0x4f655e805f02ea 0x1a5a0cac49109b9 0xf3c22b845901f2 0xf941f98a4d13b6))))) (q (q (q (q (w 0xf4409e81951176 0x66c3fb847508ee 0x231c5d788230aae 0xec45e85311086) (w 0x7400988b90062 0x3341c3809881f3 0x3e41808081116a 0x210c0cd80131172)) (q (w 0x208c01888bd0a62 0x26600e803b175e 0x32c1e48c4d0325 0x4f422240f9917a) (w 0xbf40c9421f88ea 0xc0445a8c7f081e 0x32c07c8bab043e 0x23145cc88030132))) (q (q (w 0x22e445e85311086 0xc400e819b0026 0x20c04640318076 0x2932041c47707ce) (w 0x33460b408d8876 0xc0404088b50296 0x161c55385c48133 0x2d3c55d87ab0197)) (q (w 0xf444608567140a 0x11d423b8083082e 0x4c45c876f1186 0x208c0cd80988107) (w 0x2663218843175e 0xcc03e8bb90145 0x20c4638355149a 0x23140a18099027a)))) (q (q (q (w 0x22e45d788230336 0xc432188430026 0x745cd801d0076 0x763198a128027) (w 0x2d5a018c9fb0689 0x195433b403b8c26 0x1a542fb8adc80fb 0x16cc2da804b0d2e)) (q (w 0x2f2432a867c8097 0x183c2fc829317ca 0x1a9c45a804b0c0e 0x232c46286a31192) (w 0xd12009c0130d3e 0xcc433d404b8d82 0x26609785168107 0x73207cc56f1361))) (q (q (w 0x239209ec02b0186 0xb2a0a1c8450a7a 0x83c1268453098a 0x14a20c9c16902ce) (w 0x87e25684f108e2 0x176a117c31911c5 0x147423c424d8ade 0x13ba14bcad107e6)) (q (w 0x10e446b429f87e6 0x142418c81008597 0x4c409a86b68203 0xc541b683ae85d7) (w 0xebc166868a85eb 0x4dc35a42f986da 0x10bc4c542fd8266 0x3400588828603)))))))) (q (q (q (q (w 0xd26136860c8667 0x22c2199c0070665 0x22423c434b8746 0xf7e1a5886086cb) (w 0xfa629280c70a3d 0x166220ec3890d29 0x24423b445983e6 0x122e35389ba88e3)) (q (w 0x2ee0ba80bb02f1 0x2fda101c21b0405 0x18aa262cbe10ade 0x183226ac2b30c96) (w 0x15340c444f184b6 0x12b456544f5825a 0xf3c24f851e89fb 0x143e0f4859c8a1b))) (q (q (w 0x148a288c4e7149d 0x147625684fd89fa 0x295427580bf0a51 0x2a3428883f31396) (w 0x272c5468a45149e 0x10ec27e8a548a67 0x14441f989cb0a66 0x187a27eca8d149e)) (q (w 0x1ba43a94511854a 0x187453682f08a67 0x19cc33d8631060a 0x139c09e84ee8adb) (w 0x167c0f4899e8b03 0x18322dec5970b3a 0x14429245ff8502 0x2a343bb847514aa)))) (q (q (w 0x293c4e584fd095a 0x10ec3bb8a548c23 0x13f42568a8d0c22 0x74227eca4f1396) (w 0xb5c15e46118182 0x190e31786290c2b 0x18ba33ec5e10d11 0xb5c31746818956)) (w 0x35dc4ab0c52 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1425502),(14,309521584070535900715876286496),(24,1562782060006162458),(26,8966104026352293486731),(29,1135044011469906035),(37,1950091627960025114),(41,113813010866315),(50,9003105606939157643476),(62,139104932528309),(64,932340790176391311),(65,136904768495785),(67,113810124980367),(70,8080606261019757658246),(73,136904701190297),(76,104575551798932480008347677),(86,13208413748962376736809),(93,846764701413171340),(101,896376796195283413657660768326),(103,103367400751576146292432918),(104,1121523315976560841),(107,113812943519879),(124,74962367014719950362837190),(126,1058470171944501387),(127,136905372827817),(128,316949223531502945667979149337),(133,2332724719933924086383570313297926),(138,1035946125889749192),(158,116009685147786),(161,1135007172125237302),(164,707150362641645626),(166,316950432973840415854866948125),(172,114852675792889122835365948),(174,981886983952629915),(175,117661569892447),(178,10551929453568162258970),(191,70124486732194071539032209),(192,86441664482175249685929998),(201,212523165492200682788326650029407069528578917757329434),(202,103367400751576146292432966),(218,262473513392650549699564290058),(219,1044962121573015718),(220,576512435524599840),(222,1121523315976626377),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,13355924648406880313355),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,139104396075184),(247,127008761258150),(248,1324114368224616454),(255,819750800968704134),(256,1139547610493149365),(257,1049465169229701254),(261,12322848430735546228806),(266,1139547061408899277),(268,3039575),(271,66196621656182437750923407),(279,9150404751430072582169),(280,1342130966025822218),(282,53199119357155448965939336),(285,1040445326933213319),(286,837765199746654346),(287,1053944578930204810),(294,1094503917571096746),(331,66196621656182987506696327),(332,7084382987553988771984),(334,16616688732438838669006218255830958086),(335,118211392749703),(341,11289668611578937106450),(342,132506654679089),(343,11289920815357093109778),(350,837769598330101906),(351,1089973376486105234),(357,8670902071378999722038),(369,1089998118048161993),(373,123615100291544634567647238),(378,96718788498669681859010592),(379,837771247530205330),(380,940931148645387662662274818080),(381,1139547611030405333),(382,122407096840658888262115334),(384,1058459725644292241),(399,1139539913509396685),(400,127008023109779),(409,819754099772031030),(420,132506990272655),(421,12215115830),(422,851278747542053002),(423,127008022642823),(425,1035945575932575944),(426,133605360902291),(427,86441664446133808216096785),(428,316947410474823938545774420047),(434,932356186829086859),(439,316941063208379509286795165718),(444,139104932552885),(446,15200693613226860347424),(474,136905372827879),(482,16712007737),(483,14794739153262386675778),(489,129207314391179),(490,24898437214),(494,132506655146153),(495,12214255646),(496,12027736546106405347334),(497,1085496717980852429),(500,14698496147),(518,67963555842068352477073370509482319890),(526,139104596959389),(531,12175256455500821782538),(532,2150183031385254387290908018622474),(533,1139544862318100653),(539,1139544311555596466),(545,73148646149317541506957516),(556,1044962122311000233),(568,113812742463647),(581,28723363905),(588,12470404365078758055954),(589,12470512451469814947858),(590,12470512453668838203410),(603,1139543212648358089),(610,76171292834334579537576138),(618,1121529913046163637),(632,132506990387373),(634,10551947455322220896270),(638,1294431),(646,986406529585987784),(647,127008761233447),(648,13651113095330338922551),(649,13892698187),(654,14698602643),(665,12212194965348715659298),(692,194620672491619),(693,194621209395299),(694,616564261504849560192244039702),(696,15705358563),(697,16242229475),(698,16242262243),(704,118210788909194),(706,3547447),(722,31243321877580584061201579937868077580969868541986),(723,1621361843598065704),(733,1121530463741853896),(734,4685796227187843842207020426387478),(737,132506721919145),(753,63475173277808086433841299),(755,1639370194860736556),(756,1639378441399271468),(767,132506990272685),(776,98416425255046),(778,1103484175502434450),(779,1139544862318493869),(800,2434178864865468816033824912195636),(801,8966135548799832473746),(802,13724936103172250435636),(830,114852675792886373519163437),(832,1094498968963571890),(833,6937391252185562137352696987500616),(844,2332712332674627857776404397793306),(845,28992077918),(852,14351864145614343323654),(853,113809588076679),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,1094498968963571893),(862,3481959),(863,3514655),(864,3547451),(868,3481873),(869,3186967),(872,3547417),(875,3318043),(876,3514653),(877,3383583),(881,11548112178695171801122),(882,19261292638),(883,14499591230488700059682),(884,14647165183078376472610),(885,14794739135668052885538),(886,14499591248083033849922),(887,3187043),(888,120406859243667),(889,3186983),(891,6937420966373282454330931436748870),(893,3350823),(894,1751932143837470730),(897,30225064172449968842620944),(899,3186995),(902,3350835),(903,7708108006273132604969962017611808),(905,3449143),(907,4722789852024635015190),(908,963869287847886934),(910,127008023134415),(911,3416379),(918,711649014735487006),(924,3547457),(925,3187015),(926,2028448957264014187361744988487686),(927,3252579),(929,3285329),(930,11437373169657520209951),(931,15052993570294320398402),(932,3318099),(933,1089991520709935306),(935,14942313105852063088706),(938,262466865186225991416331452422),(939,2842959),(940,13909421544012526583840),(941,3514703),(944,1035908187906162790),(945,3187027),(947,1089951383434608754),(953,3514711),(955,14430101639),(956,891425031574011810672575840326),(959,1090000317138518221),(962,2515266406971510306941989988876316),(963,851282596369686674),(964,131951194357894),(968,3514721),(969,702641815480746012),(971,1116972981198831736),(972,1053922586415644778),(975,3514715),(976,1914086473058533414),(981,3416427),(982,3481963),(984,9335137999114055860430),(989,14362468447),(990,11806479192865622130736),(991,3121523),(992,3416435),(993,3449203),(1000,27808651491856696322809878),(1002,118210789040281),(1003,837771247731761298),(1004,4722762843069643702289),(1007,68725584363552),(1008,4722762847470307696671),(1011,139104597450925),(1014,9335146994218279608473),(1015,1585315452715278367),(1017,4722789854223926706202),(1018,13466573562360965169186),(1020,316950433268979299540374323232),(1024,2596381189501071964797173506818079),(1040,684627416971264024),(1056,69823509818040105039192202),(1070,1044962122311327951),(1087,1288059732078305294),(1089,819735405792378934),(1091,837749804301860922),(1093,12885680192),(1095,927821796849270862),(1097,14315123807345938333762),(1099,981864992377716826),(1101,11585118278274758623261),(1105,810746350761476242),(1107,96718788228419618752167965),(1111,1135006073687965820),(1215,133605361377478),(1216,2629919),(1217,11843233051280771596310),(1218,4722789856972772868128),(1219,136355549216857),(1220,10551947470165694996502),(1222,3449209),(1223,3088705),(1224,11843386222602074521656),(1225,1094503917638443206),(1226,12655042947000277073952),(1228,1089991520709894349),(1229,2892063),(1230,27717009502),(1233,4722911482202540408888),(1236,576512435256164384),(1237,3383611),(1238,4722911475605470642232),(1239,129207314825423),(1240,9150666051479267770566),(1241,932356186828841099),(1242,8634112159971199967296),(1243,954876934080757899),(1244,3547423),(1245,28723642462),(1246,86441553801716306798895135),(1247,1080949676838461499),(1248,13892698183),(1250,118210788794503),(1251,86441664500191847218667534),(1252,10551947473466041819150),(1254,1094477525801844870),(1255,282280554095039643588122443794),(1256,11437526296992653131814),(1257,9335169526511208865992),(1258,20106703344301110340738612848971055138),(1259,1135043461982617785),(1260,14020088512500382261301),(1261,118211795427475),(1263,2629947),(1264,37781330205429911647502367),(1265,139104396075240),(1266,1139547611231568050),(1268,963850593868234838),(1269,3088699),(1270,2892097),(1271,3481935),(1273,3724368744495445259213762556098501381221564482),(1274,119861130018911),(1275,1134987379708313724),(1276,3383643),(1277,2842939),(1278,2535533952831065964220534805897230),(1279,864771402066083904),(1280,2028448957264014187371642338213922),(1281,127008023109834),(1282,28186771550),(1284,120410416455834),(1285,38690238337060664039047200),(1286,1558314196654440474),(1287,9187523510829667762350),(1288,3383607),(1289,36574286084320138514333728),(1290,2629943),(1291,1414228693312036890),(1292,3449175),(1293,2810143),(1294,232759326963731764560974307354),(1295,3383639),(1296,2596448045819238029366478682644505),(1297,2547999),(1298,9150548936445525671993),(1299,1117010367546597430),(1300,3416445),(1301,139104933011640),(1302,7933050325029493072014),(1303,134704336044232),(1304,1139547611231699122),(1305,1094504467595583658),(1306,3416411),(1308,139104933011688),(1309,1121524414682021974),(1310,139104395829424),(1311,16644571265),(1313,1067455377946534026),(1314,120410617798795),(1315,1134992872366907451),(1318,95667310641286),(1320,8633787858466026315806),(1321,8929278060856559296542),(1323,8670987641972487217325),(1324,1094490721619607699),(1325,16174620839),(1326,4722789838828884639758),(1328,2028466290842674116885172300431366),(1330,3039547),(1331,3383667),(1332,1094498968963268755),(1333,986406530055766216),(1334,3039543),(1335,3121529),(1336,6490997509518503701202938517454880),(1337,16980475965),(1338,2028404384168011861222355525255174),(1339,9298275992726473170974),(1340,9150639008432972570679),(1341,13651153631026661179442),(1342,1116976274834137143),(1344,65894353330339971014951115),(1345,129207784136843),(1346,1058466322848465038),(1347,129207784038539),(1348,96718788480624496352821280),(1349,1139543212648317098),(1351,247605539200120032794440384522),(1352,139104597450987),(1353,7084261359569871495198),(1354,13651108582383788974135),(1356,16980082805),(1357,16980476085),(1358,11585073225236054728730),(1359,16980541549),(1361,13208954254035520340038),(1362,1950091627960090666),(1366,9298086821201158496334),(1368,1058466323049865370),(1369,139104932765884),(1370,9150449786876590481433),(1371,12886204480),(1372,1094495120404332698),(1373,3449191),(1375,968390482010407111),(1376,7084252354570109820987),(1378,118211393175753),(1379,12885426206),(1380,1914089222441615402),(1382,16710967353),(1383,1117025214578606280),(1384,968389382498336903),(1385,1135044011537268948),(1386,7084382990303103352984),(1389,8707921672962785788108),(1391,13825851487),(1392,16913006721),(1393,133605361377430),(1394,129207314784410),(1395,133605361361050),(1396,16712106153),(1398,316941063208415538083814129686),(1399,4722888963654916227154),(1400,2842911),(1401,38690238458685344117882936),(1402,576512435524665376),(1403,4722789871818260496410),(1404,1121530463137849543),(1405,68725584314442),(1406,109411771653769707727052827),(1407,1099011915513651410),(1408,1053962723422486732),(1409,232749654376493142173167042574),(1410,7505387856700126030729720984199195),(1411,2596457946921700691196017059119164),(1412,9002979499001490104468),(1413,86441553801713007995387935),(1414,9298280542513911357651),(1415,136905372786864),(1416,12617996332616565317657),(1417,2028466291749516060052333485178886),(1419,28455207006),(1420,16174678121),(1421,1053962174002225353),(1422,856686849419560108616812060701),(1424,38688873214930670927953942),(1425,1139547610761756872),(1426,86441664356061815668711446),(1427,64987548258139110620332170),(1428,1040449725517127830),(1429,623993417178057513059625566343),(1430,139103992914077),(1431,1139539913509298381),(1433,1292563883072307222),(1434,2515308503280075497729613917339700),(1435,127008023060630),(1436,136905573720243),(1437,136904701657257),(1441,106390194915956985806004256),(1442,13208990287230585815110),(1445,940873120095347681622732800057),(1446,38689094625413994817773590),(1447,27918336094),(1450,8707921672962785788105),(1451,1135044011537342665),(1452,8560329705972183711912),(1453,11326598117525976858630),(1454,25569525854),(1455,4722929496601989464156),(1456,120410281820299),(1457,1121523315976364201),(1458,70126220951341723301773511),(1459,4722789838828884672534),(1461,139104530301141),(1462,8560329705974331457736),(1464,11584848044704326213661),(1465,316950432973831394360954388505),(1466,9335174029561348849864),(1469,1783485382936592428),(1470,8966176068551625236614),(1471,4722789853673566847002),(1472,1040455772629418119),(1473,1089990971021189321),(1474,14430126215),(1475,13893189703),(1476,13893189767),(1477,136905574195431),(1478,8486488679886425268424),(1480,127008761307271),(1481,133605831123122),(1482,139104933011692),(1486,14429085719),(1487,13651576987533643243570),(1488,118211594076231),(1491,104575551798932479471476767),(1492,129207784562827),(1493,1053962173465329862),(1494,9298276039463033012434),(1501,1139544862251368652),(1502,67962582286409492337299852447543574538),(1503,1012672734756945604285477224482),(1505,931039717589282765552942252104),(1506,4722789856972504432672),(1507,12507189738243388162054),(1508,98967724851368),(1509,134156727500883),(1510,134156726722611),(1511,14698102859),(1513,14698102867),(1514,14697521179),(1517,1085494518957547718),(1518,4722929496601049923644),(1519,1139547611097555113),(1520,1094504467595583690),(1523,4722789856972772933664),(1524,16174678125),(1525,15680155844453767626766),(1526,8486466158039729242251),(1527,940873120095320660024565923891),(1529,139102516830396),(1532,116006866083914),(1533,14430027799),(1534,4237315833064303522959802078134545244209348674),(1536,76473450479738995181469900),(1537,269902968788159846498022473772),(1538,269902968788159846498022473789),(1539,259998239548003133278107533346),(1542,136904768495769),(1544,6789163015433339715729),(1545,129206508961931),(1551,2068998919981883390543564107759622),(1552,9335174029561348923596),(1553,14698561563),(1554,14698496027),(1555,1121529913046376658),(1557,14697521227),(1559,16711614581),(1560,16711065657),(1562,139104664518837),(1563,1139547061408858324),(1564,968389378673074311),(1568,1058462474557784206),(1570,901329760961706433388141428779),(1572,1630433372470599754),(1573,133605092409491),(1575,2312442308819152052944432278290450),(1577,916177787583101432530488442964),(1579,9298280541963685626060),(1580,14430126103),(1582,8966203116541158547657),(1584,118211594150041),(1586,127008022667399),(1587,130306826453197),(1594,1085496717980950733),(1595,1089990971021230278),(1597,1121528814004502732),(1598,1085494518957662409),(1600,132506990485703),(1601,1139544311555875029),(1602,132506923630797),(1603,103367400751573946060759059),(1607,139103993151661),(1608,1139541013624946888),(1609,96718788498638895130804256),(1611,120410952933523),(1612,96718788498638895130738720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ac35d82bd0c5d 0x1b0e1d184fc8d77 0x165c2ce821b03fd 0x1c9e36188bc8dff) (w 0x6ae1b081ab0761 0x174a393c5410e4d 0x22e23a0c5db1486 0x221a3a8c5450d86)) (q (w 0xfc42ce476b854a 0x21e04384fc8edf 0x1d420cbc19709f9 0x87c3dd4087810e) (w 0x1d44393808702a6 0x36a043c19709fa 0x20846308121093e 0x1a6206dc305061a))) (q (q (w 0x1aec3b380db035a 0x221c3c981d303be 0xa5c45c40db9106 0xe842a286c301b6) (w 0x5540a38129073a 0xe5c44587270332 0x1b0c45d84fd010e 0x1b0c45d40db8a86)) (q (w 0x28b429441478a86 0x424526843b02aa 0x87e1f583ce832f 0x36c0a381971171) (w 0x151439386c309fa 0x41c45d40db810e 0x21c06d81530332 0x150c39386c309fa)))) (q (q (q (w 0x36e1f886fe810f 0x18820cbca650c41 0x63c27e4199854a 0x1f04310418f810e) (w 0x13f40c88086852f 0x64615282ec810f 0x13ac29284ad0119 0x21c2a0829f117a)) (q (w 0x13ba043c18f0d86 0x15dc53a408d87e2 0x103c277418f877e 0x1b0c0438ade873b) (w 0x29bc3444087828e 0xe8657383ce828f 0xff227ec5a90b31 0x159c30f43fd881e))) (q (q (w 0x1b0e2d986068d33 0x228c2f9837b0d25 0x19dc57487d705a2 0x191c31586290192) (w 0x175422b85da8e4f 0x1e3607884de8ea3 0x1e4e43281a71011 0x23dc43a812b10a9)) (q (w 0x1ede29e855e8f5f 0x2c0a3ddc5ef0ba9 0x21c00947c581e2 0x1f5c3f2c39b0f9b) (w 0x18ac31480c90cee 0xd8c552869a8faf 0x2c00387668fd3 0x2c00388868fe3))))) (q (q (q (q (w 0x2c39647f7801a 0x19aa401c00d000e 0x344ff4147828e 0x19b2410c0070016) (w 0x7bc1fc47598eb2 0x210e2b7859c9047 0x21f648483d91205 0x1752445c56f0b31)) (q (w 0x196a44fc2330be6 0x14c4423465b8d2e 0x22ce2f586089157 0x1df245ec41f08d1) (w 0x1df628a83d117d6 0x234a45fcaad1269 0x265406748c187b2 0x23162b388da9187))) (q (q (w 0x108621084191625 0x200a465c6311795 0xa04401498b84b2 0x17bc2ec4995850a) (w 0x267e11987ba932f 0x47a4d0c14f0a49 0x30d454849a58072 0x16a430449a78bd6)) (q (w 0x13c62fc84f09387 0x147c291805902b5 0x277632a86729397 0x187a4f3c5b50b85) (w 0x170c33d43d587aa 0xde440185c38b6a 0xa9452983d486f3 0xc942cc886110e2)))) (q (q (q (w 0x2f7c33d8575042e 0x191c43b86310b6a 0x2192192c37910c6 0x16d419286a70106) (w 0x1a52041cae9010e 0x1a4a192c65505b2 0xc9433b43798bd6 0xf5640183258caa)) (q (w 0x107c43640838106 0x281e20f851893e3 0xfea0a8c1510a45 0x28b625c8c77000a) (w 0x17343eb8b390c55 0x2906297886c946f 0x20f43c881510abe 0xd8c1b987db10c6))) (q (q (w 0xc6434e8a130cda 0x243a041518362 0xc660fa81f3057a 0x18bc3258b7d1006) (w 0x217a3edc56f0c52 0x29264018a4383e6 0x192c525cb3b1005 0x15bc5d44a4d8ade)) (q (w 0x293431580c90e5a 0x2962526c3f50ade 0x8dc5f0872d085e 0xf9c1fa8a4d04b2) (w 0xf3c254872c949b 0x29342ed8751087a 0x29361f383f50ade 0x200c527c5b10b31)))))) (q (q (q (q (q (w 0x10bc5f085f50fb6 0x192432583cf0ea2 0xfd42b78a4d0c52 0xf8c43a45f587ce) (w 0x8e442f4a4d8ade 0x10f452cc5db14ab 0x297e2b784a90e5a 0x200c2d683190b31)) (q (w 0x176c262825916fa 0x19a218cc56f17c2 0x20f42cf889b13d6 0x78412b817716b2) (w 0x1a7414d823d069a 0x16b4305425790c6 0x95c4cf89951006 0xf7440142578b9e))) (q (q (w 0x10f427c82570f76 0x97c0bb883c84af 0x1774301814d04c2 0x16fc5ac434d90f6) (w 0x5421eec1e10466 0xe5440e88650a12 0x166411182250246 0xf74401823d03e6)) (q (w 0x218c12b834d1466 0x273430882b9018a 0xc6420b843d0e5a 0x21b44fa887b0d3a) (w 0x18c432884cf0c9a 0x2e4c52f8629135e 0x17d443c8a4d079e 0xfc41fa83e710d6)))) (q (q (q (w 0x13ac1fc41518ade 0x8f40f981ef04af 0x16c0a8856f1006 0x2d64207825687bb) (w 0x3041ee81e10466 0x1406482b50572 0x200a1eec1510ade 0x16b434b860d04b6)) (q (w 0x7841cf823c87eb 0xaf41fa85bf0beb 0x21045d680650c9e 0x2db42e78441079a) (w 0xf7439683ef07ee 0xfd62b7815100b6 0x2106401823310bd 0x18a432882bd0bea))) (q (q (w 0xfd421983cf094a 0x15bc1ee872d07de 0x12d21a8c35100b6 0x1cb21eec3f9000a) (w 0xf721fac3f7095e 0x1cb22fac3cf0866 0xf241f78adb0962 0x18bc5c983f50bea)) (q (w 0x15bc2e7805b06a2 0x10fc396435182a2 0x2656540889b8962 0x2eb416b85f31491) (w 0x7bc4ca86290c5e 0x5441e583eb07de 0x15bc1a887510baa 0x140608256939b))))) (q (q (q (q (w 0x7843dd85be84af 0x1cb41fb8b2b16da 0x18a4328864d04ae 0x17540a8843f094a) (w 0x1d444e683cf1726 0x2d6212bc56f06a2 0xd34431839b056e 0x175440187bb0b7e)) (q (w 0x15bc3a883cf1726 0xd3643c887b0d3a 0x180c2d68a430b31 0x1944267834d03c2) (w 0xfe42508c830c52 0x11042a5800300b2 0x27341e7825710da 0x105c1a885d50ea2))) (q (q (w 0x95e0a888690ade 0x320c31486510631 0x15bc1e68b930942 0x15bc12b8a588633) (w 0xc646488bac869b 0x2f842b783f707ea 0x17c45d6431984ae 0xd462b783cf07ba)) (q (w 0xc4c432852f16e5 0x2184091881d072a 0xb4416a8863047a 0x2cac34e82b30562) (w 0x2f8412c85dd10f6 0x15bc5c983cd0bb6 0x133e2f5887487bb 0x8c016835107ba)))) (q (q (q (w 0x21b41a6831907f2 0x95c5f0887902a2 0x19443268b2a8047 0xb61e684a50c52) (w 0xb41e78c7510e9 0x2f8412c815107f2 0x8c2b782570bb6 0x2ae402b8318805b)) (q (w 0x95c2ed8023005a 0x31429340238ade 0x2f82016c4b10c5e 0xe643a04319899e) (w 0x13fc510886103f2 0x4f405e8123103a 0x2eb44eb869d0912 0x194318831910f6))) (q (q (w 0x57c1a6872d005a 0xfbc20881ef10d6 0x95c01183cb07d6 0x8e0a8856f10f2) (w 0x2f842ed82591495 0x15bc1e483ef132a 0x8c325864902a2 0x2f842d8898a805b)) (q (w 0xf3c2fa8b6d0ea2 0x5442b783f5005a 0xb6011864b0c92 0x16c42cc802f0fb5) (w 0x15bc5f082591006 0xae439640bd8046 0x95e2cc8b59005e 0x2f422b83b510e9))))))) (q (q (q (q (q (q (w 0x192c32483cf0ea2 0x21d205ec56f0046 0x15bc0f08257133e 0x18bc05e85af1496) (w 0x8c2b7864b005a 0x18ac15887d6805b 0xaf212bc56f017b 0x18a431580c91672)) (q (w 0xadc3eb43198ade 0xb431582570632 0x176a016c0230ade 0xb411b85d5146e) (w 0x217a12bc56f0046 0x19241e781ef03f2 0x200c11b875104ae 0x8c01682b116c6))) (q (q (w 0xe6c50742578ade 0x2df43a883cf0b5e 0x15bc324864b057a 0x8c01680090006) (w 0x15bc12b87d704ae 0xfac4ca40238046 0x5442ed8751079e 0x2e4c317802d0006)) (q (w 0xb452a856f0046 0x17b42d583ce8047 0x16fc1e484c4805b 0x192c0a8c64f005a) (w 0x200c158862b1726 0x8e411b8be10dfe 0x167410d800300b6 0x8de01189930ade)))) (q (q (q (w 0x8f406481fb0e59 0x192c26a86290c56 0x1cb40fd823c84af 0x18a431580c90566) (w 0xadc3288150856f 0x9642e7880304ae 0x264c2b7859d0436 0x14520a8c2370046)) (q (w 0x13e433443198a5e 0x27d418c877b131a 0x226c257886d10d6 0x1a7442f81fb0e5a) (w 0x193c5d6887b0912 0xadc43c86310ca2 0x15bc2ce81e504ae 0x8dc01189930b3e))) (q (q (w 0x21040a88be1082e 0x264c2b7859d0436 0x133c2ea41518046 0xaf211bc56f02a2) (w 0x217c0f281f90736 0xf2c330862b03f3 0x264c2ce821b0b7e 0x1d4430181e50046)) (q (w 0x15bc0a885d5046e 0xf3c0fc8b9284af 0x264c30182570b5e 0x1d442ea80230b3a) (w 0x7e611b856f02a2 0x13e418980e50b79 0xac0108123103a 0x21ac430859d0dfe))))) (q (q (q (q (w 0x13c02c81768247 0x20f409181fb0e5a 0x129443689f5029a 0xb5431488630942) (w 0xac415982d305a2 0x200c5c986510d3a 0x16a43dd802d10f2 0x86c11b887b03f2)) (q (w 0x105c01189930b3a 0x5442ea85dd0bb6 0xad45c941238ade 0x86c3dd802d1006) (w 0x175401189930b3a 0xb6091856f02a2 0x3e61e5864901f1 0x2eb40a6c5af079d))) (q (q (w 0x18a440185f301f2 0x167410d80c9056a 0x1d442ea80231326 0xb4091856f02a2) (w 0x200c2f9866081f3 0x79432786028247 0x2e4c1e785af0246 0x1d4401680f90c56)) (q (w 0x167410d81510baa 0x8e2b780231326 0x11d2016c05902c1 0xc345e240f98872) (w 0x2c5a091c1b10d4e 0x20720a8c5670f42 0x32415f41778a12 0x1a220fcc2d70c4e)))) (q (q (q (w 0x103c08a42378f7e 0xbfc30a425789ce 0x128427586290182 0x8c43b42b19726) (w 0xade2da860e8567 0xafe0d481b30ff9 0xf3a168c0d3024d 0xe5445842d58cb2)) (q (w 0x206042808085ff 0x326215fc2bf0f25 0x15345d343198d42 0xd4600688a2869b) (w 0x1e320acc69d02b1 0x152406743dd8aa2 0xfbe1198996819f 0xd5a1fac54b1639))) (q (q (w 0x15344e343578aa6 0x13162a88c8687f3 0x60217ac69d05e9 0x151c24541818aa2) (w 0x63e0e5818e8917 0x1902267c3bd189d 0xeec21444d58afa 0xd662a583588853)) (q (w 0x2e3227fc69d15e5 0x1a843fc45158792 0x40635181008a9b 0x275217cc6a105f1) (w 0x15445de45bd8af2 0x154e2a988008beb 0x6522a1c5431621 0x6c408041958a92)))))) (q (q (q (q (q (w 0x15263508a0a8203 0x1d230ac6a10fd1 0x18aa03ac6af0d8e 0x30e2313cb930cc2) (w 0x15bc5b24641804a 0x159c2c446519326 0x198621c85248cb3 0x80e01785930405)) (q (w 0x16fa363c3fb09dd 0x8f23bdc59903de 0x1e362ea85d300b6 0x1e4e04780890e59) (w 0x1e862ea87510c05 0x1c005800d0f2d 0x1efe411859c8f77 0x1f6e4a286331291))) (q (q (w 0x13aa3f4c41f0b95 0x124430e47f98996 0x17e432d842a9003 0x2c00681d28cb7) (w 0x340e64823800e 0x197e265865e9083 0x1caa42fc245151d 0x18cc471472b8dd6)) (q (w 0x8ee047823a9137 0x1882451c4ab1709 0x1f0430f42198432 0x1a745ae81589317) (w 0x145c465868a932b 0x26743cf87e31197 0xf6443449979376 0x16961ec85a4938f)))) (q (q (q (w 0x21ca4e6c43906a5 0xbba011c8770046 0x8dc30f49d5854a 0x8de3508363054a) (w 0x4a42448197068d 0x1e620cbc5250a3e 0x275e006800b000e 0x1b9603786e507f1)) (q (w 0x27ae0068007039d 0x340058007111d 0x19d43478608911f 0x282e2da867a8d1f) (w 0xf3c507c5f70d2d 0x16cc33b86531443 0x4ac4274a378cf6 0x29262d48b589487))) (q (q (w 0xe14525c3951791 0x290a1c0ca370702 0x16d43474a438272 0xa4e51b83810526) (w 0xcc419585f91495 0xcac52543818526 0x10aa195c2930662 0xa3414986090ce2)) (q (w 0xa361c0832b070a 0xa4e07880e11059 0x209c351850915e9 0x4e441e432b810e) (w 0x38c46a4331825e 0x1d82071c293104a 0xa4e005800d000e 0x148a1c0c00d0fe1))))) (q (q (q (q (w 0x3c417843858956 0xc340d083ae8d1f 0x116e22d86028fe3 0x15f410482cd03b1) (w 0x3ec08181ce905b 0x2b8432a8a3e946f 0x66624881989497 0xaf2526c6951291)) (q (w 0xc3c5e24a558012 0xcb419a888e94b3 0x298e1ec846c94bf 0x2996130825d0141) (w 0x2efa537c5350e9d 0x14d43a34a7f86da 0x10fc2ed4a818a72 0x2a5e2828b42951b))) (q (q (w 0x7c2537c53914dd 0x7ec5c04aa1840e 0x2a9e51283ae954b 0x1ae2554c01b03e1) (w 0xaba184c3110612 0x18c44c84aab815e 0x2ab603484769323 0xfa2557c7ad0b8d)) (q (w 0x10ec09e4abd8872 0x2b2e21c8b889587 0x1aa256bc4bd0935 0x16a433a4ad9826a) (w 0x2b6e33b8a248ceb 0x151c1b186a117cd 0xc1456d4add8352 0x2b7e4818add15b7)))) (q (q (q (w 0x3b417880170315 0x28444d5834505d6 0x14143978a810db6 0x289450983af0a9a) (w 0x224449e8917128e 0x151c1b186a111aa 0x293a575c9030352 0x265a527c56f03e6)) (q (w 0xd8c350852f0272 0x1cc53a49978a8e 0xd140c5824f026a 0x1b0415182e90d12) (w 0x18542a486bf0fc6 0x24a4245899d0d36 0x1a84448893d122e 0xc1c0d4854706c6))) (q (q (w 0x2bcc13880f895e7 0x8a456e89971276 0x192c38c82051282 0x235456f863115d6) (w 0x250411982291206 0x2b7e3748b7a932f 0x265c4a282a50c29 0x8a448188d50a8e)) (q (w 0x2bae1968676932f 0x2f9a4cbc99710d5 0x151c1b186a1144a 0x183a579c9030352) (w 0x2c462bf89431476 0x2bce5798b8b1285 0x21aa025c04b0d35 0x18ac2e0857115e6)))))))) (q (q (q (q (q (q (q (w 0x250a579c8ed132e 0x1f8c13a868917d2 0xd8c350899d0a92 0x240c58ac1a90a8e) (w 0x145462b4b1d8c62 0x23b458e886a8a2b 0x6a45f34af395e6 0x60c34d4b1d8a8e)) (q (w 0x1a8451289d5075e 0x23544a2890306c6 0x188c61589f48307 0x1eb42b386150b96) (w 0xd0439087c30e46 0x1662391c22906c6 0x24fc51d8b1104ca 0x1c4c39781830e46))) (q (q (w 0xd0439089ab0d82 0x2bcc4a28575054a 0x235411489970b82 0x21ac476890306c6) (w 0xd8c58e886a8307 0x240c51282658d42 0x17b421785d88e43 0x17fe2f785fe8e47)) (q (w 0x19ec32585b50e32 0x250c13283050cee 0x1c8648187211282 0x17624cbc5850321) (w 0x19ea579c5ed0866 0x265c3f54b118b52 0x51c34482370b06 0x19fc4a38a250fb6)))) (q (q (q (w 0x251448183630d42 0x10e44fa414791aa 0x1a243f1899d02be 0x2b7418286770c62) (w 0x17542ed85dd028e 0xd8c350893f0ae6 0x240a0a3c86b1206 0x19ea0afc86b15ba)) (q (w 0x8de1828a251476 0x51c0afc57f02be 0x2c520a3c7211282 0x240c2b8862b0c62) (w 0x9922c1c86b0b82 0x240c2c1857f046e 0x1d9424c4237828e 0x187c31186eb0c72))) (q (q (w 0x1f0411581310272 0x1a845a786150fe6 0xc2c183808706c6 0x24f449f856715ba) (w 0xa9443589031122 0xeba132c8d5128a 0x1fcc38b872f02fa 0x57c132417d933a)) (q (w 0x23b40c18147046e 0x27d409c87f2828f 0x12d20afc86b1276 0x51a0c1c62f1726) (w 0x28d446541478746 0xe540a342379452 0x9960a58ab0828f 0x1ce425ac0870d35))))) (q (q (q (q (w 0x1aa2390c3b10b07 0x1b452e47db81da 0xc1c35886a901da 0x152458e827904ee) (w 0x9ca3f5c3630d42 0x25060f488cb8452 0x1ba43f5870504f5 0xc2c1838131026a)) (q (w 0x185458e87f30486 0x224449e89170a92 0x240c1b186a111aa 0x21ac0a3829b0a8e) (w 0x21ac48181a911da 0x101c39e41478746 0xfc26480a9002a 0x157c2b0868b08a6))) (q (q (w 0x5a40b38189030e 0x1b6435f87910fc6 0x14f41a187251356 0x1a7c2a383690256) (w 0x2a61ca8146807f 0x51e1c4838b0e31 0x1a5a0b3c5ad1165 0x28ac51241698bf2)) (q (w 0x191c553427b860a 0x21c34d86950e72 0x1c5a229c9030d4e 0x232a264cb670676) (w 0x1a9c5f346e980d2 0x240c1ad8705810e 0x84433547eb84f6 0x29644ce86b10fa6)))) (q (q (q (w 0xd741af81350d52 0x1a9426480ed01ce 0x126c2968516932f 0x1bac0ec87650e9e) (w 0x1414280866b0422 0x2d3c4d187d3146a 0x27d63528a59133a 0x27a449480d7079d)) (q (w 0x1d3c01e8071088e 0x1a435881d90d52 0x140433581890422 0x268c3e989b90a0a) (w 0x245c52c899d0d36 0xd543528891127a 0x3b44cb89f51276 0x245c04384c901ce))) (q (q (w 0x1a943098891127a 0x2894229835d06be 0x18c4323864d128e 0x21ac48188d50d2a) (w 0x2a44a488ed0fd6 0x114e1428942888f 0x262264c64715d1 0x9ec5f347eb8a62)) (q (w 0xd8448186a7010e 0x2a44a4884d1206 0x191213dc44711da 0x1bcc35844478982) (w 0x3b402186a88c8b 0x26241fc8b7f01ce 0x114c38c46f38272 0x293432a869704ba)))))) (q (q (q (q (q (w 0x21c3538a59128e 0xd6c13a88d51292 0x1a9c4c244539206 0x21c481827508a6) (w 0x240c56d817c88a7 0x5f646a8945054a 0x5f43528ae9128d 0x51e4818695028e)) (q (w 0x1fcc3e08129173d 0x18c4353815f169e 0xa944358903028e 0x21c47688d5128a) (w 0x282a0a3c0a91292 0x7a4176415f866a 0x1a4114830b04e6 0x1bcc1fc8b7f0d62))) (q (q (w 0x16144dd86bf0272 0xc2c0c8417d8d36 0x10c139818f03d2 0x39c076822900d2) (w 0x4a45b38b7f0312 0x12240be893b0a46 0x1afc2c2861f0c42 0x2d3c4dd869b0f82)) (q (w 0xa94448893d122e 0x1a5431886a7128a 0x51c1ad835f06ba 0x2354476808708a6) (w 0x21ac48180a91292 0x21c5a740a984f6 0x5f61a1871f028f 0x2514152886b0256)))) (q (q (q (w 0x1a9c481836111aa 0x9ec48180a9109a 0xb5c34a40a991da 0x6a4054427b85a6) (w 0x2a42054c90310d6 0x191c34a44538c62 0x2a61d180a88d37 0x1bce39789ab1539)) (q (w 0x169a054c3950151 0x10162c4858d080a 0x1ac42d3c13115b1 0x1f6e07387da8e33) (w 0xf3a054c0a91175 0x111c311484d8bee 0x1f3c2b484478c3e 0x1bbe35886b90dde))) (q (q (w 0x187a393c56f0e4d 0x1e6c0ec85690c6e 0x235606482bc9123 0x21aa326c64d0d29) (w 0x4e411b494781c6 0xe7c05442378a5e 0x285c11b49859176 0x9742ec42378272)) (q (w 0x17ec63d499784a6 0x1a4a2fdc60d0c1e 0x188a349c2dd05b2 0x1fd42f449e98ace) (w 0x27d622685e88feb 0x172a50bc5ab0c1d 0x28962b38b4f0f56 0x29a251dc7a90809))))) (q (q (q (q (w 0xe8c45d4a4d8572 0xb4245dc1a910d6 0x1f7c48242d1863a 0xc3c422431d9226) (w 0xabe5ad82ae94d3 0x2a9e4be852f12a9 0x19b256cc06f0301 0x2b6e3e983af0d0a)) (q (w 0x50635786d30281 0x237a369c48907b9 0x138a56ec3330b6a 0xaba58ac3b9077a) (w 0xeca157c1c90166 0x2cae1858b1f84f2 0x2cc60788b3302c9 0xb141bac72b06e9))) (q (q (w 0x2cce297868a8e57 0x50259cc3070d61 0x19ea59ec07100e6 0x2bb22dcc3cf0b72) (w 0x14bc5ee4aed825a 0x29f41178824967f 0x29f455a8828845f 0x38c072881c904b)) (q (w 0x2c4f54a7d89a6 0x2ad632a8aea93d7 0x135e3cf84d70a2d 0x2bae147829506a1) (w 0x2bd44dd84d716cd 0x2bb62988aec89af 0x21ea5a0c43f0bb1 0x1aa43d94a419482)))) (q (q (q (w 0x14ec29b87469687 0x135e09c84d68a6f 0x14ee2be85790cd1 0x21e4430830f17cd) (w 0x24ec07888d6968f 0x13d635f84f49277 0x1a1c34584511809 0x2d4619688229693)) (q (w 0x6e451a84490a31 0x5d25a9c52d169e 0x29fc5404b5980c2 0xb5e16b835096b7) (w 0x5c25aec1391199 0xe2c5ac4b6380c6 0x117405d802c96b3 0x2da62d6860e96cb))) (q (q (w 0x3da5b7c3231821 0x16dc30740f78d9a 0x27a366c2950b6f 0x2d940ba4b7380be) (w 0x1fce15287f296cb 0x42e28c810b0a2d 0x2dde196864b0ced 0x1a9c18784f90cdd)) (q (w 0x2dee1ec858c96f3 0x215a5bec0430d69 0xc3c49b4a6994d2 0xc3c3dd4b8191a6) (w 0x35409347bb8666 0x1c0068788971b 0x12443114b8f8016 0x1841314b97854a))))))) (q (q (q (q (q (q (w 0x5160a2879884c7 0x16e25cccc490c11 0x1b8c18d45b985f6 0x2e6e24485268dc7) (w 0x21225cfc48d0e79 0x14c44244ba3833e 0xfd629883f4974b 0x884129c25313d5)) (q (w 0x23d41fa88468443 0xd44006818287eb 0x60e1a88182974f 0x21ea04dc09b08b9) (w 0x20a25d7c8fd07f2 0x20725d8c1a90346 0x20820d8c1a90362 0x208c0c14bb38712))) (q (q (w 0x1c44b4183801a 0x20725dac00d0016 0x1fea0d7c1a7035e 0x6be0d787fd0346) (w 0x6fe0df828b076d 0x28c23fdc4390e81 0x17ac3c647fd86a2 0x33c50d8988976f)) (q (w 0x2ebe5d789569773 0x255a0dfc383037d 0x18325dec8fd0272 0x2b0c5014bbf88ae) (w 0xfc44d8871d05c6 0x1c42042e38ef6 0x22ac47748418016 0x19763fc865c9157)))) (q (q (q (w 0x23b23fcc1cf0bb5 0x17f227dc82709f6 0xcac47d45fd94ca 0x986130845a8657) (w 0x20b2048c0910f25 0xb9453e445b838a 0x20b62a78a628f27 0x1faa45ec54b1179)) (q (w 0x151454b47eb8a82 0x7960f2865a8a8b 0x217a32dc1c7151d 0x15ec601485f838e) (w 0x1f162a887c49363 0x2872531c57b15bd 0x15ec3fa45518aa2 0xdbe2a3836e8feb))) (q (q (w 0xfa2a3c6a71639 0x72414e403f833e 0x287634f8b3e853b 0x230a53ec54115d9) (w 0x150411b48c38a82 0x15163518544846f 0x281a547c69f1665 0x1a9452c4a078a96)) (q (w 0x2a5e14785fa94b3 0x29f22a0c5411439 0xe2c0b44a1d833e 0x42e2a5810a82d3) (w 0x8da2a5c54b0dc9 0x153c2d242378d3e 0x1696240882c8a9f 0x21c2372c25913d5))))) (q (q (q (q (w 0x27bc41649c7938e 0x2b0e58a891694fb 0x23b256fc25f0f41 0x13e44a448ed89f2) (w 0x2c761e88bfa95db 0x9a62ec826908e9 0x27e41a18bcd0131 0x86c1714b339356)) (q (w 0xb8e42e876f011a 0xf3a42ec4ab0a3d 0x13e44a14b3f966e 0x23b447d4bc192ea) (w 0x2f160e787a091db 0x6c65d881b110c9 0xf3a5e5c39f0025 0x304a504c3e51412))) (q (q (w 0x2e8c4324bcd80f6 0x2a3611c8a8c9747 0x24125e8c1bb02dd 0x6a441e4ba5974a) (w 0x21a25d1cba3035a 0x21c25ebc9010352 0x1cb25ecc9090352 0x27a5eec9ff0352)) (q (w 0x545be4be18072 0x2c42674b7d83b2 0x23261cf88c897c7 0x1b1a3abc7571179) (w 0x188a363c4b90796 0x14a5f2c1c90396 0x12444f4405380b6 0x1b1e36384ea80b7)))) (q (q (q (w 0xf3a4f4c317163d 0x9540f24b1f93a6 0x189a5f3cbb71516 0x73c0ef81d11516) (w 0x115c5674beb83a6 0x2fc65d584730792 0x29c64ce872f14e1 0x2ede5458255176d)) (q (w 0x273a5fac87d1201 0xc5c38149cf8486 0x2ffe1d1801297ef 0x18ba1c6c2d90719) (w 0x2082062c0c5018e 0x12545cf4c038352 0x301621f851e973f 0x13aa604c05508ed))) (q (q (w 0x12bc3174c0b8942 0x127c08a42b98572 0x1336266811e981f 0x115e1e684570e95) (w 0xc842c081d30edd 0xc8623b805507e2 0x16722c0cc051601 0x30161a783f70056)) (q (w 0x7fa3c9c793128d 0x105452d826b0042 0x862d5860f0b36 0x10561e684a51601) (w 0x7760e981dd1789 0x18aa10fc21f12fd 0x251e33b8ae915aa 0x281a4bfcbd314f5)))))) (q (q (q (q (q (w 0x209446747578eae 0x24e45038956904b 0x21c5a34a0792e2 0x2b5601284ee94b7) (w 0x4e428b4b478052 0x1bc40d4bc5810e 0x26245788bc49823 0x30560d4890a9827)) (q (w 0x1d5a60bc1a91209 0x305c43647578272 0x305660a8872982f 0x2ffa60cc08715e9) (w 0x3844c14bff810e 0x2e2a4c1c0870fe2 0x21c2a44c1b8c96 0x2f2e0438bca8a93))) (q (q (w 0x2bd42a38a291695 0x2f1257ac087169e 0x4a018c1390062 0xbc2009c087072a) (w 0x1e625a5c31103d6 0x30417b407780ee 0x1b7438f823685ef 0x19cc2c78628846f)) (q (w 0x1636173858c969f 0x271260ec39f119d 0x30431749c587da 0x285a614c4eb0c86) (w 0x3ec08f4a178512 0x2f2c46b4c2b819a 0x30ce18a86b0985b 0x243261ac07917b9)))) (q (q (q (w 0x26fc4864c398d4e 0x21c0978b32937f 0xa3c14a87f6825f 0x2cce2448ba0851f) (w 0x13ac27784890ef9 0x7ec2ce477d810e 0xe6c45c41fb87ee 0x1cfe39f87b49743)) (q (w 0x21823dac1a910f1 0x21c57b4c3b8352 0x27c64f8887295ef 0x1ff261ec5eb0d2d) (w 0x22fc49b47fd9046 0x1d660438758917f 0x62a0c3c087030d 0x21c26e418b810e))) (q (q (w 0x158e043856289bb 0x6222afc0870abd 0x21c0c64189810e 0x14660438518831b) (w 0x158228bc0870a2d 0x21c2ae4561810e 0x138604384e08abb 0x137a271c08709c5)) (q (w 0x21c28d44df810e 0x11ae043846a8a37 0x11a2236c08708d9 0x21c2374469810e) (w 0x29760438a5c88df 0x2c1a581c0871605 0x21c4fe4b07810e 0x13fe04384fe93fb))))) (q (q (q (q (w 0x1c5a592c0871649 0x21c4ce4717810e 0x268e04389a2933b 0x26ea502c0871409) (w 0x21c58b49bb810e 0x1036043840c962f 0x1bda5bfc08716fd 0x21c5b346f7810e)) (q (w 0x82e043820a96cf 0x4024f9c08713e5 0x21c3414101810e 0x26a604389a88d07) (w 0x26230ac0870c29 0x21c0a84099810e 0x2bbe0438aee82a3 0x6e2091c0870245))) (q (q (w 0x21c5af41b9810e 0x2656043899496bf 0x289252cc08714b1 0x21c26b4a25810e) (w 0x2d4e0438b5289af 0x2c52025c0870095 0x21c3f94b15810e 0x1ede04387b68fe7)) (q (w 0x2b0a4d6c0871359 0x21c5a64ac3810e 0x21e0438a70969b 0x231a27ac4f51375) (w 0x1382538c90f072a 0x1e4c4304c3f8ee6 0x192c5d340e381c6 0x265c306406580ca)))) (q (q (q (w 0xa043e647938bde 0x2e9e13387cc932f 0x236a621ca1b09c5 0x24fe49f88710f8a) (w 0x311e36e8a350a2d 0x62a624c3930151 0x10b45014c4d80de 0x314613987cc989f)) (q (w 0x5c2236cb1d08d9 0x2e7428d4b1d80be 0x21dc1d188c698ab 0xcde16e833698b7) (w 0x4ac0d589810311 0x1d9e21d87668357 0x19ec33b85b3145d 0xc0c1cc81f8945f))) (q (q (w 0x195c1c041f98cee 0x14b42b04303879e 0x4ac0c4439988f6 0x3186144881698bf) (w 0x318e25f80b50e79 0x5fa594c4ad1651 0x5fe0fa85ad0646 0x2c3a0fac6531715)) (q (w 0x270a634c3b504ba 0x2ac0c34c6b8bde 0x316a055c0df022e 0x1e442ae40df8352) (w 0x45e35184f91376 0x12d206fc0df14e1 0x316e0c6855d9372 0x51a5b9c07b16e5))))))))) (q (q (q (q (q (q (q (q (w 0x124457b4c6d9452 0xa940958b3098df 0x31ce248851a98e3 0x1f3263cc08310f1) (w 0x2bc428d4c7f850a 0x17a65a185e895e3 0x265c5a1c6a71041 0x19ec33b85b51496)) (q (w 0x19cc5258b42990f 0x2b8436185b30bf2 0x17dc3498b428d87 0x2b8410e86c3079e) (w 0x19c430b8a3f190e 0x1b0c1e785f70c0e 0x28fc6438ae1043a 0x18342d9884c8c2f))) (q (q (w 0x2b8451f86170c1e 0x1f9c5a146179872 0x194c33b8ae905b2 0x2b8430b8c39147e) (w 0x19c434a8ae08ce3 0x2b8430b8a3f0ca6 0xcd419689ea8c2f 0x1a4e15288f68ce3)) (q (w 0x1f32361c26d0f99 0x8ac2f447e78512 0x9241a245e9845a 0x8bc412484d84a2) (w 0x20961d18874845f 0x233a51fcbff10e9 0x95c3394a4b9796 0x28b42594ae19716)))) (q (q (q (w 0x28b62d48b6c8967 0x15d2574c5b30c1d 0x16d451c8b3b17be 0x270c14088b89687) (w 0x19545a1888f0bf2 0x3441e74b6d9716 0x31a41da88230bee 0x7d45a1865516da)) (q (w 0x26741be4b6d9716 0x3c0d9c1b306fb 0x1c4108bc90512 0x279c32a800d0016) (w 0x19cc13a85f9060a 0x185c30786070cf6 0x62419e85c693cf 0x1cbc4dc87ab075e))) (q (q (w 0x51c3fb800f034a 0x214048899d096a 0x34139839b00d2 0xc145e480070016) (w 0x194c1c086770ace 0xa4c1e781cd1462 0x1c1a889d71042 0x1b94411800d0016)) (q (w 0x17e42fb85eb0c0a 0x16d42d986170bba 0x694041433d93ce 0xb9c1e883b308e2) (w 0x1f0c2c485870c3e 0x2674502872f1576 0x19dc318839f15ba 0x159c410859f0c2e))))) (q (q (q (q (w 0x2f241a88a310702 0x208c54580070f32 0x16d4005800d13d6 0x69418281b2834b) (w 0xa4c5e48289001e 0x3400580071042 0x9d44f385b50c2e 0x18344cb833d0c1a)) (q (w 0x265c306400d867a 0x6ce2488516834b 0x138a006c3250019 0x129c26842938922) (w 0x3216fc2df03be 0x160c1d7400d96da 0xd465d088ea867b 0xe06006839f1171))) (q (q (w 0x11c630f87c31409 0x37426d84ed1251 0xc142c3871707a2 0x2aec33986770b3e) (w 0x188c3188489140a 0x1f0c49782a50c3e 0x2db41c088d3140a 0x24d41a88617001a)) (q (w 0xdec15e4351801a 0x2ad452f80c90856 0x191c4a386290c56 0xdee00683811456) (w 0xdec49a856706a1 0x3449785c10ae2 0x2a44498435196da 0x223a1bdc00d06a2)))) (q (q (q (w 0x195434b825501fe 0x24c42f58a8b06f6 0x15ca07fc00d06a2 0x24c42f580ff172a) (w 0x3fe5b6800d06a2 0x24020d0c1a11305 0x1dcc27142559702 0xa5e14b814686a3)) (q (w 0xdee0e381cb0b95 0x146c0c6846709c5 0x1fc01980a28703 0x240c1c88c488857) (w 0x2b2458b44679176 0x136e297855e894f 0x2a2276c0630149 0xcdc33d40a98fca))) (q (q (w 0x1eb458b43378ce6 0x181616286b28a2f 0x1a5230dc61b0a35 0x84460346738caa) (w 0x22ee17384049173 0x129a494c75b1375 0x107c28d44a7883e 0x234c46e8491128f)) (q (w 0x31b4346498391ae 0x12f4022873c93cf 0x2d4c04c834d0162 0x1afc0c480150f3e) (w 0x101c0958b671376 0x29d204cc1b91832 0xd1402180150456 0x26ec35f8b670312)))))) (q (q (q (q (q (w 0x1d1a39ec1470e3e 0x26ea52fc4f309ee 0x2b261ec8a75987e 0x2d7a4f3c36313cd) (w 0x9e46194b5f8c66 0x2db61d883af04ee 0x229a589cb1309b9 0x185c0a348a7833a)) (q (w 0x145e28b85ca9703 0x2e8647d830f11cd 0x238443b80df0301 0x254409c88f69793) (w 0x115622a8a6297bf 0x324a603c2a516fd 0x247a50ac9d5142a 0x30ce1dd83bf0b8a))) (q (q (w 0x30e64c4813918a9 0x14c12c85cf047d 0x12f424e423f84e6 0x1d1212cc4e109c6) (w 0x169c14e86b1060e 0x2f240b2807100e6 0x37c452895d1246 0x173e4708bff10ee)) (q (w 0xd0c5e4c35d03b1 0x3b4038829d0d6a 0x26e45b3818901ce 0xe9c30b84b50d82) (w 0x11dc101823e987f 0x214307860d08ea 0x1f34101c39f0512 0x1c640c4423f92e6)))) (q (q (q (w 0x3b4183830b06be 0x29741be87211372 0x1c661d38617096a 0xc141878b1112f1) (w 0x149425687669893 0x254c09484eb053e 0x3c41fc8189128a 0x12d452e89b901ba)) (q (w 0x185c5ff887701be 0xd743584767874e 0x31560c287db0686 0x2d9c38b85a71671) (w 0x12d4360829d18aa 0x1c8214ec3a70c2e 0x2cac14e827706be 0xe9c30b899d0e5e))) (q (q (w 0xeca59cc06b00da 0x2ce43b34c559892 0x37c452895d1246 0xe7c4708bff10ee) (w 0x8fc40b88f90f9a 0x10f411c85da847f 0x267c3a883028ecf 0x19ec33b85730b6a)) (q (w 0xc3c4bc8b571622 0xc0e1cf88e1060a 0x16d6275849f167d 0x25ec18185831925) (w 0x9c41d3861701be 0x25e44c88a908607 0xd6c62489c3075e 0x2a2c2cf8c3d0ae6))))) (q (q (q (q (w 0x9c418185eb1166 0xe9c30b80df04da 0x3182136c39f11c2 0x167c09488b306ae) (w 0x18c4265866b0a46 0x2ffc43b80df1522 0x1ccc4c6872f0db6 0x2c2c61c89448607)) (q (w 0x25e418189530b07 0x21dc06f8c4903ea 0x23841d3861717fe 0x105c5458573073e) (w 0x27e436d85eb0bb2 0xed461b41f58e5e 0x2a2c2b985eb03ea 0x22cc13a8c5483eb))) (q (q (w 0xc0e1d3861701be 0x9cc4bc82751511 0x7d418185910b52 0x185c06f8a8b0ae6) (w 0x7d61cf88e1074e 0x24d40fa826703cd 0x93c22a41f584da 0x19dc31886890d16)) (q (w 0x83c183830f12f2 0x1f8c18c8c93060a 0x185c06f88a50e5e 0x82136c363074e) (w 0x2674136402187d6 0xe7c47081f512f6 0x17044b983a70c2e 0x127c58041f58f9a)))) (q (q (q (w 0x30fc4a2813912a6 0x22944ae89230b9e 0x24d45ff887701be 0x185c25a85851372) (w 0x9b61e688e1074e 0x17240948bcf12a5 0x90c1278345094e 0x1eac25a86c10496)) (q (w 0x2fcc2754303828e 0x3744bd835b128a 0xbc464983af0d1e 0xc0c1368207041e) (w 0x24d45ff887701be 0x16144ce872f12da 0x23841d38617096a 0x1c4039829c84db))) (q (q (w 0xecc38c835f0616 0x185c4ce872f0762 0x92c39e44a7874e 0x39c2538c3f03ae) (w 0x185c25a89b9030e 0x9b425341d7874e 0x2ffc43b893511c2 0x248c4ae88a501be)) (q (w 0x324c51e897a84db 0x26743978c3f041e 0x129c13a83a70c2e 0x229406f8bff10ee) (w 0x14922e7c92312ba 0x4a409c8953177e 0xe9c30b83030b9e 0x2ffc43b84a704ea))))))) (q (q (q (q (q (q (w 0x248c4ae88a501be 0x37c20f85828b9f 0xeba2c1cbff10ee 0x81c10782ed0672) (w 0x25e238cc3a70c2e 0x205e182830f145e 0x16f40eb841b15f9 0x21c33585010b46)) (q (w 0xd740a387ab0fa6 0xebc1ad86950c62 0xe9c30b899d0e5e 0x75c574897883af) (w 0x259440b8c9312f6 0xc0c580844318fa 0x17744ce872f0aea 0xf3c2c189530c1a))) (q (q (w 0x9d44b985cf04da 0x231c1cf88e1094e 0x229406f8bff10ee 0x26ec3cf892312ba) (w 0xe9c30b84b51372 0x8fc49a81f512da 0x3f206fca7111f2 0x1c0411840fd8872)) (q (w 0x7d605f86f083af 0x269211fc0e11699 0x310c0c0426d8376 0x159c238430381e2) (w 0x86610c84de8837 0x281450c8bd309bd 0xa4e1ec829288e3 0x12e22c1c699129d)))) (q (q (q (w 0x1a6633b85cf8996 0x21c4529898b1701 0x15741fc46f190ee 0x8ce11987cc902f) (w 0x233226bc52f09ad 0x286450248779796 0x2f1430c8a8e914b 0x1c7c51a8a290686)) (q (w 0x14bc1fc81390dba 0x23e6042847691c3 0x242c484841b121d 0x13e42af441b8c2e) (w 0x248e144860e921f 0x1f3249ac49f0a45 0x23c3e6494580fe 0xa4419783b692a7))) (q (q (w 0x18a6323862892cb 0x185a07fc28d01fd 0x44c5d8428d8026 0x7060e0896492db) (w 0x324a3dbc69f0f6d 0xa540bf49658d42 0x136e34f84da82ff 0x27a22c0ca450b01)) (q (w 0x2fb41a9469f8d4a 0x1d66351875886a7 0x13aa0dac1c70369 0x6740d540c98192) (w 0x22e62bc88b88357 0xb7a4b9c6a11429 0xef463142df85c2 0x262e1de8b9e92f3))))) (q (q (q (q (w 0x2bd22f4c1c70bd1 0x1a9404346a78d4e 0xe9c30b83b0810f 0x62c36d872f0763) (w 0x32606080c88d4b 0x279a34ec69d16bd 0xca400349918d42 0x13e43ac49a5865e)) (q (w 0x279e54988608eb3 0x21941d789ed121d 0x19f61b3867c93d3 0x211a4fccc1110f5) (w 0x142c29e85250292 0xbde17b862c942b 0x2722316c649169d 0x181a11bc363046e))) (q (q (w 0x1d442f6860d0442 0x21ec5de8a068443 0x57402681788c0f 0x4e4475404d82c2) (w 0x251a0aec8691256 0x295411e49c98272 0x12bc15d862e940f 0x58602881608577)) (q (w 0x29160d384810371 0x294e0cd81751745 0x21e23dac7b51221 0x2e8446649e793ce) (w 0x2434187897494ab 0x14c404c4a7191be 0x8861108c008133 0x2a4e34d825f1729)))) (q (q (q (w 0x255457ac30f12c9 0x20242a588e695fb 0x219430b89051202 0x2ce629789388a97) (w 0x291c423837311f9 0x291e327841c86e7 0x24aa026c04d02e5 0xf6426e4b399672)) (q (w 0x10a62248428969f 0x1b962e986e50bb5 0xd1c1b182a512f5 0xa141134347868a) (w 0x3c4438497b83e6 0x227c3e64b5791b6 0x2d7e0788984913f 0xada01ac43f0069))) (q (q (w 0x192c05e4b9f850a 0x2fc0e9862e817b 0x10fc27585230c22 0x192e42e84ab170a) (w 0x13741ee88c116ad 0x230626e89c709be 0x157c2b1847d1501 0x2ec612181b49743)) (q (w 0x2efe1a18341008e 0x2b120c9c4070325 0x200a5e7c3e51812 0x1f325f6c27f0506) (w 0x164c0fc4bf38122 0x41419384ef09d6 0x164e1cf88de83f3 0x242c46e8a8912dd)))))) (q (q (q (q (q (w 0x2c5c4f7846e9513 0x49416d811e9813 0x4b4198884685b7 0x61a198ca4311de) (w 0xd844804a43988e 0xd5c4024c119096 0x26ec07886bf11a6 0x15422e4c3996ce)) (q (w 0x2d765ae88d6987f 0x2152623c28502cd 0x280a0cec875033a 0x14da190c7770642) (w 0x280e2b087ef09ee 0x312622484510b89 0x84e10982090b11 0x1ff262acae9079d))) (q (q (w 0x1a6c51584c905b2 0x3162b780c48993 0x1ff647a856711e5 0x26a2462c8c511b9) (w 0x29f43704c6189f2 0x1b86626848100de 0x262453ec39b11cd 0x25b430b84b51372)) (q (w 0x318e41488cf01c2 0x275400b80410281 0x21fc0c380ab05e2 0x1f744dc86d10b0a) (w 0x244c31987b70cda 0x222447f861713c6 0x2ae070896d0a12 0x3842c289d514f9)))) (q (q (q (w 0x167c055890c8283 0x5043ca87dd0cde 0x2444284861718c6 0x1f34414822f119e) (w 0x3ec08189fe8157 0x9c613887cc8283 0x3022368c75b08dd 0x1f323dbc61710fa)) (q (w 0x2294271408b8116 0x20b4237847f0842 0xe7c46780f11252 0x23c404890117ea) (w 0x1a448187cd00fe 0x4444489070c2e 0x9c01488431212 0x2b54482808b10ca))) (q (q (w 0x12ac320447f8052 0x1f7620b87b68c83 0x219430b855d0311 0x4a43ee85248abb) (w 0x26e462f455d8aba 0x1574480482d896a 0x1904045806912a6 0x9c014884308fe)) (q (w 0x9c4a282be804f 0x52c4ff40278116 0x1a43db402980a2 0x14a420b8ab11202) (w 0x27fa014c0270052 0x9c01484b107a6 0x1492014c57f09a6 0x1f74480408b80aa))))) (q (q (q (q (w 0x27fc2588ab10a52 0x134c01380690116 0x185c416408b8afe 0x21940348ba311ce) (w 0x1444ff81571092 0x2adc01380290116 0xbcc2c284b48053 0x1efc14d80f103d2)) (q (w 0x2934558862f119e 0x2a1c4ff84b1018a 0x134c01489090ade 0x2adc43280270c2e) (w 0xa41c289028053 0x27fc05f8ae28117 0x240c013808b00a2 0x2143e640278052))) (q (q (w 0x14654984c88053 0x45a045c43d06c9 0x4e428d40c58a5e 0x2574400893c822f) (w 0xa6e2be85771296 0x21c4436805b10e5 0x132601286aa88ff 0x1f32086c10d15a1)) (q (w 0x14c2ec436586ca 0x2fc5584053887a 0x199c2a045298186 0x16fa2aec33d1832) (w 0x2b6a112c413044a 0x104e3ba8a1f0e72 0x1cf2320cadf0ba9 0x2bc17488d911a2)))) (q (q (q (w 0x2d9c13c82c3038e 0x152419e804b02fa 0x2592161c6a106c6 0x2ffc43c46a193da) (w 0x210441184fc8d57 0x36c015829e8f6f 0xbdc33b402b8ede 0x36e250864909d6)) (q (w 0x9a411e42f7879e 0x10bc2f687930c1a 0x12bc3c3423d8e46 0x18ae32386290c56) (w 0x424083815503a5 0x41e2558ae30a46 0x139a084c62b0d35 0x41c4e5415595f2))) (q (q (w 0x139a083c4ab0d76 0x30a2315c3cf0c5a 0xaea316c4e70b1e 0x18b6273862d0b1e) (w 0x71c0e587e91139 0x61c03685a68c8f 0x72c2e347238316 0xe6c06f4787838e)) (q (w 0x3f607e87fa81bf 0x4cc5b380b10a35 0xbba3c9c9bb0f3e 0x16140708b670676) (w 0x37c46347dd896a 0x124c074838081bf 0x29fc187833c8703 0x1fee20488b88927)))))))) (q (q (q (q (q (q (q (w 0x101c28082cf1401 0xebc4d6866b0496 0x26743978a05131a 0x1d3c2808c189003) (w 0x121424181d914de 0x1cbc17a869f04ee 0x23c23c4485933a 0x1c5a047c43907e6)) (q (w 0x185c5b3833d0676 0xf244e9433d874e 0xe4c1cf88b487e7 0x20b620b8b048c2f) (w 0x3132420c9291179 0x37a236c06f08da 0x108423448439086 0x2b2427184f70ab6))) (q (q (w 0x26ec3b9875b07b2 0x14ac296889290fb 0x22962ee899090ff 0xa5a340c68101bd) (w 0x22d61528c0717aa 0x22f6402806f11a5 0x231e40c806f126d 0x1012351c6a30ac5)) (q (w 0x18bc06f49038f46 0x105620a80de8c5f 0x37a494c9e501bd 0x674390493d9896) (w 0xa3447b890d137e 0x2bdc3f18bee928b 0x2576146899d02fa 0x25b66348c1b0f6d)))) (q (q (q (w 0x16fc4e9c223024d 0x300c5f64225844a 0x218a4f2c27f0506 0x2806432887b0f7a) (w 0x2bba53ec24f14c5 0x2a1e14684910c66 0x2efa1c0c1330701 0x2a4e10782a5060e)) (q (w 0x21e2519ca3301bd 0x12ac06f417782ee 0xad615a80de8957 0x37a327c64f01bd) (w 0x184c2ba456f8ade 0x189631280de8aeb 0xeb21d9c28d0765 0x184c25c43ad851a))) (q (q (w 0x158e14685628973 0x19b22afc28d0abd 0xa34337466d851a 0x19a614686688cdf) (w 0x37a335c28d0cd5 0x129406f44a18942 0x12a625480de894b 0x37a258c4b101bd)) (q (w 0xa3434344af895e 0x1a36146868c8d0f 0x1582344c28d0d11 0xa343454561851a) (w 0x192632480de8d17 0x29721d7c28d075d 0x2ae406f4a5d851a 0x15ce30985729563))))) (q (q (q (q (w 0x2c1a55bc61315a5 0xa3460c4ab9851a 0x2b4e57380de95a3 0x1f6256acbad01bd) (w 0xa3438b47d9851a 0x2b6e5ca80de8e2f 0x37a56fc28d1641 0xa343f04ae796d6)) (q (w 0x2be63098c368fc3 0x37a583c61318ed 0x317406f4b219906 0x264e4c980de96d7) (w 0x26722a9c28d0aa5 0xa344d1499d851a 0x2e561468bc29347 0x12d23f6c7ed01bd))) (q (q (w 0xa3450244b5851a 0x51e1468146940b 0x2c5a4ddc28d1375 0xa345bf4b17851a) (w 0x2e4e5c980de96ff 0x2ff25b3c28d16cd 0x184c2214bad851a 0x1d2e309874a8887)) (q (w 0x1dfa5c1c6131705 0xa341ac477f8c26 0x856309821486b3 0x37a1aac35501bd) (w 0x1f5c06f46bb8d76 0x26a614689a88faf 0x5421d0c3a101bd 0xa345774151851a)))) (q (q (q (w 0x28c651880de95df 0x37a313c62701bd 0x228c06f46518ca2 0x6e614681b89147) (w 0x7921b7c28d06dd 0xac406f41e58c26 0x10de21b80de8563 0x5f2321c64301bd)) (q (w 0xa343f8417d851a 0xe161c280de8fe3 0x1c82571cae301bd 0x1a6c06f4721851a) (w 0x28ae51580de8d37 0x37a393c72701bd 0xa34512424d849a 0x293e52780de944b))) (q (q (w 0x14ea52dc28d14b5 0xa3450e453b851a 0x2d261468b48943b 0x12a5a9c28d16a5) (w 0xa34595404b851a 0x230e14688c29657 0xb8a3f9c28d0fe5 0x184c32e42e38c26)) (q (w 0x2bfe57f80de8cbb 0x37a4d6c28d1359 0x293406f42b98572 0x2f0e3098be6949b) (w 0x115a5a6c28d1699 0x2fac06f44578c26 0x1b1e30986c697ab 0x37a0d0c28d0341)))))) (q (q (q (q (q (w 0x4bc06f485d90ba 0x2f9e60d80de825f 0x2bda10fc21f01bd 0x184c45f4af7851a) (w 0x2c363098b0c917f 0x31ba1ccc28d0731 0x60c06f4beb851a 0xdf6146837c8307)) (q (w 0x37a259c6130965 0x18a406f406580ca 0x28e651c80de8c53 0x229a32fc6130cbd) (w 0xa340d548a7851a 0x2fb61468c068357 0x8fa39ec28d0e79 0x222c06f423f851a))) (q (q (w 0x2db61468b6c9117 0x13d2564c28d1591 0xa3428b44f5851a 0x26614680988a2f) (w 0x11c2487c28d121d 0xa3462d4471851a 0x29d61468a7497df 0x27a226bc28d09ad)) (q (w 0x184c34c49e9851a 0x106e309841a8d33 0x1bc24ccc6131331 0xa3414b46f18c26) (w 0x173e30985ce852f 0x37a33ec28d0cf9 0xa3461c4bfd984e 0x192e32580de9807)))) (q (q (q (w 0x37a523ca4701bd 0x184c1a340bd817a 0x205e1468816868f 0x280a5d0c28d1741) (w 0xd406f4a03851a 0xaee15d80de806b 0x2a2211bc23701bd 0x42406f4a89851a)) (q (w 0x41e08380de8213 0x37a326c64d01bd 0xa345224027804e 0x18ae31580de948b) (w 0xa6a2aec28d0ab9 0x14406f429b8c26 0x36e06d80de80a3 0x104a309cc0b01bd))) (q (q (w 0x18b406f4413851a 0x1f7614687dc8c5b 0x124a3c9c28d0f25 0xa344004493851a) (w 0x121614684849003 0x2102603c28d18c1 0xa343874841851a 0x21f6146887c8e1f)) (q (w 0x22d217bc2f701bd 0x25b406f428d851a 0x37e5bb80de916b 0x19ea4b6c9bf11ed) (w 0x159c3f441f983f2 0x3026186870496ef 0xa0e141827f0015 0x1a5c34a85f705a9))))) (q (q (q (q (w 0x2c5c2b38aae85ab 0x302e27c8954955f 0x272260cc3630d11 0xa9420d4c1b8912) (w 0xa9438b4c27919e 0x214c0cf88729853 0x636039818c986f 0x7de1fb81f70b35)) (q (w 0x281217fc2ff119d 0x33e0678c399432 0xbfa625c04518e5 0xe3a17fc34b1876) (w 0xa24574434b84b6 0x23941b1870495d3 0x12d261dc8cd05fe 0xd6c61e4c5b9372))) (q (q (w 0x1cc4514868898bb 0x318e29781b898c3 0x13c62fc84f10d2d 0x2e6a636c45f01fd) (w 0x2ffc15f4b9b8252 0x2f6e6408bda98df 0x1f2c3d488bb088d 0xc1c18586eb0d72)) (q (w 0x22ec53987049177 0x19ac4c783ae94e7 0x1e442b0498f861e 0xc145154c738e6e) (w 0x17962f2868c9457 0x2aa61778aa905d9 0x233446b881710c1 0x2694019812698ef)))) (q (q (q (w 0x3e0d3800e934b 0x2b8a640c7e7057d 0x1aee35d86810182 0x228c44180bf15c5) (w 0x12ac42e852300b2 0x2c4410b83329907 0x2f9e5f384fd18d2 0x1c437b8a1b0311)) (q (w 0x224c17586b70ec6 0x286e07480ef0e8e 0x14d41e784b711c9 0x158c2278a1b0976) (w 0x220446c890f0a8a 0x2a428582ff11a2 0x12de2b78c751906 0x17ac5738bdb079d))) (q (q (w 0x1942573c56f18ea 0x19a456a859f0796 0x122457f863115ce 0x1e3c50f898d09ba) (w 0x238c51384b70f16 0x320c054856f17ce 0x11ec50d44b788be 0x238c5138c070a8a)) (q (w 0xbfc468888111b2 0x1e4464180a90a16 0x15945a24a1b9376 0x286c5fe864915ab) (w 0x281455d84bb094a 0x17b42b28aa297b7 0x12fc5a74aa398ea 0x238c5138a1b121e))))))) (q (q (q (q (q (q (w 0x1dcc64180a905fe 0x259250dc9bb0f22 0x303433d88cf060a 0xf3c50d85b305fe) (w 0x1ce455d8bdb1546 0x38c47284b5140a 0x237c25b88db02f6 0x2b6a25bc8cd1906)) (q (w 0xa244584a1b8bd6 0x26a424081e7100a 0x237c25b8a1b144e 0x1bfa25bcc8305fe) (w 0x190c16b8005133e 0xf3c2528b9315fe 0x86c46f8c750b56 0x236c2b788431326))) (q (q (w 0x2a425b83d107b2 0x1e9c5ca40059906 0xb5e24886828437 0x2364537889b0435) (w 0x1fda10dc8e311a2 0x29b45cb44b7865a 0x1f0c50246ff8322 0x2e2c16e87b68f4f)) (q (w 0x226e14282811622 0xeb2458c30f075d 0x179a1d6c4b50e72 0x28b22f3c5690e7e) (w 0x2b04489473f8076 0x1a1414b499386e6 0xa9424887f317d6 0x28b651481468d0b)))) (q (q (q (w 0x27b645889ed121d 0x2f72551c5a30cd5 0x11ca560c2bf00f6 0x2bc24dbcbcf136e) (w 0x5c256dc9890272 0x26ea02cc04f00b2 0x6ec58e435186a2 0x2b6e20b8ada95e3)) (q (w 0x2442576caed12f9 0xdcc4734b1d980e 0x132408843739326 0x11da264cbcb0186) (w 0x132427280c30102 0xe6c5a688868103 0x2440448897001e 0x2043e680c301ba))) (q (q (w 0x221a048c4c90206 0x225c0078b4d0fca 0x24423c843d0e5a 0x139406180dd0206) (w 0x1322040c0810992 0x2f2c040810f0eee 0x22c3e640818186 0x24605588648117)) (q (w 0x22c0e781d30bb5 0x2045428439004a 0x20626484e50186 0x2f7431183910ed5) (w 0x220c3b0818b0ace 0x1a401287990e5a 0x22e061848901ba 0x281435f87c308f2))))) (q (q (q (q (w 0x2f2c09e876f1376 0x139404084ab0aea 0x132427283650992 0xd961cd88e88157) (w 0x1afc3e1808b08ed 0x1dbc27289bb140a 0x15d4055843b027a 0x13242558bcb0102)) (q (w 0x171454f887a8117 0x2ae0a387ab15f6 0x2ac20b8bf308f1 0x21cc24485cf14a2) (w 0x1ddc39640ab90da 0x21c405584a1136e 0x20426484e50186 0x132427283210116))) (q (q (w 0xc86187833c8157 0x2c1c1e680811755 0x20604584c909ca 0x1660cd80591745) (w 0x374045caad14b9 0xe4626484e50156 0xf3a1e6c013057d 0x26cc218804f17c2)) (q (w 0x20425083cd00f6 0xc08784c909ca 0x2f2c1c8819b0186 0x3c08181ae8007) (w 0x139406180dd0116 0xe26480030156 0xc007c8f90f99 0xe5ff84c909ca)))) (q (q (q (w 0x1272027c27b0579 0xd4425e80b5178e 0x10403983d91592 0x138203dca5d16ce) (w 0x1464210846101e6 0x1dcc2ac847d15ee 0x232040c9bb0f3e 0x30ca045c71d0006)) (q (w 0x17040a387ab17d2 0x26ec03786d08157 0xeec1dc83a310ce 0x1f3405582891016) (w 0xe8c43340ab922a 0x59419d83ae8187 0x43e47f87450352 0xc141878b111249))) (q (q (w 0x1ce44dc8585021e 0x43e0788b150eea 0x4c47f8bff10ce 0x245a0d7c7e511d2) (w 0x2ae05581af0116 0xc20b9c14b02e5 0xd8c3a8852f0452 0x1aec47f83cf1232)) (q (w 0x15bc5b583950562 0xc61cd88e9077a 0xc620d7c39511fd 0x9ee1b189651526) (w 0x1ce4360839511fe 0xc415286230f8e 0xb941de891b077e 0x2ac48f839b11d2)))))) (q (q (q (q (q (w 0x17ac44d89c28063 0xaf662e88b08563 0x167c1ad8453131d 0xe462f58609187a) (w 0xe441338a951465 0x249415e872f14ce 0x17ac1ca88ff0562 0xe6c4748031124e)) (q (w 0x2ac48f83bd077e 0x6be0d481ae8063 0x99e1de83bf1529 0x2c3c49242b191d2) (w 0xe5449388ff15ea 0x2c2c48c82b115ce 0x202c144839b11d2 0x1bc39c89b90f82))) (q (q (w 0x2c5418187750eda 0x6bc018891701e2 0x2ac48f83bd0772 0x22c08789168063) (w 0xd94018891511fe 0xeec08b4031872a 0xc445b40ab877a 0x219c1d188b68063)) (q (w 0x12ac4d740318062 0x23a45858918821f 0x61c094839b0cc2 0x3e448c411781e2) (w 0x219c1cd88e90156 0x2140d3880a835f 0x26e451a8117035e 0x3c456187750eda)))) (q (q (q (w 0x45e48b83a310ce 0x167c0d7c9231015 0x1af4237858700de 0x3c4561877113de) (w 0x245c1df83bb0772 0x24540618031123a 0x1bc0d740c3822e 0x2464087891508de)) (q (w 0x27bc4dd879f0156 0x219c1dd83b9162e 0x30c1cd88e90746 0x1af458b40ab8b3e) (w 0xee405585870187 0x2ae018891d077e 0xd9405587a704cd 0x192433b40ab916e))) (q (q (w 0x2aec3d680ca821f 0xeec1dc8a05162e 0x247c018891d077e 0x2342018c9210156) (w 0xc645b8031073e 0x148a055c4a517f9 0x2ff2065c433164e 0x10f432841178952)) (q (w 0x1dec2df802f039a 0x6be2b7860303c2 0x99e03881370311 0xac60c38981075d) (w 0xd962c38b330c45 0xe460c489810765 0x19bc33686371171 0x2c9c2d5859a872b))))) (q (q (q (q (w 0x2e141fb834f027a 0xee623d8560827b 0x56e29283e902b5 0x2ac21ddc9c5079d) (w 0x14ac59a43bd8872 0x2a21dfc0310a5a 0xfc61e883f10fc2 0x30121fbc56f0c4d)) (q (w 0x184c59f44218ade 0x1d4411c87cc8863 0x281a21ec56f0862 0xad413781ff03c2) (w 0xae4316862f1116 0x10f40e784af0576 0x15bc21887510842 0x4cc00c8c1e83ff))) (q (q (w 0x2d9c1a884f70082 0xc424880cf14ba 0x161c20186688573 0xe2c13142bb8b42) (w 0x72c5bd889884c7 0x13e43514431838a 0x99c3ed887e887b 0x26a456886bf08fa)) (q (w 0x2102229c0311376 0xc42aa887f0806 0x8864d382208807 0x11861778a23030d) (w 0x24320dbc39d036d 0x16c40fb446f850e 0x12965e588de893b 0x12f6486896d0e09)))) (q (q (q (w 0x90c1078b7d18bd 0x12f44a286bf0542 0x26ec5b3817d0096 0x23dc43a895b1142) (w 0x24340ce896d10aa 0x3c45b344c98062 0x21540cf887489cb 0x12f4174817c8b43)) (q (w 0x237c4b688f716ce 0x4a400987cd073e 0x52c2d0887502ae 0x55e291815382a6) (w 0xa1c3e644bd8962 0x266c4874287876e 0x29d423289a8876f 0x116c0f686b48b43))) (q (q (w 0xc4078874505e6 0x13263d784c88b63 0x122407889c106a1 0xe8c43a84ad1286) (w 0x16fe03485938b26 0x20542df81a714b9 0x237c0788593010a 0x250c1d18875073e)) (q (w 0x54c29187cd095a 0xe8e07d84ea82a7 0x11ec1ec820b0371 0x1adc37c8a5f03e2) (w 0x4d403985a10d6a 0x26ec3ad8b6714ba 0x4c48645938062 0x164c313c1a90b7f)))))))))) (q (q (q (w 0x1c5c38982f30412 0x256c45080a7140a 0x23dc15281531266 0x250c07884bd0fca) (w 0x55a25ec4a510ea 0x55e5ff84bd095a 0x12f62978c7312c9 0x662316c0fb1279)) (q (w 0xa9423041998f82 0x1fa2324c8f717be 0x250a328c41f188a 0x2f2c46f862709ca) (w 0xefa38ecbff10ea 0x19b42af84db058e 0x1b6c200898d0f16 0x154456f8b310dbe))) (q (w 0x6a4396c0f102ca 0x237c4ad890d14e2 0x10241df476192ea 0x19bc2af84db058e) (w 0x1b6c4c6878b0cda 0x61c56f84610dbe 0x58f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(1,14161666199),(2,4766908530817115286564888622915607),(3,98967590600839),(5,98967590600843),(6,9335174030109292625998),(7,13893157009),(9,193),(14,309521584070535900715876286496),(16,1085494518219350198),(17,1040418382992457758),(19,8670956108524597166144),(20,13892722831),(21,8523413693780991590574),(22,8043694749126906568850),(24,67),(26,8670956121169920614514),(29,1135044011469906035),(31,309515235402071392051897032733),(37,32989308600346),(38,539798683504857145659517730962),(39,1139512972521398418),(40,16980582514),(41,129758144356491),(44,7490242871925884936225),(45,111829881547431942942285874),(50,616562451916671906465533198450),(58,193138594659002634868287946758),(59,70728027169676516144496746),(61,18943588250979731433760804757630607382),(62,139104932528309),(64,16617195864489124752838068570528423962),(65,9335174030106943537182),(67,9334597485234819104800),(69,15503909071),(70,127008023109782),(71,8670956121173276352647),(72,614089290961820442122248937536),(73,136904701190297),(76,247615513354708236595070492701),(77,8707786551777073176713),(84,14362787926),(85,1121520566727778418),(86,13208413748962376736809),(93,846764701413171340),(94,136904365744242),(97,359),(98,563016479982411856),(100,14429872275),(101,581898015085780434982102319242),(103,517963990832963606),(104,1121523315976560841),(107,113812943519879),(109,1121514519010951282),(111,136901345615986),(113,963870386419859479),(123,118477903405421912725274630),(124,129207314800782),(126,8670987648569691291822),(127,139104932995150),(128,544986136809275417),(131,66196621561622239141576818),(132,76473745587105728426328178),(133,57491443542417847953778846112267059206),(134,968389382498607239),(135,136903493353586),(138,1035946125889749192),(139,1121520566324584562),(145,35737819283481),(151,1022612221130992629449635618845),(158,596756922334663842718372937863),(160,7932964726946336424000),(161,1135007172125237302),(162,70728027219221609805037674),(163,416),(164,707150362641645626),(166,1121524415823773900),(168,517972787932479526),(169,131956093870227),(170,9187577554025263587538),(171,16107921555),(172,14020088512500852293692),(173,8080583733674698309770),(174,8043708259925788049435),(175,136905372278937),(176,8043618172539877081231),(178,10551929453568162258970),(179,9335137998015349260457),(180,139104395567261),(185,8080520668986196787347),(187,1116979579207753758),(190,32989308665882),(191,8892371075658583056529),(192,10551929453568162258958),(193,8043744285425212391538),(195,1288047087694594070),(196,1288047087694594062),(197,1288047087694561294),(198,10551893411576601034759),(199,29922832695026112912244742),(200,11437499272096421175334),(201,25942769225122153660669548427196984680334556897306),(202,12618090910408166268998),(203,66196141630987508627423274),(204,126034796857414182844719159),(206,1080950782457028641),(208,2398346975798534291481),(210,16175169709),(213,19647221500728248306376718),(215,23021416407076794149391889443272594995096633622642),(216,105563720712225),(217,12765664863547799822362),(218,32040223802813787805122570),(219,1040449724912812182),(220,6174670880),(222,1121523315976626377),(223,869295894763380881),(224,869298093518168209),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,13355924648406880313355),(235,1819512526527094794),(236,14905419600110310195234),(237,92918531571846),(238,9298240006262598221958),(239,99515601338502),(242,9335169526508390031475),(243,139104396075184),(247,127008761258150),(248,1324114368224616454),(250,14698078355),(251,1044962121572753543),(252,9187518998431128805529),(253,1040455773166362759),(255,1058472920454709362),(256,1139547610493149365),(257,1085481322133446801),(261,1504253408134668358),(265,1612345298024603689),(266,1139547061341495411),(268,35063091916325800731099158),(269,62478746290120709115696003224871436342),(271,8523382168583935721586),(272,9335137998015014060238),(274,74962256302711064495333524),(279,1116998272919207993),(280,1342130966025822218),(281,15772000427),(282,53199119357155448965939336),(283,37783138130469271665631246),(285,1040445326933483655),(286,8892389103253648261258),(287,3357573164031870754841),(294,1058472919582457970),(297,98967926169768),(298,9150512907648506642489),(299,1049465171444646094),(300,846853145309220564801958363154),(304,138554573168781),(305,76473265746556739791331473),(306,8670956118424497135763),(307,10551947481160811274251),(308,8707921662516351344815),(310,7416298266895443984529),(312,1400975),(317,53175488817531951890484530488921219104),(321,810745251450986635),(323,869298094524858513),(326,8080196385067437056042),(327,8892168412026620747834),(329,103367400792108542871592982),(331,63779392602162),(332,7084382987553988771984),(333,1666451723256750181),(334,9135121246392914320891094153031535434934031302662),(335,118211392749703),(341,11289668611578937106450),(342,132506654679089),(343,282270278373146871828672757766),(344,19647258430245742634549270),(345,1058472916629209118),(346,99517816004722),(347,136905372336297),(348,2332729671694228797331117286088726),(349,113652235457531251960594505),(350,792358098593123057195991621664),(351,105563720646689),(353,3691708065215589379378009461702673),(355,164715609117140443418213485426012663791638),(357,8670902071378999722038),(360,6752323570481717518472),(362,1139543210299195573),(363,6937391256114866212516770131591240),(365,815239503753166984),(367,8080633274921410183302),(369,74962256293718162583183475),(373,123615100291544634567647238),(378,11806479223652350337056),(379,9187446934790850691186),(380,114859759342597481028821024),(381,1139547611030405333),(382,122407096840658888262115334),(383,12214255649),(384,1058459725644292241),(385,26297162157928485549760526),(388,123617129618052973334986786),(396,11806479192865622065184),(398,9298140903427403153440),(399,1139539913509396685),(400,36572404385814731508932630),(402,16980582581),(405,9150422813659686715424),(408,8043618172539943247899),(409,819754099772031030),(411,9187523489386238115992),(414,19647221536770239666315286),(419,777502511240898437642916806682),(420,132506990272655),(421,9298023808194401697969),(422,12765561280205473407007),(423,127008022642823),(424,47834259308566),(425,1035945575932559499),(426,120407060537458),(427,10551893412126692425745),(428,4243215057748501389391),(434,7505377983404543734616880419979314),(439,3394561215127013769238),(441,1135012671697158205),(442,2515266397298923014271456770277404),(444,1139544862318485692),(445,199018785882147),(446,35737886392352),(448,856757880895007686586643243027),(450,120410952908914),(454,7084401006901038776476),(456,19647110820264355939172366),(458,62476170258210127769589112657001414690),(460,1585317101915709472),(462,128107534688406),(464,986400482003206258),(465,118211594100883),(470,35738154893360),(471,1441187618913452064),(472,1441187618913386528),(473,1441187618644951072),(474,136905372827879),(475,1292599619683541024),(476,1585317651671523360),(477,968390481808662663),(478,8670956121173276180594),(482,16712007737),(483,14794739153262386675778),(486,10604380193),(489,129207314391179),(490,9335173992173523943454),(494,12617969311018801094687),(495,12214255646),(496,12027736546106405347334),(497,1085496717980852429),(500,14698496147),(503,1085496716369977517),(504,69823103931107737904537631),(505,1139547061341700301),(506,856725236208822013031818412063),(507,76171477279255116050219122),(508,10551947470165694996494),(510,1049465171377447046),(513,117269752556261899925921871),(514,108816532174561988472799270),(518,8296332496021207130562548075782162),(521,849264650346164774728439889952),(522,1053962723623813234),(525,70730646814484620961644594),(526,139104596959389),(528,1058472920454586482),(531,12175256455500821782538),(532,262473514573408822846990909450),(533,6494042131851751071879),(536,1612415116274950179),(539,1139534962686836850),(542,1585333595127021600),(545,70730241085246973819846771),(547,921139219441970303187357696050),(553,2028466292051599846406918072688663),(554,32947139713105627036581922),(555,1067473522573025395),(556,1044962122311000233),(557,1819518574713471015),(560,16926990841650492131721238),(563,14362001441),(564,1504246261309063238),(565,1504246261309063182),(566,827030392371196752716760342545),(567,1080961229093216320),(568,986372986695770134),(575,7505070978810781734718419558088734),(578,20771641853313843406429512800655376401),(581,28723126303),(585,8295815049477050233384640035700768),(588,12470404365078758055954),(589,12470512451469814947858),(590,1121523315238051975),(592,118211795902578),(594,1966134),(595,16616952421097869300463539164922773535),(596,117112149532786),(597,120410953375858),(599,118211661160562),(600,120410684416114),(601,69521278363136448215449715),(602,432),(603,75262495293066586417733690),(604,981901281160478835),(606,37782289530702285125386272),(610,12618090908207934595091),(612,72542633564358457529622546),(614,7859263322892843270280),(615,282280555275775397087943393298),(618,297140974714950986839901093940),(619,4612095893826194112543),(621,1585335794418778144),(622,1540279456911474758),(623,1540279456911474710),(624,1540279456911376406),(625,1540278906820018198),(626,391843406298734618),(630,7563957791726800871560),(632,16980517037),(634,409845160357371918),(637,963872585039945786),(638,1121528813870399654),(639,563016481593032760),(646,986406529585987784),(647,127008761233447),(648,13651113095330338922551),(649,13892698187),(650,5111783787106199810167836115632335),(651,58830449360938),(652,1558296054712582170),(653,1558295504352788506),(654,14698602643),(660,1058466322848080019),(665,12212194965348715659298),(667,15052993575241854238749),(669,206716307021912),(672,68727262109756),(673,1540278906819895321),(674,1585333594590093344),(675,35738154893343),(676,562985691509030944),(677,539804123892523433964757057568),(678,37783211921949166198521888),(679,3813882065134531181969828853543102339344777250),(680,26599578080272879938953242),(681,27506272499040244306853919),(686,37783396389404197280776224),(687,193520221224992),(688,193520221159456),(689,193519952724000),(692,194620672491619),(693,194621209395299),(694,616564261504849560192244039702),(695,129208120270962),(696,15705358563),(697,15436898419),(698,15705333875),(704,120410617774219),(705,916146359274931756155043266610),(706,3547447),(710,108202661326179745518772275),(713,136127403725285994049282505562781470867474),(720,3247018813573319278607),(722,12322888959833657188366),(723,117570471193471488694116358),(728,421969577030705656456758333513648002187274),(730,1040451924875903126),(731,132504641470633),(732,76473745650164370754699433),(733,1121530463741853896),(734,2454431560583041301546289728946210),(735,1966144),(737,16712081577),(743,1103501769634365555),(753,63475173277808086433841299),(754,14020088496555383291949),(755,4021867645710920941612),(756,2515288694122941222529935329083398),(762,8296213655892576140887563882840074),(765,1121528812594921645),(766,76171182140358783877128334),(767,132506923163821),(770,2312442301262406305528384630046738),(771,7018337715373481954060030612308060),(776,98416425255046),(777,118211795402866),(778,562985691509047338),(779,1499200),(781,104576326593708772664172570),(786,134705409843314),(787,16106397727),(788,1139547610090717298),(789,75264155635162102235725938),(790,118207768846450),(791,124258908258418),(800,9298240006267967348906),(801,8338874179505261527154),(802,10884029392041627942946),(803,1630431714076123171),(804,4868318102952822942996223997763606),(805,129207314866290),(806,139102516641906),(807,139104664068210),(808,901329760961706433389148102732),(812,13208386729564038815782),(813,30225285546889652440727562),(814,9150688560678224183411),(815,1135041810433212531),(816,129207314800794),(820,1693419988130267224),(821,1693419988130267192),(822,1693419988130136120),(823,1693419987324829752),(824,1121498023584948377),(825,139104932561077),(826,1121530463808970936),(830,14020088509751536082989),(832,1017933926738837618),(833,846849518089030855946956030024),(834,37783175023969513712836634),(835,1711436585663037532),(836,1711436585663037500),(837,1711436585662906428),(838,1711436585126035516),(839,11437373169657520111647),(841,1080966172868272179),(844,9187460449436949430387),(845,139104932561010),(846,563016481593196636),(847,11806461178465904492561),(848,13023964301730452537376),(849,1585333595194130464),(850,19647258394216945615552526),(851,37783396389389903293841439),(852,14351864145614343323654),(853,16643981342),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,8338914727845095194738),(862,3481959),(863,3514655),(864,3547451),(865,1450127),(867,569518312461471699435135221875),(868,3481873),(869,3186967),(870,132504641413265),(872,1932087675817869326),(873,12618523254323059023903),(875,3318043),(876,3514653),(877,3383583),(880,31133049944347491539533841),(881,2434136759790973803798492227059736),(882,1058470170803470504),(883,14499591230488700059682),(884,792729752825061391),(885,14794739135668052885538),(886,14499591248083033849922),(887,4125806661722910743014263376384913609589063714),(888,579425458704447166655320440862),(889,11843327642267988451354),(891,846853145309220565352855535686),(893,3350823),(894,1751932143837470730),(895,284755831075917288663650066470),(897,30225064172449968842620944),(898,35738154893344),(899,3186995),(902,3350835),(903,940931153109499728499986358304),(905,3449143),(907,30790016974870),(908,6491138615640113003696900110884896),(910,16107880474),(911,3416379),(912,35738154827808),(913,7890565457472423925014783756255249),(915,9335174026812368273522),(917,2515266397298923009767857142906908),(918,164715609117140443419357188074826734231578),(924,3547457),(925,3187015),(926,1193225992035504769351963476334033625973735442),(927,623997044324473768516387455091),(928,8670987639222433071242),(929,3285329),(930,11437373169657520209951),(931,15052993570294320398402),(932,3318099),(933,986405980367044723),(935,14942313105852063088706),(936,129207784546474),(938,262466865186225991416331452422),(939,264946977058590268120166260767),(940,4464634533977860276256),(941,3514703),(944,41210936123061253877565782153930989594),(945,3187027),(947,1058470171138973835),(951,1040455773166624934),(953,3514711),(955,14430101639),(956,891425031574011810672575840326),(957,9150666051479267508390),(958,64985297241889629805297678),(959,1058466323318284403),(962,2515266406971510306941989988876316),(963,199018853261347),(964,131951194357894),(966,8707921672960638042284),(968,3514721),(969,409868250168680467),(971,1116972981198831736),(975,3514715),(976,9298240006267967209642),(979,371),(981,3416427),(983,1080966175754780699),(984,9335137999114055860430),(986,1116998271308333089),(987,9187564043223227007144),(989,74960116241692341310070841),(990,11806479192865622130736),(991,8523413693231168536710),(992,3416435),(993,3449203),(994,26296202859679909463449614),(998,174),(1000,27808651491856696322809878),(1002,118210789040281),(1003,1121530462801936498),(1004,396360199998488593),(1005,117570471175457090184601610),(1006,18438295717155610491609113),(1007,68725584363552),(1008,396364600662482975),(1010,187),(1011,16174686353),(1013,1558295504352665629),(1014,9335020892325443477618),(1015,1585315452715278367),(1016,11806208974138932191257),(1017,517946946456313882),(1018,37480722140563735033741346),(1019,837768498281513018),(1020,8670987639219748421766),(1021,31738066265495212992593954),(1022,8634112156672665083962),(1024,1349336658592734821139891561664246735689760800),(1025,810742502202261534),(1035,409860003831472142),(1040,864790096045736000),(1041,124806650757288),(1042,16107560990),(1046,7505387883296789250697935456788507),(1057,1058472919313989746),(1062,1414190210337841178),(1070,120410953302130),(1071,30225396254380090508771338),(1083,12482723894),(1086,2089335804690251615226250368565254),(1087,14315123812294747291714),(1089,819735405792378934),(1091,837749804301860922),(1093,1058473471284396146),(1095,927840490828922958),(1096,549957784193497929607120731413282958934050),(1097,14315123807345938333762),(1101,1121528813869998255),(1103,139103993348269),(1105,120410952753266),(1106,1067421837338091579),(1107,11806208973589243486237),(1109,981886983817895994),(1111,1135006073687965820),(1112,11806461178467179749408),(1113,1139543212648366256),(1114,1121528813869924466),(1116,31738066224962816346259490),(1117,33801217365467661710456948560858443338369357676578),(1118,7600878292668978028559),(1119,9298276019114752237646),(1120,846820507706706249576388157522),(1121,34760011924706101771370518),(1122,8634112154473641828406),(1123,9150512881256066441231),(1124,16644497528),(1125,792729752825872427),(1130,950361788171845811),(1136,309519769796236659144075239438),(1142,1117010367815032890),(1153,117279012911864392695742502),(1159,1585333595462623264),(1172,1139547609016713330),(1178,120410953392282),(1181,8043744286519219970071),(1182,118207567519858),(1183,4665484102188652763256395961466894),(1184,792729751214448679),(1187,12765628834200420999194),(1193,13892706439),(1198,37783175028475312430604314),(1202,11806479192865622130720),(1206,1080969476168712253),(1209,309519768837001462063827255318),(1212,2028471242300489109506482273075206),(1213,72846340961464289745772680),(1215,111833718681880553656836146),(1217,7018293144695921571928420030791706),(1218,14362820694),(1219,136355549216857),(1220,10551947470165694996502),(1221,2332724718724998253256490438705158),(1222,3449209),(1223,36574286156377732552253472),(1224,563009333223759931),(1226,563016481593065532),(1227,16174686381),(1228,986405980031524979),(1230,413),(1231,1085496717980590253),(1232,120410080518283),(1233,66528238829624),(1234,58337017197027276717432967),(1235,139104396075189),(1236,5906235424),(1237,3383611),(1238,66527433523256),(1239,129207314825423),(1240,32947139672586426409041964),(1242,8634112159971199967296),(1244,3547423),(1245,428),(1246,86441553801716306798895135),(1247,1080969474154668091),(1249,1121528814205984944),(1251,8486430102296889712670),(1252,104576031409769848825667615),(1253,8080619762471717273746),(1254,8671005662968670707912),(1255,2312442299146564760276648040136722),(1256,11437526296992653131814),(1257,8596943934656875757704),(1258,11437499272096421175318),(1259,1053941280395296874),(1260,14020088512500382261301),(1261,118211795427475),(1262,139104932921525),(1263,2629947),(1264,37781330205429911647502367),(1265,139104396075240),(1266,58035080966602087740874785),(1267,9150449851754554531870),(1268,3894613869526935537662992150954014),(1269,98967590625448),(1270,36573400636101000828477472),(1271,3481935),(1272,8634058098081557733406),(1273,454634856505781752285016908601761049657410),(1274,1639378441399263276),(1275,1134987379708313724),(1276,9297870661063897899023),(1277,2842939),(1278,309504657042854804172140847118),(1279,864771402066083904),(1280,792357794553666578273781809182),(1281,67797767440825499851512387776335306781),(1282,420),(1284,8080642294766793973914),(1285,136905372401833),(1286,1558314196654440474),(1287,139104395829436),(1288,3383607),(1289,36574286084320138514333728),(1290,66196141946249932333359162),(1291,1085494517279613073),(1292,3449175),(1293,1139547611097555058),(1294,409875946682949654),(1295,3383639),(1296,1139543211104600252),(1298,517972787932512298),(1299,1117010367546597430),(1300,3416445),(1301,139104931954745),(1302,381),(1303,1121528812528042168),(1304,1139547610090455154),(1306,3416411),(1307,968367938397724810),(1308,139104932921458),(1309,123323642009937538569273382),(1310,139104395829424),(1311,1966110),(1312,1135026963468754974),(1313,27808651527870649867649046),(1314,50582836731921),(1315,139100368904306),(1316,75264524642109965081100456),(1317,12885426230),(1318,1017933924591100018),(1319,9187537021625127215218),(1320,8633787858466026315806),(1321,7084396487906167980065),(1322,9150449853955188408377),(1323,8670987641972487217325),(1324,544971292731113504),(1325,74960116142554318387806238),(1326,17594266599438),(1327,15052993573043837698114),(1328,2028466290842674116885172300431366),(1329,32947139636544433371283490),(1330,1067448230181216398),(1331,3383667),(1332,9150404801458388541468),(1333,986406530055766216),(1334,3039543),(1335,14942425704639981224002),(1336,1117024661869609017),(1337,2268361310998258012579972415878424698374096960626364792864),(1338,48384350666774),(1339,9298275992726473170974),(1340,9150639008432972570679),(1341,13651153631026661179442),(1342,32947139636544433706827810),(1343,123617277192009961460531234),(1344,15053106169082238533698),(1345,129207784136843),(1346,1058466322848465038),(1347,4612231017210795745367),(1348,792356587177400500631468638240),(1349,1139543212648317098),(1350,1058470171944280203),(1351,1711436585662898236),(1352,139104597450987),(1353,52174531574135881825911143057186021425),(1355,1121528812594897041),(1356,16980082805),(1357,16980476085),(1358,11585073225236054728730),(1360,1324114368828596230),(1361,13872496542763081728041),(1362,1040455772629491847),(1363,1135043460169924701),(1364,93702598165047054264844328),(1365,11289920815357093109783),(1366,13893156879),(1367,517973337956999210),(1369,139104932765884),(1370,139104932503705),(1371,1135044010866016371),(1372,37782916774058281973399612),(1373,3449191),(1374,129207314800787),(1375,968390482010407111),(1376,62568995426430379329896481),(1378,118211393175753),(1379,12885426206),(1380,463919145969901590),(1381,129207314800775),(1382,16710967353),(1383,1117025214578606280),(1384,6174736416),(1385,120410818691186),(1386,13208990287238907355206),(1387,12470512453119216607250),(1388,86441406191729420733243409),(1389,61356343022191452939870230),(1390,9187527987488173162550),(1392,9187577559522016379086),(1393,120410952876146),(1394,129207314784410),(1395,9335137998015349612658),(1396,1121528811856715921),(1397,1085466478256726161),(1398,1135043459901522009),(1399,63779392733266),(1400,5792971277609987088523),(1401,1085496717511073962),(1402,96718677800160054364004384),(1403,50583642456090),(1404,1139547061006008435),(1405,68725584314442),(1406,6490985157319089344654892337651744),(1407,1099007517198532722),(1408,1053962723422486732),(1409,16926990841650492131688462),(1410,7505387856700126030729720984199195),(1412,9002979499001490104468),(1413,86441553801713007995387935),(1414,9298280541963484291187),(1415,136905372786864),(1416,136905372786872),(1417,465522895143708307142464802077541291606022),(1419,424),(1420,16174678121),(1421,1053962174002225353),(1422,9150449799522517778464),(1423,9335169526511208923336),(1424,1139534964968824946),(1425,1139547610761756872),(1426,10551803340134145040406),(1428,8523382168583599734931),(1429,11806208971389213605905),(1430,139103992914077),(1431,1139539913509298381),(1432,26296202859679909463449626),(1435,127008023060630),(1436,1135026966689980494),(1437,136904701657257),(1438,14955417426364607916704153666395979791),(1440,1062978719373934731),(1441,1139547611097522345),(1442,13208990287230585815110),(1443,14429577351),(1444,63140865388218089759925032312006836290),(1445,11437526317883373985814),(1446,409860003831472150),(1447,12618036865563303231567),(1448,9187500967539139477657),(1449,50032946708506),(1450,8707921672962785788105),(1451,8486322015906839584791),(1452,9334831712004035788945),(1453,2535548816574497813508442351271970),(1454,8043618185727237677083),(1455,963872578529910807),(1456,120410281820299),(1457,7563885732483294199953),(1458,4787188470283307714630369542381708),(1459,17594266632214),(1460,132506654736553),(1462,7870367244415686452791706793541649),(1463,6752269527285920612497),(1464,11584848044704326213661),(1465,7637672708777528352904),(1466,9335174029561348849864),(1467,109412029908202684592807978),(1468,13872496536164938293303),(1471,32438948806682),(1472,3408064),(1473,981902930159935603),(1474,14430126215),(1475,13893189703),(1476,13893189767),(1477,136905574195431),(1478,7859141725703172726920),(1479,131953476337832),(1480,127008761307271),(1482,113652309244507546731610184),(1483,111829881506892948957519927),(1484,109416679050727388246532170),(1485,120410079911963),(1486,14429085719),(1487,136905372328105),(1488,1010265462141132818458998226976),(1489,105563720744993),(1490,981890282352779328),(1491,1450155),(1492,129207784562827),(1493,1053962173465329862),(1494,517249969341432039186687935647780430217282),(1495,708177872841491411418101317646),(1496,32040223802816536584192010),(1497,76471642491624498616574016),(1498,981883686357368922),(1499,76473450479738993235148974),(1500,284753715345052498618726211606),(1501,1139544862251368652),(1502,9298140900131283918875),(1503,6368939089060312379133258705018920),(1504,136355549724761),(1505,626472622171607639805522198643),(1506,12765561280206010277919),(1508,1000285777286429109445917474850),(1509,183),(1510,129206508986507),(1512,56825306493165181198278796),(1513,14698102867),(1514,74962293205176722878677106),(1515,927847086958428193),(1516,1035933478015516705),(1518,7084261373319203307553),(1519,1080983769818849307),(1521,282280555275775397087943393303),(1522,203417369329699),(1526,517946396431958042),(1527,17044175241230),(1528,74962293200719308108980422),(1530,8486466157489234174016),(1531,2454419169696856929128845819527184),(1532,116006866083914),(1533,14430027799),(1535,159),(1536,76473450479738995181469900),(1537,62266394973562410019053594),(1538,127008761372807),(1539,66526292607008),(1540,292766964819165209),(1541,1117012560395837527),(1543,8486488680436583743688),(1544,7600923335263932358715),(1545,27808651527885493341773846),(1546,1053947876525031457),(1547,981890282486972449),(1548,14020088509751603241019),(1549,104579868404599722252656671),(1550,105564860842038),(1552,9335174029561348923596),(1553,14698561563),(1554,14698496027),(1555,579425458704555253046377447483),(1556,517946396499173398),(1557,7932820613957418115208),(1558,14630469686),(1559,16711614581),(1560,16711065657),(1562,475421871420022898149662179361),(1563,1053929184693141537),(1564,343),(1565,9297996782740225589302),(1566,139104396075196),(1567,1062962221598998667),(1568,1058462474557784206),(1569,1292580927314640918),(1571,9335137998015349252265),(1572,1630361895557537869),(1573,104576326557677773400432651),(1574,10551893412126692392977),(1575,1040451924875927757),(1576,96768433111182),(1577,916177787583101432530488442964),(1578,1121528812595151024),(1579,9298280541963685626060),(1580,14430126103),(1581,287),(1582,139104396075069),(1583,10551803340134145040398),(1584,1445724207648178236),(1585,68725584298016),(1586,127008022667399),(1587,130306826453197),(1588,136905372786861),(1589,9187564045425672847533),(1590,139104932995279),(1591,12886081569),(1592,284752505349182113926925770781),(1594,1085496717980950733),(1595,65893320177534707198853134),(1596,9335137963375833579550),(1597,1121528814004502732),(1598,1085494518957662409),(1599,16174686377),(1600,1085473075192119329),(1601,986406528108871734),(1602,132506923630797),(1607,139103993151661),(1611,120410952933523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d416384af18b1 0x21d44ad815712a2 0x1c745e588df17fe 0xefe1d18836858f) (w 0x12bc46f82c70626 0xb1e5e589750e3a 0x68c41b862d0e39 0xb1e1638bff10ea)) (q (w 0x12bc16383a3130d 0x112428c42c78e3a 0xdbc36e84cf146a 0x141c29781871486) (w 0x20dc4bb81a30a06 0x37406080fb1252 0x25444ad80a709d6 0x12bc2698bff10ea))) (q (q (w 0x29e16381570e3a 0xd6c1c381a11219 0x1e2c26d89770d36 0x61c50e86db10aa) (w 0x29c1df81a301c2 0x237c38e84af058e 0x21d40ab89511796 0xc435740a797fe)) (q (w 0x601880008183 0x1ada0d0c0310d69 0xc42fa42c78062 0xe1e018878486df) (w 0x1d3a1d1c031078d 0xc444943bf8062 0x133e0188746878f 0x1aa2281c0310dd9)))) (q (q (q (w 0xc435645078062 0x1036018840c8beb 0x1352354c0311759 0xc44f944d58062) (w 0xbf601882fc8d5b 0x16f2175c03105d5 0xc44d845bd8062 0x1ad60188a6e8d5f)) (q (w 0x2a022a7c0310a9d 0xc401f46b78062 0x1b7e01887da807f 0x14da2d3c0310b4d) (w 0xc45a445378062 0xabe01882ae8ddb 0x17a238ec0311679 0xc439e45e98062))) (q (q (w 0xa76018829c8e7b 0x297a253c031094d 0xc404c47478062 0x1d601880748133) (w 0x2e820c9c0310325 0xc4501474f8062 0x1c8e01887228ed7 0x12123b6c0311001)) (q (w 0xc45ad44858062 0x1dd6018887e8ee3 0xbc2018c03100f5 0xe6c101407b9556) (w 0xcc60bd83308407 0x11d204cc19f0131 0x233a044c0890876 0x5920cfc8e70fe6))))) (q (q (q (q (w 0x147a21dc0f11886 0x117c0064785961a 0x279c4f488788f33 0x23d457a896e8f5b) (w 0x1f6e4b888dd1216 0x1f32181c4890605 0x2af43fc40898112 0xfa404481d30112)) (q (w 0x13dc27983868fd3 0x27bc0dc87ef0416 0x1fbe4ce878b162e 0x11f4167824b1171) (w 0x268c4d6854706fa 0x22b43fcc1a9180e 0x2006472830f1292 0x1962405c507078d))) (q (q (w 0x14c11e40c38186 0x113c4bc423d8bda 0x186417746598802 0x297230cc30f0cda) (w 0x2f2c47245a18b42 0xdc418b86b08cdb 0x1cbc17a872106fa 0x131438e4841933a)) (q (w 0x75238ec29307b2 0x1b7c41241d58846 0x256c47b835d0d62 0x11c1a148259142) (w 0x6a443a43438682 0xcc3c44867921a 0x6ec0908125019a 0x5f41748b6690ff)))) (q (q (q (w 0x67437983b09127 0x23dc486896d0f5e 0x1af43e188ba833b 0x28141be856706be) (w 0x29642a48721162e 0xec6450895b12d6 0x1af618680e10c91 0x2cc406e808d1309)) (q (w 0x2f7c47b82a50c92 0xd7c02181b4811b 0xa940be8bed102e 0xa72379c3070616) (w 0x1cbc2c2822d0e32 0x267425a8bed102e 0x256c4b183b1112f 0x129a45bc96b1142))) (q (q (w 0x22dc0458933112e 0x225e4b588a112b6 0x254444b835f0e09 0x2cc44c2864901da) (w 0x225e47b82a517be 0x23465ef87f311ed 0xf4035887f1029 0x6240c380dd0dbe)) (q (w 0x1ac40c3cc5b1142 0x22844ad83050616 0xd7435e883717be 0x23441d3896d06be) (w 0x2f7c0c343a791ee 0x25b44ad88a10d62 0x20565968896830f 0xcb419a8b8f0d36)))))) (q (q (q (q (q (w 0x25dc4b6835b030e 0x61e47b890d06c6 0x61c41b86bd0d35 0x23dc486836312ee) (w 0x1c4243418786b6 0x140c283875f00d6 0x140e295852d0eea 0x1fa2296c5070d61)) (q (w 0x21fe565875f8872 0x190a237c28908dd 0x1fc61a48978ade 0x239c0d4886280ff) (w 0x21ec0d4891291d3 0x23fe19a812691f3 0x20448acbcb05fd 0x22243da80c509f2))) (q (q (w 0x2064328139120e 0x2f720a5c14b0a4d 0x284215852780be 0x1fc5d181b10336) (w 0x195c3db4917857e 0x1b920afcb8b02be 0xb7426846e59046 0x28dc0e781210946)) (q (w 0x66c2ed81fb0472 0x1b945d181b101aa 0x1654273491987de 0x40c0ef823904e6) (w 0x18cc2a041df89d6 0x269c02688f906b6 0x1fc0ef849f182e 0x1b9448c856f13b6)))) (q (q (q (w 0xa2406a819b0736 0x2e8c1f7815f0f6a 0x9ca0efc2bf0362 0x7dc03f81db0472) (w 0xdc0f985ad1856 0x2e8c0d8819b03be 0x13fa0edc2bf0512 0x222c4bd84f9060a)) (q (w 0x59c2d6846711f2 0x23fc3da81db03e6 0xa145d1803701aa 0x76e0cd81b1057e) (w 0x11ec31f885b14f9 0x1f841b183ad1322 0x20429780c51346 0xe6c0a588e9182e))) (q (q (w 0xc8c27f82ff0952 0x22cc11388f9060a 0x1ed427c82050b82 0x2e8c01b80d511fe) (w 0x1fc0cd81b1050a 0xafc0428bd707b2 0x88c0ed8bd908ce 0x6c401b8b8d042e)) (q (w 0x2060cd82bf1746 0x216c4f384ff0a9d 0x26ec3f0875b0ee6 0x76e1ec84f9018a) (w 0x28a0efc9d31165 0x66c0d882bf006e 0xe6c1c741f3850a 0x5ce0f081e302e6))))) (q (q (q (q (w 0x1fc0b984410101 0x3540ef808500f2 0xa145d1803709da 0x7cc0cd81b1057e) (w 0x40c293809c80f3 0x1e4615811f00fe 0x2e8c0d8803701aa 0x1e60cd82bf050a)) (q (w 0x13b403c85b7079d 0xafc0d88ba3006e 0x230a03cc19b050a 0x27ec0d9407f8a5e) (w 0x13cc5304081868a 0x12441c0855309ee 0x1dcc35f83d906b2 0x26ea042c9bb0f3e))) (q (q (w 0x2d0208fc3d90da2 0x1a4c46f41738472 0x77e07084608367 0x78e58882dd1715) (w 0x77e152831303bd 0x7ce54e89df1161 0x99c2a286df0ee9 0x22b44b086bf0f22)) (q (w 0x141440541f78a5e 0x15842248045091e 0x6241a687eb0abe 0x14c435f879f0f22) (w 0x85e45c866a840b 0x151c39086d90325 0x64e2458ad10372 0x125c2678425058d)))) (q (q (q (w 0x2bdc5a98519002a 0x1e7c09684f516ce 0x125c3aa412d9376 0x2ce45068af7008a) (w 0x26ec3cf888d1272 0x89e1c482d48447 0x11ec235844b0371 0x2da211cc9bb0eb6)) (q (w 0x1cc0854273852a 0x1cec1e3410b8312 0x241409c88e685bb 0x1cc2fa80f68627) (w 0x3de13383f91312 0xf1a191c52f0d39 0x99c36f84530a02 0x1c0a1a2c9bb0d7e))) (q (q (w 0x27441ae835f040e 0xafa1a6c8b114b2 0xb6a13ec27f04fa 0xf3a13fc1030066) (w 0xa2448b435981aa 0x9962568264871f 0x3d213ec27d0f99 0xf321f7c0010d9e)) (q (w 0xcc0d843f997fe 0xfe65ff801307f2 0x49410e827d000d 0x40c5a380a304fe) (w 0x4c15f81b107f2 0x52a003cbff0336 0x26845ee414b895a 0x4c5d180070296))))))) (q (q (q (q (q (q (w 0xe3e1c787cc84ff 0xfe60098c971745 0x274141c2830f99 0x34c06a83cf0072) (w 0x17c02c8055086a 0x1c0cd83f917ba 0x4c15f8ba30362 0x34c1a5405584fe)) (q (w 0x9fe02f8af102ea 0x30a202acbff00a9 0x2a1fcc7f30756 0x139a1c5c38b0712) (w 0x37461444258942 0x110630b819e886b 0x139a224c01310cd 0x80c3e6444b8006))) (q (q (w 0xf34101886688d7 0xf363e6801317fe 0x123e5ff80130361 0x15cc4338b55159d) (w 0xf3447c83230bba 0x2ffc02a8c170f6a 0xa9448a44978026 0x1f0460a85670c3e)) (q (w 0x4c3da86331702 0x23a45ec88f9092e 0x133a24bcbff0026 0x2ffc22444a18d72) (w 0x13b61e58ace8953 0x107c2e285dd15f2 0x8546008c150ace 0x2e043d58c170ae6)))) (q (q (q (w 0x125c2548bd717b2 0xf345ff80550026 0x2c5ac827e892f 0x27c16d821d02c2) (w 0xfec2088125014a 0x17c02a819b09de 0xf34247862d17ba 0xafc24b8ba3000e)) (q (w 0x29216dc01317fe 0x34c141c1190506 0x14bc57b44a980be 0x4c47c8c170912) (w 0xdc01c838b022a 0x5e40948161013e 0x17c16d84a902e2 0x1c0cd82bf17ba))) (q (q (w 0x1545ff80131746 0xf3424784970c5a 0x1a6412b867a85b7 0x41417f8c29060a) (w 0xf3600386c701ba 0x276c275826d0965 0x2e8c1e680fb019a 0xf3600981b1057e)) (q (w 0x13ac1e780c716c5 0x31e07d80cd13b6 0x13bc2e783d11689 0xe2c1a5448f89d6) (w 0x46433b804d05c2 0x281455d848f0236 0x28460a80370ace 0x2b0402f8bcd16e6))))) (q (q (q (q (w 0xf345c180c717ba 0x2f6415f8ba3000e 0x4c0cd88e90362 0x46e02a8bff05b6) (w 0x97406a809b079d 0x9fc0058179005a 0x28401b80390696 0x2f74560805f16e6)) (q (w 0xafc5d181b10336 0xd2c0b080a0805b 0x26e02f804d15e2 0x9fa1e6c19b0951) (w 0x9fe052809f02c2 0xf3427783fb0822 0x2f74016805f0136 0x46c02880df0c5a))) (q (q (w 0xafc5d18055000e 0x4c5ff819b0362 0x17c13f402d85b6 0x66c13680c68237) (w 0x4c15f80cd01f6 0x2ffc0098ba317fe 0x7e619381f8818f 0x284136c9e50f99)) (q (w 0x294c0bc816101a6 0x2194189819f06b6 0x2f7402f80550336 0xafc5d18007018e) (w 0x12e20cfcbff0026 0x3740bc84eb01aa 0x66c3f983f906b6 0x46c08c84ea84ff)))) (q (q (q (w 0x5d406a838b0972 0x67c13f812915e2 0x66c04981f905fe 0x2f7402f88e900aa) (w 0xafc5d18007018e 0x4665ff802d0026 0x4ec0e2801b07dd 0x9fc4e889d50272)) (q (w 0xbfc0cf82a5061e 0xf4474811309a6 0x1c0638bdd00be 0x12d42c282bf1746) (w 0x2ffc0098055182e 0xb641c5809a8237 0x12e406a8121009a 0x66c0828b6f09d6))) (q (q (w 0x2f7415f8ba300aa 0x4c0038bff018e 0x46408d87b48137 0x26e04d8bff0026) (w 0x17f2082cb090849 0x4141e7845d0fce 0x2c17082d90242 0xdc01c825b0716)) (q (w 0x15c04f80a1049a 0x5c402c804d02c2 0x17c01680550336 0x2e8c00380c717ba) (w 0x26c0098bff057e 0x17c0cd8282809b 0xafc00380c717ba 0x4c5d1804d01a6)))))) (q (q (q (q (q (w 0x874092405797fe 0x28202cc037014a 0x2c1a5825f187e 0xfac1e780590716) (w 0xb40cd805709de 0x1c0638bdd00be 0x13406a80d3057e 0xb65ff80131746)) (q (w 0x2c1e7825d16c9 0x27c05080370072 0x3540168a5302c2 0x2f7402f804d01a6) (w 0x4c0cd8ba3057e 0x31c5ff8055000e 0x1f940098bff0362 0x11f426184d4800f))) (q (q (w 0x2a3c4ae855d05f2 0xd8c2978c630fbe 0x1cbc0a38a2916a6 0x2ffc60a400b933a) (w 0x1360668126805b 0x49401280770221 0x1c1c9809d009a 0x275c1978291006e)) (q (w 0x66c016838306fe 0x940b68126804b 0xe0c4eb832f006e 0x96016819b06fe) (w 0x1844eb8329050d 0xb401281c10336 0x4840a28110806f 0x2f440df8393134a)))) (q (q (q (w 0x66c0df89d701a6 0xb401281c1000e 0x66c0bc404d806e 0x29202ac025006e) (w 0x275c1458055023a 0x7040cd804d0652 0x2ec01b802d004a 0x960cd8025006e)) (q (w 0x68c01bc39710e5 0x960168025106a 0x9440981a7006d 0xe5c61b4025805a) (w 0x2bda012c02d004a 0x75a016cb67173a 0xe641a240378342 0x1364ce878b169a))) (q (q (w 0x1c6c1b385e50745 0x1a2a02ac31b0dc6 0x15602a82c9059a 0x123431c84f30431) (w 0x1384200856280af 0x16629c86b70e8e 0xbaa02fc2c70e8d 0x374571406180e6)) (q (w 0x26e58c89ac80ef 0x25c204ec3cb043d 0x27e31886330d2a 0x19ac2cf860f12d5) (w 0x1c141ad809f04ea 0xb94009890b1512 0x198c4ce87d30e5e 0x5c00c8150813f))))) (q (q (q (q (w 0x2ee1e08426814b 0x31e02380490a2d 0x1032066c2a505e5 0x2532069c0e909b2) (w 0x302206ac8950062 0x1a8426d410586c6 0x4662b782208223 0x1c4c50c861909bd)) (q (w 0x8b4283411b931a 0x31e0638188823b 0x26a4496888d0cb1 0x10400c85a115a2) (w 0x1dcc26f8b6714ba 0x48653a80199376 0x1fe477807f11f9 0x496248852f1825))) (q (q (w 0x100416b873b0ee9 0x2b444d48773032a 0x1d8c1e341279376 0x82c29a847d0dee) (w 0x2b444d48a1913de 0x2c3a09dca05162e 0x29d20a2c90d08de 0x47a0b0c121138e)) (q (w 0x262c03881890092 0x27bc105847d169e 0x26a407789b91432 0x12d45028b1715a2) (w 0x1be2024c3d91592 0x23ba0b6c1f10342 0x2a4a0b8c2a50922 0x5e64ea81758752)))) (q (q (q (w 0x17d4038813517dd 0xbcc18881f10dea 0x12d42c282a513aa 0x7641af8b6c832b) (w 0x62c07781a10a0e 0x1e5439c89b90d3e 0x1f643518131026a 0x236445e88050902)) (q (w 0x3320cfc8d31102 0x2b6440840cd81e2 0x22f42d241a391b6 0x203c2c941a7900a) (w 0x3c406686e103d6 0x2aec21881a3034e 0x4c435f875b0b0a 0x300c4dd84b5140a))) (q (q (w 0x3c40bc84a68347 0x6fe13a809a834f 0xb1a0e0c0f11771 0x2d4c3a380e901de) (w 0x234a093c1270572 0x236407888810092 0x1e8a0b0c16101e2 0x1cbc13d41d78a0e)) (q (w 0x7c60a3871f133a 0x255c4728b0b11f9 0x205a105c39b03f3 0x23345ae81271896) (w 0x1f045f289bb0f3e 0xae2093c491028e 0xa6c5f2812701e2 0x2a424881470f82)))))))) (q (q (q (q (q (q (q (w 0x8660b28982824f 0x220446680991089 0x2d9c078893b11b2 0x2c2a10ec331130a) (w 0x1cb210fc52f076e 0x7c4bc424d861e 0xf7417886a30802 0x4d4508879109c2)) (q (w 0x1cbc39b84130a72 0xd8c57a89ed0562 0xe241bc401f861e 0xa24306425b8c9e) (w 0x289c0cf88e284bb 0x67e4c288cf119a 0x231c27c80190fc1 0x1afc0cf80f10302))) (q (q (w 0x296a00cc9851376 0x27f440c425f86c6 0x60213dc8fb10f2 0x6417a88e3118e) (w 0x12d439c89bb0d7e 0x97c4314019930a 0x120458e40198032 0x261400c89011012)) (q (w 0x3c400288d28033 0x7e27c801e800b 0x21ea13fc6451551 0xb1c3ce425f84be) (w 0x14ec4af42838ad6 0x211404c88d6850f 0x26646c8881119a 0xa2e0dc84630a31)))) (q (q (q (w 0x20fc428834d10ad 0x2e944558531054a 0x12d42c287390516 0x213c1b081f28523) (w 0xa44477890512aa 0x6241ab839f0132 0x26ec3e68a350d7e 0xcc40bd8ba31702)) (q (w 0x126c4e488528523 0x1d94455852b0a62 0x62413380010516 0x28d43d586bf0c8e) (w 0x26ec07880ed01ce 0x5ec5d18b671702 0x7fa14dc0990662 0xcc45b3821d01ba))) (q (q (w 0x1ce41b088b08563 0x23bc4828955109e 0x264158829b096a 0x2f2c148817b1746) (w 0x1404039880a8133 0x9d41a2809b14ba 0x295447d837d0a8a 0x2d741cc88f1110a)) (q (w 0x1e4418981390266 0xa464dd86bf04ce 0x311c0b48a9b1045 0xd1214dc5eb0442) (w 0x23c447d88cd0a8a 0xac64dd87910732 0xae622986df0805 0x99c4af88e312de))))) (q (q (q (q (w 0x13aa164c9bb0d7e 0x256216bc8dd1836 0xb6e3d985770ca2 0x151416b86df068a) (w 0xe6414582b10592 0x1afc0c482670f22 0x191c5b380dd1376 0xc46152834c85c3)) (q (w 0xa6c10c82e11309 0x28d422f867f0522 0x26ec35f8b810f56 0x85a170c099073e) (w 0xdf42a2821786e2 0x23ec458863305ea 0x2d745de888514aa 0x26ec3c883130272))) (q (q (w 0x26743e984b50e72 0x14bc0fb88e48637 0x6245b3828b154e 0xc6c0fbc9bb0d7e) (w 0x2e0451a857f05c2 0x120423642e1873e 0xa94614834d1276 0x24144aa88d7061e)) (q (w 0xb8444a894b11de 0x26ec3ad86bf073e 0xb8625a85850e72 0xc8c543884d0bcd) (w 0x305420c829b11f2 0x124409c89c90a36 0x119c60b88e90f6a 0x117c2bf82e1000e)))) (q (q (q (w 0x2e0451a871f0132 0x141a14dc7cd02f6 0x23741e3841f0f26 0x26ec35f826711b2) (w 0x13436f82da85c3 0xb24295854505c2 0x191c3c883990516 0x6240398b6704ce)) (q (w 0x2882164c9bb0d7e 0xac216dc35b0c9a 0xe7c1488b670592 0x1eac3238a350cfe) (w 0x117c14d81191702 0xe7c14842e18f9a 0x2e0451a839f03ee 0x11620fbc7cd05c2))) (q (q (w 0x16b414a87cd1732 0x5a460a8183083e 0x1c22f8119148e 0x5ec5c087ab057e) (w 0x283423180c48233 0x4e417f80f117de 0x5ec3da8b81146a 0x1f341cf800708ce)) (q (w 0x7dc474811911f2 0x26614d809902f6 0x193427783eb1441 0xcf41ad80dd1276) (w 0x1ce446b830f1162 0x25544778bcb096a 0x5ec60b80c5920a 0x30b208cc29b0132)))))) (q (q (q (q (q (w 0x12d41b187391162 0x24144aa811912ae 0x5ec04c8c1711de 0x25f41b18a9c8133) (w 0x2ec208cc91111c6 0x81c13f41f791b2 0xa6e1b181f2852b 0x240449b82bd11a5)) (q (w 0xc6e045812685c3 0x1ce404c857f05c2 0xa72170cbcb096a 0x3b41af8207045a) (w 0x7cc52c8bed0322 0x234c12a8b4d102e 0x23ac0ae89371262 0x5ec480892d111a))) (q (q (w 0xc6a191c4b50b0a 0x2f2c17083230afe 0x22c4c242e18132 0x234c57a8938864f) (w 0xca648088eb126e 0x23ec52a84ff11f9 0x1ce418d8328865f 0x15fc1708bcb096a)) (q (w 0xd7c5e442e18132 0x141c0d08b6d0d3e 0x288401089848637 0xcf41ad80f10c9a) (w 0x2f2c46982550e0a 0x264475890105c2 0x1b416282ae8043 0x29745b3871700d6)))) (q (q (q (w 0xa14307406d8e0a 0xad421b43458b5a 0x1d9c552818317aa 0x22c2b78c47133e) (w 0x11dc2fb8348856b 0x22c10e43499756 0x60a10ec0211796 0xd1410e822702d2)) (q (w 0xad4045834907ce 0x845e5817b074a 0x954382402185c2 0x23ac49c83631796) (w 0x87601080991202 0x87215ac8ed09b5 0x844359421d8116 0xdc41d9874516f2))) (q (q (w 0x18fc39c8585131a 0x1e543c789ed0266 0xad4297872d0eb2 0x2214478898511da) (w 0x23f44668a5511f6 0x2f2c01082e111ce 0x2bb412688e4856b 0x4e426b897d12c2)) (q (w 0x244c10f8910849b 0x2614010824d119e 0xb8410e82b51796 0x10f420483948043) (w 0xc3c44a8c0b16f2 0x22c41d9835f12aa 0x28443c8872f0fa6 0x22c4c287450e2a))))) (q (q (q (q (w 0xc3c04c892b0afe 0x235c152890512aa 0x87601088ef1796 0x31210fc08b1275) (w 0x7a062c21d0042 0x255c04589851276 0x25545e588d7018a 0x252c49588ef120a)) (q (w 0x7e04c8021112a 0x264235817b17ad 0x7e00f817b057e 0x114a010c6df0d61) (w 0x1924026c04d0a0a 0x237c450895b14e2 0x23dc499801f12ea 0x7c4a8801f1796))) (q (q (w 0x31604588ec8133 0x7c46f8a710119 0x2360d48bcb0132 0x2d345e5804d119d) (w 0x26648388891202 0xc9a10ec8e7120a 0x662126cb4d01e2 0x2c2c59886dd0cce)) (q (w 0xa9404589850382 0x241410e8617119e 0x185a0ccc8e70626 0x13e406741c1811a) (w 0xbfc078800708ce 0x66400384670382 0x23604689051222 0x237c067c04d1699)))) (q (q (q (w 0x228447b89331796 0x7c4ba895112b6 0x70600f88f68333 0x22c4c28bc10ec1) (w 0x2f2c0cc808d003e 0xcf2046c1c10272 0x255446b830f043e 0x6645e5808d11de)) (q (w 0x233a0e0c617011b 0x239c0cc81c1049a 0x892046c08d120a 0x15bc44581ef06b2) (w 0x2360d4808c8333 0x7e046801f1219 0x23623d85390ac1 0x211c1b9853d1329))) (q (q (w 0x15a462941c191fa 0x1a2c17a8454843b 0x1b6c514872f0d12 0x269c3fb421f8dba) (w 0x1dc2112cc4709e2 0x151c522850504f2 0x2214478832f14b2 0x23f452a88cd11f6)) (q (w 0x8943e6424d91d6 0x8965e58807049a 0xa041be89a70f75 0x183413a8bcb188e) (w 0x172126c7cd0bd6 0x25c04686c5048e 0x1b243c886df0682 0x1cd439b81351356))))))) (q (q (q (q (q (q (w 0xc6413d86a50e5e 0xa9424081ab06c6 0x238c40c88c712fa 0x239202ec17b1152) (w 0x17404bc54914b2 0x17404b893680bb 0x6ae36f872280bb 0xc1c39286b10d7e)) (q (w 0x5d613c827702ea 0x25cc4f080ed006d 0x9ec09a813102ea 0x231c4be82a504ee) (w 0x257c45488e31032 0x1d6c236417582f6 0x91e25a89bb1372 0x1be44488a6d1551))) (q (q (w 0x13ac25689f684f7 0x9ec0d0803d069e 0x261406e80e701da 0x9dc13c87c51606) (w 0x258440d82a5061e 0xa062bf88e5115a 0x12040bd82470031 0x12b41e988828033)) (q (w 0x7215ac34f09d6 0xad40cf8a27062a 0x313462f80dd108a 0x201413b8279043e) (w 0x2f2c2e0801f1102 0x87e319822506c6 0x71c12186b504f5 0x15342bc82110816)))) (q (q (q (w 0xc3c4c789e1003a 0xd8c319821f054a 0x5d400f857f0502 0x2f2c112824d00ba) (w 0x6144b9421f8b82 0x22f44fc830f0536 0x1740ba817b043e 0x17045e58225049a)) (q (w 0x234c0f8893880bb 0x2f2c2e0805d125a 0x1fda02ec24d044a 0x13c44d3828f02ce) (w 0x5d652c88fa82cf 0x1f4c282836d042d 0x22144ce832f0e0a 0x23ec47e863314aa))) (q (q (w 0x23340b38175042f 0x59e02e8bcb0afe 0x1f340bac28903cd 0x257c2e081f0843f) (w 0x872112c8e312fa 0xe8c27c879b0eca 0x151429a821b0d6a 0x26343c88159011a)) (q (w 0x1ccc39b8a671452 0x18cc46c872f0e62 0x93c516868882b3 0xc644b2820f0e06) (w 0xd8c319815905ea 0x15fc46c888111ca 0x14920acc5c10a16 0xd1a065c3d30196))))) (q (q (q (q (w 0x32c09483910dd2 0x3744c28859036e 0x27543a28b7103d2 0x1cbc50889ab13a2) (w 0x32e18782a50766 0x81c0c885850969 0x2541af835d0e06 0x6de4b088ad061e)) (q (w 0x81c12181a104f5 0x27444ea83410036 0x22c43978a111356 0x15fc09a8131036e) (w 0x22b418782a50b82 0x1c401b41b792c2 0x1afc38f8189068e 0x81c0c887150e22))) (q (q (w 0xd7407380ed0e06 0x6dc0f9846106be 0x170445689610196 0xa943e68289012a) (w 0xb1c35b40cb861e 0x71c07685050af2 0x263c2a681350262 0xa6c4f08973003a)) (q (w 0xc3c06583630c66 0x87c1128159054a 0x2f2c02e809502ce 0x14e44bc40cb803e) (w 0x4d40768a7b0a0a 0x25cc533801d0a9a 0x1cbc15283630536 0x234c12a88bf1272)))) (q (q (q (w 0x32c496888d0652 0x1740b3821f044a 0x17647b801d9796 0x1d1406e834f1309) (w 0x1cbc3c48a1113aa 0x5ec0ce83b307a6 0x2a844e840cb82ae 0x15a431187c70b0a)) (q (w 0xbac0d0879d0df2 0xf4c24487890022 0x4d409887af0a46 0x22842e0817b0252) (w 0x31943c4415982ae 0x26fc41b898507a6 0x5640f981df1662 0x6cc46f8a710196))) (q (q (w 0x15fc4ba801f02ae 0x7602e801d1796 0x257c47181f112f9 0x2f2c52a87f880bb) (w 0x15fc325898511da 0x23ec442801d003e 0xbac04687468197 0x26745b380730f16)) (q (w 0x25f40acca5d0b42 0x16820b3c95f1152 0x140b3819d89f2 0x2b9c32589851796) (w 0x32e065801d003e 0x2614002819d12e9 0x7c0658bcb0d76 0x1a0a065c01d0ade)))))) (q (q (q (q (q (w 0x1224204844f05ba 0x2bfc337843d121e 0x18f450f898d0f22 0x1cbc39987370c62) (w 0xd8c2bf89651426 0x2f2c12a416789f2 0x192c49c898502ce 0x23ac496801f15ce)) (q (w 0x2a0c1c24167926e 0x7fc21086810c22 0x59c499419d8ade 0x1fa200ec01d0196) (w 0x32e21c87cd0476 0x1f3208dc0f10235 0x32c00e41678476 0x17ac57c401d803e))) (q (q (w 0x2bcc1dd89fe836f 0x65c424822907a6 0x6dc4898633007e 0x7c1f4851f093e) (w 0xa9448889071112 0x48201fc8e7119e 0x65e4c284f901e2 0x185c4678091007e)) (q (w 0xfe00e891102f6 0x4f427584ad13fd 0x233c04881970282 0xfc219843f0c2e) (w 0x74488801f02f6 0x185c00285a0807f 0xfc325898509f2 0x744808911003e)))) (q (q (q (w 0x154201fc01d121a 0x13e42928129170e 0x2f2c467808b130a 0xfc21c801d1222) (w 0x3c4190401d803e 0x1e32048c8df007f 0x7bc3bd81af03c2 0x77421981fd1086)) (q (w 0x15bc526819d0e82 0x6a400e413d873e 0xc01984cc8283 0x10e44d787e90e96) (w 0x7f418f8198832f 0x65209ec56f027a 0x1f841ee83db092a 0x185c17f819581e2))) (q (q (w 0x15fc48089bb0ee6 0x119c27c88e71112 0x740a08911000e 0x1c0cd801f032e) (w 0x5ec00e82bf0362 0x2bac11a8820832f 0x5fe0bf82d107ee 0x5fc17f86d3112d)) (q (w 0x66c57389bb0ee6 0x2444003846709f2 0xf4c5ee8033004e 0x65c0a08ba306aa) (w 0x740d882bf003e 0x30e41ee403382f6 0x4f417f88970912 0xf4c1aa8bdd0066))))) (q (q (q (q (w 0x6c45d1819b003e 0x1c23384f902f6 0x65c0a08911003a 0x4644ca88e4803b) (w 0x1b04534812b153a 0xcba019c4b50e0a 0x3c40ac413d91da 0x22a4471897d0283)) (q (w 0xca4487817f92be 0x65e4ce872f0f16 0x53c2918b6114d5 0x6763a3874e8333) (w 0x238c42b82a516e1 0x29ac58041af91f6 0x22c40a141df842a 0x1cbc1b981c10066))) (q (q (w 0x12d436081af133a 0x15d463e81de8067 0x29a42328c5e8287 0x21c26e825514aa) (w 0x50c4c28c0709f2 0xcc10a8b010912 0x1dcc35f801f035e 0x2f2c25a86c11376)) (q (w 0x25400c4033803a 0x83c183822b0e06 0xa9425389650c2a 0x22a447d88e312fa) (w 0x1cbc3ed832912be 0x665e5801d133a 0x706466821714b1 0xc420efc481048d)))) (q (q (q (w 0x78647288ad12c2 0x19f446c888117ed 0x18cc57a896505ea 0x1cbc0ef81f383c2) (w 0x2814389899d0fc6 0x1f6c00c81c1012e 0x7c2bf81430652 0x745e5899d0e5e)) (q (w 0x1c8415687ba8383 0x89c34a835b0e0a 0x2c0422183cb0996 0x7ca0fec21502d2) (w 0x1f8c3978c070902 0x25c5028713133a 0xca43ed8019027a 0xcc0e0898503fa))) (q (q (w 0x7c5e5899d0e5e 0xd7414a4019803a 0x2964458819106be 0x256c46f8a710366) (w 0x1c4c4ce872f1142 0x2f2c4ba88f7140a 0x660d4857f0032 0x261424484f907b9)) (q (w 0xce10a81431602 0x151426785010e9d 0x834554413d811a 0x1bec184866b0322) (w 0xa94319867d027a 0x1dcc019801e8287 0x233c0a189131376 0x1f8c50287130c2e))))))))) (q (q (q (q (q (q (q (q (w 0x24044ce878b0fa6 0x241c47389111216 0xce2bf801d1112 0x317c59280710dbd) (w 0x24320a1c387078e 0x652019c0190066 0x1c23389bb0ee6 0x65430b82fe832b)) (q (w 0xcc003846709f2 0x222447389111202 0x1e5a00cc57f0032 0xbcc55280dd1652) (w 0x2243b781e90056 0x8ac1a0402b91c6 0xc2c14e835f0067 0x6043a28135002e))) (q (q (w 0xac4c280cd02ca 0xa9435f87130d82 0x238c4dd8a05096a 0x22a447d896f1796) (w 0x742ba801f12be 0x92c31b87fa8057 0x296445889a3135a 0x3144668a551352)) (q (w 0x2e520cac57f110a 0x18c43d2822707fe 0x1a5437388450f76 0xd6c1af836103ca) (w 0xc5418b8881050e 0xb5455282de8383 0x17e42d587bb079e 0x1c8413a860d0c1e)))) (q (q (q (w 0x15d42bf83450382 0x8544ce87d30112 0x13e408d87cd010e 0x706502808b130a) (w 0x18cc10d84090cd1 0x13e408d81c111ca 0x28142bf8c07121e 0x26144ce87d30f16)) (q (w 0x1ce45e581950116 0x7400f802b096a 0xf84271402b8032 0x11c43a6848909ee) (w 0x5c09482eb0a46 0x3c406681650302 0x1dcc35f88a911c6 0x65650287131376))) (q (q (w 0x281427c811b11bd 0x26145e588f7032a 0x7c2bf802b05c6 0x6422f801d0aea) (w 0xfc4556402b8352 0x22c4c284f90302 0x244400c84b51372 0xc0a08dc02b119e)) (q (w 0x11d429083d100d2 0x46a0cac42d08e6 0xafa08dc02b0c2e 0x5ec08d81c188d6) (w 0x143c066411b8032 0x16145e588cf07e2 0xb8c4c284b509f2 0xac47389110236))))) (q (q (q (q (w 0x6600e85750032 0x4ac1b08893114d 0x1832015c99d0e5e 0xe1208dc4ab0f62) (w 0xd8c4b288930252 0x2674397811b12fa 0x257c45484a704ea 0x28f41d041e5926e)) (q (w 0x4a446387cd142e 0x26140b2818102fe 0x129c35f827503ca 0x257c00c801f1376) (w 0x23ec0bd87b51152 0x5fe49b8bcb11c6 0x7960788ae31309 0x5fc4ba41f381ba))) (q (q (w 0x1a2c22884d482ff 0x1f8c1b181b91322 0x19f435c41fd933a 0x7f429c805909aa) (w 0xc1c23884f709e6 0x1f8c3b981290616 0x26ec5b3833d0f16 0x238a02cc0f1133a)) (q (w 0xf8412c41fd8056 0x11c43a6876909ee 0x44094813105d6 0x26143cb80f102ca) (w 0x22c35f877306aa 0x2240fe88571376 0x2f2c471817f08be 0x5ec45487b511f6)))) (q (q (q (w 0x7c00c850b0afe 0x7f651e8b0082ff 0x23342558a5904ea 0x1c3403d89d0842f) (w 0x1c4c381813d040e 0x77c1b6824b0f22 0x29642a3848b140a 0x2214478821711fa)) (q (w 0x1fe203dc8cd11d6 0x295403d898511da 0x742bf888511d6 0x6400f8bcb02fe) (w 0xc3c03b833c80f7 0x3b40c542179906 0x285c51e83ce8437 0xc3c18a819f0512))) (q (q (w 0x261427c8415010e 0x745e5807b042e 0x67e00f801902fe 0x220418b82eb0e79) (w 0xd8c4b282f50d6e 0x11f407880e901de 0x1f6c14385a11002 0x267439787d30652)) (q (w 0x2f2c2bf8197180e 0x740bf898509f2 0x7c03d8217033e 0x1f345e5817f0032) (w 0x26120cbc8f700f7 0x7c0cb82170122 0x1ec5e5817f0032 0x4a4238407b8352)))))) (q (q (q (q (q (w 0x2954043409196ce 0x1ec5e5817f018a 0x17e432787ba818b 0x2db20cbc6970d2a) (w 0x65c1ad873d0b4e 0x201418b8315068a 0x3a4077888111ba 0x24401f8087050e)) (q (w 0x1f4c045898509f2 0x314101899d0e5e 0x5fc0bd801d074a 0x7c00c8bcb00f6) (w 0x1f341018804807f 0x22044728097090a 0x301c14380f1119a 0x22c4c284f90122))) (q (q (w 0x7c01f899d0fa6 0x237c5e5807b02fe 0x13e4048403f9796 0x261401f80c581e2) (w 0x7c0bf807b0116 0x5a4410403f8352 0x185a03dcba3148e 0xa240fe417f807e)) (q (w 0x1845b3419f874a 0x39c163406194ba 0x24320fec06101da 0x7f409e8913033e) (w 0x77c2b2880903aa 0x241c44486bb0956 0x1eac467890b11ce 0x1e2c480817b1702)))) (q (q (q (w 0x3c42d0419f933a 0x233c0cf898509f2 0xd541c7419f9202 0x5fc0cf82bf1746) (w 0x7c00e801902f6 0xfc486803f1222 0x22c06289848033 0xfc0bf88cf1222)) (q (w 0x243200fc01f0032 0x5ec15f801908d6 0x23aa00cc03f003e 0xb2200fc8ef07ea) (w 0x2f2c46b88d316ba 0x2e043cf87ab10ee 0x642b982211376 0x4a4025403f8cfe))) (q (q (w 0x1a5c265835b0a46 0x8a443b81b71522 0x642b985eb1516 0xcfc39e40c5807e) (w 0x17742a38aaf062e 0x18c434a869106b6 0x188c30e82a90542 0x23744628b010912)) (q (w 0x236c46c88e31102 0x28143e188771796 0x6401f8215018a 0xaf44ce872e807f) (w 0xa32062c03f11f6 0x8a40628a910c62 0x642b98a8b0442 0x214406740c5807e))))) (q (q (q (q (w 0xac60881c7109e 0x7c0d78a9d17da 0x26ec3cf82e50662 0x1caa00fc4b50d82) (w 0x2ddc05687170486 0x1ff41588a591162 0x23ec47a8a5511e6 0x23bc478888511d6)) (q (w 0x2aec4ce872f05ca 0x645c087ab140a 0xb2200fc01f02c6 0x33e4dd879f0272) (w 0x1bc52282390285 0x160c1a685450c6a 0x22544a58955129a 0x1e2c39782e5019e))) (q (q (w 0x1c4c4dd86bf133a 0x1be1528a050f86 0x7c03783231255 0x645c087ab05ca) (w 0xefc29b83b8803f 0x1be1b581d90d72 0xdd431b82c50c3d 0x92c280806f019f)) (q (w 0x22c42a28087015a 0x295447987fd14b2 0x23c444288eb11f6 0x1e2c39782e50cfe) (w 0x28143e18abb133a 0x29e42b3896680df 0x1a541ad87051162 0x122431186210c62)))) (q (q (q (w 0x1f0c4ce872f1602 0x85403782a5140a 0x6401f80c5003e 0x13b40db401f8cfe) (w 0x211a01fc0190bd6 0x221447888ab025a 0x58c067406f91de 0x26c280850500de)) (q (w 0x2b445882750496 0x2f2c4668a5514b2 0x23d444288f10cfe 0x12d439c87fd11e6) (w 0x28143e18abb11f6 0x1432037c019007e 0x171420b80c5958a 0xd6c47686970bba))) (q (q (w 0x233452a88b1010e 0x1eac03782151796 0x1ff425a8b810e72 0x7c00c88fb11ea) (w 0x1e4c2f4406f807e 0x205c00a85170b8a 0x1a43d58513169a 0x159c067cb8116a6)) (q (w 0x259c4b78139102e 0x31da096c01912aa 0x2d7446e88c5019e 0x640bd8bcb11ae) (w 0x1bc01f801f0cfe 0x50e46587cc819f 0x4e440b8bed00d2 0x159c332836482ff))))))) (q (q (q (q (q (q (w 0x27c0bf894d0b06 0x274404d898503d2 0x1f0c13a80dd01e2 0x296419e87131576) (w 0x4b418782a5140a 0xfc00f867f0032 0x1de2067c06f019e 0x1e8c3a983d10176)) (q (w 0x11428380c108f2 0x62407780e900d2 0x3144c28c2516ce 0x257c285845f082e) (w 0x2aec4dd86bf1152 0x29cc4714045940a 0x1714464822b0bba 0x1f0c3d580450a2e))) (q (q (w 0x159c5028b811576 0x257c454896712de 0x11610a867f0032 0x2c1205dcbcb11b9) (w 0x2f2c46284e90912 0x11dc034818b01ba 0x1afc09489351412 0x30650287c31376)) (q (w 0x17743488a9b0cb9 0x3745e588c50b8a 0xf82060c0c116ce 0x8ac26e83c3144a) (w 0x1ac43a684890a7e 0x169c17585230f06 0x4b628581290256 0x1fd4358811d0b91)))) (q (q (q (w 0x3a4096873d06be 0x24418a831701de 0x243c2278287010e 0x3044c28c0709f2) (w 0x1e2c22f867f06f6 0x26ec3b9899d0fa6 0x2f2c44140bb8176 0x2ec20b8b8907d2)) (q (w 0x8b40c740bb8112 0x31420b85c50b92 0x27c07389850bba 0x1d1400d82070d2e) (w 0xd6c1ae835f067a 0x2964458830f13a2 0x1c4c3d580bb054a 0x26745028b810e5e))) (q (q (w 0x33c02282150032 0x7e00f803f00de 0x23da01fc4891059 0x7c2524045803e) (w 0x6243748bec80df 0x274413a81e917be 0xa943e6897514b2 0x26ec35f801f00de)) (q (w 0x1ac2037ca050e26 0x27e09c85a71296 0x622037c06f0089 0x4d441240bb80e2) (w 0xd341af81eb06ae 0x1f34458833d0322 0x2f2c46f8a710366 0x24cc450895b12c6))))) (q (q (q (q (w 0x26ec35f899d0e5e 0x25d400c8a050e26 0x1982022c045003e 0xa7c4c240c18252) (w 0x1e2419e874501ba 0x54c53881b311be 0x23dc0448a050e26 0x1bc00f80451796)) (q (w 0x29545518492803f 0x18cc09e8bcb119a 0x23ec47e88f311d6 0x1f4c3c588f1110a) (w 0x11600c801f133a 0xd5a037ca7d0d11 0x81c38186b10b4e 0x27441ae835f03da))) (q (q (w 0x258445682a51162 0x29f2062c96911ca 0xbd43448881062e 0x2bd4046836312ca) (w 0x17404b80c50c66 0x1cbc0228bcb0652 0x1afc4ce87e30f16 0x7c50287131376)) (q (w 0x2572022c0190b82 0x25f44aa8aa70272 0x7c41cf88e280bb 0x25f41b1805d01fa) (w 0x1762e0895f11f6 0x1f7c28085050dd9 0x26743f1852f18c6 0x1a742d18770818b)))) (q (q (q (w 0x177428288b10cd6 0x174c19788cd14aa 0x31447784391796 0x221447e88f30c66) (w 0x1cbc2e0857311e2 0x82067c99d0fa6 0xd741af80430e32 0x25c47288b1068e)) (q (w 0x22b45d78b4d1796 0x5ec4ab8bbd12c2 0x26ec35f899d0e5e 0x12d43608a050e26) (w 0x93c44a8a628043 0x1a242a083170a72 0x15244b282f50d4e 0x1cbc010863306c6))) (q (q (w 0x1ac2010c99d0fc6 0xd7407680fd8b4e 0x5e41a3869f04ee 0x22b447281e11162) (w 0x18cc60c411d92c2 0x25c2ee8229023a 0x10e45e585d30bb6 0x15cc02e80cf0042)) (q (w 0x26743f1872f0b82 0x12d43608a050e26 0x86022801f0032 0x224132808f110d) (w 0x177c2428486808b 0x4f4420869d0372 0x1c3438387430d6a 0x6e202ec7090e16)))))) (q (q (q (q (q (w 0x1dc428085bd1892 0x2b4197866b06e2 0xaac172830f1162 0xaec30f80b700ba) (w 0x2aec3e187ab05ea 0x2e0439c87910fa6 0x26ec577899d140a 0x23cc3fe84b50c66)) (q (w 0x221447d88f511fa 0x1da424c405d91e2 0x39c26086b902fe 0x187c1ae835f03d2) (w 0x9d438b87450c46 0xc3c4588191015a 0x2f2c4728097054a 0x1ce42c28abb0f86))) (q (q (w 0x25c425a8567140a 0x25a44be8961115a 0x6400f802100ba 0x8ac2f085c6815b) (w 0x1ac40d58702816f 0x238c08c8307026a 0x83c05b87cd073e 0x1c1435f86c10f56)) (q (w 0x159c25a8b810a92 0x22a44b3896f1376 0x174056836312be 0x33e00c801f0042) (w 0x14e418a831700dd 0x152435387050fc6 0x1be44e8363133a 0x236444082bb0941)))) (q (q (q (w 0xc5c33e88c511b6 0x14e429a830f062a 0x1bc3e987e31576 0x267450286a70e0a) (w 0x33c5e5863306c6 0x7c010805d015a 0x27d428b401f8032 0x1f3c22383390b8e)) (q (w 0xd741af86b90f72 0x171a010ca050f86 0x30a02ec22b049e 0xdf40108211040e) (w 0xeba037c5670e0a 0x2eca056c5dd18c2 0x4ac0f38849050a 0x8a461e835b0096))) (q (q (w 0x15cc5e18a8b0bfe 0x33e00c801f11ce 0xc4a08ccbcb184d 0x208208ec1290a4a) (w 0xa8439e412d850a 0x5fe5b3817d015e 0xc4c08e803f0a45 0x2a6420d403f8252)) (q (w 0x242c4848aaf0672 0x1a5c489411d86b6 0x239c1ad811d0bba 0x7c48980cf0032) (w 0x1f0c01f88e6823b 0xfe5c087ab140a 0x26d4485811d0882 0x7c4898019019e))))) (q (q (q (q (w 0x4a43308312819f 0xc4c30d8b7e823b 0x105c21c8229120a 0x1e7c47385d30baa) (w 0x9d40a1418f9376 0x7c067890c8287 0x18cc5e98aee819f 0xcec4bf419f8252)) (q (w 0x6be09486330d12 0x6ce09e81fd1495 0x6bc2ee818f1202 0x22242b98135033e) (w 0x33c48888e7120e 0x1f0c4ce87e30f16 0x67e00c801f140a 0x239c30f82a51495))) (q (q (w 0x6be50287c30c66 0x233c2c583d10fa9 0x20a40ec83090412 0x14244c286b50d6e) (w 0x19ac33484f90a0a 0x14e429a83670b7a 0x222434e868913b2 0x1f4c31988e7120e)) (q (w 0x281455d899d0fc6 0x1c415482c6836f 0x8a44808b7f027a 0x6dc2ee85d5031e) (w 0x2d9c0c48015035e 0x15cc0628905033e 0x242447389071112 0x1e2c48880cf0c66)))) (q (q (q (w 0x7c4dd86bf133a 0x18cc08c85c10032 0x7c4738911019e 0xaf443b401f8032) (w 0x2ef45ef899d0e5e 0x2f2c14840cf91f6 0xf3a08cc8ef11d6 0x23b4507864d1636)) (q (w 0x2954458808706b6 0x7c08c8bcb119a 0x2f7c4ce872f11f6 0x2d72067c0cf177a) (w 0x7ac4e841199796 0xcec076809f027b 0x22c419e824b06ba 0x4e444a8a59061e))) (q (q (w 0x2814389899d0e5e 0x4e44aa894d0232 0x23b2067c019019e 0xaf404385710d76) (w 0x7c5e588cd14aa 0x644ce872f11f6 0x24da08cc8fd11ee 0xd4403483d108ee)) (q (w 0x238c07881810062 0x22a428587cd073e 0x26144dd86bf12ce 0x4a429183850912) (w 0xe140c2893e831f 0xc3c458833d0676 0x1cbc094817b11b6 0xaf42b8419f933a)))))))) (q (q (q (q (q (w 0x121a0d7cc830d76 0x13741af83d716da 0x12243ae86b1169e 0xc5c29188810b4e) (w 0x113c07880ef062a 0x243c2388087050e 0x6bc4c284f9180e 0x1cbc0948bcb033e)) (q (w 0x1dcc4ce87d30f16 0x3c419e419f9376 0x7c00c819e836f 0x11c4078866c833f) (w 0x4a41c2898515da 0x33c08c818f033e 0x29c20cfc019003e 0x131c4d187cd073e))) (q (q (w 0x122426e8401070e 0x243c143844f0a46 0xe144c284f9180e 0x1f4c3c5812b0a16) (w 0x63c4dd8773133a 0x7c06781290232 0x2eda067c19f0032 0x17ac54886970c4a)) (q (w 0xf3c1ce860e8233 0xd6c309818f941e 0x5944588275130a 0x1f341cf88cd14b2) (w 0x1afc4ce872f11fa 0x23dc5b380dd1376 0x67e47d80cf003e 0x2c7a0dccabf09dd)))) (q (q (q (w 0x2c845f881e187ca 0x5d416442038ae2 0x205c49b87cd118e 0x2f2c4aa89bb0f3e) (w 0x78423b417592fa 0x1fb440b806902ea 0x8fc41c802b10ae 0x2d9c078898512aa)) (q (w 0x25d44be8bcb11c6 0x7c00c8b810f56 0x2b3a0bac19f019e 0x97445e41e1881e) (w 0x5ec2f582bd074a 0x9d41ad818e842b 0x26743978a591162 0x23744a388d2831f))) (q (q (w 0x190c244818f11ae 0x24f410a85711642 0x3743cf899d0e5e 0x2d9c4dd86bf0312) (w 0x2d4c2a28b12842b 0x234c1ec8071144e 0x5945ab88d91102 0x5ec10a89851276)) (q (w 0x543b9899d0f16 0x2d9c4dd86bf0312 0x85600c801f1796 0x85e1f28613079d) (w 0x80e10184ef047a 0x278a10ec06b0635 0x140a0f0c5eb03c2 0x243c21e835307fe))))) (q (w 0x11dc0f083f3088a 0x3a446c888108ea 0x80c4c2893b02ca 0x6240348015042a) (w 0x2d9c3c586bf01ba 0x645e5899d1376 0x1e1803e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14161666199),(2,4766908536861892264854642502131735),(3,1761313),(5,37782289526198685497819162),(6,9335174030109292625998),(7,13893157009),(9,193),(12,1117019714067316767),(14,9150643533478849101855),(15,9150449853950691901471),(16,4036603680928788252923396045226849947414233122),(17,1040418382992457758),(18,15704342561),(19,8670956108524597166144),(20,13892722831),(21,2398342472198974070813),(22,7932514332890752081946),(24,2312449737668424247267662166745110),(25,11585037196439035723821),(26,8670956121169920614514),(27,32038157726939636452900870),(29,1135044011469906035),(31,475425194379431181811578036251),(34,581898015085784929234203156538),(36,2332732150294427396269865938714655),(37,32989308600346),(38,20106601902536183356552592840787746839),(39,1139512972521398418),(40,16980582514),(41,129758144356491),(42,34712057846536005809471313895814696332731686862872),(43,4612203980218995982358),(44,20005697620896121648315121538925585679711807471647),(45,111829881547431942942285874),(46,13355924648405873598509),(47,247614909666638241569009909766),(48,123615579906890551083130902),(50,616562451916671906465533198450),(54,2312355644552888195229675807752209),(55,4036603680928788252924302813378536114420465696),(58,23575307942155871548686342),(59,120410952581143),(60,72846451466283398330564641),(61,626470504743340616417668497441),(62,139104932528309),(63,5111707018196643132216373019934742),(64,284754017687187867269845041178),(65,9335174030106943537182),(66,2332732150294538076734308196016134),(67,9334597485234819104800),(68,14698537099),(69,15503909071),(70,1585335793613381664),(71,8670956121173276352647),(72,8080070268882895757334),(73,136904701190297),(75,76169041795535761282826272),(76,510089329089440104050959056927),(77,1085464275340427320),(78,8523382168583398826098),(79,4421711386238358975924283461820422),(82,517972787932028935),(83,131951261270042),(84,14362787926),(85,1121520566727778418),(86,71633467020638500919115808),(91,13356005718149585920045),(93,10551893412126692425739),(94,136904365744242),(96,129207314800667),(97,517972787999858726),(98,37783396497498837023940640),(99,86442144147048117584379915),(100,14429872275),(101,129208120205519),(102,93695994163116321102151711),(103,614076294787637396060374294555),(104,1121523315976560841),(105,8296332498741585417643786171047959),(106,4665493985154719288114523450630166),(107,113812943519879),(109,1121514519010951282),(111,136901345615986),(113,963870386419859479),(123,389298149470488493894053819065873750753298),(124,129207314800782),(126,2028387053007461865898507810070534),(127,139104932995150),(128,544986136809275417),(130,4611978784842451255321),(131,66196621561622239141576818),(132,76473745587105728426328178),(133,3858418221483236265264885407569734608315736090),(134,968389382498607239),(135,136903493353586),(136,37782289566731082144350240),(138,1035946125889749192),(139,1121520566324584562),(140,76473450479730746696515698),(141,76473450407675353024036978),(142,71032029719199367100096539),(143,463918595677175822),(144,7600454922966447415318),(145,35737819283481),(146,309519769796358256334014242838),(147,36225803781362843976263949142540419103),(150,72844864992250963695075392),(151,1022612221130992629449635618845),(157,2535583481011882170359681764605984),(158,93696215596106098189680681),(160,2535548814761367306972833761198111),(161,91268994965547),(162,9187518985786140794944),(163,416),(164,707150362641645626),(165,986406529451401363),(166,1121524415823773900),(168,517972787932479526),(169,131956093870227),(170,9187577554025263587538),(171,16107921555),(172,2535548814761367306961288754880534),(173,8080583733674698309770),(174,8043708259925788049435),(175,9187564043225441599641),(176,38219483505852614703060040131673325599),(178,10551929453568162258970),(179,127007486197895),(180,139104395567261),(182,30829084315358019092299782),(184,65893319875754501448589363),(185,1062978719373975691),(186,5030577381598044779748723530137631),(187,1116979579207753758),(188,52178486666293329288804682820804288534),(190,32989308665882),(191,19109822904841900322993826641530314778),(192,10551929453568162258958),(193,8043744285425212391538),(195,22747295617144129538958239507346587258740269121567),(196,1288047087694594062),(197,1288047087694561294),(198,10551893411576601034759),(199,5132046381810393069931195865161760),(200,11437499272096421175334),(201,2028468760979653883531857399881754),(202,542280306682020289861585731615),(203,5132063720828075593175625917538361),(204,986406529317183627),(206,1010265462141132817909242495008),(207,614076294787637396062119133215),(208,1823976541990764550),(209,38219483505848383462619326385842552863),(210,16175169709),(211,28685426404672245099366482017543588042626079916063),(213,7890565455356656166736593024065546),(215,3568463637567882561882894246960518153323946016),(216,105563720712225),(217,3925192512570826806963465157390318570033111050),(218,32040223802813787805122570),(219,26296534919090934823256095),(220,968390482010407062),(222,1121523315976626377),(223,1085434036555808817),(224,1085481322535960609),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,13355924648407215857675),(235,1625818158386462726),(236,14905419600110310195234),(237,2765553771718734384636165637805048505731506231),(238,9298240006262598221958),(239,968317352741691409),(240,344406966280459571789478193979873225334810),(241,136905372786869),(242,66195551488298987227963415),(243,139104396075184),(247,127008761258150),(248,309519770349819128640803627040),(249,8080511636491328544791),(250,14698078355),(251,450642212826580781818586660874),(252,5801393134317497750423480742182943),(253,1040455773166362759),(254,1012658830597341971164761939978),(255,1058472920454709362),(256,1139547610493149365),(257,42041866001036290308777974747794423922),(258,39187862002565851576460728263712332121499156758534),(261,5801393134317350144945693674176543),(265,1612345298024603689),(267,7933032308981514813554),(268,470998320466051795553780915749505871372314),(269,10551785325735635435527),(270,3568283945047157886884918652681718630296182790),(272,9335137998015014060238),(273,343040851497652246729789856361617949843462),(279,1116998272919207993),(280,1342130966025822218),(281,15772000427),(283,37783138130469271665631246),(284,43435876941838),(286,1085496716705767610),(287,3357573164031870754841),(297,98967926169768),(298,9150512907648506642489),(299,1049465171444646094),(301,9335137998011993661554),(302,132506990272657),(303,623996739915974212867479306270),(304,138554573168781),(305,76473265746556739791331473),(306,8670956121173276205203),(307,10551947481160811274251),(308,8707921662516351344815),(310,7084360469554777956385),(312,1400975),(313,132506654679185),(318,97318390186017),(319,51509653890049997393332488773183012898),(321,34458297014635613919461382),(325,104575478007445985117290511),(329,103367400792108542871592982),(331,63779392602162),(332,7084382987553988771984),(334,1115125743146102711470055765401584230054576134),(335,118211392749703),(343,34456525915544701768908806),(344,41209840848156351547838317052777717783),(345,1058472916629209118),(347,136905372336297),(348,145657470278598395915805150583192157347850),(350,792358098593123057195991621664),(351,105563720646689),(353,3691708065215589379378009461702673),(355,1841990940500246534),(357,8670902071378999722038),(363,57493857433914094545907935961623740447),(365,1139543210298589245),(373,15089702383366206349318),(378,11806479223652350337056),(379,9187446934790850691186),(380,114859759342597481028821024),(381,1139547611030405333),(382,14942272545964605792262),(384,1058459725644292241),(393,8043645209524696244251),(396,11806479192865622065184),(398,9298140903427403153440),(399,1139539913509396685),(402,16980582581),(404,6490995069909336106780441988153376),(405,9150422813659686715424),(408,981886983817388059),(409,819754099772031030),(411,9187523489386238115992),(414,19647221536770239666315286),(417,1414163272303001611),(419,777502511240898437642916806682),(424,47834259308566),(439,1012721393541430119660534218762),(441,1135012671697158205),(444,1139544862318485692),(446,35737886392352),(448,856757880895007686586643243027),(450,120410952908914),(454,7084401006901038776476),(460,1585317101915709472),(467,4868318102952822983529721699237919),(470,35738154893360),(471,1441187618913452064),(472,4868357695575204095682181102698528),(474,136905372827879),(478,8670956121173276180594),(482,16712007737),(490,9335173992173523943454),(495,12214255646),(497,1085496717980852429),(500,14698496147),(508,34759015656392787813941270),(510,1049465171377447046),(513,117269752556261899925921871),(514,108816532174561988472799270),(525,70730646814484620961644594),(526,139104596959389),(531,12175256455500821782538),(532,262473514573408822846990909450),(533,6494042131851751071879),(536,1612415116274950179),(538,680106769611423799),(541,26297162157928485549760538),(547,921139219441970303187357696050),(548,16107421729),(549,118211393142935),(553,2028466292051599846406918072688663),(555,1067473522573025395),(556,1044962122311000233),(557,1819518574713471015),(560,16926990841650492131721238),(563,14362001441),(564,1504246261309063238),(565,16174932113),(568,986372986695770134),(575,7505070978810781734718419558088734),(578,2535600812172100020686518409756689),(581,28723126303),(588,12470404365078758055954),(590,1121523315238051975),(595,2028436574538595664740951072702495),(597,120410953375858),(599,118211661160562),(600,120410684416114),(601,69521278363136448215449715),(602,432),(603,75262495293066586417733690),(606,37782289530702285125386272),(610,12618090908207934595091),(612,72542633564358457529622546),(619,4612095893826194112543),(622,1540279456911474758),(624,1540279456911376406),(626,391843406298734618),(632,16980517037),(637,963872585039945786),(638,1121528813870399654),(639,563016481593032760),(648,13651113095330338922551),(649,13892698187),(650,5111783787106199810167836115632335),(651,58830449360938),(654,14698602643),(660,1058466322848080019),(662,247603725516224686323537100806),(665,12212194965348715659298),(673,1540278906819895321),(674,1585333594590093344),(675,35738154893343),(676,562985691509030944),(677,539804123892523433964757057568),(678,37783211921949166198521888),(694,616564261504849560192244039702),(695,129208120270962),(696,15705358563),(697,15436898419),(698,15705333875),(704,120410617774219),(705,916146359274931756155043266610),(706,3547447),(710,108202661326179745518772275),(713,136127403725285994049282505562781470867474),(723,14351832620417824284678),(728,421969577030705656456758333513648002187274),(730,1040451924875903126),(732,76473745650164370754699433),(733,1121530463741853896),(735,1966144),(737,16712081577),(753,63475173277808086433841299),(765,1121528812594921645),(770,2312442301262406305528384630046738),(771,7018337715373481954060030612308060),(776,98416425255046),(777,118211795402866),(778,562985691509047338),(787,16106397727),(788,1139547610090717298),(789,75264155635162102235725938),(790,118207768846450),(791,124258908258418),(800,9298240006267967348906),(803,1630431714076123171),(804,4868318102952822942996223997763606),(808,901329760961706433389148102732),(813,30225285546889652440727562),(815,1135041810433212531),(816,129207314800794),(824,1121498023584948377),(825,139104932561077),(826,1121530463808970936),(832,1017933926738837618),(834,37783175023969513712836634),(835,1711436585663037532),(836,1711436585663037500),(837,1711436585662906428),(838,1711436585126035516),(839,11437373169657520111647),(845,139104932561010),(852,63140865398124028221031242144504447048),(853,16643981342),(854,55497419007053436558229603100800909382),(855,4021867635813772754988),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(859,1837537374155546696),(861,8338914727845095194738),(862,4868318102952822983528620644098073),(863,3514655),(864,3547451),(865,1450127),(869,3186967),(870,132504641413265),(875,3318043),(879,14351814606019314769930),(881,2434136759790973803798492227059736),(882,1058456975187476648),(885,14794739135668052885538),(887,4125806661722910743014263376384913609589063714),(888,579425458704447166655320440862),(889,156547503083042128428006817740758154731546),(894,1751932143837470730),(895,284755831075917288663650066470),(897,30225064172449968842620944),(898,35738154893344),(903,940931153109499728499986358304),(905,3449143),(907,30790016974870),(908,6491138615640113003696900110884896),(910,3813583975953095399874167421898407295639011343),(912,35738154827808),(915,9335174026812368273522),(926,145657469609199642671983077534381105168402),(927,623997044324473768516387455091),(930,11437373169657520209951),(931,1837523629521952844),(932,3318099),(936,129207784546474),(939,264946977058590268120166260767),(941,3514703),(943,129207314800774),(949,8276094658303894024842268803063837),(950,164713947582120949846141235124074658938912),(953,3514711),(955,14430101639),(958,64985297241889629805297678),(959,1058466323318284403),(962,76171514199764863850987635),(963,199018853261347),(964,131951194357894),(969,409868250168680467),(971,1116972981198831736),(972,1139547611097325760),(975,3514715),(976,9298240006267967209642),(979,371),(981,3416427),(982,5030513005692654229136397750763550),(986,1116998271308333089),(987,9187564043223227007144),(990,11806479192865622130736),(991,8523413693231168536710),(993,3449203),(998,174),(1000,27808651491856696322809878),(1003,1121530462801936498),(1005,6490995069910369124448569723273248),(1006,18438295717155610491609113),(1007,68725584363552),(1008,396364600662482975),(1010,187),(1011,16174686353),(1014,9335020892325443477618),(1015,168796671168365079403162390341435395399708),(1016,11806208974138932191257),(1017,517946946456313882),(1019,837768498281513018),(1022,8634112156672665083962),(1025,810742502202261534),(1029,247613398103517339262421909510),(1034,2821370974911603770029138122646099838565089311),(1035,409860003831472142),(1040,864790096045736000),(1041,124806650757288),(1062,1414190210337841178),(1070,120410953302130),(1071,30225396254380090508771338),(1075,131954281529377),(1083,12482723894),(1086,2089335804690251615226250368565254),(1087,15772377295),(1089,819735405792378934),(1091,837749804301860922),(1095,927840490828922958),(1097,18136064266755552825303066),(1101,1121528813869998255),(1103,139103993348269),(1105,120410952753266),(1106,1067421837338091579),(1111,1135006073687965820),(1112,11806461178467179749408),(1113,1139543212648366256),(1114,1121528813869924466),(1115,21925134060230658921525850692854063571656474050566),(1117,33801217365467661710456948560858443338369357676578),(1120,846820507706706249576388157522),(1122,8634112154473641828406),(1128,72543592795026644483366943),(1130,950361788171845811),(1136,309519769796236659144075239438),(1140,864793393640194081),(1148,1135012669817847841),(1153,117279012911864392695742502),(1159,1585333595462623264),(1162,442401),(1178,120410953392282),(1181,8043744286519219970071),(1184,792729751214448679),(1193,13892706439),(1202,11806479192865622130720),(1206,1080969476168712253),(1218,14362820694),(1221,2332724718724998253256490438705158),(1224,563009333223759931),(1226,563016481593065532),(1227,16174686381),(1228,986405980031524979),(1230,413),(1231,1085496717980590253),(1233,66528238829624),(1237,3383611),(1239,129207314825423),(1242,8634112159971199967296),(1244,3547423),(1245,428),(1246,86441553801716306798895135),(1249,1121528814205984944),(1251,8486430102296889712670),(1253,8080619762471717273746),(1254,8671005662968670707912),(1255,2312442299146564760276648040136722),(1256,11437526296992653131814),(1258,11437499272096421175318),(1261,118211795427475),(1262,139104932921525),(1267,9150449851754554531870),(1269,98967590625448),(1272,8634058098081557733406),(1275,1134987379708313724),(1280,792357794553666578273781809182),(1282,420),(1285,136905372401833),(1287,139104395829436),(1290,66196141946249932333359162),(1293,1139547611097555058),(1299,1117010367546597430),(1300,3416445),(1301,139104931954745),(1303,1121528812528042168),(1304,1139547610090455154),(1308,139104932921458),(1309,123323642009937538569273382),(1310,139104395829424),(1311,1966110),(1312,1135026963468754974),(1316,75264524642109965081100456),(1317,12885426230),(1318,1017933924591100018),(1319,9187537021625127215218),(1320,8633787858466026315806),(1321,7084396487906167980065),(1322,9150449853955188408377),(1323,8670987641972487217325),(1324,544971292731113504),(1325,74960116142554318387806238),(1326,17594266599438),(1328,2028466290842674116885172300431366),(1329,32947139636544433371283490),(1330,1067448230181216398),(1332,9150404801458388541468),(1339,9298275992726473170974),(1343,123617277192009961460531234),(1345,129207784136843),(1346,1058466322848465038),(1349,1139543212648317098),(1350,1058470171944280203),(1355,1121528812594897041),(1357,16980476085),(1358,11585073225236054728730),(1367,517973337956999210),(1369,139104932765884),(1370,139104932503705),(1371,1135044010866016371),(1372,37782916774058281973399612),(1373,3449191),(1374,129207314800787),(1379,12885426206),(1380,463919145969901590),(1382,16710967353),(1385,120410818691186),(1386,13208990287238907355206),(1387,12470512453119216607250),(1389,61356343022191452939870230),(1390,9187527987488173162550),(1392,9187577559522016379086),(1393,120410952876146),(1394,129207314784410),(1396,1121528811856715921),(1399,63779392733266),(1401,1085496717511073962),(1402,96718677800160054364004384),(1403,50583642456090),(1405,68725584314442),(1406,6490985157319089344654892337651744),(1412,9002979499001490104468),(1414,9298280541963484291187),(1415,136905372786864),(1416,136905372786872),(1420,16174678121),(1425,1139547610761756872),(1429,11806208971389213605905),(1430,139103992914077),(1431,1139539913509298381),(1432,26296202859679909463449626),(1435,127008023060630),(1437,136904701657257),(1441,1139547611097522345),(1445,11437526317883373985814),(1446,409860003831472150),(1447,12618036865563303231567),(1448,9187500967539139477657),(1449,50032946708506),(1454,8043618185727237677083),(1455,963872578529910807),(1456,120410281820299),(1459,17594266632214),(1466,9335174029561348849864),(1468,13872496536164938293303),(1472,3408064),(1473,981902930159935603),(1474,14430126215),(1477,136905574195431),(1479,131953476337832),(1480,127008761307271),(1483,111829881506892948957519927),(1485,120410079911963),(1487,136905372328105),(1489,105563720744993),(1491,1450155),(1492,129207784562827),(1495,708177872841491411418101317646),(1498,981883686357368922),(1501,1139544862251368652),(1502,9298140900131283918875),(1503,6368939089060312379133258705018920),(1506,12765561280206010277919),(1509,183),(1510,129206508986507),(1514,74962293205176722878677106),(1515,927847086958428193),(1516,1035933478015516705),(1518,7084261373319203307553),(1519,1080983769818849307),(1521,282280555275775397087943393303),(1526,517946396431958042),(1530,8486466157489234174016),(1532,116006866083914),(1533,14430027799),(1535,159),(1538,127008761372807),(1539,66526292607008),(1543,8486488680436583743688),(1546,1053947876525031457),(1547,981890282486972449),(1550,105564860842038),(1552,9335174029561348923596),(1553,14698561563),(1555,579425458704555253046377447483),(1559,16711614581),(1560,16711065657),(1565,9297996782740225589302),(1568,1058462474557784206),(1571,9335137998015349252265),(1575,1040451924875927757),(1576,96768433111182),(1578,1121528812595151024),(1579,9298280541963685626060),(1580,14430126103),(1582,139104396075069),(1585,68725584298016),(1587,130306826453197),(1588,136905372786861),(1589,9187564045425672847533),(1590,139104932995279),(1591,12886081569),(1592,284752505349182113926925770781),(1594,1085496717980950733),(1596,9335137963375833579550),(1597,1121528814004502732),(1599,16174686377),(1600,1085473075192119329),(1601,986406528108871734),(1602,132506923630797),(1607,139103993151661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c4a8804d11bd 0x1365b389331142 0x8564c2816511bd 0x5d40f08bcb0099) (w 0x1d2026c0cf033e 0x1e24073803d043a 0x22844ad88df014e 0x37414f801508be)) (q (w 0x67c0ba81e1003e 0x26743978b67009a 0x2f2c4dd86bf0312 0x5d40f08215019e) (w 0x2f2c4dd86bf019e 0x18c01c83ce807b 0x184c0dd80a10146 0x216410e883b1036))) (q (q (w 0x39c0708275130a 0x239404b81f90056 0x1cbc35f80dd1796 0x26ec5b38069002a) (w 0x22b44ab8817133a 0x7c0ba803d12c2 0x1a0201cc19f019e 0x224255810d03a2)) (q (w 0x794466403d949a 0x238a026c0dd003e 0x202a051c0dd03ca 0x23040388545097e) (w 0x29e487817b04aa 0xd6c16d86cd032d 0x29c07c88dd0e7a 0x21c2278315062e)))) (q (q (q (w 0x20145138c07121e 0x3a446c8881043a 0x1e2c0d7898502ca 0x62400a80690ee6) (w 0x13405189bb0d7e 0x33c5b3899d0e5e 0x6400f80391796 0x1345718214809b)) (q (w 0x1afc06e801f0072 0x33c5e58b671376 0x1340f288e4809b 0x7c5e58b6701ba) (w 0x1f3201cc039019e 0x3e4002404d84ba 0x28e06e8ae3130a 0x29e47188930e09))) (q (q (w 0xd8c4aa81391796 0x1db2067c03911f6 0x3140468b4b0cca 0x1e2c15887df18c6) (w 0xc3c52c8a050e26 0x2bd4477888511e2 0x17044ce872f16ba 0x1cbc5ae8af511e6)) (q (w 0x3242f140c5933a 0x2f54064c4af01f6 0x1ddc40388f7179a 0x14bc631832b090a) (w 0x221447883310252 0x2bd4062815d11de 0x1cbc0bd8b5d14b2 0xac447740c5933a))))) (q (q (q (q (w 0xc5c0fb410d910a 0x25c4b28af50096 0x1704038810d06c6 0x2d9c4ce872f05ea) (w 0x7c06780c50312 0x645e589bb0d7e 0x3102086c0390cfe 0x37427783e50c26)) (q (w 0x624034810d0652 0x1cbc35f80c516ce 0x645e5899d1376 0x33c00f80390cfe) (w 0x4dc0f682ae818b 0x29540b2868f0e8a 0x6447988ef119a 0x3a44e7410d803e))) (q (q (w 0x23645b3817d0096 0x259457a831716ba 0x2f2c0868363012e 0x1cbc35f871305ea) (w 0x26144ce89bb140a 0x19fc00f80cf018a 0x181417740978072 0x4f435840c59696)) (q (w 0x31407686df055e 0xb2062c1370266 0xdc4062802d8a5e 0x233452a82f51162) (w 0x221447d88f311de 0x1cbc502871311e2 0x2f2c01c8019133a 0x4e457e40c5803e)))) (q (q (q (w 0x3dc46b40cf96ba 0x2bc021801500ea 0x12c0c488930392 0x33c1618b6702fa) (w 0xd8c4b2822f0226 0x26ec35f84d3018a 0x19fc4ce872f0fb6 0x1d65e580970072)) (q (w 0x25e47d82f50219 0x33c0b284d711ad 0x1c4c03a8985012e 0x26ec502872f0d7e) (w 0x1d601c8bcb133a 0x25e2be857b0d11 0x4a400f838500e9 0x2cc5a58604818b))) (q (q (w 0x1c1438b871306e2 0x3144c280f1140a 0x2214478801f0072 0x233400c88f311f6) (w 0x2d9c059cbcb14aa 0x1de03a801f00ee 0x2cc03b84e51309 0x1e5a03bcbcb119a)) (q (w 0xd4571810301f6 0xac57a857114d2 0xd8c3828c830d76 0x25ba059c99d0e5e) (w 0xc449b866100b2 0x22a44b388e301e2 0x26743f180970a16 0x1c1411780b3130a)))))) (q (q (q (q (q (w 0xe45e5807706c6 0x31600f80750032 0x122435b840109b9 0x11c40c2852306de) (w 0x2204513890f180e 0x4a409a80c515ea 0x1dcc35f878b0e5e 0x26743f180971376)) (q (w 0x1c1411780b3130a 0x1d45e5807706c6 0x1d600c801f0072 0x2d9c18a80af139d) (w 0x29c449817d0096 0x83c3f1809700ea 0xd8c2a4899d0e0a 0x7c01c8bcb00ee))) (q (q (w 0x37410b84ee8073 0x2401a89ca8097 0x3040b240098956 0x80c5af88ce806b) (w 0x2645a680dd1796 0xe44738911120a 0xa2a03ac019003e 0x240440b89bb0f3e)) (q (w 0x14bc28987d080ef 0x14045f18af68133 0xc7429784d70a0a 0x2d4c5a689071226) (w 0x1d448640a7920a 0xc4c488801f014e 0x292a03ac03911ce 0x5a409640a781e2)))) (q (q (q (w 0x96c0f385230232 0x2bc0d98912815f 0x4a409581351092 0x1e2c47389071112) (w 0xe7c05140af933a 0x24440578b670f9a 0x1d400f8039004e 0xe448680391202)) (q (w 0x122421d88ce8147 0x21744d789851796 0x1984542812907a2 0x28c013c0270872) (w 0x28e03a8039003e 0x142c0188bcb0009 0x261427c8b4e815f 0x4a429183850912))) (q (q (w 0x2ce4dd87731212 0x3072062c39f0d75 0x1f34062898502ca 0x7c03a89110166) (w 0x28c4dd86bf0ae2 0x1aea059c0190072 0x29c048403d807a 0x240401e898509f2)) (q (w 0x7c03a89110166 0xe405180190ae2 0x245201cc1a9003f 0x119c48884f90fc2) (w 0xe400c800717ea 0xf44007403d803e 0x13e40bd82bf0fc2 0x233c00384671222))))) (q (q (q (q (w 0xe400f803d1796 0x9d462e8720801f 0x1f9c587401f9166 0x2c4444d82988073) (w 0x3c01ecc69161e 0xa241008a4880eb 0x31a458782730f6e 0xe403a40918b52)) (q (w 0x16a451c4075801e 0x29e2e188b48147 0x2e3a059c89b0f99 0x24c4b683a9102a) (w 0x20dc3f984a7156a 0x22844ad88df0d7a 0x3c5ef893311ee 0x1fca062c0751796))) (q (q (w 0x25dc47b88df06c6 0x318c47e40cf97be 0x2f2c06740e991de 0x25da062c075018a) (w 0x24cc07bc1390016 0x86a07dc95111ee 0x14407d410380e6 0x3ee0078075018a)) (q (w 0x194412486fd0f65 0x1eac1cc82670b8a 0x2e043c586bf0a2e 0x23d44ce89bb083e) (w 0x5fa086c8eb0ffa 0x1eac03782130042 0x28145c085671576 0x24bc496888d1262)))) (q (q (q (w 0x45208cc00f0cc6 0x29744c2846317f2 0x26ec3b98c630526 0x12ec0088a608257) (w 0x13bc3be84b307f6 0x3bc0424115822a 0x3740c28115130a 0x42c01d81330256)) (q (w 0x318c35f879f08fa 0x23f4475852f1376 0x216478888511e6 0xbda085c5550e1d) (w 0x183430785ed0b66 0x21604288ee822b 0xd1c17682751281 0x1f3415286f3094e))) (q (q (w 0x239449c8961115a 0x205c09c8069005a 0x12d43608a050e26 0x235c0f889568257) (w 0x4ac4c2412d9296 0x2d4c111800b03f2 0x2d3440b8139002a 0x17041108085025a)) (q (w 0x4ae4dd86bf0ae6 0xd741af8719030d 0xe9c46884a717da 0x1cbc450895b11be) (w 0x3c5028713133a 0x24cc00781390256 0x23dc4a8800f0256 0x2f2c07d800f0256))))))) (q (q (q (q (q (q (w 0x45614481148257 0x4b647581df100e 0x3c41c0805f0241 0x99c081812d130a) (w 0x1afc3b9879f0732 0x23344ce89bb0f16 0x23c444288ef11d6 0x77c005881a80bf)) (q (w 0x77c406400b8272 0x2e02881150016 0x26f426b8a1b11c9 0x48449d80d48243) (w 0x2c4c289bb0d7e 0x35601689388017 0x2d34078898500a2 0x2c495815d11a6))) (q (q (w 0x3ec0bd83a500be 0x2e095800f1796 0x14402fc0f701a9 0x1440fc40d58272) (w 0x261426b89bb0d7e 0x254447b80d501ef 0x2f2c007812b0016 0x43433f80848017)) (q (w 0x114a042c00f11de 0x111c11885770806 0xd741af87cf0e02 0x39c0fe86df0342) (w 0xa2c1528bed153a 0x46416b82670c8e 0x37400a8985005a 0x4e45a688170432)))) (q (q (q (w 0x26ec3cf86bf0cc6 0x12d43608a050f86 0x2140078b810f56 0x4362448ae081ab) (w 0x4344c284950b61 0x1742c186230c62 0x129c152856703aa 0x252c49588d7129e)) (q (w 0x21406a894d112a 0x1eac50287c30e26 0x22da042c00f1702 0x1e7c16b8a9d06be) (w 0x4e425a86c11376 0x205c5a6801501ba 0x4e410c89851266 0x25444dd879f0d7e))) (q (q (w 0x2f2c07d808511ee 0x2b5c57d40858016 0x134c02888fd0fbe 0x3c43a384e081ab) (w 0x1d9406a898507b2 0x99c0818001058e 0x1afc3b987930732 0x26744dd841f0f16)) (q (w 0x23cc47588cd11ea 0xae206ac8f1110a 0x2584456860704ce 0x1e7c4b888e51272) (w 0x26ec5a6802d0d7e 0x4e42b8817b0212 0x43606a80f701aa 0x282c04f82411769))))) (q (q (q (q (w 0x224c185830701be 0x4144b2882f060a 0x2254028895706c6 0x1afc081899d0e5e) (w 0x23bc46b892b1376 0x42402f409f821a 0x27c47b81390ae2 0x254404f88f701ee)) (q (w 0x3c0058085013e 0x148a005cbcb01f6 0x197c275405f961a 0x24401e40859716) (w 0xf62d4801f0aea 0x2464b283051621 0x23407782eb0339 0x22844ad897702b2))) (q (q (w 0x2761e4809c813f 0x12207bc14f16c1 0xbac4ad80498e8e 0x8e452e818901de) (w 0x1fba07dc9bb0d7e 0x1324024816308f6 0xf64262817b12b6 0x122084c9bb0ee6)) (q (w 0x4241b1808d012e 0x3ec0398071058e 0x1f8c3c583d9098a 0x1264dd8773133a) (w 0x23ac0ef8039100d 0x594094805e80e7 0x1afc0398985007a 0x1ce00788cd1376)))) (q (q (q (w 0xcb44e185f90665 0x2d0c588889b066e 0x9ac58740fb8b52 0xe9400f857509fa) (w 0x2b44e1401f8b52 0x226c1b183050c62 0x2b64728b111716 0x78c04283050869)) (q (w 0x7c1d280ad1622 0x7e039800f02f6 0x22b449c85c1034d 0x2442ba88e512c2) (w 0x1cbc38986c10e7e 0x267450284b5007a 0x3c039801f130a 0x19ec5178256803f))) (q (q (w 0x2acc57483ce807b 0xf4182870506b6 0x1f3401ec289147a 0x1ce47581df100e) (w 0x159c037805d1175 0x9d40f3881300bb 0x204440787ff094e 0x1f0c55d81df100a)) (q (w 0xf407f867f140a 0xf603987cd0cc6 0xb1c4c5847b0ed5 0x13141a880710e3a) (w 0x6040b2810309ee 0x23340b083d901e2 0x23c444288f311d6 0x1afc4ce878b02f6)))))) (q (q (q (q (q (w 0x161a038c9bb0ee6 0x23141ec806f159a 0x198c46d88d911ba 0x1ce5028abb0862) (w 0x1f3c2c98577088d 0x1840988209060e 0x3c40b280cd0e8a 0x1c4c4dd86bf054a)) (q (w 0x1cc042ca050f86 0x10c40d1828903ce 0x19fc5028abb0cc6 0x261403880ff0f9a) (w 0x7c5c087ab007a 0xf6007800b1796 0x217c32d82430e41 0x1714061842303d6))) (q (q (w 0x17742cf82c1155e 0x183454b860f0fee 0x1f344788289173e 0x31d440388f50ffa) (w 0x23ac46683cf03be 0x1ce607857311e6 0x2a5c56e82c10e05 0x2adc2a480b70426)) (q (w 0x237461d8805118a 0x236c46c888111ca 0x1c0a048ca051576 0x2dc10780c3860e) (w 0x204c2a489650ace 0x206c408880f0ffe 0x25c2084c99d0e5e 0x22ea086c95903e2)))) (q (q (q (w 0x2abc2b3806f0456 0x1f0c55d896912c2 0x30a08cc787140a 0x185404b820f0486) (w 0x4641b1854912ca 0x18342ee810d0f0e 0x24415281090512 0x1cbc33183cf18ea)) (q (w 0x1f342b9899d0fc6 0xec607807303be 0x2594618861e8123 0x234c49c8567054a) (w 0x31d40488931125e 0xec6078073079e 0x28143e1899d0e5e 0x25c0ac40738ae6))) (q (q (w 0x1f8c078808506c6 0x2ec1634085933a 0x1d1c26280ef05d6 0x5841ec808d02b2) (w 0x21446d88d911ca 0x26743c5817b0862 0x2aec4dd87730d7e 0x7a40a14091940a)) (q (w 0x3342a4861500d2 0x234c49c82a50302 0x1cc4c280710122 0x1afc38987ab007a) (w 0x7c4dd8a051702 0x2f2c005800f0cc6 0x7a4244856c803f 0x2cdc2cd84e701ba))))) (q (q (q (q (w 0x23da01ec5af07d6 0x5ac1c64073803e 0x127c26885f30cee 0x2c8c3298ab3126a) (w 0xc7c0de8091879e 0x74c24e88228177 0x18c424481548187 0x3be2b2861f0c46)) (q (w 0x1e22084c95b094d 0x2dd40ab885501ee 0x3bc01581fb037a 0x1f3450287c3054a) (w 0x237c15280ef0176 0x2f2c0398a050f86 0x466007800b003e 0x714104801702d9))) (q (q (w 0x23dc066833d0262 0x3c40c081650082 0x281435f871311be 0x15fc08c89851376) (w 0x2fea08cc01f1796 0x129c3c4817907da 0x2814389895b02ae 0x1622090c4b50d82)) (q (w 0x72c44c8191159a 0x281455d8713038a 0xc7c09080908257 0x4862e0800f151a) (w 0x256c4b5805d0761 0x198c3e6812112c6 0x28143e18abb0cfe 0x3c2b98b810f56)))) (q (q (q (w 0x1c143ee882a80bb 0x223c2dc8305066a 0x212c596831f064a 0x319c34841218056) (w 0x188c31884891776 0x24c42b381338c3e 0x4ac02e892f0242 0x7c46f8073054a)) (q (w 0x2f2c0058a050f86 0x17600781190ae6 0x236c46988810091 0x71404289328093) (w 0x26140388049019a 0x464502871300ba 0x2c285800f0cc6 0x74a024c01f1796))) (q (q (w 0x13ac5c281f50b02 0x53455b405d893e 0x7c46f405d80ba 0x4c429640719796) (w 0xd0c18583070486 0xd8c4b286150fe6 0x22844ad89770212 0x12d4360899d0e5e)) (q (w 0xa944dd86bf0206 0x7c024807100e6 0x212038c01f1266 0x1c4c47b80cd038a) (w 0x319c1da4073940a 0x42604e84ab0c56 0x148c0a480bf020d 0x12ac2858ae31146)))))))) (q (q (q (q (q (q (q (w 0x41e45181d2817f 0x2740ab88550332 0x1aec08480bf0056 0x1c45e5800b1906) (w 0x27c47b409d801e 0x26743c580f116ce 0x1d446f80511266 0x1c45e5809d130a)) (q (w 0x12c40274075801e 0x34a027c6291462 0x23409d87470216 0x2364285804f11ca) (w 0x320c4c28881119a 0x26743f1878b0e5e 0x142b889bb0eb6 0x320c4c283d90062))) (q (q (w 0x142c46d88d31102 0x8240e2816c800b 0xa944ea813105e6 0x1060208017009f) (w 0x23652e8b6705e6 0xe00186110c5d 0x33204ecb0d135d 0x130424c409f8b0a)) (q (w 0xddc10286230c3e 0x1ca43e48765088e 0x1b7c000857d059e 0x9140e3822d0c3e) (w 0x1fcc1528bed0ace 0x1afc0b28a050f86 0x2d9c07680e71376 0x10c1228036817f)))) (q (q (q (w 0x1fcc5f680e7038e 0x72c1414015802a 0x23ac06a82b0806f 0x261435d88ef110a) (w 0x10e2b888cd01e2 0xf3c1f2844b0371 0x35600a881681a7 0x187a084c49115f5)) (q (w 0x16ec438863114a2 0x28143e18b830116 0xda4617868a8217 0x4664ce87e30a7a) (w 0x48651888d50c51 0x1442095c6bb1309 0x218c4388a5114ee 0x4f613787cc8277))) (q (q (w 0x1f320a1ca570f99 0x267c3e641498602 0x53e52787cc829b 0x1f320aac2690f99) (w 0x10ac3e64157951a 0x57622c87cc82b3 0x1f32047c08f0f99 0x5cc3e64145828a)) (q (w 0x5a610587cc82c3 0x1f3203cc0790f99 0x4b43e6416b988e 0x3ee07d87cc825b) (w 0x1f32056c0ad0f99 0x1143e64115822a 0x5b60038466808b 0x5ce2b28b970add))))) (q (q (q (q (w 0x5d6009800f10e9 0x1cbc15e8c8103cd 0x3c4328879133a 0x13fa0bcc1750026) (w 0xd8c4ca87050aae 0x5e4432886310f6 0x3c43c82e513ce 0x4a4064417b8026)) (q (w 0x20f4029884d17aa 0x1ddc2ee84510d5e 0x26ac514868d025e 0x1404282863110d6) (w 0x15343d6872f0e62 0x17044b284bd0222 0x2074436887513ce 0x21941b188790202))) (q (q (w 0x21ec43f8a410382 0x4c007887510c6 0x1564452860a80a7 0x167c4d184c103b6) (w 0x9d45bc84f9169e 0xeb43e9877302da 0x21a44ce89bb0e0a 0xd8c43a817b00a6)) (q (w 0x21944f3817910f6 0xb94431887910e2 0x14e5ff8013001e 0x592064c0150311) (w 0x176a080c013023a 0x2e0c21c80f904e2 0x15cc59782fb079e 0x4a43308bde8223)))) (q (q (q (w 0x47617280a902ca 0x12d44dc811110ea 0xd6c34d411180a6 0x16fc0888a2b0e0a) (w 0x124431411180a6 0x4c024412f8026 0x16fc088887502f3 0x4c433805300a2)) (q (w 0x404432411197fe 0x15dc30f41018026 0x2ffc431417f8afa 0x5c0e280fc830b) (w 0x5e0c080cd02ca 0x2d345b380c11209 0x1ac42d380c881fb 0xcf4125835d01da))) (q (q (w 0x12d44dc854706fa 0xa9450287c302fe 0x61e0f889768193 0x28143e1817f0b7e) (w 0x23dc15281110b82 0x105c2ee85d68313 0x185457d89910452 0x1a1409c88651482)) (q (w 0x23e40b68c170922 0x9845294197854a 0x8a409485d50c82 0x24341b186150fe6) (w 0x4c47482a511f2 0x2ffc0c485730222 0x2ef400a8b668313 0x5fc0f8887b175e)))))) (q (q (q (q (q (w 0x12d450289b90f86 0x5fc0c34015854a 0x61e1528a050f86 0x211c0948a150325) (w 0x1141de808f06e6 0x239c47e88f1110a 0x2a2022c4390026 0x1160228193806a)) (q (w 0x2414189802d0151 0x219417280270202 0x9e25a89b90026 0x224132808f13ed) (w 0x21ec01588590326 0xae25a89b905ca 0x259443a80c11125 0x2674397802b06c6))) (q (q (w 0x64e08889768183 0x25941b18bdf1125 0x64c43a899d0e5e 0x23dc2df81110182) (w 0x18401b8a3a8183 0x4d44b189330206 0x281455d89b91126 0xa8c17482e70392)) (q (w 0x12d43608307177e 0x1cbc4b28549041e 0xd8c4ce87e3012e 0x1862e0897710ea) (w 0x1820c9c00b10e9 0x14c08886630182 0x2ffc47b85bf0312 0x30656a87d680c3)))) (q (q (q (w 0x1865ff844900c1 0x44648283130059 0xa7c00689130ebe 0x219405480fd01ba) (w 0x117c03082e50202 0x239c02984b51372 0x5ba006cbff0026 0x70c033867705b2)) (q (w 0x11ac32b80d913b6 0x2ea41e787f7110e 0x1ddc00983e3029a 0x2e0c01681290662) (w 0x31b42e188ef11fa 0x14c2b9886310fe 0x4dc214406780c2 0x12440b284f315f6))) (q (q (w 0x1f7c20380670152 0x23bc63688fd01d2 0xb94478886310fe 0x26e422f80610b82) (w 0xaa033c053096a 0x540f8845f01fe 0x5fc0308c6d0b82 0x14c50287c3054a)) (q (w 0x365ff800d00ce 0x1f8c397852f0e1d 0x26e40224067933a 0x18422f80ff096a) (w 0x11643182e500a6 0x298c1b8824f0e41 0xbe420384830d52 0x23bc2978c630fbe))))) (q (q (q (q (w 0x11ac4038b2b008a 0x1f8c39786630b82 0x239c4788885133a 0x14c07f88fd0026) (w 0x345ff845f00c2 0x2d9c02580a8808b 0x21ec0158bbd02d2 0x3fc25a89b91226)) (q (w 0x14c030845f047a 0x3152015c2e50026 0x259413a8305021e 0x1cbc01580270a92) (w 0x14c030823d133a 0x34a006c045001a 0x2ffc006402781b6 0x10bc0aa860c801b))) (q (q (w 0xec4e6402b8bda 0x17bc0d2404598da 0x73c29484ea8097 0x10e4047849f0bb6) (w 0x494482408f8112 0x105c2ee8ab881b3 0x36206dc5db0baa 0x36a06cc86501e2)) (q (w 0x39403f40e98452 0xb94054882709f6 0x1b0c1e58c5480ff 0x39611e80f9139a) (w 0x3e60878c7b0cf5 0x3e419a804b0305 0x1a404c404b81be 0x11ac63740fd846e)))) (q (q (q (w 0x360308013001a 0x218a092cc590151 0x7e00988e7003e 0x94c1ad865506f1) (w 0x8a40f3834118fe 0x303c1e741379516 0x50448941558076 0x5a6444890110ca)) (q (w 0x24e443d88ad0109 0x554054816903e2 0x1b043e1817f026e 0x170417284b5140a) (w 0xa942b98c750cc6 0x340298013003e 0x82402a408580c2 0x1d1402b855709ee))) (q (q (w 0x219407887e1019a 0x1f8c0d8811302da 0x5fc25a8585133a 0x1561528a050f86) (w 0x105c4c8855908d1 0x8a42ea85db0bba 0x2aec21880550c2a 0x26ec50288f90eb6)) (q (w 0xf6415287e703ce 0x2f6447482bf17ae 0x198c009808502da 0x15cc006806100a6) (w 0x244c297807680ab 0x4c43289050626 0x170400f801500af 0x1842b980550442))))))) (q (q (q (q (q (q (w 0x65c4744077801a 0x4c02a822100ee 0x1562b9800d00c2 0x5fc49c81f11201) (w 0x1de1528a050f86 0x202202acbff00a9 0x5a405481df022a 0x239c483890110ca)) (q (w 0x2ffc172800d0026 0x216029806100aa 0x218c09680af0151 0x2ffc44288f311d6) (w 0x4a457280f8815f 0x7cc4b28b67060a 0x1cbc006893910d2 0x14c0308a1b133a))) (q (q (w 0x243168106822b 0x259445740098d76 0x31d407c8305066a 0x41e50d80bd029a) (w 0x21ec4b480f10061 0xc65028abb0862 0x2efc43889c70b19 0x25c18583070282)) (q (w 0xc41b1854912ca 0x2a421881070aca 0x1f8c39785c10012 0x2aec25a86c1133a) (w 0x2bc08a850b140a 0xb9450d8085001a 0x154029806117fe 0x1524091883a8013)))) (q (q (q (w 0xc343ee87f08063 0x2674397887b1076 0xdc1738902820f 0x2efc09a81310b4e) (w 0xc2c18388930206 0x20cc40f8831103a 0x41c082836312ca 0x198c2e080090062)) (q (w 0x1b044dc899d0e5e 0x4545028abb096a 0x286c042800d015e 0x14c0308bff05ca) (w 0x19c436400980aa 0x214005886310f6 0x34009800900a2 0x26029805517fe))) (q (q (w 0x1ab4318844d0d0d 0x13cc27b80c108d2 0x21943f0855b0aae 0xf642e082e5120e) (w 0x1d6c4ce87e302da 0xc65028abb1376 0x3cc09f80010da9 0x1c5c0be834301d6)) (q (w 0x200a000c4b50d82 0xde5ff80bd029a 0x182407c85ef16a1 0x15942c3859f190a) (w 0x2ffc0d48079006e 0x4e40c640378fce 0x244c078803110fa 0xdc03d890710ca))))) (q (q (q (q (w 0x26e455d843100f2 0x2f5c1ec84b5140a 0x2f6447482bf0362 0x1545ff800902da) (w 0x3402980610026 0x81c0e2827e8013 0xdf40c8835f06ba 0x5fc25a85850e0a)) (q (w 0x361528a050f86 0xaca018cbff02f5 0x24009801d17fe 0x1074424401d8062) (w 0xb9405d80a918e2 0x195400988e70012 0x2ad44144031803a 0xc4189846101c2))) (q (q (w 0x4c47382a5003a 0xc4182807c8063 0x4c59d889f1042 0x2cc2018c009003a) (w 0x3bc24480a91846 0x7417287a70c46 0x4c47382a50012 0x35423040378aca)) (q (w 0x170401b89050626 0xde00988e7054a 0x1e9c029cc2f0c3d 0x239c152801d00ab) (w 0xdc18285650026 0xc600988650062 0x122c0bc86bf0069 0x2ec0548031006f)))) (q (q (q (w 0xb94009801d0012 0x2444f8b3b07aa 0x22c0244061803a 0x192203cc0090026) (w 0xb9403c80a901e2 0x1ec006886280f7 0x24018857f00c2 0x200c55a881c80c3)) (q (w 0x2cec05d80a9006e 0x4c00e8009113e 0x1afc08e407b85ca 0x24009848b018a) (w 0x1b942488ada810b 0x3c403e87f7176a 0x2cec17280790152 0xc1444f8009003a))) (q (q (w 0x1e403e880280f3 0x184182830d00f6 0x740048b3b113e 0xf404840618062) (w 0xf6004801d0026 0x56c0a58c8f0185 0x17c421981611536 0x159400e8009007a)) (q (w 0x16bc2f98b22807b 0xf401b80a880f3 0xde172803100c2 0x208a03dc57f0019) (w 0x2ad4049867b00f2 0x1ec182830d103a 0xf43bf803710c6 0x184018801d0012)))))) (q (q (q (q (q (w 0x4c04580c4806f 0xc401b80850012 0x27743db403190ea 0xc42d484f102d6) (w 0xc65ff8009003a 0x2ad441081a91005 0x2ffc59d889f0362 0xc4004801d0026)) (q (w 0x17cc1198262806f 0x2ad413680931046 0x2ffc15f81b11746 0xc4004801d0026) (w 0x187c0b88aee8063 0xda01eca050f86 0x1cc47540318062 0x198c00988e710c6))) (q (q (w 0xc2c3774037803a 0x7c41af800d115a 0xa940bf834102d2 0x15fc2e08013006e) (w 0x1b0401886630012 0x7450287c3096a 0x77405c8b0880c3 0x1840548c050b6a)) (q (w 0x55c018887f05ca 0x1efa030c009079e 0x1c15f81b102b2 0xf3c32b80610336) (w 0x27ac2ce81ef0582 0x2ffc59d813d174e 0x4c43f87a10452 0x1860048031003a)))) (q (q (q (w 0x17c28e8a830399 0x2742cb873f005e 0x7403085a909fa 0x73a017c0090062) (w 0x14941f48a83180a 0xbc21987510efe 0x2e6c311402f8012 0x28143e182a517da)) (q (w 0x239c038886280bf 0x23a401a40618026 0x17c5ff801310c6 0x26e421c85d90452) (w 0x23a401b4035896a 0x1cc43d40378026 0x4c03b816903e2 0x5fc01886630b82))) (q (q (w 0x28143e18037054a 0x174402f4073803a 0x19da02fc5650452 0x187c318809316a2) (w 0xdc03982a50362 0x1594009803517fe 0xbc02e80a90c06 0x1f0c17280090062)) (q (w 0x18201ac01d140a 0x1e1201bc01311d2 0x7401a83b50b9a 0xd601780090062) (w 0xbc2ec805f11ed 0x18202ec0350866 0x188c152805f97fe 0x313c2448a050f86))))) (q (q (q (q (w 0x17422b8c67000e 0xd401785650012 0x2bcc5d38b0e805f 0x2400e8035005e) (w 0x23f408488ee805f 0x170400a8100806b 0x17625a89b90062 0x2ffc0cb406197fe)) (q (w 0x5cc5ff8c1680e7 0x24009806100e6 0x1ce50287c30062 0x18c433c858f08e5) (w 0x209c2b28671007a 0x105c2a185d30bb2 0x1cc47780350922 0x180c01789bb0ee6))) (q (q (w 0x2404580a90062 0x23a201ac2e5003a 0x364489403d97fe 0x4c00a890c80e7) (w 0x2ffc01888f70b82 0xda03cc02f00ef 0x5cc60b407b97fe 0x2ffc03ec16d032e)) (q (w 0x240098a050f86 0x1e403d8031005e 0x4444894035806a 0x18400a80a910ca) (w 0xc42e082e50026 0x22030c02f11ee 0x2ffc03040798116 0xd4009814918de)))) (q (q (q (w 0x28143e1807c806b 0x2ffc01880090026 0xd4030c07700f6 0x24c25b4035805e) (w 0xbc018807f1622 0x2400e80350116 0x2a4017805c80ef 0x1dc17280090116)) (q (w 0x4c01c8c6f17fe 0xe600e80350012 0x2cc587405d806e 0x1765ff805c80ef) (w 0x4c00a81450a95 0xc400e80090b82 0xbe02e8039005e 0xe62d4815f156d))) (q (q (w 0x6c2017cbff005d 0x4c0178bff0072 0x7400480350062 0xd60658008805f) (w 0x1e40548bff00e5 0xc4172801311ce 0x49c4314039806a 0xb944778bff0116)) (q (w 0xd422f80090afe 0xc42e0801480bb 0x2ffc02e8039006a 0x24342e08186802b) (w 0x4c018801500be 0x544cb8c6a802b 0x560178009003a 0x2ffc0b38abd17b9))))))))) (q (q (q (q (q (q (q (w 0x10e404480150026 0x4c01e40358012 0xc1c18581b48073 0x18540be8001008e) (w 0x23e442d886f06c6 0x142c0b685c117fe 0x1ec15281a9035a 0x90401880130b7e)) (q (w 0x31a401a8015005e 0xd60178009003a 0x31443c081e9013d 0x9f44328029178a) (w 0x2ffc2978491057e 0x4c4738913120a 0xd400a816d0062 0x1bfa01ec02f0466))) (q (q (w 0x36c2b28591078a 0xa41b18c5103d2 0x23e413e8a410922 0x8cc0b68c17057e) (w 0xf401c8bff0352 0xc400e80090026 0x5601a8015005e 0x31a400a803500c1)) (q (w 0x56004801d005e 0x45c0328143079d 0x2ea40ee800303fe 0x34443f814f1722) (w 0xb9400e87270ade 0x1d2001c009002a 0x8c00180298026 0x243400480150b82)))) (q (q (q (w 0x8a001cbff0026 0x2400a85c10c4e 0x540538bff0006 0x4ca001c009003a) (w 0x2650287c314a2 0x1ddc00ac1530f11 0x254c06b401d8112 0x11dc1fe867a8047)) (q (w 0x6043a28069060a 0x21c2017c2e50152 0xf3c011802f0012 0x16144dc89991842) (w 0x740ba8003096a 0x52004c8f7054a 0x82435840158112 0x3343a285a70c76))) (q (q (w 0x26d461380b702ca 0x22244898ac71216 0x12d42c289b905ca 0xa940bf81470f56) (w 0x111a011ca050f86 0x1f2414e8567016e 0x169c09a804f060e 0x3c40c081650e8a)) (q (w 0x1eac25a85851372 0x1f0c152817f028e 0xec430a8719140a 0x22844b1897710ea) (w 0x26743978023021a 0x8e15284b50b0a 0x2401180110029 0x4c00e80a911ee))))) (q (q (q (q (w 0x5d4331800305ca 0x26d401f80be8013 0xc00989091216 0x4c03840118cfe) (w 0x4c004890d10ea 0x1bc1d487f28013 0x258c4b583b117be 0x5fc0a387ab1142)) (q (w 0xc50287c3054a 0x5633f86630022 0x5423f810b0151 0xa94004817505ca) (w 0xc50287c311ee 0xb9406785be802b 0x5643a80150012 0x4c43a800b0021))) (q (q (w 0x64c02b401d806e 0x2400a8037003a 0x4d41fc40098026 0x71410485b10dc6) (w 0x161407880cd0e8a 0xa940bf816d096a 0x21d400aca050f86 0x1eac31980b70c76)) (q (w 0x188c24a861f028e 0xa9450287c30ace 0x4cc47c401d82da 0x44c5cb8c17003a) (w 0xe40d88567054a 0x240b68c1517b2 0xc50287c30026 0x22c4355400997fe)))) (q (q (q (w 0x14b200ec99d0e5e 0x161c24a820d03da 0x754311863b02a2 0x26d46138bf5016e) (w 0x242448989011216 0x1eac55d82e51112 0x1f0c152817f028e 0x2ffc09d4023940a)) (q (w 0x1040b2402f801e 0xc606680f10302 0x4c00c8bff13cd 0x662bf800d05ca) (w 0xc6054803110e9 0x23201acc2f0d11 0x21d425a8585054a 0xa5c24484eb01ba))) (q (q (w 0xc1415286770c62 0x16fc00c8031001a 0x242bf82e511ee 0x2ffc25a85851372) (w 0x265ff801310ce 0x612018cbff10cd 0x19ca01bc013001e 0xf6518812105a6)) (q (w 0x2b1a01fc00f147d 0xfa020c013001e 0x24028403f8026 0x1aec0884047807e) (w 0x11c4bb404f8026 0x2f7c02c812a808f 0x25c44988a112d6 0xb94023836312ca)))))) (q (q (q (q (q (w 0xfc33188f70012 0x1f8c39785710b7e 0x14651f8003133a 0x24449805917bd) (w 0x25c382803f0cc6 0x23dc1b1899d0fc6 0xc4b588a10b7e 0xb9404580a9147e)) (q (w 0x28fa004c04700a2 0x16fc02880090052 0x3d2004c0130062 0x1ac404d86cb09f2) (w 0x7452c835f04ea 0x274400d8013001e 0xa9438b84b50b0a 0x1f9c58c401b8012))) (q (q (w 0x6c0b682bf16f2 0x159c0f586230162 0x21cc37888710c6e 0x279c38b886f10b6) (w 0x1f0c4ce87d305ca 0x12d42c289d1140a 0x3c43c80030012 0xdc15280410026)) (q (w 0x2de42cf85988037 0x1f4c2ba801902da 0x16144e881e9133a 0x3c43c8003096a) (w 0x6fa00cc2a50026 0x6400d81230a12 0x279c01b80090082 0x4c007887905ca)))) (q (q (q (w 0xce438b401997fe 0x63c4f880dd0b92 0x1fb406988690236 0x283c41e80a90bba) (w 0x13e40bb82750d2e 0xdf43d5835b06c2 0xb940a38a5b010e 0x218c4f3887310f2)) (q (w 0x4c007800305ca 0x2ffc00c80090082 0x13e43f3809a8033 0x5b44f38879057e) (w 0x3c172801917fe 0x1d200cc0090026 0x6400488630f32 0x6e5ff801311ce))) (q (q (w 0x4c4738799025d 0xf45ff80190012 0x6400182e50ae2 0x2d409f401b8036) (w 0xa65ff8082803b 0x6c00c84f10022 0x1bc06440118012 0x64400681c503d6)) (q (w 0x51c3d584b50b0a 0x28143e182a502fe 0xc601988ba801b 0x31e400987990091) (w 0x2400c866309e2 0x8401840118022 0x2aec25a86c10ace 0xa940bf81470f56))))) (q (q (q (q (w 0x861858a050f86 0x15c401e8bff0021 0x4600c800305ca 0x19540c883050ce9) (w 0x2cec2cc87b703d2 0x28c2d484f10aea 0x12d42c280030022 0x4600c80090036)) (q (w 0x5743db86551715 0x16a427880030aea 0x16a451c80090032 0x2abc12883408037) (w 0x84c3e586eb0456 0x24244da82cd088e 0x1b04444890b0836 0x1f0c0bf8abb096a))) (q (q (w 0xe40084031940a 0xa943a280288067 0x5b425a85850066 0x2400c84f10022) (w 0x71c0108bd88053 0xc41d5834117fe 0x1b0401982a50052 0x198c33f8013096a)) (q (w 0x4400180250032 0xc1728571007a 0x2400c801b0032 0x1f0c009802e8023) (w 0x660018011140a 0x12d44dc806b018d 0x1b7c15387168037 0x1ea420281ed0342)))) (q (q (q (w 0xdc453f81d90d62 0x267439783af06da 0x75a014ca051576 0xb9c0c58405014a) (w 0xc1402a82a705d2 0x201c595801b0052 0x1cbc431801f08d6 0x2aec25a89b9133a)) (q (w 0x2400c8663140a 0x239c47a88f1110a 0x23cc00187fd0026 0x7e5ff801111fa) (w 0xb944ea87450249 0x4c424c4029854a 0x38411f874916ce 0x84c371801703b2))) (q (q (w 0x2dc31184890052 0x244c43286390c76 0x242c20d8909136a 0x12d42c289b91112) (w 0x198c0a387ab1576 0x28143e182a502fe 0x2594006887a802f 0x25a2006c99d0e5e)) (q (w 0x188a010c8ad0042 0x29440338119003a 0x1c0c36b81ab10e2 0x71c12181d90d62) (w 0x152430a87f30686 0xc1c185802106c6 0x5c086800d060a 0x198c25a86c11372))))))) (q (q (q (q (q (q (w 0x28143e182a502fe 0x44009801f17fe 0xe4006c0190006 0x116c36b813e802f) (w 0x5400081510fe6 0x10c40ea83d906c6 0x8c319863b092a 0x2dc30f862317ae)) (q (w 0x16c0b1846b0226 0x2e8c15f81b10ace 0x4c5ff88f917b2 0x940b680070012) (w 0x28143e18abb001a 0xc00881470f56 0xb2000c017054a 0x1aec0ec88ef05fa))) (q (q (w 0xbb407680a9040e 0x15c417287170e8a 0x23c444284b50b0a 0xdc41b6837d0002) (w 0xc4ce872f075e 0x4c473801111fa 0x1b407386b2801b 0x564ce872f1656)) (q (w 0x11ac0f5804305e1 0x3400a88070e06 0xebc1be836d06e2 0x2674397800105ca) (w 0x221400184b50b0a 0x23f447988e711e2 0x3600480130022 0x1fda00ac9970bf5)))) (q (q (q (w 0x43c2e1801501be 0xc14473830d104e 0x3c0048001001a 0x315a006c1850026) (w 0x24140948ad3032a 0x2a40b484d702ca 0x244c432800f009e 0x241728013120e)) (q (w 0x12d44dc80010ae2 0x5e00680030022 0xb94009800f04bd 0x5445740198022) (w 0xadc309801581be 0xcf413a80a901ba 0x4172837d036e 0x760088009001a))) (q (q (w 0x43c00885c30029 0x7418280010012 0x5c00c8011020e 0x177401a4015801a) (w 0x26743f1801d8c1a 0x152413a8009060a 0x2674397896506c6 0x5c00c8015001a)) (q (w 0xc1400e4015801a 0xd8c2a4896504ea 0x5c00c801510f6 0x444ce87e30e5e) (w 0x365ff8009001a 0x208460b80ab152d 0x155c2ad80df0eae 0xadc5eb8bf51592))))) (q (q (q (q (w 0x21943f3846b01e2 0x1c2b882bf0362 0x2ffc484802502da 0x4c473800d0006) (w 0x1e00080410012 0x264200ac0390019 0x1c0c0ed85e10ab2 0x8444d1863f0c7a)) (q (w 0x2de427c87bd17ae 0x216c437846b012a 0x23e45ec87b513ce 0x1f4c39782e5057e) (w 0x2ffc012816d133a 0x3400180110012 0x54009800f000e 0x3dc2588bdc800f))) (q (q (w 0x2a5c0ac860118ce 0x2e8c0cd80ab009a 0x5615f87e70362 0x299405080630c01) (w 0x107c08f860d00d2 0x1f9c5eb8015182e 0x2e8c15f8bd908d6 0x940b6819b0ae2)) (q (w 0x4004801317fe 0x1c00680030022 0x3c00c88628003 0xe0208bff0026) (w 0x26743e98b1916f1 0x21e4500827502da 0x4c00782e513ce 0x44004899d0e5e)))) (q (q (q (w 0xe5ff80410006 0x400180770011 0x45e588608003 0x1e009800f0007) (w 0x265e5800111bd 0x220a006c0011229 0x37414f84eb0946 0x4604788d70132)) (q (w 0x124429780e90101 0x261402288d716ba 0x233447283630022 0xf3c2b98ba9119e) (w 0x422f80ff0076 0x24009800f0056 0x238416585da8023 0x15cc008806904e2))) (q (q (w 0x117c07f88e506c6 0x23340048861001e 0x460008013119e 0x235c02580e301f9) (w 0x233c008802701ca 0xac07f88e5119a 0x4c430800f08be 0x465ff80010012)) (q (w 0x117c00ac0ff0159 0x233400988cf0012 0xf7a008c0110002 0x4c0088017801e) (w 0xa8429940118002 0x172c1a085df084e 0x14a00cc0b7155e 0x83c09c8019067e)))))) (q (q (q (w 0xc641b182c3060a 0x30ec36087c30f56 0x51c00d872f11ca 0x267407f84b5140a) (w 0x220446688cf118a 0x446d88dd11b2 0x145200cc013001e 0x4a45ae8ad31906)) (q (w 0x6401e88e50586 0x117c007846b100a 0x233400988cf0012 0x44000857111ba) (w 0x5a007c00107be 0x233c004845f002a 0x3c00088cd0026 0x3e00089151796))) (q (q (w 0x4600080131495 0x2f2c00580710009 0x4400780010026 0x21da001c003000e) (w 0x2f2c07d40058002 0x2e00480010026 0x440058bcb0159 0x1c0048001000a)) (q (w 0x1f945ff800d0006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h48 h55 h56 h59 h61 h95 h97 h104 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u34 Z1800 34),(R Z2804 u114 114)⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,Z1212,(R u48 Z2020 48),Z3194⟩,⟨⟨Z546,Z4067,Z546,Z546⟩,Z1381,(R u48 Z2235 48),Z3524⟩,⟨Z729,Z1539,Z2597,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),Z1867,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z403 u104 104),(R Z4009 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1242,Z2093,(R u63 Z3268 63)⟩,⟨⟨(R Z614 u108 108),(R Z4095 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1427,(R (R Z2324 u110 110) u111 111),Z3593⟩,⟨Z783,(R u127 (R u95 Z1598 95) 127),Z2655,Z3789⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3942,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R Z1900 u97 97),Z2989⟩,⟨⟨(R u65 Z446 65),(R Z4028 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R u34 Z2125 34),Z3339⟩,⟨⟨Z643,Z4119,Z643,Z643⟩,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3635⟩,⟨Z820,(R u34 Z1719 34),Z2700,Z3835⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,(R u82 Z1121 82),Z1959,(R Z3017 u114 114)⟩,⟨⟨Z518,Z4047,Z518,Z518⟩,(R u82 Z1332 82),(R Z2195 u59 59),Z3464⟩,⟨⟨Z670,Z4151,Z670,Z670⟩,Z1503,(R u48 Z2459 48),Z3692⟩,⟨(R u82 Z906 82),Z1769,Z2762,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z342,Z3987,Z342,Z342⟩,Z1218,Z2064,(R Z3199 u61 61)⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,Z1398,(R u48 Z2242 48),Z3559⟩,⟨(R Z748 u31 31),Z1545,(R (R Z2616 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,Z1875,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4013,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1254,Z2100,Z3317⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1432,(R (R Z2328 u111 111) u125 125),Z3598⟩,⟨(R u48 Z787 48),Z1617,Z2678,Z3800⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),(R u34 Z1906 34),Z2994⟩,⟨⟨(R u65 Z452 65),(R Z4032 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),(R u34 Z2137 34),Z3395⟩,⟨⟨Z650,Z4123,Z650,Z650⟩,(R u95 Z1474 95),(R u63 Z2394 63),Z3642⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨Z300,Z3969,Z300,Z300⟩,Z1158,(R Z1979 u55 55),(R Z3092 u59 59)⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,Z1344,(R (R Z2218 u108 108) u111 111),Z3489⟩,⟨⟨Z695,Z4157,Z695,Z695⟩,Z1510,Z2511,Z3706⟩,⟨Z917,Z1779,(R Z2779 u56 56),Z3876⟩⟩⟩,⟨⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u18 Z983 18),(R u98 Z1829 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z346,Z3995,Z346,Z346⟩,Z1225,Z2076,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z564,Z4077,Z564,Z564⟩,Z1403,Z2285,Z3574⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1583 95) 127),Z2624,Z3762⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,(R Z1046 u23 23),Z1882,Z2965⟩,⟨⟨(R u1 Z421 1),(R Z4017 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,Z2109,Z3323⟩,⟨⟨Z630,Z4109,Z630,Z630⟩,Z1438,(R u48 Z2333 48),Z3615⟩,⟨(R u48 Z796 48),(R Z1630 u31 31),Z2682,Z3809⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3953,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R u34 Z1917 34),Z3001⟩,⟨⟨Z492,Z4036,Z492,Z492⟩,(R u82 Z1316 82),(R (R Z2166 u108 108) u110 110),Z3439⟩,⟨⟨Z654,(R Z4129 u56 56),Z654,Z654⟩,(R u95 Z1484 95),(R u63 Z2401 63),Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2745,Z3854⟩⟩,⟨⟨⟨Z315,Z3975,Z315,Z315⟩,(R u95 Z1169 95),Z1997,Z3112⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨⟨(R Z719 u110 110),Z4161,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1515,(R (R Z2537 u97 97) u114 114),Z3721⟩,⟨(R Z940 u23 23),Z1789,Z2787,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3916,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),Z1854,Z2922⟩,⟨⟨Z380,Z4005,Z380,Z380⟩,Z1229,Z2086,(R u63 Z3235 63)⟩,⟨⟨Z593,Z4083,Z593,Z593⟩,Z1413,(R Z2300 u61 61),Z3582⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),Z3769⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,Z1065,Z1892,Z2971⟩,⟨⟨(R u65 Z434 65),(R Z4022 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,(R Z2115 u97 97),Z3328⟩,⟨⟨Z634,Z4113,Z634,Z634⟩,Z1452,(R u48 Z2343 48),Z3619⟩,⟨Z809,(R u34 (R u1 Z1663 1) 34),Z2693,Z3817⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3960,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R u98 Z1938 98),Z3010⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,(R u82 Z1325 82),Z2179,Z3456⟩,⟨⟨Z664,Z4143,Z664,Z664⟩,(R Z1498 u125 125),(R u48 Z2450 48),Z3684⟩,⟨(R u18 (R Z900 u2 2) 18),Z1763,(R (R Z2750 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z329,Z3979,Z329,Z329⟩,Z1199,(R (R Z2010 u111 111) u119 119),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z539,Z4062,Z539,Z539⟩,(R u95 Z1372 95),(R u48 Z2229 48),Z3505⟩,⟨⟨(R Z723 u110 110),Z4165,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1533,(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨Z961,(R Z1794 u97 97),Z2794,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3900 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u34 Z1801 34),(R Z2805 u114 114)⟩,⟨⟨Z335,Z3984,Z335,Z335⟩,Z1214,(R u48 Z2026 48),Z3195⟩,⟨⟨Z547,Z4068,Z547,Z547⟩,(R Z1391 u123 123),(R u48 Z2236 48),Z3546⟩,⟨Z731,Z1540,Z2598,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3922 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),Z1868,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z404 u104 104),(R Z4010 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1247,Z2094,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z615 u108 108),Z4097,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1428,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3594⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1599 95) 127),Z2656,Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3943 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R Z1901 u97 97),Z2990⟩,⟨⟨(R u65 Z447 65),(R Z4029 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),(R u34 Z2131 34),Z3341⟩,⟨⟨Z645,(R Z4120 u56 56),Z645,Z645⟩,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3637⟩,⟨(R Z828 u112 112),(R u34 Z1720 34),Z2706,Z3837⟩⟩,⟨⟨⟨Z288,Z3965,Z288,Z288⟩,Z1126,Z1962,Z3071⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,(R u82 Z1334 82),(R Z2196 u59 59),Z3465⟩,⟨⟨Z671,(R Z4154 u56 56),Z671,Z671⟩,Z1504,(R u48 Z2460 48),Z3697⟩,⟨(R u82 Z907 82),Z1770,Z2763,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z973 18),(R u34 Z1813 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z343,Z3988,Z343,Z343⟩,Z1222,Z2065,(R Z3200 u61 61)⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,Z1399,Z2276,Z3560⟩,⟨(R Z749 u31 31),Z1546,(R (R Z2619 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,Z1877,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4014,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,Z2102,Z3318⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,Z1433,(R u48 Z2330 48),Z3602⟩,⟨Z791,Z1618,Z2679,Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3949,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),(R u34 Z1910 34),Z2995⟩,⟨⟨Z455,(R Z4033 u23 23),Z455,Z455⟩,(R u18 Z1302 18),(R u98 Z2151 98),Z3422⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,(R u95 Z1476 95),(R u63 Z2396 63),Z3644⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z302,Z3970,Z302,Z302⟩,(R u95 Z1160 95),(R Z1982 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z528,Z4053,Z528,Z528⟩,Z1349,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3491⟩,⟨⟨Z703,(R Z4158 u56 56),Z703,Z703⟩,Z1512,Z2512,Z3716⟩,⟨Z926,Z1780,Z2781,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3913,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),(R u98 Z1841 98),Z2912⟩,⟨⟨Z347,Z3996,Z347,Z347⟩,Z1226,Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z565,Z4078,Z565,Z565⟩,Z1404,Z2294,Z3575⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1586 95) 127),Z2630,Z3763⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1053,Z1886,Z2966⟩,⟨⟨(R u1 Z423 1),(R Z4018 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,(R Z2111 u97 97),Z3324⟩,⟨⟨Z631,(R Z4110 u56 56),Z631,Z631⟩,Z1439,Z2339,Z3616⟩,⟨(R u48 Z797 48),(R Z1631 u31 31),Z2690,Z3810⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3956,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),(R u34 Z1918 34),Z3003⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,(R u82 Z1319 82),Z2170,Z3445⟩,⟨⟨Z657,Z4130,Z657,Z657⟩,(R u95 Z1485 95),(R u63 Z2402 63),Z3665⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,(R (R Z2747 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨Z318,Z3976,Z318,Z318⟩,(R Z1178 u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2224 48),Z3498⟩,⟨⟨(R Z720 u110 110),(R Z4162 u56 56),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1516,(R (R Z2538 u97 97) u114 114),Z3722⟩,⟨Z950,Z1790,Z2788,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3917,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z1855,Z2932⟩,⟨⟨Z391,Z4006,Z391,Z391⟩,Z1235,Z2088,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,Z1420,(R Z2302 u61 61),Z3585⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R (R Z2645 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨Z187,Z3939,Z187,Z187⟩,Z1069,Z1893,Z2972⟩,⟨⟨(R u65 Z437 65),(R Z4023 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,Z2117,Z3333⟩,⟨⟨Z637,Z4114,Z637,Z637⟩,Z1453,(R u48 Z2344 48),Z3620⟩,⟨Z814,(R u34 (R u1 Z1666 1) 34),(R Z2696 u114 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3961,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R Z3013 u114 114)⟩,⟨⟨(R Z510 u66 66),Z4044,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),Z2185,Z3460⟩,⟨⟨Z665,(R Z4145 u56 56),Z665,Z665⟩,Z1500,(R u48 Z2453 48),Z3686⟩,⟨(R u82 Z901 82),Z1764,(R (R Z2752 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨Z330,Z3980,Z330,Z330⟩,(R (R Z1205 u23 23) u56 56),(R u48 Z2013 48),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,(R u95 Z1373 95),(R u48 Z2230 48),Z3506⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,Z1535,(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨Z962,(R Z1795 u97 97),Z2795,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u34 Z1802 34),Z2898⟩,⟨⟨Z336,Z3985,Z336,Z336⟩,Z1215,(R u48 Z2029 48),Z3196⟩,⟨⟨Z548,Z4069,Z548,Z548⟩,Z1394,(R u48 Z2240 48),Z3547⟩,⟨Z735,Z1541,Z2604,Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),Z1872,Z2946⟩,⟨⟨(R Z405 u104 104),Z4011,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1248,Z2096,(R u63 Z3271 63)⟩,⟨⟨(R Z616 u108 108),Z4099,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1429,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3595⟩,⟨Z785,(R u95 Z1600 95),(R Z2670 u56 56),Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3944,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R Z1903 u97 97),Z2991⟩,⟨⟨(R u65 Z449 65),(R (R Z4030 u23 23) u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R u34 Z2132 34),Z3372⟩,⟨⟨Z646,Z4121,Z646,Z646⟩,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3639⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),(R (R Z2721 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z293,Z3966,Z293,Z293⟩,Z1156,Z1965,Z3085⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,Z1341,Z2211,Z3467⟩,⟨⟨Z674,Z4155,Z674,Z674⟩,Z1507,Z2488,Z3703⟩,⟨(R u82 Z910 82),Z1777,Z2773,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z974 18),Z1824,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z344,Z3993,Z344,Z344⟩,Z1223,Z2067,(R Z3201 u61 61)⟩,⟨⟨Z558,(R Z4075 u56 56),Z558,Z558⟩,Z1400,Z2281,Z3561⟩,⟨(R Z750 u31 31),Z1547,(R (R Z2620 u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1043,Z1880,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4015,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1259,Z2103,Z3319⟩,⟨⟨Z622,Z4106,Z622,Z622⟩,Z1436,(R u48 Z2331 48),Z3613⟩,⟨(R u48 Z793 48),(R Z1628 u31 31),Z2680,Z3806⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3950,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),(R u34 Z1911 34),Z2997⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,(R u18 Z1303 18),(R u98 Z2152 98),Z3424⟩,⟨⟨Z652,Z4127,Z652,Z652⟩,Z1478,(R u63 Z2398 63),Z3651⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2732,Z3848⟩⟩,⟨⟨⟨Z305,Z3971,Z305,Z305⟩,(R u95 Z1163 95),(R Z1983 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2220 u108 108) u123 123),Z3493⟩,⟨⟨Z714,Z4159,Z714,Z714⟩,Z1513,Z2513,Z3718⟩,⟨Z937,Z1781,Z2782,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3914 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R (R Z1850 u104 104) u108 108),Z2920⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,Z1227,Z2080,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z571,Z4079,Z571,Z571⟩,Z1407,(R Z2297 u61 61),Z3578⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1588 95) 127),Z2636,Z3764⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,Z1058,Z1887,Z2968⟩,⟨⟨(R u1 Z424 1),(R Z4019 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,(R Z2112 u97 97),Z3325⟩,⟨⟨Z632,Z4111,Z632,Z632⟩,Z1440,(R u48 Z2341 48),Z3617⟩,⟨Z804,(R u95 Z1637 95),Z2691,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3957 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R u34 Z1922 34),Z3004⟩,⟨⟨Z498,Z4039,Z498,Z498⟩,(R u82 Z1322 82),Z2172,Z3446⟩,⟨⟨Z659,Z4131,Z659,Z659⟩,(R u95 Z1487 95),(R u48 Z2446 48),Z3670⟩,⟨(R u18 Z891 18),Z1752,(R (R Z2748 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z3977 u56 56),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1182,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z534,Z4060,Z534,Z534⟩,(R u95 Z1368 95),Z2226,Z3500⟩,⟨⟨(R Z721 u110 110),(R Z4163 u56 56),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1525,(R (R Z2539 u97 97) u114 114),Z3724⟩,⟨Z952,Z1791,Z2789,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3919,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z1860,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z400,Z4007,Z400,Z400⟩,Z1236,Z2089,(R u63 Z3265 63)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,Z1423,Z2320,Z3589⟩,⟨Z780,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨Z194,Z3940,Z194,Z194⟩,Z1070,Z1894,Z2977⟩,⟨⟨(R u65 Z441 65),(R Z4024 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,(R u34 Z2119 34),Z3335⟩,⟨⟨Z639,Z4116,Z639,Z639⟩,Z1455,(R u48 Z2345 48),Z3632⟩,⟨Z815,(R u34 (R u1 Z1668 1) 34),(R Z2697 u114 114),Z3830⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3962,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1115 82),(R (R Z1955 u104 104) u110 110),(R Z3015 u114 114)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R u82 Z1329 82),(R Z2191 u59 59),Z3462⟩,⟨⟨Z667,Z4147,Z667,Z667⟩,Z1501,(R u48 Z2456 48),Z3689⟩,⟨(R u82 Z902 82),Z1765,Z2753,Z3864⟩⟩,⟨⟨⟨Z331,(R Z3981 u23 23),Z331,Z331⟩,Z1210,(R u48 Z2016 48),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z543,Z4064,Z543,Z543⟩,Z1375,Z2231,Z3517⟩,⟨⟨Z725,Z4167,Z725,Z725⟩,Z1536,(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨Z963,(R Z1796 u97 97),(R Z2801 u114 114),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R u34 Z1810 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z341,Z3986,Z341,Z341⟩,Z1216,(R Z2034 u56 56),(R Z3198 u61 61)⟩,⟨⟨Z551,Z4071,Z551,Z551⟩,Z1395,(R u48 Z2241 48),Z3553⟩,⟨(R Z747 u31 31),Z1542,(R (R Z2615 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,Z1874,Z2948⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,Z1251,Z2097,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z617 u108 108),Z4101,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1430,(R (R Z2327 u110 110) u125 125),Z3596⟩,⟨(R u48 Z786 48),Z1606,(R Z2673 u56 56),Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3945,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1082 18),Z1905,Z2992⟩,⟨⟨(R u65 Z450 65),(R Z4031 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),(R u34 Z2134 34),Z3385⟩,⟨⟨Z648,Z4122,Z648,Z648⟩,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3641⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3967,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u95 Z1157 95),Z1971,Z3087⟩,⟨⟨Z524,Z4050,Z524,Z524⟩,Z1343,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3488⟩,⟨⟨Z694,Z4156,Z694,Z694⟩,Z1509,Z2499,Z3704⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1778,(R Z2776 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3910,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),(R u98 Z1828 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z345,Z3994,Z345,Z345⟩,Z1224,Z2070,Z3221⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,Z1401,Z2283,Z3572⟩,⟨(R u95 Z753 95),Z1548,Z2623,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1044 u23 23),Z1881,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4016,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1260,Z2106,Z3321⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,Z1437,(R u48 Z2332 48),Z3614⟩,⟨(R u48 Z795 48),(R Z1629 u31 31),Z2681,Z3808⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3951,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2998⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,(R u18 Z1306 18),(R u98 Z2163 98),Z3427⟩,⟨⟨Z653,Z4128,Z653,Z653⟩,Z1481,(R u63 Z2399 63),Z3654⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,Z3849⟩⟩,⟨⟨⟨Z309,Z3973,Z309,Z309⟩,(R u95 Z1166 95),(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3495⟩,⟨⟨Z718,Z4160,Z718,Z718⟩,Z1514,Z2525,Z3719⟩,⟨(R Z938 u23 23),Z1782,Z2783,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3915,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),Z1852,Z2921⟩,⟨⟨Z377,Z3998,Z377,Z377⟩,Z1228,Z2083,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z588,Z4081,Z588,Z588⟩,Z1412,(R Z2299 u61 61),Z3579⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1589 95) 127),(R (R Z2641 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨Z184,(R Z3936 u56 56),Z184,Z184⟩,Z1059,Z1888,Z2969⟩,⟨⟨(R u1 Z426 1),(R Z4020 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R Z2114 u97 97),Z3327⟩,⟨⟨Z633,Z4112,Z633,Z633⟩,Z1441,(R u48 Z2342 48),Z3618⟩,⟨Z808,(R Z1658 u128 128),Z2692,Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3959,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),(R u98 Z1937 98),Z3007⟩,⟨⟨Z501,Z4040,Z501,Z501⟩,(R u82 Z1323 82),Z2174,Z3447⟩,⟨⟨Z663,Z4132,Z663,Z663⟩,Z1490,(R u48 Z2448 48),Z3682⟩,⟨(R u18 Z894 18),Z1754,(R Z2749 u119 119),Z3860⟩⟩,⟨⟨⟨Z328,Z3978,Z328,Z328⟩,Z1196,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z536,(R Z4061 u56 56),Z536,Z536⟩,Z1370,(R u48 Z2228 48),Z3503⟩,⟨⟨(R Z722 u110 110),(R Z4164 u56 56),(R Z722 u110 110),(R Z722 u110 110)⟩,Z1526,(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨Z953,Z1792,Z2793,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),Z1866,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z401 u104 104),Z4008,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1239,Z2091,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z613 u108 108),Z4093,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1424,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3591⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1597 95) 127),Z2647,Z3787⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3941,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1074,Z1898,Z2978⟩,⟨⟨(R u65 Z443 65),(R Z4026 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,(R u34 Z2122 34),Z3337⟩,⟨⟨Z640,Z4118,Z640,Z640⟩,Z1464,Z2354,Z3633⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),(R Z2699 u114 114),Z3833⟩⟩,⟨⟨⟨Z275,(R Z3963 u23 23),Z275,Z275⟩,(R u82 Z1120 82),Z1958,(R Z3016 u114 114)⟩,⟨⟨Z513,(R Z4046 u56 56),Z513,Z513⟩,(R u82 Z1331 82),(R Z2193 u59 59),Z3463⟩,⟨⟨Z668,Z4149,Z668,Z668⟩,Z1502,(R u48 Z2458 48),Z3690⟩,⟨(R u82 Z903 82),Z1766,Z2761,Z3866⟩⟩,⟨⟨⟨Z332,(R Z3982 u23 23),Z332,Z332⟩,Z1211,Z2018,Z3177⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,(R u95 Z1379 95),Z2233,Z3521⟩,⟨Z726,Z1538,Z2594,Z3739⟩,⟨Z964,Z1799,(R Z2802 u114 114),Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
