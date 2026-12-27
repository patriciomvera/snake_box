import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2521491 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102264245534736) (lf 155655) (lf 155655)) (lf 1417385) (lf 14430036103) (lf 66527500509225)) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (lf 1062952877763674252) (lf 14027432081) (lf 8389566549)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 100617327796375) (lf 1108004270019068054) (lf 3293443)) (node (lf 8043618171440365453450) (lf 35738222026797) (lf 68725987057693) (lf 3162439))) (node (node (node (lf 2617434119) (lf 95667712540696) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 13490512009) (lf 59930565173323)) (node (node (lf 10403094675) (lf 16107044899) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 5839167571) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 119861129461846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542169) (lf 123709622509769) (lf 3490077)) (node (lf 990895282651873420) (lf 139101174472891) (lf 139103053717661) (lf 3359067))) (node (node (node (lf 900812294115631238) (lf 95667980976156) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046766601) (lf 1679437) (lf 1080994217999302828)) (node (node (lf 117108525670547) (lf 11677810734) (lf 117108525670547) (lf 117108525670547)) (lf 102816619585683) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 17044376608779) (lf 138553095848026) (lf 17044376608779) (lf 17044376608779)) (lf 136902151184565) (lf 9150593986187843141784) (lf 3244331)) (node (lf 35736342749213) (lf 35738222010417) (lf 123709823844560) (lf 3211625))) (node (node (node (lf 15944059559947) (lf 95668115193886) (lf 15944059559947) (lf 15944059559947)) (lf 783720904639398026) (lf 14832738445) (lf 132507057856721)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 12685090997) (lf 16443416725) (lf 139105067049149)) (node (node (lf 120407194837147) (lf 16913309820) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 1126020867820241098) (lf 3506491)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 1892455) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 119856431841296) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 1646665) (lf 132506789404841)) (node (node (lf 13959831692) (lf 12483584058) (lf 13959831692) (lf 13959831692)) (lf 26941189316623) (lf 16175079633) (lf 136905641074869)) (node (node (lf 118209782210711) (lf 12885770304) (lf 118209782210711) (lf 118209782210711)) (lf 1107986675685277862) (lf 53332287348821) (lf 3449251)) (node (lf 51131384569877) (lf 68723570860085) (lf 139103322218715) (lf 3293515))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 15638143177) (lf 7181262891)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 62126769446953) (lf 6107586579) (lf 1693419988130136120)) (node (node (lf 101715094446217) (lf 126458199326806) (lf 101715094446217) (lf 101715094446217)) (lf 94298575369917379513745432) (lf 119311441666201) (lf 3440927)) (node (lf 18144022454295) (lf 139100906021037) (lf 9298167940976811344028) (lf 3539291))) (node (node (node (lf 1812062219) (lf 10469531676) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 6241787981) (lf 925743)) (node (node (lf 117110136316053) (lf 102266795671606) (lf 117110136316053) (lf 117110136316053)) (lf 837769598262853778) (lf 7852499029) (lf 138555311210682)) (node (node (lf 32437539397643) (lf 131956428636256) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184537) (lf 1558296054712647754) (lf 3162419)) (node (lf 53328528793625) (lf 1441187618644951072) (lf 123709823844560) (lf 3359091))) (node (node (node (lf 95118293049483) (lf 10603749406) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 13960298694) (lf 16175169744)) (node (node (lf 47832446984199) (lf 119859250413626) (lf 47832446984199) (lf 47832446984199)) (lf 16443220149) (lf 12617969311018801217558) (lf 139104127525053)) (node (node (lf 120407060603019) (lf 138553901154406) (lf 120407060603019) (lf 120407060603019)) (lf 138001394393259) (lf 9224362949183415074970) (lf 3375425)) (node (lf 352291) (lf 1745101) (lf 6913024039) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 9664544784) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 7047094345) (lf 136905372803241)) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (lf 3154468879) (lf 123709085556881) (lf 1135041811574325428)) (node (node (lf 7896026205551489900690) (lf 14362001475) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1515577) (lf 66526426882121) (lf 3244303)) (node (lf 121506572230805) (lf 35738221977629) (lf 139103053766861) (lf 3162451))) (node (node (node (lf 13356032135) (lf 15369175064) (lf 13356032135) (lf 13356032135)) (lf 8486322024707295297670) (lf 1663051) (lf 68726792478765)) (node (node (lf 14161436819) (lf 105564793733166) (lf 14161436819) (lf 14161436819)) (lf 3691421747) (lf 120410819158163) (lf 136905775456473)) (node (node (lf 828746454143238280) (lf 138552827412566) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614297269) (lf 136903762026649) (lf 3178789)) (node (lf 1288046537603203086) (lf 106115557073053) (lf 1843297) (lf 3408225))) (node (node (node (lf 5033385995) (lf 15369207836) (lf 5033385995) (lf 5033385995)) (lf 58827831877675) (lf 14027432139) (lf 1974385)) (node (node (lf 954862087519273109) (lf 119858981978166) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094107701) (lf 14832804051) (lf 1711436585663037500)) (node (node (lf 50029859659795) (lf 15436914790) (lf 50029859659795) (lf 50029859659795)) (lf 9150418326558640242840) (lf 121510733439179) (lf 3424567)) (node (lf 18143888220177) (lf 1581244) (lf 827491) (lf 3539315))) (node (node (node (lf 112711552966797) (lf 10604027934) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 1712209) (lf 203417436569682)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796951) (lf 119311441748119) (lf 1139548160517701820)) (node (node (lf 102815008776331) (lf 136355548954736) (lf 102815008776331) (lf 102815008776331)) (lf 846779546229620890) (lf 53332555817037) (lf 3522881)) (node (lf 1400995) (lf 1630279) (lf 135805189808295) (lf 3539325)))) (node (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 99135754527527676485877768) (lf 9150666052578913616040)) (node (node (lf 1812127763) (lf 15435874339) (lf 1812127763) (lf 1812127763)) (lf 1433766) (lf 132505178546321) (lf 16577781975)) (node (node (lf 1253401) (lf 868419) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 103972048106303450790821912) (lf 3375385)) (node (lf 121506572181645) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3424599))) (node (node (node (lf 92919001391241) (lf 136349643374616) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 14698520779) (lf 139104396091565)) (node (node (lf 10182981059645553156114) (lf 123156980039726) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92484965266054652776169490) (lf 117661972979858) (lf 1121531563521933528)) (node (node (lf 972878684850667656) (lf 126458467762266) (lf 972878684850667656) (lf 972878684850667656)) (lf 101717107875993) (lf 136903761928345) (lf 3309861)) (node (lf 1302678) (lf 139100905906333) (lf 1585320401323098144) (lf 3539297))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 14832771277) (lf 7584161873)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 12416622771) (lf 16443449557) (lf 139105067245805)) (node (node (lf 85232590957988797898440714) (lf 16108003440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001642) (lf 121510733373595) (lf 3277113)) (node (lf 53328528777233) (lf 680003) (lf 1876195) (lf 3408249))) (node (node (node (lf 17043571204103) (lf 131951999451166) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 62128917192721) (lf 2007157)) (node (node (lf 100615582834823) (lf 138550948364346) (lf 100615582834823) (lf 100615582834823)) (lf 1396146674501828630) (lf 135804116164759) (lf 3162371)) (node (lf 120409073868939) (lf 9224218816401005428890) (lf 68725987057749) (lf 3227973)) (node (lf 10773348927599370633250) (lf 13490512007) (lf 1108013067185733798) (lf 86871082516496))))) (node (node (node (node (node (lf 548871) (lf 105562780467216) (lf 548871) (lf 548871)) (lf 1482921) (lf 15503777927) (lf 108807456308923179341512744)) (node (node (lf 9731932296) (lf 12214255651) (lf 9731932296) (lf 9731932296)) (lf 1433647) (lf 15101206729) (lf 112434676557187076642734132)) (node (node (lf 118209782145171) (lf 12885729344) (lf 118209782145171) (lf 118209782145171)) (lf 135801968418983) (lf 1108004270018969750) (lf 3326211)) (node (lf 8043618172539877081226) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3211591))) (node (node (node (lf 4764917767) (lf 100065759117336) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 14564335817) (lf 59930564976683)) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 6107603027) (lf 66528305946681)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 136904298930391) (lf 3522845)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 139103053652125) (lf 3391835))) (node (node (node (lf 900812294652502150) (lf 100066027552796) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 5436448843) (lf 1135037413527748780)) (node (node (lf 117110136283283) (lf 131953073193006) (lf 117110136283283) (lf 117110136283283)) (lf 837769598330101922) (lf 6241820755) (lf 16980599003)) (node (node (lf 32437673631771) (lf 15369764960) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 9150593986187708924056) (lf 3309867)) (node (lf 53328528793629) (lf 1441187618913452080) (lf 15101296856) (lf 3309929))) (node (node (node (lf 86321394720907) (lf 100066161770526) (lf 86321394720907) (lf 86321394720907)) (lf 837764100167843978) (lf 15906480269) (lf 132506990739664)) (node (node (lf 30238650327047) (lf 105565599039546) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 9003002018649834406036) (lf 139104664527069)) (node (node (lf 102814874558611) (lf 15435907174) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 990912328639266970) (lf 3522875)) (node (lf 53330676293649) (lf 1679561) (lf 7047274595) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 5436416071) (lf 136904835915977)) (node (node (lf 13959831688) (lf 12885426211) (lf 13959831688) (lf 13959831688)) (lf 3288719399) (lf 15101206673) (lf 139104664330421)) (node (node (lf 118209782145159) (lf 131954281152576) (lf 118209782145159) (lf 118209782145159)) (lf 1107986675685277846) (lf 53332287348809) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 123709890977949) (lf 3342667))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 14564270217) (lf 1941613)) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 102157552558725185994768402) (lf 1693419987324829752)) (node (node (lf 119307280490633) (lf 14362165334) (lf 119307280490633) (lf 119307280490633)) (lf 94300641436780481642561560) (lf 136903762043033) (lf 3490079)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 9298167940976811278492) (lf 3244381))) (node (node (node (lf 2885804043) (lf 117658213859356) (lf 2885804043) (lf 2885804043)) (lf 15637881001) (lf 7315529805) (lf 876647)) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 6241820693) (lf 2072701)) (node (node (lf 50029725442059) (lf 136354475212896) (lf 50029725442059) (lf 50029725442059)) (lf 136901614182553) (lf 1558296054712647706) (lf 3277107)) (node (lf 35736342749201) (lf 12953551032) (lf 1859683) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 1704138) (lf 16175136976)) (node (node (lf 84022336846697872777953286) (lf 123157785346106) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16443154581) (lf 1540279456911474710) (lf 1139548161054703836)) (node (node (lf 120409073885339) (lf 16107044970) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 1126020317460381850) (lf 3408193)) (node (lf 417827) (lf 1876173) (lf 135805324288199) (lf 3416479)))) (node (node (node (node (lf 89070240874630) (lf 131951059927056) (lf 89070240874630) (lf 89070240874630)) (lf 56628540153895) (lf 5436416009) (lf 132506789159081)) (node (node (lf 1812111379) (lf 14630469667) (lf 1812111379) (lf 1812111379)) (lf 3154436111) (lf 132505178579089) (lf 16712130791)) (node (node (lf 7896026202252887867526) (lf 14630469699) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953558581) (lf 66526426882073) (lf 3178773)) (node (lf 103914386186381) (lf 68723839311925) (lf 121510733389981) (lf 3342675))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 3288670247) (lf 58829979623499) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 120410953375891) (lf 136905775456441)) (node (node (lf 972861642219094152) (lf 123159932829786) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115288719529) (lf 136904298930377) (lf 3195173)) (node (lf 10671571094) (lf 139101174472877) (lf 53332555800657) (lf 3440993))) (node (node (node (lf 5033517067) (lf 126454307012636) (lf 5033517067) (lf 5033517067)) (lf 58827831894059) (lf 14832738507) (lf 7584194665)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 3825639445) (lf 16443416787) (lf 1711436585662906428)) (node (node (lf 32437673615371) (lf 868453) (lf 32437673615371) (lf 32437673615371)) (lf 9150449853405299277976) (lf 138003542139091) (lf 3506487)) (node (lf 35736342732825) (lf 1581240) (lf 860261) (lf 3342709))) (node (node (node (lf 918828891648401546) (lf 15369224222) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 53331750395921) (lf 203417436569650)) (node (node (lf 87421443301511) (lf 12483117114) (lf 87421443301511) (lf 87421443301511)) (lf 31339772698647) (lf 135804250415303) (lf 1139544861982818492)) (node (node (lf 120407194820747) (lf 138554572243056) (lf 120407194820747) (lf 120407194820747)) (lf 1126003273486450858) (lf 68725987057755) (lf 3547567)) (node (lf 1466531) (lf 12027736542807803314182) (lf 1108013067185963206) (lf 3383707)))) (node (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 14027399367) (lf 7315742819)) (node (node (lf 3422773267) (lf 15436374118) (lf 3422773267) (lf 3422773267)) (lf 11745444006) (lf 132506252353681) (lf 16577781943)) (node (node (lf 48932092846101) (lf 16107044931) (lf 48932092846101) (lf 48932092846101)) (lf 66524816023607) (lf 123709622509781) (lf 3490073)) (node (lf 846763051944411276) (lf 106115557187765) (lf 139103322218701) (lf 3490135))) (node (node (node (lf 110511187435657) (lf 138548666662936) (lf 110511187435657) (lf 110511187435657)) (lf 3288670217) (lf 13758980235) (lf 132507057627309)) (node (node (lf 86321931657363) (lf 11677769774) (lf 86321931657363) (lf 86321931657363)) (lf 102816619602099) (lf 119860996235410) (lf 1121531563521933496)) (node (node (lf 972878684850651272) (lf 14630600794) (lf 972878684850651272) (lf 972878684850651272)) (lf 136901614297257) (lf 9150593986187843240136) (lf 3326245)) (node (lf 10671571094) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3162467))) (node (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 15906513101) (lf 7584161841)) (node (node (lf 47832447000599) (lf 12214681654) (lf 47832447000599) (lf 47832447000599)) (lf 12685058227) (lf 14564368533) (lf 139105067245789)) (node (node (lf 87421711769747) (lf 16643981413) (lf 87421711769747) (lf 87421711769747)) (lf 1414163272303001626) (lf 138003407855819) (lf 3359035)) (node (lf 53330676293661) (lf 811075) (lf 1908965) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 136350046027806) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 12396716465226405969936) (lf 8389599349)) (node (node (lf 118207768879239) (lf 12885450816) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501730326) (lf 135804116066455) (lf 3187075)) (node (lf 8043492070650799079562) (lf 1126002723126591642) (lf 53332555767837) (lf 3260741)) (node (lf 1384611) (lf 127008023060679) (lf 1108012517094375590) (lf 10939924496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664225296) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 127008023044231) (lf 136905372803303)) (node (node (lf 114358941221000) (lf 12215148598) (lf 114358941221000) (lf 114358941221000)) (lf 26941189349415) (lf 16174948553) (lf 139104933028053)) (node (node (lf 100615985488007) (lf 15369502784) (lf 100615985488007) (lf 100615985488007)) (lf 135801968320663) (lf 1108003719927611542) (lf 3350935)) (node (lf 1286173) (lf 68723839311931) (lf 123709890978005) (lf 3342663))) (node (node (node (lf 4765048839) (lf 102264782405656) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 15638077641) (lf 7181459531)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 6107619411) (lf 1693419988130267224)) (node (node (lf 101715094462601) (lf 14362124374) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023593) (lf 123709622509721) (lf 3359007)) (node (lf 990895282651824268) (lf 139100906021045) (lf 9298167940976811344076) (lf 3440987))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 6241755211) (lf 925803)) (node (node (lf 99516339658901) (lf 136351119769646) (lf 99516339658901) (lf 99516339658901)) (lf 819754100241744018) (lf 7852433491) (lf 16980598971)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 106115288604825) (lf 1794139) (lf 3326251)) (node (lf 18144022437905) (lf 1441187618913452064) (lf 15101296848) (lf 3309933))) (node (node (node (lf 95117487743115) (lf 102265185058846) (lf 95117487743115) (lf 95117487743115)) (lf 1417261) (lf 14027415751) (lf 16175169768)) (node (node (lf 47830836371463) (lf 12482797626) (lf 47830836371463) (lf 47830836371463)) (lf 16443187381) (lf 1761367) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 138001394393267) (lf 1126020867820241050) (lf 3277117)) (node (lf 87045020344130017658339344) (lf 1745097) (lf 7047274535) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 15369109520) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 7047028807) (lf 136904835915945)) (node (node (lf 114358941221000) (lf 12886237248) (lf 114358941221000) (lf 114358941221000)) (lf 3288719375) (lf 16174948497) (lf 1135043461982748852)) (node (node (lf 6715326495144419672198) (lf 136352327729216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107986675685179542) (lf 66526963769431) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 139103053766869) (lf 3211601))) (node (node (node (lf 11208417415) (lf 119856968712216) (lf 11208417415) (lf 11208417415)) (lf 8486285992611741450374) (lf 15638012041) (lf 68727060930667)) (node (node (lf 12013756563) (lf 100067235512366) (lf 12013756563) (lf 12013756563)) (lf 91882494582086001678942224) (lf 120410953392339) (lf 136905775554777)) (node (node (lf 119309428007061) (lf 131955757547606) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 136904298930389) (lf 3522847)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 9298154428528259072156) (lf 3318163))) (node (node (node (lf 5033287691) (lf 119857237147676) (lf 5033287691) (lf 5033287691)) (lf 15637749897) (lf 5436448781) (lf 876591)) (node (node (lf 954862087250813074) (lf 12214362166) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074931) (lf 7852433429) (lf 68727329235005)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 1558296054712582170) (lf 3359031)) (node (lf 53328528793617) (lf 12953551032) (lf 106993846205060452603936802) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 119857371365406) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 1704134) (lf 132506990739664)) (node (node (lf 87421443301523) (lf 12483076154) (lf 87421443301523) (lf 87421443301523)) (lf 9002857885867424759956) (lf 1540279456911376406) (lf 1139548161054703804)) (node (node (lf 102815008776339) (lf 16643981418) (lf 102815008776339) (lf 102815008776339)) (lf 138001260109995) (lf 1810525) (lf 3440961)) (node (lf 811043) (lf 1876181) (lf 135805324288167) (lf 3441021)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 7047159881) (lf 8855486620552901755048)) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (lf 11745444006) (lf 132506252353737) (lf 16712130775)) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136309) (lf 66526963769417) (lf 3277077)) (node (lf 121506572230797) (lf 68723839311917) (lf 139103053766813) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 10201415704) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 58829979607051) (lf 110016382146554406048989228)) (node (node (lf 1220629) (lf 117659421818926) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 119861130461395) (lf 136905641238745)) (node (node (lf 972878684850667668) (lf 14630559834) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115288719513) (lf 123709622395033) (lf 3227941)) (node (lf 10671571094) (lf 139101174472861) (lf 53332555800609) (lf 3490145))) (node (node (node (lf 10403029131) (lf 10469851164) (lf 10403029131) (lf 10403029131)) (lf 58827831861259) (lf 15906480331) (lf 7584194641)) (node (node (lf 17044108140563) (lf 12214640694) (lf 17044108140563) (lf 17044108140563)) (lf 7852204085) (lf 14295916693) (lf 1711436585126035516)) (node (node (lf 50029859659787) (lf 1876074) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 121510733439131) (lf 3522871)) (node (lf 53328528777241) (lf 581699) (lf 893029) (lf 3252619))) (node (node (node (lf 918828892453707914) (lf 126454441230366) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992683) (lf 62128917192777) (lf 203417436438578)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 11437233557518980268054) (lf 119311441649815) (lf 2056439)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 1126003273486450842) (lf 53332555816989) (lf 3178821)) (node (lf 1859747) (lf 14430052551) (lf 1108013067185963174) (lf 83572547584016)))) (node (node (node (node (lf 2617368583) (lf 10200834072) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 14564270279) (lf 7315742795)) (node (node (lf 5570256915) (lf 868387) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 8855446076609772716176) (lf 16577650871)) (node (node (lf 48932092911641) (lf 16643981379) (lf 48932092911641) (lf 48932092911641)) (lf 66524279136297) (lf 136903762043093) (lf 3522841)) (node (lf 990878240020267148) (lf 106115557187757) (lf 123709890863261) (lf 3539287))) (node (node (node (lf 110512261177481) (lf 86871887822876) (lf 110512261177481) (lf 110512261177481)) (lf 7046832169) (lf 14698504331) (lf 1135039063399366860)) (node (node (lf 117108257235091) (lf 15369355310) (lf 117108257235091) (lf 117108257235091)) (lf 100617462112403) (lf 119861130453138) (lf 1121531563521802424)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 8265118743802991411352) (lf 3162407)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 1585320401054597152) (lf 3260771))) (node (node (node (lf 13624369291) (lf 10603487262) (lf 13624369291) (lf 13624369291)) (lf 102816082649227) (lf 14027432077) (lf 7583965233)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 12148170901) (lf 16443482325) (lf 139105067180253)) (node (node (lf 87421711769739) (lf 16644874360) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272302936090) (lf 120410684874907) (lf 3391803)) (node (lf 35736342700049) (lf 598083) (lf 1941733) (lf 3449251))) (node (node (node (lf 25840603750411) (lf 138549069316126) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 15101206733) (lf 8121131093)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 1108004270019068102) (lf 3227907)) (node (lf 8043618172539944263826) (lf 1548349) (lf 68725987057741) (lf 3293509)) (node (lf 1417379) (lf 118210990497927) (lf 1908841) (lf 95667175669776))))) (node (node (node (node (node (lf 1138823) (lf 117657408552976) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 1035945575462789254) (lf 132506789404873)) (node (node (lf 114358941221000) (lf 12482723875) (lf 114358941221000) (lf 114358941221000)) (lf 3288719403) (lf 14027399313) (lf 139104933028021)) (node (node (lf 118208171532423) (lf 126456722931776) (lf 118208171532423) (lf 118208171532423)) (lf 828762948696850582) (lf 1777753) (lf 3416479)) (node (lf 51129237069845) (lf 33539064504349) (lf 123709890977997) (lf 3424585))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 14027399305) (lf 7181459499)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 5839151123) (lf 1693419988130267192)) (node (node (lf 119307280507017) (lf 15369683030) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023577) (lf 136903762043081) (lf 3408159)) (node (lf 1302559) (lf 103916399599773) (lf 8265136760400524181660) (lf 3490139))) (node (node (node (lf 1006739467) (lf 105563585773596) (lf 1006739467) (lf 1006739467)) (lf 15637749927) (lf 7315497035) (lf 925799)) (node (node (lf 117108525703317) (lf 138550143057966) (lf 117108525703317) (lf 117108525703317)) (lf 837768498751226002) (lf 5973385237) (lf 16846119099)) (node (node (lf 50029725442067) (lf 15033253984) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184553) (lf 51133398212635) (lf 3211569)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 15101264080) (lf 3285391))) (node (node (node (lf 112709673787531) (lf 105563719991326) (lf 112709673787531) (lf 112709673787531)) (lf 3288703019) (lf 13960298694) (lf 132506990739664)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 12685058197) (lf 1540279456911474758) (lf 139104664395965)) (node (node (lf 102814874558603) (lf 136354877866086) (lf 102814874558603) (lf 102814874558603)) (lf 103916399583387) (lf 1126020867820175514) (lf 3350935)) (node (lf 319523) (lf 1876169) (lf 6913024071) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 126453501706256) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 5973352521) (lf 136905372803273)) (node (node (lf 1204243) (lf 14362001443) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 132506252353741) (lf 1117027413064843444)) (node (node (lf 7895918115861830975622) (lf 138551351017536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107986125593821334) (lf 53332287348761) (lf 3383707)) (node (lf 86322065875085) (lf 68723570860061) (lf 121510733455517) (lf 3244369))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 8486322021408760414342) (lf 8560262142083443769480) (lf 68726792478797)) (node (node (lf 14161240211) (lf 102266258800686) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 118211795902611) (lf 136905775554745)) (node (node (lf 119309428007049) (lf 136353804124246) (lf 119309428007049) (lf 119309428007049)) (lf 101717107974297) (lf 123709622493337) (lf 3244321)) (node (lf 1288047087694561294) (lf 139101174472885) (lf 9298167940976408625308) (lf 3375457))) (node (node (node (lf 2885902347) (lf 123155772080156) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 7315628109) (lf 843823)) (node (node (lf 954862087519248530) (lf 117659958689846) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 14564368595) (lf 1711436585663037532)) (node (node (lf 32437673615379) (lf 15435874405) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405433594024) (lf 1558295504352788506) (lf 3408183)) (node (lf 53330676293663) (lf 12953551032) (lf 15302680738) (lf 3506547))) (node (node (node (lf 112711552868493) (lf 123155906297886) (lf 112711552868493) (lf 112711552868493)) (lf 3288702989) (lf 1654982) (lf 7852417075)) (node (node (lf 100615582834835) (lf 15369453626) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 1540278906820018198) (lf 1139548161054572732)) (node (node (lf 120407194820755) (lf 16912449642) (lf 120407194820755) (lf 120407194820755)) (lf 138001260044443) (lf 53332555817045) (lf 3506497)) (node (lf 1368227) (lf 125358554317000) (lf 128108608413863) (lf 3506557)))) (node (node (node (node (lf 1006706695) (lf 138548129792016) (lf 1006706695) (lf 1006706695)) (lf 56628540137479) (lf 7047028745) (lf 9150634525732254580904)) (node (node (lf 5570207763) (lf 15033720928) (lf 5570207763) (lf 5570207763)) (lf 1433770) (lf 123709085524113) (lf 16712130743)) (node (node (lf 7896026205551422750854) (lf 15435874371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 66526963769369) (lf 3277079)) (node (lf 103914386137229) (lf 68723839311901) (lf 139103322218709) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (lf 7046766631) (lf 12175328511995280900106) (lf 139104396091597)) (node (node (lf 10182981059645284720658) (lf 119858445107246) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3691405331) (lf 981902380739747986) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 15369715802) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 136904298930329) (lf 3260709)) (node (lf 1302682) (lf 139100905971869) (lf 1585320401323098192) (lf 3514795))) (node (node (node (lf 11476770955) (lf 131951865233436) (lf 11476770955) (lf 11476770955)) (lf 90068884478223274941366282) (lf 13758980237) (lf 7584194609)) (node (node (lf 30238650343447) (lf 15369420854) (lf 30238650343447) (lf 30238650343447)) (lf 4094074901) (lf 14832836821) (lf 14020088509751603462204)) (node (node (lf 50031738740763) (lf 16107044965) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487979) (lf 138003542139083) (lf 3211577)) (node (lf 35736342732817) (lf 614467) (lf 958565) (lf 3375481))) (node (node (node (lf 17043571204107) (lf 10604068894) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 53331750363153) (lf 203416228479026)) (node (node (lf 118208171548823) (lf 136351925076026) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501828646) (lf 118211661586583) (lf 2048246)) (node (lf 120409073868947) (lf 1126003273486385306) (lf 68725718605853) (lf 3195205)) (node (lf 368681) (lf 15503794375) (lf 1044962122311188646) (lf 85771570872336)))) (node (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 15638012103) (lf 7315742763)) (node (node (lf 10134659219) (lf 1335402) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 1728595) (lf 1117028512710705334)) (node (node (lf 84628054252200188107210772) (lf 16912449603) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136281) (lf 119311441764505) (lf 3244315)) (node (lf 990895282651873428) (lf 106115557187741) (lf 139103322218653) (lf 3293529))) (node (node (node (lf 110512261243017) (lf 10940022812) (lf 110512261243017) (lf 110512261243017)) (lf 7046897705) (lf 119860459298954) (lf 1135039063399366828)) (node (node (lf 99516339626131) (lf 126455514972206) (lf 99516339626131) (lf 99516339626131)) (lf 102816485367955) (lf 1744981) (lf 1121531562716496056)) (node (node (lf 17044376608787) (lf 136354072559706) (lf 17044376608787) (lf 17044376608787)) (lf 106115288703129) (lf 9150562459341049888920) (lf 3309863)) (node (lf 18144022470673) (lf 1581121) (lf 123709890961617) (lf 3178857))) (node (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (lf 837765199746654370) (lf 15906611405) (lf 62129722695729)) (node (node (lf 47830836371475) (lf 136351656640566) (lf 47830836371475) (lf 47830836371475)) (lf 16443154611) (lf 14832803989) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 16912449637) (lf 102815008792731) (lf 102815008792731)) (lf 1414162721943142426) (lf 138003407790235) (lf 3440955)) (node (lf 53328528744465) (lf 630857) (lf 2007269) (lf 3506553))) (node (node (node (lf 9961448974183116652550) (lf 11677319203) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15906218125) (lf 16174948557) (lf 8121131061)) (node (node (lf 100615985488019) (lf 119859653066816) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 972895731106496662) (lf 3260675)) (node (lf 8043618172539944263818) (lf 35738222026805) (lf 53332555702301) (lf 3342661)) (node (lf 1482915) (lf 15503909063) (lf 66527500754985) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa4bbc42307dd 0x22fa4bcc46f0836 0x230a4bdc9650c92 0x25ee4bd86470c9e) (w 0x1da4392c7f30e49 0x20ca4bfc1ab12fb 0x25f41e349818a2e 0x26160ab81aa9307)) (q (w 0x1dc24c3c48108d5 0x26044a247718e1a 0x1c2c3b7498192ce 0x1f6a4c4c72b0792) (w 0x26363b6898b8fba 0xfba4c7c15711d5 0x1f743d949918a52 0x16f44cac7db1327))) (q (q (w 0x16f24ccc6a9132f 0x1c943d7499b839e 0x267e3f987d6933b 0x1d6a4d0c7f30f5d) (w 0x268e3d7875b8fe6 0x267c3a649a586ba 0x269e188830a933f 0x25da4d4c2470c31)) (q (w 0x26b623689ab88a2 0x26be240848707dd 0x2612396c70d0e59 0x26ce0e789b181ce) (w 0x11b24dac38310ad 0x3cc0dc49b787e2 0x191432589649373 0x26f60ab81ac9377)))) (q (q (q (w 0x26b423749bf839e 0x73c0e5880a935b 0x201c1ff880e9383 0x24841ff89389387) (w 0x1d263f18748938b 0xbda4e3c1090375 0x17bc30b49c98636 0x116c33249cb883e)) (q (w 0x108c28149cd8cd6 0x11fc1f749cf8836 0x35c0d749d18836 0x9e437649d38392) (w 0x1d6c3b449d584ea 0xf144ecc35913af 0x243a4edc1cf070a 0x277647f89010b12))) (q (q (w 0x17144efc4cf1355 0x27862b385650b86 0x6ba4f1c69d0ded 0x8324f2c3c712fa) (w 0x14d42e349e7867e 0x1fa43f587b093d3 0x27b624485c693d7 0x27be1d586c506e9)) (q (w 0x6e24f8c6990ded 0x224400949f381ee 0x1ed63db87b493eb 0x27e62dd89f78ede) (w 0x25741a485370d81 0x171a4fdc5db0bbe 0x1c243a849fd892a 0x16ea4ffc2fb0ea3))))) (q (q (q (q (w 0x1fac3b54a01933a 0x5a40094a038fd2 0x1fcc3d04a0582ca 0x1d82503c7af0f43) (w 0x1fac3ae4a098e16 0x1e9a505c7270ebb 0x28144744a099412 0x22540094a059112)) (q (w 0x5ac0b18167112b 0x1e843f34a05940a 0x27e64fc83c6941b 0x4a507c8ab0025) (w 0x225c009488d911a 0x222644480129423 0x1cda509c15b02ba 0x2dc0fc87150f8e))) (q (q (w 0xf84382877e816f 0x120c1f74a158e76 0x171c2cd8597142f 0xffc2334a198b86) (w 0x285e2c38a169437 0xfbc2cd847d0b89 0x287650c85350a5e 0x287e2cd859707dd)) (q (w 0x279a510c3b307a1 0x10e42b349e7868a 0x2642511c6c30b22 0x27dc1e349918a3e) (w 0x5fc006817c944b 0x5fe23e83ee82fb 0x1aa2513c7f30e99 0x289c3b44a29931a)))) (q (q (q (w 0xc2a516c2fb1457 0x1c2c3a94a2f8d3a 0x17742ef86ea9463 0x28d63ee87989467) (w 0x28e62768a378e52 0x1f5c3cac7f30f29 0x28f63a887289477 0x4a51fc0a7022d)) (q (w 0xc6c4974885910a 0xc3a520c8fd119e 0x16441f74a43844a 0x291e15a82fc948b) (w 0x234c467850d11bd 0x292e3ca87ae9493 0x1caa526c7eb0fd1 0x14ac35e470b8e16))) (q (q (w 0x240418d894a8e57 0x1f943994a4f91a6 0x6da528c1f90eae 0x28744704a5382e2) (w 0x22ac4f34a5591ae 0x295e1ce83a112c2 0x224649388910419 0xdca52cc77507c1)) (q (w 0x1bb252dc1f103e6 0x279c52ec5dd0bbe 0x8324f3c6c514b6 0x279c455c9611156) (w 0x180a52dc33f068a 0x1cea52fc6490c9e 0xa6a382c1f90e0a 0x1f2c33a473b84ba)))))) (q (q (q (q (q (w 0x1bda530c7970e0e 0x2ac2b24a638d8a 0x299e07681b494cb 0xe841ba4a6982da) (w 0x29b6259850094d7 0x29be0f781f3061d 0xd6c538c75d0e9d 0xad41ad4a7385fa)) (q (w 0x29de36186f694eb 0x287a53cc16f0369 0x1fac3d14a7b892a 0x11b253fc79714fb) (w 0x12942a54a8187ea 0x24b430289289507 0x2a1e31b8668950b 0x2a2610f86090bf1))) (q (q (w 0x250c4a68a210419 0x114c2e24897912e 0xf4a545c47d08d6 0x114c1f74a8d866a) (w 0x6ba547c5c508ce 0x11f45474a919472 0x2a5621e85609527 0x2a5e43c864510ed)) (q (w 0x17c54cc2250535 0x2a6e236846b080e 0x2a761c2838310b5 0x2a7e478838310a5) (w 0x22bc550c64d11e5 0x21541cb896e9547 0x2a9e4c481ae954b 0x4a440c8810025)))) (q (q (q (w 0x33a537c69d14de 0x97414b4aa985ba 0x2ab64e8866a9557 0x2abe2d183b90345) (w 0x147c558c4af0a01 0x8b60f7822c9567 0x19a433284250c2d 0x192c323896a956b)) (q (w 0xe6c15d8372956f 0x176c2ef86ba9573 0x3bc160830a9577 0x108c214866a957b) (w 0x25ac32688c2957f 0x192432288c09187 0x2312461c8c31583 0x251a561c8b50a1a))) (q (q (w 0x2b1e45c8ac58c9a 0x213c4a685771265 0xf941f4849c9593 0x2b3633d86a89597) (w 0x11b2384c7090fb6 0x81c1a847db8806 0x1f5c5664acf8402 0x2b4615083c8959b)) (q (w 0x1d7c3e6c7dd0f99 0x2b56228843e95a7 0x190a3e4c7f30f91 0x92c335866508b6) (w 0x81c1a747f3840a 0x19ec3694ad78402 0x1c1e38387e915b3 0xf123f4c3c50ed6))))) (q (q (q (q (w 0x2b763698adb9406 0x1f2c56fc7eb0e9d 0x10be125842e95c3 0x1aaa571c2e10779) (w 0x11c42364ae58fae 0x2ba62ee864295cf 0x2bae16c82e106e9 0x29343ec4aed8dea)) (q (w 0x2bc612c829695df 0xf14579c9d706b5 0x1be257bc2b515eb 0x143988af98fc6) (w 0x17f43534afb83f2 0x2bfe33e86a895fb 0x21ea580c5170d51 0x1fac3e54b038cf6))) (q (q (w 0x2c1621580408f97 0x2c1e4b38699125d 0x2c1c34986951251 0x25b418d8908960f) (w 0x2c0e581887c9613 0x1be637d86f90009 0x6da37dc41b080d 0x1d3417c4b0b82c2)) (q (w 0xbc2364b0d8e1e 0x5bc53281ba961f 0x19ec33a4a658dea 0x2c4e15a83589623) (w 0xbec58ac99f0d55 0x11bc37d846a962f 0x2c6615a82f88df7 0x1da4387c70f0e9a)))) (q (q (q (w 0x2c761c283c51637 0x20e258fc37d0789 0xd72590c3190636 0x94c4624b2393ae) (w 0xc6c458425391ee 0x12141f74b25915a 0x1c363868762964f 0xf223b1c31f1601)) (q (w 0x26543554b018636 0x83c127829a9653 0x19e41be86ee9657 0x29c653882f6965b) (w 0x252a597c31b10cd 0x2912598c8d30d2e 0x2cce2b08a458b1a 0xbe259ac4d90d1d))) (q (q (w 0x19e43774b379456 0x159259dc56d1673 0x9e414b4b3d82ee 0x2d0613a8296967f) (w 0x11b25a1c4d30971 0x181c3314b45890a 0x2d263158662968f 0x1e425a5c4dd0de1)) (q (w 0x161450b47918fc6 0x2d362e185c7142f 0x1aaa5a7c4890b81 0x1bba5a8c66b0bfa) (w 0xc7c4864b538742 0xfd428d83ee96ab 0x140a5abc5050a02 0x11ba5acc52107ea))))))) (q (q (q (q (q (q (w 0x161c1f74b5b87fe 0x2d7e1c7884696bb 0x14125b0c05b036d 0xfba5b1c02d0062) (w 0x273c2808b6589ae 0xfd42334b6788b2 0x277e4ef850296d3 0x2dae28d852107dd)) (q (w 0xfba5b6c4010a09 0x10741f74b6f8a66 0x2b7e56f87a296e3 0x1ae435f82e50d21) (w 0x2dd62c28b5c96e7 0x1aa25bbc6c70ded 0x2dee33d8b798a26 0x18525bec4d10975))) (q (q (w 0x185635c86bd0496 0x119a0bfc48302fd 0x90c1164b7f8912 0x207e40f80129703) (w 0x2e0e1e982e107a1 0xf840028af90ee9 0x140426885c28eeb 0x7ee0fd801295f3)) (q (w 0x2dca24ac49507dd 0x170a5c2c6b90bbe 0x14fc5c3c5c708b2 0x6e25c4c3e307d2) (w 0x2e360db8b8b814e 0x170a50aca1503f1 0x1baa5c7c5c50846 0x133c25c4b9189b2)))) (q (q (q (w 0x81401e83ee9727 0x289651285b8807b 0x16a62d483e90b55 0x1af22d5c4790b79) (w 0x16e25cac6b90496 0x2e660d58b97933a 0x2e6e2b584530ac9 0xc2a5cec0d90355)) (q (w 0x1fac3934b9f857a 0xd6c50581ac8fd7 0x17125d0c3850396 0x2b7c17c4ba38922) (w 0x2b7e25282b50a96 0x2e96212841b0bf1 0x6ba5d3c27d0dd5 0xf125d4c2f9147a))) (q (q (w 0x28a41e24bab872e 0x190e22f86429453 0xae01584210085 0x16f25d6c6050cd5) (w 0x2ec62768baf9496 0x26143d1c7eb0f45 0x1aea3f5c1570a9a 0x14bc1f74bb38d26)) (q (w 0x17f43354bb58a6a 0x2ee61938b50976f 0x12525b7c52d16dd 0x96c1064495891e) (w 0x2eee113821f0026 0x6b44cec99d0b79 0x2efe0a181aa977b 0x2e7406c850f1471))))) (q (q (q (q (w 0x1fd40df88189783 0x2f161ff85049787 0x16e25e3c05d08d5 0x1e2a5e4c54b140e) (w 0x1421b87030ece 0x28c6518879a9797 0x28f417c4bcd85f2 0x16e25e8c1ab179f)) (q (w 0x6ba3ccc7991326 0x6aa4c9c4eb146e 0x28e40d5499d933a 0x18242fa4a3981ce) (w 0xed41e74bd38442 0x2f5e1cf83ce97ab 0x20823bfc77f07c1 0x4940414bd981fa))) (q (q (w 0x1d364d0874c97b7 0x1ae24d0ca030da9 0x7845d84a038cc2 0x1edc3cd4bdd81b6) (w 0x1d563b987548f37 0x2f7e27e802f0a01 0x2f861f8847108cd 0xf4a5f1c3851161)) (q (w 0x92c1e94be58622 0xbf25f4c66b17cf 0x148c2e04beb8eaa 0x2fbe50385ba97db) (w 0x22c25f8c0e70355 0x28d42754bf387a2 0x17d412186be97eb 0x8842fa4bf78c1a)))) (q (q (q (w 0xf825fdc60d17f3 0x100c2fd47798ef2 0x17cc4d485fa97fb 0x2ffe30286b89353) (w 0x16da600c1570a99 0xf82601c4ed1496 0x2654352477d8efa 0x301e59283c4980b)) (q (w 0x15aa3d3c7b70f4d 0x39c17c4c0982f2 0x301e60388b09817 0x2f62606c0c709c5) (w 0x2f664588b25064e 0x231a607c98d0789 0x39c4564c118dd6 0x30561be83cc9827))) (q (q (w 0x305e2e284d70b8d 0x16f260cc39f06e9 0xffc27e4c1b88e2 0x307e3028662983b) (w 0xb1a554c0a31551 0x7bc11542c783e6 0x8c60f782308457 0x1a42347c5df0d1d)) (q (w 0x7d42e746918bbe 0xb160f982c48b9f 0x98a12fc1f104bd 0x7c4130426383e2) (w 0x8be0f7822e84c3 0x272a164c1f30591 0x177c34649cb8bb6 0xb0e0f982c28d1b)))))) (q (q (q (q (q (w 0x1862320c5dd0c81 0x177431e46198bb6 0x18fe2ee863e8c7b 0x2cd230bc5db0c2d) (w 0x1a4c5ff4b358bbe 0x2f1634c8bc497ff 0x180a12bc1e904ad 0xf5c21b46038ba6)) (q (w 0x1a0e2eb8682886f 0x18d20f5c1eb0571 0xf6425542b98baa 0x8660f382188957) (w 0x17321f9c3d507e5 0x174c52f41ed83da 0x18d60788ab28b9b 0x2fea52fc071155d))) (q (q (w 0x295c52d4aaf8d2e 0x296e3498bf694af 0x2f2a559c1f11775 0xf8c5494bbb87ae) (w 0x2f2e2878bdc9527 0x12380c7010009 0x1bf400247038e06 0x1637f80048dfb)) (q (w 0x7e237fc73103f1 0x1cd40fc47318e66 0x1cd639b81f88e67 0xf820fcc73903f1) (w 0x1dec1f047378eee 0x1f743c3841887c3 0x1c6e3db871a8833 0x1c72390c7b70e41)))) (q (q (q (w 0x1dcc391471d8ee6 0x1ce63f187ba8e47 0x1cf23b9c7e30f01 0x1f94398473d8fc6) (w 0x1cde3f287368e63 0x1cca37ec7d50df9 0x1f543bc47338faa 0x1de63e387bc8eef)) (q (w 0x1cd2002c7c70009 0x1f1c1f047358f8e 0x1dee3d6878887c3 0x1c023c0c7ad0f3d) (w 0x1eb43be47018f5a 0x1d163b387448efb 0x4a381c7670e05 0x7fc00941ef83de))) (q (q (w 0x7d60fa801283ff 0x4a0f8c1f10025 0x7f400941f383e6 0x1d9e42f801283fb) (w 0x4a3c3c89b0025 0x20fc00947899146 0x1eb645380128f3f 0x4a3dbc89f0025)) (q (w 0x2c10640138ff6 0x3e007820c8017 0x7b2008c0110419 0x173a0f6c5d107b6) (w 0x91c4e5420d8bb2 0x1eee1d089e68b9f 0x2f023dec0071535 0xfac54947c78392))))) (q (q (q (q (w 0x1f761f884668fab 0x19aa3f1c75d06b5 0x1f9657482010c2e 0x1fee007800b03e5) (w 0x19a241fc3830789 0x16c130485f88be 0x227e5c0830e9137 0xdec1ba827504c1)) (q (w 0x153431186d69147 0x1d7453e8a4d06ba 0x1b5e3d181ac8c47 0x229e3548a3b09d5) (w 0x1c9a4e5c43908d5 0x5145f847e38fc6 0x2a4e13e864093cf 0xe543824a9b8dde))) (q (q (w 0x41407f81f4872b 0x2f061d883d09703 0x2e8a5eec5131771 0x26343554bf78b3a) (w 0x2c440498d8792 0x6025fdc00f0022 0xabc4d34c218012 0x1ca42898bf4934f)) (q (w 0x308e1888c1497eb 0x30964308b9d1041 0x13aa613ca0d0a95 0x364614c54b14fe) (w 0x152a615c4a50a26 0x229a616c7cf0f4e 0x1a4c37b48a781b6 0x30c632588c0985f)))) (q (q (q (w 0x22f41a0834717f5 0x30d63d1854a9867 0xe3c0a68c270da5 0x30c661888be984f) (w 0x152433886210d9d 0x135c4f64621949a 0x30de46188bd07de 0x10fc003840708d9)) (q (w 0xf3a61dc46b1873 0x134c3774a5794ae 0x30fe15a8bd0987b 0x1bba620c1ab10c1) (w 0x3645fa4c438756 0x311606d84ea97eb 0x1aa2453c31f114d 0x1dc43eb83c5165a))) (q (q (w 0x1bda596c79d0f2a 0x1f043014c478d36 0x179c3384c498e62 0x29c02e88809897) (w 0x14045ef85610aca 0x19bc3544c4d895a 0x10409b4c4f85f2 0x314e0e28b9c98a3)) (q (w 0x230c62ac4890b89 0x15dc6134c37986e 0x5cc0b78880984f 0x31661ce83d098af) (w 0x1a1454dca9b0dd5 0x317634286ea98b7 0x317e0a285770a95 0x304633c867b1821)))))))) (q (q (q (q (q (q (q (w 0x1e92630c2e90d1d 0x31843784c638f9a 0x22f45fd4c618dd6 0x17f410785f497f7) (w 0x319e11f860298cb 0x31a62d085a307dd 0x31845c8c4d71721 0xc9c0f083c498d7)) (q (w 0x31be0ad888098db 0x12ea638c3b507a1 0x31ce28184fd0156 0x1a6463ac6070be5) (w 0x17f45a44c7787f6 0x8aa5a4c6a50d9e 0x31c44204c7981fa 0x7840ea8c7b9162))) (q (q (w 0x31fe0f6867298fb 0x17ca640c3b51161 0xcfc5fd4c83841a 0x106c3314c85868a) (w 0x10943324c87883e 0xf3c4584c898cd2 0x1a9463386a89917 0xf3c5f181ea98cf)) (q (w 0xb341be831105e2 0x1cdc3e08c66859b 0x76c1e988b097c7 0x323e0b28880991b) (w 0x160e3bb87ab0b05 0xbc4456869b0615 0xc440698675055e 0x32461d6800e8f57)))) (q (q (q (w 0x32344588c851041 0x13aa646c1db03aa 0x27ac2dc47ab8f56 0x16e264ac6d31927) (w 0x8624fbc3c513ee 0x107c2fa4c978e7e 0x11c43314c998bf6 0xddc16d82c49937)) (q (w 0x28040d54c9d86f6 0x32860b38376993f 0x328e07d80f11101 0x32962b380af0971) (w 0x1712653c0ad0615 0xfec6394ca9892a 0x19aa655c3e50d32 0x262c5a44cad8c0e))) (q (q (w 0x27c0674b49949a 0x210204fc1390276 0x163c1f74caf82c2 0x19e45d945938b26) (w 0x29341e286d30622 0x16ec3dc87b10ee2 0x95a658cbad08e2 0x32c23a0c7330e82)) (q (w 0x6dc4304cb18c0a 0x32d619b83cc9967 0x27ae2dd89eb0da9 0x8aa65bc581071e) (w 0x18dc3754cb98062 0x17d465c85f29977 0xc3416c82c69973 0x4141148cbd861e))))) (q (q (q (q (w 0x76c51088b0997f 0x183c1f74c8d991a 0x149c28e83ee9983 0x331630585f29987) (w 0x331e29c853107dd 0x2ecc18582df0d21 0x39c41088ad067a 0x332634980d301b2)) (q (w 0x2dca665c34907a5 0x18143498bff09ba 0x135c22c8976999b 0xf943078b7292ef) (w 0x3296652856096e7 0x22c4667c3850789 0x334e0b2856499a3 0x1aea66ac385078d))) (q (q (w 0x1bba66bc6870662 0xb1266cc687074a 0x336e1b98377015a 0xc3a66ec6950ded) (w 0xba43484cdf8582 0xf941f48c3699c3 0xedc1dc8bfa99c7 0x34c0848c4099cb)) (q (w 0x339e67286f29883 0x32e2674c4710cd5 0xe146584ceb94b6 0x33be2118cac99db) (w 0x15d43778ce51081 0x9f43774cf18ada 0x33d606b81aa99e7 0xfba67bc7b50b79)))) (q (q (q (w 0xcf435e4cf988b2 0x33f6035808299f7 0x1f7267fc6390dd9 0x55c65947dd8862) (w 0x1f742a44d01827a 0x1f763ca87a109ce 0x192c4618605117d 0x32bc6594d039182)) (q (w 0x32be0e481d510c2 0xfba659c3ff0be5 0x208429c85311396 0x16da29cc8bd195e) (w 0x139c51a87b319d2 0x14c46124d05894a 0x158c1f7813d18ae 0x19ac4bb847f08ca))) (q (q (w 0x1cb43ca84e7093e 0x22f42dc87b90f5e 0x100c1f88cef0a0e 0x341445b8539184b) (w 0x32cc45a850707e2 0x192c45f820d0be6 0x208229cc8c31182 0xfbc3fe853103be)) (q (w 0x309429c847f091a 0xfc445a8d05116e 0x22fc67785f31966 0x2304106864b1186) (w 0x141c45c88bd1a06 0x30963498c308a73 0x25dc37545398a72 0x341e21c8ca49a0b)))))) (q (q (q (q (q (w 0x2eec3c283df07e5 0x8c02880990e06 0x13ac27385490a96 0x1e161198a1487bf) (w 0x1d1a50ac05306bd 0x1852156c2ad0e62 0x22fa3a3c3e50d0a 0x834681864b1966)) (q (w 0x134c1f74d099182 0x208466588b09a17 0x139a686c1df03c6 0x22c428781e10f32) (w 0xfc419e83371042 0x1afc45f85f319d6 0x23041068d030c96 0x22e468488b5094a))) (q (q (w 0x143c6224d0f8a72 0x230c681866a988b 0x1afc19e8cea9a23 0x316e62d83ee9a27) (w 0x22ba68ac3e91a0d 0x343436388b119da 0x33ac3fe86f7066e 0x340c688848d0d7e)) (q (w 0x83453b88c71186 0x343c45b85391172 0x291462e83ee8a73 0x14e46184c5d8d86) (w 0x33ae1ff846c8a73 0x14e2686c0a906e9 0x8c1f94539984a 0x1b3a1f9c4eb09ce)))) (q (q (q (w 0x309633d86a50ca6 0x1eca1efc4a507bd 0x30925a4c7b11692 0x1ec43d98a4d1316) (w 0x328c4104c258b6e 0x328e28385170a06 0x343e355865b0791 0x344633982af145d)) (q (w 0xc445e283d317b1 0x11bc2188549093e 0x1ecc3d0898b0d56 0x231445c85b70f5e) (w 0xffc23888b70bfa 0x8346598ceb0a72 0x20840038c7897b3 0x141c28b8ca30a06))) (q (q (w 0x2e463618b9098f3 0x12b433d8c1d118e 0x11fc4c583ef0d4a 0x16dc4d487b30cc2) (w 0x2f646758471084a 0x17ec2fe824718f2 0x22e445e83ff1966 0x2f661068539118a)) (q (w 0x28d4651c9b709cd 0x129421885490f4a 0x11ba68bc8b708d6 0x152468cc3f10862) (w 0x1e543d084e71a37 0x11c42db8d1d8f5e 0x345e45b84a51a2e 0x1fb44c58bb70d49))))) (q (q (q (q (w 0xdf41c28bf29a3f 0x1a943ec8a4d0da6 0x231c335867b0bfa 0x1bdc36386c3115e) (w 0x2fce45a8d171186 0x1d2425382cd1805 0x1bfc338867307e2 0x18c430d83890be6)) (q (w 0x1b4c35485fd047e 0x231c33d86a50d9e 0x22ec36386c3115e 0x291446342cd90fe) (w 0x1984352867b1822 0x1bda3a4c8bd0bfa 0x1f24526898b059a 0x16dc3d787b10f66))) (q (q (w 0x2b0c68b8bf308e2 0x231445c8bd9116a 0xb36460820d0a72 0x22fa4cac9950b71) (w 0xb346184bd98c96 0xecc1d78bfa859b 0xa94154870497e7 0x295e1d08a56854b)) (q (w 0x304616686991861 0x19643678aef0d49 0x2bbe33d8c250caa 0x3114612c66f05f1) (w 0x1ee43aa80db063e 0x6ba68bc7af0f2a 0x12943ee4d2181ce 0x321664283d28fbb)))) (q (q (q (w 0x22b4178840d1805 0x12fc34d867317c6 0xfbc45f861b0c5e 0x192c36786a50d52) (w 0x262c238847f090a 0x1ecc5a487c9149a 0x22ec45e87af0f62 0x18be33d86511166)) (q (w 0x198c5a4c5eb08d9 0x19ec68f86cf0c56 0x11c432588bf118e 0x2304463862f0b6e) (w 0x315a317c8b51186 0x4f45f888611372 0x19ac2428a450aca 0x2c92691c6f5117a))) (q (q (w 0x262c354831107a6 0x192c45f869b0f66 0x10343554d259182 0x19dc37c82f114b2) (w 0x3843128433086a 0x139c27585490046 0x2fcc37742f1894a 0x22f43038609148a)) (q (w 0x6e443044338dea 0x127c27580d301ce 0x22b459284331a46 0x189c33b44338d36) (w 0x348c1ac849f1a4f 0x22c41d088af056a 0x2914377837d078a 0x1aac2fe866b090a))))))) (q (q (q (q (q (q (w 0x22b437a88bd0866 0x230432588bf0d36 0x2fce5f48bf28867 0x2d441888b25079e) (w 0x1bbc64088409a47 0x1ff452281d903c6 0x10cc691848d090a 0x345c41082f1116e)) (q (w 0x22b469286790cfa 0x262c32588bf0d36 0x1c343ca87a10f92 0x1ebc3d987710e5a) (w 0x22cc45d88bd0f72 0x230c46086f510fe 0x10ce5f983d085e3 0x6dc4dc805d18dd))) (q (q (w 0x73c420886108d6 0x208421988b103b6 0x16e42db8c7d08e2 0x2314461862f05e2) (w 0x304456188b5059a 0x2d92166c8b90a72 0x115433142f188a6 0x10ce23f86051436)) (q (w 0x19aa29cc47f164d 0xfbc242862f8c1e 0x2c9e2428b6890ff 0x2da61f183e90a75) (w 0x11bc5f9c05d036d 0xc4419a8cd09823 0x1f9622a87e498df 0x19a263ec27d07a1)))) (q (q (q (w 0xe8460347e58fca 0x76463d4c0786fa 0x1e841ef4c7b83c6 0xf7e2dc87af0f2a) (w 0x7aa36bc6d70a95 0x182c35c4c818e96 0x345e28685bc99a3 0x3422691c6051965)) (q (w 0x11c44cb4d098dea 0x17f467589978d4a 0x19ec32588bf1966 0x8344608d09118a) (w 0x34a637a88b9118e 0x32cc2fd860918f1 0x23145ec8c7987fe 0x1bd445a8d291a12))) (q (q (w 0x22e410688c31182 0x34a66748bb09a13 0x332441085311a25 0x17cc1f88d2901b2) (w 0x23043258d03117e 0xfc45734cc9841a 0x1ed4695c4ed0b7a 0x34b63eb87df0f2a)) (q (w 0x1a942fe840d1a51 0x22cc45d8d2d17c6 0x31bc1864d298ca2 0x16f4238846d0b9e) (w 0x1f843ef87710f6a 0x22bc37a85fd0d4a 0x231c2b988b70d8e 0x31be46288b9059a))))) (q (q (q (q (w 0x1b441be83851915 0xc2c15786730c36 0x29344c586a90622 0x1ebc3d887b30f92) (w 0x16f2645c0d30cf6 0x31bc6458ce999d2 0x39c06c88ad1042 0x19ec3258d2901a6)) (q (w 0x15f42bc8cc9118a 0x230436388af0dea 0xb342b988b71186 0x31be68488c71172) (w 0x192c6818d13117d 0x141c561850f1042 0x83468484e518de 0x22fe45c86f51182))) (q (q (w 0x2314675867b132d 0x1a646598d230bfa 0x230446388b917b2 0x31e44624997916a) (w 0x265c5ec86991a46 0x265e46088b9116a 0x16f4352841117c5 0x15925f1c7af0fae)) (q (w 0x100c24f8a95191e 0x1aa42fe85f30f56 0x127c66947ab8d4a 0xfc420184e71102) (w 0x11c4235843d08da 0x1eac3ef87b50b7a 0x22dc2c088410ada 0x2f8c3e487950ae6)))) (q (q (q (w 0x15f432885e10cf6 0x22cc45c82cd0af2 0x304c69447ab9176 0x231433d87ab0d36) (w 0x15f42bc85e1185e 0x8344cb88b9059a 0x2f6445f88c3118e 0x311c65c47ab9182)) (q (w 0x2f6452d86930c0a 0x13943d585071586 0x230c460820d132e 0x21823d5c8b9117e) (w 0x21043d588bf9616 0xb342b988b70b02 0x6d23d5c8b9118e 0x1214540499781fe))) (q (q (w 0x2ff61148bfc9827 0x3072637c4030bf1 0xffc34c85030156 0x134c26c8c1c98f3) (w 0x11fc33083ef0de6 0x31dc1238ce519d6 0x230c10685fb0be6 0x21043d5856d117a)) (q (w 0x22e416688b70aea 0x322e45a83ff0d32 0x323e05780a71789 0x26a2645cc8b1861) (w 0x16f2664c5f30852 0x1dcc1f94c05980a 0x1e6c3e7477394b2 0x28d43d98ce899a7)))))) (q (q (q (q (q (w 0x18142f983f109ce 0x10c42354ce58d26 0x29f4680854f1a13 0x11b41f884e70f2e) (w 0x22dc25286c5115e 0x3182680c7ab1916 0x19aa694c3e90c6e 0x19e46788d2d8c12)) (q (w 0xfc4273879517c6 0x22cc45d8d0108da 0x230c67288c50ca2 0xb342b8856f0bc2) (w 0x322c45b84a5041a 0x339a678c8b90f56 0x17ec2f982210cc2 0x19e45ea8b250d36))) (q (q (w 0x103435586a50622 0x262c273877307e2 0x16f43d787b30f2a 0x178445988bb08e2) (w 0x230c6788ce5118a 0x15bc2b887ab0ada 0x22e416685751082 0x83445b8c8b094a)) (q (w 0x1afa3b9c8c117b2 0x2c96349860d0696 0x83468986051185 0x143c4108c310d26) (w 0x13943b985071586 0x8aa3b9c8b91916 0x2f145b1813d1882 0x11ba5b1c6990aca)))) (q (q (q (w 0x12b4620c3ef0872 0xffc36188bd16c6 0x141c6268c4096c7 0x2d8c39287af0b7a) (w 0x33ac1238471084a 0xffc1068cb30bf6 0x15b445c88bd0d32 0x1eac3b986c3059a)) (q (w 0x31061fb8cc496c7 0x31363b98a770f55 0xdf4603835b115d 0x2f8c33c866f0dde) (w 0x1ebc2de86450892 0x1c9c392875d0ed2 0x178445c88b31176 0x2d8c45a84a11182))) (q (q (w 0x15b424f8565027a 0x1eac3b986c3059a 0x313434988c50d36 0xdf459c8d249917) (w 0x16f43dc870d06b6 0x22bc23682b508e2 0x218462b81750806 0x23144568c8b17e2)) (q (w 0x22e462686930d36 0x159409e8b63116a 0x1b0c166856d093e 0xd62626c7ab0ee6) (w 0x301c45782b51a4e 0x311c457c8ad06fa 0x12fc5f186790dde 0x33944628d2907de))))) (q (q (q (q (w 0x16f446186450892 0x1dc438687cb0f66 0x1e743cb8a350f2a 0x11b41f883f709ce) (w 0x22e445988bb117a 0x1dcc36182cd0ada 0x2d8c45a85e10f56 0x22ee62688c1041a)) (q (w 0x1a6c69288af1671 0x121446287490be6 0x139c46183f119ca 0x1c343ca87c91316) (w 0x1ee43d787b30ee2 0x22e445d84710b7a 0x1dcc36182cd0ada 0x8345b188b50f56))) (q (q (w 0x29da3a4cc4d1182 0x1d2456188af8d26 0x1dcc3d588b916c6 0x1dce22d83ee8e93) (w 0x2a4a3a4c7491861 0x1eae37786eb08b6 0x22fa45dc3e90c81 0xec45fd48c5839a)) (q (w 0x2a4e1e883ad17d2 0x2a4c45881cf117d 0x1d242c088411186 0xb344638573116e) (w 0x123446148bf9172 0x1d2446287fd117e 0x16044208573116e 0x22fe45c82cd118e)))) (q (q (q (w 0x6ca462c4a509d5 0x288464248c782b6 0x2b0e03180889527 0x10fa59cc4a509cd) (w 0x12342358ac3150e 0x22dc2ba88411186 0x1ff445c82cd117e 0x22fc45c874918f6)) (q (w 0x73c54988b0859b 0x32bc4108b0b10c2 0x22fc1668c8d1082 0x28a2166c8b90e92) (w 0x12944c947498cf6 0x2afc61b47fd81b2 0x338c0bf85c4916f 0x11b245fc8bd059a))) (q (q (w 0x5fc2e38a93883a 0x167461b88bd19c6 0x13ba45fc2cd117e 0x1294561c54914fe) (w 0x16b4229846a96c7 0xb34671817f0b8a 0x158a45fc8bf117a 0x161c2e24be38972)) (q (w 0x338c0bf88c3116e 0x22de45f88bd059a 0x230c4608cad17b1 0x17042c38c371183) (w 0x338c0bf88bf116e 0x30da45bc8bd059a 0x22f4671817f150e 0x230c54982cd116e))))))))) (q (q (q (q (q (q (q (q (w 0x22f41668ce302fe 0x17044608a1e917f 0x22f4671817f117e 0xfba166c2cd116e) (w 0x14cc50f48b789ba 0x2ea245ec5c70b8a 0x117c33148bf81ae 0x36c56f48c187de)) (q (w 0x2f6623e8b6e95bf 0x198a5f4c589169d 0x18dc3758c078d6a 0xf3c26e8ce09863) (w 0x1c1c3d84c378d7a 0x1a4262bc5b9189b 0x1bda63dc6bb09b2 0x160464a4c858d2e))) (q (q (w 0x16040ec8c949917 0x325607a81b8991b 0x1eca096c12d0349 0x152a384c5b90e12) (w 0x1a5c35f4caf829a 0xb405581ee998b 0x338e0db886299c3 0xf7a672c4010a05)) (q (w 0x9741bb4ce78ae6 0xb4c04b80b699e3 0x8e4137811b098e 0xf1c0c6818b0a96) (w 0x1dc439187a1078a 0x25e1c187b90f5e 0x2f2205bc15b1109 0xc9c46f411b894a)))) (q (q (q (w 0x131e02d81f085a7 0xa5a680c38f0da9 0x133c4d64d13849e 0x2db65b684010a06) (w 0x335205bc15d016d 0x19ec46f49a19342 0x145c19389f69a4b 0x53c0a987029a4f)) (q (w 0xb5616a86d29a5f 0x1bfa698c393078a 0x3352699c29d053e 0x1c0269ac3851646) (w 0xfba0a8c15102aa 0x170469bc59d0b32 0xdfc19083c49a73 0xa7414f81f88643))) (q (q (w 0xa7e32588d8853b 0x3c4424d3b91b6 0x19c269ec8d70022 0x191446d4d3f8cf6) (w 0x350e55f8d4191ba 0x2f226a2c45508d1 0x17c14b4d478aea 0x34f26a5c43f1a93)) (q (w 0x17b414a4d3d8016 0x353e1c28ad89a9b 0x35462528bbb0a9d 0x11ba6a9c6491159) (w 0x11fc32688ad1a96 0x236c32288dd0a8a 0x19ec3524d4b88da 0x17f430288df1aab))))) (q (q (q (q (w 0x191446e820d0be6 0x355e46d864b11b2 0x22126acc62906bd 0x1a6428281070202) (w 0x35760b78a669ab7 0x357e6ae89b91109 0x150430286931905 0x11bc21e8d5b1abe)) (q (w 0x133c244864b11b2 0x191446e847f07de 0x234446b8d4308da 0x2e422a0c8db1a96) (w 0x355c2f988e10cc2 0x16f43d9898b041a 0x1ffc2a08863039a 0x12244698507091a))) (q (q (w 0xfbc6a588d108e2 0x192c46c8d4308fe 0x11b446d864511ba 0x17b414c454191ae) (w 0x98c59f86649723 0x89c442829702ee 0x15941068b910bee 0x193445685410dea)) (q (w 0xfbc2678d4b11a2 0x192c46c8d4308fe 0x25dc46d864511ba 0x11ba2a0c8d708da) (w 0x23442a08b3f887a 0x16c14b45419a96 0xfbc26785631907 0x11ac4bb8d4308fe)))) (q (q (q (w 0x12da6a5cd4111ae 0x1e5459c4d57899e 0x15cc2db8d5b8f5e 0x73467145b791c2) (w 0x2ce43ca87af0b7a 0xffc467829700b6 0x23442a083f10a0e 0x1ffc24488d308e2)) (q (w 0x11ac6a08d3b091a 0x2eb429d4ce39a96 0x357e3cd8b389a97 0x338a6b0c5f10ded) (w 0x193446d4ce39a92 0x338c6b2c8ad1ac7 0x266e525899a99c7 0x1b426b3c3270d51))) (q (q (w 0x315446e461f8c3e 0x2d726b4c8db0c8a 0x17bc14c4b5d89ae 0x2d746b44d6b8cd6) (w 0x22b25aecd4311ae 0x191446e864d1ad6 0x119446d864b11b2 0x1b1c59e4d6b8a82)) (q (w 0x159c0578560967b 0x14ec30289cc9adb 0x23746a188d707de 0x23645ae83ff0c8a) (w 0x14ee2a088db0c96 0x331c3d8870711bd 0x16041c788230b72 0x218c42187c70386)))))) (q (q (q (q (q (w 0x158c09e816f02ca 0x232429d83e9099e 0x35b436186c711c2 0xfc428388d71ad6) (w 0x100c44283ff119e 0x150446d864b11b2 0x14ee5ae88d319c6 0x14ec26b89771a95)) (q (w 0x23746a188d716ba 0x192c46c83ff0c8a 0xfba29dc54111b6 0x235c26b897710be) (w 0x236c32288dd1a86 0xfa46548b688e0f 0xffc32288dd11ae 0x150446d864b11b2))) (q (q (w 0x1f5c5ee47078e0e 0x2ba436282628f8f 0x17bc14a82790dee 0x236433586690bd6) (w 0x22b432288dd0c96 0x150467188db0c9a 0x141c2db47078e0e 0x23641ff88cf07e2)) (q (w 0x11c429d88d10c96 0x237424488d30a82 0x210a2dbc8db0c8a 0x76442fc8cb18e2) (w 0x1e543d785bd03c6 0x234c3ff85b71672 0x141c2388489091a 0x233c32288dd07e2)))) (q (q (q (w 0x236c32588d907fe 0x14ee29d88d10a82 0x1c1a2a0c0d91521 0x237446c853b175a) (w 0x14ee46d86450c96 0x1d222dbc21f0be9 0x57c0db4707870a 0x135c2678564915b)) (q (w 0x281c2a44a918dea 0x29fc2734a078b72 0x5b44424b5d8a9e 0x1740dd4b6982e2) (w 0x338e46b8d3c97bb 0xf4a69ec48b0b89 0xcfc1e74d43868a 0x171a6b5c3ad1a97))) (q (q (w 0x114c5b84d6d8a76 0x2ed25b8c46b08da 0x58c0cf4d6f97ee 0x29226b9c3ab1ae3) (w 0x338a6bac6930d32 0x35c26bbc3b1075a 0x17c41174d71817e 0x68405081a48be3)) (q (w 0xbc27d81129af3 0x35ee123822e89f7 0xdca6bec21f0529 0x1ca6bfc377015a) (w 0x36060ce819f04f6 0x360e3d787951189 0x361619f834519c5 0xfba6c3c1450359))))) (q (q (q (q (w 0x362e5118d8987ee 0x20f26c6c20d0bf5 0x1b0c5994d8f83b2 0x1b0c52285649667) (w 0x364e1cb883c9b23 0xbea6cac48508cd 0x19e4188867115c2 0x140a6cbc6b90d7e)) (q (w 0x2c5a6ccc4fd19c2 0x17cc2fd85fd041e 0x366e1008ab4962f 0x29e2604c6c71811) (w 0x2c8c1e34d9d8202 0x28b651683c89647 0x7ca6cfc1071421 0x134467c4da18152))) (q (q (w 0x98a67cc56b0ace 0xa6414b822f0402 0x11b26d1c29700b6 0x11b256ac46f15aa) (w 0x97464e49df93be 0x369e112830c9b4b 0xa6a6d4c4590ac5 0x2db26d5c1f103de)) (q (w 0x35242354dad820e 0x28b618c8a2c9b5f 0x17cc2fd82470455 0x17fe2ff8afa9b63) (w 0x20b26d9c2b505ed 0x227c5174db583c2 0x29c6538835a913f 0x17ea6dbc1010369)))) (q (q (q (w 0x106c67c4db987fe 0x6da20dc46f08d6 0xfec1f74cf982e6 0x36c61ff8db09b77) (w 0x80c12182c70615 0x19d2116ccbd045a 0x2aec4ae4dbd856a 0x127622c849c9577)) (q (w 0x17642ed8cb312a1 0x2d6c4ef8bc49b7f 0x107c28149df87fe 0x1b1c1bb4dc18852) (w 0x37164e78a809b87 0x27d26e3c2a119a9 0x12e26e4c10501fe 0x37362b38dcb89a2))) (q (q (w 0x340894c099812 0x144c6b34dcf800e 0x37366e6856a9acf 0xc3418481051b41) (w 0xfe61fc8b449ba3 0x1214335841f08d9 0x163461e8d909ba7 0x18142fa4c3d87ca)) (q (w 0x375e24284069bab 0x5fa5dbc471176d 0xbc42e24dd98b32 0x37765ec88bc9bb7) (w 0x36326efc3f7143d 0x114c21f4de18806 0x379620e84069bc7 0x198a6f3c15d036d))))))) (q (q (q (q (q (q (w 0x39c2754de98c1e 0x219c0e688029bd7 0x2f346224ded9202 0x21e40a188569bdf) (w 0x16042dc4df191ea 0x37d60738ba89be7 0x23bc007800b1111 0x5d4363837a9bef)) (q (w 0x3c0058daa9bf3 0x37de0088df69bf7 0x37ea6fec25d03e1 0x21cc5788dfb8022) (w 0x15562aa8b7c9bff 0x21cc005800f0ecd 0x1a3a5bec8730022 0x380637886ed09ba))) (q (q (w 0x2c00780111119 0x116c5744e03920a 0x309a702c6650cd6 0x26543544c278cf6) (w 0x5b40b8888c932b 0x3826058856a9c0f 0x1a3a66dc3a919b5 0xdc0994b4b9696)) (q (w 0x382e31c8d9a806f 0x383612c8b4106ed 0x216a5a5cb4b0d19 0x2842707c5730aea) (w 0x3846475817102da 0x210642081d51041 0x17d26e0cdc10c2d 0x15d44224e13841a)))) (q (q (q (w 0x56c6db4e1591d6 0x36de0b68db69c2f 0x7c270cc1070375 0x9740ba8e191b3a) (w 0x31e435b8cb29c37 0x387e25783ee9c3b 0x25026e1c1751b85 0x383e707884d0b02)) (q (w 0x1efa3ccc7991189 0xe6c1e747bf8e7a 0x388e22f86409c43 0x1ca712c2430531) (w 0x8342fb4e2788c2 0xf8c1f285ac9c53 0x2b267078ac89c57 0xf4a5c7ce2b171d))) (q (q (w 0x1e545664e2d868e 0x388e71186ee959b 0x4362808bdf0219 0xa625efc2270531) (w 0x7c45be8e2f843a 0x38c614b825904ba 0xfba709c6f51c25 0xa62719c491092e)) (q (w 0x29142d34e35805a 0x13746348459143e 0xb34112887489bb 0x4ca71bc64d0c96) (w 0xe841e64e398076 0xf9424a8cac9c77 0x1bb426e86f09c7b 0x38fe302866489bb))))) (q (q (q (q (w 0x1b1434383a50dd9 0x390e32588749c83 0x169c26b8e4597fe 0x6142d888770a8a) (w 0x169c50f886e8b4f 0x2914634886d107a 0x1a1c439866b0c1e 0x39043628cd908be)) (q (w 0x21cc4bb8e448b4f 0x1a1c66c88770b4e 0x1b8c33245a78d8a 0x19aa722c611172a) (w 0x21cc4bb8e478c22 0x192c43b4e459c8a 0x392e3498e4990ea 0x1ed46744e459c8a))) (q (q (w 0x206c0f083c50ede 0xd1c1a5837d10ce 0x1b1435d86ef0622 0xfba674c5070c22) (w 0x2182726c873157e 0x18dc7264e4f8c9a 0x392c67486850cca 0x30c2674c6111c8a)) (q (w 0x33a44378b6f091e 0x30c63628e4510e6 0x2e5434285390cd5 0x2df43088e4b1862) (w 0x390a2d3c8730b4e 0x21dc10682430bea 0x30c672586110d7e 0x2bda674c33b1989)))) (q (q (q (w 0x392257bc383029a 0x1baa722c68717fe 0x39145be4e4b8cc2 0x18147244c319862) (w 0x21cc4bb866a9c8b 0x21da726ce451862 0x21864308e518c9a 0x1bd435d8e251c9d)) (q (w 0x1a5c4314e4f90ee 0xf1418883190d76 0x7842de87b90ee2 0x390e5d98e429ca7) (w 0xdf47298867068e 0x21bc3428e4f0dde 0x331c5b783ef1036 0x21cc332863710ee))) (q (q (w 0x19ac21184710a0e 0x39347228c3116fa 0x1bd417086ba9c9f 0x394e34386eb0de6) (w 0x129406d82b51bdd 0x1aec43688630622 0x219437a86c319ae 0xb847214def8d0e)) (q (w 0x206c4378def0dde 0x330c6638b6f10d6 0x1a1c43b8e530c6e 0x30c47228e4d1c9e) (w 0xfba2d3c8730b4e 0x1b1c2b24c318932 0x18342fa4def82d6 0x229e28988a68c1b)))))) (q (q (q (q (q (w 0x1bca721c48b08d5 0x2092722cc690772 0x3662726c8f70a26 0x1862727c0070062) (w 0x9f455a4e55884a 0x144c4174e578412 0x143c4a54e598a1a 0x20aa72cce591072)) (q (w 0xf4a72dc9230a2e 0x109445b4e5d8666 0x22de2e38b870b86 0x397e0b7817303dd) (w 0x24ba730c4a50a9d 0x27d272dce591cb6 0x143c41a4e6394de 0x2a41634e65928e))) (q (q (w 0x2ad2054c30d0612 0x9d413e8295044a 0xeb45be42c78402 0x2ed44fe4e678762) (w 0xd045be4e6987c6 0xd941844e6b868e 0x19da1b2c6f50152 0x334e25288c519a6)) (q (w 0x36aa736c2470531 0x10fc4bc4e6f8202 0x18447024e7187c6 0x33d60de8cf49ce7) (w 0x2f5a3a2c7450f15 0x78c437478b8692 0x1d24e0c9c10ff2 0x162c4f04e7580b2)))) (q (q (q (w 0x171428d817e93c3 0x39e65b585c69cef 0xfba73dc0c50275 0x76c4fc4e7d8d16) (w 0x3cc44249f98706 0x2bc2aa4e7f81da 0x190e2ee86428aab 0x335a659c6991965)) (q (w 0x1b1466c4cd78d2e 0x31063498c4099b3 0x36126e4c1091b91 0x27046f64d85866a) (w 0x17c601885f09383 0x39fa6bac69b1ae9 0x1a4c6914ded81ea 0x35c61d18d709a47))) (q (q (w 0x37a23fdc0110ff5 0x8247054de9890a 0x2dce1f38b729c17 0x387273fc4231525) (w 0xfa43ea4e1d8d32 0x1d1e1f687468fab 0x227a65fc009197d 0x135c5b8489f8d3a)) (q (w 0x30f61f68c3c96e3 0x391245bc5db116d 0x8047394e458412 0x44400481149ce7) (w 0x45634c8c1c8223 0x32fa60ec6991b71 0x8246cd4cbf8d36 0x36960068da49b37))))) (q (q (q (q (w 0x30f26d8c6991b61 0x7846934c3d8d86 0x25e0a680969a4f 0x1fa6dcc2790c81) (w 0x10fa03fc6fd0e22 0x216a388c05d0ab2 0x37da740c94d0386 0x2b3459c48ef91de)) (q (w 0x37de01681b8959b 0x3a0e2ba814d0235 0xf32610c0071841 0x17bc6bd4e85959e) (w 0x9e41314e878062 0xf8c5744e8980be 0x11ac6eb846e9d17 0x323633d8c8c9baf))) (q (q (w 0x3a362ed85dd0cc9 0x265a745ce8b0c2d 0x39c42034e8f82b6 0x3a4602f86fa9ce3) (w 0x11ac1f8843116b9 0x3a560ea88469d27 0x32662fa8c990c31 0xca639887570651)) (q (w 0x2df23abc38f1919 0x3d40da4c8d875e 0x3a6611080a89d2f 0x31fe37f873918fd) (w 0x37466e8822303dd 0x3a6e07f81051b55 0xc2a74ec2e90d75 0xb7e34b86bb05be)))) (q (q (q (w 0xf3a6d3c69b1b4d 0x443d64e9f9cce 0x3a864ae800b001e 0x3a6c0dd80ff194d) (w 0x23144914ca79ba2 0x28343694dd19266 0x118c03a4a0d98be 0xa642e7846c9d47)) (q (w 0xe741cd8dfa9d4b 0x2ae444d83749d4f 0x28ba44dc39b040e 0x1b147004ab981fa) (w 0x18e45a58cfe9c03 0x257433d89609d53 0x1eb433d8a0e92c3 0x2584005800f0022))) (q (q (w 0x3c00881f492c3 0x32622ecc5d90016 0xaec3fd4a0f844a 0x3ab600881ee9d57) (w 0x25ca348c4d30d21 0x1cd43b24eaf8cf6 0x5dc70483748e6b 0x144030818c8ecb)) (q (w 0x76c1e9886680a3 0x1bb636286ec80c3 0x1bb2704ce350ecd 0x10745b24b4b9696) (w 0x2312758c5010a0a 0x388c3764eb38a26 0x22ec3474e238d8a 0x22ee71186c51696)))))))) (q (q (q (q (q (q (q (w 0x28ba5a5ce8b1c09 0x8941844a2f8206 0x8847554e8b8d36 0xc2e34d830b061a) (w 0x75403083451035 0xe6c5be839f107a 0x18247244061873a 0x18ac23889ea9d6b)) (q (w 0x2a5c75a86650cd6 0xe6c5be837d00c2 0x21f44378581073a 0x1861cf883d0742) (w 0xdd275ac2250531 0x207a75bc6c5074a 0x207a75cc0ff020a 0x2c418800f0022))) (q (q (w 0x1b0c3774ebb9062 0x2e9e3618ba71d7b 0x44007800b0f6d 0x9646bf4ebf92aa) (w 0x4400581f09aff 0x3b0e32687b69d83 0xaf418448819102 0x193c32689629d8b)) (q (w 0x2132764c2cd1d8f 0x192c4784ecb8286 0x193475f4ecd91e6 0xdce36283729d9f) (w 0x2fea65cc6051971 0x7c475f864d052a 0x44007800b03de 0xebc1d986a11576)))) (q (q (q (w 0x192c75f4abb879a 0xebc1d987871da3 0xebc746800a9da7 0x3a76ac3cd0766) (w 0x2aec3498ed31d1a 0x3b541e683b3075e 0x2aec74680109577 0x2aee1e683af0766)) (q (w 0x3b2a769c7cd0e51 0x38b455d4ecb82ae 0xa543268c329577 0x2c75f81ef03e2) (w 0x177431c800f0022 0x199455d83470682 0x170a619cabb0d66 0xe841b94ed5943e))) (q (q (w 0x3b6632787869daf 0x2c76dc64f12a1 0x2aec1a383411db2 0x3b7476d800e9dbb) (w 0x3b7655d8341068e 0xd1c76e8edb0021 0xa0c65c8abb0682 0xd1c2ec8c33066e)) (q (w 0x37ea619cabb0682 0x30cc5fd8edb9d1a 0x2fee55d83470682 0x2fea619c64b1255) (w 0x35c4154bfb9442 0x193c4944edd81ce 0x3b8632788329dbf 0x2252771c32d1d9d))))) (q (q (q (q (w 0x2c3cf8a110aea 0x24ea772c00f0022 0x2c5084ee78c9a 0x1fd2774c00f0022) (w 0x1ca775c1d903aa 0x6960d2819f00aa 0xa5a727c6f51c9d 0x3bbe0038eed84c6)) (q (w 0x3bc60a681571079 0x8ba779c1451089 0x3644734ef59dde 0x233a77bc82510ca) (w 0x3be676e882301b2 0x202a77dc6df0cc9 0x4a77ec1c50392 0x250c7744eff801e))) (q (q (w 0x3c0600587869dd3 0x3c0e4a8800f0022 0x25b277dcefb07a1 0x12343354f058c9a) (w 0x3c2607382fa9e0f 0x199a785c14319e9 0x71c1e24667891a 0x13c12b4f0d8632)) (q (w 0x7c2787c35906b6 0x2522788c0f101f6 0x3c564a38f138c8a 0x67c0cd806d0b49) (w 0x36f62528dbc8b4b 0x248442585951d79 0x22dc35f4f179262 0x22de37a85370d7a)))) (q (q (q (w 0x3c662ef85db0d71 0x16745da4f1b8dea 0x3c7629289271096 0x3c7e41981c710e9) (w 0x28361cb85771419 0x3c864678ef9187d 0x3c8e49586451259 0x15b40d04f258c72)) (q (w 0x55c03d81ac9e4f 0x3cae2bc877c9e53 0x1dfa1cac3930729 0x3caa796c57d0af2) (w 0x7dc10c4f2b8afa 0xad46d980211e1e 0x7de3ad8a271632 0x1c12787c0210431))) (q (q (w 0x66a797c31d062a 0x56c5334f3180c6 0x3cce39e821894cf 0x2a279ac0210dfe) (w 0x88c14c4ec59d8a 0x3cde21e8ce08447 0x1be279cc43d08d5 0x18145d94f3b82a6)) (q (w 0x3cfe29b86bc9e7b 0x3812306c21f0c19 0x19aa7a0ce3f04f2 0x1d546d94f438936) (w 0x1cfc3a181f69e8b 0x171a0fbc04f0e02 0x376c72147438916 0x38f42448ddb8e86)))))) (q (q (q (q (q (w 0x73c0e58923100e 0x35bc3a14f47924e 0x3d26403884b1adf 0x12aa7a5c64b1251) (w 0x19cc33b87930d02 0x38c31381571a5e 0x2c641ac835b01ba 0x1da4513875b0f92)) (q (w 0x1e4e15a8385078a 0x1e4c7a6cc2f1481 0x2444322892d1e8e 0x3d2c46788fd111e) (w 0x3d1e43588e71256 0x72c0e08f491245 0x71c4158927039e 0x24443c9892a9e93))) (q (q (w 0x21ac7a488cf111e 0x2734663479391fa 0x192c4968a850d7e 0x1bd4493892b0c8a) (w 0xc644158a410622 0x233c47e88e70f26 0x4f40dd47939e8e 0x2c641ad8f4781a6)) (q (w 0x3d3e15a8a270eb6 0xd6404c802103ed 0x1d6c58c8db306b6 0xad41e28769144e) (w 0x8643df86028043 0x7de02d89f48133 0x7da301c9b91055 0x7de05382971c6a)))) (q (q (q (w 0xe141e28f4f0ed1 0xc6430189f48f7f 0x1d4414d8b1900b6 0xd6c539875f041e) (w 0x6dc069813d014e 0xe143c982b50372 0x180e47388cf11fa 0xd723c9c3b11121)) (q (w 0xd144484f4f9a26 0x35ac1e883d30762 0x3d4e12188909ea3 0xa525a6cbb51699) (w 0x12245d64f55841e 0x3d66322892a9eaf 0x341e1f485871a0d 0x29ca3c9c3ad0f25))) (q (q (w 0x2a12539c20f01a6 0x2d047a94a858c96 0xf441e98b830532 0x2cdc78646038c06) (w 0x233c4158ef90632 0x3d4e07186f8966f 0x1dd27adc47d1769 0x1334048801b081e)) (q (w 0x16ec369844d008e 0x62c0d681ab0b72 0x1c2c3da87e7031a 0xd6c3b0875b0e42) (w 0x2461c781430b02 0xb6616d82d90799 0xb6e1db83b91121 0x31a2207c75b1e9d))))) (q (q (q (q (w 0x113631c86f11912 0xa64325821f1251 0x2ed42e14f5d9256 0x3d866448a449ebf) (w 0x87c7b1cc331251 0x3d9e01d808a9ecb 0x32ba7b4c17f0b81 0x3d344944f6b8aea)) (q (w 0x244432286470042 0x8646788fd111e 0x3cd2341c4c50d05 0x272458c85e5046e) (w 0x24944978a410d4e 0xe0446782b5111e 0x224279ac8fd06fe 0x290478b844d0d0e))) (q (q (w 0x846d982db125a 0xa54361820f1eca 0xd640ab824f1242 0x249c513875b081e) (w 0x233c15a89310506 0x3d7416d4021830a 0x1914542440f8dde 0x103c37a86bb1256)) (q (w 0x1aee3088664881f 0x224216dc2db0dca 0x249c16d844d1eba 0x38fc7a542db8d0e) (w 0xb6e16d86d91256 0x103c226cf59125a 0x1da41e283111482 0x180c49888e70042)))) (q (q (q (w 0x314176402191fa 0x3d946d988910622 0x1bcc7928299041e 0x113479a440f91ce) (w 0x289c4c5840f0cf2 0x24c414187690eda 0xdf447388cf0c06 0x55c689835e889b)) (q (w 0x1b0c3a789210eba 0x239c15a86ef081e 0x181c242866a881f 0x1a2c32583ef1252) (w 0x3d7431b88911256 0x3c9479186e5924e 0x16ea542c6031262 0x7e43da877d0ae2))) (q (q (w 0x266415387df0a2a 0x248c40384bf0d4e 0x123429c85fd0792 0x24bc52084710912) (w 0x24b416d86690cca 0x1b0c49589210c8a 0x103c33c8a850de2 0x249c4928911089a)) (q (w 0x233c3018931111e 0x841bf838106fa 0xb6e43588e711fa 0x3d9437b86931de9) (w 0x180c49889d50532 0x9e4378440f852e 0x103c343889104ea 0x24c414c8f65052e))))))) (q (q (q (q (q (q (w 0x1b6479e440f8c06 0x192c49689291c7e 0x2904207892b0c8a 0x180c49883c50622) (w 0xad41ad875b0ed2 0x212c1c18143119e 0xb6c207c8e711fa 0x8420742db90d6)) (q (w 0x28c0cf402190d6 0xe0c42582c9015a 0x239c16d802106fa 0xad4473402191fa) (w 0x2cdc43542db919e 0x11543728640881f 0x3c94790813d0ad2 0x1c2c4c289210d86))) (q (q (w 0x127c30189310ea6 0x1d3c3e586790cea 0x239c4678ef91632 0x248436186ef0de2) (w 0x2c643a9870b130a 0x3be418c840f06fa 0x233c47380211056 0x21ac47e86031262)) (q (w 0x110c3ba402185b6 0x38c026840f8982 0x152c2dc85bb01ba 0x1ed44c289bd1802) (w 0xd6c3b0870b0f4e 0x2484204892302ae 0x24442ca8c690b3e 0x21ac4478927124a)))) (q (q (q (w 0x50c579444d8ada 0x38c02386f88ad3 0x50c5df81ad01ba 0x1c2c0c6826f0dfe) (w 0xc4c1ad87610e42 0x24441e383c5062e 0x23f4467888f124a 0x212c2b481430ada)) (q (w 0x11e43588cf089a 0x374071804b081d 0x30042a585b90b76 0x1ed40d581ad06be) (w 0x1dbc392875b0f42 0x30020c6c1570ed2 0x12c026835f1412 0x6b406e80e30df2))) (q (q (w 0x1462137c1570356 0x1ebc2a585b90946 0x9bc393872514fa 0xc5c37f81f90f02) (w 0x223c49289110636 0x55c2048119119e 0x12647b3440f91fa 0xa9c1548807125a)) (q (w 0x2494488826f0dfe 0xa9c23d426f911e 0x1cdc0fc82a50f1a 0x1304221877d0efe) (w 0x30042a585b90b76 0x1c9c3928a7d0f5e 0x63420783c904de 0x2484204892302ae))))) (q (q (q (q (w 0x212c2ca8c690b3e 0x11c1c0838306fe 0x223c49389251222 0x15b443588fd119e) (w 0xe042608784808f 0x110c2a582f50b72 0x1ebc78683210792 0x63464f8a7d0ea2)) (q (w 0x1fac39387290e4a 0x10244918157130a 0x1654634859f1242 0x223c49389251222) (w 0x3c2a0c6c3190ada 0x212c1c181430fc6 0x11c4158ef9031a 0x233c47382db0042))) (q (q (w 0x21ac47e86031262 0x8647e886b1e92 0x11e654852d0b85 0x6da0c6c4711771) (w 0x8601081b903ee 0x170c2e2852f1c65 0x36cc595835883ef 0x1ee43868a7484df)) (q (w 0x1da43ad8a7485b7 0x1bdc6198b0685eb 0xbd617a83c68643 0x103e4bc849d08d5) (w 0x83c2fe8b151b65 0xecc7128890889b 0x24c45c183d307a2 0x29d2010c0210c06)))) (q (q (q (w 0x1934495449d8eba 0x8428cc8b50983 0x2afc22f83ee8043 0x1d6c589445f8cd2) (w 0x84417b452d8ed2 0x53c79d4211863a 0x180e06e8f528ad3 0x1b4a372c341079d)) (q (w 0x2dbc2e346d38ae6 0x16642ce817f0f03 0x171c2ce8b6e8f0b 0x1ce40f6478d8b8a) (w 0x1fae34285388fc7 0x7b433986830ced 0x1bfc38287390fa6 0x1ce65d28b468d07))) (q (q (w 0x21aa3e9c49b0b89 0x135c22f488f9df2 0x22d628385c088bf 0x3292467c4890cd5) (w 0x3ad47b149258d86 0x33024eac5190042 0x18ee334866b0c76 0x18ec520c4931861)) (q (w 0x2bce0358088950b 0x2fe2589c0ef13e9 0x2f4a58ac69b0496 0x86c0544b378d36) (w 0x2d1e2c585c48153 0x1bda5e9cbb50b81 0x1a6c76f4bf98d92 0x166424a878c9863)))))) (q (q (q (q (q (w 0x30ce1978e7a8b33 0x26ec660cab712c5 0x39ee18d83c49377 0x2c4276fc31b1085) (w 0x15cc49f4ef5894a 0x1b343544f1792ea 0x3812790c7d7078a 0x129433a4f2384b2)) (q (w 0x1e1c32587b68ceb 0x328612e8ca09e4b 0x215a79ac6091e0d 0x56279dc8550c8a) (w 0x25ba0acc6fd0e3e 0x192c4b646fd8c9a 0xa64166471f92ce 0xf541ec84ee9e97))) (q (q (w 0x83c1448f4a9e9b 0x3d4e14b82cc8513 0xf227aec2950599 0x38bc1664f65854e) (w 0x3d9e32682cc9c5f 0x3db60738bcf17e1 0x2c363b480e71619 0x27921ccc7350731)) (q (w 0x9f471f473580f6 0x317e2528c5e93cb 0x24f239ac2a10e69 0x14342dc4f6f8c8a) (w 0x3dce32288789ee3 0x24225ccc1451731 0x28c1624f758c9a 0x3de62b987989eef)))) (q (q (q (w 0xb4e59082d31045 0x2d565908b55104d 0x139477c80db1035 0x13ac252893e9ef7) (w 0x3b060078ec09efb 0x1bb62ef85dd0dd9 0x2e5e4f38575172d 0x5ee008800f02f5)) (q (w 0x12347bfc6390cd1 0x3b9e77382cc9f03 0x1ffa5ccc5751731 0xa847c1c8150636) (w 0x19aa7c2c3c7078a 0x7bc18446138c26 0x205c2b988089f0f 0x215c0a2893c9f13))) (q (q (w 0x1fec760837a9f17 0x15fc2bd877e9f1b 0xbf4147835e9f1f 0xf1a7c8c0e7056a) (w 0x1d743b4835d050e 0x3e42143c7270e4a 0x1c9c394875d0ea2 0x29d45698dbc9f23)) (q (w 0x143418d89f695a7 0x3e561be8a749f27 0x21527c8cf9117e1 0x3ca44084f978706) (w 0x3e5e7cb82869f33 0x26f414682911a69 0x34d61c28157050e 0xa34148c2911645))))) (q (q (q (q (w 0x175c2e986a49647 0x46e2ba811a9f37 0x3e76326807b1021 0x181435f4f9f859a) (w 0x248407388d09f43 0x3e965158f089f47 0xf225f5cbeb0f39 0x3e9e0e78fa59f4a)) (q (w 0x2a9c394828b13fd 0x34c64f49ff835e 0x2c0088efe954f 0x3ea62b989729dff) (w 0x6727d5c1571191 0x31c0ce4fad80da 0xedc0cf458f8b1e 0x7cc7c34faf818a))) (q (q (w 0x1ddc3c7847a9f0f 0x16e4261840b0ae2 0x3e6c7a684eb09da 0x1c944c58a350f5e) (w 0x14344c2899d0e52 0x94c4b6447b82ae 0x1dde2fe8c9a84a7 0x1fda3c7c0630109)) (q (w 0x1d9a64dc1db03c6 0x14343554fb181de 0xe8c5be4fb38636 0x3b7c42c43a7874e) (w 0x338c18d8ea09dbf 0x3ed6063813a99c7 0x1e7a4fbc50d13ed 0x3ede007800b0022)))) (q (q (q (w 0x3c00580110f11 0xad425286769f73 0x1d6c3f38ad89f77 0x2d462388b509f7b) (w 0x3efe332827d1c09 0x3f064b785731275 0x29c27e1c48d0cd1 0x193c4834a71856a)) (q (w 0x2946528832a9f8b 0x211a7e3c4a10ee9 0x15d44234fc98386 0x307e31b8c1e9f97) (w 0x153a7e6c27d0cc9 0x22327e7c155086a 0x70c4224fd182ce 0x3f561d98ea89fa7))) (q (q (w 0x38ea7ebc1430359 0x3e6443b47bb8f76 0x28046c34e3b91e6 0x7343fb4a018aea) (w 0x3a0443e4f998386 0x352e1d78d4a9d03 0x363e7cc8d8f0ff1 0x213a7ccc1c3177d)) (q (w 0x38ec49d4fd9837e 0x3f6e23f86689c77 0x1e225cbc1c3172d 0x15d441e4fdd8c92) (w 0x20dc0f0890a9fbf 0x73c0e488269fc3 0x73c0f0881a9fc7 0x3c00588949fcb)))))))))) (q (q (q (q (q (w 0x70c40c48958022 0x75441e4fe78392 0x230a7f3cfe71036 0x25647dc4fe98506) (w 0x24fc0ab88f69f73 0x225649b88949fd7 0x3b5a780c00f1e01 0x77c4034fed9d82)) (q (w 0x203477f4fef9056 0x20640ef87f69dff 0x7547db4eeb9dd6 0x28c0664ff19d76) (w 0x6bc03d8800819b 0x3ca45ce87f49fe7 0x1ec0d74f2982ae 0x3ca477b8ff29feb))) (q (q (w 0x77c40d4ef789ca 0x7243fa4f29839a 0x20ca794cf290ff2 0x7544284ff38a1e) (w 0x15027f8cff11d76 0x1506408807b136e 0x3afa7fbc48d1021 0x160432688551782)) (q (w 0x11b27fcc3d3065a 0x13b41f888c31fee 0x1ebc3ca82830c9a 0x3640d7807b0b72) (w 0x3fe42dc87b90e5a 0x399c1e84ff79ca2 0x4647fb8fe70392 0x230a7fbc50f0dfa)))) (q (q (q (w 0xa0c19b8ff71576 0x123477b88089577 0x13b403d83f108da 0x1ebc3968795035e) (w 0x81c7ea4ef78f72 0x231451b89849fab 0x3fee6238ec69ff3 0x20423d4ffd8d86)) (q (w 0x24ec4b688f30a82 0x3bdc2de864d08e2 0x143c0e481190ca2 0x25ea23dcffd01b2) (w 0x230a2a0c6f70d36 0xa0c55d8ff708f6 0x11ec3638ffa88f7 0x226448b8ce69577))) (q (q (w 0x1e62673c93912d2 0x193449d8ef79f82 0x36428781c91576 0xdcc44d8ec09577) (w 0x1b145fd8fd51d56 0x1b142a083a10dda 0x3974141847b1576 0x11ee1d883cc86e7)) (q (w 0x32422a0ccc90a05 0x3074260489b8762 0xbfc1b98ec7041a 0x19144b64abb87a6) (w 0x3aae0b485629923 0x11b428184cf0a71 0x17845e283ff1b7e 0x3fee1068c1c9fef))))) (q (q (q (q (w 0x19aa7fec4650ac5 0x3fdc7634fff8bde 0x13061b98abb0982 0x15061ff8dbf0a81) (w 0x130614184c11185 0xdcc260869d1861 0x32ac79b8a1a86e7 0x33244d48e55022a)) (q (w 0x17841ff8dbf1966 0x8a473144c19932 0x17842a04abb997a 0x80c34d8e988a83) (w 0x3a662ed85f29863 0x80c1108365188d 0x31ca110c333079a 0xd961ff811509a6))) (q (q (w 0x3ab279bc3ff0a05 0x26b2756c00f0016 0x2a540f74ff787fe 0x385670a88e8952b) (w 0x3812800c69b14c5 0x3942304c2010c12 0x193441a437386e6 0x20443ab8854a007)) (q (w 0x193437e88f312da 0x8fe11f83288eaf 0x400a194c0ef173d 0x1354554437386e6) (w 0x3f455c8501026a 0xf4c19a83729553 0x2efc4c2884c86e7 0x2e7e4288fb69573)))) (q (q (q (w 0x1d5a7dbc43d1f0d 0x143c49647579cb6 0x39944955005906e 0x2064287884aa00f) (w 0x402e08281b8a013 0x10a7e6cfcd07a1 0x10e0418089084e 0x6e23abc5b10ead)) (q (w 0xfc42fd900d85fe 0x2c2c4488895159a 0x3a8434d83111cb6 0x6d2566c5d91156) (w 0x42455d900f82ba 0x3a3c5e08acd09ca 0xccc19b8335065a 0xcdc3ab4abb8d36))) (q (q (w 0x6e23abc3d3066a 0x2aec3ab4acd8212 0xdcc56683d30b62 0x193c4a88f00a023) (w 0xcb41b98e8f1782 0x1d5c1e990110666 0x10a3abc373159a 0x16c455d8ae304f6)) (q (w 0x402c1e98333066a 0x9ee3ab837307a2 0x402c7478de71db1 0x2aec72b8ae29577) (w 0xccc19b83d104f6 0x6e213dc37307a6 0x55dc37301fe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,117660227911766),(21,109412682498185),(27,7969898747490334834823),(30,954875282531164297),(33,756688310013886598),(35,1121528813669064924),(40,703177750375228977241928114187),(48,8265010643666361106462),(63,163421989087055435124835434502),(72,20771215915279992755492794126762762269),(75,58654213782778251633642296189116481565),(76,277330306866150141094611181574),(79,65289816507438526236926088),(84,74355800923858063028773033),(91,6715331001493094449206),(102,954862089062776981),(134,609131789255712092908820824210),(136,963870386419859607),(138,127008090284242),(141,29319808829440770737152026),(150,66498926812511039862808716),(168,122407096840658888262115334),(172,1825580289944514897476308764278790),(189,564566551012904980684949651611),(190,981886983952629915),(191,125359426797777),(198,113647918919402609286062105),(210,66498447197157976588845200),(245,11289668611578937106450),(246,194620672491619),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,1026944424863801489),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,227),(264,11437526291494759424041),(268,10847144907794660253702),(272,127006546518185),(273,12282355847),(277,819750800968704134),(278,609136019426047986247255867526),(279,1035927981128999046),(280,1035927981531652230),(287,2129900615736198756450881027457048),(297,1116994973847191595),(299,10994736874783114616842),(303,102266259734699),(304,95669055742090),(305,102266125508746),(311,777520042878869620613026603058),(317,76171218835662160955973679),(323,86742825904327641916506138),(324,3288653839),(328,160950341171325654495018565647),(334,122105197422654854925770786),(335,126456051884086),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(348,13429734148749316948012),(353,102266796671155),(354,100067639189650),(355,74962293173675168007315629),(356,102266796662930),(358,1425454),(361,1116992773347090489),(362,14020088496554242416693),(364,12953493683),(365,1589803657770491930),(367,9187523484988258820246),(376,1026942225639629000),(378,19647258443769187041280026),(389,69823878640316744065187990),(400,137453315752022),(404,9076626847213997465747),(434,9076901593182029676759),(441,869295344000442415),(458,123617277192009961460531234),(460,2515266397298923014271456770277404),(467,6973711525362110013470),(495,17614339990117884059277381985326350368),(496,14794739153262386675778),(505,103375185313602399407587400),(508,16174882951),(519,1080987070703943824),(524,127243279833567804797796360),(525,1126025265866686618),(535,65289669010057027776749704),(537,1121528813870309581),(539,1486246156249423882),(550,70426090750056705800208439),(559,1085492869354692816),(573,106115221528733),(586,1085492869623087313),(590,1878034033922203674),(597,12470404365078758055954),(608,614092617278932527197961126039),(611,94018647244934),(622,76473782525637020488368316),(637,9113587888804125139090),(652,14362722390),(662,1445688469694636074),(668,132506453704913),(669,14564114486),(672,74962477695182193261469846),(682,14832787611),(692,117570471193471488694116358),(705,2515266406971510306941989988876316),(711,8080633257327412322444),(713,1026942225773822109),(716,9187564041576979865757),(722,5111721883152100232445456947511441),(723,9335174030106943537182),(724,1135030266232520860),(725,12987016787981636993041),(731,9076843046387410395305),(742,1621353595046060072),(743,136355079839911),(748,124806650757288),(760,1112498521582665895),(767,164714113796514690470278985388312387207174),(769,117570471175457090184601610),(772,138554640228521),(774,9187586561224450891945),(777,132505111437481),(778,616568497505117774933978185928),(779,1117020816129196200),(780,1117024664621220008),(783,14020088509751536091179),(784,8458680984928513353349666960007250),(785,8458074324795364698291946002014234),(791,136905372598473),(794,1108003720128569491),(797,9187564041576107344045),(798,138554573168844),(799,138554573168812),(800,131957301805228),(801,138554371711148),(819,132506990739601),(826,1666395639909113906),(833,503638508511075218679651362702857299361826),(838,138555110105268),(839,136355885252788),(840,138554908500148),(861,136905372827817),(873,14020088509750865256508),(875,27808651527870649867649038),(882,136902151209141),(886,139103590383803),(892,14351864145614343323654),(893,126458200146054),(894,16912449583),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,15089887040847405711394),(899,37783396371375504717447200),(900,37783396411922746716913696),(901,3514655),(902,3547451),(903,1860019085455581206),(904,121509726740635),(909,3514649),(910,3547417),(911,16644882552),(912,3514653),(913,3547421),(914,3383583),(917,9187586568370538348697),(918,3547423),(920,14499591230488700059682),(921,14647165183078376472610),(922,19647258389713345988182033),(923,14499591248083033849922),(924,9076883581533171556518),(925,102816082608267),(926,3186983),(928,2150183021712667094620374800023562),(929,15101264017),(930,2711851),(931,76473745677191467822153941),(932,37783396371375504784556064),(934,2892087),(936,3449143),(938,3547447),(939,76169447916704235562737711),(941,3383611),(942,3416379),(945,13872496542762679066649),(946,9224358436236462350483),(947,711649014735487006),(952,3547457),(953,1067478470241165512),(954,2028448957264014187361744988487686),(955,132506989699153),(956,3285347),(957,3318091),(958,14942313105852063088706),(959,15052993570294320398402),(960,1121521666642018508),(962,1121521666642124957),(963,1035908187906162790),(964,1080944184179867760),(965,1121502422637977753),(966,1121521666642018461),(967,936835043887767688),(968,3187027),(969,7896075762190894997590),(970,3383639),(972,29319845736440270485192726),(973,3514711),(975,702641815480746012),(976,3383643),(977,2842911),(979,3514715),(981,9335178535360402260177),(982,1116972981198831736),(986,3514721),(987,80273610948714),(989,1139516821147582617),(990,7896143322233626288267),(991,48059413308466352213123104),(995,124528251687765581784162329),(996,3383667),(997,3416435),(998,3449203),(1001,132506252443793),(1002,15101173958),(1005,15503851655),(1006,15237947404190225203287),(1009,213862125977699),(1010,76171477306276165937881288),(1012,37783396389389903294038048),(1013,9335174032310597877969),(1017,1135039609665061033),(1021,1026919683100868776),(1022,27506309415020548453507086),(1039,684627416971264024),(1055,11806208973589243494429),(1056,6420169582762187407393),(1071,1139510765578272796),(1072,11678236702),(1087,1121528813668958412),(1088,95667310641286),(1090,819735405792378934),(1092,837749804301860922),(1094,864771402066083904),(1095,7896026205551489368087),(1096,963869287847886934),(1098,981883686357368922),(1099,8265010638717283434592),(1101,8412584596254762442891),(1103,69521167552049472674644102),(1105,9224214307853307166858),(1107,4464634531228745654297),(1109,1135006073687965820),(1110,12550660253),(1111,139104932913371),(1114,123709823778905),(1115,1130540410768654489),(1117,76473708756653132450529452),(1118,1139547610225058000),(1119,16926990841650492131713038),(1120,72846340947973834312122568),(1121,1966254),(1122,1540281106246066198),(1123,87421711728787),(1127,16175136993),(1143,837768498281513018),(1170,9335043413625940902090),(1200,9298276004824792498293),(1211,125359158403281),(1212,1654985),(1213,16108011694),(1214,2629919),(1215,1445673074652561430),(1216,9150621011629736509529),(1217,1292568831210160160),(1218,10551947470165694996502),(1219,13758972049),(1220,1292568830941724704),(1221,3449209),(1222,36573843362462369216593952),(1223,8264979067335235330075),(1224,1026940026482163865),(1225,26599578134303431016497166),(1226,36574286124867380446691360),(1227,100615985512595),(1228,36574286124865180886564896),(1229,12654903332112488210463),(1230,29319698112917294823981078),(1231,3088695),(1232,309517654212968340240143351840),(1233,2892091),(1234,1589803657770385434),(1235,1107986123713880115),(1236,614092617278932528298211213510),(1237,1026940026280878283),(1238,125358889926854),(1239,125358554357905),(1240,86441553801713007995387935),(1241,708131022280062442320593084447),(1242,8855139778499468304443),(1243,1704007),(1244,10671562887),(1245,1966310),(1246,10551947470165694996494),(1247,86441775180659589822799886),(1248,1008911880251637793),(1249,896295497529737232),(1250,981894127019573334),(1251,118209782210714),(1252,11437526296992653131814),(1253,14698545357),(1254,16175136973),(1255,1108003719860527254),(1256,1085492868750647495),(1257,10551974489564368805902),(1258,14362820694),(1259,2629947),(1260,1445688469694595114),(1261,309514328670813196232205615135),(1262,8154325639884241059904),(1263,1108012517228732566),(1264,9224398981279572533402),(1265,16778977463),(1266,1121528813870096557),(1267,86441553801710807428620317),(1268,123709018415257),(1269,37782916796576829731733536),(1270,16175079640),(1271,1139513522008596634),(1272,16779108567),(1273,14429708441),(1274,963850593868234838),(1275,299610809352780439751368310816),(1276,29319845686888028321480733),(1277,1031448022679232632),(1278,132506252411081),(1279,160949132097927575430135726094),(1280,29319808793381737081315342),(1281,75264709168105747360973009),(1282,707150362641645626),(1283,29319845736440270149992480),(1284,2842939),(1285,2580767),(1286,37783211917454912755327005),(1287,614092617278932527195813699752),(1288,1008886590141939808),(1289,6862904954082770862138),(1290,11584893080700599877643),(1291,1026944424931451089),(1292,139103523578072),(1293,127008023118026),(1294,139103523578009),(1295,1139536065151606984),(1296,16980123821),(1297,139102919434394),(1298,29319845722916825407553568),(1299,3383607),(1300,36574286084320138514333728),(1301,2629943),(1302,19647073926779507122053142),(1303,968375087236792467),(1304,2810167),(1305,139105000005852),(1306,3449175),(1307,2810143),(1308,26599578080272879938953242),(1309,3088727),(1310,2547999),(1311,7896026205551691227270),(1312,1085492868750647441),(1313,9076838516396282732694),(1314,1139536064883155144),(1315,1396148323769171990),(1316,9150593984536427307062),(1317,2892119),(1318,3416445),(1319,9150593972441799458873),(1320,2434136759790973803798492227059736),(1321,12550660235),(1322,1013409981985161270),(1323,9334921798840996798588),(1324,14315123807345938333762),(1325,1121523315976634537),(1326,139105000005820),(1327,9334975834338937225364),(1328,188574029463602),(1329,16980558011),(1330,1112510068937711763),(1331,87421711753363),(1332,102815008759955),(1333,9335178507319298637978),(1334,9076784491345178968211),(1335,7932924192900087103622),(1336,2213875032013177929754),(1337,50478224155869445255217178),(1338,1414163272303042586),(1339,16980558043),(1340,120407194779795),(1341,9335137994166656278737),(1342,3416411),(1343,2842967),(1344,14430109897),(1345,1558296054712688666),(1346,9187564041576107057297),(1347,139104395854029),(1348,9076883578782177681577),(1349,1843405),(1350,12953510041),(1351,8412728724089906725062),(1352,1112509519048122522),(1353,14564327625),(1354,75565981279710533945278598),(1355,16107421726),(1356,127005875364010),(1357,9335178535360402260172),(1358,1134992872366907451),(1359,8486340029205837258813),(1360,12482723887),(1361,12483674170),(1362,1134992875118403645),(1363,45640528773177699329105946),(1364,74356907868114624007340185),(1365,12550791307),(1366,1085495068847669447),(1367,1121523315976364201),(1368,9076770979996406825107),(1369,69823878608786598065922194),(1370,9150670557827942875304),(1371,1966183),(1372,86446239585456102966550550),(1373,869295343262244911),(1374,9076640358562769608851),(1375,16175014089),(1376,1425521),(1377,27808651550416138681237526),(1378,15033172015),(1379,15033811040),(1380,1135030266030686301),(1381,1080987070167130256),(1383,1116994424628682904),(1384,11806208971939372072977),(1385,35062206468091818094813210),(1386,14631354506),(1387,1116998273120780461),(1388,1711436585998450748),(1389,1715907196183052320),(1390,37783211921949166198521888),(1391,227808473500905415388657041433),(1392,3039543),(1393,9298010295746184970396),(1394,1855549573910167608),(1395,1622097),(1396,138554371571884),(1397,1126002723596443802),(1398,1112491924714332314),(1399,4612231016111217016920),(1400,12550791341),(1401,114360820408465),(1402,19647258443769736931311642),(1403,27505460738705563997962269),(1404,9076811512942943707286),(1405,2028404384168011861222355525255174),(1406,1693481561117065272),(1407,1693419986251063352),(1408,11806461178466844147744),(1409,1135043456143368222),(1410,977373487780929670),(1411,135797739929686),(1412,1116998267818156087),(1413,14698143901),(1414,11843201539279130345503),(1415,13959880839),(1416,1666400589724663858),(1417,64684283546847403920375894),(1418,1040455771153162409),(1419,4990044759108075033841701747089430),(1420,1396148323836420118),(1421,1445687919737495574),(1422,37781330205429911982964758),(1423,1441255788969918496),(1424,1116976274834137143),(1425,19647258443764787920977935),(1426,1121523315305160857),(1427,132505581207753),(1428,1589837195895308344),(1429,11744403495),(1430,6957492967278382196123699555794976),(1431,7084261359569871495198),(1432,1112512261316673590),(1433,9335079442422691348680),(1434,136355885293748),(1435,1085494518957400233),(1436,1540281106246066246),(1437,1139548157295632477),(1438,990912328639144083),(1439,14698463371),(1440,12685009069),(1441,134704537428114),(1442,16174883014),(1443,123709756670109),(1444,135805324288208),(1445,76171477306280015704719528),(1446,1026944424797110425),(1447,132506252443864),(1448,13873036977466138828856),(1449,9335178535359059861691),(1450,1116998270905163831),(1451,74357350635025433552846998),(1452,1108009217821319318),(1453,15503909066),(1454,27506309415048039130251290),(1455,7084252354570109820987),(1456,11476918411),(1457,3394610784962370650134),(1458,1026942225639637192),(1459,74357350617011035043405974),(1460,6899902026121131114550),(1461,1026944424662982860),(1462,1108010867088343175),(1463,1121521666642092236),(1464,125359158403280),(1465,9298280544712934490313),(1466,1026944424931451080),(1467,16510574779),(1468,13872496542762007986201),(1469,13872514559909296537625),(1470,810742502202261534),(1471,132506252296390),(1472,1022417731398590602),(1473,1581237),(1474,9298280544712330510548),(1475,15101264077),(1476,1117016417008984216),(1477,10671579283),(1478,1302675),(1479,1135030815786868892),(1480,135805324288175),(1481,119311374639250),(1482,1121531563521802409),(1483,29319808829440772280672285),(1484,29319808829410534100279318),(1485,1126020317460406426),(1486,10551929440923711389721),(1487,810742502202245148),(1488,309504657042854804172140847118),(1489,123709823754385),(1490,1108012515953549478),(1491,1139544860909068461),(1492,16926990841650492131688462),(1493,11806479192865420607517),(1494,136905372786896),(1495,1544788004408262688),(1496,29319698144468883111936022),(1497,1121530463204991160),(1498,1026944424662892697),(1499,16174096465),(1500,113647919311233919278915609),(1501,32039338462675541940060166),(1502,29319698112917294823981070),(1503,10551803340134145040406),(1504,12953428125),(1505,5756068777307792465944),(1506,127008023134358),(1507,13959913611),(1508,29319845736440270149648410),(1509,29319661219450040407744537),(1510,1544765462205054998),(1511,1292563883072307222),(1512,16926990841650492131721238),(1513,8412728728487953268889),(1514,139101174431901),(1515,106115422945437),(1516,1121521666642092241),(1517,833250053837693068),(1518,111611101757579),(1519,15503581319),(1520,13556654151),(1521,66499000716595771439530130),(1522,1581113),(1523,15637946537),(1524,1139543211977171160),(1525,1544764912113598486),(1526,1121520017039089872),(1527,1562802403186180128),(1528,10551929453568162258970),(1529,13624402059),(1530,10588976081698453446681),(1531,123708816728209),(1532,138554975666362),(1533,139104932995265),(1534,1108012517094252679),(1535,1121530463808970968),(1536,12765561280205473407007),(1537,29319845722928921377816598),(1538,36574286156395326617550880),(1539,9187582063123053093072),(1540,619036216227430331883967365259),(1541,11437373169657520209951),(1542,73752592536779443454320793),(1543,1697892797673570336),(1544,13288857739),(1545,16174997705),(1546,12953518141),(1547,15101239504),(1548,9224241334399142174874),(1549,1585381974309797920),(1550,127008761372838),(1551,9335174030110903369933),(1552,981886983818403975),(1553,12952510521),(1554,11437508292489815449622),(1555,4612231004015582208029),(1556,27808651554922487624187926),(1557,36573400654127492019470361),(1558,1670886045396910106),(1559,16779256039),(1560,1040433780853498025),(1561,7969817698090674757768),(1562,1292583676697788442),(1563,76171514222277364228300984),(1564,69521278372141998068555976),(1565,8486484176286864998600),(1566,1139531116543705242),(1567,17833722122367609568706582),(1568,136904701657289),(1569,9335178535359059812509),(1570,12618009843415447429145),(1571,16779108535),(1572,2271889873848535090615370251567138),(1573,1666395640714379335),(1574,1589839396059447356),(1575,931024605758134528723592339478),(1576,4381495706021261461097490666356870),(1577,10551929440373620023313),(1578,16175079644),(1579,37783396411922746716946464),(1580,12953542829),(1581,626473226929687871399392805064),(1582,76473745632148873740386504),(1583,12765709898994048819229),(1584,9335178537559157080276),(1585,3039579),(1586,1108012517093613607),(1587,931039717331005828323848421448),(1588,1139536064882999453),(1589,9335178537559157080281),(1590,11806461196059701379097),(1591,1108013067185471623),(1592,16980123805),(1593,9076779987745552105670),(1594,9076883578784056942790),(1595,1085494518957662409),(1596,127008090284179),(1597,76171514222283411609288884),(1598,15906381997),(1599,61479147827040502342054075154961858594),(1600,14757656497436332810258),(1601,11745321099),(1602,16779255991),(1603,132506990485703),(1604,16175169737),(1605,37783211944479808718897181),(1606,76471679385112646035685406),(1607,127008022683795),(1608,16643981425),(1609,1715924790516842528),(1610,12282224793),(1611,14905428604010761609222),(1612,74962477695182193261084838),(1613,702640713217089569),(1614,9224214310052061986962),(1615,29319845686869884500394006),(1616,9224218816400803995787),(1617,1540345427676291154),(1618,9224362949183683592394),(1619,9076626847213594861706),(1620,1085492869623152852),(1621,1040451375187288265),(1622,132506654998729),(1623,12765561280206010277917),(1624,5050916748228279694518374927663136),(1625,127558852821207),(1626,136902151209143),(1627,37782916796570231252451357),(1628,616568497394396775892963934376),(1629,9335178535360469369037),(1630,9076635854412245549202),(1631,1040433780786192519),(1632,16108011626),(1633,1121521666105204940),(1634,1121523865061097655),(1635,1121521666105114777),(1636,614092617278932528298211352774),(1637,16711688345),(1638,76171514199764864455123160),(1639,11806479192865622130720),(1640,9187586568371612352713),(1641,3615971714397513334806),(1642,11806479192865622065184),(1643,1139547610493149365),(1644,1139547609687875765),(1645,76473782304935348033396906),(1646,16779256023),(1647,9076640358011872919699),(1648,116009685147786),(1649,74960116241692341310070841),(1650,1108004270018576519),(1651,5111736738428660559922571579678752),(1652,1121523865061089449),(1653,15503909072),(1654,5050916748228279694518374927654944),(1655,132506655072457),(1656,9224218816400803971211),(1657,9335178535360200933549),(1658,10551785325185745502233),(1659,1932097572362125344),(1660,14698143883),(1661,9187586568370605449369),(1662,95118293082248),(1663,9335178535360469106861),(1664,14020088505352482938909),(1665,136904835448878),(1666,76473782561670216829051089),(1667,1126023616599343309),(1668,1704011),(1669,1103507267192979656),(1670,9224218816399394660499),(1671,931027628072796158036596424736),(1672,111833571243067840584908898),(1673,1433643),(1674,1126020867820273869),(1675,12987052816778589241376),(1676,614471),(1677,1558296054712647751),(1678,13023815697238346883154),(1679,14057504466034205032536),(1680,10551929453568162258958),(1681,1121528813870399703),(1682,1116992771535577142),(1683,4464548965583463874585),(1684,9335178537559492624589),(1685,106398090135931332912742422),(1686,132506654998697),(1687,123615100291544634567647238),(1688,114859759342597481028821024),(1689,117269494144196338226946082),(1690,37782289463144991374442527),(1691,1026944424931295389),(1692,8412728726288929980573),(1693,15436529718),(1694,15101296785),(1695,1666400589724794962),(1696,16107618358),(1697,12953395353),(1698,130306088214726),(1699,29319808829438021958082586),(1700,13624533131),(1701,139101174407321),(1702,1112517216568729770),(1703,14020088512499308568635),(1704,57491260978446982670728657867993333766),(1705,100067235995702),(1706,1693422187489067096),(1707,981904030141407378),(1708,11585037204685372932122),(1709,1589820702147141702),(1710,120407194804371),(1711,1932094273827299398),(1712,137454457249959),(1713,12214255663),(1714,12215238710),(1715,13872496542762008059929),(1716,123709823565878),(1717,106115020071065),(1718,123709018259510),(1719,1026944420635943057),(1720,990894734506696851),(1721,9335043396029929128083),(1722,1112516116586635318),(1723,7121294492848293650486),(1724,990895282651816076),(1725,1049465169229701254),(1726,127005338452137),(1727,9224218816400804126867),(1728,66498447057536491931697290),(1729,1589820702147141654),(1730,869296444452053046),(1731,10551947455322220896270),(1732,1040456872476901575),(1733,76473081513328474905436314),(1734,135255433986214),(1735,711654512695975969),(1736,9335079442422691332250),(1737,5829873757557927419934),(1738,132504708784326),(1739,5050929127934261315144297748938774),(1740,9076770979995400331402),(1741,1117025214578606253),(1742,120410952949907),(1743,67707778714526292569571424),(1744,98416425255046),(1745,8486340043504388104326),(1746,9224214310052397531275),(1747,1040432681274695830),(1748,8080619775119255486618),(1749,96217066455174),(1750,1108010867088416903),(1751,13960077451),(1752,8523413693779313803398),(1753,1396148323836420134),(1754,8043465016613079097377),(1755,118210050646163),(1756,131957301805227),(1757,8523422700980582056135),(1758,13651113082135461191735),(1759,135255299907686),(1760,74962477663656445375479958),(1761,986391685037899935),(1762,135254360268950),(1763,96718677547955175890878481),(1764,824246153117778006),(1765,121510397894802),(1766,9224358442834471370898),(1767,963870386017198219),(1768,103371422700298189270614038),(1769,1974473),(1770,9187586566722344992934),(1771,1085493968396435590),(1772,1026944424931369117),(1773,1026944424058880145),(1774,1139547610225058009),(1775,9335092958170382573767),(1776,135255433724039),(1777,121510666264714),(1778,1035947225669755014),(1779,10671595659),(1780,136905372827849),(1781,12617969311018801094687),(1782,716156463526002742),(1783,990912328639144093),(1784,8855274911783164182555),(1785,12987070831177165439005),(1786,26296202859679909463449614),(1787,11208482951),(1788,986391134678106271),(1789,1026919682832433320),(1790,842269349062525062),(1791,6899893027718842007582),(1792,9335169523759611076788),(1793,864790096045736000),(1794,138554640236716),(1795,7084391984856363483200),(1796,6457072077562394525726),(1797,1139547061341700269),(1798,1126002722925289626),(1799,1135026963334570077),(1800,8264857502583775559738),(1801,138004280434854),(1802,8265123232005697019962),(1803,118208171581587),(1804,118208171556999),(1805,8080642281020750913695),(1806,9187519004480523149459),(1807,8412683687543608770707),(1808,106115422945461),(1809,9335151511560124850348),(1810,12416573609),(1811,995390085313699978),(1812,127558852591782),(1813,1135028616763613340),(1814,16711688361),(1815,11342503982),(1816,6899893027718170820638),(1817,1026944424327389329),(1818,11745288327),(1819,824250551633797150),(1820,7969898747490334834833),(1821,708167595791306957865349406752),(1822,1085494519091962057),(1823,136905372827879),(1824,1139547610761617589),(1825,15101149329),(1826,9335151509361906786461),(1827,136905372598441),(1828,15436333086),(1829,76473782561672965943689425),(1830,9150422813659485626426),(1831,1130522268155568263),(1832,10603585566),(1833,9335174027362191507637),(1834,1117024664621293736),(1836,1117015863091470423),(1837,1117015867252736089),(1838,12953510057),(1839,986380138286637190),(1840,1558295504688332826),(1841,6752183951195412414550),(1842,1008889886528970839),(1843,7121294485151041167390),(1844,1085492869622997145),(1845,9187347845151808798750),(1846,15637799081),(1847,7932888169051206008966),(1848,8486484176286260478086),(1849,138555177181353),(1850,918845935957803149),(1851,1026944424864325847),(1852,1026944424528707788),(1853,11806461178467179749408),(1854,9335156008563756302517),(1855,1777865),(1856,9298167906338033598497),(1857,29319808829440772549115933),(1858,9150454358654328348824),(1859,128106460790951),(1860,130305752514731),(1861,1040432681274720431),(1862,1974501),(1863,100615985537171),(1864,1035945573516140678),(1865,62871484833978003927744538),(1866,7084252339176946802713),(1867,100615985512601),(1868,1108012517295931590),(1869,824254949747777674),(1870,9187586561771723751605),(1871,7121271967152904314910),(1872,1116991675178483832),(1873,1067447680156934282),(1874,136355079913647),(1875,8412584596256037658792),(1876,76473782579687361432944813),(1877,8117553796212875042955),(1878,1026919682631073959),(1879,1135039055613829232),(1880,74357350617011035043365014),(1881,12618117932005862875158),(1882,15503646895),(1883,1139513522210095258),(1884,6752224486891466080280),(1885,810742502202212376),(1886,1139544860909068476),(1887,98967590600810),(1888,1026919682631098536),(1889,80273610948655),(1890,9076635854963142344851),(1891,1884207),(1892,1884334),(1893,981870484633411611),(1894,15436562490),(1895,98967590600751),(1896,98967590600807),(1897,3039519),(1898,1139536065151566024),(1899,1139516821147631786),(1901,1085466477988249768),(1902,963853886832238615),(1903,9150404801458388541468),(1904,126454038126616),(1905,7121276478999808507951),(1906,564568365803622983227350941789),(1907,14631157850),(1908,1008905284121591904),(1909,702645114417979425),(1910,102266326843530),(1911,102266326843527),(1912,711654509138894875),(1913,6862891406993494630427),(1914,13651153631025050607666),(1915,5111706994017462670648486566035478),(1916,963870386016215063),(1917,1139548710609158337),(1918,1008885483583037465),(1919,810742502202146832),(1921,1035926881885814886),(1922,16643981359),(1923,16175136913),(1924,11437373169657520111647),(1925,10551803352778528759833),(1926,11806208974138932191257),(1927,10847144907794660253719),(1928,968367938397724810),(1929,131956428595296),(1930,16107962464),(1931,9298276025712023183453),(1932,136905708314840),(1933,138005421269208),(1934,8302030247994227081244),(1935,8486213926217247629345),(1936,8357145076113027251948350610014240),(1937,9298244508215709917355),(1938,126453636219014),(1939,846763051944345693),(1940,711652313672720417),(1941,122408351372412926619615298),(1942,123315045737123898500644930),(1943,123617129618052973334986786),(1944,6936682921528617214091),(1945,14352026281799475060742),(1946,132506654679185),(1947,1108012516423426198),(1948,14698545291),(1949,16107405340),(1950,1121530463808970936),(1951,9187586568371209437337),(1952,9298280541963551563947),(1953,132506722246801),(1954,1950091078002991142),(1955,10670530583),(1956,963817603619627039),(1957,1359918),(1958,188022327369750),(1959,1414226494288781338),(1960,963876433666711638),(1961,1392686),(1962,11745443879),(1963,136905372786913),(1964,14362222678),(1965,1026944424662933657),(1966,11409866798),(1967,1026944424864219289),(1968,9335137998564904116443),(1969,15436791894),(1970,11806208971938969419793),(1971,1425515),(1972,1026944424864317652),(1973,12765583798204147130397),(1974,26296202859679909463449626),(1975,131956025942106),(1976,12987052816778924843040),(1977,131951999410206),(1978,12885426223),(1979,100067639189653),(1980,37782510941183411803652118),(1981,6715326495140123959319),(1982,103372308143962049745707030),(1983,139104395853997),(1984,139104395567249),(1985,9150404794861318774800),(1986,792356585258722879859044245536),(1987,9076626847211648532614),(1988,9298140877039728304144),(1989,8855419025868774957083),(1990,75566276283484032883556506),(1991,123314123386407213708361757),(1992,26296313540142702453317658),(1993,299610809352780439751368302624),(1994,1414234190803034138),(1995,710624734567775758370862268442),(1996,10551974491763392094230),(1997,206716307021912),(1998,79167991570447),(1999,95667175546895),(2000,9187586566722344911032),(2001,8043744286519219970071),(2002,215421213946507966182341214239),(2003,240186664156269352916145717279),(2004,9298239938639344410715),(2005,6863008500583537827867),(2006,8117490716677812420753),(2007,9335043392731394293913),(2008,55314186107630342338822174),(2009,113643491624268673533354039),(2010,7969952807728763314312),(2011,74357018494535870736121990),(2012,1080962878159519856),(2013,13651032017342168522807),(2014,1418702610219368508),(2015,138554640236733),(2016,1135026959979126877),(2017,16175169681),(2018,126456722620463),(2019,16617114722467984875198678134427828230),(2020,7084252339176946802719),(2021,7084252339178893434944),(2022,132506721984685),(2023,12765628834200420605963),(2024,58035339130936131205513280),(2025,6862891410292029530143),(2026,9335178537559492403373),(2027,10551803340134145040398),(2028,8264843959342521901073),(2029,16175169741),(2030,1080944184179867695),(2031,5829873742166643925022),(2032,8855301930079440609313),(2033,864774697848676383),(2034,711652310518341665),(2035,711654513232846881),(2036,1966127),(2037,9150566947541339070491),(2038,626466575771405937512113602728),(2039,7895891089862395871265),(2040,54408008319310178454085665),(2041,8486186877131357364311),(2042,10551749296938616537105),(2043,1040456872812536020),(2044,27506309415035391927640086),(2045,15503909030),(2046,8117553796213345149082),(2047,1085494517749571751),(2048,139103724593335),(2049,10200932376),(2050,8855401009271242760281),(2051,1008923974476578905),(2052,7895909108658951888924),(2053,12282224775),(2054,101717107859615),(2055,87421711728779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521491,get4 s2521491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f740db80550085 0x1d5c13d900b1576 0xf4c19a83730666 0xcd6229871084f7) (w 0x3ae21b9c27f1d45 0xbbc7bd445381ea 0x1d5e34c89de8e23 0x3f524efc3e71c79)) (q (w 0xcc416f4abb97f6 0x1d96363876485bf 0x3aa255ace8d1569 0x5b44cb4acd840e) (w 0x32e63498cb89c7b 0x2ab239ac1cb0e69 0x70c0484aad9d1a 0x18ee104863a8123))) (q (q (w 0x2aa2542c2091509 0xf9c7344aa98d3a 0xd9634c83649caf 0x2e6222fce8d08bd) (w 0x70c5004b998386 0x150634c85409403 0x3b8a260c6990981 0x9ec1e98c590442)) (q (w 0x2ce448842219d8e 0x3abc5bc427b87aa 0x39a641b8971125a 0x3b02751c39f07a1) (w 0x1fec7f64ea984f2 0x3ae60a68d468ff7 0x29143778d291cf9 0x3b3a76cc20b0d86)))) (q (q (q (w 0xf4c199832d1442 0x1c341ad42218442 0xe841e8432d8f52 0x3b8e32389449d9f) (w 0x188653e87cb0c41 0x2522780c2211589 0x379c5084f7b8c8e 0x14fe60b853e9fab)) (q (w 0x39344734fdd8b8e 0x122455f853e9c9b 0x133c2b1453f93da 0x20240e2882c9fdb) (w 0x7143fb501190da 0x2f0e5e1881aa027 0x405643c81bd10ad 0x26ae2e289ab1949))) (q (q (w 0x404a652cbb50b8d 0x32a2809cbc3037a 0x405e2e18ca98a5e 0x2b127eeca931fb9) (w 0x2a347f482210a7e 0x88419b83d28443 0x14fe7ee85c68443 0x20d27eecf4d1221)) (q (w 0x171280cc92b0a26 0x1a6c4dd501b8b12 0x407e16081f2a03b 0x2522810cc9112e1) (w 0x1a6c5074ee39dc6 0x239c28688eaa047 0x32060028c8091cf 0x25a2812ceb50599))))) (q (q (q (q (w 0x21da4b4c96f0c96 0x2d2c55a4e379c6e 0x409e10d82989697 0x8347098be71931) (w 0x26ec34d82250dee 0x21ba5f3c221059a 0x32666c7880b1fb2 0x39741668b831db5)) (q (w 0xf4416382cc9c27 0x8845f38e130412 0x253428689308443 0x214c3258854858f) (w 0x24e4325893a9263 0x3b6e80a883697cf 0x2a27ecc1bd109d 0x15cc57740a98406))) (q (q (w 0x150412384c095df 0x230a260ccb3183a 0xd6a2a0c9bb1d6a 0x40a61c790158286) (w 0x12447198b6b15f1 0x140c5c38dba95f3 0x3c0678082cc9b77 0xffc815c48908d9)) (q (w 0x8847648f01205b 0x277c1f74f018a82 0x384a817c5850b0e 0x3c04141854118b2) (w 0xcce19980a8a063 0xccc55a8c7d1c25 0xa0c110869d2062 0x3fea199c5411e02)))) (q (q (q (w 0x8847808333044a 0x20f40e887f88443 0x2522199d0131786 0x2f0e4b8892d0a1a) (w 0x24fa473c8e711ed 0x3b2c4364c7d8aea 0xb045174e139de2 0x16ae0e685aa9e03)) (q (w 0x29b2809ce5f036d 0x9dc0214a6d8206 0x3f944335031852e 0x77c40150339fc6) (w 0x241c323890aa06b 0x238c0f08824a06f 0xb04081889ea073 0x398e07e8e62913f))) (q (q (w 0x324e2b98c930da5 0x40ee18780b11979 0x3f4281ec5750f31 0x219c0e1884702c6) (w 0x288c1f74e079c0e 0xb040f84fd187ea 0x2c4a81fc37706ea 0x3d47d84b1381fa)) (q (w 0x5b40af879e9f63 0x40d681a8826a083 0x211c07a81d5104d 0x219a821c15d0372) (w 0x1a742804fc99f92 0x141c28689d5208b 0x29c589881ea08f 0x57407a88189627)))))) (q (q (q (q (q (w 0x29c7d8881ea093 0x398e731881e9f63 0x1e8423687af1835 0x412e5ae854f07e2) (w 0x343a826c6fb0862 0x1ee43d987711316 0x197432c898c9a1f 0xd4a32ccd0f0b7a)) (q (w 0x3e1c0fd81ff0232 0x2636272869d1cc6 0x20f2687cfcb11fd 0x3f267e481db039e) (w 0x21d27e5c5950ac9 0x40fa827c907039e 0x4c2828c6c50756 0x1d9a582c135160a))) (q (q (w 0x381c0b19053839e 0x414c44650559f92 0x3d3e3868f4ea0a7 0x1aac00d804d0bfd) (w 0x262c4df89850a9a 0xe041bf872d0f42 0x349c3dc87af0f66 0x17fe19381570b72)) (q (w 0x139c2de843117c1 0x29f451a87af0a9e 0x26f439387290e4a 0x241c3258908937f) (w 0x349e2ba893097c3 0x34762528d1d0b71 0x11aa82bcaab1d91 0x227c4c6505980be)))) (q (q (q (w 0x41442ba8852a0b7 0x24a42868ce707be 0x193c3268899122e 0x415c11082cd20b6) (w 0x19c42f3896299cf 0x1e543e486211672 0x12942dc87af0f62 0x3d8c4b485730cf6)) (q (w 0x416e2868f628c43 0x217400246218c42 0x31b407587171c7a 0x8c792903f06fa) (w 0x2ce40a58145028e 0x1dc43ca8bc904f6 0x1ee43d78799094a 0xbbc2dc8f631262))) (q (q (w 0x18845f086c51a4e 0x1884828822120ae 0x1c22002d05b20ae 0x2ab2011c9690ae6) (w 0x141c2808503095e 0xc44081869d0046 0x86c6e08a631e02 0x1a744c6810319be)) (q (w 0x26ec1108ce7000a 0x20d2002cbe720ae 0x20ca075c8771d2e 0x3ac32588751d2e) (w 0x26142de84711772 0x1e5439687af0fae 0x3ae28688c50f3a 0x37c0ab8bbb2095))))) (q (q (q (q (w 0x192c44e887701ca 0x55c8264147808a 0x51c13dc8750297 0x15c407580d30376) (w 0x3b345f08d1d094a 0x3d92075c9d50a1a 0x262c0c64147864a 0x26140ab8729133a)) (q (w 0x1c5e43b8835031b 0x192c43a818d1065 0x2f8406980fd0e2e 0x25bc7e08d4e831b) (w 0x17fc4c888348e2f 0x2f2424f84a90a02 0x25544a9889d02ae 0x15c14b44a99232))) (q (q (w 0x24c406583b70346 0x12a42ffc56d0aea 0x293438b8e0b001e 0x11fc29c85bd0f62) (w 0x192c4aa8daf08e2 0x15cc33d86228953 0x67c54f4623870a 0x3ac41ae84db06fa)) (q (w 0x300424f86290a02 0x17fc4a881571792 0x188c4b48e0b001e 0x1ebc3d8870d0f42) (w 0x11fc29c85bd0f72 0x25444b18daf08e2 0x86c71b81570952 0x1a74006818d197a)))) (q (q (q (w 0x3b244dd80eb138e 0x8845f080051d9a 0x12341978c50831b 0xa5c12d90591d82) (w 0x32f425d84d50436 0x12a607e8dc5208e 0x343258955106a 0x17fe28b85070d3a)) (q (w 0x17fc4a884a91301 0x3ac34e818d0a0e 0x1400685b10442 0xfba075c9bb1d92) (w 0x192c41a418d950e 0x324a2ffc9810953 0x2f844b4867b070a 0x265c0a588768c47))) (q (q (w 0x3c94766850d0c96 0x144ea84a501d6 0x52c4cb827a8297 0x3ac7668f25094a) (w 0x52e00289d50a1a 0x1aa42f183111a21 0x1ecc3e4898b0d4a 0x15cc33d85b90f5e)) (q (w 0x88431188f111f2 0x11fc0c6427b8206 0x382c77645e387d2 0x26ec002827b0c47) (w 0x88476480eb131a 0xe1456e427b8296 0x25a45f085730cf6 0x3c0a38bc3110442))))))) (q (q (q (q (q (q (w 0x17fc1978a9f9da2 0x86c76687171c16 0x411c058903b145e 0x2634081827b0a2e) (w 0x16c4110814b0d3a 0x26ec76480eb000a 0x33c481f400597ce 0x52e1108be081d7)) (q (w 0x1b1c006843d1811 0xc1c10d8b4a84f7 0x1d241bd831104b2 0x159479282c10156) (w 0x3ac1be89bb0296 0x315a183c0050d8e 0x3ac1be83070ada 0x9ec4b480050d8e))) (q (q (w 0x3c0a183c0051d92 0x383454f47178c96 0x31b662b896898a3 0x9741bd82bb18a1) (w 0x12cc4c682bba04e 0xdf4636856d0aca 0x1b1c1108ec901d6 0xaea183c307000a)) (q (w 0x1a7453642bb8d8e 0x29b415d898c94db 0x141108ec91ec6 0xaee183850d0a0e) (w 0x184a183c6e91ec1 0xc1a309c3ef0a72 0x184c0084c519d1a 0x34a45198f250962)))) (q (q (q (w 0x1a7413d8c510aca 0x382c07583a514ee 0x1436382bb1d92 0x10a409b40eb9376) (w 0xfbc29c866b085a 0x9ee05584b1014a 0x20d421c843d0f6e 0x3c9215dc64b12aa)) (q (w 0x20cc21c843d04f6 0x15942b382bb12a2 0x1d242b68311064e 0x25a4766838518da) (w 0x12b429c427b97c2 0x255415dc6fb08d6 0x254415d46138c96 0x68a15dc5630c26))) (q (q (w 0x184e6cd827f04fa 0x3edc05d83291d7e 0x324e37a864b106a 0x2ec19486130021) (w 0x324c4a888331f6e 0xc9c49880a90576 0x1d242b685810622 0x2f84766838518da)) (q (w 0x3ac764827b0dea 0x25a411089bb000a 0x140c2568aac84f7 0x17fc07e90471b82) (w 0x145c4ea869d204e 0x3b2413d85070a1a 0x3ac00289bb0b62 0xaee24f8ca284f7))))) (q (q (q (q (w 0x12c4194c53908d9 0x28cc309c43d1e4a 0x184a556c3f10d86 0x1ebc3ca84e707e2) (w 0x159c53b869d13aa 0x1b0c2b2849f1466 0x275455684e68c27 0x2ab624f8a770d3a)) (q (w 0x11b420e8421026d 0xc4419388350843 0x2b963e48ae49927 0xfbc6498b2d1559) (w 0x3c9405584b1014a 0x28cc2b3864b087a 0x2ab65f086c30aca 0xc4419384211065))) (q (q (w 0x2941f782bb165a 0x10f479280ab0962 0x184c2de8471155a 0x1a744ea850d17c2) (w 0x28cc2b3856514ee 0x3ac1108d290d86 0x144dd827b0d86 0x50c0dd8e368577)) (q (w 0x37ec17680b50316 0xa6410d8303060a 0x3a345228c890dc6 0x31441c183c50622) (w 0x29dc5f08ecd1262 0x1ee439187710b2a 0x143415d856d0b72 0x382c53b869d13aa)))) (q (q (q (w 0x884075827b1d92 0x119a002c0051376 0xe5c49840eb8a72 0x31b44b48be104f7) (w 0x9ec4b442bb9c1e 0x8840b382ba84f7 0x18845f342bb800a 0xc440118be68607)) (q (w 0xaec181898d1e02 0x320c00240238442 0x2c4c82242bb9d92 0x141c00282bb0606) (w 0xaee01185170a1a 0x2bc25e8c831cc5 0x8c28685170576 0x3472011cec9000a))) (q (q (w 0x27545f389690ae6 0x8c36489e30046 0x14344f189d48577 0x8e01186c90576) (w 0xaee0bb81791e49 0x16c181cec71ea5 0x19ec54e8c8a8843 0x25a47668be11262)) (q (w 0xaec2108f2502ca 0x2b741888aa88c27 0x17fc33d83850b02 0x25a47668be11262) (w 0x275428b85b102d2 0x3c9428382210a1a 0x141c28689d514da 0x88401182bb0c26)))))) (q (q (q (q (q (w 0xe3c62b4023800a 0x1a7468e8f628bff 0x2f9c49886f70aea 0x1479286c502ce) (w 0x12947b146138046 0x1bdc2ba869d1792 0x58c3628be71262 0x8c002813d0c26)) (q (w 0x1b144f18f628c27 0xaec309850d0046 0x10840c042bb800a 0x3c92309c2bb000a) (w 0x184e002861302ba 0x1430984210305 0x188c16641838576 0x60c00684219d8e))) (q (q (w 0x60e15d80231376 0x8a309c05d0df5 0xaec76382cd0c46 0x1600286131376) (w 0x8c002869d14ed 0x7843fa40058306 0x193c827402383c6 0x88416681b70307)) (q (w 0x76c82042bb800a 0x4122310ce0702e2 0x410c0dc81db03c2 0x7847d881b88c47) (w 0x2e2c31181a7111a 0xaec11080050c47 0x3f240b390548577 0xaec0c182cc8dc7)))) (q (q (q (w 0x3f2a0c1c0050442 0x10e42b142bb8d86 0x52c0e78e48931b 0x200a0a5c005036e) (w 0x29b664d884703b2 0x22a554cc8320a5 0x140431a89d1025e 0x18d634e8a2f0a0a)) (q (w 0x22c4e8c03b080d 0x2704819848d08da 0x17743334aad8b62 0x141431a830f0b9e) (w 0x29c0578aad0d3a 0x40cc4e08aa9015a 0x16c4110814b0c46 0x164dd8183000a))) (q (q (w 0x1c7a0a5c48d08d9 0x129c7e34183800a 0x14162468f38894f 0x1d841e289a706b5) (w 0x10e45b746238ede 0x8a61148de08c6b 0x6ea333c6c31a51 0x5e460449a782e6)) (q (w 0x387c5ab4aa9801a 0x3d41a94aad96b2 0x7bc0f98f87061e 0x6320f9c1ff03f6) (w 0x19aa0c6c51b0a42 0x12240c643538bb6 0x148674c8cc8831b 0x30722edc69b03e5))))) (q (q (q (q (w 0xffc63c8d9903ea 0x2cb62598b3c9627 0x148c5b5845b18d5 0x2c5658a8c3096af) (w 0x2daa56dcadb0da1 0x10f45544b598872 0x1c46388888e9553 0x6e2447c1d70fe9)) (q (w 0x386c1bd4c09820e 0x74c0ee87f686f7 0x223e44788189863 0x1fa2636c007087d) (w 0xff427f47e9872e 0x98c10085f098f3 0x39cc65c4c8b8532 0x326e5b58a189927))) (q (q (w 0x328e5c681130371 0xf4c1e88acf15c5 0x2b8e4ac83ee959f 0x232a447cc31111d) (w 0xc7c41a4c3196aa 0x72c0e087f6997b 0x337e0ab854a9993 0x21ba673c9850f46)) (q (w 0x33c6794882f1dfa 0x34464a381cf1211 0x204268ec1cf11fd 0x34744364d2783c6) (w 0x344668888769a3b 0x21326a7c3ad0dc9 0x219a6d7c86d0382 0x37064238827037a)))) (q (q (q (w 0x23fa6e2c1c71031 0x78441a4db59b6a 0x41c6d04de19212 0x383e18f8b169c1b) (w 0x202a693cd27128d 0x8e011882f03ba 0x3ba268ecd1d1265 0x18446744e1b9706)) (q (w 0x185678c861499d3 0x116622c84610111 0x2fbe0e78bef1801 0x171a6e2c1c11b89) (w 0x37844a34e1f892e 0x213c0e0886e9bc3 0x4ca71ecfc91202 0x1bfa731c0bb01e2))) (q (q (w 0x40d44804e978646 0x26d44854e998046 0x206c0e9883c936b 0x364e6c9887c9d63) (w 0x37066e08dc51d61 0x3ac642d81c1121d 0x36aa768c14519e9 0x171a77ec16702c6)) (q (w 0x89c2fd4f198a4a 0x75c3fc4405880a 0x76c4a44f29907a 0x73c43d4f6190ae) (w 0x73c4314f659296 0x33247944fb191a6 0x3ca67de835a9993 0x3d563aa8f5505f5)))))))) (q (q (q (q (q (q (q (w 0xc3c18882af15e9 0x30e2187c2251b4e 0x1224334846b08aa 0x3be4388886295eb) (w 0x11ac1a986348e23 0x28dc27746358912 0x30e65ba85c0946f 0x369e1a383411bf5)) (q (w 0x3bce0d589851de5 0x286a0bdc17b1f19 0x1b1466d4ef98872 0x36ee2688dba99b7) (w 0x2ffc7d082e50d21 0x3e36031819c8d23 0xd327dbc6c513e1 0x123c60f4fbd85ca))) (q (q (w 0x170c6dd8500891f 0x28ba60fc0fd0a4a 0x40c55842bd857a 0x2ac60858ce4945f) (w 0x1afc35e860f1a15 0x342e13f81a299cb 0x276261809d0ee9 0x130e26580930ee9)) (q (w 0x2ffa265c4b31789 0x24c0d547758d0a 0xf4a049c0d5023e 0x65404240d597b6) (w 0xe561198394832b 0x209a5edc8c511fd 0x1a6c2fd4dbb838a 0x19ec51d8b788bf7)))) (q (q (q (w 0x8342fd4b799d66 0x3f2611285fa9f8f 0x22327e5c03115a9 0xdea81ac1070202) (w 0x50c7b6437b8d8e 0xad47b6503b856a 0x410651884eca07f 0x21ea821c2e10ddd)) (q (w 0x1e8c2a750458b4e 0x33ee34b8cfa8f47 0x11ac043805906e5 0xdce0038e90810f) (w 0xdcc1304e9184c6 0x377e6ef846c86e7 0x411e1a583431d81 0x1b0437a866109b9))) (q (q (w 0x183c61d50498d7a 0x19a45d6866b0c6e 0x33463498cd09877 0x412e0a287a313cd) (w 0x330c6f28c6d08d5 0x1ad44e64c6d88da 0x36c46549cd8de6 0x9ac1ae504d904e)) (q (w 0xb4c618426b84e6 0x30c62cd8d2884e7 0x3b52694c59f0b85 0x27f476a50519c3e) (w 0x3b567128dfa93fb 0x2a1252dc20d14b5 0x2a1631c8e450d0a 0x1ae436086f52085))))) (q (q (q (q (w 0x41563308ebf0d0e 0x280a519cf1b1465 0x415e37986ef0dea 0x392e36086f51c95) (w 0x1dd42ef85391759 0x2c792477597fe 0x1a1c82dc011001e 0x198c35c86391c8e)) (q (w 0x18e482d505d86a6 0x19a482e861106a6 0x418614c8ec8a0bf 0x1af41988611045e) (w 0x417682e905f0d0e 0x298c831c2630605 0x3af282fd05f040e 0x1c82f5065948a))) (q (q (w 0x1a5461d505da0ba 0x447924c3ba0ba 0x30ee3ba8c3aa0bb 0x418a82fcde918b9) (w 0x391c1a9800b19b2 0x12c427150638c72 0x41740ffc2e703fe 0x1a1475e8e4720c6)) (q (w 0x11ac1f78a45087a 0xd4c4e5905f0c72 0x30ee3ba8c3b0c5e 0x3af64a2864b128d) (w 0x41763b787b50b76 0x415282fc3c517c1 0x1c5e31c86e90e2e 0x5ea82ac3b9153d)))) (q (q (q (w 0xeec3628e8d18ba 0x340a0bdc47f090a 0x9d433282971d8e 0x30ec38b905502f6) (w 0x20fc427417b8eea 0x24c21ddc90111d6 0x3b3482f8be10706 0x1b14824905d0622)) (q (w 0x18e429c84dd0d0a 0x270424284710412 0x1c5e54f848d0912 0x14e4634868520ad) (w 0x3c6c52e4c5d890a 0x30ec0bd871718ba 0x3894764417b8eea 0x1a1430886c10e2f))) (q (q (w 0x30ec0bd82050a72 0x3a44181417b8eea 0x1b0677988e88c23 0xe9435e86950c21) (w 0x81c343861185c2 0x1b0655c86c09e37 0x1b047208aed1405 0x1cb43438c9f027a)) (q (w 0x2ae623885bb0f72 0x34c388869516cd 0x2bb455c8ebc95db 0x412426883430662) (w 0x3c6c62e906520ae 0x82c34385a70a72 0x2704242817b040e 0x30ec3ba848d0912)))))) (q (q (q (q (q (w 0x177e2ef87ea82f7 0xd323f5ce4b0d79 0x417a1a6c2e10e2e 0xea436087250ed2) (w 0xd341a590551dca 0xd36170831106fa 0x3b94360c2750605 0x1a543884ab9a0aa)) (q (w 0xd3455c8b950696 0x3f7a1a5c2e11382 0x4114437886d0772 0x37ea1a5c6a10696) (w 0x2e9c76382cd0e2e 0xb8424684890696 0x15b42ef90570fd6 0x3b1c5a08d028697))) (q (q (w 0x1a5c67486b9153e 0x415c3f582e10696 0x15b4519856d0bbe 0x5ee61d877502f6) (w 0x1aec746861120b5 0xd2e36086e90dce 0xd360038613036d 0xd3412185f115a9)) (q (w 0x177c52290490532 0x121464286f70d2a 0x280c34a83728be3 0x17c42ef84dd19fe) (w 0x3a34242834b0606 0xdce2ef90568697 0x1abc37586391da9 0x177c3f582e10dee)))) (q (q (q (w 0x3a341a583731d92 0x3a1c0038ad48697 0x177c35c82991af6 0x1b0c37a8ec7059a) (w 0x403414c43738696 0xd2c37a86bd1d92 0x30ec0bd85df06e6 0x71c516434b8eea)) (q (w 0x1d1412b437381ae 0x9a40298445086e 0xd7c1ad8cdf0a9e 0x1f443e7870d0f4e) (w 0x22a12bc1570cee 0x350c7534445806a 0xcdc110448587a2 0x17c6010833787a6))) (q (q (w 0x26e4308ca5313e9 0x20aa357c86b14d2 0x6dc43546bb951a 0xf441cf884b037a) (w 0x22441e983451056 0x1b062f88c591706 0x1b040b880750105 0x6f4491886b1712)) (q (w 0x924425882b03aa 0xf441e9839f068a 0x31645c188911c5a 0x1abc41540758be2) (w 0x23f44ea81d30382 0x16747d645f180ea 0x1b067a4886a8d5f 0x1c5e03a88fd036e))))) (q (q (q (q (w 0x1c5c47e815f0d81 0x1d44ea85f11096 0x7647a8884a80eb 0x3fbc40381e311fa) (w 0x2f5a2f8c0751246 0x884010839f025a 0x2ed478e85c508ba 0x6142f889270a6e)) (q (w 0x171c6ec85c2825b 0x72c47e812d0d83 0x201c49389b910d6 0x21aa096c5f100ea) (w 0x4b442581bf1372 0x882096c075100e 0x37240dc4221996a 0x212c43588ad0042))) (q (q (w 0x4b441581d1038a 0x4b603a8807000e 0x1e4c42581d10d75 0x88403a88071cba) (w 0x20ac53486108443 0x212c0df81d110d6 0x88401083d1073e 0x4b60968075100e)) (q (w 0x88672b8d37202d 0x72c42588ad10d5 0x4b44ea88fd03ae 0x16e203ac075100e) (w 0x26240d6412d8ae6 0x33e26f80ce8be3 0x1afa308c2e11d39 0xbea35dc6b91f7a)))) (q (q (q (w 0x10e46c447178512 0x1d164d7846b08da 0x287c3bac5351c3d 0x15d42a6479383ee) (w 0x201e113829a8fd7 0x2244415c21f0531 0x22464ef8a1e9097 0x248e2378d610531)) (q (w 0x248a4c4cecf0041 0x2bac17286ef066a 0x1b1456b884b074a 0x30c17643358042) (w 0x212c1d282bf0d16 0x19ac33285390c72 0x249c11385ed13ea 0x298c19a82991556))) (q (q (w 0x847ac892d0d42 0x12245a488ce8187 0x30e4c480c2866b 0x3d8a11ec23d1891) (w 0x8436283210186 0xc861038e048187 0x18141908af11095 0x24b40618021125e)) (q (w 0x17b437b43219eb2 0x173c14c45ed8532 0x17b436385cf95aa 0x24b4702825d0d42) (w 0xa5c01082591eb2 0x14647b180c30642 0x30e3bc874a8043 0xc8636a861d0a99))))))) (q (q (q (q (q (q (w 0xa5a28ccb291be5 0x1a8c6de45ed9e46 0x1d540738deb1632 0x1e943e68a350f52) (w 0x142c3bf474b894a 0x1f5c5dc47798a12 0x15662ac81b68f4b 0x106a3e6cb6b169d)) (q (w 0x156637a88d70ab2 0x16f2425cb69036d 0xa7a491c50f1b06 0xa7e46d8299044e) (w 0x11ac14b805f1915 0x2d84645492788da 0x24be14f884b052e 0x10fc72f855914c9))) (q (q (w 0x114402f88850532 0x212c493892f08de 0x1faa14fc297053e 0x117c2e24559829a) (w 0x212e37a89e08fd7 0x5c13682d715f5 0xf24049811f0476 0x3a5a11dc1af0242)) (q (w 0xf1c1e282a3054e 0x11cc23b8a5885af 0x11de29985c688e7 0x20fa493c69b1485) (w 0x8944dd492f8382 0xce47dc49898532 0x8ec1e2432f865e 0xce64bf83c48477)))) (q (q (q (w 0x1bda4bfc3010529 0x31ec66249f5a03a 0x40c08587889407 0x28b62528bf48217) (w 0x21b2519cdaf11fd 0x290e59c84ed1f46 0x299647b831b11c5 0x2a3648681c110b1)) (q (w 0x2a7e49e815711e9 0x2d6a55ccfe31201 0x1a4c7d04ad79a92 0x9f4374864295db) (w 0x293430f83588dd3 0xf34527461f8eba 0x282c8144b498622 0x2e2615a8f0b16d3))) (q (q (w 0x13b45caca311631 0x144c5dcc0db174f 0x1c6bd829897af 0x209406d892297eb) (w 0x7e261dc8e911d6 0xd5c1e24c4986fe 0x8ce119823905ee 0x3cda1abc0a71a19)) (q (w 0xeac1e84c5d8d32 0x4d42158b6498f7 0x58c0cd442b8262 0x322e0e58ff496cb) (w 0x280a22fc97708bd 0xdb414d4a038d2e 0x2984275436d8dee 0x32d60e38ab894c3))))) (q (q (q (q (w 0x3316819882f10de 0x258a674c50f0fe9 0xc04327864d1f8e 0xb3267fd01f005e) (w 0x1a5c1808cff06da 0x33fe22b8e7486db 0x1d1a681cddd1431 0x23f23a3c17f17b2)) (q (w 0x1cec76448fd97b6 0x8346ea830106da 0x2522180c3010d2e 0xc04461473ba00a) (w 0xdb412e897e8603 0x25fe27a840686db 0x22e2180c36d0601 0x191c4a8436d9082))) (q (q (w 0x12942b98ce69083 0x2f6e2868df29173 0x136455f84950a79 0x3a3479e8aed175a) (w 0x343606d84ec892b 0x369c1e64d618a1e 0x360e14b8ea704b2 0x184a6c4cc83036d)) (q (w 0x3792309c05b1532 0x114423644f589ea 0x2da45df445188de 0x171473f8a1e96d3) (w 0x369e24483531432 0xd6c66f866f0da5 0x1c9c3ae8a7d149a 0x1b4e2b989bd02ae)))) (q (q (q (w 0x3452180c3010619 0x5d41bd430d8b22 0x19041038cda86f7 0x262c7d94cdb9b72) (w 0xf9434290649a2b 0x1a5c18083089b5f 0xf942568d908603 0x1836349860c9bb3)) (q (w 0x26aa395c6950e55 0x170c80d84d916ae 0x26ae661834a89b3 0x25b25abc3570375) (w 0x17747544ddd8a1a 0x219c0df88029be7 0x1eda720ccc9108e 0x3574725c9b919f2))) (q (q (w 0x101634c84049cbb 0x2d4a558c69d1561 0x2fec1a54b538d8a 0x11de24184769ceb) (w 0x227a65ac1191969 0x1644333489f8012 0x3a5e12d82968ccf 0xc32517c69d145d)) (q (w 0xfb46d7430d8d86 0x1a4634986909b5f 0x376222fce8d08bd 0x297426e4dd987da) (w 0x297634c8c1e89bb 0x8f20f4c1e90e81 0xc7c5eb423d8ba6 0x18f666d863c8e83)))))) (q (q (q (q (q (w 0x7fa4e6c6371399 0xf6404e41ff85d2 0x290e2728a42813b 0x40c2253c3d9094d) (w 0xbc27a4bd78402 0x16350800489eb 0x2c4a554c6c71551 0x1c3094b138d32)) (q (w 0xc3e34d830e8c27 0x1ec15089830359 0x260e0b081b48543 0x218a60fc50d1329) (w 0x27dc4374b2f965e 0x3fdc6cc49f790ce 0x36c460e83ff000e 0x25e43b9846a99b7))) (q (q (w 0x145c0ea8c568ee7 0x5344274d998b02 0x3a9e5a083d09d3b 0x1bb61d086ed0ff5) (w 0x1fee4368ef510f5 0x3c9a754c1bf1099 0x3b562a78549027a 0x23aa316c62d196d)) (q (w 0x3f644174cb7a072 0x2bc41664ee59fce 0x33ce67986ea9e17 0x21ea78dcf651219) (w 0x29944644b2f965e 0x242c18d897094cb 0xc6c6674f1d91ba 0x398e4c88e629e47)))) (q (q (q (w 0x2a74422839711f1 0x26861c289a09e4f 0x376a79bc48908d5 0x41625c7cb8f0916) (w 0x5bc4464ddb8912 0x26942dd4f4982e6 0x3d46322890a934b 0x6dc0dc8e351e91)) (q (w 0xbf451884ee9e93 0x320c01881f09eb3 0x3d727b2c2970532 0x27a10ac20f042a) (w 0x25dc460403f807e 0x75c405409f89ae 0x2306536884f1202 0x7a2536c52b0a01))) (q (q (w 0xd6c1ac804f04ce 0xca61fa832884cf 0xc7407480e115f5 0xe841d58dc081c3) (w 0x27860b589e095f7 0x67c1ba84e10199 0x3340b18e30819b 0x33146e0859f1886)) (q (w 0x3363628afb07a2 0x22a7d0c8731439 0xd5c6b9813312ee 0xeac36288730176) (w 0xe471e8e311f47 0x3343dd80cd1f42 0x381454b40cd8402 0x191c43c4fa18496))))) (q (q (q (q (w 0x39b410f85ed10ea 0x390a066c0cd0532 0x28c35785ed887e 0x3443989e106ea) (w 0x28e1e88dc102c6 0x28c3638bf70bd9 0x28e00683d11b82 0x2df22f6c3d11989)) (q (w 0xe6c1ce83d31f42 0xe9c10f8e488d5f 0x2bec3578dc10532 0x1d9c05185ec8d5f) (w 0x1abc7248bdf1556 0xdc416e819a8147 0x59e0b3825d00c6 0xf441cd839d16f9))) (q (q (w 0x1dd417843719a86 0xbc6721874303ee 0x390c5788cff0111 0x28c1b88e3d0916) (w 0x33610180cc86e3 0xe7677e8bdf1c91 0x1b415f8e090855 0x66c1ba8aeb033e)) (q (w 0x28c43980c5073a 0x3341b883a71942 0x2d921cec0cd1bfe 0x2df4718806b0176) (w 0x3f0c7b945ed874e 0x81c43b8d710c86 0xdbc4bb819e8c87 0x111471a82970266)))) (q (q (q (w 0x21cc3218767006a 0xe742f68167018a 0x3341b883a70146 0x3e8c788811682cf) (w 0xec71c8c33088a 0x1684634845f1482 0x11121cec0c510e6 0x35cc34587671482)) (q (w 0x2a5c14b839d1886 0x1b146508873018a 0xd467e40c5874e 0x3145be8d7f0ece) (w 0xe9c0b386c51942 0x28e05180cd06e2 0x3165fb848b1cf1 0x2eaa066c6351871))) (q (q (w 0x59e433883d1b82 0xdc6302809f1999 0xe764398a1f152e 0x219c40d832702cd) (w 0xe9e4398a5c82cf 0x18940f680c303d5 0x152c2a486710136 0x21b425287fb184e)) (q (w 0xe9c435409b90f6 0xbbc2f083230136 0x2b643f387c90f42 0xcdc433839710f6) (w 0x33247a188788137 0xf0c1e285fd0cb6 0x262c0b3809b0d4e 0x2b643f887ed0ee2))))))))) (q (q (q (q (q (q (q (q (w 0xcdc43383971606 0xe7443d887d107a 0x34dc50f8b750ada 0x282453a409b90e6) (w 0x59e29b87428187 0x27b20f5ccc91b82 0x262c58186a90a0e 0x21ec2b68ad90fda)) (q (w 0x287c43e8a9706e2 0xf4c59741ed90e6 0x1294453439d8622 0xe5c1e88866874f) (w 0xdc41ce81ed06fa 0x287c43e809b152e 0x39244398d37107a 0x1a5c19e8f3e8137))) (q (q (w 0x287c4208ae283db 0x20ca1cec59b0b2e 0x107c46744a98952 0x26ec2448353143e) (w 0x11b22f6d02b06a7 0x17b41a9839d0906 0x2ed401f8a1e86a7 0x167c1018205068a)) (q (w 0x23ca01fc59b0b2e 0x25b21cec8f50c8a 0x17b648488db1602 0x190e09c82e30265) (w 0x196e0a28ef11089 0x287a357c905143d 0x23a23f6c59f10a2 0x215232dcecb0cb6)))) (q (q (q (w 0x22a3fdc811037e 0x30d40d5403d807a 0x21ae24d8bd29083 0x1d7458c8c2314e9) (w 0x233e39487510e4e 0x2786416831911fd 0x282647f81cb1011 0x20b252ecfab11a1)) (q (w 0x248447f893f1ace 0x37044358e409243 0x21e40e0885690d7 0x1bc431c89f495d7) (w 0xd4a57dc3a90d8a 0x2bee57d86c5188e 0x410a580cb6b1955 0x29fc65742e585ca))) (q (q (w 0x252a53fc4a5118a 0x76c41c88150f26 0x2c0e4ae81d303ae 0x13aa5b2c3411c41) (w 0x2eae3ca8a27184a 0x206441781db104d 0x30960e9884e9847 0x30ce4698f6d10dd)) (q (w 0x223261ac4130985 0x6ea61cc0f101f6 0x3b42634c47978e 0x6e40db82971372) (w 0x238c70381b6898f 0x32ae3ba8b749943 0x33360da815b1119 0x242c40981cb10f1))))) (q (q (q (q (w 0x200c1108dba99fb 0x20341104d67920a 0x359c0e381cb0fea 0x12943a58cde9acf) (w 0x35ce33d8dbc99bf 0x24226bfc0f30365 0x12346ddc90b0c8a 0x3d2a6ffc33708da)) (q (w 0x100c01889070c9e 0xc619b888d1bfe 0x37fe25281570a9d 0xcdc5f0869b0451) (w 0x2ff634d8bfc8453 0x8a619b82291119 0xb341068bfd1d8d 0x3bd440b4e078446))) (q (q (w 0x307a40bc809102a 0x28244364e098cf6 0x1e145ec85c29413 0x204c03d88789c43) (w 0x20e40e3887a9c63 0x333c4be89849d97 0x27542878ee09de3 0x3bd61118ec89dc3)) (q (w 0x9d41318bf51c09 0x21425fac3cd052e 0x26c4828f3f8382 0x1dd42e385c315f2) (w 0x38f46e085251c82 0x241479f887295f3 0x1a7407e8af890e7 0x38f207ec3371b82)))) (q (q (q (w 0xcdc7208dc10eea 0x2c4432d8c2c95f3 0x38f2616c2af0582 0x3d0e19b8f3f8b8e) (w 0x30b40598abd02f9 0x234252812b025e 0x118425a8a8d1466 0x2ed4297853716ea)) (q (w 0x3f403a8f4315f2 0x1e4c75880ef0916 0x39046e088731c7a 0x2a3a077c56d066e) (w 0x305c3ba85c71bca 0x7da095c48b0d36 0x3704004812b01de 0x390471e80fd10e6))) (q (q (w 0x7043cf40ef866e 0x122c22240318062 0x2240338ca481fb 0x122c07780fd0062) (w 0x21cc7208dc11c7a 0x21441784031866e 0xefc71e8dc51992 0x93430c4067907a)) (q (w 0x1411740ef885a 0x3c8207ec029048a 0x4ae3ce87950ee2 0x1b42097c64510a9) (w 0x17e20bec3c30cbe 0x3d6c2e1424587fe 0x19744f5442d8b8a 0x2b5c6d844618cae)))))) (q (q (q (q (q (w 0x17646ea452f820e 0xb45b645d99d5a 0xfba2fccc1d1b62 0x148c2e3465788a2) (w 0xffc6df86568cbf 0x27ae7b588548caf 0x461d683b10021 0x1eb2546cff31289)) (q (w 0x31647024a8f8d2e 0x2be61078c1c95af 0x2e0c62c824b1bf5 0x2b5e56b8e8d07a6) (w 0x3d940db4b6d8d96 0x94a60bc46d171a 0x1e42b44c2d9a26 0x29aa664c1af0356))) (q (q (w 0xc7c5e74a6b8d8a 0x30625e7c0d719ea 0x27b267ac6c702d6 0x117c3a147eb8fd6) (w 0xc7c17d4d1383ee 0x40a45058fd69b7f 0x37967ff846c9b8b 0xbb2686c5131a19)) (q (w 0x2dc42e342ed8686 0x3c8618d8fa69d63 0x3d0e237805f15a9 0x11b27a0c6051e81) (w 0x19ac7adc2991d0e 0x8945ad81169ecb 0x2f7c006829900be 0x36561fb8d949ee7)))) (q (q (q (w 0x1c9451a87af1a55 0x11cc2de4d2b8e52 0x1dbc51287b50af2 0x1bda2bcccd5070a) (w 0x3ad44584a258d3e 0x53442348b1866e 0x3efc7428e049f43 0xabc7454e85866e)) (q (w 0x12a681684a89d17 0x20dc7d1c6451069 0xd4a254c4a91f57 0x3eb62cd8b019602) (w 0xad43aa870d04dd 0x3ef6801882084df 0x6e40538e35103d 0x3ef67de8de7036e))) (q (q (w 0x15be2b7857114b1 0x3f941df8fbd1845 0x385c40f4c23905e 0xfba7decde71812) (w 0xd62540c9af1502 0xa1615a8db3050a 0x3f6661183d1104d 0x92c7d18f07106d)) (q (w 0xf4c1d683b11d76 0x3f6661188271fb2 0x3f667ec8b0b19e1 0x33e46048d9d103d) (w 0x3f664178fd91fce 0x16c80182971041 0x207e604881f036e 0x207c410c1010371))))) (q (q (q (q (w 0x3f7e417881f9fce 0x38b45e08d4f1d75 0x3f8e34985f49a9f 0x3f9641b80db11b9) (w 0x1ff27f7cbab0f5d 0x36c6e84ff39f3a 0x6344fe4ff5905e 0x27f450f8ca8831b)) (q (w 0x8346494ca99cae 0x35c2544e57866e 0x18dc26e86689fef 0x16242b244dd87c6) (w 0x400e24487ea9fff 0x6aa806c0d71049 0x107c5a248cf919e 0x6040db4b458c2e))) (q (q (w 0x12947ac5017971a 0xe1c159835aa03b 0x3b767fb8edc870f 0x16b27fbc4a52095) (w 0x2e3c69e83eb07da 0x252c17888148b5b 0x6f40e181bf1072 0x26ea178c85912ba)) (q (w 0x389c6b8495d9c0a 0x58c1d180bf0336 0x9dc67f4b8f840e 0x390c2458089052e) (w 0x192416682779c82 0x21cc6894cff9c7a 0x21ce71e8dc11c82 0x21ce4398cff1215)))) (q (q (q (w 0x3bc30c824b0275 0x29f4526832081df 0x2ae45e08ee48643 0x308c8264ab9834e) (w 0x308c4134cff81b6 0x7247358e9e9847 0x3f9c5e08e2d1a9e 0x203c0e589069a9f)) (q (w 0x1fe40e387f49ae3 0x7740e5881a8feb 0x31c0d247f58fea 0x55c1c2835a834b) (w 0xad418982668ff3 0x164c75542678472 0x3e0c4014e27887a 0x7de65581f69d3f))) (q (q (w 0x252a4dac9b511e9 0x100456a4c7d98fa 0x32ae70c8175000e 0x39ba3f9c2010fe5) (w 0x386665581bb1556 0x5b465581711b55 0xc6c3f44cab9c32 0x38661ff8c108fd3)) (q (w 0x241470c90350ead 0x16e47a787b89c33 0x2d6c6a48daa9cdf 0x3aae08084051a93) (w 0x1bc437786371cf9 0x8bc14c4e7d8416 0x3d3e003820316b6 0x3d3c25e853b09c5))))))) (q (q (q (q (q (q (w 0x143449f44e3801a 0x32c0d14f4f9266 0x40ae22a846a9f07 0x40c613c8ae908fe) (w 0xbb4819c9c9127d 0x20b43af80c90ea2 0xe0c15a8bcb06b2 0x213449988ff11a2)) (q (w 0x25c2dd4bcb91d2 0x243442c85751d72 0x23dc4ad88a51296 0x14346ad8f70812f) (w 0xe0c5384d5b8aea 0x2d2448088d3029a 0x2ce2538cd5b11d6 0xad428689c91462))) (q (q (w 0x2114421884f108e 0x29c6252809714e2 0x138c3ce8f451875 0x136c66383111672) (w 0x29c473a8f3d0a0e 0xb247c188c11796 0x2d6c1128ab313aa 0x1b7436f86c3049e)) (q (w 0x16c00686370db2 0x17743b98ddb00ae 0x11bc1f8848d08e2 0x83c3308efb1d12) (w 0x97c13190590532 0x97e13c90310d8a 0x5341c185751349 0x230475e89311d9a)))) (q (q (q (w 0x192c4e242c997c2 0x13940d082c91276 0x198477d825f0df6 0x376c2378471091a) (w 0x1c02d805720b2 0x1b7c36e82631d12 0x93c81886c50d86 0x4164131425f84f2)) (q (w 0x36e431f845b0d8a 0x24ea12fc27904be 0x116e36182c99ede 0x3f52271c9770de5) (w 0x30744dd45dd9812 0x21540e188768c7f 0x1b665168b9c8cc3 0x26e46ae8cf91109))) (q (q (w 0x1ffa36fc8631046 0x301c37947738f26 0x27165e08d84934b 0x234a516c3b5079e) (w 0x31a450f884303aa 0x75442f4a7191ae 0x14ec70f485f83c2 0x167c42181d10ffe)) (q (w 0x208c538885f11a6 0x28846c283d290bf 0x234a5a4c85f14e3 0x235c0ed81d70ee6) (w 0x1dcc5a488ca8ee7 0x28b44654b4990be 0x234c42f81e3145b 0x2f2e5a488430b3e))))) (q (q (q (q (w 0x403c71c80bb1109 0x301c6f38dec980f 0x38e2603c8d718d2 0x301c6bf80f30322) (w 0x35fa0c8c8d718d2 0x18c6f64195832a 0x65405b81b3010a 0x31a401d819112ee)) (q (w 0x3ec4516419191ae 0x2f2c3ff8191032b 0x217c5a488430b3e 0x235c3c981948323) (w 0x6dc4dc80b6832b 0x29c44654195832a 0x6560ca88430ee6 0x754469853b20a1))) (q (q (w 0x65441188d71086 0x234c29d8d288ee7 0x31c446581e110bf 0x6563b981951046) (w 0x31c446581e310bd 0x234a3b9c1950ffe 0x210c0ec885f9ad2 0x6440ca87ff0ee6)) (q (w 0x65629d8b868323 0xf4c6c2806f0111 0x75441181d90ffe 0x1204421819511a6) (w 0x65446981d90ffe 0x19247a9406f9086 0x65424688dc832b 0xf4c1e88d8504ea)))) (q (q (q (w 0x6560ca88dc8ee7 0x361413a827d0cd2 0x1dce3b983d307a2 0x1dcc41181d510bd) (w 0x3d7c46947739086 0x1ffc0e881d91046 0x1bc42188d70ee6 0x7540e186de8ee7)) (q (w 0x1dcc0c888d30b52 0x7dc2d645a99086 0x16a40c888d70dbf 0x235c2458780945b) (w 0xf23c0c06f0b52 0x16b45ba8585092e 0xf4c5c1878106a2 0x16a43b9819111ae))) (q (q (w 0x652037c06f145a 0x235c4bb89ed00b6 0x74441181b91bda 0x16a40db806f0ffe) (w 0x16a46b688430ee6 0x6fc3a187fe80df 0x1bc43188430b52 0x1b7c411406f8a76)) (q (w 0x75c3ff819103a6 0x1bc46581db11a6 0x3ec2037c8d71086 0xf2c44288cb1afe) (w 0x18c0cb818f0176 0xf4c465419580de 0x6540988ded1f62 0x38ca098c06f00c6)))))) (q (q (q (q (q (w 0x11740988bb51f6a 0x22c041806f11ae 0x63c6bf88848263 0x14ec6f681330176) (w 0x3ec2031c06f00c6 0x361446580631ade 0x4c403788d700d6 0x35bc03740638106)) (q (w 0x2dc0db413191ae 0x1bc6bb88cb1f62 0x4c40318039006a 0x48c7988dec8073) (w 0xd403780b70366 0xf3a091c03900c6 0x48c7d888cb024a 0x63e03180390262))) (q (q (w 0x232c29d89c50269 0x63c09881231f62 0x4a41e5418f80de 0x48c7d888cb031e) (w 0xe603181310072 0x1bc1e78d431aed 0x217a031c06f138a 0x1ffc03188cb03c6)) (q (w 0x120c4f441238072 0x232c0f188d31a6e 0xe43ff806f11ae 0x1b0201cc0630246) (w 0x18e29d806f11ae 0x191c46c882b1aa5 0x78446583d11aee 0xe4411806311a6)))) (q (q (q (w 0x3c1c46e412380de 0xf4c6bb824b0246 0x77c46587ff07a2 0x1bc03188d303c2) (w 0x170a01cc0391046 0x120c73c40639cee 0x18e0318d370b3a 0x235c69b84830b8d)) (q (w 0x35b2037cd690a76 0x4a66a081238912 0x2ba2098ce210f19 0x3c1c7e18e871a8a) (w 0x19b20c7c299091a 0x25dc73a41958932 0x824522860f0cc6 0x1ad473a41978c72))) (q (q (w 0x65c67981b38cca 0x382c0cbc6c30c72 0xc6c14283c28797 0x1d543b882cd04a6) (w 0x94e15a870d06b2 0x9d4142cd4d0ded 0x2b341e586390cca 0x1a9a1e1c6c3032e)) (q (w 0xc1c18d8cf30cf2 0x94c7b387e112da 0xea41be82090786 0x2b3431c86650bfa) (w 0xb32129c6c3032e 0x94c484864d050a 0xf2c33282751576 0x1b0c0cb8acd0c72))))) (q (q (q (q (w 0x23cc14b8f6684a7 0x2b3413a83a904a6 0x1020cbc6c3032e 0x4d409d80271f86) (w 0x8041778207069e 0x1f5c4628920804f 0x2c643a98a270f36 0x9c65b8e5b19fe)) (q (w 0x3222020c2ef0042 0x18e4020813b8c72 0x8244fe8a21032e 0x230424986688083) (w 0x81c34783ef1c8a 0x94e51086390412 0xa164868b0310b1 0x3914183cfc31181))) (q (q (w 0x4ec12984e1069f 0x27f451086390082 0x18e41a740418412 0x19e410489fd1442) (w 0x10631c8c890082 0x2cd431c8abf1c89 0x3e04460413b840e 0x3dfc2448a21069f)) (q (w 0x3802020c0410276 0x1041d4c2070752 0x166c1f740418c72 0xecc1dc834e8787) (w 0x6321e5c209031a 0xd92249c0410412 0x126610386f3166a 0x126422f84d10229)))) (q (q (q (w 0x18e46448e0b04a6 0x126637a8acc84a7 0x1041e5849304a5 0x6341294041832e) (w 0x403c142418d8412 0x7946878a7e84a7 0x2884040900f1942 0x23fc46081a70232)) (q (w 0x1ccc070872f201e 0x143448188fb1116 0x94c18d831d062a 0x2d5413281fd008a) (w 0x293c0cb818d0042 0x1161778a210082 0x56c52f842b033d 0x8247c088c10176))) (q (q (w 0x28840208b550622 0x3844dc804481c3 0x1160208a2116aa 0x18e40328b610501) (w 0x31a439c8fc480cb 0x78c0ae80690342 0x8ac0328e9f1182 0x3b40fe8e97059a)) (q (w 0x824100804501e6 0x1045278b550c72 0x2702022c2ef1442 0x19651086391f86) (w 0x32a403284990089 0x1041048a2116aa 0x8246548306808b 0xecc5aa83b90c72)))))))) (q (q (q (q (q (q (q (w 0x23aa020c0450082 0x116471884503b6 0x1041dc8bfb069d 0x11c53d88bc80cb) (w 0x104104806500d3 0x1045fd830680cb 0x183c0ca40e18c72 0x7f20c6c639150a)) (q (w 0x35e40d0815d1372 0x654038887e832b 0x18e410486f30d0a 0x1c65fd818d1382) (w 0x1c42d18cc71ce9 0x8240f08c2300e3 0x1045fd80e100ca 0x7966f48c68832b))) (q (q (w 0x18e40ca8e3f17c1 0x8a0cac04117f6 0x6340ca890100e2 0x1945fd820901c2) (w 0x82402080690082 0x82429c89a48083 0x39d431c86f30d0a 0x18e410481e50772)) (q (w 0x31d2034c13b00cb 0x8246344071990e 0x2b3437a820d00e2 0x38631c80650772) (w 0x11c447588e71331 0x299441286690442 0x16f43bb86a48277 0x1f5c3e787b50a1a)))) (q (q (q (w 0x9c417418d8f92 0x4ec6de818d169e 0x10410482ef074e 0x1c40348a210752) (w 0x19e456686f5041a 0x194103868f09c2 0x18e41dc80e10de6 0x14344cc402789ca)) (q (w 0x19a42388b4f1266 0x10401388ff0636 0x19e40348a21032e 0x18e41dc80e10de6) (w 0x9c08a8020804f 0x1a3c269806905de 0x3843798065040e 0x173a013c6390772))) (q (q (w 0x1a67b386651d2e 0x18e40cb802712da 0x9e0328e0b00ca 0x1967848db310c9) (w 0x21544848af711e5 0x18e403440719276 0x2c240384069832e 0x9c020819700d2)) (q (w 0x2732034c6c51442 0xa5c663845f04ea 0x20d476382cd1cea 0x82448480710632) (w 0x28840138041032e 0x18e40348e3f0d8a 0x39d435a84e280e3 0x19a403482091682))))) (q (q (q (q (w 0x1c47b386390cca 0x19a46828e7480d3 0x18e41048d9b0366 0x3e8447f407180d2) (w 0x4ee31c8e3e81c3 0x15b444885bb11d5 0x1ed435386790dd6 0xf143b6876f1316)) (q (w 0x17f447b8a6511c6 0x3a74499418d8cca 0x1ed453a85bb032b 0x6ce3b4876f0eb6) (w 0x211c2dd814d05b5 0x6cc1e283bb11fe 0x7960a6893e8367 0x29d40708edf0636))) (q (q (w 0x293c2dd87b90e1a 0x15b444882ef0366 0xdf47bf8471031a 0x9c09d83a9159a) (w 0x28840348071032e 0xbbc10486390082 0x7f660786a68367 0x24ca115c4891efd)) (q (w 0x1d7c49f88ff1a2a 0x40ca129ca7515a6 0x1f241ac8675051e 0x3e143b48a270eb6) (w 0x94c0708297059a 0x8ac1b28fc30042 0x6cc6358cf30cf2 0x11c42fe818d056a)))) (q (q (q (w 0xdf413a8f7f0cca 0x1c409d8acd0752 0x65c31c820905de 0x1a451080270082) (w 0x10618d81fc804f 0x1b52038c1e510b1 0x3c3c17b40e18c66 0x379c3c3413b85f2)) (q (w 0x76c8278853171a 0x6364838da7128a 0x14c46638539150d 0xc644b388331cea) (w 0x20ca0d9c9510636 0x251482781e11372 0x6361df818d1b4e 0x3d0c641897f0375))) (q (q (w 0x88c14b8ca714ee 0x18dc7ed41e5957e 0x11c406c892283fb 0x29dc49c8c6d13aa) (w 0x2544661869714c6 0x1a5c0f2887503fa 0x7945b7894483cb 0xc9c4b3834b03fa)) (q (w 0xc440c683bf12a2 0x19920d9c1b311b2 0xcc435b8f030c72 0x331c41981e50676) (w 0x25440fe8b6f128a 0x1dc458f906483cb 0x16f449187b91272 0x26dc5d3422b92a2)))))) (q (q (q (q (q (w 0x3c0c66c88f104a7 0x36c11584711c8e 0x6cc0f288d9004e 0x20cc4948685128a) (w 0x331c661887f16de 0x25440fe845f157e 0x39d42838f67031a 0x26ec5fd890712c6)) (q (w 0x6ce1d783d0831b 0x3e19f8345001d 0x33120f2cf671021 0x8ae0d3859f18e2) (w 0x21344228cdf10b1 0x209453f882c8503 0x22f42838281037a 0x3b7419984971c3e))) (q (q (w 0x1d477283370322 0x287c0d38dc11d9e 0x69c77285890ada 0x20c40de88508503) (w 0xa047198e78850b 0x3b942cb859b050a 0x8ae11581a70666 0x2f32140cc711845)) (q (w 0x2f5415a88c50622 0x3b3c47a893d0e76 0x241c3058fe2850b 0x334c1f785cb0bd2) (w 0x9cc08e820f120a 0x2c6417e831913c2 0x374216dc2b505de 0x2512183c8fd03c2)))) (q (q (q (w 0x13bc2e585e71882 0x24cc1f784a51f76 0xc1c2878e5b1286 0x1d4c3a7879b0f96) (w 0x1d41778cff05b6 0x152c09e81b685b7 0x250c4d7846c869f 0x1ae436d8c8486cb)) (q (w 0xfbc0118365083e 0x396c4a189011662 0xe4283850f0a26 0x168c03a828105b6) (w 0x167c63885a10b2a 0xd3e252834e85b7 0x1e5c53e8cc51266 0xd941a78db486cb))) (q (q (w 0xb6c183879714fa 0x15b42ca80750502 0xa062cf8c71198a 0x32dc14080d30371) (w 0x22b42cf8c71198a 0xa062cf8c71198a 0x385c6f38c091119 0xb6e140859f198a)) (q (w 0x2a02183c1011b3d 0xb6c01181e11286 0x168c1408c711846 0x3092011c59f0b42) (w 0x3a54480428183c2 0x2a4a140cc230502 0x200c70f82db9c66 0x211c41386af03a2))))) (q (q (q (q (w 0x8c1408597120a 0x20c40e98850869f 0xb6e16d905083a7 0x287c447828103a6) (w 0xa042cb834f03a6 0xb6c50f41d38046 0x29fa1a7c59705b7 0x53406d8adf023a)) (q (w 0x1bdc37083d0823b 0x47403a83530d32 0x20c442886ed11de 0x8c2b6820b040a) (w 0x74c51083370322 0x24dc16d434f869e 0xb6e2c48597069e 0x202442681d11059))) (q (q (w 0x3b3c08e8800869f 0x74419b819100ea 0x7444068a1f1602 0xd3c2cd81d30ada) (w 0x3eb21b2c0230b12 0x1fb401188510b12 0x182c5d943a986ca 0xc7c1e788590dce)) (q (w 0x19e466843b98622 0x231433a88590a0e 0x1d3c3cd87cb1d66 0xd4c1dc8b190ea6) (w 0x3b3c06d8845056a 0xd943f683a900ea 0xd3c0e983370322 0xb6e011858905b6)))) (q (q (q (w 0xb6e16d8da71f55 0xf21a7cfe710dd 0x21440d98ff1135e 0x28841f283e303aa) (w 0xf4a1b2c1d30046 0x3fc4124c0830492 0x1e7c0db80550366 0x7545108c091042)) (q (w 0x1d545f28b188753 0x2114462879d0773 0x1d4767900901b6 0xd94522884d0752) (w 0xcdc0c881d510a2 0x8ac01182db069e 0x121c01e436583a6 0xf40d98ee8807b))) (q (q (w 0x24cc2c68a450b22 0x1d476788eb023a 0x288419b81910ada 0xd94427894303a6) (w 0x6e208ec02305b6 0x2b141b641b3860e 0x6cc0db805b052e 0xb6c1a78365023a)) (q (w 0x3e5202dc22b0046 0x5343d483d10e1a 0x3fc208ec4a5195e 0x16441e883af007a) (w 0x474416858d148a 0x3f7c03a8ecf104a 0x16c418882f1032 0xcdc0c8856d1442))))))) (q (q (q (q (q (w 0xf60e9802305b6 0x202c41781d1109d 0x8c16d803d1dd6 0xd1419f88968047) (w 0x8c01ec3d30d96 0x3bfc0ec8b9e80b7 0x74e1e988c0823b 0xd1419f8a210239)) (q (w 0x8c460805b03a6 0x1a64252807480b7 0xd4c3d386f7195e 0xad40a6835b0ec2) (w 0x1b8444a8b9f11de 0x15b41e88d4306fa 0xcdc0c88d4b1442 0x295c011805b0b12))) (q (q (w 0x47601186cb1442 0x380c77f81d7173d 0xf0c29a8a1883a7 0x165c01181d3040a) (w 0x287208ec11d00b6 0x8c02d811d0416 0x4741048a1c823b 0x1d0a02dc05b0046)) (q (w 0x337c03a811d8a4a 0x27ec49b86ed11de 0xfc3c9820b0412 0xcdc0c885890ada) (w 0x1dd43f681c10d5e 0x8c3ba809b0046 0x1294614403f80b6 0xf60e1803c8323)))) (q (q (q (w 0x28846a183af173d 0x323201ec03d07a2 0xf41e88a211a86 0x8e011803f1c7a) (w 0x3cac69287c318cd 0x262c46f88cd11aa 0x67c16e8f76807b 0x133c25a41d386ea)) (q (w 0x81633d88a683af 0x8266d98ae11f75 0x215a105c1711b49 0x2faa115c8f51d72) (w 0x141c29d88c5056a 0xc1e674880a85b7 0x1e6c3da85b91fe9 0xdb652d86ba86cb))) (q (q (w 0x2d5a1d4cf171295 0x1914571416d82da 0xfb41f583e71d1a 0xe941e1cead1d7e) (w 0x1b1410581ef02da 0xa64800821f044e 0x2f7c6d5416d859a 0x1a6c10583a5971a)) (q (w 0x11844a3420b8dea 0x36aa1e5c64512de 0x2aac1d243e7971a 0xfae33d8afc874b) (w 0x243a1d2c3a50599 0x2a0a1f6cf2716be 0x19144aa441f8aee 0x37ba215ce8d12b2))))) (q (q (q (q (w 0x88c00244938b16 0xc6c28686588933 0x138e2158792896b 0x14c62158ca50665) (w 0x12f22c8d0531421 0x2aa425e4597887a 0x168e75a8e488b43 0x16a62758a3b0d55)) (q (w 0x3fea2d1c5a310c1 0x172e30a86bd05fe 0x24ec42a8a01158d 0x55c3d145cf9ece) (w 0x17a619b8f748bcf 0x3d9c49d8ed50b9d 0xdf453e88c30912 0x322c03d87350e4e))) (q (q (w 0x17a40f2828308e2 0x3b1c589843d00b2 0x11b4218849f0506 0x168c2788ab108de) (w 0x179c4c245cf81a6 0x60e0c18ebc8bcf 0xbfc4dd848919ca 0x36ac02f829b1532)) (q (w 0x11b422885cf059a 0x13c455884f908de 0x331217fc42b0156 0x172c26045cf8b8e) (w 0x134c27c84f11376 0x26bc2468487041a 0xbfe21582ff08da 0xbfc0558ef5021d)))) (q (q (q (w 0x121c07c8f24890f 0x3e66708fc70156 0x121e215858b0859 0x67602c805d0339) (w 0x23ca2e5cb3f0979 0x17a67b389091f2e 0x2cfc05582ff0979 0x3dcc54c40f981f2)) (q (w 0xbfe06981af1f3e 0xcdc17f85c31381 0x33ec58a8a0e85ff 0xbfc282820d1186) (w 0x101c3ce869b0e5a 0xf9426784d109de 0x16844ea84b91686 0xfc42d1849f01a6))) (q (q (w 0x13dc055802f021e 0x73c48542ff81f2 0x2ac17f84bc8b47 0x12f217fc0f909ee) (w 0x2ac07c860f89ee 0x1454c88808c2b 0x18ce50881f10f5a 0x18cc34b833d1f0d)) (w 0xfdc5ba842c8c67 0x18543198f250856 0x13dc017810f05fe 0x7cc0ab01f2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1035928528602734689),(5,1026919682631073927),(7,8412584594056007590027),(8,8412584596254762442899),(9,657604719695413264),(16,14362787926),(17,1139532212364083233),(19,139104395567159),(21,109412682498185),(24,824245603696648223),(27,7969898747490334834823),(28,12214255649),(30,573076715654437771592494741062041565986870),(31,9335065932719830827041),(32,36574286156377732552253472),(33,756688310013886598),(34,8265006138415385100321),(35,1121528813669064924),(40,703177750375228977241928114187),(45,1139532212229767201),(48,8265010643666361106462),(49,125359426822301),(50,93698613920545754631823398),(51,711654507393851420),(52,1139548710608674871),(55,123707273224246),(56,9150566931048664883227),(58,14362001441),(63,163421989087055435124835434502),(67,1067467471366267016),(72,2535548817783202240660741470543901),(73,708186330525489717430808944659),(75,41210611604508805926315721856813498400),(76,277330306866150141094611181574),(77,1013431425616298014),(78,2028471242300489109506482273075206),(79,8892375604000712237256),(81,6899870500373311791134),(84,9076635854963142418601),(91,6715331001493094449206),(97,1562782060006268954),(98,1026944424528289937),(102,75264524628598618926481608),(103,995394484165582994),(106,869278850856657036),(112,14020088496555383291949),(117,1085492868750590150),(119,74962256302719863272710292),(124,116010758946967),(126,1035919732711039073),(133,8855405529915917942896),(134,609131789255712092908820824210),(136,963870386419859607),(138,127008090284242),(141,29319808829440770737152026),(142,123709487784081),(145,132506252132406),(148,15100985398),(149,849264650346164774728439889952),(150,12987070831177367224352),(151,10469908508),(152,136904500322461),(157,767611684168065468537604784168),(163,11806461178465904492561),(165,16174858385),(168,122407096840658888262115334),(172,1825580289944514897476308764278790),(179,136904298406033),(182,9335092935626836926510),(189,9335174030109896605854),(190,7708107968795989421022639869624376),(191,125359426797777),(193,1117019166458962054),(198,139104932905062),(199,9298244480727113891985),(200,3394610785512998518806),(202,8265123215508995792923),(203,1139543211574140983),(206,990903528989032587),(210,544758000112580153331147808912),(217,1008924524702416992),(233,75565981140086302119796890),(235,119861331804371),(242,11678122000),(244,262473513392659557448776220682),(245,75263934170621835766931489),(246,1121530462734835865),(247,91819019944070),(248,94018043199622),(249,614092615507828886501460099206),(250,124804368777350),(251,1026944424796692625),(252,14905419600110310195234),(253,92918531571846),(254,16980517069),(255,544759813944144032382082695302),(258,4612231001816558919705),(260,29622040279825436851494950),(261,1112516114104311967),(262,227),(264,11437526291494759424041),(266,93465401024551),(268,10847144907794660253702),(272,1085492869622636697),(273,12282355847),(276,100615112966208),(277,4868238865723254535751849076211744),(278,609136019426047986247255867526),(279,1035927981128999046),(280,1035927981531652230),(281,6491138615640113003696900110884896),(285,239478555724302879372056982676053456799775627191435274),(286,277330306866150144393750085666),(287,2129900615736198756450881027457048),(290,1108013067185873062),(292,106114214666380),(297,62867389638763296898605078),(299,262472910368757925716926251039),(303,16846266539),(304,95669055742090),(305,102266125508746),(307,52174349017583590204059190791487496238),(309,1414190210337841178),(311,15975668530756570251319),(313,1116998272919207993),(315,8301899620515625271329),(317,1135033560404074557),(320,1008911880117485601),(322,2821370975909173905497106984473581797773860886),(323,86742825904327641916506138),(324,3288653839),(328,160950341171325654495018565647),(334,122105197422654854925770786),(335,1112489175263993910),(336,19647258389713345988214801),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(348,13429734148749316948012),(349,1139531116342124698),(350,968375087236817043),(353,102266796671155),(354,100067639189650),(355,9298167937122211668057),(356,16107913306),(358,1425454),(361,1116992773347090489),(362,14020088496554242416693),(363,7870367244415686452791706793541649),(364,12953493683),(365,65590940738811861810855958),(367,1121523862846480534),(370,1139548159443673269),(374,75264635128894884081246356),(376,1116978477548183583),(378,19647258443769187041280026),(384,1121499123901980838),(385,1884330),(387,8264825971336050040848),(389,69823878640316744065187990),(390,139102919508173),(391,4685689757393953241241532473016346),(400,126035128862779262621941786),(404,1085492868951998665),(406,1562782060006227994),(407,8855270421928506237040),(409,711654513233231905),(410,135805861159137),(411,1581239),(412,19647258430245742634549270),(421,1139547611097399488),(422,126458199793803),(423,8264852999535111446558),(425,139103657795805),(427,1126003273486229651),(434,71284395073523871926641378266458808352),(438,616568497062355377069305020568),(440,76171514199764864455123144),(441,2398324453952576544793),(445,8080642281020952273055),(451,1414162722144362522),(458,1012672734756945604285275889698),(460,2515266397298923014271456770277404),(462,16107651130),(466,127006143668270),(467,4464634533428104454169),(468,9298276029017134923869),(476,1950164745483378710),(477,792349332072929274772731658272),(481,98967590600871),(485,76170591286023999340290080),(495,17614339990117884059277381985326350368),(496,14794739153262386675778),(499,96217938870406),(501,1693481561385541688),(502,9298023806543120015419),(505,103375185313602399407587400),(508,16174882951),(514,1040455773166362759),(519,1080987070703943824),(524,127243279833567804797796360),(525,1126025265866686618),(527,12765709898994048802842),(528,9335169526511208710282),(533,229),(534,125359426863257),(535,65289669010057027776749704),(537,1121528813870309581),(539,1486246156249423882),(546,114359478132871),(550,70426090750056705800208439),(552,1679558),(553,824246153117777944),(556,14832738449),(557,139105067204698),(559,16175046873),(560,37783101264017565484982304),(569,117269494288329120636485649),(571,16711950537),(573,106115221528733),(578,1026926830463344793),(579,123709756252313),(583,9335174030110903509197),(585,1013430326775996573),(586,9187564043225508806808),(588,1035928531354198113),(590,1878034033922203674),(595,247614305056154502556540813318),(596,123709487775768),(597,12470404365078758055954),(602,36574175444400187866800160),(608,1117024664487215319),(609,16617236399593237087901235419493253126),(611,11745353881),(613,1040451924875460755),(620,76473782566169418208608475),(622,1139548160853123260),(625,139103321661585),(634,126458401448087),(637,9113587888804125139090),(642,132505849176203),(652,309521583664748076135027572765),(656,74962477695182193261486278),(662,1445688469694636074),(663,69823804979440137670942859),(664,68009752117678750123032609),(668,132506453704913),(669,14564114486),(671,1117016417009008792),(672,1966263),(682,14832787611),(684,12765583798203610259485),(692,117570471193471488694116358),(695,117269494288334069109948482),(700,528139004677211781937263213393462801203217),(705,2515266406971510306941989988876316),(711,8080633257327412322444),(712,67706930159792552986853409),(713,1026942225773822109),(715,963886332358312075),(716,9187564041576979865757),(720,963886331284570251),(721,8855301908088200896543),(722,5111721883152100232445456947511441),(723,9335174030106943537182),(724,36573843362474465589395478),(725,12987016787981636984849),(726,1135030815786500241),(731,9076843046387410395305),(741,963886332022767755),(742,1621353595046060072),(743,7969930294128740073505),(748,616568497394396776992341328040),(749,614088082036005331642054951046),(750,8265109706363475476576),(751,1139547611366039761),(753,1139543212178383048),(755,27506087995559712257204246),(756,710635617852122287512660213786),(758,96723216019022085041291296),(760,19647110820264355939172366),(764,74357461329006722341585070),(765,1040455772025577638),(767,309521583406471141105158324253),(769,117570471175457090184601610),(772,138554640228521),(774,1121523315976298665),(775,981900730599399570),(776,1121531562716274869),(777,963870937316548747),(779,1117020816129196200),(780,1117024664621220008),(783,126035128903319903525101618),(784,58035339139943329654644769),(785,8681480432176133911903036615426074),(790,309519165923789306921090285597),(791,136905372598473),(794,1121528813467689177),(797,1121528812595183789),(798,1080994216388550838),(799,131956563697830),(800,131957301805228),(801,972877035583225992),(811,9076838533990750683238),(812,36574175444400737622622240),(813,8043618172539943247899),(815,136904298914000),(816,711654510145839137),(819,1139547061341610189),(833,503638508511075218679651362702857299361826),(838,138555110105268),(839,136355885252788),(840,9298280541963484332243),(861,616568497062287809880083726488),(864,125359426830493),(873,309514329630048393312789061646),(875,27808651527870649867649038),(876,36573363742594709521121305),(881,58035339135439730027274273),(882,136902151209141),(884,15906611389),(892,14351864145614343323654),(893,126458200146054),(894,16912449583),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,15089887040847405711394),(899,37783396371375504717447200),(900,37783396411922746716913696),(901,3514655),(902,3547451),(903,1860019085455581206),(904,963870386419859479),(907,11437233557518913028111),(909,3514649),(910,3547417),(911,16644882552),(912,3514653),(913,3547421),(914,3383583),(917,1121530462063755417),(918,3547423),(920,14499591230488700059682),(923,14499591248083033849922),(925,8855446079355061403737),(926,3186983),(928,4464503917492159569945),(929,15101264017),(930,1040456872946729105),(931,626472924587552504399890489553),(932,37783396371375504784556064),(933,104878779373510317423648799),(934,2892087),(936,3449143),(938,3547447),(939,127008895590550),(941,3383611),(942,3416379),(945,13872496542762679066649),(946,986399381686542483),(947,711649014735487006),(952,3547457),(956,123314123386405015691821122),(957,3318091),(958,14942313105852063088706),(959,15052993570294320398402),(962,1121521666642124957),(963,1035908187906162790),(964,1080944184179867760),(965,1121502422637977753),(967,936835043887767688),(968,3187027),(970,3383639),(972,29319845736440270485192726),(973,3514711),(976,3383643),(978,124528251687765581851271193),(979,3514715),(981,9335178535360402260177),(982,1116972981198831736),(986,3514721),(987,80273610948714),(989,1139516821147582617),(990,7896143322233626288267),(991,48059413308466352213123104),(995,124528251687765581784162329),(996,3383667),(997,3416435),(998,8892357587952868188364),(1001,132506252443793),(1002,15101173958),(1005,15503851655),(1006,15237947404190225203287),(1009,213862125977699),(1010,76171477306276165937881288),(1012,37783396389389902958297117),(1013,16175079632),(1017,138554639851689),(1018,711652313672458273),(1020,94905288935630121780789279),(1021,702640713820807199),(1022,27506309415020548453507086),(1027,127005338452103),(1035,916151800548384049512738865168),(1039,7932802596806370533400),(1045,15503581353),(1055,11806208973589243494429),(1056,27808651527870649867649046),(1061,9113718516837315223706),(1072,11678236702),(1077,4888625283148161545131852544835617),(1081,864778000343236641),(1087,1121528813668958412),(1088,95667310641286),(1090,819735405792378934),(1092,837749804301860922),(1094,864771402066083904),(1095,702645114417717281),(1101,8412584596254762442891),(1103,8486470650642897944723),(1105,9224214307853307166858),(1107,4464634531228745654297),(1109,1135006073687965820),(1111,139104932913371),(1112,127005874454574),(1114,123709823778905),(1115,1130540410768654489),(1116,309514329630169990502728065046),(1117,76473708756653132450529452),(1119,16926990841650492131713038),(1120,1008911880117420065),(1121,1966254),(1122,1540281106246066198),(1123,87421711728787),(1127,58332847759922129178673174),(1139,9150593984536695742522),(1143,837768498281513018),(1150,103371201321342811081539606),(1169,29319808824933322819051542),(1170,9335043413625940902090),(1171,1040432131183337622),(1175,11806208973589243486237),(1176,15436316700),(1198,138554036240556),(1200,9298276004824792498293),(1204,16913318012),(1211,125359158403281),(1212,1654985),(1213,16108011694),(1214,2629919),(1216,9150621011629736509529),(1217,120407194837142),(1218,10551947470165694996502),(1219,13758972049),(1220,16107626671),(1221,3449209),(1222,990912328639291546),(1223,8264979067335235330075),(1224,1026940026482163865),(1225,26599578134303431016497166),(1226,36574286124867380446691360),(1227,100615985512595),(1228,36574286124865180886564896),(1229,12654903332112488210463),(1230,29319698112917294823981078),(1231,3088695),(1232,37782916774043986778521632),(1233,2892091),(1235,120407194779787),(1236,614092617278932528298211213510),(1237,76473745654666871608803520),(1238,125358889926854),(1239,125358554357905),(1240,86441553801713007995387935),(1241,708131022280062442320593084447),(1242,8855301948774091194429),(1243,1704007),(1244,10671562887),(1245,1966310),(1246,10551947470165694996494),(1247,16118735366069781337302544433209884686),(1248,1008911880251637793),(1249,896295497529737232),(1251,118209782210714),(1252,11437526296992653131814),(1253,14698545357),(1255,1108003719860527254),(1256,69521130730605173451858054),(1257,10551974489564368805902),(1258,14362820694),(1259,2629947),(1260,1445688469694595114),(1261,309514328670813196232205615135),(1262,8154325639884241059904),(1263,132506655137993),(1265,16778977463),(1266,1121528813870096557),(1267,86441553801710807428620317),(1268,123709018415257),(1269,104577839258251313914986555),(1270,16175079640),(1271,1139513522008596634),(1272,16779108567),(1273,14429708441),(1274,16779182263),(1275,37222278495847171376844260680000602142),(1276,29319845686888028321480733),(1279,160949132097927575430135726094),(1281,9298280537012527620276),(1282,707150362641645626),(1283,29319845736440270149992480),(1284,8043645194136902647841),(1285,2580767),(1286,37783211917454912755327005),(1288,1008886590141939808),(1289,6862904954082770862138),(1290,11584893080700599877643),(1291,1026944424931451089),(1293,127008023118026),(1294,139103523578009),(1295,1139536065151606984),(1296,16980123821),(1297,139102919434394),(1298,1126036261721260214),(1299,3383607),(1300,36574286084320138514333728),(1301,2629943),(1303,972895731307700371),(1304,2810167),(1305,8043645194137707954209),(1306,3449175),(1307,1292580927314640918),(1308,26599578080272879938953242),(1310,2547999),(1311,7896026205551691227270),(1312,1085492868750647441),(1313,103371201177208931308200006),(1314,1139536064883155144),(1315,1396148323769171990),(1316,9150593984536427307062),(1317,2892119),(1318,3416445),(1319,9150593972441799458873),(1320,2434136759790973803798492227059736),(1321,12550660235),(1322,1013409981985161270),(1324,14315123807345938333762),(1325,136904701575337),(1326,8043618185727237677083),(1328,4280040989702083723286),(1329,16980558011),(1330,9150449853955188408377),(1331,87421711753363),(1332,102815008759955),(1333,1139516821147631770),(1334,9187586552427283947670),(1335,7932924192900087103622),(1337,50478224155869445255217178),(1338,1414163272303042586),(1339,16980558043),(1340,120407194779795),(1342,3416411),(1345,1558296054712688666),(1347,139104395854029),(1348,9076883578782177681577),(1349,1843405),(1350,8486511163792654278743),(1351,9113515811417938247800),(1352,1112509519048122522),(1354,75565981279710533945278598),(1355,16107421726),(1357,9335178535360402260172),(1358,1134992872366907451),(1359,8855419042361449373723),(1360,12482723887),(1361,12483674170),(1362,1134992875118403645),(1363,45640528773177699329105946),(1364,120410886070411),(1365,12550791307),(1366,74357350635025433149751443),(1367,1121523315976364201),(1369,69823878608786598065922194),(1370,1117025214578606248),(1371,1966183),(1372,8264920551324593168415),(1374,9076640358562769608851),(1376,1425521),(1377,27808651550416138681237526),(1378,15033172015),(1379,15033811040),(1380,1135030266030686301),(1381,1080987070167130256),(1382,9335178537559492362413),(1383,76171477090079192823070872),(1384,11806208971939372072977),(1385,35062206468091818094813210),(1386,14631354506),(1387,1135039610202054831),(1388,1711436585998450748),(1389,37783211994006760236449824),(1390,37783211921949166198521888),(1392,3039543),(1394,1670901989187977272),(1395,1622097),(1396,138554371571884),(1397,8855148809891133005857),(1398,1121528813870317752),(1399,4612231016111217008728),(1400,12550791341),(1401,114360820408465),(1402,8892366595151988703432),(1404,127008761372711),(1405,1139534413333717165),(1407,1693419986251063352),(1410,55616786497414924738887814),(1411,135797739929686),(1412,1116998267818156087),(1413,14698143901),(1414,11843201539279130345503),(1415,13959880839),(1416,1666400589724663858),(1417,1040450275607920774),(1418,1040455771220271273),(1419,4990044759108075033841701747089430),(1420,1396148323836420118),(1421,1445687919737495574),(1422,37781330205429911982964758),(1424,1116976274834137143),(1425,19647258443764787920977935),(1426,1121523315305160857),(1427,132505581207753),(1428,1589837195895308344),(1429,11744403495),(1430,990912328974688403),(1431,9150449851754554531870),(1433,9335079442422691348680),(1435,1085494518957400233),(1436,1540281106246066246),(1437,1139548157295632477),(1438,990912328639144083),(1439,14698463371),(1440,12685009069),(1441,134704537428114),(1442,1117025214377279656),(1443,123709756670109),(1445,9298276038363789492392),(1446,1026944424797110425),(1447,132506252443864),(1448,13873036977466138828856),(1449,1139544860908855483),(1452,8412728727938801524939),(1453,15503909066),(1454,27506309415048039130251290),(1457,3394610784962370650134),(1458,136902151200949),(1459,74357350617011035043405974),(1460,37781108803955435071840278),(1461,1026944424662982860),(1462,1085473625619161213),(1463,1121521666642092236),(1464,125359158403280),(1465,9298280544712934490313),(1466,1026944424931451080),(1467,16510574779),(1468,37783396384898398025883670),(1469,13872514559909296537625),(1470,810742502202261534),(1471,132506252296390),(1472,1022417731398590602),(1473,1581237),(1474,9298280544712330510548),(1476,4611951761044053139481),(1477,10671579283),(1478,1302675),(1479,6899897521421455327370),(1480,135805324288175),(1481,119311374639250),(1482,1544767111539646486),(1483,29319808829440772280672285),(1484,3579078226246335963158),(1485,1126020317460406426),(1486,10551929440923711389721),(1487,810742502202245148),(1488,309504657042854804172140847118),(1489,123709823754385),(1490,1108012515953549478),(1491,26599578080275080573018134),(1492,16926990841650492131688462),(1493,124825907809688310046449686),(1494,136905372786896),(1495,1544788004408262688),(1496,29319698144468883111936022),(1497,1121530463204991160),(1498,1026944424662892697),(1499,16174096465),(1500,26599578080275080573018137),(1501,32039338462675541940060166),(1502,29319698112917294823981070),(1503,10551803340134145040406),(1504,12953428125),(1505,9150666047630171045977),(1506,127008023134358),(1507,13959913611),(1508,29319845736440270149648410),(1511,36572035410387666330664985),(1512,16926990841650492131721238),(1513,8412728728487953268889),(1514,139101174431901),(1515,788225052747374726),(1516,1121521666642092241),(1517,106390084357094681826557981),(1518,111611101757579),(1519,15503581319),(1520,15436611648),(1521,66499000716595771439530130),(1523,15436824666),(1524,1139543211977171160),(1526,1121520017039089872),(1527,240188176272882659873069162527),(1528,10551929453568162258970),(1529,13624402059),(1530,623994626066835010858341810351),(1531,123708816728209),(1532,138554975666362),(1533,139104932995265),(1534,127008761110663),(1535,1121530463808970968),(1536,12765561280205473407007),(1537,29319845722928921377816598),(1538,36574286156395326617550880),(1540,14429708423),(1541,11437373169657520209951),(1542,73752592536779443454320793),(1544,13288857739),(1545,16174997705),(1546,12953518141),(1547,13960077471),(1548,9224241334399142174874),(1549,1585381974309797920),(1550,127008761372838),(1551,36574286124867380379582496),(1552,981886983818403975),(1553,1008911879848075288),(1555,4612231004015582208029),(1557,36573400654127492019470361),(1558,136351925076011),(1559,16779256039),(1560,9335178537559492665549),(1561,4543710409148386094868209466605594),(1562,136128400686889749762659555718424179056646),(1563,76171514222277364228300984),(1564,7932964726946336424000),(1566,1139531116543705242),(1567,17833722122367609568706582),(1568,136904701657289),(1569,9335178535359059812509),(1570,12618009843415447429145),(1571,114359880827019),(1572,1000285777286429109445917474850),(1573,1666395640714379335),(1574,1589839396059447356),(1575,931024605758134528723592339478),(1576,1139543211708735677),(1577,10551929440373620023313),(1578,16175079644),(1579,37783396411922746716946464),(1580,12953542829),(1581,626473226929687871399392805064),(1582,127008090284182),(1583,12765709898994048819229),(1584,9335178537559157080276),(1585,3039579),(1586,1108012517093613607),(1588,1139536064882999453),(1590,75264118800225148891431116),(1591,1108013067185471623),(1592,16980123805),(1593,9076779987745552105670),(1594,9076883578784056942790),(1595,1085494518957662409),(1596,7969961829224621981831),(1597,139101174456477),(1598,9150593986731289845789),(1599,61479147827040502342054075154961858594),(1600,1338782651207984607975840436797446),(1601,11745321099),(1602,16779255991),(1607,127008022683795),(1608,16643981425),(1609,76171514199764864320585902),(1610,12282224793),(1611,14905428604010761609222),(1612,1008893188419747873),(1613,1139536065151557836),(1614,9224214310052061986962),(1615,29319845686869884500394006),(1617,963870386486968454),(1621,118210050777247),(1622,132506654998729),(1624,5050916748228279694518374927663136),(1625,127558852821207),(1626,1008911871862104089),(1627,8265006138415116664865),(1628,75264524642109965081100456),(1629,9335178535360469369037),(1630,684613670927802423),(1631,1040433780786192519),(1632,16108011626),(1633,1121521666105204940),(1634,1008911880251703329),(1635,1121521666105114777),(1636,7890565457472423925014783756255249),(1637,16711688345),(1638,58034306113265254154682432),(1639,11806479192865622130720),(1641,3615971714397513334806),(1642,11806479192865622065184),(1643,1139547610493149365),(1645,609136323207223069424278225070),(1646,16779256023),(1647,36573400654127493898756127),(1648,116009685147786),(1649,74960116241692341310070841),(1651,27808651527885493341773846),(1653,15503909072),(1654,5050916748228279694518374927654944),(1655,132506655072457),(1656,1008893188151312417),(1658,986394433817034909),(1659,1932097572362125344),(1662,8855301933380123099169),(1664,14020088505352482938909),(1665,139104932888801),(1667,1126023616599343309),(1668,1704011),(1669,71636972226331059042861204),(1670,12618117929805699014681),(1672,1008911880251326497),(1673,1085492869622603921),(1675,12987052816778589241376),(1676,614471),(1677,1558296054712647751),(1678,8265123235304366096417),(1679,14057504466034205032536),(1680,10551929453568162258958),(1681,1121528813870399703),(1683,1008885488482263073),(1684,139103322177693),(1685,10588867995857487921174),(1686,132506654998697),(1687,123615100291544634567647238),(1688,114859759342597481028821024),(1689,117269494144196338226946082),(1690,37782289463144991374442527),(1691,1026944424931295389),(1692,8412728726288929980573),(1693,15436529718),(1694,15101296785),(1695,1666400589724794962),(1696,16107618358),(1697,12953395353),(1699,29319808829438021958082586),(1700,1040449723167817862),(1701,139101174407321),(1703,9187347830307059146785),(1704,57491260978446982670728657867993333766),(1706,1693422187489067096),(1707,981904030141407378),(1708,11585037204685372932122),(1709,36573585121568231732281373),(1710,120407194804371),(1711,1932094273827299398),(1712,12618009843414642122777),(1713,12214255663),(1714,12215238710),(1715,72846082531392026856136735),(1717,106115020071065),(1719,1026944420635943057),(1720,8486367044206531452959),(1721,111830250545357214578073655),(1722,1112516116586635318),(1725,1049465169229701254),(1726,127005338452137),(1728,66498447057536491931697290),(1729,9187505475537820049576),(1731,10551947455322220896270),(1732,11745353867),(1733,76473081513328474905436314),(1734,135255433986214),(1735,711654512695975969),(1736,9335079442422691332250),(1737,9297870667657008095262),(1738,132506654949577),(1739,5050929127934261315144297748938774),(1740,4612231007312640450585),(1742,120410952949907),(1744,98416425255046),(1745,8486340043504388104326),(1747,16980517089),(1748,8080619775119255486618),(1749,96217066455174),(1750,1108010867088416903),(1751,1139547609620979900),(1752,8523413693779313803398),(1753,1396148323836420134),(1755,118210050646163),(1757,16107700288),(1758,13651113082135461191735),(1759,11437526291493953937430),(1760,864778000343957537),(1761,986391685037899935),(1762,37781108803955435071840270),(1763,96718677547955175890878481),(1764,824246153117778006),(1765,121510397894802),(1766,9224358442834471370898),(1767,963870386017198219),(1769,1974473),(1770,9187586566722344992934),(1771,1085493968396435590),(1772,1139531116678127770),(1773,132506252042379),(1774,1116950988214444119),(1775,9335092958170382573776),(1776,1008911879848673313),(1777,121510666264714),(1778,132506654998695),(1779,10671595659),(1781,12617969311018801094687),(1784,8855274911783164182555),(1785,130304208887976),(1786,26296202859679909463449614),(1787,11208482951),(1788,986391134678106271),(1789,1026919682832433320),(1790,842269349062525062),(1791,12765556774406822780959),(1794,138554640236716),(1795,1499271),(1796,37783396411922746649804832),(1798,968372336846889098),(1799,4990044759108075033841701679734806),(1800,8264857502583775559738),(1801,981871590654828571),(1802,8265123232005697019962),(1803,118208171581587),(1804,1040449724308774976),(1805,1008912430947172448),(1806,9187519004480523149459),(1809,9335151511560124850348),(1810,12416573609),(1811,8412701701392093651083),(1812,127558852591782),(1813,1135028616763613340),(1814,16711688361),(1815,11342503982),(1816,8855148803294063091727),(1818,11745288327),(1819,100616522416158),(1821,708167595791306957865349406752),(1822,1008911880251736097),(1823,136905372827879),(1824,864778000343892001),(1825,15101149329),(1828,15436333086),(1829,986375739837399146),(1830,9150548933144977547322),(1831,1130522268155568263),(1832,10603585566),(1833,9335174027362191507637),(1834,1117024664621293736),(1835,9298280541963484143790),(1836,1117015863091470423),(1837,1117015867252736089),(1838,120407194804330),(1839,986380138286637190),(1840,1558295504688332826),(1841,68916704736806203980669064),(1842,1008889886528970839),(1843,7121294485151041167390),(1844,931007081019907730490600063032),(1845,9187347845151808798750),(1846,15637799081),(1847,433308333595606010291254722586),(1848,8486484176286260478086),(1849,138555177181353),(1850,139104932995288),(1852,1026944424528707788),(1853,11806461178467179749408),(1854,76473782548150619974631605),(1855,1777865),(1856,9298167906338033598497),(1857,29319808829440772549115933),(1858,9298276038363923882136),(1859,128106460790951),(1861,1040432681274695731),(1863,100615985537171),(1864,1035945574523044011),(1865,62871484833978003927744538),(1867,11745468555),(1868,1008911879848984609),(1869,824254949747777674),(1871,9150449851753615007760),(1872,1116991675178483832),(1873,12953542813),(1874,136355079913647),(1875,12953444525),(1876,8043483027159472398353),(1877,8523413693778843918487),(1879,1135039055613829232),(1880,125359426871504),(1882,15503646895),(1883,1139513522210095258),(1884,29319808829438023770046493),(1885,810742502202212376),(1886,15436873824),(1887,98967590600810),(1888,1026919682631098536),(1889,80273610948655),(1890,9076635854963142344851),(1891,1884207),(1892,1884334),(1893,9150296712871999447073),(1894,15436562490),(1895,16980123835),(1896,10551947467966604615705),(1897,3039519),(1899,1139516821147631786),(1900,76473708761173775380611253),(1901,8855148809893817745441),(1902,1013393482733314071),(1903,9150404801458388541468),(1904,69521130672057825318608943),(1905,131956832206944),(1906,8264852999535111446559),(1907,14631157850),(1908,1008905284121591904),(1910,102266326843530),(1911,102266326843527),(1912,309512515282083774287235506198),(1913,86445058993852977741291542),(1914,15436537991),(1915,5111706994017462670648486566035478),(1916,1040451924875935949),(1918,842269348123074694),(1920,968376736571383955),(1921,1035926881885814886),(1922,16643981359),(1923,16175136913),(1924,11437373169657520111647),(1925,12550774830),(1926,11806208974138932191257),(1928,968367938397724810),(1929,131956428595296),(1930,16107962464),(1932,123709488234649),(1933,9150593972440189042721),(1934,9150666030035837517881),(1935,8486213926217247629345),(1936,299610809168213914324107051039),(1937,96718677800160054364004384),(1938,126453636219014),(1939,1135009371148263485),(1940,37783396389387154447810586),(1941,122408351372412926619615298),(1942,123315045737123898500644930),(1943,123617129618052973334986786),(1945,14352026281799475060742),(1946,132506654679185),(1947,16175079626),(1948,14698545291),(1949,16107405340),(1950,1121530463808970936),(1951,7969930294128740106273),(1952,1135044011470151851),(1953,14631354539),(1955,10670530583),(1956,986393883255758912),(1957,1359918),(1958,188022327369750),(1959,9150593986729276547159),(1960,131954281111616),(1961,1392686),(1962,15975668591229508444182),(1963,136905372786913),(1964,26297162157928486757777430),(1965,128107064770735),(1966,11409866798),(1968,8855446047466539458593),(1969,15436791894),(1970,132505111281839),(1971,1425515),(1972,1026944424864317652),(1973,12765583798204147130397),(1974,26296202859679909463449626),(1976,12987052816778924843040),(1978,12885426223),(1980,37782510941183411803652118),(1981,131956428562528),(1982,103372308143962049745707030),(1987,9076626847211648532614),(1988,9298140877039728304144),(1989,8855419025868774957083),(1990,8117274542246028517515),(1991,123314123386407213708361757),(1992,26296313540142702453317658),(1993,299610809352780439751368302624),(1996,10551974491763392094230),(1997,206716307021912),(1998,79167991570447),(1999,95667175546895),(2001,10201473048),(2002,215421213946507966182341214239),(2003,240186664156269352916145717279),(2004,9298239938639344410715),(2007,9335043392731394293913),(2009,113643491624268673533354039),(2011,139103724822715),(2012,1080962878159519856),(2013,13651032017342168522807),(2014,968361341596401688),(2015,138554640236733),(2016,1135026959979126877),(2017,16175169681),(2020,1040455772025577647),(2021,119857975738503),(2022,132506721984685),(2023,12765628834200420605963),(2024,76472970792329436978536602),(2025,6862891410292029530143),(2027,10551803340134145040398),(2028,8265127751547974066200),(2030,188030850195478),(2032,8855301930079440609313),(2033,1121523866068074662),(2034,8855256894083166822423),(2035,711654513232846881),(2036,1966127),(2037,9150566947541339070491),(2038,8117553800061904306330),(2039,106692020515468872425857046),(2041,356554237623604547965805649945),(2043,27506272462998250329464861),(2044,27506309415035391927640086),(2046,8117553796213345149082),(2047,9335178524913632428186),(2048,139103724593335),(2049,1974497),(2050,8855401009271242760281),(2051,1008923974476578905),(2053,12282224775),(2054,6862873374452841963543),(2055,87421711728779),(2056,8043492068451037167649),(2057,120407731724422),(2058,11584825526706189361181),(2059,981886984019738762),(2060,963853891262038105),(2061,139103322202320),(2062,27506272444983853027999766),(2063,842273747645841542),(2064,16644964472),(2065,74962256293718160435437736),(2066,15503646766),(2067,12282355881),(2068,11585118260681968443421),(2069,15906504909),(2070,132506655138007),(2071,8892371100401353335003),(2075,131956831944768),(2077,26296313544650700127199261),(2078,29319808829440770737152022),(2079,26296313544650700127199258),(2080,1400667868462891030),(2083,9187505471138766872729),(2086,7084369463005371957271),(2087,8486367051903113371681),(2089,58034269170230913495998497),(2096,1884326),(2098,9335151504965135564988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521491 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43e4dd8489161d 0x11a42a8843917a5 0x43c08b42ff8856 0x230a087c0f90156) (w 0x120c24486191cda 0xb408787db1c52 0x3e40558117005e 0xbfc50b85c2821f)) (q (w 0xbc088810f0a6e 0x10ac07c80ab022e 0x45c0169060821f 0x25d217fc0ab01f2) (w 0x3c9c47142c7858e 0x2ebc27543ed87da 0x25b44a3850d08d3 0x18545c88f668c2b))) (q (q (w 0x185634984710042 0x1234319cd811931 0x133c26a861501de 0x38a434984250972) (w 0x15742a882ff1b1a 0x34c587846f08a2 0xb40038111093e 0x3e40558117005e)) (q (w 0x3e242dd40ef821e 0x266c275410f9016 0x2ac07784bc85ff 0x185618c8b1c81df) (w 0x19b643281c91049 0x11ba31fcce10c7d 0x18fa33ac0ef09ee 0x3bc1068675087a)))) (q (q (q (w 0x14e45878f248c7f 0x307425680ab0c7e 0x83433a843d19c2 0x195a31fc42b01de) (w 0x178427c8ce1174a 0xa5a33ac4f708da 0x179c46446af9e86 0x1abc6d846b591a2)) (q (w 0x1abc11846b9841a 0x13dc07c802d0d72 0xa6a07cc63f01de 0x18fc27b8ec91e86) (w 0x83407780f9183a 0x3e621f846e81df 0x5fc26884cf0b85 0x355a14dc42b0463))) (q (q (w 0x27a42e385c516ea 0x134621580ab0226 0x2c3c26884f10b8d 0x372c2e0429b8536) (w 0x3bc14d81090156 0xa6c08480ab1726 0x16846e4429b81de 0x3bc08480ab13aa)) (q (w 0x3a5c1128e9089a3 0x165c37d463f8532 0xa6a357ceb51b56 0xa5a118c42b0462) (w 0x2ac357429b8c7e 0x18fe0778109020a 0x242c471862d121d 0x18b642389011212))))) (q (q (q (q (w 0x13a231fc63f1185 0x12f2357c5bd1496 0x2a3c18446b99e72 0x4a184c311064e) (w 0x1e743b88ad10116 0x34c1f8802b09d2 0xb340fd80f5093e 0x784268850f1b56)) (q (w 0x114c1148da10612 0x2ac077810519c2 0xac2fd8ec68057 0x33846d582cd1702) (w 0xae05580ef020a 0x4c3dc877115a1 0xac238848d0b7a 0xb3428781e10612))) (q (q (w 0x338422982291b42 0x3bc08280ab1b56 0x3b82015c63f09a2 0x133c2698e5b17fe) (w 0x78c23885390b7a 0x2f1c0db41fb8856 0x193480384ea8453 0x8a40fd87af0f2a)) (q (w 0x11a20fdc5a1093e 0x11c42468e99060e 0x2ac06986b9093e 0x42407a83370462) (w 0x3bc015863f09a2 0x1abc5ff8e5a8453 0x11c42e583f1080e 0xf9426784d30f7a)))) (q (q (q (w 0x78c0fd82cd0972 0x3d4118849f01a6 0xac31f84d1020a 0x8a405580ef0212) (w 0x11c41f886ae83c7 0x143c2cb846b08de 0x2040f18e99104e 0x127c069802b0452)) (q (w 0x3d419b82310156 0xae26880ef0212 0x1dc4568829b0599 0x252c27483270f3a) (w 0x133c2698bff1cb2 0x1bec24685391016 0x134424f80d308d6 0x20bc19b89010c7e))) (q (q (w 0xac50885a101ea 0x3bc0848231020a 0x2b1a040c42b0156 0x10f425b83e50f7a) (w 0xac508810908ca 0x8c407781050156 0x2042468e9883c7 0xcdc1f881e308d6)) (q (w 0x8c4077863f01ea 0x4240158a110b96 0x8c407780ab020a 0x2061078f5c8057) (w 0x12da07ac74d0b75 0x6da082c3e90872 0x373c082843f0aba 0x416077802b0156)))))) (q (q (q (q (q (w 0x12b421e86751e49 0x78e07781070156 0x13dc27c84f118e5 0x14ba0fdc10503c6) (w 0x17c18180ef0056 0x7ec1f4843f041a 0x12f2015c10503c6 0x2ac077802b01ee)) (q (w 0x78e6d58880820b 0xac0798105087a 0x3ba015c0ef0156 0xac2374105836e) (w 0x7ec01781e283f7 0x3bc055810502e6 0x3bc055860e81df 0x34e2015c02b08de))) (q (q (w 0x10ac44d40ef8856 0x31621580c4820b 0x78e2158bc11bf5 0x1a9c355867b058d) (w 0x1a54661810c83f7 0x1acc332410d8856 0x22747e083de8453 0xfba118c93b1232)) (q (w 0x10ac50e429b8856 0xc1e2158a1e8607 0x2d9a184c42b1321 0x10ac52243e58856) (w 0x5fe215817e87df 0x2aca229c42b16d5 0x10ac4d444698856 0x12f621589ac896f)))) (q (q (q (w 0x2ed2268c42b16dd 0x10ac00544e98856 0x13c6215887e8017 0x316a27bc42b1985) (w 0x10ac4bb44f98856 0x157621585928a5f 0x2f622c9c42b198d 0x10ac6d645978856)) (q (w 0x172e2158c688b43 0x106a2fdc42b0ead 0x10ac599441b8856 0x18fe2158d908c1f) (w 0x285a33ac42b1b15 0x10ac29c46af8856 0x1ae62158dfa8a73 0x1e12185c42b0615))) (q (q (w 0x10ac5a646db8856 0x1b862158d6e8dbf 0x40ba373c42b1d81 0x10ac07546eb8856) (w 0x178e21585e281d7 0x3f42376c42b1559 0x10ac5ac472f8856 0x1cd62158b748e67)) (q (w 0x34da39cc42b1935 0x10ac823474d8856 0x1dce2158a408eaf 0x31b23bac42b20c9) (w 0x10ac11047778856 0x1e062158b708443 0x212a3c2c42b1cf1 0x10ac4d7478d8856))))) (q (q (q (q (w 0x1e7e2158d828f27 0x336a3a3c42b0e8d 0x10ac26c47a38856 0x1fb62158d0289b3) (w 0x332406c42b1355 0x10ac19440cd8856 0x27e215809e8653 0x1d12410c42b10d5)) (q (w 0x10ac75847458856 0xdc621583709063 0x12122fcc42b0bf1 0x10ac2ec44858856) (w 0x212e2158f688bb3 0x344a008c42b0021 0x10ac21648518856 0x11e2158046885b))) (q (q (w 0x16620fbc42b03ed 0x10ac71345998856 0x21ae2158dde90bf 0x1b02031c42b00c5) (w 0x10ac09846c18856 0x1f3621587cc8263 0x3a43ac42b1cc5 0x36c6df400f8856)) (q (w 0xf4c71286b88857 0x3ba243fcbc11706 0x2b1c5c183d11682 0x8ba440cac71c4a) (w 0xcdc5fd8e731e82 0x220644083d29123 0xe861e883a115ad 0x2efa3f9c7f31695)))) (q (q (q (w 0x704073892f12fa 0x47c61a8120912b 0x14d404d48978892 0x1f5c0be86a69137) (w 0x2bc473583cc82fb 0x3f72030c86500c2 0xf6c69f48ad81ce 0xa0c7b348bd87b2)) (q (w 0x235c1d088b291af 0x14344f688809167 0x1f3c3cd84e70a0e 0x1a4c15a891d0cee) (w 0xf544f886f71222 0x139a46bc3d907b6 0x24540ec850d175e 0x1234244891d100a))) (q (q (w 0xa647b2889108e2 0xf5443f82971092 0x3172402c2ef07b2 0x352208ac1150056) (w 0x146246cc5fb0202 0x3f3448f891d0bfa 0x1ae442483b313ca 0xf4c5c1887f0622)) (q (w 0x2a24801888107a2 0x45428386f507fe 0x239446b88051222 0x70c42443b397be) (w 0xecc801888110fe 0x201448888d910d2 0xece4598f6717be 0x10cc28cc4f70229))))))) (q (q (q (q (q (q (w 0x21a43cd88ac8867 0x244445e820b0f9e 0x262105c693123a 0xe1ee8003046e) (w 0x24545a7848910d5 0xc3558fb30a0e 0x1e543aa87d71e12 0x21a40738f4d0f3a)) (q (w 0x82c48f802702da 0x1a4c488891d0636 0x178432886f713e2 0xe14183b311f6) (w 0x8843668f0d1051 0x1f2c42489150ce2 0x1e5c2bb85730ee2 0x39c7a68ac30f3a))) (q (q (w 0xf641ed83d707aa 0x2641d288688133 0x247c14183b311f6 0xc36389130d8a) (w 0xc6c57288bc8133 0x348c28385fd123a 0x26448881151966 0x23ec00186c5123e)) (q (w 0xe7b3820d0766 0x34c07381b910d1 0x19dc3e7879b1e9a 0x23941ec83db056a) (w 0x114418440998006 0x21220b6c11507fe 0x267409e81431b02 0x135c26d8471091a)))) (q (q (q (w 0x12f4228846d167e 0x45428383ff122a 0xf5c06b85e71226 0x5b441481c707b2) (w 0xc47280991222 0x2dfa105c3b311f6 0x179c489820b0e66 0x5b441481c701ae)) (q (w 0xecc47d83d907ae 0x4541ff800311ca 0x2362001c0991222 0x1a6400188690b42) (w 0x24647b380991222 0x350c6b581e28007 0x15740b2819e8133 0x82e5a885bc83c7))) (q (q (w 0x2a9c1f242378fae 0xf5632589188767 0x452001c003122e 0x191448c43d78a46) (w 0xeca001c0031236 0x17021d9c56d08e2 0x3d9c48c43d990d6 0x245c00188cd1d6a)) (q (w 0xe0c80a400387aa 0x4542978a1a87ab 0x45428d84bc87b7 0x1cd45a743dd87fe) (w 0x1aa433f823c87cb 0x714433451b8d56 0x16863fa88271006 0x10a608a84291965))))) (q (q (q (q (w 0x114a081c1030995 0xcec05445c19746 0x2a3449440a98d2e 0x19fe28785bc8ce3) (w 0x25222ffc5810bfd 0x1b362b685891ee2 0x2522290c3ff0a41 0x21e467e81cf0dc2)) (q (w 0x14ac26047339216 0x138c409452b822a 0x3b6c0e181bf1292 0x26ea3e7c85710f2) (w 0x22bc4b848058996 0x21e45c48bcf12e6 0x20a647a82b510ae 0x24b4424c0e7119d))) (q (q (w 0x21e436187cf13e2 0x24b23e7c13d11ea 0x204c0df8bf10996 0x25243b0870b03ee) (w 0x1f3c4b980912052 0x21e405389571142 0x20dc47a82b510ae 0x5bc0bb81651052)) (q (w 0x29b23e7c003027a 0x39ec4968f1d160e 0x1c2c3b48bf1125e 0x2bac1ea87610eb6) (w 0x20dc3e7890b136a 0x2bc053813d1052 0x59442b816f10f2 0x5dc47a82b50bc2)))) (q (q (q (w 0x2c8c7eb40af91ba 0x23d443c813d050e 0x2bac0bb89b510ae 0xb340b2816f1216) (w 0x25240fb88128f9f 0x29c49380ae90d3 0x24b2056c9bb015a 0xcdc26588dd1f22)) (q (w 0x4f405682cd0f9e 0x23d40b78879014e 0x21a2056c9bb02ee 0x21e476d81c3037e) (w 0x59405680af90ae 0x262445140ad82de 0xc66484728f9f 0x302c4cf86a888e7))) (q (q (w 0x22b64c482cc90d3 0x3bb2459c96b0c9a 0xb3445982c3040e 0xb0e4b5800d0c9a) (w 0x2bc47dc882b1375 0x22ce16182bf1186 0x2bc0e784931291 0x33d4485449390f2)) (q (w 0x22f643c80af039e 0x26ea466c6c70835 0x233246bc6c7185e 0x212c5e148cd815a) (w 0x37ac14d85071882 0x24b424f84b10aa2 0x1abc236484b8872 0x22f457385ba91b3)))))) (q (q (q (q (q (w 0x15b43da88d91292 0x1cd446b8bc2917b 0x22f41f883f709da 0x39c466884b167a) (w 0xa0c10683a510f2 0x22cc3cd88dd125a 0x2b400688b31146 0xb043e748bd8d8e)) (q (w 0x154420d42c1801a 0x1d144dd45518aa6 0xa641078f588aa7 0x27d23e7c46f07e2) (w 0x2f0c2de455b8ab6 0x5fc3d789490c66 0x212c236879508e2 0x25943a28c4107ee))) (q (q (w 0xa6c2ad88dd0c96 0x12c4259800d0872 0x2ac0dd8879014a 0x2b4106896b0aa2) (w 0xad407387ce814b 0x1b1c49388f511ba 0x154405285670df6 0x24b4058849f0012)) (q (w 0x2b40dd88790966 0x6da052c8c30156 0x83c14c40ab815a 0xad4461874f05fa) (w 0x1af22a8c0d311ea 0x15742b184390b26 0x187c3498c410cf2 0x25ac1888f1d1376)))) (q (q (q (w 0x25cc485838505de 0x2c722adc8f50576 0xad4106855b0e66 0x23d415d89731216) (w 0x20dc0e386148ab7 0x21e406985510ab6 0xaec4b9890b0156 0x154647a80ad014a)) (q (w 0xc6406b81c71639 0x2cc05d88370ab7 0x21e447a890b0aa2 0xaec4b982c30156) (w 0x47a2a8c0ad014a 0x39a40e281310e76 0x154c38d87d71026 0x2c643a98a27100a))) (q (q (w 0x30405a82bb11ea 0x2cc05d883701ae 0x21e405680a50586 0x38b47dc45538156) (w 0xc4418f897108f6 0x2fc05d88370aa6 0xb0c05280ad0166 0x11ec77642c38aa2)) (q (w 0xc444618551001a 0xf3c6a180108aa7 0x2f0c75786a88c2b 0xd2430a463392e2) (w 0xaec07884870c66 0x13da30ac0ad014a 0x2c4c260855d131a 0x1f5c30a81110852))))) (q (q (q (q (w 0x154c58c8a271376 0x242a882c301a6 0x2b4052820d001a 0xb0e05582ef11ea) (w 0x10a66f888291375 0x22bc2b286cd12e1 0x1c944b987af0d86 0x24b40738bf116d2)) (q (w 0xad410689bb0a56 0x10a441b885711ea 0x21e416180af1be2 0x2ae05680a50156) (w 0x2ae055854111b9 0x242c161c8b319e9 0x2945c680af0926 0xb0c05544298156))) (q (q (w 0x44434c89ba8587 0x350c60b80d10166 0xa6c2d784830dee 0x2cf41618b9b0582) (w 0xe6c7dc8a6b014a 0x2bc405688b306ea 0x25c2068c0ab0d8e 0x20dc0888d9919ba)) (q (w 0x1fbc56c89708927 0x192c4b288bd0c1a 0x15b4160820d12d6 0x25cc1be80a5167a) (w 0xdd41cd8fb914d6 0x1b1c57880ad1166 0x3c424945518156 0x2524059855106f6)))) (q (q (q (w 0x25cc068858509be 0x22cc1ba8a6b06fa 0xb0459e82c310ae 0x2ac05680a50d8e) (w 0x2c4c27b84c081a3 0xf144dd876f117a 0xb04106800d0012 0x2b405586c71736)) (q (w 0x3444858429014a 0x29446b8f1c814b 0x1b1c160837506fa 0x22cc06880ab015a) (w 0x282c1ea40a59186 0x2c6c41f40ab9f32 0x34629a874c815b 0x10b2160c3190159))) (q (q (w 0x2fe2068c6c101a2 0x33f2161c0a50d3a 0x36f21bdc8370dc2 0x18945dd44298f96) (w 0x6c4730807900ee 0x228447a8a9f1f76 0x1aa2249c0e7127a 0x67c757839f1e3a)) (q (w 0x1f5c24981630606 0x1e543968a7d0f96 0x12946f5879d0f2e 0x24b44b884410b3a) (w 0x141c292853709d2 0x21e4052893d011e 0x2ec2a088dd171a 0x110636086e11026)))))))) (q (q (q (q (q (q (q (w 0x25cc10286db12e1 0x20dc2a088dd0b3e 0x18c49684a50882 0x3602249c0a5127a) (w 0x5fc09e80c18182 0x1cb42e28c5308fa 0x170c28388c50f3a 0x204c031892d0926)) (q (w 0x20dc052893d001a 0x2e3443c84411dba 0x34f2220c54111ba 0x1d0c220848b0f02) (w 0x4544dd44418882 0x23d454f8c3e88fb 0x398468c84ee8927 0x1c9c53e893d094a))) (q (q (w 0x3e2c0d58729146a 0x2e3443c80a50882 0x1a5458987468a6b 0x34004852317da) (w 0x18a402981e88aa3 0x29d418e835f0716 0x23d424982b5070e 0x1c9c3ae885712ae)) (q (w 0x26ea029cf8b0356 0x15444b880531f6e 0x24f4420854f0ada 0x3e2c0d5872714fa) (w 0x2e3443c80a50882 0x14e1418535125a 0x29d41888c151e39 0x26ec7db88f50926)))) (q (q (q (w 0x1c9c3ae82ef0d42 0x2942208f8b0356 0x14d44968b8d10f2 0xd4c1fd83068aa7) (w 0x1a542a884fd07f7 0x127c2a989710a46 0x14e29a892d00a6 0x3400485231625)) (q (w 0x154e30e896a8aa3 0x3abc4b885511375 0x15dc2a685530d9e 0x215c49e805312e6) (w 0x6ac3938a4d14fa 0x21e405284411f16 0x230c29a892d171a 0x14940c8892c80a7))) (q (q (w 0x25cc2bb87430a0e 0x3b6c0df881309c6 0x3e2c42b893d00a6 0x2945c688790882) (w 0x149458989ba80a7 0x39c496800d1dba 0x245c6887900a6 0x83470e84c080a7)) (q (w 0xb0c4c48f01113e 0x25c2161c05311ba 0x19e4757883703da 0x12944208a0d01b2) (w 0x25cc2bb82c3125a 0x21e47c58857127a 0xcdc4858aeb014a 0x2e34220805311ba))))) (q (q (q (q (w 0x138c71888ac83db 0x210436b80d9106e 0xcdc4858aeb10f2 0xc3c4dd42c3894a) (w 0x23d44da82a1059a 0x237419b890b15d6 0x2942208f8b00a6 0x20dc271881301a6)) (q (w 0x7b45c6887901b2 0x25ec197830a8a6b 0x20dc29a898915f6 0x237443c80d301b2) (w 0xc2e0f68b8d00a6 0x28d446285070b85 0x15b418581ab0e52 0x21e47c5893d0586))) (q (q (w 0xcdc4858aeb014a 0x2e34220805311ba 0x166c2e242c383da 0x14844dd430b8f0a) (w 0x1a74291820d065f 0x14c46e82c3125a 0x42c2cd86ec8883 0xb0c496869d001a)) (q (w 0x170c0f6805311ba 0xc380410b8882 0xb0e001870283db 0xf82220c0030b05) (w 0xc3be43e18006 0x14d60018a588a43 0x1cda2a6c0030efd 0xc37c45518006)))) (q (q (q (w 0x54600181508aa7 0x34ba1efc00307bd 0xc79545778006 0x16160018f2c8b07) (w 0x180a048c0030121 0xc2b4459b8006 0x16760018f8e8ad3 0x130a0acc00302b1)) (q (w 0xc11d44c38006 0x167e00187788477 0x320203fc00300fd 0xc66445af8006) (w 0x15e600185788c07 0x225a2b7c0030add 0xd544ea40038006 0x18760d38ee48c2b))) (q (q (w 0x196a319c6931ba9 0x1b0c7ff465b834e 0x91634c82448d9b 0xd2a1a7c61d069d) (w 0x1b14621434b866e 0x176634985d88d9f 0x2e3a018c1a70061 0x188437146d7801a)) (q (w 0x1b8e37a8d8c8c43 0x395a376cbfb1019 0xcdc65146f997f6 0x16662cc80468e03) (w 0x176a0f9c33703e5 0x208471e45db866e 0x1cce19b8ace8e07 0xd9226cc6c309b1)))))) (q (q (q (q (q (w 0xcdc5fa436589ca 0x1d16106852a8e6f 0x5cc4d3802b0ad5 0xa844844747887a) (w 0x2a8a150c8771022 0x3ad47b347799d6a 0x25b419e8aec8efb 0x141c28690070eff)) (q (w 0x371c3b787b50b7a 0x349c4a3847113aa 0x242479b846b16b6 0x14143be896f066e) (w 0x1de421e8eb5059a 0x79675a850503ca 0x7923c0c3ff167d 0x1bea0f2c7811552))) (q (q (w 0x1e0621e800709ca 0x1f3e4e08d671c81 0x158c71b81430765 0x3af46418299138e) (w 0x3b347638931059a 0x14e4256885f1182 0x141419b8f3708d6 0x1e044ea8b270d3a)) (q (w 0x106a0f2c43d03ca 0x10f40f286c702f2 0x1c37d41e58a82 0xac11643b3887a) (w 0x15064e78466845b 0xf6c555832912f5 0x288c6ec85670536 0x1b0c21e8aa902f2)))) (q (q (q (w 0x1cbc2a0432983ca 0x1a746ec802b07de 0x346e6856b0ace 0xf6e0f286c3087a) (w 0xfd4236842309f9 0x1582211c55507de 0x1a745ad8423045a 0x1b0c21e800d000e)) (q (w 0x8b61ed832903ca 0x14143818f670541 0xcdc377837d1536 0x5a409e82cd0e8e) (w 0x158449284d3061a 0x10f411681e50d86 0x25e41f7422d87b6 0x8b60f2843d045a))) (q (q (w 0x8b420d89e30c25 0x79621e81e50d86 0x38f2100c201045d 0x3a1c4ae422d84ee) (w 0x1b0c14b825b0532 0x2d6c2378c830836 0x2fc212dc1e5087a 0x13e213bc0e7146e)) (q (w 0x27dc43d42a1861a 0x39c6a04329965e 0x21fc1de43db952e 0x1b0c75383d11706) (w 0x10f4641841b0d8e 0x2b2c2078be2877b 0xfbe21e846b001a 0x3812207cc8304b6))))) (q (q (q (q (w 0x21ea211c2991d0e 0xb1c07382b51622 0x139c2778a4911ce 0xb1e010879d0fa2) (w 0x1b0c0f2842308dd 0x3a5c21e8c830836 0x134e2978fec8847 0x6dc021858f1c79)) (q (w 0x15740658f8c89cf 0xe742968d408197 0x32409a44f9878a 0xc440db81170086) (w 0x32c1f6862d09f2 0x390c3c984d309ce 0x1b0c235847112f2 0x79421183bd0d8e))) (q (q (w 0x3414c8469043e 0x93c003825b0df6 0x320c20d829700ae 0xad41ce4057887a) (w 0x6ec54b80e71eb2 0x158c24f802b1a82 0x83c02b840f0e6a 0x106c36384230532)) (q (w 0xfc412d80211906 0x79421e846f12f2 0x10f479b88c28057 0x2d6c76340578056) (w 0x23cc791896c8193 0x32e4b788db1212 0xb3208bc43d0835 0x32621e802b0192)))) (q (q (q (w 0x20440e68f9f1a41 0x3d9c56388db10ee 0x134c34882c70e5a 0x841f784b90766) (w 0xac006849f0192 0xfc423586c70d86 0x79408b843d08de 0x3e7c6e240c980ae)) (q (w 0x23cc43b8855056a 0x7367b3896f11b6 0x15c064885f1932 0x25e436386c30056) (w 0x6dc0f28117087a 0x15c28288c280af 0xac76440578056 0x1abc2c385308193))) (q (q (w 0x3cdc64c41178b16 0x5cc0b4843d0a0a 0x1924057425b80ae 0x5a401582cd04b6) (w 0x2182057c05702e6 0x96e02b81730056 0x183c24f82771ac9 0xfc44bc813d0056)) (q (w 0x8412d80af08de 0x79421e80c916b6 0x14140e640c980ae 0x5a401580c91186) (w 0x15c057817302f2 0x154c29a405783ca 0xbe457f82b7015f 0x170c35785c68193))))))) (q (q (q (q (q (q (w 0x5e618d8c4e82d3 0x33520e6c0d31325 0x13c1ad41e593b2 0x1b8441b404f86b2) (w 0x73c0e3894904b7 0x242c43c8aeb19fa 0xdfc1c081e884ef 0x1c9c3ae8a7506be)) (q (w 0x124a15bc2b5035a 0x3562163c31901ae 0xd6e39385e70eba 0x840738bf1094a) (w 0xbbc4b5820d0a56 0x17ec4ea43b3856a 0x12c0f443bd81a6 0x83429589ba87df))) (q (q (w 0x3db44ea82c7106e 0xb1e47a82b5153e 0x1b52207c0770b35 0x562135c38d04d6) (w 0x1240908093002e 0x5c2b884c28127 0x47c2dc85bd0826 0x1d4c38d87b50242)) (q (w 0x22fc17c8bd10092 0xa0acc0d70392 0x16e42de801702aa 0x1ed409081ab13a6) (w 0x35c0e4871b0e16 0x15c43378bc88007 0x1c542a983e102aa 0x25426680b90e26)))) (q (q (q (w 0x48408f84170032 0x32200bc2cf0392 0x55400e85710822 0x6ac4e985b90b7a) (w 0x1c6438e87250f72 0x1d8c35582fb002e 0x56400187df0ea6 0xe28b81c901ae)) (q (w 0x1bfa00bcb830d71 0x37dc6d540958aa6 0x2e614c8b8d1b12 0x89c10f8bd7002d) (w 0x33c414c8e490232 0x4642d880b9198a 0x3cd41a840c98392 0x17620acc3370232))) (q (q (w 0xf4c5c18159068e 0xa147d441599782 0x24f401090050322 0x2c2c0698107027a) (w 0x379c0dc81b70f12 0x4642d88159171a 0x41e19b82cd0c92 0x6dc24681930111)) (q (w 0x2154083897b07a2 0x3d9c0ea83370072 0x37840e480c910c2 0x16c40648f670232) (w 0x77c0648f671022 0x6e471a8daa8193 0xa3c1664107971a 0x1c341378db306b2))))) (q (q (q (q (w 0xfc460141598eaa 0x379c4dc83e68323 0x77e07681b88327 0x2ca10fc9b91999) (w 0x168c43c428583ae 0x238c0e78864851f 0x21f40e7890e859f 0x98c100829887cf)) (q (w 0x10ac63286aa8403 0x1e743ca87550fae 0x83470783f109da 0x383a20bc31f01b6) (w 0xcdc20b802107fe 0x17f46594423841a 0x83451387d70d56 0x307426581ee887b))) (q (q (w 0x101421180d30056 0xcdc20b8021041a 0xc7c06b8bd08057 0x2724595835e8847) (w 0x108e15a842288d3 0x124e53a89d71cf5 0x130e3a9876108d1 0x1342518515015d)) (q (w 0x3dac2dc85bb0886 0x1e9c3da81ad1802 0xbda057c5750e16 0xf3414a8311041e) (w 0x29d41af837d049e 0xa5615a87530ec2 0xede1db85cb1cf9 0x238a14ec29d2049)))) (q (q (q (w 0x190a221c8ff02ae 0x2192251c0fb006a 0x15cc79444cd9fa6 0x209441d8157056a) (w 0xf441be839f076a 0x3f64416881b1072 0x3f9c6a783370072 0x207a273c5b10192)) (q (w 0x139e27380c91f7a 0x177227cc4a9105d 0x14ae27385059c2e 0x6dc02a82490085) (w 0x213c0e8880b1812 0x6cc27384f90a56 0x3674761404389ce 0x6cc06290168367))) (q (q (w 0x6d20d9cc090086 0x9260ba8df91c1a 0x7c41248ed70b59 0x30240db815f1b6e) (w 0x9241b183d08493 0x6ce02181b3036e 0x10c0d98bf31c85 0x12243ea87848367)) (q (w 0x21540e888131386 0x19247b3864f00c6 0x139c27c828309ca 0x6da0d9c1b30086) (w 0xcdc08a8c091b46 0x6ce0d982cd1956 0x10c0d98a8b08a5 0x1ccc29187428087)))))) (q (q (q (q (q (w 0x4bc76d41b3818a 0x6f45cf824b1c0a 0x13e40d980a318b2 0xf44170804309ce) (w 0x170a097c0c507a6 0x124424b8453060e 0xcca097c12f0616 0x2204021812f00c6)) (q (w 0x2f0470d412f89ce 0x9144a241b389ce 0xf4c12582430c9e 0x4bc16684e70366) (w 0x17042e141b3818a 0x4be0978ac0848b 0x3b6c24d84590f09 0x6cc1a78245025e))) (q (q (w 0x18c678412f8086 0x10e021812f0666 0x6fc40986450ff5 0xfc715809b1e76) (w 0x10c03185250b86 0x10c29285c3022e 0xfe021811d2006 0x22aa04dcd430085)) (q (w 0x1eda08bc3ad0762 0x258435487d90c3e 0xdf418883491d42 0xad42da83d30016) (w 0x4408b88ef1dd2 0xed41d683b1020a 0x10c19b803907a2 0xee2008c09b007e)))) (q (q (q (w 0x2b6479487f10352 0x23bc15a8ccb1d42 0xeb41d88e67022e 0xe4021837d076a) (w 0xf44008809b066e 0x70c77440119d46 0x1fc2082cb9f16fa 0x160415a8ad902b2)) (q (w 0x288462c8e81099a 0xd141a4810510f6 0x10c19b80390622 0xfc43783d106fa) (w 0x45e1e98011107a 0xfc008809b0209 0x26c13e8fc28137 0x70c79d409b87a2))) (q (q (w 0x3c5404d81170022 0x26e5c1803f0136 0xda08bc21118fd 0x326201bc52901f6) (w 0x27cc01f809b0022 0x318c58840118086 0x1174041403f8a96 0x74442340438116)) (q (w 0x212041c88f1006 0xd471e830900da 0xff421740859382 0x1b4035829b0016) (w 0x23601a808c80d7 0x4404685c71381 0x302400885cf1812 0x302400885ce811b))))) (q (q (q (q (w 0x1d340cc80368137 0x31c03540378b92 0xd425181390266 0x26c07d80371382) (w 0x3cfc6048011011a 0x251201bcc090022 0xb3c475406ba09e 0x442928084811b)) (q (w 0x168201bc0371812 0x3314042cdc1018a 0x302400880370137 0x14943a685c2806f) (w 0x442d089c11c82 0x47601b84271812 0x31666280c51b81 0x3024008811d006a))) (q (q (w 0x30240088084806b 0x1d3425d8c78810b 0x2406385c30b16 0x21429280fb0266) (w 0x33c2e1411d806a 0x14943218133023a 0xd4004808501f6 0x33e3228d10810b)) (q (w 0x4cc063877304ee 0x38f4662803501f6 0x21400889c1006e 0x147c3c940359812) (w 0x21466289c1006a 0xd60088c09006e 0xde25981650ac5 0xa02042c3e71299)))) (q (q (q (w 0x45207dc01113e6 0x141407d411d8a0e 0x3dc0648c22825f 0xbda097c12f0022) (w 0x231c79241338622 0xd4097900f0bf6 0x20c25440fb81f6 0x27cc25440838022)) (q (w 0x44446801303ba 0x4e6f38e17006a 0x3ec00989f30105 0x114c22b80888027) (w 0x3ec2458e430b8e 0x14c3c440138026 0x3ee11a8a508107 0x4540358647051d))) (q (q (w 0x4540358f7b0022 0x2704240848d0612 0x4be0098011198a 0x122c2d080d11c81) (w 0x4be0098011025e 0x442d08f191381 0x66609785c682b3 0xb343358e6d0c2d)) (q (w 0x4bc323864f04ee 0x44009819900d6 0x1e3c43a85908353 0x38f40d483e30076) (w 0x56401a80110332 0x22201ac013025e 0x14a428f829b00da 0x149471e812f02b2))))))))) (q (q (q (q (q (q (q (q (w 0xd60098011006a 0x31201dc64b1a21 0x4c0088159006a 0x3b2c4864035825e) (w 0xee01d806a80db 0x4bc01a80110cbe 0x22608a80358026 0x22428f85290cad)) (q (w 0x26c01a86990bc2 0x2cba008c0110026 0x1eda009ce9f0396 0x26e40db815d02b6) (w 0x37840ed8855006b 0x2262d889091a22 0xec41d68d431d7d 0x26e04483d10112))) (q (q (w 0x26e04d80c91069 0x6dc0dc805501a9 0x76440880890cc2 0x26c42a81d5106a) (w 0x1540ef87b680ab 0x19840ea88351372 0x21a02ac09b10aa 0x12347e181b9024a)) (q (w 0x602043c8c307a6 0x6e42428c8301da 0xd472e8087036e 0xebc7e08190806b) (w 0x17423780d3079e 0x24ac0078ebf2026 0x3a9c14c87b70372 0x6dc5c689b902da)))) (q (q (q (w 0x20444b584791376 0x3afa007cd43006a 0xcdc46d8d4b004e 0x15c3db40879a86) (w 0x34c276892a8137 0x30440dc89f307e2 0x1ebc3ca89b90f6e 0x154725893b025a)) (q (w 0xae43bd87c4818b 0x9ac0288447086e 0x4f41c78d010ab2 0x15453381b510aa) (w 0x24ec07680351022 0x1c343d08a4d1aba 0x1ee43d787b10e46 0x357449d8fc1025a))) (q (q (w 0x25bc02a8651018a 0x3e00788c2806b 0x3e00780870069 0x1af471682e91d7d) (w 0x37744954035879e 0x25b2028c6990d26 0x31628680879996 0x3c4f980d59256)) (q (w 0x29a452987b6801f 0x3e00788f31372 0x242092cb6d0599 0x25bc1d088f3056a) (w 0xcdc46d8953113a 0x26442a800f10ee 0x2f454a893a825f 0x1ba429c80af09aa))))) (q (q (q (q (w 0x38c06e83cd026e 0xd14332866b01a6 0x8bc6bd8295119e 0xa64777814301fa) (w 0x1544a9889d11e6 0x332c4b6800f10ee 0x9c04c88550dea 0x26ec76382cd025e)) (q (w 0x1eec19b88db0d32 0x26ec166812f004e 0xcdc46d86991d8e 0x298c5b6896e825f) (w 0x29dc057893a82b3 0x233c4b780e301ba 0x50c04880af852a 0x21540ac88f3056a))) (q (q (w 0x3b1c4dd82cd0132 0x236c02a8953113a 0x25b40078877066e 0x454097815b9996) (w 0x50c2ff80ae825f 0x254c44e809910aa 0x21dc19b88db00aa 0x141c665896d001e)) (q (w 0x83419b87a3025e 0x1e8a057c12f0a3e 0x1d1405788f302b2 0x4bc28f820d066e) (w 0x1f9407540af82b6 0x13cc66085e308fe 0x14a428f80af0d32 0x2be665812f0612)))) (q (q (q (w 0x2152075c25f1569 0x14340a2896d0f16 0x3b3c7e087991082 0xcdc46d80e700aa) (w 0x24ec252800f10ee 0x2152097c0af1256 0x3f042ba831117aa 0xad40ab8ce71eda)) (q (w 0x24ec252812f11e6 0x2bc49580e700aa 0x3c43b833711b6 0x1d7460a8a74825f) (w 0x2fc47b687270622 0x21dc057892b00aa 0x236c47982b5001e 0x2fec320415b866e))) (q (q (w 0x31c13f84630d1e 0x67c0d086f10dde 0x50c42a83b51f5e 0x3c43b815b027a) (w 0x56e09786c311e6 0xbf47b8838b01f5 0x1d443d78a75070e 0x1c9c39487250eba)) (q (w 0x21540a18f992076 0x22740ad856d0b2a 0x4641df805512a6 0x21dc057892b01ce) (w 0x23cc15a812f001e 0x3ea0adc33711b6 0x9ac17e8f710712 0x29343a887af14ea)))))) (q (q (q (q (q (w 0x1c9c39487250eba 0xad40738bf11eda 0xe3407083e081f7 0x3861958a510eb2) (w 0x142c07082d105a9 0x3dc42dc82350a12 0x1d443d78b1905fa 0x1c9c3948725149a)) (q (w 0x142453040e1856a 0x1fa0c0c4a10d02 0x16ec149801d08e6 0x1fbc3aa87b505fa) (w 0x740f641918fe2 0xe343aa81f905fa 0xc7418a8ad90f72 0x34840c880871ee2))) (q (q (w 0x3ec0a7815301c2 0x25bc0c083bf0232 0x39c47982b502b6 0x3c43b80af1256) (w 0x254c02a833711b6 0x3dc404340e1913a 0x38460587530f6a 0x236c47982b500aa)) (q (w 0x24ac0078877066e 0x16cc12940e1815e 0x7c04e411988e2 0x37ac0c0c5bd0816) (w 0x37d402480e7174e 0x1d4c3da879b1eda 0x314024c2b51816 0x23cc02a8953113a)))) (q (q (q (w 0x3c43b833711b6 0x3842be80af1256 0x352062c15b12de 0x15469540d5815e) (w 0xa4c04c82cc8323 0x13b20ccc75305fa 0x1e6c3da8deb0302 0x6445f881530332)) (q (w 0x24ac073805501aa 0x21dc0488855015e 0xad44a9889d001e 0x15f419b88db11e6) (w 0x3560ad896f01c2 0x167c276840b0b79 0xd20c0c57d0b0a 0x1434028896d1782))) (q (q (w 0x85c27689630a0e 0x2bc49580e7004a 0x3c43b833711b6 0xe341c48704806b) (w 0x60401a857714ea 0x28d43d782fd046a 0x1ca4392875d0ea2 0xc4406a8d210e4e)) (q (w 0x24442a80e1018a 0x23cc15a815b12de 0x39c02a8953113a 0xcdc46d80af1256) (w 0x3dc201ac00f10ee 0x5ac4b681d30ada 0xcdc02a878b073e 0xd436380af1256))))) (q (q (q (q (w 0x2f6c0434051825e 0x1c943d7805110aa 0x236c495805517e2 0x25bc0078877066e) (w 0x3e05780351d9e 0x289c690801d05f9 0x25b2028c0e70e4a 0x15418883491c12)) (q (w 0xd4767896f1256 0x305462b40c5815e 0x25bc49580550a1a 0x31405780351d9e) (w 0xe7c0e94087810e 0x21c2b6858110aa 0x1b1c4b7800f027a 0x4bc19b80351d9e))) (q (q (w 0x12cc0808500801f 0x16c466e9006806b 0x3c41a851712da 0x2be7278298810f) (w 0x26ec01b84651ec9 0x13f41fa81150aba 0x24442a809b0966 0x25bc4a9889d10ee)) (q (w 0x236c47982b50d86 0x21c36380af066e 0x20d428b896d0d2a 0x141c2d8800f200e) (w 0xdc01a809a806f 0x25b434a8087015e 0x16c428390070a2e 0x19fa01ac00f106a)))) (q (q (q (w 0xde3a984710f6a 0xc4412f82f90cd2 0x36c4dd8737052e 0x26e7a08296810f) (w 0x17cc33f84711eb5 0x2e9c3a983f10f6a 0x9d41e6831105f2 0xd402a829704c6)) (q (w 0x20d449580db00ae 0x23cc15a820d001e 0xcdc46d86f70d8e 0x1b1c47982b5010e) (w 0x24ac02a86f714ee 0xcdc46d800f106a 0x9e411483cc810f 0x1e7c14b826304ea))) (q (q (w 0x1a4c4dd8bfb1ce6 0x36a2043c057010e 0x3be421c84b3191e 0x26ec5ef85190f6e) (w 0x802062c08700ae 0x97c33286b7015e 0xcdc6918737052e 0x31410686c70d86)) (q (w 0x21e043805719ba 0x4f45a9829511e5 0x16346ec87b50cf2 0x11c429c85bd1332) (w 0x191c4b58e850cd6 0x3c41a831f12c6 0x21c4b6833711b6 0x3d92057c055006a))))))) (q (q (q (q (q (q (w 0x1f7c3da85bd08e2 0x25ac05785fd0d56 0xc7c02a89630c8e 0x236c007883512da) (w 0x2be01a8087066e 0xd405786990055 0x3c41a808712da 0x21da057c33711b6)) (q (w 0x4f40b788f30846 0x23ca062c565167a 0x25bc5a987551632 0x311410286790f3a) (w 0x20d406d831f114e 0x35619b88db001e 0x127c0628bdf0f6d 0x24ac02b805501aa))) (q (q (w 0x25b401586f5015e 0x3c41a8035010e 0x307a015c33711b6 0xac2b685b91fde) (w 0x25b418f803500aa 0x2bc49580db010e 0xcdc46d800f106a 0xa5c73680ea8057)) (q (w 0x1a7c37b8a771d0a 0xac4b1864712d6 0xcdc0078087015e 0x1545fd8ef68057) (w 0x20d406d802b1276 0x25b419b88db001e 0x11bc6e78bdc806b 0x1b2c118408795aa)))) (q (q (q (w 0xd455b802b00aa 0x1f8c2b740af9256 0xad43cc847519a6 0x25bc76788f31246) (w 0xd44b58ab7015e 0xac49d805512a6 0x3c41a892b01b6 0x3cca01ac33711b6)) (q (w 0x64120856f0bca 0x10ac7b886ab0826 0x1d543d787d70242 0x2ec43ce87950e3a) (w 0x6618f80db1a1a 0x21c43b8b970005 0xd418f801907e2 0xa0c02a8953113a))) (q (q (w 0x20d4495802b1276 0x6619b88db001e 0x8bc742824317a9 0x10041ff8e871122) (w 0xcdc14c82971e86 0x136c0ce8ad4806b 0xffc5ad84bd09ae 0x3c01a89bb022a)) (q (w 0xa5201ac0190056 0x21dc65588f3029a 0x1ee43da872d1da2 0xd442a85750b72) (w 0x20d419b88db00aa 0x64015893b001e 0x1bdc0ac86c88033 0x11f44b6869517f6))))) (q (q (q (q (w 0x6428390070a2e 0xac00788350b62 0x12cc20087b68033 0xae02b85010a06) (w 0xb3446186f91d8d 0x182475f40358032 0x31c44618ec71782 0x21e42a8019059a)) (q (w 0x1484057c7c30b99 0x104c22484c90482 0x16f42dc87630d56 0x1c643d787d70242) (w 0x254c3878517063e 0xc7c00c82cd00aa 0x3c41a803512da 0x1c22062c33711b6))) (q (q (w 0x15463d896f1f82 0x145c19b88db063e 0x3c41a803512da 0x98206ac8f310aa) (w 0x1b1c0b5837700ae 0x6406288f301aa 0x215404383ad040e 0x57460487b6810f)) (q (w 0x24ac43b8e17036a 0x21c06980db01ae 0x20d419b88db10aa 0x33bc2a14087801e) (w 0x3b1c62e8bc5099e 0x642d882cd1186 0x36c49580d3006a 0x3c41a833711b6)))) (q (q (q (w 0xbec57c892a818b 0x1ee43d787551756 0xb342dc89951d8e 0x31428b831f0032) (w 0x3c41a803512da 0x83402a833711b6 0x61c0c48a748033 0x1d3c38d875d023e)) (q (w 0x23ca06acb190ea6 0x16044b780d51d9e 0x145c04380c50032 0x20d401a896d063e) (w 0x15419b88db001e 0x1bbc1be8e7a801f 0x1ee433c87710033 0x8da043c5bd1332))) (q (q (w 0x3163a98a270f6a 0x15432c896b1632 0x82a06ac00f1212 0x1db43b7898b0f6a) (w 0x242402a865912d6 0xa2c7a540e1801e 0x15406240eb841e 0x3140758db2818b)) (q (w 0x242402a865912d6 0x3a941664101801e 0x11c433586071d8e 0x23cc36280871cfa) (w 0x19644b586a10202 0x406007890900aa 0x19a457484550acd 0x5ac363899908e2)))))) (q (q (q (q (q (w 0x3f0455280cb0cf6 0x15b4103810112de 0x39ec1be865912d6 0xbbc07085ed1212) (w 0x40600780550d42 0x45c6f982af06f1 0xb343e486690c9e 0x266457887d708e2)) (q (w 0xe4c0b586c70d52 0x3f0455280cb0cf6 0x227475f802712de 0x39ec136837d12a6) (w 0x31435080e10bda 0x242402a865912d6 0x32e08082ef001e 0x19ac696824720c1))) (q (q (w 0x3ac6d988f28203 0x19ec4b780870d8a 0x32c08084711332 0x19644b5856d018a) (w 0x38435082ef0bda 0x316007890900aa 0x32e2f08353169d 0xb32070c0d30c45)) (q (w 0x3b4c6b940eb84b2 0x1e543e341019362 0x23fc22186d8822f 0x1ad44438002823f) (w 0x16a42a381570ba6 0x12943cc903d0db2 0x19fc22480488243 0x2c643a987b506ca)))) (q (q (q (w 0x224c49a88d111d2 0x2e5446240498242 0x2fc40498d208243 0x1e5423887a48127) (w 0x47c433412f9762 0x47c19b8128823f 0x23145bd8940823f 0x2ce20acc79d0fc2)) (q (w 0x129433d83df1896 0x1ebc3e487950ae6 0x5e4275415b825a 0x5764c58751146a) (w 0x5be4748f7911f1 0xc645ce81550475 0x23b43b8872d0e3a 0x1e7446488e3110e))) (q (q (w 0x55606c88c51ff2 0x1c6c38587690475 0x2f443a98a2702a6 0x23a418c82b51632) (w 0x224c49a88ff11a2 0xbea06cc0d902aa 0x3fe44644155841e 0x5bc475417990c6)) (q (w 0xd601a8946830f 0x62610c81ed0e7d 0x99a0c8c98f1265 0x67658c81998782) (w 0xbd43b480510aed 0xe1415a82a519aa 0x61e47381868343 0x23f451a815d1ef9))))) (q (q (q (q (w 0x143464841a9946a 0x2c5481141b39786 0x21020e8c20d036b 0x12940ab895b0ade) (w 0x3d3c286850b01ce 0x24f20e9c6151492 0x67466a41d5896a 0x6763b887550e1a)) (q (w 0x1e220ecc0e7148d 0x196443c41db814a 0x776433887b165e 0x164a0efc0e71ff1) (w 0x124c09441f983fa 0x19ec56941fd870a 0x24fc18d88948417 0x25ba108c8d1109a))) (q (q (w 0x2c5a10bc9730c8a 0x154c16b422987e2 0x8de7cd895a8463 0x29d211dc3830925) (w 0x243446f8975070a 0x916069830e8483 0x28cc0e382211059 0x3a2a124c8ff034e)) (q (w 0x1d7477887f90622 0x124a12cc9850e4e 0x91412c4267870a 0x3472122c157070a) (w 0x2752124c1a70492 0x2b9c5de411d823a 0x45428383ff02ae 0x52e0a58f9e84b3)))) (q (q (q (w 0xffc7e48ac704b2 0x12940ab89be84b3 0x2eec1f88b5c84ef 0x15c413b807d0296) (w 0x3fe45e480df01ca 0x3d9c4b6889d0a1a 0x129475a82cd158e 0x1de40ab825913aa)) (q (w 0x17a471d407d841a 0x1b6441a88510442 0x23cc4b689d502ae 0x3ad41668f67205a) (w 0x25203ec1a700fa 0x1da41af82550466 0x1ca4392875d0ea2 0x3744de85f10e4e))) (q (q (w 0x3bca119cbd101c6 0xc2441242558442 0x2c5c67580d708fe 0x1a6408a83ff0a0e) (w 0x16a212cc8c911ee 0x23ac47382ff176e 0x9fe4ea80e711ee 0x36439482551049)) (q (w 0x12241ec850702ba 0x275425280e704fe 0x23dc4648a6504b2 0x366106807d11c6) (w 0x267418480d71071 0x130a12ac5071296 0xc24417882719ee 0x17e412a84230a0e)))))))) (q (q (q (q (q (q (w 0xad4238848908fe 0x1a6408a853b19d6 0x39c1ad4255841a 0x237c4b689b3056a) (w 0x12940ab894b121a 0xad418d8c3284ff 0x11b2145ca490a1a 0xe0462442a59d26)) (q (w 0x154c0f682d7028e 0x1ffc3dc80770ee2 0xa94238848d1a2e 0x220c06f80e504ee) (w 0x77c7fc88d311aa 0x12940ab81a70516 0xb3e28681de8573 0x9fc15c88cb1202))) (q (q (w 0x141c0ef853a84ff 0x275413f848907b2 0x1f406c815704aa 0x34d412282cc81b3) (w 0x61a122c90912de 0x283441288450442 0x275425283a701ce 0x23e433d820d04b2)) (q (w 0x238c47b88c914ca 0xef20c3c07d01b2 0x1d8438589851362 0x9060ab88df0482) (w 0x238415a831b1ed9 0x7f60ab82b903fa 0x7f44658101121d 0x10f44e4410193aa)))) (q (q (q (w 0x5b441341fd8636 0x108c60e820f03fa 0x141c29d820d056a 0x55c1208101022a) (w 0x1f606c807d030e 0x343206cc1ef1839 0x3ad477341018f2a 0x347c368418780fa)) (q (w 0x19ec1c286690c56 0x32cc283844c83fb 0x146a12ac115183a 0x3d3c7d98d170822) (w 0x24fc18d88931266 0x8843e3882c84b3 0xf241c082590912 0x1ed43b487d71cf6))) (q (q (w 0x8446058753144e 0x1784106825513aa 0x23fc49f831b0ca2 0x23a40c388d1056a) (w 0x3ad4563407d80fa 0x846110853e830f 0x123400881cf030e 0x1f401881a70f9e)) (q (w 0x2404326808884b3 0x22675a82cd1b4e 0x1aa4352826b047d 0x1f5c3f382b30e1a) (w 0x2a0c3ee803f0f52 0x32d448085730a1a 0x222c0088075094a 0x30aa01fc67b1206))))) (q (q (q (q (w 0x8842e288270ada 0x2434044890f007e 0x1d412c844311c6 0x1f3c24682490022) (w 0x1f401882ef034e 0x1d2c6848e60807f 0x23478d81910113 0x1f3c24682491b4e)) (q (w 0x1d401f8039034e 0x8fe03e81cf0022 0x2140c883850415 0x1d40d3808d1e36) (w 0x337a105c1cf0022 0x171403688250ada 0x71c11f820b10a2 0x1234124801100ea))) (q (q (w 0xfc01c81a70f9e 0x224486406d80fa 0x924036844311c6 0xe40d387cf091a) (w 0x1f40088075007e 0x1234579818e807f 0x141c08a88e680db 0x22601f839c80fb)) (q (w 0x2752105c1d11185 0x8fe283850d022a 0x74632481d10599 0xb1a105c03f0415) (w 0x82c01f88dd1e3a 0x299432c88ea8493 0x261212cc07d11ee 0x1f4439689bd081e)))) (q (q (q (w 0x9ae15a86ff0d06 0xc5c7b683bd17a1 0xbd41c0837f04d6 0xad40ab85e10556) (w 0x95c3f181d284d7 0x252c4ea84a503be 0x9220e9c8df056a 0x1e846a842579922)) (q (w 0x1e403b80df0ae2 0x9dc7fc83df0f5e 0x4544ea8a491a2e 0x3a7c441853b08f2) (w 0x55c2f0831b149e 0x47432c427784b2 0x1ffc40584b5023b 0x39c2d588d284ff))) (q (q (w 0x34c2fd89d50516 0x1dbc39287b5130a 0x9fc15583c90ed2 0x9640ab81a704ee) (w 0x210c063813484ef 0xa9475c80d30f26 0x275452484a51ff2 0xb4c527853b02da)) (q (w 0x9fe0ab83110636 0x17ec29d80d3187d 0x196446942ab822a 0xaac4ea828b03be) (w 0x55c12b827704fe 0x69c124864504b2 0xc6c08e42578416 0x24f449988d1096a)))))) (q (q (q (w 0x82c01f8257127e 0x256c322826a823b 0x95e46f88f7114a 0x9cc12ccedd17a1) (w 0x1b2c12b881509c6 0x237c1208157056a 0xc6c6a0424191ee 0xad412c42418482)) (q (w 0x95e08a853b0a4a 0x95c4ea903f0251 0x92404481570482 0xb2408e820b007e) (w 0x1b844164089807e 0x33a08eca331412 0xfc0e78949034e 0x7441bd40cf8112))) (w 0x71c01f81a70062 0x2baa018c089019e 0x94ccfd04b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,20106601917395090494755535584776912921),(2,1035928528602734689),(5,98967590600839),(7,12952879201),(8,1761313),(9,614076294640216609290952581153),(11,106114617540776),(12,6490997546395279665962955886223392),(16,14362787926),(17,1139532212364083233),(19,139104395567159),(21,9076784491345178968170),(24,614088082995276570717487374367),(26,136904231624810),(27,11474816119501614219289),(28,12214255649),(29,1035951072483721249),(30,573076715654437771592494741062041565986870),(31,74962293187201910412099615),(32,36574286156377732552253472),(33,13758505096),(34,8265006138415385100321),(35,136905372737756),(36,167636614816232281719457458327044599059565284750991382),(39,1414163272303001611),(40,124824800856404757194203143),(41,1080987615492964407),(42,7114334241),(43,1794187),(45,1139532212229767201),(48,75263897281646633958195230),(49,15101255837),(50,93698613920545754631823398),(51,711654507393851420),(52,1139548710608674871),(53,8486511185786645037089),(54,9298244480727113769105),(55,123707273224246),(56,9150566931048664883227),(58,14362001441),(62,9150625515231645474874),(63,13903901385238838151036934),(64,11408883751),(65,8855450541172038959159),(66,9298167925029865488417),(67,344407298161287727258536014921942505545760),(68,614088082995276570709568258079),(70,8265006138415519318049),(72,309515236545769524621889232925),(73,214036185039945394703035726201010019436605648744423446),(74,247603725516224686323537100806),(75,41210611604508805926315721856813498400),(76,106114617417881),(77,1135044011470151855),(78,2028471242300489109506482273075206),(79,1085495068377948360),(81,6899870500373311791134),(82,131956093378672),(84,1121498574078992553),(85,29318849468124207614500886),(86,19647221536770239666298902),(87,1819511978650361896),(91,6715331001493094449206),(92,1433759),(96,544758000112440531846423511178),(97,1562782060006268954),(98,36573917189986456011472951),(100,6509830169),(101,1139543211977146471),(102,9187564039927309664456),(103,614088083216754596491049836575),(104,15100780697),(106,299613529620346513704930959382),(108,8523413693776897589382),(112,8681480432172997942891956286996503),(117,102815948431406),(119,1013428677374443677),(122,1400672816600842272),(124,119860459257994),(125,11419096710952451831627124574246324836324486627352),(126,1035919732711039073),(128,15237555588272455344153),(129,1040451924875731091),(130,67706487500997274711064609),(131,11745353866),(133,131956496031856),(134,616559127075475008566062153874),(135,871585958248666644077842006032),(136,963870386419859607),(138,15503917271),(139,103674281299413228520480793),(140,240188478356768106293372575766),(141,29319808829440770737152026),(142,68010120998517024355524632),(143,37388959407305806638112148379329101849),(144,27506309415035393538449430),(145,132506252132406),(146,1085473625618751534),(148,594279228018597209465262710808),(149,849264650346164774728439889952),(150,12987070831177367224352),(151,466907452863312341471472753933402264248342),(152,16711950493),(153,1396217593001820198),(157,767611684168065468537604784168),(163,11806461178465904492561),(165,1085476373524635663),(168,14942272545964605792262),(170,1396207697464320022),(172,8762624936448243132231489169858582),(173,2535600813986079163033855222628384),(174,127243907022870158676254742),(179,136904298406033),(180,15101288664),(182,15503909017),(183,5111707018195979049429719476076566),(188,3772978844209438155838119148257302),(189,9335174030109896605854),(190,68462949890891963628448042178331508792),(191,15101231313),(192,67797768039999964398932169738355474454),(193,1117019166458962054),(195,127008626892896),(196,252553672137058329290067755014),(198,139104932905062),(199,9298244480727113891985),(200,8265123232001669980187),(201,96217939026073),(202,8265123215508995792923),(203,1139543211574140983),(204,6368939089060496846576744915148846),(206,71947000835532541952055006751979995158),(208,4560672553060346798519302003057408087020535839),(210,544758000112580153331147808912),(212,8539508527291192037298493272285206),(217,74962256262186360202010711),(218,74962256293718160636829871),(230,45640196709267473931952142),(233,185596095355723900836850780343567096336117113064521759),(234,4868318083307114444611828096360480),(235,119861331804371),(236,11437373171306787553311),(237,1080984316354281584),(238,5030631850959625915637973905571870),(239,27506309415035393471152159),(241,8080574727574888022163),(242,309504657079788835163043348512),(244,262473513392659557448776220682),(245,75263934170621835766931489),(246,1823976541990764550),(247,91819019944070),(248,94018043199622),(249,74962477438437426713411718),(250,124804368777350),(251,123709756219537),(252,1139547611097407641),(253,931007081019835672894481694776),(254,72845455040332550730424379),(255,544759813944144032382082695302),(256,69520097636387948424413318),(258,4612231001816558919705),(260,29622040279825436851494950),(262,227),(264,9150670551779555016861),(266,93465401024551),(267,16913399932),(268,10847144907794660253702),(271,58034306113266904227463232),(272,132506251927705),(273,12282355847),(276,4990044759105234086626216924078102),(277,4868238865723254535751849076211744),(278,864787346327044129),(279,1035927981128999046),(280,435581536260639390791113126366446757167110),(281,655982928687447190461191453792585667787646144423154368526),(283,206724829847640),(285,36572404385814731508916250),(286,277330306866150144393750085666),(287,1040433776624935001),(290,5111739206453562119786481041276959),(297,62867389638763296898605078),(298,69823804979406595854630967),(303,16846266539),(304,95669055742090),(305,102266125508746),(307,37783396267789414484410394),(309,1416165072811983489521472627542545239675606989249299341329),(311,15975668530756570251319),(313,1116998272919207993),(317,1135033560404074557),(320,1008911880117485601),(322,539807449250148082442568892563),(323,86742825904327641916506138),(324,3288653839),(327,8855301933377975492641),(328,160950341171325654495018565647),(330,15791282218034685992986),(333,14228750536),(334,1000325373960628733631382560802),(335,1112489175263993910),(336,626473226929687867001279267016),(338,7674255410613614952474),(342,2271877479334687806636249575604240),(347,1182075619270065665993143778392837723133165578),(349,1139531116342124698),(350,968375087236817043),(352,19647221532253995453849622),(353,1841990940500246534),(354,100067639189650),(356,16107913306),(358,1425454),(359,299610809315886948305078583327),(361,1116992773347090489),(364,12953493683),(365,65590940738811861810855958),(367,1121523862846480534),(370,1139548159443673269),(374,75264635128894884081246356),(376,1116978477548183583),(378,19647258443769187041280026),(384,1121499123901980838),(385,16980385945),(388,119311441690777),(390,139102919508173),(400,126035128862779262621941786),(404,41210611604507597074156980532410581022),(406,1562782060006227994),(407,9150693078024834457815),(409,711654513233231905),(410,135805861159137),(411,1581239),(412,19647258430245742634549270),(421,1139547611097399479),(422,126458199793803),(425,139103657795805),(427,1126003273486229651),(438,616568497062355377069305020568),(440,9298280541963484373192),(441,2398324453952576544793),(458,1012672734756945604285275889698),(460,2515266397298923014271456770277404),(462,16107651130),(464,132504104689839),(466,127006143668270),(468,9298276029017134923869),(473,39881525489009425024830881391351947290),(475,9335178533708450144413),(477,792349332072929274772731658272),(481,98967590600871),(485,76170591286023999340290080),(490,11584848044704326213661),(491,136904701649111),(492,1139537714419007696),(493,1080963976730959895),(494,15503990999),(495,2150187987074937018954758542868512),(498,1085491219953025224),(501,1693481561385541688),(502,1135012671697158205),(503,262473513392659557448776220687),(505,103375185313602399407587400),(508,16174882951),(509,1139534415615680711),(514,1040455773166362759),(523,74357460847045687319650329),(524,127243279833567804797796360),(525,137453651968154),(527,12765709898994048802842),(528,9335169526511208710282),(529,36572183006858804033962009),(532,15385107025064159043639),(534,15101296793),(537,136905372786903),(544,307039356319764441765379637276),(546,114359478132871),(552,1679558),(557,139105067204698),(559,16175046873),(560,37783101264017565484982304),(564,6369444191265950461862153529212954),(571,16711950537),(573,106115221528733),(579,123709756252313),(583,9335174030110903509197),(585,36572404390320531703070746),(586,9187564043225508806808),(588,1035928531354198113),(590,1878034033922203674),(595,247614305056154502556540813318),(597,12470404365078758055954),(602,36574175444400187866800160),(603,74962477695182193261347014),(608,1117024664487215319),(611,11745353881),(613,1040451924875460755),(614,6862900449929494741025),(616,136904298930380),(617,8080651302515938771098),(620,1139545411000434907),(622,1139548160853123260),(628,123709622419609),(632,136905372631244),(634,126458401448087),(635,136903762043084),(637,9113587888804125139090),(656,1824012830304206920),(666,1747451636638908488),(668,16174973137),(669,14564114486),(671,1117016417009008792),(678,1837523629186318408),(680,1769969634775760968),(681,1751918947952836614),(685,4611978784842451247129),(686,121510733349021),(692,14351832620417824284678),(695,14315123814493904920648),(700,64470093344386203849759068954793607185),(705,14942425704640249831496),(706,15053106169082507141192),(713,136903761952921),(715,136904298930385),(716,136905372737693),(717,14351814606019314769930),(718,15052993577442286829597),(719,15052993577442018517068),(720,864778000075456545),(722,5111721883152100232445456947511441),(723,9335174030106943537182),(725,12987016787981636984849),(727,143617366974359995321851920390),(731,9076843046387410395305),(741,139103053611165),(742,1621353595046060072),(748,9187564043223227007144),(749,74961924036115215426863238),(751,1139547611366039761),(753,139104395829448),(755,27506087995559712257204246),(760,19647110820264355939172366),(764,9076838540038265815214),(765,15503909014),(767,37783396411920545747304477),(769,963203790936997240536834424849),(772,138554640228521),(774,1121523315976298665),(776,1121531562716274869),(780,1117024664621220008),(782,1008892088638775327),(783,126035128903319903525101618),(784,7084391982655930638369),(791,136905372598473),(793,1121528813870399654),(794,1121528813467689177),(797,1121528812595183789),(798,1080994216388550838),(799,1139531116342476954),(811,9076838533990750683238),(813,981886983817388059),(815,136904298914000),(819,1139547061341610189),(822,6862900447730471485473),(824,8486511197880870289497),(826,9335092953221707653274),(833,503638508511075218679651362702857299361826),(838,138555110105268),(860,98967791960232),(861,616568497062287809880083726488),(864,15101264029),(870,1139534415481421978),(871,1139544860908806301),(873,309514329630048393312789061646),(875,842272646657892496),(877,136904298963101),(879,123709756637337),(880,123705595469969),(881,138004213055654),(882,136902151209141),(883,98967590625448),(885,1085494518890602715),(886,1139547611097391308),(893,126458200146054),(894,16912449583),(895,14315123789751604543522),(896,963876433800921222),(898,15089887040847405711394),(899,37783396371375504717447200),(901,3514655),(902,3547451),(904,963870386419859479),(907,11437233557518913028111),(910,3547417),(911,16644882552),(912,3514653),(914,3383583),(917,1121530462063755417),(918,3547423),(920,14499591230488700059682),(922,123709890977992),(924,139103322169548),(925,8855446079355061403737),(926,3186983),(928,4464503917492159569945),(932,37783396371375504784556064),(933,104878779373510317423648799),(934,123709890822301),(936,3449143),(938,3547447),(939,1121498023584948377),(941,3383611),(942,3416379),(946,986399381686542483),(947,711649014735487006),(952,3547457),(954,1139544860841803964),(955,9187514496482983674060),(956,127006076756026),(958,15503646827),(959,72846304000421596683501674),(963,1035908187906162790),(964,1080944184179867760),(966,1112512817716764826),(968,3187027),(970,3383639),(972,29319845736440270485192726),(973,3514711),(975,1121502422638125224),(976,3383643),(978,124528251687765581851271193),(981,9335178535360402260177),(982,1116972981198831736),(986,3514721),(987,80273610948714),(990,7896143322233626288267),(991,48059413308466352213123104),(996,3383667),(997,3416435),(998,1085491220020125900),(999,8892195421527541555231),(1001,132506252443793),(1005,15503851655),(1010,76171477306276165937881288),(1012,37783396389389902958297117),(1013,16175079632),(1014,16980582625),(1017,9298276038363789598892),(1018,711652313672458273),(1020,94905288935630121780789279),(1021,702640713820807199),(1022,27506309415020548453507086),(1027,127005338452103),(1035,916151800548384049512738865168),(1045,15503581353),(1048,15101305040),(1055,11806208973589243494429),(1060,58333880795617299873914906),(1064,132506251894929),(1076,299616551602849651702133833759),(1077,1139537714419048656),(1081,864778000343236641),(1088,15033966688),(1090,819735405792378934),(1092,837749804301860922),(1094,864771402066083904),(1101,8302030247994563174430),(1105,9224214307853307166858),(1112,127005874454574),(1114,123709823778905),(1115,1130540410768654489),(1116,309514329630169990502728065046),(1117,76473708756653132450529452),(1121,1966254),(1122,1540281106246066198),(1127,58332847759922129178673174),(1150,103371201321342811081539606),(1176,15436316700),(1204,16913318012),(1216,9150621011629736509529),(1217,120407194837142),(1219,13758972049),(1221,3449209),(1225,26599578134303431016497166),(1226,36574286124867380446691360),(1227,100615985512595),(1228,36574286124865180886564896),(1230,29319698112917294823981078),(1232,37782916774043986778521632),(1233,2892091),(1240,86441553801713007995387935),(1242,8855301948774091194429),(1243,1704007),(1244,10671562887),(1245,1966310),(1246,10551947470165694996494),(1248,1008911880251637793),(1249,896295497529737232),(1251,118209782210714),(1252,11437526296992653131814),(1253,14698545357),(1256,69521130730605173451858054),(1257,10551974489564368805902),(1258,14362820694),(1261,309514328670813196232205615135),(1262,8154325639884241059904),(1263,132506655137993),(1266,1121528813870096557),(1267,86441553801710807428620317),(1269,104577839258251313914986555),(1270,16175079640),(1271,1139513522008596634),(1272,16779108567),(1276,29319845686888028321480733),(1279,160949132097927575430135726094),(1281,9298280537012527620276),(1282,707150362641645626),(1283,29319845736440270149992480),(1285,2580767),(1286,37783211917454912755327005),(1289,6862904954082770862138),(1290,11584893080700599877643),(1296,16980123821),(1297,139102919434394),(1298,1126036261721260214),(1299,3383607),(1300,36574286084320138514333728),(1301,2629943),(1303,972895731307700371),(1304,2810167),(1306,3449175),(1308,26599578080272879938953242),(1310,2547999),(1311,7896026205551691227270),(1313,103371201177208931308200006),(1316,9150593984536427307062),(1318,3416445),(1319,9150593972441799458873),(1322,1013409981985161270),(1325,136904701575337),(1326,8043618185727237677083),(1329,16980558011),(1330,9150449853955188408377),(1331,87421711753363),(1335,7932924192900087103622),(1337,50478224155869445255217178),(1338,1414163272303042586),(1339,16980558043),(1340,120407194779795),(1342,3416411),(1345,1558296054712688666),(1347,139104395854029),(1349,1843405),(1350,8486511163792654278743),(1352,1112509519048122522),(1355,16107421726),(1358,1134992872366907451),(1359,8855419042361449373723),(1360,12482723887),(1365,12550791307),(1367,1121523315976364201),(1372,8264920551324593168415),(1374,9076640358562769608851),(1377,27808651550416138681237526),(1378,15033172015),(1379,15033811040),(1380,1135030266030686301),(1382,9335178537559492362413),(1386,14631354506),(1388,1711436585998450748),(1389,37783211994006760236449824),(1390,37783211921949166198521888),(1392,3039543),(1396,138554371571884),(1398,1121528813870317752),(1399,4612231016111217008728),(1402,8892366595151988703432),(1410,55616786497414924738887814),(1412,1116998267818156087),(1413,14698143901),(1414,11843201539279130345503),(1416,1666400589724663858),(1419,4990044759108075033841701747089430),(1420,1396148323836420118),(1422,37781330205429911982964758),(1424,1116976274834137143),(1426,1121523315305160857),(1427,132505581207753),(1428,1589837195895308344),(1430,990912328974688403),(1431,9150449851754554531870),(1435,1085494518957400233),(1436,1540281106246066246),(1437,1139548157295632477),(1438,990912328639144083),(1441,134704537428114),(1442,1117025214377279656),(1443,123709756670109),(1445,9298276038363789492392),(1447,132506252443864),(1448,13873036977466138828856),(1457,3394610784962370650134),(1458,136902151200949),(1460,37781108803955435071840278),(1465,9298280544712934490313),(1467,16510574779),(1468,37783396384898398025883670),(1470,810742502202261534),(1473,1581237),(1474,9298280544712330510548),(1477,10671579283),(1478,1302675),(1480,135805324288175),(1483,29319808829440772280672285),(1484,3579078226246335963158),(1488,309504657042854804172140847118),(1491,26599578080275080573018134),(1492,16926990841650492131688462),(1494,136905372786896),(1496,29319698144468883111936022),(1497,1121530463204991160),(1500,26599578080275080573018137),(1503,10551803340134145040406),(1505,9150666047630171045977),(1506,127008023134358),(1508,29319845736440270149648410),(1512,16926990841650492131721238),(1517,106390084357094681826557981),(1519,15503581319),(1520,15436611648),(1523,15436824666),(1524,1139543211977171160),(1527,240188176272882659873069162527),(1528,10551929453568162258970),(1531,123708816728209),(1533,139104932995265),(1534,127008761110663),(1535,1121530463808970968),(1538,36574286156395326617550880),(1541,11437373169657520209951),(1542,73752592536779443454320793),(1544,13288857739),(1545,16174997705),(1548,9224241334399142174874),(1549,1585381974309797920),(1550,127008761372838),(1551,36574286124867380379582496),(1552,981886983818403975),(1555,4612231004015582208029),(1558,136351925076011),(1559,16779256039),(1560,9335178537559492665549),(1561,4543710409148386094868209466605594),(1563,76171514222277364228300984),(1564,7932964726946336424000),(1566,1139531116543705242),(1568,136904701657289),(1571,114359880827019),(1574,1589839396059447356),(1576,1139543211708735677),(1578,16175079644),(1579,37783396411922746716946464),(1580,12953542829),(1583,12765709898994048819229),(1584,9335178537559157080276),(1591,1108013067185471623),(1594,9076883578784056942790),(1595,1085494518957662409),(1598,9150593986731289845789),(1602,16779255991),(1607,127008022683795),(1608,16643981425),(1609,76171514199764864320585902),(1610,12282224793),(1611,14905428604010761609222),(1614,9224214310052061986962),(1615,29319845686869884500394006),(1621,118210050777247),(1622,132506654998729),(1624,5050916748228279694518374927663136),(1625,127558852821207),(1627,8265006138415116664865),(1628,75264524642109965081100456),(1629,9335178535360469369037),(1630,684613670927802423),(1631,1040433780786192519),(1634,1008911880251703329),(1637,16711688345),(1639,11806479192865622130720),(1641,3615971714397513334806),(1642,11806479192865622065184),(1643,1139547610493149365),(1646,16779256023),(1647,36573400654127493898756127),(1649,74960116241692341310070841),(1653,15503909072),(1654,5050916748228279694518374927654944),(1667,1126023616599343309),(1669,71636972226331059042861204),(1670,12618117929805699014681),(1672,1008911880251326497),(1675,12987052816778589241376),(1676,614471),(1677,1558296054712647751),(1680,10551929453568162258958),(1684,139103322177693),(1685,10588867995857487921174),(1686,132506654998697),(1688,114859759342597481028821024),(1689,117269494144196338226946082),(1693,15436529718),(1694,15101296785),(1696,16107618358),(1697,12953395353),(1699,29319808829438021958082586),(1701,139101174407321),(1706,1693422187489067096),(1709,36573585121568231732281373),(1710,120407194804371),(1711,1932094273827299398),(1712,12618009843414642122777),(1713,12214255663),(1720,8486367044206531452959),(1722,1112516116586635318),(1725,1049465169229701254),(1726,127005338452137),(1731,10551947455322220896270),(1732,11745353867),(1735,711654512695975969),(1737,9297870667657008095262),(1738,132506654949577),(1739,5050929127934261315144297748938774),(1744,98416425255046),(1745,8486340043504388104326),(1747,16980517089),(1749,96217066455174),(1751,1139547609620979900),(1752,8523413693779313803398),(1753,1396148323836420134),(1757,16107700288),(1760,864778000343957537),(1761,986391685037899935),(1767,963870386017198219),(1769,1974473),(1771,1085493968396435590),(1772,1139531116678127770),(1773,132506252042379),(1777,121510666264714),(1778,132506654998695),(1779,10671595659),(1781,12617969311018801094687),(1790,842269349062525062),(1791,12765556774406822780959),(1794,138554640236716),(1795,1499271),(1800,8264857502583775559738),(1801,981871590654828571),(1802,8265123232005697019962),(1804,1040449724308774976),(1809,9335151511560124850348),(1810,12416573609),(1812,127558852591782),(1814,16711688361),(1815,11342503982),(1818,11745288327),(1822,1008911880251736097),(1823,136905372827879),(1824,864778000343892001),(1828,15436333086),(1830,9150548933144977547322),(1832,10603585566),(1833,9335174027362191507637),(1834,1117024664621293736),(1836,1117015863091470423),(1837,1117015867252736089),(1839,986380138286637190),(1842,1008889886528970839),(1843,7121294485151041167390),(1846,15637799081),(1847,433308333595606010291254722586),(1848,8486484176286260478086),(1849,138555177181353),(1850,139104932995288),(1853,11806461178467179749408),(1854,76473782548150619974631605),(1855,1777865),(1857,29319808829440772549115933),(1863,100615985537171),(1869,824254949747777674),(1873,12953542813),(1875,12953444525),(1876,8043483027159472398353),(1877,8523413693778843918487),(1882,15503646895),(1883,1139513522210095258),(1884,29319808829438023770046493),(1885,810742502202212376),(1886,15436873824),(1887,98967590600810),(1889,80273610948655),(1890,9076635854963142344851),(1891,1884207),(1892,1884334),(1894,15436562490),(1895,16980123835),(1900,76473708761173775380611253),(1902,1013393482733314071),(1903,9150404801458388541468),(1905,131956832206944),(1911,102266326843527),(1914,15436537991),(1916,1040451924875935949),(1918,842269348123074694),(1921,1035926881885814886),(1922,16643981359),(1923,16175136913),(1924,11437373169657520111647),(1925,12550774830),(1926,11806208974138932191257),(1928,968367938397724810),(1929,131956428595296),(1930,16107962464),(1934,9150666030035837517881),(1935,8486213926217247629345),(1936,299610809168213914324107051039),(1937,96718677800160054364004384),(1943,123617129618052973334986786),(1947,16175079626),(1949,16107405340),(1950,1121530463808970936),(1952,1135044011470151851),(1953,14631354539),(1955,10670530583),(1956,986393883255758912),(1957,1359918),(1959,9150593986729276547159),(1960,131954281111616),(1961,1392686),(1962,15975668591229508444182),(1963,136905372786913),(1964,26297162157928486757777430),(1966,11409866798),(1968,8855446047466539458593),(1969,15436791894),(1970,132505111281839),(1971,1425515),(1973,12765583798204147130397),(1974,26296202859679909463449626),(1976,12987052816778924843040),(1978,12885426223),(1980,37782510941183411803652118),(1987,9076626847211648532614),(1993,299610809352780439751368302624),(1996,10551974491763392094230),(1998,79167991570447),(2001,10201473048),(2002,215421213946507966182341214239),(2003,240186664156269352916145717279),(2007,9335043392731394293913),(2015,138554640236733),(2016,1135026959979126877),(2021,119857975738503),(2022,132506721984685),(2023,12765628834200420605963),(2027,10551803340134145040398),(2032,8855301930079440609313),(2033,1121523866068074662),(2034,8855256894083166822423),(2036,1966127),(2037,9150566947541339070491),(2041,356554237623604547965805649945),(2043,27506272462998250329464861),(2046,8117553796213345149082),(2048,139103724593335),(2049,1974497),(2051,1008923974476578905),(2053,12282224775),(2054,6862873374452841963543),(2055,87421711728779),(2056,8043492068451037167649),(2057,120407731724422),(2060,963853891262038105),(2061,139103322202320),(2062,27506272444983853027999766),(2063,842273747645841542),(2064,16644964472),(2066,15503646766),(2067,12282355881),(2069,15906504909),(2070,132506655138007),(2075,131956831944768),(2077,26296313544650700127199261),(2080,1400667868462891030),(2086,7084369463005371957271),(2087,8486367051903113371681),(2089,58034269170230913495998497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521491 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74640086e11049 0xc0c58c8ae1102d 0x4403a85a10026 0x3ba009c039056a) (w 0xa94236850707ee 0x7440ab80130916 0xc401c80e700ce 0x72c03a81a7094a)) (q (w 0x22400881c70382 0x71c067811d019e 0x10a2009c1a70112 0x26c47b687270d46) (w 0x36ea018c9d503be 0x167a009c03f0026 0x166c301403f8e0a 0x1d8437f870b00cf))) (q (q (w 0xa9c15181990626 0x33e16185848113 0x1672077c3910129 0x3e4c470411d8a2a) (w 0x2c720e5c50d18ae 0x82e4a681d181ce 0x1592120c0e702b9 0x74442d4249827a)) (q (w 0x211a0e8c8431dbe 0x15142c589dd16d2 0x1f4c3e742578b62 0x3dc44754259834e) (w 0x2274067425b91ee 0x40c0f740cf92a6 0x40e5fe8057183a 0x45429d831b04a9)))) (q (q (q (w 0x9fe3be896c84ef 0x1a6c1128ec51f0d 0x1a9420485cc8517 0x3afc33c87c1076e) (w 0x2b34377873110aa 0xaae1be83810706 0x12fc14d867518e9 0x151442a844102ca)) (q (w 0xa447eb42b38d96 0x50c1e387690e4a 0x15ec290829d0523 0x2ff43db869b0566) (w 0xa34148429d80ae 0x59414381ad10aa 0xa6c258863f027a 0x1124155829d0812))) (q (q (w 0x1f847b88d170ada 0x1edc2868b370f72 0x1b0c02b820d17fa 0x3942b442878cce) (w 0x34cc14681ad035e 0x5942ca8fae835f 0xe0c56688551d7e 0x1cb40d783c706fa)) (q (w 0x2cdc36182870ee2 0x15c1068bfd0f6e 0x10442c180ae850f 0x1ee43f08d170d4a) (w 0x6bc66a40af8a1a 0x315c05787710e5a 0xa1c4b783850cf6 0xa2c1668f67106a))))) (q (q (q (q (w 0xc4419283270646 0x27542868bfd00ae 0x345a057c20d0206 0x14343dc87e116a2) (w 0xf241bf81ae850f 0xa1c3b8872d078a 0x1de40578eb5059a 0x9fc106810313aa)) (q (w 0x6be1888706815f 0x3d9c53b828b12be 0x22a2143c69b12a6 0x3d9c53b828b035e) (w 0x143414380af113a 0x1de45fe869b00ae 0x9fc106810313aa 0x6d446140af830e))) (q (q (w 0x2be10680af030f 0x18fc1398b1d12e9 0x12cc64780d301e2 0x307420281ef0996) (w 0x3c646f805718ee 0x12c429c8cad0535 0x1eb20d7c1650576 0x65c13181af100e)) (q (w 0x6d646f80570cce 0x1440f68c9703b1 0xbd43b48153144e 0xfa0f6c2b5078e) (w 0x16ec36a844b0c62 0x205201fc7f10f72 0x63e13282a3031e 0x1ebc0c0803f0b71)))) (q (q (q (w 0x1ca4392872d146a 0x1c1437f82ad0c06 0x22944ad8651031e 0x25d41c280e712da) (w 0x63e46f8313062e 0x63c17a814f03d9 0xe1446f88a5062e 0x6d44ba8b1d12ea)) (q (w 0x275407380ab10b2 0x19347b382b501e2 0x23dc4a5896d11be 0x4c057820d0bc2) (w 0xc248068b1681e3 0x63e34c811507fe 0x96c354837d1675 0x1db43d987e11cf6))) (q (q (w 0x275407382411eaa 0x199c0cb8263031e 0x1f402b820d0d86 0x63e77c818e836b) (w 0x39c78483950301 0x1ed41e4818f13aa 0x11c409587710eaa 0x26644ca87e10fbe)) (q (w 0x23e433d87490d52 0x23245328f67036a 0x221c47588f300fa 0x4c057820d11da) (w 0x201c44241b581e2 0x2b344218263035e 0x1b0c02b837d0706 0x7fc73e425b8cce)))))) (q (q (q (q (q (w 0x18e43038ce30536 0x11c469686690cd6 0x15c7b88d170ada 0x8c403f41ff8d86) (w 0x3f5c1ae80e50096 0x1dc4396870d1f32 0x210c0a181ff0f72 0x15c442808f035e)) (q (w 0x2f7c18d888311aa 0x14ec3268f6704b6 0x2754527831b11b6 0x3c405781b504ee) (w 0x12e0098667041a 0x236c28680e701a9 0x19bc1f941ff928e 0x11042a883d50f06))) (q (q (w 0x3dc468b84110892 0x1e544c587b50d56 0x1db43b7867d0eb6 0x96c1e28a290ed2) (w 0x1b2c2a285e111aa 0x83413b89d50a1a 0x3dc408c8d168463 0x96e07382410f66)) (q (w 0x9dc4ea850d0462 0x2d0c00c4231841a 0x16540d782bb0ed2 0x302c427813d144e) (w 0x234c15a903b1866 0x663618277034e 0x7fc00c82311ecd 0x9dc4ea86670096)))) (q (q (q (w 0x3c400980af036a 0x103401e4019841a 0x345c5d88c050f66 0x19ec32881fd08e2) (w 0x34c09a403d8a1a 0x178444280bb007a 0xe140e5853b00ae 0x143447085ff1086)) (q (w 0xc6c46d8f6717be 0x275418882d3149e 0x4c05781b504ee 0xf600c820d01e2) (w 0x1434383825b11c1 0x12c10588d28097 0x9dc4ea8019007a 0x2bc10680f1036a))) (q (q (w 0x19140ed40198026 0x408418d81ff007b 0xe7446189d517be 0x2bc00c8d410982) (w 0x660098057041a 0x3d9a025c77d1a21 0x123402580af9eca 0x640d38d111382)) (q (w 0x6468881cf1e26 0x19344584019834e 0x9ca078c9090097 0x15c12a84cb1872) (w 0x16720dac8cb121a 0x29d47b8838b1e5e 0x1c94205875d0f5e 0x3e6451c899d0e4e))))) (q (q (q (q (w 0x39c28681432076 0x6be33381ae8397 0x3ec3d780510ad1 0x67a028c2b50b72) (w 0xe3437f80510ada 0xc740b2850d06fa 0x211c05d831f062a 0x14644589030396)) (q (w 0x54c00f8411094d 0x348468b8deb09da 0x1e5c2be86a517e2 0x315c3ec87270f62) (w 0x39c28682b50c3e 0x11fc23540fb8cf6 0x14413941db8872 0x3ec43488cb121a))) (q (q (w 0x211c0d7890f0cf6 0x6d44ea850d0396 0xad47b38bdf111a 0x15c10680f11196) (w 0x238c481888b0026 0x644808909121a 0x6bc0368f6680a3 0x12343ed90530096)) (q (w 0x69c0288e3d1382 0x2404484801300ae 0x644848f510032 0x13643d5901a8033) (w 0x12e36185891b4e 0x2152028c6eb04b1 0x1cd462a40f1968e 0x61c00c801313be)))) (q (q (q (w 0x12c00940fb841a 0x1c7404941878032 0x8843f08729104a 0xe5c354824101ce) (w 0x1d2433d89d507da 0x23dc53288f9031e 0x12241068545110e 0x1cd45a7853b0a0e)) (q (w 0x64009818713be 0x28ac1e2409381f6 0x63e1398edd05f2 0x7441f881431471) (w 0x149421c89d508ce 0x12241f6818f09d2 0x14ec04982b50a0e 0x61c4ef8735169e))) (q (q (w 0x63e07d80190026 0x289c4ba87a51075 0x9cc76e82f9163a 0x24c15a818f0442) (w 0x1cd45a785070a76 0x64009848913be 0x3502049c0fb030e 0xe720c7c09301f6)) (q (w 0xc6c64841cb8126 0x2c7410b41d19e3a 0x63c07381cb03a2 0x83404984c113aa) (w 0x94a049c18701f6 0x13a44ea82731dba 0x199c5f487cd0a0e 0x24c46588e30912))))))) (q (q (q (q (q (q (w 0x4c00c858901f6 0x61e04989091ea2 0x9cc5488229174d 0x8840ed829b0a0e) (w 0x39c10689df169e 0x2da442381651ea2 0x6d44ea80e704ae 0x19341668bdf111a)) (q (w 0x83415a8187121e 0x238c00980570032 0x24c4658909121a 0x1da40be409381f6) (w 0x289c33d8385149a 0xe7458c82170e9e 0x71c0e881291922 0x4403a80e7034e))) (q (q (w 0x12c02880fb0072 0x36ec00980190126 0x24c00c801300a2 0x34469e85a08027) (w 0x24ec4f589468033 0x24e0098ecc80a3 0x1207dc0130e3d 0x4c07d80059dea)) (q (w 0x4a60098ebd1a76 0x1c1403b82a70be1 0x14542b7854d0b36 0x2fbc4088571018a) (w 0x12fc2358471091a 0x2f4459385e30536 0xe041bf82b50636 0x55c44e89530926)))) (q (q (q (w 0xd7c10983ee82fb 0x61e513875b1392 0x16402e80c70345 0x178c2e5843f0536) (w 0x20d40be80599826 0x55c249837d0846 0x180420c876c80bb 0x1bfc28a8033028e)) (q (w 0x270c03b859b0ade 0x11c424683f117de 0x8cc02c846b08de 0x192c419894f1132) (w 0x2f4421182cf00ba 0xdfc1be82b50636 0x124c1c189310702 0xada019cbe702ae))) (q (q (w 0x1c9c153875d142a 0x55c15a89bd0be2 0x166c0a386fe80b3 0x1640c3804d0ed2) (w 0x258c235848d1022 0xc6c15a8953113a 0x55c249838106fe 0x1da40a340598862)) (q (w 0x8cc3ad86ff00fe 0x253c44c835f0b36 0x1643258629086a 0xe0407180dd0066) (w 0x124c5e889d506fe 0x2f9c7638157059e 0xad400980fb0636 0x4c75e80930252))))) (q (q (q (q (w 0x15c00984208067 0x1d6c23440338066 0xcc4dd4059944e 0xce00989690026) (w 0x33a02ec4990599 0x53c20a80e30c3e 0x2c7456e876b02a6 0x3c8c13380410e0e)) (q (w 0x1469d82b50636 0xcc1c280fb0cf6 0x4c75e80131d9a 0xce03b81ac800b) (w 0x7f2049c62b15b5 0x39b45a240c7916a 0x33e24482cd0cd6 0x26ec00280131d8e))) (q (q (w 0x4c5f040058026 0x88c1664005800a 0x4a638581ac81f7 0x12246e987e51e6d) (w 0x175c2ea86d0828f 0x11144e8846c82fb 0x2704771848d0116 0x4400981a7198a)) (q (w 0x3c7a0c3c005039e 0x69c6b888530dc2 0x122c3f5418f8382 0x72e2d08837036b) (w 0x7f60d388510f9d 0x63c32381cb1376 0x71c00981a7030e 0x3f44804187800a)))) (q (q (q (w 0xb3414c87eb0116 0x40dc32787cf091a 0x140c3890d120e 0xa6a002c1a70026) (w 0xaa41e4408b8d0a 0xcc415e40fd862e 0x3863da80e0830f 0x2dca0c7c7b10b75)) (q (w 0x24c71f41c78a4e 0x2ffc1c283110cf2 0x24e29d88e115da 0x22720e5c6790e55) (w 0x79c0c441ff8c8a 0x352c35c4189846a 0xbf2105cd431442 0xad458c814f0312))) (q (q (w 0x84e2c08c9e8313 0x7d406c42238286 0x7d6283816881b3 0x178408a851d0cad) (w 0xc4459442298d26 0x19941e68d170bfa 0x98c13c827508e2 0x35047b382971eca)) (q (w 0x237c524833711b6 0x16c44ea8057066e 0x11242908c968463 0x16e4250840b004a) (w 0x264c11b84ed0b7a 0x8de14c8f668467 0x39642b6868d1819 0x30f442c82070a0e)))))) (q (q (q (q (q (w 0x345c2de85bb0962 0x4f40a1826304ea 0xa5c23885390f6a 0x7647b28753119e) (w 0xa646d5820f014a 0x3c7b3864517be 0x39c2d88057066e 0xf92118c9d50462)) (q (w 0x234c29d8d4113be 0x32f44b64253866e 0x1b8c68386df046e 0x3d9c24480f0846f) (w 0x1e3425b40f19186 0x11b424184891e76 0x1d4c3cd84ed07e2 0x3c414c820f03b2))) (q (q (w 0x39c5f88bbf027a 0x3c6440820d04a6 0x13b410783f1046d 0x1d4451a81d91632) (w 0x94c07380f10e52 0x7d4118888113aa 0x251a078c2311102 0x30120fac00f03ea)) (q (w 0x199447c85fd0cf6 0x98c13c8471032e 0x143414c82971bca 0xe7419b88c900ae) (w 0x23aa0cbc8f31ece 0xe740cb8231a006 0x3c607888f713aa 0x36602b84cb01b1)))) (q (q (q (w 0xf746f28c1b1101 0x65e08a85070f6a 0xad447b8d5511f1 0x65c3ef875305fa) (w 0x101453b80d901a6 0x32cc10785fd0bf2 0x1a64106832f183a 0x3c408a853b0a0e)) (q (w 0x8d411940d9866e 0x1d4451a87af03b2 0x2ea439487251316 0x3c615a80e71a42) (w 0x1fc3a987b50b55 0x1fe0a781530312 0x7400f904105f9 0x53e19b8d40803f))) (q (q (w 0x65e49e82cf12e1 0x224c695807f17e1 0x39c07881df003e 0x14340e9401f856a) (w 0x1914324801f1e9e 0xcdc4ea814f032e 0x834260401f8b62 0x7e06c85e1003e)) (q (w 0xe7203fcaef11f1 0xed40d2401f803e 0x14e423f848d1442 0x15cc42182a511c2) (w 0x1c445e48eb90ada 0x234452e8179094a 0x69c19b88c91492 0x122078c9d50b62))))) (q (q (q (q (w 0x143404c882d063e 0x233c7f5865b02ae 0x12607385b1066e 0x1240a7cf67001d) (w 0x275406c801f01e2 0x11c405788f28093 0x23143ca87af0b7a 0x39c02488e900fa)) (q (w 0x36419b89d501e2 0xf32024c01f0b62 0x1ee41d787550266 0x1b2403485bd0786) (w 0x33ac10789f108e2 0x8346598c1d048e 0xcdc08a853b0a0e 0x133c29c8cea80d3))) (q (q (w 0x1a2057c115178a 0x14ec00f80d9056a 0x1a619b8049022a 0x264412831f0005) (w 0x2bc0698b99108a 0x221c47b88e9029e 0x141c29d806911da 0x36419b8049022a)) (q (w 0x12241084003803e 0x208c6138a54803f 0x275408f8843094a 0x234c468811500de) (w 0xefc29d88c911be 0xad40184049866e 0xe7481081570982 0x562018c2c9041a)))) (q (q (q (w 0x144c18f8b190eaa 0x2da442680d1105a 0x1a607382b51282 0x36400180310091) (w 0x369c0344031834e 0x233c7f5819102ae 0x40b4499406981ce 0x233c06980ae80df)) (q (w 0x1a44ea806f02ae 0x69c06c80030092 0xc01882310062 0xd45ef803c8007) (w 0xc602b80031186 0x3cec2168edd16d1 0x85c15a81310e6a 0x11dc53b839d1a82))) (q (q (w 0xc34983370062 0x20dc06b88ce8063 0x35040ab86450766 0xc41648035073a) (w 0x212201ac003066e 0xcdc1648d4102ae 0xd41eb89d50062 0x324a018c39d0006)) (q (w 0x2fec19b820d0136 0xe0018031006b 0x5a439a85970b89 0x19140528daa8063) (w 0x15c4408bdf00aa 0xc201ec8c30006 0x105c41a40499882 0x1a624381650f1a)))))))) (q (q (q (q (q (q (q (w 0x1fec0de81f71069 0x1edc0fa80691e76 0x40845ef80830c8a 0xcdc01c801100ea) (w 0xc01e80571186 0xf601e820d0092 0x1d2c2a7862519a5 0x55c25280550366)) (q (w 0x39c16488812042 0xe415a801100ea 0x82c03f4049866e 0x1f447a88eb0cda) (w 0x69c02488f711d2 0x12601e88c30006 0xd1c1a08ab90d71 0xefc02483d30692))) (q (q (w 0x20c2024c8c30006 0x3cea034cd3d0916 0x404440480d1037e 0x189c0f4406f834e) (w 0x13411a82d104d2 0x2c6453a835f1bfe 0x1d543868a7d0362 0x1e743cb85d10e5a)) (q (w 0x141c16d88c519a6 0xad4008807501ce 0xbc2026c1570072 0x170c360856d19be) (w 0xe40088075009a 0x211203fc283066e 0x7140df882501a2 0x1fc03740839002)))) (q (q (q (w 0x230c0348083007a 0x3aa2037c0030092 0x30da03fc8090262 0x1b0402d83330692) (w 0x1a4c03f804d0b86 0x124034808300de 0x69c4618283007a 0x2b1a01ec003066e)) (q (w 0xc024cf6700aa 0x17f40fd8858809b 0x9c7e689e50762 0x50c1278d7d0d72) (w 0x1f843ae8a7506b2 0xdf458c826f0e9e 0xf4c1e88b830622 0xe407382b5009a))) (q (q (w 0xc0088075066e 0x264024404d807a 0x13447584cd0cda 0xf2001c003034e) (w 0x251a001c0032006 0x3c4a3403d80aa 0x19cc26284aa801f 0xc4dd404d8cee)) (q (w 0xd0455c8eba80ab 0xf4c1df8349068e 0x11ec086835080b7 0x2410e84ad040e) (w 0x80423f853904c6 0x27547b282970532 0x2f9c02b8337034e 0x50c498809902ae))))) (q (q (q (q (w 0x34ac690406f8006 0x1fe04c883301ae 0x1e47b280370311 0x1fc06b81530506) (w 0x264419806f151a 0x50c3258931101e 0xc19b8055001e 0x16f408e85ba806f)) (q (w 0x11c416189671262 0x3d9403b8ccb0132 0x253c44c880f1066 0x1c2c3da81ad0c96) (w 0xa5406e80e301ae 0x1540078037119e 0xcdc69d8003066e 0x12347b240378006))) (q (q (w 0x15401b833700df 0x3af201bc00f1ece 0x1ae201bc0370006 0x2e0c71289310762) (w 0x12400183d307a2 0x3af401b81c3006e 0xc76640378006 0x5040194037806e)) (q (w 0x122419b8f648067 0x18c00f4037806e 0xdc764401f8b32 0x1ae2001c0550006) (w 0x9c1318b831afa 0x3c7248a971ece 0x3a01bc0570006 0x18e08380559ece)))) (q (q (q (w 0x2f6a01bc057006e 0x9bc41e89d50f72 0xdf4733887b04aa 0xf4410680350622) (w 0x2a5c7b3860907a6 0x21bc432800f1c92 0x18c01b800310fa 0x14340ad403580ae)) (q (w 0xc84238818e806f 0x9f42ba887d0cd2 0x2df4709883d004e 0xf44712837d1cce) (w 0x2a5c7b383d31706 0x21b44378865001e 0x3d9a01ac003006a 0xd400780631b12))) (q (q (w 0x3a9c4158016806b 0xd419b8d3a802f 0xd400b8054806b 0x141c08a8980802f) (w 0x1560018a96806b 0x3922031cbdf0f11 0xd472d40038006 0x5a42998030806b)) (q (w 0x6dc61087008063 0x122431780cc80f3 0x20e10d82cc80ff 0x98204cc2270599) (w 0x974166409b8506 0x37611282cc81b3 0xb32078caab0599 0x2e44166410d8f7a)))))) (q (q (q (q (q (w 0x47e6d582cc823b 0x36c2098cda30599 0x1ae416641338506 0x56674d82cc829f) (w 0xb320adce350599 0x3bbc16641699cda 0x63e1418cb882f3 0x324a0c8d0270599)) (q (w 0x3bf416641978506 0x69e30682cc834b 0xb320d8c2831145 0xa7c16641bd97be) (w 0x7163cf82cc837f 0xb320e9c5b70599 0x28c16641e99d4e 0x7d67a482cc8147))) (q (q (w 0xb320fbc2830bf1 0x131c16641fb9056 0x82e7b282cc8403 0xb32108cdfd0599) (w 0x3aac166421b9cde 0x89665582cc843b 0xb32113c3a10599 0x8b4166406180c2)) (q (w 0x64e0c982cc845b 0xb32024c2830091 0x2a4166406f80de 0x52e141814a8153) (w 0xb32083c1070599 0x2e4166406380c6 0x1b603682cc8173 0x1d202cc0590599)))) (q (q (q (w 0x2e400140758022 0xf0a001c00f0c9a 0x7ec7a58b8303d2 0x22c35e40038006) (w 0x124001408b8c16 0x379c03c4003802e 0x2a2c08387390606 0xc02a8fe90096)) (q (w 0xb241f8901c802f 0x84025c0d3041e 0x6e47a581731822 0x8340db81070982) (w 0xe7419b82b51fd2 0x1b2202ac0551376 0x15434986f70062 0x5e00189bb002e))) (q (q (w 0x5e00b90030005 0x48a018c3371a82 0xc00b8031066e 0x2c647a380588007) (w 0x2b47a38492802f 0xc618d885b153a 0x8e69480230b85 0x26e410f80ed1119)) (q (w 0x175c2e8867280ab 0x16845fb8dc080b3 0x8e011853709a2 0x1144dc8a13036d) (w 0x62022c003196e 0x346c27740798db6 0x48e3d787950f42 0x5ce48088b911fd))))) (q (q (q (q (w 0x7a64d88a0b0ff1 0x5ce43380e702e5 0x209c826850f0f31 0x2c7210fc8470326) (w 0x1e1a118c31901b6 0xf12119c9b914ce 0x39c5b44235961a 0x7d60fa8866846f)) (q (w 0x21ec437850d03b9 0x7560ea893e83bb 0x24ca123cdcf201d 0x197417a41d583aa) (w 0x216403880970706 0x1294001823f1786 0x25e177802103aa 0x8ac75c84b510b1))) (q (q (w 0x840ea84a5012e 0x65411d409785de 0x25e04b894b109e 0x66202acde700a9) (w 0x6564fc85bb1346 0x1a0a0eaca3105f5 0x22c35f40fd81fa 0x232045c6930b26)) (q (w 0x15cc6764045808a 0x2c941a185d8811b 0x112115c59315da 0x1e443940458006) (w 0x1e4116423b8006 0x54c00e818884a7 0x7640738d2117e2 0x95e0018dba8313)))) (q (q (q (w 0x251a12cc431130d 0x91a12dc645096a 0x15c04b825d8326 0xe7412d8b8d00c6) (w 0xc0098a972042 0x26ec10684c10042 0x2c2c164409785de 0x36c16081211e76)) (q (w 0x8418d88352032 0x91c79d426185de 0x20dc7f280630582 0xc0c130864500a6) (w 0x130454b8021012e 0xbbc00180132042 0xe7412b89bb041a 0x83462082288027))) (q (q (w 0x1f2c3b480fc80a7 0x1d3c513837f0702 0x25e15a8c0b046a 0x9ac2f382591021) (w 0x1b2c18682c9094a 0x841ed8a970d42 0x95c1ce801300a6 0x22744a982ef1376)) (q (w 0x22c41a40fd8c8a 0x25c18880fd0632 0x17843228953113a 0x14c01086a10d96) (w 0x26ec12b839d0026 0xa8204bca9705de 0xecc39d40fd8d86 0x3f41648a9f03be))))))) (q (q (q (q (q (q (w 0x25240558f3b0b96 0x310454b83db012e 0x4c0298021041a 0x26ec12b839d056a) (w 0x534061409785de 0x3cec02883830187 0xc6406d812080a3 0x64c41a900701fb)) (q (w 0xbbc01084a500a2 0x26d40618f6a80a3 0x30e1ce80031e76 0x25245c6806304ba) (w 0x1b0c25280510c8a 0x1a4c04b86f708b6 0xe7400980530042 0x1fb417789bb04ae))) (q (q (w 0x8c78a40138026 0xc54b8005039e 0x15c0258c108047 0x8c08381b91e96) (w 0x4c03a839d056a 0x6041e5401384ae 0x23c3ce87b903da 0x251c3db819d0342)) (q (w 0xc4c0ff864512a6 0xad41c28235062e 0x15c05280628047 0x14606888348097) (w 0x15c02586450046 0x8dc0f48f3b0592 0x14c2ad802107b6 0xbbc54b8005037a)))) (q (q (q (w 0x4c10b89bb0bc2 0xc6dd839d056a 0x65432a89a08047 0x64c79d858108c2) (w 0x19144a98947106a 0x18e3df8319070a 0x64c16484a50185 0x18c4a488370096)) (q (w 0x74402980210632 0x4c10b80230f7e 0x26ec1ce80031b76 0x3e8c025405385de) (w 0x14c61786c9116e 0x1efc18881d10632 0x85c1ce8dbb0046 0x4c4dd82ef0006))) (q (q (w 0x3f840c9828e8047 0xf432289491ec2 0x94c002404b9b76 0x14e001804b152e) (w 0x6e409e8a731e95 0xe1415a8053036e 0x8c10b839d1b76 0x12e2009c0030026)) (q (w 0xaec0cf84d50176 0x3fa400940238b2a 0x34c0aa8f4a8027 0x3a0c01040538372) (w 0x15602a816d108e 0x954010904d0241 0x7d447f805504e6 0x238c1778be1047e))))) (q (q (q (q (w 0xc0028867121a 0x28c447e4055841a 0x83c016901305fa 0x6e428680d31e96) (w 0xad402a801100ea 0x14433890d11c6 0x1d0202ac0031202 0x1224236802107e2)) (q (w 0x9cc4138be104aa 0x4c177820d0606 0x154001890d11c6 0x15600189090c9a) (w 0x15c6ae81bd023d 0x356c68c8a0680c7 0x18c4748e15094a 0x64c0b688450042))) (q (q (w 0x1d602288eb05de 0x3d4a04bc21d0bf5 0x15c70a40c384c6 0x1ecc06185b904ba) (w 0x25c01080db02ba 0x3b3403e8075104a 0x9c17788eb008a 0x23dc10680550026)) (q (w 0x486001800510ca 0x841f881010f49 0x25c23688251c9a 0x48476684890606) (w 0x1417788f710ca 0x83400980550006 0x1aac20885348203 0x5244c580870aa6)))) (q (q (q (w 0x3a42b6857f0992 0x3e4c2498a290eda 0x20f41c1883f015a 0x6f43b3808f035e) (w 0x2cbc00986c300ae 0x8411f887110ba 0x21ec02a820d04ee 0xbbc0808003000a)) (q (w 0x102c1c0823c810f 0x16f41ac83c90d56 0x1d743b487d71486 0x289c313879b0f6a) (w 0x82416587530e9e 0x7ec1078b7d00ca 0x4c01386511e96 0x192c42e8b2f056a))) (q (q (w 0x9dc010823f10ee 0x40443d8055041a 0x3924043886d05de 0x1bc4e08003000a) (w 0xc00282ef10de 0x97c37b40658026 0x403c3328f4309f6 0x98c6bd800d00ae)) (q (w 0xbbc7a98f4b02f2 0x5a006c013004e 0x5e18d82b5144e 0x20fc49881930019) (w 0x1c7c18d80170ed2 0x36032810100aa 0x11c412e8d170775 0x1ebc7a9820b04c6)))))) (q (q (q (q (q (w 0x9dc00b80210ed2 0x4c01382ef0006 0x40402a831b041a 0x2a0a043c00d00ca) (w 0x24fc0388383065a 0x64c031885918fa 0x30c12e885880e3 0x9cc41c80db015a)) (q (w 0x21c04b802100e2 0x9c1778003001a 0xad410680550026 0x44a006c0650202) (w 0x29c7a5802d0402 0x3400881b9036e 0x82a006c2ef00ca 0x3400982ef0912))) (q (q (w 0xc0028e50801b 0x5840114065801a 0xf7c41a837d1276 0x9dc01080db1f26) (w 0xbbc10680d5018a 0x8e4b68b09113a 0x1dbc3da80c50b71 0x8fc0118855107e)) (q (w 0x2b144798b0912da 0xc763864d0c9e 0x124032800d00aa 0x360098da7001a) (w 0x90c04584f70929 0x38fc0c7863714b6 0x8ca011c6051fc6 0xc4479e40559bce)))) (q (q (q (w 0x176410786871b66 0x9c10681a71fc6 0x83c7a540658c0a 0x11c410540879b66) (w 0x1d4c3da85bd0117 0x141c7668ec7010e 0xbbc009800d1cea 0xc640fc8834810f)) (q (w 0x3af43258e75010e 0x4c0018be1031a 0x7546b04087801a 0x29e475882501b6) (w 0x2ee43a98d5f1059 0x13dc01080a700ca 0x1dd404f8e530c6e 0x141c20e83110686))) (q (q (w 0x1a1c3088bff1e7a 0x74c10783f10bb2 0x8347f180230be6 0x1814349802705de) (w 0x21c032c013001a 0x8407e8834810f 0x18d4291853717ce 0x3b3432580cb0a0e)) (q (w 0xbbc0018be1031a 0x29e043800d0026 0x123c268822b06d9 0x21c05386930c0a) (w 0x4c01382ef0006 0x192c0c64087801a 0x21e043800d007a 0x4c0438353008d))))) (q (q (q (q (w 0x369c032400d801a 0x32ea006c013001a 0x1efa023c3e3013e 0x1438f8e490636) (w 0xc5f0800d12d2 0x93c04040659d9a 0x392451389db1b66 0x3b1c66787bf0ed2)) (q (w 0xc5f0800d12d2 0xaa040cecd056a 0x8406985070d2a 0x2f9c0ec82fd0af2) (w 0x55c3928a2700ce 0x335417a876902a6 0x254c15a838505de 0x1dc094402b913a))) (q (q (w 0x664044876102a6 0xd64127821480cf 0x335401587690eb6 0x22744b1881100ce) (w 0xad41c28ec712a6 0x1b440e580208057 0x1c2c3a887e70312 0xd643b0875f0eb6)) (q (w 0xad4177861b0c4e 0xfc27640678c96 0x1ebc369804d0302 0x7401287cb146a) (w 0x1ca4392872d0002 0x1e4430182190e4e 0x637f87050e7a 0xe1412882a303c9)))) (q (q (q (w 0xad41798000803b 0x15a403b8ba08003 0x180a012c0e30b36 0x401282fd147a) (w 0x203c033801d0dfe 0x192c44c894f1066 0xad41c28ec70056 0xc5c18c83130622)) (q (w 0x160404581948003 0x254c41a81931262 0x2040008e490632 0x19400982ef00de) (w 0x25a40018be11d9a 0x62a00ecec7001a 0x1d8409b8721016a 0x86c53a80290a0e))) (q (q (w 0xbbc0dd813d0262 0x17c3c340259e96 0x3cc0768dd71ea6 0x24c42c0802501ee) (w 0x74325883300aa 0xc4418c80011c92 0xe14032806f0102 0x3af45f08ec71d9a)) (q (w 0x4c177800312d2 0x8044194001801a 0x2f8432581e1209e 0x401e80491d7a) (w 0x600990030006 0x7629c89cb09e1 0x9602982011641 0x65a015c2211c81))))))))) (q (q (q (q (q (q (q (q (w 0x15cc10f403f841a 0x38642ff88ff0042 0x2404326823f03ea 0x2424487890d10ce) (w 0x400682ef11c6 0x3432026c003000a 0x20940958471136e 0x19ec4ca89990042)) (q (w 0x193403e809700ea 0x23dc53288eb10ca 0x3417788f311f2 0x83400180050002) (w 0x36c08c4053809a 0x1ebc68b8f711076 0xc6c00b80210326 0x25d443e80970062))) (q (q (w 0x5e10682ef129a 0x83c61683eb0be9 0x1d6c4c58db306b2 0x333c3b4876d144e) (w 0xe1415a820d0002 0xc404b8b2e8063 0x1400082ef0d32 0x272018c20d0006)) (q (w 0x2c4456d844f0a22 0x30b433d8ad90e0e 0xd64027805903ce 0x1f245268db314ea) (w 0x1dac0748a270eb6 0xad46678b1d0ed2 0x1c4590404f870a 0x840278b2f0636)))) (q (q (q (w 0x3417780170062 0x13400180050002 0x1c1a00bc053056a 0x25bc4b68b09047e) (w 0x14c00b864d158a 0x40068003009a 0x3241008826802f 0x212018c8671202)) (q (w 0x12400680030172 0x27040368e3c809b 0x4f424e404f8092 0x13c01281b70e9e) (w 0x114018804d070a 0x4c17780170092 0x400c0018005001a 0x3ff433540178026))) (q (q (w 0x211c0b28f59093e 0x83c0f783f106e2 0x17cc620809100ae 0xad40b98633037a) (w 0x222c3028693041a 0x39c480890f1206 0xbbc219802110ce 0xc604c8c6e804b)) (q (w 0x34001802511c5 0x960008013002e 0x19ac022c4b11ff9 0x281444481db09e2) (w 0x1a4c2f9854500ae 0x83462083710c0a 0x40098017001a 0x2d8c3128d96809b))))) (q (q (q (q (w 0x23a42838573094a 0x2194073804d02de 0x3447988f911d6 0x83c17784330042) (w 0x8342f983f10c66 0x400b86050d26 0x3efc685404d8026 0x2e142708e3f1c0a)) (q (w 0x13b409e850717fe 0x1d4c385879b17e2 0x18cc10780e703b2 0x1a4c10685f307e2) (w 0x11429c404f8c0a 0x15c3b38165008b 0x21bc43e808d10da 0x10cc010804d009e))) (q (q (w 0x1a4c2f980250062 0x2eb462083710c0a 0x340008017041a 0x32c2026c2ef0026) (w 0x23e447588450b02 0xfb400b80010026 0x2aa027c003001a 0x253443e885b01ce)) (q (w 0xc442c98aec80a7 0x15611b82351032 0x21bc41e858119d9 0xad4029823100aa) (w 0x11fc02683ed009e 0x840068003175a 0x400980170866 0x134a012c02505de)))) (q (q (q (w 0x2eb435d853d08ca 0x18cc2f980631cbe 0xbbc001820d0d92 0x181401884330dee) (w 0x374c00081fb0d26 0xc60068013002e 0xc44e04025804a 0x4c177800300de)) (q (w 0x34177803f004a 0x360008013002e 0x5a012c20d0c65 0x3400980011eae) (w 0x21ec02e886e8003 0xc002800110c6 0x56453c811e801b 0x46a0401380ae))) (q (q (w 0x41a00bc9bb204a 0x2b52018c011069a 0x469d403f9ce2 0x14ec73a8092809b) (w 0x34c09784ee809f 0x208c56a81bb07e2 0x210c0c9825d016e 0x14e46884a51d72)) (q (w 0x18c47082730e0d 0x234c524805314ee 0x237c29d811513aa 0x1443181bf037a) (w 0x5c46588c9009e 0x14e02680010006 0x2d3c1ec85570d91 0x1bdc02984891e6e)))))) (q (q (q (q (q (w 0x13c0028863037e 0xc46580170a76 0x13602680011192 0x71c27b8a2f0535) (w 0x14724404f8d2e 0x17c7a940538006 0x15607d86fb007e 0x29ba02cc69714ee)) (q (w 0x13d40a7843b030e 0x11fc228863b08d6 0x5c02c86ed0a3a 0x16f475e405981f6) (w 0x5ea02ec7250f5e 0x2a400b800300b2 0x16ea02fc04d00a6 0x50c2c0822301c2))) (q (q (w 0x3af44b48be11262 0x3b3406083ed1c92 0x157c2368471091a 0x13c37d84070aae) (w 0x374c34b800309e2 0x17c3648057023e 0x3ec00b8053190a 0x17c36481db009a)) (q (w 0x13400b8053190a 0x321402f86c900fe 0x14e026801700a6 0x2d3a02fc0fb0305) (w 0x13d433186f70dba 0x311c7ae8b45060a 0x2a1c21f8ddb0322 0x17c2448f3708da)))) (q (q (q (w 0x13400b80fb0026 0x51c02f406380a6 0x17e026801700c6 0x4c36480591ce9) (w 0x17c7038c850152 0x4e026801700a6 0x4e00990250099 0x27b42e2889b0fe9)) (q (w 0x344338489036a 0x1400980170062 0x4c01c90250006 0x94c01d400d8002) (w 0x4c00680030062 0xc406e80248063 0x4c01c8017001a 0x4e763800d8002))) (q (q (w 0xc0028e510019 0x236c326800c800b 0x3fa400640178002 0x340018f74804b) (w 0x17fc4c188548063 0x23cc3db896f01fe 0x3411f8a770c9a 0x140098cbf0d36)) (q (w 0x347828057002e 0x14e08480ae809b 0x21546f38e8f03e5 0x14c4ea83df0aea) (w 0x1465f869b0bc2 0x4c00b8025047e 0x1934026893b113a 0x2b140068f05001a))))) (q (q (q (q (w 0x2a84006404d801a 0x1bac06386fc80a7 0x1a6c244800d14ee 0x9402980310026) (w 0x2ce202cc04d002e 0x193449d8835022e 0x40b44ea846d07e2 0x1b2418183d90a0e)) (q (w 0x122437b803100b2 0x1a6c026800d004a 0x347828013002e 0x13664a82808063) (w 0x1347478de70bb5 0x1cd4364404da016 0x369c4ef86f70b8a 0x1a6c02680250912))) (q (q (w 0x4c00280310072 0x7aa000c0010006 0x1bca002c23b00f2 0x18e45d689e50bbe) (w 0x18cc55780318786 0x335c73f809f041a 0x19aa01cc60502f6 0x160442a8165008a)) (q (w 0x2b14484896f19da 0x7bc1b880530c9a 0x8343198c410be6 0x181434b8e0700ae) (w 0x9400680130072 0x1160018001002e 0x14c32682451275 0xc0098039008a)))) (q (q (q (w 0x9400680170002 0x2dca006c00d1ca2 0x1a5c31a80cd0696 0x2eb400940398912) (w 0x9400684890002 0x12345d6803a801b 0x401280031382 0xc0068005001a)) (q (w 0x27c01840038002 0x18143198aaf19ae 0x39d473f820d0026 0x160008017004a) (w 0x18cc72f899703dd 0x83436480570026 0x9400b8c851c0e 0x600280010006))) (q (q (w 0x70c051400386aa 0x16a002c0011b1e 0xafc000400d8392 0x5e1cd80008027) (w 0x2012c3a30001 0x5ac000403182ee 0x1160ba80008077 0x2026c1710001)) (q (w 0x57c000405386d6 0x16e1b7800080b3 0x202fc1630001 0x1b14000406386ea) (w 0x19e1d5800080cb 0x2036c6c70001 0x3ac000407186d2 0x1f606c800080eb))))))) (q (q (q (q (q (q (w 0x203fc3610001 0x2af4000408186ce 0x21e0788000810b 0x2044ca630001) (w 0x2cf4000408d98b2 0x24e6e180008123 0x204bc0031c21 0x22ec000409d8eca)) (q (w 0x29e75b80008147 0xe62054ce230001 0x3c2c00040ab8006 0x2be0d28000815b) (w 0x205ac1b10001 0x2ddc00040b7a002 0x30660c80008173 0x2061c3570001))) (q (q (w 0x2cb400040c78c7a 0x32e0e280008193 0x2066c3010001 0x1b3c00040d3993a) (w 0x366092800081ab 0x206dc0030b5d 0x1b5c00040dd9d9e 0x3a65b2800081c3)) (q (w 0x2075c6210001 0x89400040ed8422 0x3ce1d2800081e3 0x207bcea30001) (w 0xc03040fb844e 0x18680f80008007 0x12000c9ef0001 0x3444040fd830a)))) (q (q (q (w 0x20c06640038006 0x3144064400d8676 0x3d8a041c0890d3e 0x2b74286856d0192) (w 0x25a418d867b0e92 0x20c69d8be10e3e 0xdf44dd80ed01f6 0x1a7a041c06d00c6)) (q (w 0x25a2064c0891bb2 0x15b42dd871f189a 0x12b4236856508e2 0x2894066c06d0802) (w 0x106c21c829b0192 0xdf44dd808307f2 0x20e75e806d00c6 0x26ec0568e2f1695))) (q (q (w 0x38bc1fc800b1db2 0xc40f889bb015a 0x2e03e80830102 0x14e41fc89cb0535) (w 0x13fc232820a8107 0x2740488a2508be 0x1b40768da10162 0x2c03f807d1376)) (q (w 0x15942ae827a8123 0x10e414d84ad019a 0x2f84512806d0836 0x1fc1fc8ed905b2) (w 0x1b40488009058a 0x3af44dd800b00a6 0x192c035400b9ea6 0x26ec005803d01f6))))) (q (q (q (q (w 0x5ec54884f08017 0x1b437b8bfb1446 0x9c440e809480a7 0xf140be86d50472) (w 0x1dc452683c71e1a 0x4fc0a087b90f62 0x25a42c08c9f0b76 0x34ec75e8be11262)) (q (w 0xb9c09a87111c92 0x1ae165837d004a 0x25a417e858101e9 0x1c440cd8d3b1262) (w 0xabc16e8ebd026e 0x54014806b00c6 0x32c107822f005a 0x1b9c23886b31e96))) (q (q (w 0x2b473986690cca 0x1b437b8f5319ba 0xfa45488ae900e6 0x1bdc0568053003a) (w 0x2c037805700da 0x84c4b440159376 0x1c447248ebd1262 0x1ac435980290272)) (q (w 0x19940ad8f4b08e2 0xfa46d78ae90cd2 0x2b404081f10106 0x1b44dd86f719ba) (w 0xec09e80570016 0x567a980150062 0x1bc00a80031381 0x60a001c9bb0016)))) (q (q (q (w 0x1b4642800b9c0e 0x3f2c7a540038006 0xcfc1a286e6802b 0xa607d89ba803b) (w 0x361c42a85cb0345 0x18c15789c90512 0xb63aa872d00ca 0x24c400d807701dd)) (q (w 0x4f402f81ad0356 0x20d415380bd005a 0xdf444e89531022 0x6e396808f04da) (w 0x38c14481510359 0x4ec17c89c90e7e 0xb63aa872d0636 0x4f4019859b0355))) (q (q (w 0xac405980ab0dfe 0x2f4153802d055e 0x22644a78833101e 0x9b4365801b0c96) (w 0x1cb4032837d0186 0x35c38b89d28037 0xc6c39687550036 0x20d432580348037)) (q (w 0x1bbc26f8137005b 0x92c12686a70cf2 0x145c33585fd168a 0x16ec2dc84710a0e) (w 0x2bc0d1403380ca 0x15d4377893109c2 0x1f84019c0330ada 0xa6c257801b0f72)))))) (q (q (q (q (q (w 0x1cc0768b270186 0xdf426e8015087e 0xc6c0328e7b0792 0x15d404585ba8037) (w 0xa6a01dc0671262 0x1cc0618b270066 0x5426e80ed087e 0x262c3da803b00ca)) (q (w 0xc6c00d876d0ede 0x2b4037808717c2 0x1c7c5f380890d3e 0xc7248d3b1ea6) (w 0x24c200dc9bb0052 0x11c402e8be713ce 0x11c01080d50eee 0x39fc35686b1013e))) (q (q (w 0x39d434a85070a76 0x3af2014c0650b4e 0xc04480290036 0x4da00dc9bb015a) (w 0x1fcc076824d0176 0x3c4400a8e051696 0x141c28b802d1ea6 0x307c4ca89311ec6)) (q (w 0x15cc5f0831b0fd2 0x2f9c4b480d90cf6 0x26ec04380ad0e3e 0xa669d80030036) (w 0x2b4334902b15d1 0x541178f4a805b 0x26ec01480871ce6 0x6e75e80030036)))) (q (q (q (w 0x1bc00d80fb1381 0x2e005801b9376 0x152014c6970111 0x11fc31d40338022) (w 0x13c75f803b87d2 0x14e014800d030e 0x14c02ec0ed1ea5 0x15400d40539c0e)) (q (w 0x2c4dd80530006 0x381c02e40538036 0x13c01d8f0280ab 0x343258055030e) (w 0x19da006c9bb0052 0x3f3c2a480db0c4a 0x293406f80e51a62 0x48c3b887a10f92))) (q (q (w 0x12943dc87af0f62 0x4340428f868077 0x19c42388b73067a 0xec09685bb0a0e) (w 0x192c7b185731132 0x39245f3896917c2 0xcdc1778053001a 0x26ec0148e070d2e)) (q (w 0xc00d800b0066 0x3ac04b40039d7a 0xc02281b68017 0x2b54017803e801b) (w 0xc07880870376 0x3400a401b801a 0x6c0268b8b023e 0xfec23640038006))))) (q (q (q (q (w 0x1942448c310f9a 0x19437b869f1376 0x51c4dd400d8006 0xcca006c00d0006) (w 0x14fa00ac6e71a86 0x6436080d10b7e 0xac2d040118022 0x38b43734019836a)) (q (w 0x219a00dc07501d2 0x1ab4023402b9b26 0x39d403284d10d62 0x26ec001800d0112) (w 0x2d3c6f1846a801b 0x3401640338912 0x364dd80030912 0x162436684b118c1))) (q (q (w 0x33c001402d80da 0xc244865e807f 0xcc2998af4808f 0xce00680030072) (w 0x11c0198dd30219 0xc4dd8489007e 0x3c6dd4003801a 0x3504810825b0c8a)) (q (w 0x83400184c10042 0x34322803c801b 0x6cc7bc400d814a 0x22041ed82c9042e) (w 0x834260802101ba 0x15cc00082168067 0x2f0c5cb87991e76 0xb246dd825b1292)))) (q (q (q (w 0x7746a0902107b6 0x83426080210066 0x3f407b8f3a8067 0x34019804b1102) (w 0x7ec373400d8006 0x1b403180170067 0x1b9a01cc00300ea 0x746a183cf002e)) (q (w 0x85c2528205106a 0x350481082c90c8a 0x8403a80dd0072 0x42c10680030982) (w 0x194c0204039801a 0x85c18d867b15b6 0xb46a08dbb2042 0x18c683837d018e))) (q (q (w 0x83400184c100da 0x51419c402d8216 0x40318f3b06fa 0x14479d400180ca) (w 0x85c33d8a0d16f2 0x191418d84a50002 0x2a5c1ed82c91b76 0xe40168d412042)) (q (w 0x83400184c10042 0x52000c00d0216 0x1d403180c1002e 0x5403883d0802b) (w 0x44116401580d2 0x60068001002a 0x17dc21281690c31 0x3604c840308da)))))))) (q (q (q (q (q (w 0xc106800101da 0x395471440019ea6 0x26420187db0406 0x5600180ed058a) (w 0xc00a80130065 0x1ca2000c00100ea 0x47a940158352 0x1bdc08e8fbe8003)) (q (w 0xb61ff8f42802f 0x1b9c053801700c5 0x1d4000800303f6 0x3d2c2f78f42802f) (w 0x1b403a8e050067 0x7ec37380a7002e 0x4c001800100ea 0x7ec37381bd01da))) (q (q (w 0x67a980750006 0x234c09685730075 0x5e44180211492 0x36ec120825b1785) (w 0x846a08bf10e52 0x39c00a8bf08073 0x5fc1ec85070a76 0x8401c80a90d16)) (q (w 0x4f454b820d0982 0x3b4018808100ea 0x374000820d001a 0x29f420f40158006) (w 0x2fc439382170592 0xe679d8a971a82 0x3b402f8031002a 0x13040109021001a)))) (q (q (q (w 0x409e820d0006 0x540518038802b 0x34076803100be 0x4f400184c10042) (w 0x834000808100ea 0xf3c00e8332802b 0x36ec03a888100d2 0x3cec0028a970382)) (q (w 0xc00680ed00be 0x400a820d0102 0x360de80ec800b 0x5600080030062) (w 0x12942a5856d05c9 0x29f401a8f4f160a 0x39c39387290352 0x46c469401d97e2))) (q (q (w 0x7446888431aea 0x39f200ec0210bc2 0x122421f886b1b2a 0x14346a340359862) (w 0x21b441e886f094a 0x22401a801d10f6 0x20403e813d01ba 0x7ec373806f00b6)) (q (w 0xb40108a3f00ea 0x3b4050805f002a 0x40018005037a 0x29f45418f4e803b) (w 0x39c39387290352 0x5c465403597e2 0xd446d88e111a2 0x19aa00bc0211592))))) (q (q (q (w 0x122437b846d0bd6 0x5c0158328806b 0x7407d80351592 0xb4076802100be) (w 0x16c09e8003037a 0x5600a80050002 0x6471e805f0019 0xc002801501f6)) (q (w 0xc8128f530002 0x3844f38f3a8003 0x1cb40218a970592 0x2cc3ce8111024e) (w 0x14ec0eb829b1486 0x1afc34482eb0a0e 0x8400986931766 0x44414286ba800b))) (q (w 0xfc4002875705c6 0x4c03e803315aa 0x69c37380710dca 0x1bdc036802d00ea) (w 0xc0008c410d26 0x2c0ed041a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644292654),(1,1884206),(2,594266231291273124200208252960),(5,8265006123571911639073),(7,15033966698),(8,9150598476039816716321),(9,12148170899),(13,136902151069742),(15,16175079581),(16,14362787926),(17,76473745654668521614262319),(18,12685058205),(19,139104395567159),(20,16980582583),(24,14698111123),(27,309521583738535054081213612064),(34,14698143899),(36,15032770593),(38,10671579275),(43,1794187),(44,10671595675),(45,16845725851),(48,100617327558790),(50,2072827),(52,1843345),(54,2056411),(58,11611234350),(60,9187491964187235819553),(68,2072822),(70,1581229),(73,120409141100703),(77,94569476735023),(90,1125997773713391663),(91,16980435127),(92,2015451),(98,36573917189986456011472951),(105,1125999973810520210),(110,2072769),(118,94018043166766),(121,15503450158),(123,1581213),(124,119860459257994),(129,1040455773435125943),(130,67706487500997274711064609),(135,871585958248666644077842006032),(138,15503917271),(145,13023815697238279733270),(150,12987070831177367224352),(153,8523413693779313475631),(163,1135043461714329825),(165,1085476365001809935),(179,136904298406033),(182,15503909017),(203,76171514199764864320585775),(211,1121523315976249390),(222,15503253550),(230,45640196709267473931952142),(241,8080574727574888022163),(251,9076838540038265815087),(254,8892344059007546433567),(262,227),(272,132506251927705),(292,1126020867820240923),(297,9187491964187234910241),(320,1008911880117485601),(333,14228750536),(354,100067639189650),(367,1121523862846480534),(374,75264635128894884081246356),(410,135805861159137),(411,1581239),(441,2398324453952576544793),(468,9298276029017134923869),(495,2150187987074937018954758542868512),(537,136905372786903),(722,5111721883152100232445456947511441),(782,1008892088638775327),(883,98967590625448),(922,123709890977992),(934,123709890822301),(959,72846304000421596683501674),(986,3514721),(987,80273610948714),(1001,132506252443793),(1005,15503851655),(1022,27506309415020548453507086),(1064,132506251894929),(1244,10671562887),(1248,1008911880251637793),(1251,118209782210714),(1263,132506655137993),(1279,160949132097927575430135726094),(1281,9298280537012527620276),(1286,37783211917454912755327005),(1308,26599578080272879938953242),(1342,3416411),(1377,27808651550416138681237526),(1378,15033172015),(1386,14631354506),(1398,1121528813870317752),(1412,1116998267818156087),(1447,132506252443864),(1473,1581237),(1477,10671579283),(1551,36574286124867380379582496),(1559,16779256039),(1568,136904701657289),(1583,12765709898994048819229),(1625,127558852821207),(1634,1008911880251703329),(1667,1126023616599343309),(1680,10551929453568162258958),(1697,12953395353),(1713,12214255663),(1747,16980517089),(1760,864778000343957537),(1795,1499271),(1822,1008911880251736097),(1824,864778000343892001),(1832,10603585566),(1842,1008889886528970839),(1889,80273610948655),(1891,1884207),(1923,16175136913),(1936,299610809168213914324107051039),(1947,16175079626),(1952,1135044011470151851),(1961,1392686),(1963,136905372786913),(1993,299610809352780439751368302624),(1998,79167991570447),(2002,215421213946507966182341214239),(2003,240186664156269352916145717279),(2016,1135026959979126877),(2036,1966127),(2041,356554237623604547965805649945),(2043,27506272462998250329464861),(2049,1974497),(2051,1008923974476578905),(2060,963853891262038105),(2066,15503646766),(2070,132506655138007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521491 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xa006c065185d 0x1a241764015837a 0x2fc01281e30b4a 0x310471e8cc51382) (w 0xc000800d04a6 0x3b4002801b0026 0x8340d386e7002a 0x1603a80030002)) (q (w 0xc002805b185d 0x3d4a002cf530002 0x14001800d1e82 0x3cc00190250002) (w 0x123408740018006 0x2001c4710912 0x3e9c4a340059d8e 0x20d4584802110a2))) (q (q (w 0x24241b9802307fe 0xa347f4814b1f3a 0x14000864d0526 0x2006c0dd041a) (w 0x5b401040139fd2 0x27fc06b80e7106a 0x37432689091612 0x400680130046)) (q (w 0x4728820d000a 0x25d2006c0011ac6 0x56487894d1e42 0x23fc48080371219) (w 0x3c8449f40179116 0xfc456140199266 0xc235846d0862 0x3e92001c07b0246)))) (q (q (q (w 0x129400183a90636 0x39c00a80170032 0x5634c81f68007 0x19344848b0913fd) (w 0x24245848fa6802f 0x1934149828d158a 0x5401080e7002e 0x66000820d032e)) (q (w 0x141c26782491471 0x1cd414d83f1169e 0x12244ef8d0708da 0x54010806d0032) (w 0xa00cc001041a 0x843268293051a 0x65c00b80192006 0x84073800d0026))) (q (q (w 0x4002820d002a 0x3e326800e8007 0x1403686f7066a 0x5e00980030002) (w 0x25bc49d8c5f10a9 0x3484393864d14fa 0x10c47fb88088033 0x1ec79b80690fee)) (q (w 0x5c007801f0032 0x83400a80210006 0x1400680010026 0x46b180011ca2) (w 0x3d5c80387fc8007 0x10cc495833d106a 0x141c0e682de800b 0x18140028aed1406))))) (q (q (q (q (w 0x16219892b094a 0x24ec0028f071f39 0x1a5c00986050172 0xc01480010c9a) (w 0x2d2002c0011d8e 0x4036805700c2 0x4b48168ac4801b 0x141c35287df0f6a)) (q (w 0x45433d893b0bfa 0x25b44b781031966 0x1a74044820d1d8e 0x432680050006) (w 0xc43db40158026 0x3fca00bc057001a 0x1d3441a90190fa6 0x2b1442a89df0442))) (q (q (w 0x24ec2528037141a 0x2dc4b7867b002e 0x25b444e89091256 0x4c00a8e071d8e) (w 0xcdc00080050c9a 0xe0008e510006 0x350c5c1808d0209 0x2002c0f70c3a)) (q (w 0x390200ac0030092 0x5e03c8dc102ce 0x7f400b80111b81 0x460098003002a) (w 0x4c00890030009 0xe0008e510006 0x34c16282070135 0x1b456a4005816a)))) (q (q (q (w 0x401181968023 0x100c23f80f8802b 0x4cc76340178fb6 0x26a00cc001041a) (w 0x24c02b896f004e 0x307c1be893b0cf6 0x14340628f9307be 0x242400a8b0912da)) (q (w 0x3b1c56288db113a 0xc00c8021041a 0x4326864f0026 0x141c3bf8e64802b) (w 0x3f044b783df006e 0x2274495893b016e 0x271c7638ac5001a 0x193c0098003002a))) (q (q (w 0x12006c0010c9a 0x6ec703802f0022 0xc00680070012 0x1343db40058002) (w 0x3b1a003c0031716 0x1340228007002e 0xc000864d000a 0x26e400540058026)) (q (w 0x140db80590502 0x3c00040058006 0x3d5c7634005800a 0x1e00280011fd2) (w 0x12004c1b70005 0x2e0008fe91b4e 0x3b0c24487db028d 0x13400280010026)))))) (q (w 0x2c00180091716 0xe 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h57 h59 h61 h71 h80 h88 h95 h97 h103 h111 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521491 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3902,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),(R u103 Z1790 103),Z2667⟩,⟨⟨Z353,Z3982,Z353,Z353⟩,(R Z1126 u88 88),(R u103 Z2041 103),(R u57 Z2971 57)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,Z1381,(R Z2219 u111 111),Z3325⟩,⟨Z669,Z1502,Z2345,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,(R u98 Z1829 98),Z2706⟩,⟨⟨(R u65 Z437 65),Z4009,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u57 Z2067 57),Z3071⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1406,Z2254,Z3456⟩,⟨(R Z721 u80 80),Z1530,Z2374,Z3733⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3943,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z986 18),Z1905,(R Z2802 u117 117)⟩,⟨⟨Z492,(R Z4029 u117 117),Z492,Z492⟩,Z1273,(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨Z620,Z4132,Z620,Z620⟩,Z1433,Z2274,Z3521⟩,⟨Z780,Z1617,(R (R Z2482 u111 111) u128 128),Z3794⟩⟩,⟨⟨⟨Z249,Z3963,Z249,Z249⟩,(R Z1072 u117 117),(R u98 Z1949 98),Z2897⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,(R u82 Z1325 82),(R u98 Z2163 98),Z3213⟩,⟨⟨Z648,Z4152,Z648,Z648⟩,Z1478,(R Z2323 u111 111),Z3595⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),Z2594,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),Z1799,Z2680⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z3986,(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,Z1135,(R u103 Z2045 103),Z3007⟩,⟨⟨Z557,(R Z4074 u117 117),Z557,Z557⟩,(R Z1389 u95 95),Z2224,Z3333⟩,⟨Z690,Z1507,Z2358,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,(R u98 Z1839 98),(R u55 Z2716 55)⟩,⟨⟨(R u65 Z446 65),Z4015,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1200,(R u57 Z2083 57),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z605,Z4118,Z605,Z605⟩,Z1415,Z2258,Z3463⟩,⟨Z725,Z1535,Z2378,Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3947,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),(R u34 Z1916 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z501,Z4034,Z501,Z501⟩,(R Z1287 u121 121),(R u34 Z2134 34),(R (R Z3175 u117 117) u121 121)⟩,⟨⟨Z626,Z4137,Z626,Z626⟩,Z1439,(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨Z784,(R (R Z1631 u31 31) u64 64),(R (R Z2487 u80 80) u128 128),Z3833⟩⟩,⟨⟨⟨Z281,Z3967,Z281,Z281⟩,(R u18 Z1081 18),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,(R u82 Z1332 82),(R Z2192 u47 47),Z3223⟩,⟨⟨Z653,Z4157,Z653,Z653⟩,Z1482,Z2327,Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u55 Z2607 55),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3913 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u34 Z1811 34),Z2691⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1145 55),Z2052,(R Z3016 u121 121)⟩,⟨⟨Z561,Z4081,Z561,Z561⟩,Z1394,Z2231,Z3385⟩,⟨Z704,Z1512,Z2363,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1852,Z2762⟩,⟨⟨(R u65 Z452 65),Z4019,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u57 Z1239 57),Z2097,Z3105⟩,⟨⟨(R Z612 u80 80),Z4123,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1424,Z2265,Z3488⟩,⟨(R (R Z750 u31 31) u47 47),Z1540,Z2435,Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3954,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1032,(R u98 Z1932 98),Z2859⟩,⟨⟨(R Z511 u66 66),Z4040,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1299 18),(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,Z1444,Z2307,Z3575⟩,⟨Z788,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3841⟩⟩,⟨⟨⟨Z293,Z3973,Z293,Z293⟩,(R u18 Z1089 18),Z2011,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z542,Z4059,Z542,Z542⟩,Z1344,Z2200,(R Z3227 u128 128)⟩,⟨⟨Z658,Z4163,Z658,Z658⟩,(R Z1494 u95 95),Z2331,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2640,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,Z940,Z1824,Z2699⟩,⟨⟨(R u1 Z417 1),Z4005,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R (R Z1180 u71 71) u88 88) u95 95) u119 119),Z2056,(R u127 Z3061 127)⟩,⟨⟨Z565,(R Z4093 u117 117),Z565,Z565⟩,Z1400,Z2247,Z3432⟩,⟨Z715,Z1525,Z2368,Z3719⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,(R u18 Z981 18),(R u103 Z1880 103),Z2794⟩,⟨⟨(R Z484 u2 2),Z4025,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1256,(R (R Z2114 u97 97) u121 121),(R Z3118 u128 128)⟩,⟨⟨(R Z616 u80 80),Z4127,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1428,Z2269,Z3495⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z1546,(R (R Z2458 u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R u98 Z1942 98),(R u55 Z2865 55)⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R u82 Z1316 82),(R u98 Z2157 98),Z3208⟩,⟨⟨Z643,Z4146,Z643,Z643⟩,(R (R Z1469 u31 31) u61 61),Z2311,Z3585⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3859⟩⟩,⟨⟨⟨Z305,Z3977,Z305,Z305⟩,(R u82 Z1109 82),Z2031,Z2965⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,(R (R Z1364 u31 31) u59 59),Z2212,Z3317⟩,⟨Z664,Z1498,Z2341,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1779 103),(R Z2645 u119 119),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3903,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z907 82),(R u103 Z1791 103),Z2670⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z3983,(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,Z1129,(R u103 Z2042 103),Z2991⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,Z1382,(R Z2221 u111 111),Z3327⟩,⟨Z670,Z1503,Z2354,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3923,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,(R u98 Z1836 98),Z2710⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,(R u57 Z2070 57),Z3087⟩,⟨⟨Z593,Z4115,Z593,Z593⟩,Z1407,Z2255,Z3458⟩,⟨Z722,Z1532,Z2375,Z3735⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3944,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R Z2804 u117 117)⟩,⟨⟨Z495,Z4030,Z495,Z495⟩,(R Z1283 u121 121),(R u34 Z2122 34),(R u127 Z3153 127)⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,Z1436,Z2275,Z3524⟩,⟨Z781,(R (R Z1628 u31 31) u64 64),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3799⟩⟩,⟨⟨⟨Z275,Z3964,Z275,Z275⟩,(R Z1074 u117 117),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,(R u82 Z1328 82),Z2166,Z3220⟩,⟨⟨Z650,(R Z4153 u117 117),Z650,Z650⟩,Z1479,(R Z2324 u111 111),Z3596⟩,⟨Z797,(R u98 Z1735 98),(R u55 Z2595 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u34 Z1800 34),Z2681⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z3987,(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,(R u55 Z1136 55),(R u103 Z2046 103),Z3010⟩,⟨⟨Z558,Z4075,Z558,Z558⟩,(R Z1390 u95 95),Z2228,Z3337⟩,⟨Z694,Z1508,Z2359,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,(R u98 Z1840 98),Z2753⟩,⟨⟨(R u65 Z447 65),Z4016,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,Z2086,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z606,(R Z4119 u117 117),Z606,Z606⟩,Z1420,Z2259,Z3465⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,Z2379,Z3745⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z504,Z4035,Z504,Z504⟩,Z1288,(R u34 Z2135 34),Z3177⟩,⟨⟨Z627,Z4139,Z627,Z627⟩,Z1440,(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨Z785,(R (R (R Z1653 u80 80) u88 88) u95 95),Z2488,Z3835⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R u18 Z1083 18),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨Z533,Z4056,Z533,Z533⟩,(R u82 Z1334 82),(R (R Z2193 u47 47) u59 59),(R Z3224 u128 128)⟩,⟨⟨Z654,(R Z4158 u117 117),Z654,Z654⟩,Z1490,(R Z2328 u111 111),Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2628,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3914,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z926,(R u34 Z1812 34),Z2692⟩,⟨⟨(R u1 Z411 1),Z3997,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1148 55),Z2053,(R u127 Z3049 127)⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,Z1395,Z2233,Z3412⟩,⟨Z705,Z1513,Z2364,Z3706⟩⟩,⟨⟨⟨Z160,Z3934,Z160,Z160⟩,(R u18 Z971 18),Z1860,Z2773⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,(R u57 Z1242 57),Z2103,Z3106⟩,⟨⟨(R Z613 u80 80),Z4124,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1425,Z2266,Z3489⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z1541,Z2446,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1038,(R u98 Z1936 98),(R u55 Z2860 55)⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,(R u18 Z1302 18),(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z632,(R Z4143 u117 117),Z632,Z632⟩,Z1446,Z2308,Z3578⟩,⟨Z789,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3849⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3974,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2026,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z543,(R Z4060 u117 117),Z543,Z543⟩,Z1349,Z2204,(R Z3229 u128 128)⟩,⟨⟨Z659,Z4164,Z659,Z659⟩,(R Z1495 u95 95),Z2332,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1769 u39 39),(R Z2641 u119 119),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3919,(R u1 Z99 1),(R u1 Z99 1)⟩,Z948,(R u98 Z1826 98),(R u55 Z2701 55)⟩,⟨⟨(R u1 Z423 1),Z4006,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2057,(R u127 Z3062 127)⟩,⟨⟨Z581,Z4095,Z581,Z581⟩,Z1401,Z2250,Z3437⟩,⟨(R Z718 u80 80),Z1527,Z2369,Z3722⟩⟩,⟨⟨⟨Z185,Z3939,Z185,Z185⟩,(R u18 Z982 18),(R u103 Z1882 103),Z2795⟩,⟨⟨Z486,Z4026,Z486,Z486⟩,Z1262,(R (R Z2115 u97 97) u121 121),(R Z3119 u128 128)⟩,⟨⟨(R Z617 u80 80),(R Z4128 u117 117),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1429,Z2270,Z3496⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1547,(R (R Z2459 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3960,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R u98 Z1943 98),(R u55 Z2866 55)⟩,⟨⟨Z522,(R Z4045 u117 117),Z522,Z522⟩,(R u82 Z1319 82),(R u98 Z2158 98),Z3209⟩,⟨⟨Z645,Z4149,Z645,Z645⟩,(R (R Z1470 u31 31) u61 61),Z2319,Z3589⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩,⟨⟨⟨Z308,Z3979,Z308,Z308⟩,(R u82 Z1119 82),(R Z2034 u39 39),(R u57 Z2966 57)⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,(R (R Z1366 u31 31) u59 59),Z2216,Z3318⟩,⟨Z666,(R Z1499 u95 95),Z2342,Z3637⟩,⟨(R u82 Z901 82),Z1780,(R Z2646 u119 119),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3904,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),Z1792,Z2678⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3984,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,Z1130,(R u103 Z2043 103),Z3003⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,Z1387,(R Z2222 u111 111),Z3328⟩,⟨Z671,Z1504,Z2356,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3924,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,(R u98 Z1837 98),(R u55 Z2712 55)⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,(R u57 Z2076 57),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,Z1412,Z2256,Z3460⟩,⟨(R Z723 u80 80),Z1533,Z2376,Z3737⟩⟩,⟨⟨⟨Z194,Z3945,Z194,Z194⟩,(R u82 Z999 82),(R u34 Z1910 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R Z1285 u121 121),(R u34 Z2125 34),(R u127 Z3154 127)⟩,⟨⟨Z622,Z4135,Z622,Z622⟩,Z1437,Z2276,Z3525⟩,⟨Z782,(R (R Z1629 u31 31) u64 64),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3816⟩⟩,⟨⟨⟨Z276,Z3965,Z276,Z276⟩,Z1076,(R u103 Z1985 103),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,(R u82 Z1329 82),Z2170,Z3221⟩,⟨⟨Z651,Z4154,Z651,Z651⟩,Z1480,(R Z2325 u111 111),Z3602⟩,⟨Z798,(R u98 Z1736 98),(R u55 Z2601 55),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3911,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),Z2682⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3988,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u55 Z1139 55),(R u103 Z2047 103),(R Z3013 u121 121)⟩,⟨⟨Z559,Z4077,Z559,Z559⟩,(R Z1392 u95 95),Z2229,Z3339⟩,⟨Z695,Z1509,Z2361,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,Z966,(R u98 Z1841 98),Z2755⟩,⟨⟨(R u65 Z449 65),Z4017,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1205,Z2091,Z3100⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,Z1421,Z2261,Z3467⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,Z2380,Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3951,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R Z509 u66 66),Z4036,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1293 18),(R u34 Z2137 34),Z3196⟩,⟨⟨Z628,Z4140,Z628,Z628⟩,Z1441,(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨Z786,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2511,Z3837⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,(R u18 Z1087 18),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z539,Z4057,Z539,Z539⟩,Z1337,(R (R Z2195 u47 47) u59 59),(R Z3225 u128 128)⟩,⟨⟨Z656,(R Z4160 u117 117),Z656,Z656⟩,Z1491,Z2329,Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2629,Z3876⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z935,(R u34 Z1813 34),Z2696⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2054,(R u127 Z3050 127)⟩,⟨⟨Z563,Z4085,Z563,Z563⟩,Z1398,Z2240,Z3417⟩,⟨Z706,Z1515,Z2365,Z3716⟩⟩,⟨⟨⟨Z172,(R Z3935 u117 117),Z172,Z172⟩,(R u18 Z972 18),Z1872,Z2776⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R u57 Z1248 57),(R (R Z2111 u97 97) u121 121),Z3111⟩,⟨⟨(R Z614 u80 80),Z4125,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1426,Z2267,Z3491⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1542,Z2448,Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3956 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1043,(R u98 Z1937 98),(R u55 Z2862 55)⟩,⟨⟨Z513,Z4042,Z513,Z513⟩,(R u18 Z1303 18),(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z633,(R Z4144 u117 117),Z633,Z633⟩,Z1447,Z2309,Z3579⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3854⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3975,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1107 82),Z2028,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z544,Z4061,Z544,Z544⟩,(R Z1362 u31 31),Z2205,(R u127 Z3253 127)⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,(R Z1496 u95 95),Z2333,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1777 103),(R Z2642 u119 119),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3920,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,(R u98 Z1827 98),(R u55 Z2703 55)⟩,⟨⟨(R u1 Z424 1),(R Z4007 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1184,Z2063,(R u127 Z3063 127)⟩,⟨⟨Z584,Z4099,Z584,Z584⟩,Z1403,Z2252,Z3439⟩,⟨(R Z719 u80 80),Z1528,Z2370,Z3724⟩⟩,⟨⟨⟨Z186,Z3940,Z186,Z186⟩,(R u18 Z983 18),(R u103 Z1893 103),(R Z2800 u117 117)⟩,⟨⟨Z489,Z4027,Z489,Z489⟩,Z1264,(R (R Z2116 u97 97) u121 121),(R Z3120 u128 128)⟩,⟨⟨Z618,Z4129,Z618,Z618⟩,Z1430,Z2271,Z3498⟩,⟨Z778,Z1551,(R (R Z2460 u47 47) u64 64),Z3771⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3961,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1063,(R u98 Z1944 98),(R u55 Z2869 55)⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,(R u82 Z1322 82),(R u98 Z2160 98),Z3211⟩,⟨⟨Z646,Z4150,Z646,Z646⟩,(R (R Z1471 u31 31) u61 61),Z2320,Z3591⟩,⟨Z794,(R u34 Z1714 34),(R u98 (R u82 Z2586 82) 98),Z3861⟩⟩,⟨⟨⟨Z314,Z3980,Z314,Z314⟩,(R u82 Z1120 82),(R u103 Z2039 103),(R u57 Z2968 57)⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,(R (R Z1367 u31 31) u59 59),(R Z2217 u111 111),Z3321⟩,⟨Z667,Z1500,Z2343,Z3639⟩,⟨(R u82 Z902 82),Z1781,Z2647,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3907,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R Z1796 u97 97),Z2679⟩,⟨⟨(R (R Z402 u71 71) u88 88),Z3985,(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,(R u55 Z1133 55),(R u103 Z2044 103),Z3004⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,(R Z1388 u95 95),Z2223,Z3331⟩,⟨Z678,Z1506,Z2357,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,Z962,(R u98 Z1838 98),(R u55 Z2713 55)⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u57 Z2080 57),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z600,Z4117,Z600,Z600⟩,Z1413,Z2257,Z3462⟩,⟨Z724,Z1534,Z2377,Z3739⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3946,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,(R Z1286 u121 121),(R u34 Z2132 34),(R u127 Z3166 127)⟩,⟨⟨Z625,(R Z4136 u117 117),Z625,Z625⟩,Z1438,Z2285,Z3546⟩,⟨Z783,(R (R Z1630 u31 31) u64 64),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨Z277,Z3966,Z277,Z277⟩,(R u18 Z1077 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z2908 u88 88) u119 119)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,(R u82 Z1331 82),(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,Z1481,(R Z2326 u111 111),Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R u55 Z2606 55),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3912,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u34 Z1810 34),Z2690⟩,⟨⟨Z406,Z3995,Z406,Z406⟩,(R u55 Z1142 55),Z2051,(R Z3015 u121 121)⟩,⟨⟨Z560,Z4078,Z560,Z560⟩,(R Z1393 u95 95),Z2230,Z3341⟩,⟨Z702,Z1510,Z2362,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,Z967,Z1850,Z2761⟩,⟨⟨(R u65 Z450 65),Z4018,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,Z2094,Z3101⟩,⟨⟨Z611,Z4122,Z611,Z611⟩,Z1423,Z2262,Z3471⟩,⟨(R (R Z749 u31 31) u47 47),Z1539,Z2381,Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3952,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,(R u34 Z1922 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R Z510 u66 66),Z4039,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z630,Z4141,Z630,Z630⟩,Z1442,(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨Z787,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3840⟩⟩,⟨⟨⟨Z289,Z3972,Z289,Z289⟩,(R u18 Z1088 18),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u57 Z2922 57)⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,Z1341,(R (R Z2196 u47 47) u59 59),(R Z3226 u128 128)⟩,⟨⟨Z657,(R Z4161 u117 117),Z657,Z657⟩,Z1493,Z2330,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2630,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3917,(R u1 Z89 1),(R u1 Z89 1)⟩,Z937,(R u34 Z1815 34),Z2697⟩,⟨⟨(R u1 Z415 1),Z4000,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R (R Z1179 u71 71) u88 88) u95 95) u119 119),Z2055,(R u127 Z3051 127)⟩,⟨⟨Z564,Z4091,Z564,Z564⟩,Z1399,Z2242,Z3427⟩,⟨Z714,Z1516,Z2367,Z3718⟩⟩,⟨⟨⟨Z176,Z3936,Z176,Z176⟩,(R u18 Z974 18),(R Z1875 u39 39),Z2793⟩,⟨⟨(R Z483 u2 2),Z4024,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u57 Z1251 57),(R Z2112 u97 97),Z3117⟩,⟨⟨Z615,Z4126,Z615,Z615⟩,Z1427,Z2268,Z3493⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z1545,(R (R Z2456 u47 47) u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3957,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1046,(R u98 Z1938 98),(R u55 Z2863 55)⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,(R u18 Z1305 18),(R u98 Z2154 98),(R Z3202 u61 61)⟩,⟨⟨Z634,Z4145,Z634,Z634⟩,Z1452,Z2310,Z3582⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3858⟩⟩,⟨⟨⟨Z302,(R Z3976 u117 117),Z302,Z302⟩,(R u82 Z1108 82),Z2029,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z545,Z4063,Z545,Z545⟩,(R (R Z1363 u31 31) u59 59),Z2211,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨Z663,(R Z1497 u95 95),Z2339,Z3633⟩,⟨(R u18 Z890 18),(R u103 Z1778 103),(R Z2643 u119 119),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3921,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,(R u98 Z1828 98),(R u55 Z2704 55)⟩,⟨⟨(R u65 Z434 65),(R Z4008 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2064,(R Z3068 u121 121)⟩,⟨⟨Z588,Z4101,Z588,Z588⟩,Z1404,Z2253,Z3445⟩,⟨(R Z720 u80 80),Z1529,Z2371,Z3730⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,(R u18 Z985 18),(R (R Z1903 u97 97) u117 117),(R Z2801 u117 117)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,Z1267,Z2117,(R Z3122 u128 128)⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1432,Z2273,Z3505⟩,⟨Z779,Z1606,Z2472,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3962,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1071 u117 117),(R u98 Z1948 98),Z2872⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,(R u82 Z1323 82),(R u98 Z2161 98),Z3212⟩,⟨⟨Z647,Z4151,Z647,Z647⟩,(R (R Z1473 u31 31) u61 61),Z2322,Z3593⟩,⟨Z795,(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3863⟩⟩,⟨⟨⟨(R Z323 u39 39),Z3981,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1121 82),(R u103 Z2040 103),(R u57 Z2969 57)⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,Z1375,(R Z2218 u111 111),Z3323⟩,⟨Z668,Z1501,Z2344,Z3641⟩,⟨(R u82 Z903 82),(R u103 Z1789 103),Z2656,Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
