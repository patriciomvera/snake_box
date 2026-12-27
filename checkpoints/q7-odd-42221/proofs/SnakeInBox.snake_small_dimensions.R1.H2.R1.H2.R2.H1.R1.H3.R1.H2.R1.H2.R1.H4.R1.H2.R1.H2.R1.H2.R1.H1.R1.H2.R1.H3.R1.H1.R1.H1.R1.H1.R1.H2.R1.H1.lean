import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2455115 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 647239) (lf 3252619)) (node (node (lf 1187975) (lf 15301640259) (lf 1187975) (lf 1187975)) (lf 106114751783081) (lf 119311441764553) (lf 3473719)) (node (lf 47830836387863) (lf 1531963) (lf 1013431976714698912) (lf 3506535)) (node (lf 10671579287) (lf 46734143692805) (lf 62129722466349) (lf 109961363914776))) (node (node (node (lf 4630618117) (lf 12214362166) (lf 4630618117) (lf 4630618117)) (lf 101166412513416) (lf 5839167571) (lf 3195149)) (node (node (lf 10805715081) (lf 17047289928) (lf 10805715081) (lf 10805715081)) (lf 1387137825643986964) (lf 136904298930329) (lf 3547567)) (node (lf 48930482233353) (lf 1482909) (lf 13134568226422340206660) (lf 3449251)) (node (lf 123705863954589) (lf 1630279) (lf 1076488969238724782) (lf 10469531676))) (node (node (node (lf 1122313) (lf 12482895930) (lf 1122313) (lf 1122313)) (lf 11611234445) (lf 12544200349672429731860) (lf 3424537)) (node (node (lf 46730922074131) (lf 14227996756) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 51133398294557) (lf 3211601)) (node (lf 50029725442067) (lf 140200686117039) (lf 108203214782563847118569510) (lf 12214919222)) (node (lf 11476983971) (lf 99135164195684672269221896) (lf 1007715) (lf 105564391079976))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 103367511405016791359471638) (lf 3457321)) (node (node (lf 117108525670547) (lf 16644866148) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297241) (lf 8265136760400524181660) (lf 3244381)) (node (lf 10477894764999764770828) (lf 12953575609) (lf 62129454227497) (lf 15436144742)) (node (lf 55528894341157) (lf 1925325) (lf 16711876792) (lf 102266124582956)))) (node (node (node (node (lf 1335429) (lf 12080242740) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 1695943) (lf 3391749)) (node (node (lf 1433735) (lf 2031683) (lf 1433735) (lf 1433735)) (lf 864788446912544912) (lf 136904298930391) (lf 3391803)) (node (lf 47832447049751) (lf 11585104751532957909018) (lf 6913040483) (lf 3342703)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 15906676941) (lf 15033630744))) (node (node (node (lf 13221568645) (lf 13893025846) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 5839151123) (lf 3244303)) (node (node (lf 14027202705) (lf 1835087) (lf 14027202705) (lf 14027202705)) (lf 12349513876) (lf 8255152219) (lf 3211591)) (node (lf 10330573015638421454856) (lf 35738356244535) (lf 13134568226422339960868) (lf 3416479)) (node (lf 88521223381137) (lf 98531217821735768159698950) (lf 70926084186217) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 15033909306) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 119311307530437) (lf 3195163)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 15101305051) (lf 3391829)) (node (lf 10404369013426501148690) (lf 140200551866527) (lf 131407143297191) (lf 1597575)) (node (lf 29139809902627) (lf 114912455614661) (lf 811059) (lf 11274936360))) (node (node (node (lf 1155085) (lf 12885819456) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 122610110881943) (lf 3440941)) (node (node (lf 99516071190661) (lf 17047535718) (lf 99516071190661) (lf 99516071190661)) (lf 101716973658265) (lf 140202833862875) (lf 3318163)) (node (lf 10805813403) (lf 869299194036617376) (lf 7315742763) (lf 2031751)) (node (lf 30239724216359) (lf 1679437) (lf 1702428286225432634) (lf 109962706092076)))) (node (node (node (node (lf 1335443) (lf 15033860148) (lf 1335443) (lf 1335443)) (lf 57727112224777) (lf 62127843418185) (lf 3514795)) (node (node (lf 1140957193) (lf 13422420040) (lf 1140957193) (lf 1140957193)) (lf 3557187619) (lf 123709622493385) (lf 3277119)) (node (lf 118208171548823) (lf 1581243) (lf 6913024035) (lf 3482023)) (node (lf 35736342749213) (lf 125908377215173) (lf 1957999) (lf 16644243480))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 14295916691) (lf 3490065)) (node (node (lf 10134659219) (lf 2031695) (lf 10134659219) (lf 10134659219)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 3457353)) (node (lf 6789122479188201341064) (lf 35738356211743) (lf 15369781444) (lf 10469212167)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 111225898279995991999184944) (lf 126454307012636))) (node (node (node (lf 79790579942186610048679940) (lf 16644522042) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243499) (lf 972894631594852500) (lf 3490077)) (node (node (lf 46732801155093) (lf 17047404630) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 123709890928845) (lf 3359063)) (node (lf 981886983952621714) (lf 1581121) (lf 1071983720075411622) (lf 1695879)) (node (lf 55528894275619) (lf 936859236700815496) (lf 1851602) (lf 15033761832))) (node (node (node (lf 42334217805837) (lf 13423370312) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605737) (lf 999917878962077846) (lf 3375413)) (node (lf 117110136283269) (lf 136902151184553) (lf 140202699579551) (lf 3391845)) (node (lf 1302559) (lf 811075) (lf 16040943843) (lf 92369177608216)) (node (lf 56628540137507) (lf 5167947789) (lf 17114710238) (lf 15033794604)))) (node (node (node (node (lf 1089541) (lf 16644472884) (lf 1089541) (lf 1089541)) (lf 10920940892388331913224) (lf 123709085556881) (lf 3211529)) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 1482805) (lf 119311307448473) (lf 3440961)) (node (lf 7895918115861830975622) (lf 1581237) (lf 15772475619) (lf 3506547)) (node (lf 35736342732817) (lf 125908377182341) (lf 13503516619794991923246) (lf 98966515908636))) (node (node (node (lf 1122439) (lf 17047142454) (lf 1122439) (lf 1122439)) (lf 11068532859376786292772) (lf 8043744303020015894674) (lf 3490067)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 11437512784544503480342) (lf 14967070875) (lf 3195211)) (node (lf 7969822190145161560200) (lf 140200686117051) (lf 61029808136231) (lf 11543830572)) (node (lf 2617548835) (lf 57729259986953) (lf 1007735) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 11879702699) (lf 48934106488855) (lf 3309863)) (node (node (lf 46732801122309) (lf 2031840) (lf 46732801122309) (lf 46732801122309)) (lf 106115288719513) (lf 15101304989) (lf 3539287)) (node (lf 18143888187405) (lf 1441187619047604256) (lf 62129454243913) (lf 14362402902)) (node (lf 29139809902597) (lf 647245) (lf 1684411688424226870) (lf 16644374568))) (node (node (node (lf 112709673787525) (lf 14362001475) (lf 112709673787525) (lf 112709673787525)) (lf 35737416572945) (lf 48934106603545) (lf 3506485)) (node (lf 17044108140563) (lf 9150449853405433594024) (lf 123710025179345) (lf 3539301)) (node (lf 6375596055) (lf 1859779) (lf 62129722712165) (lf 102264782405656)) (node (lf 100616656707747) (lf 15906480325) (lf 3162371) (lf 16644407340))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 778319) (lf 3285391)) (node (node (lf 1302673) (lf 15302418532) (lf 1302673) (lf 1302673)) (lf 97318390276241) (lf 136903762043093) (lf 3506487)) (node (lf 47832447000599) (lf 34638576050203) (lf 1013431976446263456) (lf 3539303)) (node (lf 12819095707) (lf 55530236715013) (lf 59930162339885) (lf 10201194520))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 101166882300040) (lf 6107603027) (lf 3326221)) (node (node (lf 11879456905) (lf 14227767375) (lf 11879456905) (lf 11879456905)) (lf 1387137825643986964) (lf 136903761928345) (lf 3178821)) (node (lf 10330320810210796666888) (lf 1417373) (lf 13134568226422340206628) (lf 3187075)) (node (lf 106113677910169) (lf 56630687899719) (lf 1144045712696787118) (lf 13087506460))) (node (node (node (lf 22541666164741) (lf 13893058618) (lf 22541666164741) (lf 22541666164741)) (lf 15906250925) (lf 12544182333624451366932) (lf 3473689)) (node (node (lf 29139004465171) (lf 16644735060) (lf 29139004465171) (lf 29139004465171)) (lf 855785096552431766) (lf 51132995575837) (lf 3293521)) (node (lf 50031738724379) (lf 140200686117023) (lf 108203214782563297027211302) (lf 12483354682)) (node (lf 15235080355) (lf 99135754527523827993837576) (lf 1007699) (lf 11274838056))) (node (node (node (lf 110512261177481) (lf 15033958464) (lf 110512261177481) (lf 110512261177481)) (lf 12819226791) (lf 103367511432038939215052822) (lf 3506473)) (node (node (lf 117110136283283) (lf 17047519332) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703145) (lf 1826911) (lf 3277149)) (node (lf 10478164982626875818004) (lf 12953575601) (lf 57731139051561) (lf 917511)) (node (lf 55528894275589) (lf 1794243) (lf 16711876792) (lf 105564659515436)))) (node (node (node (node (lf 1597573) (lf 13893009460) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1827023) (lf 3449251)) (node (node (lf 1433759) (lf 2031811) (lf 1433759) (lf 1433759)) (lf 864788446778294416) (lf 123709622509721) (lf 3440955)) (node (lf 84023517546408279781031942) (lf 11585104749883086422042) (lf 7181475939) (lf 3408241)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 15906676909) (lf 125354526933016))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (lf 58827831877675) (lf 6107586579) (lf 3260687)) (node (node (lf 7674638256168252833928) (lf 15301640271) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 6241869851) (lf 3227975)) (node (lf 10330573015638421438472) (lf 35738356244527) (lf 130307497681093) (lf 3383707)) (node (lf 123705863938201) (lf 127008023060679) (lf 70926084153393) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 125356808634426) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 121510599237829) (lf 3244315)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 123709890977949) (lf 3473749)) (node (lf 120407194837147) (lf 140200551833775) (lf 130857387704518) (lf 13422362631)) (node (lf 55528088969251) (lf 119310502125765) (lf 679987) (lf 13892911144))) (node (node (node (lf 24740957921293) (lf 16644571200) (lf 24740957921293) (lf 24740957921293)) (lf 26941189365801) (lf 999917878962176198) (lf 3457325)) (node (node (lf 117108257235077) (lf 2031728) (lf 117108257235077) (lf 117108257235077)) (lf 136901614280873) (lf 140202833862871) (lf 3342687)) (node (lf 10537361557) (lf 565315) (lf 7181459499) (lf 2080775)) (node (lf 56628003282983) (lf 5436448837) (lf 1941725) (lf 13892943916)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 10920940892388331929636) (lf 62127843385361) (lf 3547567)) (node (node (lf 2214731789) (lf 116561655005256) (lf 2214731789) (lf 2214731789)) (lf 3557187603) (lf 136904298930389) (lf 3350935)) (node (lf 118209782161559) (lf 1532085) (lf 15504023779) (lf 3539313)) (node (lf 35736342749209) (lf 117111478853765) (lf 62129856929895) (lf 17046896664))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 1417261) (lf 14698602707) (lf 3358995)) (node (node (lf 10403094675) (lf 2031823) (lf 10403094675) (lf 10403094675)) (lf 11437512784544503578662) (lf 14967087323) (lf 3490121)) (node (lf 7969714099905612644488) (lf 34638576148527) (lf 129757741859012) (lf 10470088732)) (node (lf 123708011454617) (lf 1646665) (lf 111225344864161882050265136) (lf 10469900316))) (node (node (node (lf 79791760533807327459983364) (lf 17047175226) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 990909030104334484) (lf 3178785)) (node (node (lf 29139004465157) (lf 15302656100) (lf 29139004465157) (lf 29139004465157)) (lf 101717107974297) (lf 15101305045) (lf 3408215)) (node (lf 1286173) (lf 35738356162593) (lf 62129454243941) (lf 14227767303)) (node (lf 29140078370853) (lf 972888033719779464) (lf 7986798679) (lf 125355600674856))) (node (node (node (lf 9887797112474236461060) (lf 647235) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055115281) (lf 999917328870719638) (lf 3391797)) (node (lf 6641530511650192507012) (lf 136902151184537) (lf 123710025212121) (lf 3424613)) (node (lf 4228128799) (lf 1614019) (lf 16040943787) (lf 94568200896536)) (node (lf 56628540203047) (lf 14832771277) (lf 17114710206) (lf 125355869110316)))) (node (node (node (node (lf 872488965) (lf 17047126068) (lf 872488965) (lf 872488965)) (lf 828759099802173576) (lf 123709085524113) (lf 3227913)) (node (node (lf 82209907429036952849055752) (lf 126457259802696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387137825643986964) (lf 136903762026649) (lf 3473729)) (node (lf 7896026205551422750854) (lf 1581229) (lf 15504007331) (lf 3228023)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 140203773485287) (lf 100066027552796))) (node (node (node (lf 1237127) (lf 105565599039546) (lf 1237127) (lf 1237127)) (lf 11068532859376786292748) (lf 1744981) (lf 3277079)) (node (node (lf 1220629) (lf 15034122324) (lf 1220629) (lf 1220629)) (lf 93696104730988573316399126) (lf 14698569883) (lf 3244363)) (node (lf 1269787) (lf 106115691372719) (lf 108203214782563847118798918) (lf 12080021511)) (node (lf 2886000675) (lf 57729796874309) (lf 974947) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 12885549120) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 103367511432038939215151174) (lf 3375401)) (node (node (lf 86321931657363) (lf 2080992) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184567) (lf 14832804045) (lf 3359067)) (node (lf 51129505521685) (lf 1441222253865320496) (lf 62129454243881) (lf 1835015)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 2040024) (lf 17047027752))) (node (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446953) (lf 48934106505241) (lf 3522869)) (node (lf 30238247673875) (lf 9150449853405433594008) (lf 123710025113761) (lf 3359079)) (node (lf 6375858207) (lf 1613893) (lf 59930565189677) (lf 105563317338136)) (node (lf 127004935774371) (lf 13758931085) (lf 3187075) (lf 17047060524))))) (node (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 909391) (lf 3326211)) (node (node (lf 1433745) (lf 917571) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 119311441764505) (lf 3522871)) (node (lf 47830836371475) (lf 11584834533905444192282) (lf 1013430876934635680) (lf 3211631)) (node (lf 14966579355) (lf 55531042086981) (lf 15906726117) (lf 116558433779736))) (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 5704933395) (lf 3162383)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 169328347742228) (lf 1794139) (lf 3227973)) (node (lf 10330573015638421454868) (lf 864793395117523100) (lf 13134550210374361710628) (lf 3219847)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 70926084202605) (lf 109961632350236))) (node (node (node (lf 40133852209157) (lf 116560715481146) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693907596) (lf 12544200348022960848916) (lf 3490073)) (node (node (lf 46732801122323) (lf 17047388244) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168998) (lf 1567303803656044572) (lf 3342673)) (node (lf 50031738740763) (lf 140200551866551) (lf 131407143526599) (lf 12885426183)) (node (lf 124256223805603) (lf 99135754527527676485877768) (lf 1007667) (lf 13087604776))) (node (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 103367511432038389123694614) (lf 3522857)) (node (node (lf 86321931657349) (lf 15435956326) (lf 86321931657349) (lf 86321931657349)) (lf 106115288703129) (lf 1576312102422429726) (lf 3211615)) (node (lf 10478164980977407000588) (lf 12953575585) (lf 62129453998121) (lf 1106032)) (node (lf 1368103) (lf 1925339) (lf 8255266875) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 1958095) (lf 3457285)) (node (node (lf 927837191354318982) (lf 2080835) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 136903762043081) (lf 3211583)) (node (lf 100615582834835) (lf 12819325083) (lf 6778806307) (lf 3441009)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 15906480301) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (lf 58827831894059) (lf 14430150867) (lf 3293455)) (node (node (lf 1812127763) (lf 917583) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 8255168603) (lf 3342663)) (node (lf 119307280507029) (lf 35738356244511) (lf 129757741859012) (lf 10200743943)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 70926083956785) (lf 15033663516))) (node (node (node (lf 40134926016521) (lf 126456320278586) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 990910679573217476) (lf 3277083)) (node (node (lf 29138736029701) (lf 14362214486) (lf 29138736029701) (lf 29138736029701)) (lf 104465886920854) (lf 14832853205) (lf 3490133)) (node (lf 837756402579759250) (lf 140200551833759) (lf 130857387704486) (lf 13422878792)) (node (lf 29140078338083) (lf 972891882211819716) (lf 13651140118577370775602) (lf 116559507521576))) (node (node (node (lf 42334217707533) (lf 17047224384) (lf 42334217707533) (lf 42334217707533)) (lf 35737416622121) (lf 999917878962176150) (lf 3522861)) (node (node (lf 117110136316053) (lf 2080880) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 140202833862815) (lf 3514795)) (node (lf 10805813397) (lf 581699) (lf 16040960235) (lf 2080903)) (node (lf 56628540153895) (lf 6241755205) (lf 1933532) (lf 116559775957036)))) (node (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (lf 10920940888539839889416) (lf 12396576851988690042896) (lf 3383707)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 3959873587) (lf 123709622493337) (lf 3375425)) (node (lf 118209782145171) (lf 1532077) (lf 15772459235) (lf 3359091)) (node (lf 18143888220177) (lf 125907571875973) (lf 62129856929839) (lf 92369446043676))) (node (node (node (lf 319495) (lf 12214730806) (lf 319495) (lf 319495)) (lf 26941055131661) (lf 14430134419) (lf 3391763)) (node (node (lf 10403111059) (lf 2080847) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578646) (lf 14832853203) (lf 3539273)) (node (lf 7969822186296669536392) (lf 34638576148511) (lf 15839568068) (lf 11274616839)) (node (lf 123708011454609) (lf 40136939708425) (lf 111225898279995991998988336) (lf 16644276252))) (node (node (node (lf 79791760605864921497911300) (lf 12885450816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 990910679573102740) (lf 3391779)) (node (node (lf 46731190509573) (lf 15436873830) (lf 46731190509573) (lf 46731190509573)) (lf 136901614297269) (lf 123709890928797) (lf 3473751)) (node (lf 18143888236557) (lf 70922862583857) (lf 57731273498697) (lf 14228185172)) (node (lf 24741763391493) (lf 972891882211819656) (lf 7986798647) (lf 126455112319016))) (node (node (node (lf 9887797121270329483268) (lf 14227767363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672361) (lf 1777753) (lf 3424565)) (node (lf 7822122132367603810436) (lf 136901614182553) (lf 123710025212113) (lf 3457381)) (node (lf 2080595991) (lf 1630403) (lf 1071986469458690218) (lf 98966247473176)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 17114579134) (lf 126455380754476)))) (node (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 101166882300070) (lf 941365585509941392) (lf 3293449)) (node (node (lf 10805715085) (lf 13422690376) (lf 10805715085) (lf 10805715085)) (lf 169328347856932) (lf 136904298930377) (lf 3506497)) (node (lf 1253401) (lf 1581213) (lf 1876069) (lf 3252619)) (node (lf 10625473221738958618640) (lf 8412634141899923931268) (lf 140203773485231) (lf 102265050841116))) (node (node (node (lf 1368199) (lf 13087752250) (lf 1368199) (lf 1368199)) (lf 11068532859376786243596) (lf 51132995510293) (lf 3375385)) (node (node (lf 15944596496403) (lf 125358553464916) (lf 15944596496403) (lf 15944596496403)) (lf 105015777091751) (lf 999920078253867162) (lf 3260747)) (node (lf 32437673631771) (lf 106115691372703) (lf 108203214782563847118798886) (lf 12080701492)) (node (lf 6644129827) (lf 48933166948361) (lf 974931) (lf 100066832859176))) (node (node (node (lf 110512261111941) (lf 13893107776) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 103366625961301253300994070) (lf 3408169)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 101717107875993) (lf 14832803997) (lf 3539291)) (node (lf 51129505521677) (lf 1441222253865320480) (lf 57731273269289) (lf 1835143)) (node (lf 55528088969221) (lf 1679555) (lf 2039992) (lf 98967589650476))) (node (node (node (lf 385041) (lf 1835075) (lf 385041) (lf 385041)) (lf 62126769446929) (lf 48933972287513) (lf 3359031)) (node (lf 47830433718291) (lf 9150418326558640242840) (lf 1013431976714764496) (lf 3408231)) (node (lf 10805829783) (lf 46734412161093) (lf 62129722662989) (lf 10201096216)) (node (lf 100617059377319) (lf 15906611405) (lf 3195139) (lf 100067638165556))))) (node (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 1712335) (lf 3350935)) (node (node (lf 1302663) (lf 1597552) (lf 1302663) (lf 1302663)) (lf 864788446912544936) (lf 123709622509769) (lf 3359035)) (node (lf 47832446984211) (lf 11585104751532957909034) (lf 1859683) (lf 3285391)) (node (lf 12819095703) (lf 55531042021381) (lf 15906726061) (lf 117657945423896))) (node (node (node (lf 78582687194285503361908741) (lf 12214460470) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438747504683) (lf 6107619411) (lf 3211535)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 12416622741) (lf 6376104027) (lf 3342661)) (node (lf 10330573011789929414664) (lf 1564735) (lf 13134568224772871192612) (lf 3277179)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 62129856946257) (lf 13892812828))) (node (node (node (lf 40134925950981) (lf 117660227125306) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 12544200349672429617172) (lf 3522841)) (node (node (lf 15944596496389) (lf 15034138710) (lf 15944596496389) (lf 15944596496389)) (lf 104465954168982) (lf 123709890978005) (lf 3375445)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 131407143526567) (lf 12886007872)) (node (lf 24741763391523) (lf 99135754527527676485861384) (lf 811091) (lf 109962437656616))) (node (node (node (lf 7379382255801213173892) (lf 126456722931776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 122610110881991) (lf 3391789)) (node (node (lf 117108525703317) (lf 16644882534) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184565) (lf 123710025195735) (lf 3244383)) (node (lf 10478164982626875768844) (lf 12953526433) (lf 1925227) (lf 2031623)) (node (lf 30239321546787) (lf 1053962173398220994) (lf 8255135803) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 1712209) (lf 3482023)) (node (node (lf 1187857) (lf 2080963) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 136903762043033) (lf 3244351)) (node (lf 100615985504407) (lf 104466155389082) (lf 7181492323) (lf 3457393)) (node (lf 18144022470681) (lf 112713432342661) (lf 1067481769849749676) (lf 10201464856))) (node (node (node (lf 882786900221427845) (lf 15033876534) (lf 882786900221427845) (lf 882786900221427845)) (lf 1053937981860438178) (lf 14698586323) (lf 3326223)) (node (node (lf 82814444134824463330082835) (lf 1695856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 65424633159703) (lf 8255135771) (lf 3375433)) (node (lf 88520954929289) (lf 35738356211759) (lf 15839568098) (lf 10201653272)) (node (lf 106113677861009) (lf 8486430125394151096454) (lf 111225898279995991999184976) (lf 125354795368476))) (node (node (node (lf 40134926082057) (lf 12483166266) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 990910679573217428) (lf 3391773)) (node (node (lf 46730922074117) (lf 16644751446) (lf 46730922074117) (lf 46730922074117)) (lf 106115288719541) (lf 14832853149) (lf 3539285)) (node (lf 981871590655615122) (lf 7084410014100092207262) (lf 127008761233574) (lf 647175)) (node (lf 55528357404707) (lf 7969930299079227113608) (lf 1859795) (lf 117659019165736))) (node (node (node (lf 24740957888517) (lf 13422362691) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446959) (lf 972895731106496662) (lf 3457327)) (node (node (lf 117108525670533) (lf 2081016) (lf 117108525670533) (lf 117108525670533)) (lf 106115288604825) (lf 140202699612375) (lf 3375461)) (node (lf 8117288054694580748428) (lf 680003) (lf 15906726115) (lf 85772107743256)) (node (lf 56628003266595) (lf 7315497029) (lf 140203773386943) (lf 117659287601196)))) (node (node (node (node (lf 873787397950718084) (lf 12080513076) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929608) (lf 123709085556937) (lf 3178761)) (node (node (lf 3288473609) (lf 15034024008) (lf 3288473609) (lf 3288473609)) (lf 3959840787) (lf 136903762026697) (lf 3408193)) (node (lf 6715326495144419672198) (lf 1532061) (lf 15369789603) (lf 3391859)) (node (lf 35736342732825) (lf 125908377247941) (lf 62129856897071) (lf 94568469331996))) (node (node (node (lf 581639) (lf 16644489270) (lf 581639) (lf 581639)) (lf 11068262641749675245580) (lf 14698569875) (lf 3424531)) (node (node (lf 14161207443) (lf 2080975) (lf 14161207443) (lf 14161207443)) (lf 11437512780695877238806) (lf 14967070931) (lf 3162443)) (node (lf 7969822190145161576584) (lf 11732412989545260630046) (lf 1892455) (lf 11275395112)) (node (lf 7084274890716363292816) (lf 48933166964745) (lf 111225898279994892218925104) (lf 17046929436))) (node (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (lf 91277957943850287122169894) (lf 1761367) (lf 3211559)) (node (node (lf 46732801187861) (lf 1835120) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719529) (lf 15101305037) (lf 3490135)) (node (lf 51129237069837) (lf 70922862583841) (lf 57731273498665) (lf 14362001415)) (node (lf 55528357437477) (lf 972891882211803272) (lf 7986667575) (lf 11275206696))) (node (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446957) (lf 48934106603593) (lf 3473717)) (node (lf 1237015) (lf 7084382990303170461848) (lf 123710025212065) (lf 3506533)) (node (lf 4228112407) (lf 1728707) (lf 1941613) (lf 100065759117336)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 140203706269886) (lf 11543642156)))) (node (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 96768366002312) (lf 1728595) (lf 3178765)) (node (node (lf 14026940557) (lf 16644636744) (lf 14026940557) (lf 14026940557)) (lf 169328347856916) (lf 123709622395033) (lf 3522881)) (node (lf 13745439023113) (lf 1482925) (lf 59930162274341) (lf 3342711)) (node (lf 10625612834976808796176) (lf 8412670172895966150788) (lf 140203773452463) (lf 105563585773596))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 12544200349672429731908) (lf 3408153)) (node (node (lf 29138736029715) (lf 126458065109076) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091735) (lf 1810525) (lf 3342667)) (node (lf 32437539397651) (lf 140200686117047) (lf 108203214755541699262988326) (lf 12214255623)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877828) (lf 974899) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 116561118134336) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 103367511432038939215151126) (lf 3424553)) (node (node (lf 117108257235091) (lf 15301738596) (lf 117108257235091) (lf 117108257235091)) (lf 136901614297257) (lf 14832738461) (lf 3195229)) (node (lf 51129237020685) (lf 1441222253865205792) (lf 62129454227529) (lf 15301927012)) (node (lf 29140078338053) (lf 1794253) (lf 16711876792) (lf 100067101294636))) (node (node (node (lf 9961593105864873607174) (lf 1835203) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318524526761) (lf 123709622509781) (lf 3408183)) (node (lf 30238650343447) (lf 9150449853405299277976) (lf 1013431976714764448) (lf 3457383)) (node (lf 12819112095) (lf 55531042054213) (lf 62129722662957) (lf 13087473688)) (node (lf 127005338443943) (lf 663631) (lf 3227907) (lf 102266661453876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f2478c3910899 0x232479c1f30b2e 0x19ca47ac1ad0342 0x182c33a48f78e52) (w 0x23e626985ec8c17 0xf6c2ff871d0d75 0x2141a748fb8006 0x135c1f348fd8106)) (q (w 0x1ca436448ff8992 0xc92481c6971203 0xad2482c33f068a 0x184c34f490781ee) (w 0x2426146829e8d3f 0x19dc485c7110de9 0x17fa487c523121b 0x180600185ff8c02))) (q (q (w 0x1fc2fe87250c4d 0x4fc09e89118006 0x59c0b1806f1227 0x245e3908698922b) (w 0x1a5448cc72b0cf9 0x7b41ac82b31237 0x1bea48ec5d504e2 0xbac2ee46fb8e56)) (q (w 0x248621b85d0923f 0x177a491c2d50bb9 0x108444a49258936 0x249e23a84890882) (w 0x1b32494c28f053d 0x76c14e46cd8c22 0x240e48184409257 0x24b60d381b50119)))) (q (q (q (w 0xa72497c1e10539 0x181c317493183a6 0x18be356860780fe 0x15431287230c2d) (w 0x1c542e6461780fe 0x24ce0d8808c8e2b 0x24d606f8431089d 0x18fa49bc6cd0cf1)) (q (w 0x19ce33989398e52 0x10b4235493b824e 0x19ee309867a927b 0x103c2d9493f853e) (w 0x60405a81169283 0x2516289854c9287 0x1a124a3c13b0611 0x10b423746858c26))) (q (q (w 0x252e17689249293 0x14c24a6c4d3089d 0x4624a7c5cf0892 0x254616282c9030e) (w 0xf6c31387250d71 0x1cac31e495380fe 0x2556092867d8cfa 0x53a4abc4830bbd)) (q (w 0x246432d414f830a 0x2476194891c92b3 0x5a4adc2d50bbd 0x1bca41ec83d0e86) (w 0x229404646f38e42 0xbbc435495d8eaa 0x127c46c495f85ea 0xbd4174881892c3))))) (q (q (q (q (w 0x21de43b801692c7 0xa6c4b2c8f70d2d 0x1c84334496786b2 0x1ca433346758cea) (w 0x192639286488ccf 0x11b24b4c3ab0a9d 0x1084221496b89d6 0x1bc639486f092db)) (q (w 0xa04046470b8e16 0x19ae388866a8503 0x19da4b7c4a30bc5 0xcec16149718c1e) (w 0x25d60bf808c92e7 0x7f44b9425b84b6 0x1bd438886ca92e7 0x25de48685248deb))) (q (q (w 0xcfc2f949798542 0x25f614682a092f7 0x11ba4bfc3910a61 0xca41ac49818756) (w 0x26162c585ec9307 0x1dca2f1c4a10bc5 0x80411049878b16 0xfe41fb85ec9313)) (q (w 0x26361a682c69317 0x15dc4c7c4bf0bd9 0x264e4b282a49323 0x1ca4327499586be) (w 0x265e2c5852e8c9f 0xd7a4ccc5130a59 0x10843c3499b92ca 0x11d42468443133b)))) (q (q (q (w 0x268649b8442933f 0x219a4d1c1fd0119 0xd0c04649a58a9a 0x105c28249a78682) (w 0x26ae1a282c69353 0x185630a86870611 0x2324d6c4eb0be9 0x19424d7c3470692)) (q (w 0x1ae41ed46118c22 0x20640ed88e08ca3 0x26c6486829c8d73 0x172c22149b38a4a) (w 0x26d6068847d053e 0x26de1e18099077d 0x5324dcc42108bd 0xa3c14e41838306))) (q (q (w 0x17ec35b83da9377 0x1ade19f85f48bf7 0x14b24dec3410be5 0x10bc22649bf8a2a) (w 0x25fe289897e9383 0x139e273843308d5 0x144c4e1c5850a5d 0x271e1cc8530938b)) (q (w 0x14c24e4c42d0ba1 0x10bc22949cb8a26 0x18ac3838690939b 0xda2348c07f066e) (w 0x273e0d7828505de 0xa92368c72b0da1 0x124c22a49d181a2 0x13344e649d389a6)))))) (q (q (q (q (q (w 0x155c0f68212939b 0xcc01a82b693ab 0x17540f682b293af 0x25a6289896893b3) (w 0x24ca4edc1130591 0xa41cd4933834a 0x884297853107f2 0x144c29749dd938e)) (q (w 0x2786147893093bf 0x19024f1c48f0bb5 0xe5429849e5922e 0x145447f85ec93cf) (w 0x1916376864491ff 0x180e1ed86030d79 0x86a35ec1d50431 0x344221412f825e))) (q (q (w 0x44c16e82c693d3 0x27b617085e293d7 0x27be23e804f0255 0x177a4f8c49d0bb5) (w 0x44c16349f3891e 0x27de25085da93eb 0x25b24fcc4a111b5 0x12843c949fb86fe)) (q (w 0x14942e3844293fb 0x14242bf852293ff 0x280e25185da9403 0x14a2502c1e50425) (w 0x236a503c37f0abe 0x14242904a09893a 0x2836378865c9417 0x190a364c9390d91)))) (q (q (q (w 0x4ac321c6610e22 0x24e613d804f0432 0xf6a507c19706b9 0x245c32f46bb8d76) (w 0x284623a85da922f 0x177232fc7210cbd 0x8041624a1385ce 0x96612c8230942b)) (q (w 0x23ba50bc041043d 0x183c3304a19923e 0x286e24685da8c1f 0xa8a0a8c18502a1) (w 0x126c2ed4185921a 0x287e339812a943b 0x191a313c62700fd 0x176c47746138c26))) (q (q (w 0x190639086408c8f 0x288608185d70569 0x177a4a8c1f912a1 0x25c43304a238912) (w 0x11024b8c9d10cc3 0xdfc5054a258b96 0x289e0ed897c9417 0x28a607f80fb1221)) (q (w 0x2882515c5c30881 0xca414a83591236 0x143c28888fa9237 0x110c37a8520945b) (w 0x28be210847706fe 0xb24163826312e9 0x28c626684bc92eb 0xa7a519c28d056d))))) (q (q (q (q (w 0x28de0958a358ce6 0x155c4ea8a0d0a45 0xb541634a398a12 0x76c2b082189477) (w 0xa7c3398122947b 0xf6e35f83da8247 0x110235fc0c9146d 0x25ca51fc29f126e)) (q (w 0x1b44357497385ae 0x1742520c3bf08b6 0x1c7430d4a438a36 0x291607d81268c37) (w 0x1a92523c103024d 0x17e400146a58e3a 0x15cc11745f98e46 0x16fc2de8a3e9493))) (q (q (w 0x17602e82209497 0x29360ff859f0a99 0x140a527c42108c1 0xd340464a518836) (w 0xa141404a538696 0x295606b876e8503 0x1f4a52bc28d1261 0x23252cc1e103a6)) (q (w 0xf3219dc33d0676 0x11aa19ec3f707e6 0xb121fbc4b50966 0x43c4d144b383fa) (w 0x110225ac2c7058a 0x198410949a38842 0xdcc1cf4a5b8542 0x297614689d8873f)))) (q (q (q (w 0x18aa52fc1db0fe5 0xeac238462b8e0e 0x29860f282b28e0f 0x298e20584070a05) (w 0x194a532c59b0be5 0x194e03f86250e46 0x1e2a533c1db11bd 0x4e2534c77103b6)) (q (w 0x44c2384a6b80ca 0xec01e82cc94db 0x2896512829e94df 0x51c00185ff0c95) (w 0x192e0a3830a8bff 0x148a38ac72b0e29 0x29412d4a718b92 0x96e3958686814b))) (q (q (w 0x852343c3090ce2 0x17f40014a7383da 0x18ae315807e8bfb 0x29d6210810308bd) (w 0x23253bc4eb09fd 0xec4a14a798836 0x29261308a489287 0xeb21d7c375075d)) (q (w 0xdd41d843ad86ea 0x168e20685a28763 0x10e21cec3730739 0xf4103443986ee) (w 0x168620685a0840f 0x45a104c03d0411 0xec08d41178076 0x46601d81188237))))))) (q (q (q (q (q (q (w 0x19a203c4070839 0xdcc1cd40678072 0x42e019810a8737 0xe9220ac3ff0829) (w 0xdc1d343a5806e 0xea601b83a8874f 0x14a028c03100a1 0xc402a40538062)) (q (w 0xe261b5838880ab 0x13921c6c36b0719 0x10142cc441d8806 0xe2e1b5838a89cb) (w 0x7da0fac03503e9 0x10bc51841f7806a 0x23ce2ea88f28b33 0x23fa4b7c2f312dd))) (q (q (w 0x11e453a48ff86f2 0x185e01886169463 0x249a516c3711459 0x128c4cf4927893a) (w 0x277600589dc933f 0x28a249cc5651271 0xb7425a4a298066 0xe3028002896b)) (q (w 0x9a302c609004d 0x18a403f40278c1a 0x1836312807e8c13 0x26a03fc62d00fd) (w 0x18d4057409b8c62 0x18a631c80ae8c4b 0x2ba316c637015d 0x19540df40af8c66)))) (q (q (q (w 0x95e3378256837f 0x12c2318c6dd0961 0x1c5c2e644b18db6 0x173638c85cc8c67) (w 0x176231ac71f0bb1 0x1c9c2f445d98e36 0x2be39580ae8bd3 0x1ac2258c72b0961)) (q (w 0x1c4437f46378e22 0x1956388870e8c73 0x95a013c711004d 0x1bb435942578e22) (w 0x1ac637686d68cdf 0x18a204dc6ed0135 0x1ca434446298dda 0x181639486048d13))) (q (q (w 0x6fa312c7290c49 0x1ca431941bf8e52 0x18b6390862c8c67 0x1992336c6a10cd9) (w 0x1c8c30646658d42 0x188639286208c1b 0x17f2350c7250dbd 0x1c9432845fd8e4a)) (q (w 0x1aae38e86aa8ca3 0x18722ecc71d0bb1 0x1ba4361461d8dd2 0x1fe374807e8d67) (w 0xa311c6930c45 0xde400b40038d26 0xdce1b9801686f3 0x5a1eec3dd002d))))) (q (q (q (q (w 0xdd400b437786ee 0xf8e1f1801686eb 0x5a349c871002d 0x1f1400b46c38fce) (w 0x1b6e44780168daf 0x5a36ec883002d 0x21ec00b46df8f46 0x1bb640280168dd3)) (q (w 0x5a37fc857002d 0x222c00b470f9046 0x1c5e3bf80168e23 0x5a38cc87f002d) (w 0x4c1f34017910e 0x2e00583e68027 0xf9a00ac01507cd 0xdb41d243e78e92))) (q (q (w 0xe9e1b683a6874b 0xe921d4c36d0751 0x10041d343a58802 0xea620083a8874f) (w 0xeb21d7c409075d 0x10241d843ad8812 0xdd601f83748763 0x1a4a1f3c75107cd)) (q (w 0x1ce436144098e9a 0x1b0e39b86d68d27 0x1b7236bc76d0db5 0x1ccc36f46db8ebe) (w 0x1b7e3ac86e88dbb 0x1bb2374c75510ed 0x1d1c37f46ed8e7a 0x1c3e3a0870e8dff)))) (q (q (q (w 0x1c5a388c7690e21 0x1d7438c47178e5e 0x5e3b280168e33 0x247238dc5d71461) (w 0x4c374471d852a 0x1c8614682b28e3f 0x1eba391c28d0569 0x114a392c79503b6)) (q (w 0x18021fec3fd07f2 0xc3a393c2910526 0x14542e8430f868a 0xa7c47b867e8e53) (w 0x12f2395c28d0e46 0x15d2399c42f09d2 0x244239cc59b0a32 0x1d2643e88a90eb6))) (q (q (w 0xc1a3a6c59b0a95 0x7a411382b30b72 0x75c10c4751852a 0x22e424488ba8eab) (w 0x65c138891b0ecb 0x1dfe509885e8edb 0x8a415985bb037d 0xa5451481e7038e)) (q (w 0x22443f4883f0ea2 0x10c027804910de 0x96c32081250256 0x1a5434b86991232) (w 0x279409541bf86ba 0x20fc138804f06be 0x6fe0df83290fc2 0xf6a3d1c0cb032e)))))) (q (q (q (q (q (w 0x170c2f284410986 0x89c1828307095e 0x32c14a80031452 0xfe41cd47c581f6) (w 0x1f9e298852f07f3 0x176c3fc48058a26 0x215e27588ee9047 0x176c46788d909fe)) (q (w 0x75c500486f88f2 0x100431783a890e3 0x216417388068753 0x204417388628c5f) (w 0x79c0e3821490ef 0x21ac18c881890f7 0x4c388487f8bb6 0x12243d64883802a))) (q (q (w 0x1a5448c8a210f56 0x1e7414a832906b6 0x221e13884750f46 0x19040928103118d) (w 0x32c0cb835f0d32 0x127424687ad04e2 0x2362443c475110e 0x246c467888b890e)) (q (w 0x21443da81970f46 0x223e23a8271110e 0x24764308a13101d 0x177243bc8770bb9) (w 0x21da317c04f0c5e 0x17d248ec91d0912 0x1c6c500c32709c6 0x24643688a319442)))) (q (q (q (w 0x13c093886d0c7a 0x29d6081829510b2 0x288438d8a011035 0x18f448c86d10632) (w 0x18bc0818295024e 0x32c23a891d14ea 0x20ec50987fe8c5f 0x1e64509879e923b)) (q (w 0x18bc24e88769403 0x1e3a317c91d1402 0x134035809b0826 0x11c0ea86048137) (w 0x104e06a806f0702 0x180430481990135 0x42408381e70826 0x1e1c2eb82b50566))) (q (q (w 0x1df43c087890912 0x1a7434b87830e5a 0x1a5448c825b0ea2 0xca414a827106b6) (w 0x26c24e87888137 0x104e24e882e8137 0x1904095804f104a 0x9c40cb835f0d32)) (q (w 0x207a302c0cb08ea 0x12743f8469d9426 0x1e5c23a87a310ef 0x1f3c24487d08f47) (w 0x283c34a89191442 0x28063b882950652 0x203238fc0150e3d 0x4c36e4a75863e))))) (q (q (q (q (w 0xc7c3cc46dd802a 0x54009883c94f7 0x29f618f87fe907b 0x206253fc31f0ee9) (w 0x2a0e2ed8a81863e 0xc7c403848d101d 0x24643208a2113de 0x65c50786950d32)) (q (w 0x29ec19482950196 0x29d653f8a7514fa 0x27bc467888b113d 0x1a6448c86411442) (w 0x32c0cb8a0f0d2a 0x21443da82950652 0x2a0c53a88c30f22 0x29d644785da9117))) (q (q (w 0x177a53dc27106b5 0x173c2354a7d85ee 0x4c00a869294ff 0x221c3b687a88d27) (w 0x1e8c2ed476d8bb6 0x176a3b6c76d0fda 0x1dcc3c2876f0136 0x29d43bc409b8eda)) (q (w 0x26e04d87e1108a 0xc843b6c2f70bb9 0x26e04d83510556 0x26e04d83231116) (w 0xa7a3d1c57f140d 0xa643b6488781a2 0x24c2445c2ab06a2 0x29ec34b8a7591ee)))) (q (q (q (w 0x222c04d4a838ee6 0x11c2445ca810137 0xeac07b88d910ae 0x32c43781bf024a) (w 0xc8444787b5032e 0x28844ec88cf11ce 0x1a5434c89190c82 0x206444587f914f6)) (q (w 0xca414a87911186 0x23aa0dfc09b10a2 0x23dc34b835b04f6 0xca40df80d11252) (w 0x26c461879110a2 0xe0402689108137 0x864084810703ce 0x159439587210886))) (q (q (w 0x1e1c3c085d70842 0x176c23a8489093a 0x1e0c396877d04ea 0x35c3c4878f03a6) (w 0x24643a8831d0ede 0x19e4366867104b6 0x1e1449886770c1e 0x1dd418d8773052a)) (q (w 0x1a8c1c5899e837f 0x158430685db0f02 0x1ac038806f0aca 0x1e3c13a823d0b62) (w 0x15dc2c8876f01ae 0x1e4c2f685f3063a 0x6fc19383350666 0x19dc366866b0caa)))))))) (q (q (q (q (q (q (q (w 0x1cb414a89310cf2 0x1dd40e987850f06 0x1dec509831b0ee6 0x4c00586fe837f) (w 0x18bc43f472d802a 0x217c40083210c5f 0x4c00586ec90af 0xc7431746ed802a)) (q (w 0x18be42b8a13101a 0xa6442bc2ab0ed9 0x1a4e005869290df 0xa6c18e80c90f51) (w 0x122453b487f91ee 0x1fec3f787f11117 0x222c3d5488f9442 0x176a4cfc7ad0f6e))) (q (q (w 0x4fc4f78749124e 0x5560aa8157027a 0x122443c88a70f89 0x3fc3a485db08ea) (w 0x16e439589d701f6 0x1ac03781550612 0x8f411c8229133e 0x1914068857704ea)) (q (w 0x19dc33586790d9a 0x96c3a881d31442 0xa5444386711232 0x1ac037815482af) (w 0x225a0aac577047a 0x10c0138381091a 0x9a3e2c749118e 0x182402786010702)))) (q (q (q (w 0x21e44538757112a 0x9e3e28489093a 0x8a40aa8273046a 0xc24183813d027e) (w 0x122445341558cd6 0x9c03787491452 0x8f2013c0ff01f6 0x9c11ac27300d6)) (q (w 0x1c8422181e706d6 0x5542dc85c30e56 0x55c3d985db08ea 0x288444781d30ea2) (w 0x96c32286cd0cd6 0x19c433c86771232 0xc6c14a80d1110e 0x9e2f68577063a))) (q (q (w 0x1c8c2dc89130611 0x1ac03782291452 0x19c412d823d0472 0x32414d86770cd6) (w 0x9d44604155852a 0x96c3a8815502af 0x21fc14d867f0ce2 0x1fb43d481d30192)) (q (w 0x9c3a988751146 0x17b418d831d0aee 0x1fc2013c29510de 0x1c6c3e2c7ef135a) (w 0x21be3fd85f509c6 0x17d4271871b133d 0x3ec057487f8f6e 0x1d5c488488f884a))))) (q (q (q (q (w 0x176c2448879114e 0x11040ae81249227 0x249e23c84210206 0x1bc44787491226) (w 0xc0c114887f00d6 0xa5413a823d0472 0x15dc1998335064e 0xc743d9487f8da2)) (q (w 0x176c24488cc911f 0x49c107823c9227 0x11e40818927056e 0x244c46b420f8bae) (w 0x74c43f888f041e 0x215c18d831d10de 0x1b4432286cd0cd6 0x19c433c86771232))) (q (q (w 0xa6414a80d1110e 0x215e2f68577064e 0x1804514842b015d 0xc0c114822b07b6) (w 0x8f411c807100de 0xccc3038609052a 0x19ac11a8157066a 0x32414d86710cee)) (q (w 0x1fb418e81d30f52 0x21d4451885f0636 0x17b42bb88570ea6 0x26c0df862f004e) (w 0x159410c4027852a 0x2c4414157809e 0xa6e2bb85ec837f 0x246412d875102aa)))) (q (q (q (w 0x1ed40e989e10ce2 0x9d418c831d1032 0x1e4445887671112 0x21ac475831b0ff2) (w 0x15a41f783da82ab 0x6543038269046e 0x27a422081250982 0x10840818927041e)) (q (w 0x19ac4d688cf08f2 0x236448c86450d9a 0xda433886790cee 0x1ed406881d313c2) (w 0xc6418e881905fa 0xccc477831b0ff2 0x22c40aa8327066a 0x222446187910ece))) (q (q (w 0xaac14a802710d6 0x222c42440278136 0x2884423885302ab 0x34415086711232) (w 0xc6c3f081d3051a 0xc0e005883c846f 0x138c38d8155108d 0x8dc19388530bea)) (q (w 0x74c15086710da2 0x24743f0828d01a2 0x214442287790636 0x9e04d80271076) (w 0x26e2b1837f13fd 0x55630486ab074d 0x8f211bc70b140d 0x14021f7c76f02be)))))) (q (q (q (q (q (w 0x248c3ba442b881e 0x12243c445698eee 0x16c2355c5db0c5f 0x17cc389870b8b22) (w 0x2a0c4f083270cf6 0x17b42bb858b0ee6 0x1d463c6855b0f26 0x17b42f985770e15)) (q (w 0x1a5c1ad83270f26 0x26ec33b88f70caa 0x215e1bf8524907b 0x1dec437c2db0bb9) (w 0x74c4c3852e90ff 0x1594502854e9107 0x183c24e8781075a 0x220c4dd86770f12))) (q (q (w 0x9ec39785db0a26 0x21fc147827b0ea2 0x9ec41e472f8f1e 0x29a43c7856110fe) (w 0x15a4355872f0f16 0x14922b4c7790eee 0x9942d1472f86f6 0x8223a8c54b0a9e)) (q (w 0x2dc2e8483d84c6 0x220e368863c90ff 0x5400580130e1d 0x18142ed470f9052) (w 0xc7c19087df0f36 0x65c3d646058ffa 0x223e24485da9053 0x462489c9231022)))) (q (q (q (w 0xb240c3891d8162 0x15b42d04927858a 0x267e0eb8522930f 0x16c2376c80b0dd9) (w 0x15840eb8807046e 0x16242828813093a 0x13a43ee86ed07ea 0xc8c2c8856d0aee)) (q (w 0x1e642f985ed0bea 0xc9c0cb881b1022 0x8de13d835b06be 0x202e2c485850dd9) (w 0x1f7406583230f31 0x204c1bf81d70886 0x16442f884e91016 0x206c2f685770b62))) (q (q (w 0x201c02785650432 0x195440885db093a 0x1a6434d89010cbe 0x11e421082370d2e) (w 0x18144898923101e 0x1ff211bc56904f6 0x8dc49186058d3a 0x1a7443788008d3b)) (q (w 0x8de01382370c0a 0x148a302c9231069 0x205a34ec5090aae 0x8de01382370c0a) (w 0x1f84302c1d31329 0x28164cd89289227 0x244e50289851225 0x1fc444b81d302ad))))) (q (q (q (q (w 0x29ee50d85db0912 0x27a401083f100e5 0x8f4541c6211503 0x1fa4313842103a6) (w 0x1d2e3a588951122 0x1fbc3f280fd0c01 0x74c0e481d90c12 0x16dc10c803507fe)) (q (w 0x13c2b28217024e 0x22523f2c0d10e96 0x1f963f2847d08f2 0x2a02542c9f1118d) (w 0x74c11e862108f2 0x1d6c45487f10c4e 0x2a1421085db093a 0x162c53d87e58fca))) (q (q (w 0xd6c19585ed0aee 0x183c33586550d2e 0x19dc47b86450d9a 0x9ec06889290cf2) (w 0x2a16330821894f7 0xc8c3f081d313a2 0x127441f804f0aca 0x29ec424879d0bb6)) (q (w 0x244c0c9819b032e 0x265253dc27b01a2 0x2a1e502884b03b6 0x1edc2b0870b0be5) (w 0x13c51e470b8f5e 0x122424688d3112e 0x1c2c19187e50bb6 0xc9c19585ed0aee)))) (q (q (q (w 0x19ac32a869706b6 0x23dc32286cd0c1e 0x34449486790cee 0x242c503470b84f6) (w 0x27442bf883f0cee 0xc8c2ed87e1093a 0x2124425879d03b6 0x64c0cd81970e16)) (q (w 0x9ec0688a7b150e 0xcc01881268e17 0x11d42108a808fcb 0x8f42ed8621119a) (w 0x1fdc31389ad03a6 0x22b43b188d711da 0xcac2f685770b16 0x19ac34b835b064e))) (q (q (w 0x19e433b88f70d9a 0x27a253dc0d11252 0x213a544c6790d9a 0x64c0cd819714f6) (w 0x1fda489c0d11226 0x244e4898271130a 0x86253dc3230f65 0x225c0e9804f0ac6)) (q (w 0x237a545c7f111a6 0x74c52f4a8d8ac6 0x13c546821894bf 0x297c2ed84750e96) (w 0x1d2e2bb8a8b111e 0x189c11e84211505 0x1d6c45487f1118e 0x11d43a5849d091a))))))) (q (q (q (q (q (q (w 0x15dc53d8a5f0bb6 0x1a5c1ad832b0bda 0x23dc366860f0cd6 0x34449486790cee) (w 0x158c30782188e97 0x274441f8677009e 0x21240ed85db093a 0x66c0cb874b1096)) (q (w 0x244c0688a870326 0x1b7600586dc8e97 0x235a53dc19714f5 0x27bc2ed889d093a) (w 0x34449486790c8a 0x1fa253dca7b109e 0x242c23a809b10ee 0x19e433b85db0d9a))) (q (q (w 0x1f8452f87f31252 0x244c3a5827114f6 0x2182385c70b01a2 0x1d2e21088630912) (w 0x216443bc49d10c5 0x1b34485809b1227 0x221c23a86790cee 0x219414781db0bb6)) (q (w 0x3444c2831b1076 0x1cb642e872c8137 0x217642c886f1049 0x29ee3f1886f0fbd) (w 0x21de42e88770bb5 0x109409f80f90c51 0x1aec1ed86010c0e 0xa3c11482270456)))) (q (q (q (w 0x129440e80f981a2 0x1c3c11a807100de 0x208439f88270f36 0x55c43b831d10de) (w 0x183c335823d0472 0x16144e886790cee 0x9d40e985770b12 0xb3243bc5ed14f6)) (q (w 0x7944d24a8381ee 0x296c2c885070a12 0x15842bf85b10a46 0x269613a81d310ca) (w 0x103c1bd841307ad 0x28f42db85290082 0x21bc41885610afe 0x2692209c27503a6))) (q (q (w 0x2174209883b051e 0x183c485865502ae 0x9d443b89d10cee 0x26c0688a7b03a6) (w 0x20d204dc5690e16 0x187a209c86910de 0x8e4039822b0bf6 0x1bc07c45fb847a)) (q (w 0x8d411e823900e2 0x274433b866b0cf2 0x172c4f440f983a6 0x1bdc33d86cd0542) (w 0x104a42ec5250df2 0x15a411b870b0136 0x65c502409b804e 0x8de19187a90192))))) (q (q (q (q (w 0x104e32e88f713c1 0x224c2b4c49d1175 0x1fb40e9841302ae 0x20342ed827b046e) (w 0x1c2e005871e846f 0x21143c282371181 0x8dc437885e846f 0x9c04d882b1246)) (q (w 0x8f403480aa8137 0x16c42da8211081e 0xd2c5298591050e 0x10447785f50be2) (w 0x12dc46784790256 0x22cc28985d10866 0x1a5c33387f90ed2 0x1a64320869b0caa))) (q (q (w 0x846435827b06be 0x16442f884e911b1 0x239c2ad85b111de 0x16242c281bf0422) (w 0x32c2f685771166 0x65c1af869b0caa 0x1942108c86b04f6 0x7dc48a86570982)) (q (w 0x1c4114822b0a12 0x8e4291821304aa 0x75c2d88235047a 0x195410888e10ac2) (w 0x193c33386f10cbe 0xd7c34b86990d36 0x1ed413d81970196 0xc842bb886b0ff2)))) (q (q (q (w 0x22242f68319063e 0x230c41b88b10ece 0x84647588510f22 0x16c452d825503ed) (w 0x8de15086770caa 0x9562bc850b0a45 0x8dc20a86b30cb1 0x8d41c285090a1a)) (q (w 0x15fc29485230b6e 0x242c33581d30ac2 0x8de14f86770caa 0x161407c84a5037d) (w 0x1d9c44485770b12 0x23842f688b31162 0x9d43078157046e 0x1fe43da867703a6))) (q (q (w 0x34418d831d053e 0x206414787911186 0x16de14d823c846f 0x233c23c84211502) (w 0x189c0e989ad0c42 0xc9c19587f911de 0x23643da835b0646 0x65c366866b0d2e)) (q (w 0x19dc47b81930336 0x9ec4948a050cf2 0x22c43b3823710d6 0x1e44461881901a2) (w 0x188619187b4846f 0x2144108823711d5 0x28ea013c0270136 0x1f4204dc0f7064e)))))) (q (q (q (q (q (w 0x8de2ed8211893a 0x16442da83bb0b61 0x9dc1ad83270be6 0x17b42bb858b0f72) (w 0x110c1bf87d30fb6 0x1f1c24487cf0842 0x1f1c23e87d10bb6 0x195433c86cd046e)) (q (w 0x24a447b86970cee 0x8de068886f0f82 0x2c00a80130d85 0x1dc411b87d686b7) (w 0x248c3dd42378f9a 0x1f4211bc7bf046e 0x1b4451887cf1116 0x1f6c14f86711232))) (q (q (w 0x1f0450987bb01a2 0x8dc3de82950ee2 0xd6a1ddc7bf0f9a 0xd443b6435b8f96) (w 0x1f3c53b87d08b63 0x283c34a89191442 0x16c419087951402 0xa541dd83290fb6)) (q (w 0x1dc43ec82370f7a 0x67a013c0270f7e 0xfb41c5419f8ca6 0x17f421284410886) (w 0x8de30686270d46 0x11021ddc0d11251 0x492253c423094e 0x110a0bcc19302f2)))) (q (q (q (w 0x12c22d8c36f06d6 0x108c0a184c1094e 0x180c37184c48963 0x11041f684428b6b) (w 0xddc1bc85d087db 0xc7c19087968caf 0xc64190879e8d67 0x189c2ca86ba8d87)) (q (w 0x16d22cac5fd0c02 0x66c095471f87da 0x72c291476d8092 0x27440e987e08f2f) (w 0x9ec3f147cb8636 0xc9c2f9487784ea 0x26962438a76922b 0x540058013002d))) (q (q (w 0x22be2c48017915e 0x862500c58d002d 0x22943854a0584e6 0x109406084428e17) (w 0x15e428f83db0006 0xcd415a451f8afa 0x8640dc8216914b 0x179c1f683da941f)) (q (w 0x8621edc5c30bca 0x140253bc04303ba 0x66c3044a8189d6 0x71c0f38212950f) (w 0x1af602186bc838f 0x14c2545c4330ba1 0x254a546c9e906f6 0x1e5a547c7e50b62))))) (q (q (q (q (w 0x275c39f47978a1a 0x1d8c442895293af 0x2a4e14a89d89523 0x192e2e584250c95) (w 0x143635d850d0c01 0x229614a80ff1149 0x182254ac4250885 0x58a19ac3350666)) (q (w 0x268a54bc13d031e 0xb5415449a388f2 0x25b623c896c9533 0x260608a84351301) (w 0x244ef83f90a61 0x153c2a5859f040e 0x1ac434143f98a26 0x32c0cb89ee8d07))) (q (q (w 0x152c132820693df 0x164429d4a9b8a9e 0x2a7e2ce85f2953b 0x1ac44ec85cb08b5) (w 0x14fc38187010d0a 0x116a380c5d503da 0x17242e389d90d06 0x1c062ea855d0e02)) (q (w 0x75c13a857f1471 0x40407e89109543 0x109c21488fa9547 0x2a9616982c8884f) (w 0x2a9e26384e909fd 0x13fc28284ed14f1 0x2aa6016839c94f3 0x1504340c6390d01)))) (q (q (q (w 0x2172555c1ed13b2 0xa3452d485d83b6 0x2abe20a85b2955b 0x171c558c9a10541) (w 0x21760ed885d0b92 0x1a5c47b89011369 0x14ec2d383be936b 0x1b1c36586fb0c6e)) (q (w 0x174c1d18a2f12da 0x169e1bf850908fa 0x8ba559c187022d 0x1a0c38d422f8382) (w 0x7c55846839442 0x78c1504ab1803a 0xa8401289e8956b 0x4ac31f88f71202))) (q (q (w 0x8ba55bc0cd1562 0x9942f9422f84be 0x120c49e4ab984c6 0x2af62c285ec9577) (w 0x85a55fc5130a9d 0x16241814917922e 0x1742181c8430b0a 0x2a742f84ac18a26)) (q (w 0x2b0e13d8156953b 0x13c10c86430251 0x1a641ac46438ac6 0x2b1e17685e2958b) (w 0x1182380c3a30e01 0xb444a84ac99106 0x2b2e28b85d092a3 0x2b3622f88830249))))))))) (q (q (q (q (q (q (q (q (w 0x20fa567c4930bbd 0x27dc3bc4ad193e2 0x2a2654489d095a7 0x210e42188ff0a5d) (w 0x1ffc3f081e11511 0x2072544c3210646 0x4943df810305be 0x25b4367861313de)) (q (w 0x2a243ce80cb032e 0x2a2623b837f0842 0x2b4e447884715a6 0x2b4256ac6c90249) (w 0x2b4642585dd15a6 0x1de414682e11039 0x2176068885c95a7 0x2b4441d4ad79422))) (q (q (w 0x124c2ed48439086 0x210c56cc84515a3 0x1be433281569087 0x24c44e88ad295b7) (w 0x12843bc4ad383a6 0x138c207811f09fa 0x118422d83bf0786 0x1bbc37b86d10cde)) (q (w 0x14241bf8a2f0a42 0x11dc1d185d30842 0x2b7e330815695bb 0x2b8629086f5087d) (w 0x11dc56e837f097e 0x1caa56ec5090842 0x99c2d04ae381a2 0x214c27485f50be2)))) (q (q (q (w 0x2b72572c5850606 0x14dc5724add8aaa 0x223c4238add1096 0x127441f88430aee) (w 0x2b8c3ff4add8bb6 0x13a42fa891f064e 0x153c13285a307f2 0x161418185130a96)) (q (w 0x12741d6843b1086 0x40c2eb82ab0e86 0x21342ed84a10ef2 0xc0e447884715ba) (w 0x20ec1818a891095 0x1de42ee888f108e 0x176c24e883f0942 0x168e1bf8ad68607))) (q (q (w 0x9dc56981d315bd 0x20ec2c5884f0fc2 0x20fc25087791086 0xb7c3df85db093a) (w 0x207449187ff0bba 0x158c2d147438606 0x1efc3ff87431096 0xc0c40e82df1246)) (q (w 0x128424e8779107e 0xc0e56c85db0bba 0x83a2d1c27502ad 0x223c42389a31322) (w 0x19c448c828d01a2 0x19ac33c86cd0c8a 0xb6c40e87cb0cee 0x2b4442282f30ef2))))) (q (q (q (q (w 0x1f840e9831d0f3a 0x1ffc17887bf0636 0x83e2ee830305ce 0xc0e22d89010da5) (w 0x176a3a1c34b0b41 0xa3449547bf892e 0xe00186a68f97 0x138c2f8438b8716)) (q (w 0x1a760ed869c8d4f 0x14ea3f0c4cd089d 0x210e22d883f8b8e 0x116a425c42d0899) (w 0x162c4ef492b8842 0x2b4e058811a9513 0x187c0394ad78272 0x2c408b40738c1a))) (q (q (w 0x11be237846b0312 0x2122391c9550e45 0x145c3f3420f841e 0x1f9e10182cc8a2f) (w 0x4da4aac0ed0551 0xf1256cc0f7031a 0x2b0a56ec5590746 0x2684152497192e2)) (q (w 0x15840ed821295cb 0x21761bf885c95cf 0xa72574c2df0bb9 0x287c1524a7194e2) (w 0x2bae0648197143f 0x290254ec4e31539 0xe8c5274a4186fe 0x17d2576c5d50206)))) (q (q (q (w 0x11c421a8117030e 0x14fa577c4eb08d6 0x1a1431c82b70b92 0x2bc62ea86d90daa) (w 0x171c15b86810a7d 0xe8c57884610b96 0x2bc62ea810308f6 0x2442579c20d024d)) (q (w 0x1072488c1e903ce 0x24ec44346e58dca 0x11e4081828d01a2 0x2bd617885dc9277) (w 0x14a257bc10f1319 0x7443004af983b6 0x17f4061829e95f7 0x7460e881e30e4e))) (q (q (w 0x5840b384ab0291 0x5862bb88f88293 0x5f409a4afd8a46 0xb744c4417d8272) (w 0x214610788509313 0xe224dec59f1379 0xb2a2fcc5f90d46 0x142c28642cb821e)) (q (w 0x1a8e2e385208a1b 0x2bcc15b4aff8886 0x103420585f095e7 0x2c1f386568817) (w 0x2c079440d8026 0x542064b018026 0x11ac2458116881b 0xdd436f84eb08e6)))))) (q (q (q (q (q (w 0xf9c009801506ee 0x16142c481be86eb 0x1e9c36e4b039166 0x240437889fe8dbb) (w 0x35c06487848f4f 0x874051822093ff 0x11f42b1885c8147 0xa6014839e90bb)) (q (w 0x2532582c4e90be9 0x8b4304494d88fe 0x114095422d8d76 0x60408c4b07819a) (w 0x2c2623c88c68303 0x14f2585c7891176 0x148a586c5090aa6 0xdca587c5090aa6))) (q (q (w 0x2c46227844d01c6 0x2c4e42f82770fd9 0x2c5643082770fdd 0x60258bcb0f11a5) (w 0x8041644181816a 0x10c405884529633 0x2c6e02c82228863 0xb1258ec5710ba1)) (q (w 0xa2258fc1fd0696 0xb22590c21d0146 0x12f2164c03b007a 0x61458744cb8996) (w 0x1a9a0c2c57f03c2 0x2c8e23186a78b22 0x1742592c6b10ded 0xc842704b278872)))) (q (q (q (w 0xf841f2856d0bda 0x17d42f882670b42 0x2ca61a285f289c3 0x45621a811508e5) (w 0x2cae28d81fb0a99 0x2c3a142c2851635 0x88258dc1e10afe 0xeb2033c0a300ce)) (q (w 0x15b44ef43ad807e 0x152e289854b0ea2 0x1c423a8c37f0885 0x80455f40ef81de) (w 0x1bec41f8460965b 0x10b446744618da2 0x1bac20e483f9186 0x2bc62ae8af0965f))) (q (q (w 0x20c02f811b026d 0x2bc60f68af08107 0x46a598c3290e55 0x3a4154417d82fa) (w 0x2cd6330829c9667 0x2cde2ad827b0425 0xec21d7c03f075d 0x22cc0df43b1807e)) (q (w 0x1a4e3f58692837f 0x22ba3a6c5190e99 0x161c50047eb8b0a 0xdc1d447f78fee) (w 0x1cce26387328753 0x2bb2457c5551415 0x1744ee48b388ee 0x25d6164897480bb))))) (q (q (q (q (w 0x169a4eec8ad1521 0xdbc21345a78ab2 0x25460088950884f 0x17e228bc0090a2d) (w 0x174c23045f986d6 0x12c62f384b088c3 0x2ac2500ca6314f1 0x17545554a0b81b2)) (q (w 0x29e60198aa294c7 0x192a488c0351221 0x10142ca464b8b86 0x8de2d882368b2b) (w 0x21614380850515 0x2542143c42d1299 0x108c325428b801e 0x253626685ec8c97))) (q (q (w 0x1d524a8c5cf0a59 0xc9c2fa47558ac6 0x2a8e0cb83589523 0x2b12506ca0d140d) (w 0x19f415a4aab8cbe 0x676329819c8cfb 0x194e275848b09fd 0x1802558c2d9058d)) (q (w 0x42a562c1d90392 0x1852085c62b0c76 0x8a430046158276 0x77e0ef87268c77) (w 0x1c9a576c0d10881 0x162c19240d381a6 0x123c25183ac8e4f 0x237c2b1889c9673)))) (q (q (q (w 0x15842b288989677 0x154c3ea4b3b9676 0x239259ec7d30fae 0x237a59fc5570ac2) (w 0x2cf459f88dd0ab6 0x16342c38014967b 0x2d061468a20967f 0x2d0e3e8827b11ad)) (q (w 0x205a5a2c54d0761 0x2972533c7d714ce 0xaca4acc9d512b2 0x4925a3c5c90b76) (w 0xdfc41246738ce6 0x2d2e42e88249693 0x85a5a6c49d07ad 0x1bc457f4b4f8cca))) (q (q (w 0x16fc1584b519202 0xae648c82b18572 0x1e2a5a9c9651211 0x4925aac8bd01a2) (w 0x12241d64b5782ee 0xa3414e4b59893a 0x2c6c0f089b096b7 0x1a725afc28d16bb)) (q (w 0x26ea5b0c1db1362 0x2d8e0ed869d121a 0x2d9613881d30471 0x27ca5b3c6750471) (w 0x65c48d4b6985e6 0x2db60ed821496d7 0xac25b7c0f708e5 0x186c3044b7183da))))))) (q (q (q (q (q (q (w 0x74c1524b7380a6 0x45e21a811696eb 0x81a205c40b116d 0x186c02941c18382) (w 0x34e06982a4840f 0x2b8a21ac3a308b5 0xb7c2f048b78206 0x2dde1bf89e88bc3)) (q (w 0x137426684db0db9 0x230c26e87b48dbb 0x23242c587ee96f3 0x227c4b488e096f7) (w 0x8624b4c8e7119e 0x230259ac5bf166a 0x9ec46f8b7d90ba 0xa843308ac296ff))) (q (q (w 0x105c1e64b818b7e 0x65c35f4b83871e 0x24fe064893e8d7f 0x15fc4cfc561133d) (w 0x2c0c1ca8998970b 0x80c27389810e22 0x227c4b483ab090e 0x25a647088cf11ce)) (q (w 0x2e125c3c5610a45 0x2df444e4b858b76 0x21744644b7d91be 0x23c25c4c8951172) (w 0x266c44344818902 0x174033499b84ee 0x1b345bb405d8a26 0x113c4c58aa880cf)))) (q (q (q (w 0xb42274aa9889a 0x24dc5bb4b8b889a 0x6fc5c18710971b 0x139c2a785190a36) (w 0x80424389810756 0x11f45c688869303 0x243e487829c9707 0x28dc0278a091141)) (q (w 0x176c2df80c908ea 0x282619187b7032e 0x23445c6c88f11b5 0x21b450487da971f) (w 0x23d620588f49413 0x24b2046c40b0119 0x102c499492d8816 0x23fe20588fe9267))) (q (q (w 0x12d24bac40b12e9 0x102c4d344b58816 0x26be20589ae934f 0x292529c40b14a5) (w 0x102c19d40a58816 0x5620580148677 0x2a009c40b0025 0x102c206400b8816)) (q (w 0xdd62058374881b 0x2cfa580c40b1601 0x102c1404b3f8816 0x135421684808503) (w 0x120618d8a088817 0x282641c85d7171d 0x23b2240c48105be 0x3444f888a11702))))) (q (q (q (q (w 0x8542b288ec9703 0xb6c0938839055e 0x2284436804f08fa 0x231406889f11702) (w 0x19dc322860f15a2 0x16fc0e989310cf2 0x85646d84810ff6 0x20e42eb888f11a1)) (q (w 0x8543ed42af85be 0x174210ac8db055e 0x144c29882af8892 0x114c29585d08893) (w 0x161429a44818bda 0x120422586dd0a57 0x1ee2240c5db129e 0x235229aca5914be))) (q (q (w 0x124c46385d30892 0x2b0a36ec5db0906 0x1f4444b88d303b6 0x1b742ed8493092e) (w 0x1c9236ec6770c1e 0x32424085350646 0x1b7414f829d0176 0x175c41744818b7e)) (q (w 0x120c24986dd918e 0x29662e9882c929f 0x120416f894f0bb5 0x1fbc2e987f48903) (w 0x176c24988d694bf 0x175c46644818902 0x175c4654b81906a 0x175452c4b8f9066)))) (q (q (q (w 0x2e460278a3694b3 0x237646485d311b9 0x2e4e46a85d3118d 0x2e563ea85d30f9d) (w 0x2e5e47285d31199 0x2e6641885d71191 0x2e6e41285d71129 0x2e7644d847b1195)) (q (w 0x2e7e44d85d31129 0x2e8642c82db1735 0x1f3c16d85d70f79 0xb6c4174ba38f82) (w 0x2bf44324ba590c6 0x16ec15582db174a 0x219416d8b9895fb 0x2e9e2698aa8974b))) (q (q (w 0x20925d4c31b0fe1 0x216444d82db0baa 0x21842e988669757 0x2ebe52c8b8e975b) (w 0x1cb25d6cbad05b6 0x11245d64bb189b6 0x242c57e44498906 0x76c2df829d0cee)) (q (w 0x2e8c2248ba50ac6 0x176c24184971742 0x11262ed894f0902 0x21844a7c4830bb5) (w 0xb7c178881f0bae 0x148a224c4810892 0x242c25f84818536 0x11e40ed8677147e)))))) (q (q (q (q (q (w 0x224c44c80d1110e 0x2bf62de85bb0b7e 0x28dc0cb83230f5d 0x16fc0ed853516aa) (w 0x2dfc59a4b55823a 0x2bf4027847b16aa 0x1e94090816695fb 0x17b425f832315da)) (q (w 0xe142bb87e900ea 0x10c2928523170a 0x1844366890b0092 0x76c33c8677166a) (w 0x224c44c80d1110e 0x2dfe2de85bb0b7e 0x76c5aa847d1179 0x9ec5bf804f166a))) (q (q (w 0x2d54311863496ab 0x11c2311cb7d15fa 0x263c51f4635857e 0x2e74068858b131f) (w 0x2bf62de85bf117e 0x34423e8b7b131d 0x297c57e85d31172 0x263e28e85bd0b7e)) (q (w 0x1ea235fc5bf0d7d 0x1fc252fc7ed0646 0x12fc0c6888b130a 0x297c0688a3f146e) (w 0x8542de85bf0d7e 0x12024c2c04f0892 0x23762dd88dd03b6 0x9e4136814313b9)))) (q (q (q (w 0x259c0b18a970ace 0x1ecc42885a1032e 0x17c419383450696 0x235c27589ad09b2) (w 0x15dc1c285ed097e 0x237c5338b610a4a 0xa642dd8b9711ca 0x242c33c861101a2)) (q (w 0x9b62df88870cee 0x9e623882bf1359 0x22fa4eec47d16ed 0x1032533c82b0baa) (w 0x2bf62f685850b12 0x23025aac4490ad1 0x74c1388b350aca 0x224c02786bf14be))) (q (q (w 0x217c23a844916aa 0x2d5616d85db0892 0x221c33c86cd1519 0x16f42df8b55151b) (w 0x2d5628985db08ea 0x2c145b0c2bd0a9d 0x16241ad87d116b2 0xdec29685130b0a)) (q (w 0x221c33c86cd13d2 0x16fc2898b550f9a 0x11d422482150b7a 0x174c3b24b558bb6) (w 0x12745c94765917e 0x74c4b84b59891a 0x2e4c44b898516ef 0x2e7c5bb898e930b))))) (q (q (q (q (w 0x1d945ac89850912 0x218a3b2c4750892 0x1d963b28bad111e 0x261645f85d31171) (w 0x2d5416d87650bb5 0x74c1388b348ecb 0x2e5c44788d6931f 0x1f423b2cb550eca)) (q (w 0x1d945ca8b59911e 0x15a4311476596aa 0x217c15585db0ac2 0x1d9422488bd05b6) (w 0x15a622485371182 0x76c240c5610901 0x188a5aac5bb11a6 0x2d54311c49d1676))) (q (q (w 0x1d9415585db0892 0x221c33b890b11ae 0x176c23a8a3f097e 0x16f42df856901a2) (w 0x176c22486230a6e 0x188e29b87650556 0x188c432885d1225 0x1d9416d85db0ad2)) (q (w 0x277410887c68ad3 0x1f4c44386790d9a 0x16f42df85690f9a 0x8463b285db0892) (w 0x13c35f898f14bd 0x26142ab8a1b1126 0x11d422488bd117e 0x23744478b548ad3)))) (q (q (q (w 0x11d451f84bf167a 0x19dc48585bd01a2 0x1d941088569110e 0x9b2311c5bf0bb6) (w 0x217444b426d967a 0x188c13648dd91a6 0x1d942ed82150ad2 0x21745d5426d8422)) (q (w 0x217c5d688651436 0x1d9416d844904da 0x19c3e3426d8422 0x1f4c4438a1b0cf2) (w 0x84413687cd172a 0x11242de85bf0eca 0x22ea033c5db08ea 0x175c45c8211911e))) (q (q (w 0x19c136c4491056 0x188e1b085f48ad3 0x1236246849d0db9 0x16fc2898a8d0ad1) (w 0x1b762ed84750b7a 0x12fc31184ef15f9 0x299c5d680d1147e 0x8542de85bf0dba)) (q (w 0xd442ed84750892 0x47414c806705ee 0x2e6c42e8ba4842b 0x112444788dc8893) (w 0xbdc1a885db091a 0x85408e829900ce 0x2d645d142158ad2 0x19c17b8351042a)))))))) (q (q (q (q (q (q (q (w 0x9b2033c11d0532 0x176a10ac06705be 0x272c5cc426d891a 0x2e6c52c89dd171e) (w 0x272c46944498b7a 0x225c2ea89dd11aa 0xdec224888f105e 0x16f42ed847513d2)) (q (w 0x85444386790d9a 0x19c16f826d0b7e 0x8560bb812880cf 0x1ea2136c58706b5) (w 0x2772224c8bb09b2 0x19c2ee448d926e 0x22e42eb882a80cf 0x188e47a8a008ad3))) (q (q (w 0x23c236ec06711dd 0x23623b2c42f099a 0x5420448dd80ce 0xe4e1c984549227) (w 0xc34498868710a1 0x16643fc83270276 0x2c0c2c58b0509d2 0x1a1e2dc85bf11f2)) (q (w 0x17ec4c2c31710a1 0xd64010815d0f6a 0x1fe419381d3047a 0x162c13d84a5160a) (w 0xfb447585771606 0x12fc2f6876d13d2 0x222445885bd1496 0x19e4366864501a2)))) (q (q (q (w 0x182c34c86770cd6 0x19c34388c3110e 0x25a4577415d8b7e 0x227c46785370756) (w 0x1ed426c85ec92d3 0x9ec2d08aa30b0a 0xc9c133896911d6 0x233c27589ad0be2)) (q (w 0x57423a847908fa 0x230c443860b0d32 0x4742df851d0d0e 0x1b74033886b0fb2) (w 0x1584475415d91ba 0x15dc33b890b0a46 0x16ec2df88f9053a 0x12fc2dd8480931f))) (q (q (w 0x16f433c86cd15da 0x34415086771216 0x16fc470898f1186 0x237414c815d0d72) (w 0x19c47580670fb2 0x28f409083588903 0x1a6433b860f04f6 0x4862df82a10c16)) (q (w 0x28f626b84c9037d 0x26b4193812111d5 0x3442408479119e 0x238435c898f1186) (w 0x237436e829902ba 0x486033886b0fb2 0x13fc058816d01e5 0x134c143846d1716))))) (q (q (q (q (w 0x3ce275842d08fe 0x5765c2831b0ff1 0x17b20b6c59b12f5 0x120626d82878b12) (w 0xf9c009801506e5 0x1c621cbc399072e 0x25ee009800b002a 0x1fe4428827501f1)) (q (w 0x17b42bb858b0622 0x292c47584bf0982 0x19c3b388891162 0xcfc41b4a5981a2) (w 0x299e47389ad0baa 0x11e423e8969119e 0xc743da8a5908ea 0x47447786871186))) (q (q (w 0x1b7a4b4c51d00ce 0x29660058013002a 0x1be2143c4d7050d 0xc740ae87b5127e) (w 0x57603388eb0b7e 0x238249fc3ab15dd 0x4844b4806702ba 0x12444d4412191ba)) (q (w 0x10cc25e415d89a2 0x13ac5408419037e 0x19c09087d892d3 0x2a061a282cc8243) (w 0x1fc2546c4db12f5 0xb5c1624aa38646 0x2d56100833f15fb 0x2d6646785d7106e)))) (q (q (q (w 0x11425bbc12100ce 0x174c473445188de 0x18c1eb446f919e 0x148c2af889f0922) (w 0x78414e86771216 0x262c2c688e10ff2 0x6fc581808d07ea 0x23ac276859b0b3e)) (q (w 0x16fc2fa85f3160a 0x23e42bb87690b76 0x2dfe2c381be96fb 0x6b4274898b120a) (w 0x106c50084fd07ae 0x134c47c849100c6 0x28063b48a530696 0x2e3e2cd85190aa1))) (q (q (w 0xff448280e101dd 0x146c27481bf0b1a 0x23e42a885f10b9e 0xfd428040e1971e) (w 0x3be19188f50b1e 0x241435f8243142d 0x3842f780ef0f6a 0xeb423d8abf171e)) (q (w 0x2df41a58a01113e 0x80414c84d311f2 0x233c3b488dd0242 0x2a0c22e40e180ce) (w 0x227c03183d10742 0xa1c20c88e106fe 0x166c2cf81bf011a 0x17cc58284e309da)))))) (q (q (q (q (q (w 0x237409082010bea 0xdec33886d10ed2 0x221c33c86cd13d2 0x38446184790b7e) (w 0x19c46786dd10d6 0x14642a640ef8b7a 0x18ec3fc42438b36 0x40407e858d045a)) (q (w 0x238422e81bf070e 0x17c428984e309d2 0x222445885bd0a9a 0x90e12184790ece) (w 0x17bc28080a5043d 0x106c1e883a10486 0x21441bd820100c6 0x1da4529808f068a))) (q (q (w 0x2afc470421f8bda 0x16f444f83ad13ba 0xc24255821f00ce 0xc9c1a28851060e) (w 0x1b341f689e901de 0x19e425f825b0da2 0x11e44438a4b0ce2 0x233c07088c301a2)) (q (w 0x8042de85b90b7e 0x21ac46e86dd0242 0x4f426240e180ce 0xc241f684ab045a) (w 0x292c12d86cd060e 0x23c23e86710cf2 0x1b84068888710a2 0xc9c1a28a53113e)))) (q (q (q (w 0x26b44c085d91186 0x1da4070845701e6 0x16fc45888890ece 0x47414c85bd0b72) (w 0xaac29b812100ce 0x153a070c8dd0dba 0x3be24383ab14fe 0x233a10fc59b037d)) (q (w 0x237441b85d701e6 0x3844778299023a 0x13ac2f8422d80ce 0x10cc5b7424391ba) (w 0xa1c54881bf0562 0x90c2cd854909d6 0x237403385d7119e 0x16fc44386711232))) (q (q (w 0x121c49f424383ca 0x16f44ee889f0563 0x175c46788ef023a 0x1721fec067106e) (w 0xff4470824301de 0x233c33c84eb0d9a 0x20dc46185d7110e 0xbec46e81210b7e)) (q (w 0x3844778299023a 0x14b202ec22d00ce 0x17b425f844506f6 0x1b342d085850a2a) (w 0xd2c06888870cf2 0x3cc2f889ad1186 0x47414c85bd0b7e 0x2374477846f09d6))))) (q (q (q (q (w 0x17447385d5106e 0x159c4a940e180ce 0x2a5c0a1838501df 0x1ed422281bf0492) (w 0x12fc26b84c906b2 0x140c27e818d11ea 0x277444f84870836 0x1b3434c8309060e)) (q (w 0x19e4305825b0c22 0x221c428808f0ce2 0xd141a58a5301a2 0x3cc4d688c3064e) (w 0xa642de85b90b7e 0x23bc23784eb023a 0x1d9c44488b111ba 0x175441b886b0ed2))) (q (q (w 0x384470805d11ce 0x3cc5bb405d80ce 0x19c477811d0532 0x25a2070c05d11ba) (w 0x132433888510c2a 0x221c1938339134e 0xa1c4e289ad037e 0x38446185b90b7e)) (q (w 0x144c526892d16b2 0x237402e812111de 0x2382116c0670ed2 0xac444f822d1706) (w 0x3844618b5916aa 0x48408e85bd0b7e 0x17446e806711de 0x384533846e81c3)))) (q (q (q (w 0x17446e806711de 0x19e27785f480bb 0x177402e82e10f11 0x174170879281c3) (w 0x4844fe85de8243 0x215a090c0e100ba 0x23ba116c5bb0ac6 0x2ba447741218242)) (q (w 0x48450488ee8487 0x186030808c8243 0xb1c102810f0119 0x8161648a53058a) (w 0x9262dd85bf1365 0x1e32158c1db06fe 0xe5a17dc7870ba6 0xb844f943fd8e52))) (q (q (w 0x14b617085de88bb 0xa1c2e880130871 0x153c24982bd160a 0x17742ed83ad0e9a) (w 0x1e122a4c9f10a26 0x158c116852302c2 0x19dc48589f10f02 0x1742dd85bf053a)) (q (w 0x1dc42a4878b14d2 0x48407089ed00ba 0x5844f682fa82c3 0xd620b0c0e100ba) (w 0x223c0b0422d92ca 0x1dc01740e181c2 0x5860fc822080ef 0xb261648a530969))))))) (q (q (q (q (q (q (w 0x153a070cae901c1 0x1a1c46c42fb8406 0x87c2f945498fb2 0x1ce40df45bb960a) (w 0x159444f45bd9606 0x103c20d85910b66 0x17b428085f10aee 0x8942de84c909d2)) (q (w 0x19dc12d8655060e 0xc9c2dc85bf0ce2 0x18822dcc2870b76 0x278449487f901ae) (w 0x294c42889330b72 0x9ec2dd83450696 0x1e443b4828711d6 0x230c46c846f00ba))) (q (q (w 0x16ea2a4c7d90a92 0x1da420b841b14a6 0x10444f849f07ae 0x92459a837b06fe) (w 0x263c461827b0ac2 0x2364475805d0f22 0x152435c88e108de 0x6fa124c2990fb2)) (q (w 0x924090454989a2 0x194a124c0e110d6 0x10cc49981bf09ae 0x17c4236834b0b36) (w 0x2364275848b135a 0x1743c881130ed2 0x16ee07082490242 0x294c1d7893314a1)))) (q (q (q (w 0x122c4d684710696 0x44c3b488d909d6 0x9242dd805d0f22 0xb22124c0e10242) (w 0xb7405182c985ba 0x1743c8846f0402 0x4dc0d888d88147 0x44c16e82c900be)) (q (w 0x16ee02e87910146 0x36e07280db0e21 0x2362072c1a90262 0x1743c880a30916) (w 0x48407082490b76 0x1e1c31785de8147 0xa643bb82f70bae 0x175c3e740e180ba))) (q (q (w 0x2cec15841a98f7a 0x2e6c2b483f91732 0x176c2518b390936 0x278c0708baf0352) (w 0x38609080a301c2 0xd3a0d4c00b06e9 0x5436d42498222 0x1e1a158c00b0026)) (q (w 0x17721bac7770bae 0x1741ba83f985ea 0x1744f186aa8ad3 0x38605180e10ad2) (w 0x17c22b4c0130e2d 0x28f432945bb89de 0x17c42cd859f1266 0x176646c84eb0ed2))))) (q (q (q (q (w 0x239c02e87910242 0x20dc2eb88cf0baa 0xdd2051c0e10146 0x177443782f30d56) (w 0xbcc2ee40e180ba 0xdd620783c685e7 0x232070c0e10145 0xb120d1c1af0346)) (q (w 0x2ac20d7c7110406 0x812101c33f0226 0x6bc075813900ae 0x81619f8ab1021a) (w 0x15c09c802d0a61 0x43408781af011a 0xcfc28989bd1562 0x3843c882d90ed2))) (q (q (w 0x15e051812100ba 0x12041cc89cd0b79 0xa8c2dc88d88733 0x74c1cc88c301ae) (w 0x6bc04682810fb2 0xb1c086812d021e 0x96442887b500ae 0xc4418e87f904d2)) (q (w 0x5b418d836911d6 0x1da42df833f05b2 0x4844de805d0f22 0x233a02bc0e10146) (w 0x5b641b85d70bb2 0x38402e87910242 0x1604038823c84b3 0x15e02b82588733)))) (q (q (q (w 0x1f64151890d1709 0x43c461828101ae 0xda42df8ab1040a 0xc743da88eb067e) (w 0xb6418d87f903c2 0x26f40d1805711c2 0x1da402e87910242 0x2362102c0e10146)) (q (w 0x227a12cc8c3092a 0x19dc48587a312c2 0x81412c80d70546 0xc743fc87b503c2) (w 0x23842df831b11d6 0x4844de81a300ae 0x28c3b4805d0f22 0x1e44090816d01c2))) (q (q (w 0x20da02bc0e100ba 0x239c2ea88ef0406 0x3843c8805708de 0x1fea02bc05d0146) (w 0x15a202ec7b70646 0x142051c00b002a 0x206a028c3c3136e 0x3c432b40e180ae)) (q (w 0x146c17d412181c6 0x80e138860482db 0x8160ed837f15c9 0x96606e80e90e21) (w 0x1d5a069c0d30539 0xa760198037149e 0x18220aac40102a9 0x18217dc1910332)))))) (q (q (q (q (w 0x240451240398072 0x20f4552406191ee 0x9fc0fe821a878f 0x15a6494883a84ff) (w 0x2ec225dc4bb0871 0x14542ba4581899a 0x17142e0890e8b73 0x16fe07587108b7b)) (q (w 0xa922e2c26f12a5 0xe1c02945d983c2 0xe1c29246058c36 0xad408389108c2b) (w 0x24402461b8566 0x1022310c5131536 0x18be2c380130016 0x2a3231dc0d71211))) (q (q (w 0x77430a4653899a 0xd765a9835c8c2b 0x1882343c425147d 0xc8c3ee46ab875a) (w 0xbb42ef46b98642 0x1b6e2ae82128d7f 0x2ad236ec0c51529 0x31434346e181b2)) (q (w 0xe1c4d086e08d0f 0x6e40fa46e181b2 0x7d628a89c28373 0x189c30481d101a5) (w 0x746174895481a7 0xaa2394c42f0fc1 0x13448840dd81ba 0x20160f68b368e73)))) (q (q (q (w 0x1df241dc97716b5 0xdbc1b5887513d2 0xa4e149868686df 0x1a1e2fe861900a9) (w 0x12402781c9046d 0x72600e80d103b6 0x274211bc5150a5d 0x13120efc88703be)) (q (w 0x51a3bec3ed0956 0xd620a3c423084a 0x109613881d31326 0x4aa41ec475160d) (w 0x133c39640438086 0x149c44048dd89be 0x1ca293c37106d6 0x1c7c515401b8036))) (q (w 0x10e06780428e3f 0x2142067c0330215 0x66c313410b852a 0x243e1bf88d29103) (w 0xef622083bd0889 0x10d621084770869 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11990680904179520684036),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,128657491853424),(13,1582216129874555527191914881294342),(19,66498742336053757865033856),(20,1026937276964839561),(28,905319193217540233),(33,84628054382809525573066757),(40,54503702640835042062978554688285376516),(41,9740205143287027277828),(42,9740205152083120300036),(43,974901),(46,17046011932),(48,15384998937023700443156),(51,140202431144126),(57,1582216129874555527191914881269764),(59,7231830823409233756293),(63,14942214005766452543494),(65,4381530368342878032642343640907921),(66,105564995944616),(70,95668115996806),(77,1121496924676415511),(81,1053962173263577112),(82,105015240040582),(87,124824616366432827151122451),(103,212949262803023434589264822288),(105,51177326554227825285614408649511403526),(109,1116981778567078037),(110,101167217713299),(112,17047126135),(114,614073876050703118438101033096),(119,4766589109642071602924424840478726),(121,9408852905719825334424),(124,9866139701226494640779349021149481066978768789510),(133,12482699315),(138,999917328065290387),(139,7933050311282644942999),(140,963857191877664914),(141,963870386419851410),(144,959366237305086086),(145,16020111928430140967780360),(151,55617081717386495095152791),(163,10404346509172259651611),(164,5760902543149836466032835997876236),(167,1004422574141300882),(168,1004422576154566802),(170,30830265051100522454581254),(171,89464679944432381115793433),(174,1013427027905683616),(176,828762948092846216),(182,127006882062499),(188,84628312650750550461325332),(190,4381530368342877960579801465110664),(192,117658147291287),(193,860289793879400594),(194,34155954888285161131450388),(206,193132549993065123368197554182),(207,193137990638882247014594248710),(209,869290396399902854),(212,631420150498008126055739801686),(215,74961924067654159196897412),(220,10847144907794660253733),(223,136355147104460),(224,819750801170038951),(227,89464347821974261319671843),(228,3791246477267991718799575518083596439070515206),(232,117110136447129),(239,983017481616946023962465476614),(250,1925349),(251,10847144912193109418018),(257,38688024543113237846294548),(258,250090487439994165207266304020),(259,14647039066893768007684),(260,1035923583082487970),(263,16711630906),(264,136903627800660),(266,84628054283725385901481992),(271,9408956501706602660044),(278,1391648023146528800),(279,128654404575399),(282,90673421170501635002310673),(283,15839617253),(289,17047150761),(292,532372252379549026161985265815),(298,13134590746069945851940),(299,128452426897000134244384806),(300,1116992224263086229),(301,3383611),(310,8744738587818891477032),(316,631417430304224527546972577975),(319,6789226074075802443912),(320,869292046204256390),(322,869295894494847109),(323,15369773261),(325,7896030721796641939608),(329,414379549934395411),(333,1802349),(334,12618536781614682906631),(343,124259378307269),(344,1053967671761666148),(348,1860020734655774742),(356,1148518521636069520),(357,7010591510957521100953),(377,16711688345),(381,119686534126683053747314694),(385,103065279977135281921474630),(391,1148520721598988442),(410,119686534117683002794442758),(413,869299743725060230),(414,995414278663643334),(429,1053962173263708200),(430,38688024583651132856074260),(439,12544740816812287483957),(441,887298196832829572),(442,99139628415845147576139784),(443,950348591616016516),(444,1022406185653944452),(452,11953868503918762827780),(453,2028429149014349121198275170451460),(454,11953940565911115702276),(457,8117540287063193190533),(459,1053968221517553861),(460,90673605782061409068417053),(461,954875284611965060),(462,1026932878649892996),(463,1026937276964839556),(466,179226167279687),(467,179227241021511),(468,3763523139640452431888),(470,14362935495),(471,15436677319),(472,15436792007),(477,1387155418434150425),(478,102762089251004095609864201),(483,569510151031485099876788936854),(493,8276064954694311554513083642109972),(494,923326993851793540),(497,986377388634980484),(499,128657491853447),(502,12544182333624451440660),(503,49849214274198931265674694322282496021),(507,995415928669397190),(508,16711491737),(510,1031444175731179717),(515,114912656949392),(516,900808995714924616),(517,8449622213886928822429),(518,15705260236),(521,1337601528479195177),(522,1513254010118275088),(526,192420910940190),(530,19647332203718386087362580),(531,262469585527588075253608267780),(533,1013431976714305617),(536,990909029164441747),(538,103367511472574634396393545),(540,981902380739747986),(548,121510262636572),(552,534855084593347405261384892568),(558,136903627563161),(560,1022571721747150195846537592854),(567,136354878636151),(576,15369674957),(582,93393246190384046278090777),(595,12544213862120780636180),(600,1022641234502095135462077472788),(601,855785096552505513),(602,7010586999660439797894),(605,963886882651070610),(613,8302034752697191866522),(624,9408875428666368753845),(626,1648378493627318318),(627,1013430327178879174),(646,2048768509300306193827614299308036),(651,125908310098083),(655,254428528097405331854512304655125540310407590812106756),(659,1603406818917769252),(661,15772459204),(662,136903694672025),(666,1026915284315185189),(676,9150639026582633267413),(677,139653480751302),(692,11364059142792415715348),(704,1053963823135326272),(714,153826074712310752356334116195437035700228),(716,122060489269402),(720,131407344877742),(721,89464679944430731848351769),(723,279805582444985181619504750612),(728,1531272257522393108),(730,32039965719552235623956508),(731,11069037262535051739148),(732,1071986469458714794),(733,140203706245335),(734,4538385488073688784932),(735,9150544416351278243986),(738,153825243944818341567565991137444632854534),(742,15790962431127678763058),(748,1387164214124453908),(752,136903694672041),(753,136904298659993),(756,1801507478027583546),(764,207996898847158477818741964804),(765,27404360062709763976092039114932252269254893764612),(766,14499438098204019703812),(767,1825580282690812405835944039596036),(768,14647012050793696116740),(769,14794766178158820032578),(770,982954919705807997295122317321),(771,15089787958356128956422),(772,14610172612439680614406),(773,3449141),(774,14351918195407746891782),(775,3481897),(776,3514653),(777,3547417),(778,107598235323386772274356229),(779,193140408490553001469529890820),(781,3456776133506369915429661558438447164485140484),(782,3318025),(784,69823915646403679268290728),(785,631417430230437543553942134918),(786,126033542186047456325828627),(787,14462598659850004201478),(788,129660319644891343849947155),(789,14794640053176776130566),(790,127242468005662085500534803),(791,71636898511427202723364936),(792,130568489947322884614144026),(793,15385134061506068627506),(794,67103352950434546077606071),(795,3481929),(796,3481959),(797,1387155418165714973),(800,3449113),(801,2048741269480400219812491260272662),(802,3514649),(803,2080984),(804,3219739),(805,777511577077821967731574161436),(807,3416349),(808,14499618272979467206722),(809,128657894645973),(810,3481969),(811,89070240841860),(815,3449129),(816,2531625),(818,3547433),(819,3416365),(821,3481901),(822,3547437),(823,3514697),(825,11400484171913575448596),(826,2531629),(829,3547445),(830,10367601628269349584918),(832,2941239),(833,28412966877252667945926681),(834,3547447),(835,1460496911638618596537382763282436),(836,3416379),(840,193137688850243785514731831302),(841,1053962173263740972),(846,13134568225872584024105),(847,3547457),(848,3219805),(849,13134568226422340083780),(850,3252549),(851,17113669727),(853,69823915655417475727016104),(856,3514711),(857,12147064860),(859,140202632290487),(860,10536517676),(861,14610298737421724516418),(862,89464347790447414392070149),(863,136903694655641),(865,12147228700),(868,2793753),(870,3514709),(872,3383639),(875,139648849559684),(877,89464311009550906924777508),(878,12544182333623511719955),(879,963859390498111574),(880,30528623955077411402825733),(882,215510655123486),(884,954852191243370580),(886,1053962173263806516),(888,3416421),(889,3449189),(890,2924885),(893,3383655),(895,864780198695960640),(896,255044061096568090691623116841),(899,8523395679932774949014),(901,1053962173800874068),(903,1053962173263822902),(904,136350314676356),(906,15237560108916392214578),(907,729666712316706840),(908,123156175143044),(909,12617996332616766644249),(910,31132238197548901095252000),(911,462804458043069777185388142881074351144980),(912,11437512784544503603238),(913,2393542229418190921537392270819348),(914,8412471988114417819676),(915,8744788120818595299484),(916,120411020501140),(917,4353710854812477866004),(918,1053962173263904832),(919,13134969046789176180772),(921,1148541614736187546),(924,12961453738228705761251635348446978052),(929,9408915966561109926071),(932,67701543152012896275398660),(933,9187455935385317302336),(934,140203505017030),(936,102762421305909871135760404),(938,89464237222574612355031048),(946,1031444725688344777),(950,84628054292737532555853841),(958,7059120369408267681968726227509268),(959,1121512867595190336),(971,13134568226422339739683),(977,107598567364772951415431204),(979,1032473428561955796014757871636),(991,16711852233),(994,1148522370127544364),(997,1387164214258737193),(1008,986407079945846932),(1010,1261056275853246471),(1011,1040435979809480854),(1013,130307497607280),(1019,130306758541356),(1026,89464680079549716725309476),(1029,1067479020399394868),(1041,14496923692),(1044,1008892082800304153),(1053,31435797993673398440861732),(1054,84632813588743944178704389),(1055,136353602519124),(1057,59489889687646532752506192862141669446),(1061,990910679707459780),(1064,1523770),(1067,107598235323386772274618404),(1070,3726625148993387438105),(1079,16711688375),(1080,107598567378293647781240873),(1083,864785694038827049),(1085,89464347821972611783745544),(1087,15167840403),(1088,970568567251504534098876243974),(1089,2810137),(1091,1387155418031472665),(1093,9408960997608910413984),(1095,16711950551),(1106,11437512782895235981337),(1111,13134568225872584286281),(1113,103366957998189880329822233),(1115,35666521794940442994188313),(1134,1053963821725753408),(1144,8449599696438547857609),(1145,108203030288100962167349295),(1146,1013405584475791494),(1147,3416373),(1148,15839535317),(1149,2150158270771006118228631549427716),(1150,864796144299327633),(1151,129757741867233),(1152,3416405),(1153,11843224074871466770452),(1154,9408699765738094035100),(1155,11437661434119002185778),(1156,169328482099220),(1157,3481957),(1158,2924853),(1159,1026943866047635525),(1161,70730204146716229030150216),(1162,17114710079),(1163,11843278096073809510408),(1164,3383607),(1165,26296534919090384597680153),(1166,963857191877664917),(1167,16711590057),(1168,15168397459),(1169,16711606453),(1170,136903493353625),(1171,7896035226495579521173),(1172,169328750534676),(1173,103367511432038939215175750),(1175,1387164214124494893),(1176,1387137825644060713),(1178,990910679572750483),(1179,2793781),(1180,2292130184724847454198364400459796),(1181,3210116305033915211784),(1182,999917878962200774),(1184,111228886652535932946546736),(1185,100065961246871),(1186,130857387729062),(1187,11585253403306211369010),(1188,972895731307823254),(1189,136903493329049),(1190,15839486165),(1191,16711868629),(1192,129757741736132),(1193,2150158270771006118235229424582662),(1195,136903627808952),(1196,255046175757377598275650396196),(1197,136903694672053),(1198,954858789118541908),(1199,101716168220736),(1201,101716168220724),(1203,160950945412883540674370338836),(1205,9408852906269715611798),(1206,12544177830023884120084),(1207,136902688120985),(1208,279800141245680150874348093465),(1209,869295345141883030),(1210,828762947555868816),(1212,257522057164172478927826354196),(1213,128657894621388),(1214,1387138925356941332),(1215,127008962683081),(1217,11806208973589176516640),(1218,1286202),(1219,131407546204334),(1220,1040432130579177608),(1221,1679557),(1222,1148519072331456662),(1224,893021),(1226,38688024543114886778191892),(1227,15369781421),(1228,129757876101316),(1229,2596428229408364292466098632392729),(1230,963853888845930520),(1231,107598567396306946577768489),(1233,12544200349122673451028),(1234,9408852908468738793632),(1236,8302025743848334500000),(1237,1148520721666203798),(1238,140202833797310),(1239,1148522920890466438),(1240,196266382737444),(1242,11843192541426596880409),(1244,103367511432038939215175702),(1245,169328750534692),(1247,129758144536772),(1248,990912329042010308),(1250,15772475621),(1251,125909249728645),(1252,15168364757),(1253,15504023748),(1254,120410819035284),(1255,869299193029795985),(1256,1387155418031357977),(1257,1121520016569172116),(1258,89464311135655545251635236),(1259,1396215947962236935),(1260,11437445230550093021225),(1261,968375087236694169),(1262,102762421292397422382063641),(1263,15839584485),(1264,1387141124380270633),(1265,16711868569),(1266,2629913),(1267,125909249630341),(1268,102761941677051505598177305),(1269,968378385771602073),(1270,136904298651801),(1271,84627943648315082530856985),(1272,16711950537),(1273,136903627571353),(1274,968378385838825625),(1275,16711950489),(1276,139654688612505),(1277,102762421305910970848714772),(1279,954846687443263509),(1281,16711753881),(1282,89464347776934416151093256),(1283,107598567396306945705582628),(1285,26599504347338682325344261),(1286,89766911556991165378666532),(1287,10920940892388331905032),(1288,2039897),(1289,16711688373),(1290,1040435979876753577),(1291,96768366002185),(1292,17047134377),(1293,16711868617),(1294,16711852185),(1295,26598323548540835505274888),(1296,11437373172956055093273),(1297,136904298913976),(1299,11363649243207575085076),(1300,1582191373794443236556237485244420),(1302,255045572327589054522597621764),(1303,267426484283635823224025587732),(1304,846844688030451579284428832793),(1305,11437512780696078565398),(1306,154484940881940),(1307,26598323611591230288461832),(1308,32644797613767974040444964),(1309,1121500773102297238),(1310,136355147161821),(1311,27808540860944495759736852),(1312,160630559199384287956843076351652633583686),(1313,15503868067),(1314,84628054247692739853574152),(1315,84628054391824420939399176),(1316,131403183644834),(1319,103367511405016791560798230),(1321,1148522920622030982),(1322,5756068744873541566485),(1323,1387138925357015081),(1324,1053962173935091798),(1325,257507548283359593711190442004),(1326,11437445230550093045801),(1327,116553870049308),(1328,11437733491713040113714),(1329,272378244514438206082985115689),(1330,140203505017022),(1333,65289410679062857581273236),(1334,8191327264457341984921),(1335,12752183431),(1336,107605761626497342771732516),(1337,89464348038150891455676424),(1338,1878030185027444777),(1339,89464348029139843910148101),(1340,1764762774112797123438590556241924),(1341,1121490869510651948),(1342,75263602129241704745992344),(1344,1148520721598955670),(1346,11400556238304780255240),(1347,980472087565787576298069237766),(1348,15504023725),(1349,15168397527),(1351,31060032041904160473561125012703293039438213578768),(1352,17114579007),(1353,11437445230550361497641),(1355,85837127659277656353087508),(1356,136901480063124),(1357,8523413684433464918178),(1358,886442141503232741825787453510),(1359,140203504681135),(1360,4169428086949006385193),(1361,15033671724),(1362,824258248752439446),(1363,9408852907919050186912),(1364,8412706208291128754376),(1365,1337604827618082848),(1366,257508152856949865468035104788),(1367,61151302975540655438338051547618213904),(1369,860287594587676818),(1371,217903139613398485610763853829),(1372,17114194087),(1373,1121518367436087494),(1374,15772459228),(1375,127008962560166),(1376,15504023762),(1377,89464679944441726964629529),(1378,119988322805682997972582406),(1379,136904298635417),(1380,84931392655893696445202454),(1381,15369650339),(1382,2393557092557860895820887300947988),(1383,136904298897592),(1384,16711950549),(1385,963870386419851413),(1386,12581075792630986752020),(1387,4381530368342877992108847482986632),(1388,7969822186295729070103),(1389,107900798693555476030062617),(1390,812122821726039217393512292360),(1391,93393688858179925933588505),(1392,2190757759251544686370865824809028),(1393,35666447904377508301316118),(1395,89464680070535919931039782),(1396,16711606441),(1397,26598766346961997491544072),(1398,102762089264516544363667481),(1399,77077323008161509486805144),(1400,3800421132487614603289),(1401,421996660355358394052522362193109764456468),(1402,16711688361),(1403,1148519072331456665),(1404,107598382910851808959569961),(1405,982954919004746136508650536964),(1406,869299193969451174),(1407,7221379650771543236786418746949652),(1408,70730204146705234585125013),(1409,136355348521178),(1410,140202833830078),(1411,84628054328772927114387461),(1412,1008923970248548377),(1413,1008923978503487577),(1414,108203214796077944535818278),(1415,13134590746619634556964),(1416,544758907139085341769740632196),(1417,7822284272946888998961),(1418,7896071249241727221809),(1419,107602810669868054290948132),(1420,1040432681274646678),(1421,13134590743870720876589),(1422,16040943826),(1423,1148519072331587753),(1424,7084378482304959717542),(1425,846828060246132089979331461142),(1426,2924887),(1427,1017933376916193426),(1428,140203705983159),(1429,130857387237539),(1430,1040457421293019305),(1431,224306748145694),(1432,35665710021103761037115412),(1433,101167217713285),(1436,136903761911961),(1437,125357748199465),(1438,126459139391593),(1439,130306759041187),(1440,11437373172956055117849),(1441,123156577132593),(1442,1071980970491044006),(1443,1396170314471628838),(1444,7379517340147044098102),(1445,495231025565569714135125794841),(1446,9187491972986214842504),(1447,15975348768584749072392),(1448,1032474637598514423531754258452),(1451,84628054283725385901482004),(1453,169328482099236),(1454,4169428086948872208429),(1455,4169428086949006450733),(1456,8523413684434069037239),(1457,3984960646212179370025),(1458,90673421260580225223573545),(1459,11400574252703558221860),(1460,136903627645081),(1461,26296534919090384597655577),(1462,89464348029142592689324040),(1464,11437445230550092947478),(1465,1582206226354241226135316910358532),(1466,1387137825308483604),(1468,136354273591324),(1469,1067470766142570540),(1471,1117023014347178157),(1472,117659958960240),(1474,13134617770966043172905),(1475,107598567396306946577735716),(1476,564565343267803042475728511001),(1477,990910679573217413),(1478,17047691479),(1479,1148547113099509926),(1480,217899511766014969701401305108),(1482,1035945573314650152),(1491,8412728726289265606856),(1492,15033966636),(1495,126458199982199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455115,get4 s2455115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24462618385087d 0x10fa351c6a30889 0x262c1cf492d82be 0x24fe02782169267) (w 0x14824aaca0d1585 0x19721b5c36b06e2 0x11f41bf8ac30f4e 0x64c54347a78ac2)) (q (w 0x259644786aa92c3 0x18be3f48b3f0c5d 0x244e009800b1225 0x274410783150a69) (w 0x11dc4fd45358776 0x25de146888692d3 0x1782440c1931101 0x27c440345e1893a))) (q (q (w 0x32c56a89fa9303 0x1eaa4c7c47d032e 0x24dc4fd4993862e 0x265a49bc4771212) (w 0x1c7a47fc58b11fe 0x32c09245c38b86 0x6641af471f832e 0x8403a419984fa)) (q (w 0xd7e25f844480eb 0x7024cbc5c70889 0x134c32941c184be 0x194e02b872084bf) (w 0x552174c2e91665 0x174c21a4037806e 0x10d602b8ae282ab 0x28e2390c0571661)))) (q (q (q (w 0x175c45b49a183b6 0x16602c8076916f 0x1c8a03bc0570e55 0xdc4286472380ae) (w 0x6e048801a86e3 0x722286c5d70c35 0xc400d41c98062 0x1ed419088188037)) (q (w 0xe142be86a28c37 0x2e605c84ba8d47 0x110c57f84230a3d 0x72c0ee89010de2) (w 0xdfc4f787a70c7e 0x72e065856108fa 0x1c7a0eec1d712a9 0xb4458c44bb8cfa))) (q (q (w 0x19f61688a148a3f 0x2b60ba80ad019d 0xd620bac2010599 0x11c39c415982b2) (w 0x262c13688f88e57 0x1c42136c72913a6 0x3ac1c9416d82da 0x37e06f85be8727)) (q (w 0x231a2a4c4c70a91 0x2e2c58845bf88f6 0x65c064835c8e53 0x1ce6064807686bb) (w 0x1e9e2ac855b0f8d 0x1e9c3ea85651135 0x143e287853a9137 0x250e23989430979))))) (q (q (q (q (w 0x25561388aab0ea9 0x1eac3cd8af10f61 0x26ce0ed89ba934f 0x26de0ed8563150a) (w 0xeea225c44b137d 0x29e2246c421091a 0x13c4aa49bd8096 0x34e13e80d292ab)) (q (w 0x28ea397c72f07a5 0x249c0458263123a 0x146c394491d85aa 0x7e438847298b9e) (w 0x14542a488f083f3 0x233a2a4c4910b9e 0x11d424384bb0206 0x9dc18f87f8937f))) (q (q (w 0x14ce58185329387 0x12442a488f1085e 0x28a21c8c39109a6 0xacc15a81f303e2) (w 0x23c616989f48a93 0x274e00680050e2d 0x1d5a4fac0d70549 0x27ee3b5875b135a)) (q (w 0x27f64448a3b1041 0x53a117c573045d 0x11a44ad414f8972 0x229a234ca3b0bea) (w 0x2bba500c4011256 0x1b4438d4a098912 0x2e243e74a0d8ce2 0x2742512c80f142b)))) (q (q (q (w 0x19ca515c1e116ce 0x25dc23c86738206 0x5dc5664a3981a2 0xee41d24a4b82e6) (w 0x1d221d2c5430a7a 0xe942e38511156e 0x28dc09282ad01f6 0x1bec14680d100ae)) (q (w 0x25dc33c86450ce2 0x1d6c45486070d5a 0xe962b28980855b 0x174229ec17316ad) (w 0x15c42a1c30f0172 0x5ec52546ad8ae6 0x5d417f89aa82f7 0xa7444187e4949b))) (q (q (w 0xdba14ec47908ae 0xc0e02b836d0606 0x23321b6c4031401 0x2ae40464883935a) (w 0x1a44540808f14de 0x2946155832710a2 0x74c5b2867513a1 0x299e29e86908ceb)) (q (w 0xc4c42389ad1091 0x26b44084847864e 0x211e1938847101e 0x20ba234c46911b1) (w 0x75c1094a69935a 0x11a45344a7f8ac2 0x20441938329135a 0x11a64238327135a)))))) (q (q (q (q (q (w 0x203c4168923119d 0x11a6423832908d2 0x20d2423c011164d 0x32c5664a838206) (w 0xc8427187b3032e 0x2e0423c84210bea 0x2a0e541832708ae 0x70c2e884b70871)) (q (w 0x12de10481c38022 0x248c4754a859572 0x27bc4124a839506 0xfd448f8b4d0f7a) (w 0x1c3c4c584d70bda 0x2aa543c3210f36 0x1c175807b010a 0x13dc27a84390bbe))) (q (q (w 0x17b42e8808d09e6 0xf842b685710b3a 0xd440958041150e 0x1d0423c84570876) (w 0xc843cd80cb032e 0x2092543c31f09da 0xa1c418896913e2 0x32c2f6856d0e1e)) (q (w 0x3ba546c3210f36 0x1c3c03580710286 0x12fc26b816702c6 0x209c3278901151a) (w 0x1f7c190879b0196 0x18fc54340ef863e 0xc4c428832b01de 0x27f40bb8033160a)))) (q (q (q (w 0x1e6c0cb85f501ee 0x20dc19385f30642 0x27f6081882f0206 0xca4543c31310a1) (w 0x2c140774a8d906e 0x65c38f863f105e 0x208439f83210f36 0x2144195832d0652)) (q (w 0xc9c2f98a8d0626 0x16ca077c9fd08f2 0x197c20a89fd8e1a 0x15dc53f85610396) (w 0x135c14385ed11c2 0x1d9c44488b107d2 0x15c44238208951b 0x1fe454681bf14ca))) (q (q (w 0x23c30386c5063e 0x10ec58284ed011a 0x16442fa87671162 0x7942f983210f6a) (w 0xb3416887d91572 0x248c4e18a6f058e 0x1f645c288e0908f 0x1744378867d0a26)) (q (w 0x2b3405b863f08de 0x211c07b81190e3e 0x2364276831f0ff2 0xc843da81970196) (w 0xc4c428832b065a 0x11e421085f509c6 0x47419384571246 0x1682077ca8301de))))) (q (q (q (q (w 0x2122130c57304c2 0x12da33ec82f0652 0x12de16382cd05a2 0x184c38f83170f31) (w 0x17d4271871b0db2 0x1ffc193810308f2 0x212623480ef0652 0x2ba43dd81dd1301)) (q (w 0x1ae42bb880b1026 0x205c58284d90bda 0x17d454282cc9507 0x3dc574843b150b) (w 0xc9c42487fd08ae 0x2602546c46901de 0x1bb414388130396 0x1cec4048a8d14ca))) (q (q (w 0x1eec40b8b051006 0x1ff4541879915d2 0x11a407783271092 0x204c5c287dc8e77) (w 0x1eec2f682870b1a 0x299457484bf0dda 0x240437888151346 0x1c7c566863f0ba6)) (q (w 0x1e640cb80cb0e76 0x108458288171506 0xc9c2fa84e308f2 0x11a407788490ffa) (w 0x206423480ef1022 0x185a077c46901de 0xa34518446980d6 0x25dc33886d11232)))) (q (q (q (w 0x127420d85048ddb 0x200e4d688d88e77 0x233a424c8cf064e 0x2c742d048039006) (w 0xc54117830f0172 0x26ac54082ff03fa 0x115c21d811d149a 0xf4427c83d28173)) (q (w 0xed41bd889f11b2 0x104495896d0742 0x19e451b86d10d9a 0x21441dd828f0ce2) (w 0x138c56680f70172 0xd4441b85f50be6 0x15c2108299064e 0x212451c80d108f2))) (q (q (w 0x14cc47040b981de 0xc2c0de8a790dc2 0x131438a84ab0a0e 0x25b41f683db06f6) (w 0x96c36886cd1372 0x19c433c8a3f0d42 0xeec14788810c0e 0x138c18b88510656)) (q (w 0x1ed446c8b050bea 0xa7419388b11112 0x11e402b842102f6 0x65c07780d11092) (w 0x225205cc0b90336 0xfd40f087a3169a 0xa1c4c585ed1192 0x13cc2ed41bd89ae))))))) (q (q (q (q (q (q (w 0x6a4117c56d0bda 0x233418a87ef037a 0x17d44d68b0509da 0x6a633b890b0be6) (w 0x235444b804b0559 0x286c068828d146e 0x262c2c48998855b 0xbfc532897a85ff)) (q (w 0x1d240e687a311a6 0x286c44b8b070096 0x16443e288d7055a 0x28dc33b890b0be6) (w 0x34409280fb051a 0x13bc4bb86790c8a 0xcc418a83270bea 0x231c07780b9065e))) (q (q (w 0xc9c51b80410352 0xa3405c8a1101a2 0x264a07dc0ef12ee 0xc5c41441a9935a) (w 0x20b20d4c1970352 0xc9c0d480fb14d2 0x20b44d6867c81f7 0xc9c07d88510652)) (q (w 0x127402083d681f7 0x17b45128a1f07ea 0x135c143898b03a6 0xa64574840d0f9e) (w 0xf5a156c9ad160a 0x26a41fa81b70142 0x262c23a85ed144a 0x103415684d7050e)))) (q (q (q (w 0x13b43e286ad15d2 0xa6408e89ad160a 0xc5418b85f50be6 0x74c57487d08143) (w 0x84c2d48674836f 0xb7c0f282510fa2 0x3dc4d58a8114a2 0xc04068853d0e3e)) (q (w 0x9dc18b87ad1152 0x19dc30786790c8a 0x2e407781b713a2 0x9dc0db89951422) (w 0xc544fd87c511ae 0x34407d81a90142 0x13c41a8843b01de 0x231c05c83270bea))) (q (q (w 0x10ec1a881a90142 0x2e407780d1064e 0x6c2db40a181f6 0x6a60a983e909be) (w 0x12fc0478293019d 0x15b42ce85ed011a 0x9dc0d48324855b 0xa641a88233036e)) (q (w 0x244067430b9152 0x17b425f829302ce 0x1f14191858d0f5a 0x235c156897b0616) (w 0xaac06881250256 0x19ac33c86110c8a 0x13c442883bb0cee 0x17d4277875d1152))))) (q (q (q (q (w 0xc2e50885f3135a 0x15b42f684d90649 0xa6411981bd14b2 0x135c2c685ec837b) (w 0x29640de87ef07a3 0x49409582ad0082 0x28443ac88a701a2 0x231c4418b0509da)) (q (w 0x17cc2fa83510616 0x242c33c86450556 0xc9c42883bb0cee 0x2144196832b01f6) (w 0x6f607780b90142 0x4185c0730479 0x49c2f680cf0aee 0x61f481a909be))) (q (q (w 0x192c00f82290e91 0x12fc1498a3f088e 0x15b415685ed024e 0xa3c068800112f6) (w 0x28443ae88a90eb6 0xc8c32487c5036e 0x1d6c45488291102 0x17d44d684ef09e2)) (q (w 0x19c412d82ab0be6 0x19ac33c86cd0c8a 0x66c0cb83bb0cee 0x9e57480268003) (w 0x446387ab09b2 0x6340cb835706a6 0x2144195832d037a 0x10ec08e80fb0142)))) (q (q (q (w 0x605c832701de 0x192433c86110291 0x1a3c346806b03be 0x28606883370d22) (w 0x17b441885771455 0x17ca067c4d7050e 0x24401b40fb845e 0x116c4b4823d1636)) (q (w 0x1b44366866b1216 0x19c433c867704a2 0x9dc4e88a1f019e 0x20c43ef857703c2) (w 0x135c14383d10bda 0x2c1441a80fb0e1e 0x2b340818a4b105e 0x2e419385f509c6))) (q (q (w 0x344210805708f2 0x150a067c00101de 0xc545428a490a8e 0x26ac54082df0386) (w 0x185a0a4c5f50be6 0xe2a0d4c09704e2 0x8ec11e822903c2 0xc940a9801b0352)) (q (w 0x6a614c83510466 0x1a4c3f483f51699 0x1db45b18036836f 0xf442c5835b0562) (w 0x15dc5828ae9036e 0x235a0dbc5f30ada 0x1db42c58037162e 0x2ba43e887f10392)))))) (q (q (q (q (q (w 0xed42bb81a9036e 0x25b41f685ed06f6 0x12fc020845b1402 0x1914366866b1216) (w 0x28fc55b8a370da2 0xa3c33886790cee 0x524428832b0776 0x2b3407b80fd019e)) (q (w 0x15c525829d08ae 0x138c210830301a2 0x11e405c83270bea 0x47421d80ef0002) (w 0x784335830a806f 0x15dc41886770dc2 0xa1c19583bb051e 0x21442f687df07d2))) (q (q (w 0xc5c26c8323081a 0x209c3cd8b0501f6 0x15c525829d105e 0xc9c2fa84e308f2) (w 0x66c0cb80d10842 0x401b86ed06a6 0x2922067c0ef0172 0xc5418781190022)) (q (w 0x17cc0a481810312 0x12fc01340fb8bea 0x3ec428828f147e 0xdc0c68357019e) (w 0x3bc068843b023a 0x108422b80b9064e 0x23bc000c00108f2 0x44688b8d006f)))) (q (q (q (w 0x1243228a668173 0x274457582510cf2 0x1dac0e980f90cea 0x344000888d116a) (w 0x65c0658162819f 0x52620f890281df 0x3440b1c28f147d 0xc5c25f881b10a6)) (q (w 0x108400085ed0642 0x23b20dbc0b908f2 0x63401341bd9336 0xa3c21d811d037a) (w 0x442983291072 0x6a411489bc804f 0x49400d80fd0476 0xd5c1aa8a37156e))) (q (q (w 0x19ac4f483ed004e 0x19e433b86450d9a 0x1fec19583bb051e 0xc5c19185eb10a6) (w 0x206c07080d102f6 0x223445a876b0642 0xdc05c84790842 0x43db81b70aee)) (q (w 0x6a648089a2804f 0x28ec07b871f0c7e 0xc4c42983291072 0x2e423c8001064e) (w 0x6de01380cb006e 0x1fec16f81d30fb5 0x274407b8315058e 0xa3c33d871f10a6))))) (q (q (q (q (w 0x28fc41c86cf0c7e 0x206c51c8aed00c2 0xc9c2f684bf036e 0x2e423c84210002) (w 0x9c0658197006e 0xca44918838836f 0xdc000831310a6 0x8be57487da837b)) (q (w 0x282101c1970406 0x33c12884c10526 0x223445a876b0cea 0x65c51c84790002) (w 0x80c1aa822f0172 0xdc42983150ff6 0x3840bd81b70aee 0x20e4065842108f2))) (q (q (w 0x65c0de881b1472 0x28600080b9004e 0x17843ed81c9170d 0x123407e88a106e2) (w 0x130c47188ed0e3e 0x1b3448588db0982 0x2adc51b858b0c8a 0xc9433c8677147e)) (q (w 0xc0419583bb051e 0x28e40bd88390142 0x15dc0de881b01c2 0x22d43b58351036e) (w 0x2e423c84210002 0x32c0cb8153006e 0x10cc2654001804e 0xde1a282c4804f)))) (q (q (q (w 0x2864f88965075d 0xd6205cc91d0411 0x15fc0ee40cf922e 0x5ee2ad887081c3) (w 0x11602580450a91 0xa343388a371232 0x20ca0dec977036f 0x20da0e4c815116e)) (q (w 0x20da0eec819116e 0x203a101c81912ee 0x25dc40388151166 0x1a5c47b86950da2) (w 0x5e4373841c8413 0x8ee0d68a5282f3 0x288c24484eb04f1 0x1e9450489a684a3))) (q (q (w 0x4744f880a112ca 0x27c43d240a18f2a 0x2843d780e104f3 0x1ecc21d891f0f2a) (w 0x1ed449183210d66 0x161420640a18642 0xac60bf834e855b 0x1eb2181c7eb11bd)) (q (w 0x101a050c0a10642 0xc2e28088fd07ea 0x246c271818d0bea 0x223c4f8880f0d06) (w 0x1ff414a800106a2 0x205c13b88190ffe 0xc5c26c85ed0d72 0x16ca19bc0a10f32)))))))) (q (q (q (q (q (q (q (w 0xd2c2c888f50856 0x13642748b050be2 0x204c070898086a7 0x1eec1d283531016) (w 0x1cf434d865515d2 0x9dc26c85ed0aee 0x2d821a9c6b9102e 0x17c42d085dd0a26)) (q (w 0x204c405858509d2 0xeb457487bb01c2 0xd2c529873b100e 0xd640c6888b1506) (w 0x17b439e800106a6 0x1ae440b827709b2 0x2843cc83371032 0x10cc277894281c3))) (q (q (w 0x2840708810866f 0x13ac4d2830a8143 0x77446740e1935a 0xa34147881c83bb) (w 0xd4e133834e8617 0x13ac070817f0be2 0x22dc46640e1935a 0xc5c2f680e1106a)) (q (w 0xd4400088d709b2 0x281a1aac7b30142 0xa1c156435783c2 0x22541ab88c8855b) (w 0x2d24418435b8fde 0x3441ad88b712da 0xd3c0bf850086b7 0x17c447e8267080e)))) (q (q (q (w 0xa1c15684e9160a 0x242c0ee89f106b6 0x221c33c86770d9a 0x17b4185857701c2) (w 0xd4426c83170646 0x234a0bfc2990002 0xd6e3f8889706ae 0x12f42fa814b06a5)) (q (w 0x25ec2dd843309de 0x286c1ad85890b0a 0x17b42bb8323062e 0xd4e45b88c68297) (w 0x19dc485882f0296 0xd4418b830b110e 0x52e0bf88d90002 0x23ec4e281f111a9))) (q (q (w 0xdfc1be838111a6 0x19e421186cd088e 0x25dc3298567147e 0x20bc4bd8897051a) (w 0x18fc3f2887d1152 0x284414980610cfe 0x236406880011436 0x133c26f84bf02fe)) (q (w 0xd4c417414b8296 0x52e000817f0296 0x22dc3d5888f0f59 0xd540a5879b0f6a) (w 0x213a0a5c0a10002 0x179c2e1417f8776 0x12ac2da41f18bca 0x1c5418383090ad6))))) (q (q (q (q (w 0xd561f6829383e2 0x26b4445803f0475 0xa4a11dc4d904a2 0xd544d1429386da) (w 0x22b4466842108f2 0x83c147823b110a 0x19e412d86cd11d6 0x15c000817f0ce2)) (q (w 0xc5c0a580a101a2 0x7c44a3802682ff 0x15b423a8419037e 0x294c2f884ff0a02) (w 0x1da426c89ad09d6 0x2a3a013c8891162 0xc2411582270956 0x268c1f681f1060e))) (q (q (w 0x9c467842108f2 0xd640c681930336 0x1fe4458888904ee 0x1df451f40278002) (w 0x18ac32686e3028e 0x7c41838309044e 0x64c0cd8a11051e 0x1fbc58a814786b2)) (q (w 0xd443ab88a710f2 0x19c412d80d10002 0x182c34c86790d9a 0xa4a0f8c0a10776) (w 0x11e44d183ed06de 0x9c11d81f10842 0x1b4432286cd0d32 0x19c433c860b04b6)))) (q (q (q (w 0x5fc42883bb051e 0x136418b83230bda 0x15c000843b023a 0x9e0a580a101a2) (w 0x5fe52980a709f9 0x13ac244888b007e 0x3ea0f8c251135a 0x25a413c40fb868a)) (q (w 0x162c33c87af0d9a 0x3ec3ce83250776 0x4742f681f10f56 0x34414c843b06a2) (w 0x11e40b1879c83e3 0x223c3d580fb0842 0x9c3da81f1097e 0x284068843b023a))) (q (q (w 0x52e46b80278296 0x96c0688277028d 0x21f433c86cd0ce2 0x182c34c875b1152) (w 0x83c55180010776 0x28418b814b11b2 0x9e01387ad004e 0x172c23980f70975)) (q (w 0x11b2050c001083e 0x12ec1d780f7137e 0x420f85cb0142 0x28647385d509d6) (w 0x51e1ac89e513dd 0x8b20a5c0e10bd9 0xc4c3fc820304ee 0x185a0f8c001062a)))))) (q (q (q (q (q (w 0x7cc0488021008a 0xacc0b384470256 0x246432789010c82 0xd6434a86970d32) (w 0xc7c3fc871d04ee 0x40508a3f1032 0x222445880cb032e 0x1712010c8e7052a)) (q (w 0xd6435185e704fa 0x1a7c48086f10c66 0x142429d87030dfa 0x107c4a888e10aa6) (w 0x11b444f83a10792 0x11d423e8aef0a06 0x65c000811d0042 0x13ac2f885910196))) (q (q (w 0xa5444488b10ece 0x239c2ea88e7106e 0x6fc2b3856d0b36 0x135c2648171030e) (w 0x52c158834f097e 0xd4441b81f110a2 0x13ac2f88267032e 0x8601388eb135a)) (q (w 0x175c25d8295150d 0x77446784790206 0x9c0108001106e 0x4542a28a8a8043) (w 0x11621984bd029a 0x234529859f0be5 0x5d428f89048143 0xd640a485d0822b)))) (q (q (q (w 0x2b20a4c7f904ee 0xd6438f80ef04de 0x19e434b863f0c22 0x65c00083bb00c2) (w 0xc7c0a440618196 0x17b425f80611032 0x2144047856d0ae2 0xd2c1a28a530b42)) (q (w 0x115c27589ad0be2 0xaac06581970002 0x1da4013802111d6 0x2a0419240619162) (w 0x91c55c83d1108e 0x2c141a885a1037e 0x58c40c40ad8be6 0x21442f684b7097e))) (q (q (w 0x2b4356856d0b3a 0x138c56680f70202 0x54c21d85f30bea 0x8447580cb032e) (w 0x233c210846f004e 0x73c34340ad80c2 0x5ec587812b070e 0x2404378864112da)) (q (w 0x2b3434b869901fa 0x169c13b84e306b2 0x168447087f90be2 0x41f0828707a2) (w 0x9c47580cb032e 0x11bc47388890ece 0xd2c03088cf0842 0x1da40568a53011e))))) (q (q (q (q (w 0x195455741718042 0x194434d85970d82 0x1304261835912a6 0x169c3fc814904ee) (w 0x159c2c3856f0aa6 0x2c0c0df810111c2 0x427184e9159a 0x1d9c01380cb032e)) (q (w 0x23c21088891162 0x5d62bb876914a6 0x5d40e7c9870be1 0x23ac2f6857702e2) (w 0x18423788cf11ce 0x5c601080ad0696 0x270c1ac81a90d2d 0x5c425f81631032))) (q (q (w 0x1084056834510a2 0x65c0008061119e 0x9c01088eb0196 0x270c122832480c3) (w 0x7bc12b40ad86a2 0x1bc4a988fb044e 0x206418f87f900e2 0x59c1dd813f0286)) (q (w 0x193c47b8a9701de 0x2b41ac86970d36 0x29404e84bf0ace 0x16442d0856d0ae6) (w 0x23c2f8850309fa 0x294c20d84eb10a2 0x227c467834b068a 0x11d423e84791006)))) (q (q (q (w 0x54c00088e700c2 0x8447580cb032e 0x22c43b48767004e 0xdfc5a840619112) (w 0xd6444f86970abe 0x1fe427e8277090e 0xa1c1e8841911c2 0x2762f6857709d6)) (q (w 0xd3404e8045037d 0x1da44d68a53068a 0x28f427585f10b36 0x11627585f10b36) (w 0xdc408a899f0fb1 0x13041c380f701fa 0x19044d1896d0e3e 0x1a5c34c89010de2))) (q (q (w 0xf443fc827706b2 0x233c458876707d2 0x65c0658061008a 0x17b42bb800102a6) (w 0x2384013802111d6 0x1545c2892a813b 0x25a40958387074e 0x2404378864112da)) (q (w 0x1a5434b86990da2 0x19441ac86a90c32 0x1fe426084c304ee 0x159c28c85870292) (w 0x2384047809d037e 0x13a42768b030142 0x2224458876909c6 0x18402288cf0a6e))))))) (q (q (q (q (q (q (w 0x40a981970196 0x9c01088eb0bda 0x276143809c80ab 0xa3c51b8201142d) (w 0x270c13d88190fb2 0x2144065819704d2 0xe541e5816c8143 0x10dc20d853109fa)) (q (w 0x144c4f785d1113e 0xc7c08a858f0fb2 0xeec38f881901ee 0x1a5c34c88f70c82) (w 0x2740df80a106b2 0xd14529859b10a2 0x17b402a85f50be2 0x8447580610ed2))) (q (q (w 0x40138153032e 0x270c481835880ab 0xd1442881631032 0x135c26481bf14ca) (w 0x233c2108055097e 0x65c0a98001008a 0x9c01088eb0196 0x135c10f404580c2)) (q (w 0x13ac27384fd0be2 0x233c52983ab0836 0x11f423c8803113e 0x1da4030804508ea) (w 0x2c82010c8d90042 0x1f64100831f163e 0xa5408184ba808b 0x6dc31d40558002)))) (q (q (q (w 0x21e440788951196 0x2ebc065882d114e 0x201c4c7881280c3 0x2760008103116e) (w 0x33a050c91f0041 0x226c0f6827b009e 0x233444a88cb0f9e 0xc4c10740ad905a)) (q (w 0x9ec0a3405580aa 0x20943de8835019f 0x405080ad00aa 0x223c5d78027032e) (w 0x2b601089f10042 0x22543e781cb1191 0x1d5c4538879119a 0x1562eb805481df))) (q (q (w 0x1ef441a81cb1061 0x208439f8827104a 0x259444780ef00aa 0x10ec056891f13e2) (w 0x1f72056c021004e 0xd6440b88ff04ee 0x410488b7013a 0x129c0bc40ef832e)) (q (w 0x2404320815503be 0x1a5c34c86d111ee 0x1f7c13b83590d2a 0x20d42d3883111fe) (w 0x3bc41087fd104a 0x65c030829d0392 0x28245d780cb0002 0x2b44f88027075e))))) (q (q (q (q (w 0x2322030c11d0042 0x2afc1d483bf06fe 0x79412585ad0b56 0x1a64025865306b2) (w 0x28dc07f89190cde 0x10d433886790c16 0x22541ae863b051a 0x441688cd101e)) (q (w 0xeb429b80cb032e 0x18f40f282b881df 0x40c04e871f157e 0xdec4da409d8002) (w 0x1f7c13b89cb06b2 0x34a08ac0011512 0x1a7c33d835904de 0x263c4b481010d9e))) (q (q (w 0x209441a81151062 0x208439f88270ffa 0x32c0cb8001013a 0x18444783ad01de) (w 0x8401380ad13e2 0x27bc364896880c3 0x32c44e88df0fae 0x65c00080ce813b)) (q (w 0x1fa42c6862e815b 0x1844918020819f 0x3be574802081a7 0x2b4466411580c2) (w 0xebc12888950f9e 0x4544f88021004e 0x1f4a0a3c02100c2 0x204a0a4c7bb091a)))) (q (q (q (w 0x23dc48083bb12d2 0x32c0a489ef0c7e 0x9f413786268293 0x1c7c1ac86510202) (w 0x1c5432286990bca 0x130c33886790c16 0xa3c5c841678982 0x17b20b6c8170fae)) (q (w 0x1eec0b184bf0e4e 0x65c056816c82e3 0x8b41dd416d8196 0x2274403827b02eb) (w 0x3ec428817102da 0x10ec1a8811d13e2 0x32c0cb81530002 0x34c0308021004e))) (q (q (w 0x4540a3842108ae 0x58c4c88b6282db 0x205c47287d711be 0xa3c284816682e3) (w 0x2e543ea853502c6 0x1f243e187bb0fa6 0x32c0cb80010e6a 0x16ca0b3c42108ae)) (q (w 0x15dc20787970b2a 0x10424e85ed07ae 0x12fc1bd810101fa 0x1db402188071026) (w 0x12c43f2871f0256 0x16c44d1896d07da 0x1bc432086550776 0x1a6434d88f71202)))))) (q (q (q (q (q (w 0x9ec1ac86950d2e 0x21440a4817102ce 0x4540b68b3d01f6 0x4740a384570842) (w 0x32c0cb80010876 0x34c0308021004e 0x1f3c2128b7a8087 0x176c244852f101e)) (q (w 0x456000851d0a26 0x10ec08a888f1449 0x34c01380cb032e 0x10c4f8806115d2) (w 0x2c1420641158042 0x1774143854f057a 0x259a0a3c9c50a26 0x201c13d81db051e))) (q (q (w 0x2740a487c71132 0xeb407d8851028e 0x2ba44f8811508ae 0x47403080d30086) (w 0x32c0cb80010876 0x845088021004e 0x22a40de882e8087 0x2042030c05710fa)) (q (w 0x2b446b409d86a6 0x9c069c8970fa2 0x82050c0a10086 0x225a050c0a11436) (w 0x450d881100c2 0x8401380cb032e 0x235450880a10086 0x231a030c0430042)))) (q (q (q (w 0x456584882f00aa 0x9c02180610042 0x27604e882e828f 0x10c0008061028e) (w 0xefc544890e80c3 0x9dc2d683a90fe2 0x194c1ac824b0b56 0x246433786990096)) (q (w 0x19e43058a3701fe 0xd7414684350ce2 0x20bc44b88d712ee 0x32c0cb80011022) (w 0x2845088a1b0a6e 0x10c010802708ae 0x454013406180c2 0x27402180610042))) (q (q (w 0x186021800100c2 0x18204ec0211246 0x286c06940a181de 0x10c01080270142) (w 0x20445a181748143 0x2ba407d88510002 0x10c03080a1013a 0x9c0cb843b023a)) (q (w 0x7ac53c40218042 0x23ba013ca0f042e 0x172021c021111e 0x22844b880ad03a6) (w 0x286202ec0210fb6 0x12744ad40618042 0x2b402a88a11072 0x1843ed83210f6e))))) (q (q (q (q (w 0x234423c88ed11de 0x20e202ac0210086 0x15440d88b70486 0x84000804311a2) (w 0x44f8805c8003 0x23b447780551036 0x601088db0042 0x1c8a010c3b5149d)) (q (w 0x2d452640438206 0x17d42f9814f0b42 0x78c57d4055868a 0x20fc23f896a80bb) (w 0x230c07b8103119e 0x276339890880c3 0x2582050c91914c1 0x4ec1ac8305044e))) (q (q (w 0x10bc27484bd04ee 0x18044708b0311d6 0x33405f81cd03c2 0x22c43b3872116b6) (w 0x230c47c80611112 0x1a5414a83290002 0x19fc48c88f70d12 0x206446783291682)) (q (w 0xc5c190814b10a2 0x54c5bc883706a2 0x7845ad40ad8002 0x1fe405688d8816b) (w 0x140447e8406815b 0xa1c15684e9160a 0x63447b80b5117a 0x2c4c5a0891b0cfe)))) (q (q (q (w 0x214446088b90652 0x17b418b89f101c2 0x54c1a884491176 0x2b41908001101a) (w 0x386568881081a7 0x1d242ff82270609 0x2d6c06680bf039a 0x21f414a83290e42)) (q (w 0x66c47b86890eb6 0x2d0448d867f0326 0x235c46382770206 0xca42ed8ad10906) (w 0x161420680e1094a 0x2aa2077c5ed0902 0x3fe241842d1436 0x231a08ac32101c1))) (q (q (w 0x2b44469414795a2 0x2d0433f88f7016a 0xca426e80ff028e 0xc5c42880ef022a) (w 0xc840a980d309ba 0x2b4441740d3815a 0x2b4069882b01df 0x2b443f840d38002)) (q (w 0x2b406980ff8fda 0xebc49e40ad8002 0x11fc275840b1582 0x1d0c2f840d3885a) (w 0xeb42748b05165a 0x34c1c88b030b0a 0x446188d911f2 0x141441e889e81a7))))))))) (q (q (q (q (q (q (q (q (w 0xfd40ae808f00e6 0x6fc47a808d07d2 0x2c14532859f09da 0xc9c19685f30bea) (w 0x1da43b3815306b2 0x45600088c31162 0x16cc1f5838300e5 0x29920a4c55f0a52)) (q (w 0x2a9c31181bf0696 0x52444f849102ba 0x66c303870909ca 0x89c08a818d0326) (w 0x8f411c88e70456 0x1a644758277161e 0x1914335890b0caa 0x26ec33c86770c16))) (q (q (w 0x23e418b857710a2 0x22c43b4876702a6 0x78400088c309ba 0x206406988e111b2) (w 0x2b43ec87f90642 0x45656887d081a7 0x2b40698ae90f9a 0x1bc23440ad8002)) (q (w 0x231a069c23d08f6 0x1eb20a4c8bb0906 0x233a0a7c7a915a2 0xd44428814b16d6) (w 0x446184d3106e 0x1ccc1868b0482bb 0x4920b3c8f91606 0x19ac197833101a6)))) (q (q (q (w 0x19dc09180770c8a 0x238405a81e10cf2 0xa3406488cf02ce 0x574189881901e6) (w 0x47403088f90aee 0x446188371162 0x23ac46c8277032e 0x18605687f90f6a)) (q (w 0x40c23a8a350249 0x2142069c28d0192 0x40a7415d9236 0x59e03080ad029f) (w 0x5b6000894f0421 0x11ec58589f11125 0x247c40680c9013a 0x408e882b1172))) (q (q (w 0x2720b8c16d032e 0x11d424988110192 0x51c2ed8175832e 0x5c448f80ef02da) (w 0x1f32030c06102ce 0x177a077c001129e 0xc4c17b87bb01a6 0x1f3c3eb827702ba)) (q (w 0x1e543dc819701de 0x47403087d90f7a 0x73a030c0ad06a2 0x2c7c27588f9008a) (w 0xd4446c87d905a2 0x11603080011186 0x47402280f311b1 0xe72022c0011186))))) (q (q (q (q (w 0x48415440d38922 0x1da408e82d10516 0x152077c0011186 0x894473830f0b3e) (w 0x19ac48582391636 0x9dc0f082a50cee 0x2c0c2b688eb11c2 0x24141928b050be6)) (q (w 0x1fe41a888f90aee 0x206406488d91032 0x4461811d01de 0x2b43ec80450f6a) (w 0x2ba43e6404580c2 0x156000804500c2 0x4540228ae900c1 0x2732022c04500aa))) (q (q (w 0x1c059844f01a6 0x13a458285990306 0x162c2c381bf085e 0xc8c26983d111f2) (w 0x230c02288d9062a 0x16345bf40558002 0x2b629c85ae80c3 0x43d681750291)) (q (w 0x210a059c4930532 0x20aa069c6d90e06 0x122445c809d15d2 0x1ea44ff8475032e) (w 0x22ec000880d023a 0x419185db123e 0x3bc18f80e081df 0x2e9c217840c81c3)))) (q (q (q (w 0x23e44f8858b0b0e 0x176a079c49307a2 0xc8c079882f0166 0x11402a80e101de) (w 0x1f3a059c05515d2 0x255c19484750086 0x4743de82f70bbe 0x1eec00087cd06a2)) (q (w 0x2c140bf8aa68087 0x9b42c38b0109d2 0x134c24983d111f2 0x1f4418f83230e6e) (w 0x1eec42880c90086 0x1e540cb831f062a 0x15405987cd0646 0x10e000811d008a))) (q (q (w 0x86202ac1730429 0xca454940b383b6 0x1f8c0eb87c081c3 0x5f409a40ef90ca) (w 0x45613a8a7e81e7 0x163a090c6f512d1 0x1e4a09ac3df07ca 0x18920a3c8c50002)) (q (w 0x2e4493415d852e 0xa3c49740b985aa 0x5b62c9850e82cf 0x176c437849312c9) (w 0x5ce57888b882e3 0x24fa0bacac710c5 0x119c1d641798aba 0x144c15785da82fb)))))) (q (q (q (q (q (w 0x60e18a87e282ff 0x15020d4c1d30425 0x6e20dbc59703d6 0x13c4db41b9841a) (w 0x23444a788ee837b 0x7260008043118a 0x160c11e83f10a51 0xdcc1bb844c8397)) (q (w 0xf9c00a800b0026 0x4e08187388017 0x1fc1d186590371 0x2bcc00e80950c2e) (w 0x49c092853d04a6 0x2d0415b8a4f0542 0x2464368867b0c26 0xa3402b86c70d9e))) (q (q (w 0xe7a00ac10301a2 0x54200ec02b07f6 0x194110402b8972 0x496021878c80ff) (w 0x1e34000831910cd 0xb542ef88d50942 0x54456788be82a3 0xb1a0a8c2d511aa)) (q (w 0xb4c008810d078e 0x5460a888e68373 0x1af2090c1210f45 0x2b1c46a41cd84ea) (w 0x239c45f80010f1a 0x232a0e7c31910ce 0xc840a587b116d6 0x49413888d509a6)))) (q (q (q (w 0xc7c3fa894b0f1a 0x239c42681511066 0x73c18c886711d2 0x121422741258626) (w 0x1bb4465414b885a 0x23a443788331412 0x205446a878d075e 0x27c446a4125824a)) (q (w 0x2b4445f4125824a 0x49646a812502a3 0x494433800102a1 0x496473878d11aa) (w 0x49446a89f711cd 0x5460f08120824b 0x29ba0e7c85d0ebd 0x1400686d7067e))) (q (q (w 0xcfc16141dd801e 0x274c000874705b6 0xf4007803b13da 0xec567895c8077) (w 0x22404380810eba 0x257201dc7690e82 0x224043800115a2 0xb844e987190102)) (q (w 0x1bfc3a087690076 0x3c002800d0dae 0x29ca01dc74103ba 0x35c51f403d809e) (w 0x176c3b44081851a 0x2bc43108760810f 0xec155803f0416 0x1cdc39e81cf0766))))) (q (q (q (q (w 0x1d1c3b482f105ce 0x3400286e90002 0x14dc1d7403b801e 0x22629b83b0807f) (w 0x4920e7c5130249 0x153c09241dd8a32 0x78e2a6812483bf 0x16820f7c5510249)) (q (w 0x80409241f18a6e 0x80e28d81248403 0x492104c59b0249 0xeac092420d8b3e) (w 0x7ee0fd81248423 0x4920ffc1ff0249 0x277c092421592fe 0x87e5218124842f))) (q (q (w 0x492110c74d0249 0x2624092422d9536 0x90e3f381248477 0x492122c53709c1) (w 0x1c1c0924247957e 0x9464e581248497 0x492129cac10249 0x6bc0924257971e)) (q (w 0x9b65328124835f 0x11ba137c9450249 0x188409242798a6e 0xa1e2a5812484fb) (w 0x492145c6ab0249 0x1ca409242939656 0xa7629b89a6852f 0x261a150c2ff0249)))) (q (q (q (w 0x14dc05c42a98a6e 0x5fe0bf81248173 0x982092c1710249 0x14dc0dc41718a6e) (w 0x1b7c01d85dc8373 0x124c24e84090912 0x1404384a10e2e 0x1c643b4800f001a)) (q (w 0x160068005001e 0x14046400d8cae 0xee00284b4801f 0x294a043c005135d) (w 0x14052408d800a 0x986002833a814b 0xf8a156c00507b9 0x141bc42af800a))) (q (q (w 0xb0e00283728573 0x68a140c0050501 0x1414b41a3800a 0x93404b8b72800b) (w 0x29740bb89d516da 0x7b41468057056e 0x293c59288ae812f 0x52a0bbc3a30ba6)) (q (w 0x10c476414b81da 0xbc417a88690f1e 0x1efc44b424d8416 0x19dc3078ac3052f) (w 0x11406481d316ea 0x28743c4886311ae 0xc543f883170f5a 0x225a168c31111b6))))))) (q (q (q (q (q (q (w 0x74c13a8b7515be 0x235c57a87d10f7e 0x1e2418e87ad0192 0x235c2d1889685ff) (w 0x55c53a865c860b 0x9c4147889711ae 0x218c02287bf03a6 0x83c3c487f105fe)) (q (w 0x11646d8a1d05a2 0x225c1058b430379 0x11d44a485be837b 0xfc0918a3701ee) (w 0x48e44b804f051e 0x48c2ed817d0441 0x234c2c585ed04be 0x1eb40648829037a))) (q (q (w 0x2aec2df41238646 0x824320803f0256 0x17b41ac825f0d32 0x234c193858b1686) (w 0x13c0de85f10bea 0x10c41481230416 0x1efc44b831b10c6 0x11419187ad0192)) (q (w 0x28743c482d1041e 0x21bc417404591b6 0x22ec46386ed0247 0x11446d878910c6) (w 0x48e09188628257 0x19dc3078a1b0609 0x3443e881d312fa 0x6f657a886282fb)))) (q (q (q (w 0x48c0de817d1751 0x218c45d87890256 0x48e43182f3008a 0xb8417a85170459) (w 0x176c2ee8b390946 0x1984402412b839e 0x1eb20bec1d314ae 0x6f64fa89bb130a)) (q (w 0x235a110c2e10bb9 0x1774170882f02fa 0x1e2409583f90fa2 0x225a12fc8bb0002) (w 0x1e2446b87a31406 0x78433b890b0002 0x97c46981e1037a 0x6f602288bb0246))) (q (q (w 0x15dc2e3835f0bd9 0xdfc2b185290a4a 0x1b344858a03112e 0x76c4fa86790cee) (w 0x97e06b80010f12 0xb46417867d14b9 0x58c4f98421118d 0xb4417085df08ea)) (q (w 0x12fc49486711232 0xc5409585ed041e 0x1f4412f88d30b16 0x2a8c3d680d707f2) (w 0x43c481bd0fe2 0x11602288bb0246 0x1fe16e820100fd 0x25a091c2750351))))) (q (q (q (q (w 0x9841b44097870e 0x25cc0fe812e8353 0x2632097c2ef0346 0x23620c4c6b70312) (w 0x98401d4045808a 0xe8429d403b80be 0x11418c88108347 0x1141898810837b)) (q (w 0x9861698b3284bf 0xb46022831f1021 0x1e8a17fcadb140d 0x57c3d6430583ae) (w 0x1b3421f8321047a 0x48437c86f70cda 0x9dc2bf81d7060a 0x11d446b82d10fe2))) (q (q (w 0xbb44f988c70842 0x1afc251889706fe 0x43c480451022 0x57e46c81bd10c6) (w 0x22ec0af891f0fa1 0x234c46c80451022 0xc36105804282bf 0x1f4433e8955052d)) (q (w 0xc8441488db061a 0x114408894b0f12 0xa5e46c81bd10c6 0x225c4aa809b0c85) (w 0xa5c4ad8475092e 0x75c19088290626 0x252c3c4830d0fa2 0xb443f8827702be)))) (q (q (q (w 0x236c022881111ae 0x234c46c81bd10c6 0x2a640968aa48137 0x9840dc87190386) (w 0x91435f83f913e6 0xbb446d89250256 0x236404d80451022 0x20bc33e870082bf)) (q (w 0x91444b84e302be 0x231c3e884750946 0xfe449286bf0256 0x2044176825f13e6) (w 0x6f443188db008a 0x20ba04dc09b11b2 0xc4c107891b1246 0xc345a188290292))) (q (q (w 0x1e24000832111b6 0x11440888d90136 0x23642ed81bd10c6 0x26e08689aa808b) (w 0x20ea0a4c4210409 0x14240ed855d06fe 0x155c04b883a82bf 0x24640ed850902be)) (q (w 0x1f2c33b860f0ce2 0x57e58988c0812f 0x6e620084050a75 0x22c40decad10089) (w 0x116c2e381b8840b 0xf1435786d10df6 0x10041ff804f0aba 0x26b402242458806)))))) (q (q (q (q (q (w 0x298c14bc32704bf 0x1e0c22e8827051a 0x100442d8001116a 0x22442ae88b1080a) (w 0x6e42e4888685a3 0x1abc35a86fb0cf6 0x2da43c1804f078a 0x15c448855d05a2)) (q (w 0x286c458840107fe 0x280c3c141b99162 0xeec42042d18002 0x216c4b787830622) (w 0x1b6433d88b105a2 0x15c20181b91402 0xcee2f1804485a3 0x1e0c0f68221104d))) (q (q (w 0x22442ae82450a82 0x280436a863905a2 0x100402b81b9114e 0x6e64588403080a) (w 0x228c0dc83f90f91 0x216a122c8b1040a 0x9143c1800115ea 0x228c0dc87c91162)) (q (w 0x176c45841b9840a 0x22d20dcc1b908ea 0x82c178885b0086 0x9162ee82f50f06) (w 0x229c45584211481 0x126c24788a30256 0x100c20083ff08ea 0x15942ed8a031122)))) (q (q (q (w 0x15c5018891115a 0xb4612287c90372 0x1121a9c49d0089 0xc1c6435593e2) (w 0x2fc06681e70ac6 0xadc1e083c501a2 0x184c3428637024e 0x40c23186d90daa)) (q (w 0x10041ff805708f6 0x21cc1ec874f0806 0x22440278827051a 0x1e0c12287c906aa) (w 0x253c453400385a2 0xe2ee82db0006 0x217445581250089 0xd5444880031146))) (q (q (w 0x1f2416887830372 0x6f44514003848a 0x1e0c001885b0002 0x23e4022400385a2) (w 0xe00188b0819b 0x112092c4c90089 0x124402241b989a6 0x916249804483cf)) (q (w 0x11215bc4890089 0x125402242d18942 0xd76279804486b7 0x1121afc4d90089) (w 0x6ac02241ad835a 0xdb626a80448357 0x1121b7c4170089 0x1344022437389ae))))) (q (q (q (q (w 0xde6275804486ef 0x1121bec4e90089 0x13d4022438189da 0xe4627b80448717) (w 0x1121cac41b0089 0x1064022439d89f6 0xe9624f8044873f 0x1121d3c4870089)) (q (w 0x11fc02243a98916 0x6ce0d980448757 0x1121d7c4c70089 0x69402241a7834e) (w 0x6860d08044834b 0x1120dac1b50089 0x141402241b18362 0xeee27e80448763))) (q (q (w 0x1121e0c4ff0089 0x140c02243c58a02 0xf1e0dc8448808b 0xd5a1c9c4990725) (w 0x156c0db43578afe 0x34e2e980d2836f 0xec201ec55d0079 0x17c21e5c3a50366)) (q (w 0x81445143d186f2 0x202418c885b0002 0xb4435f42058006 0xc40488b107b3) (w 0x177a001c2050f06 0x29c1dd4205856e 0xddc1d840a78782 0xf6e0d3800e86ef)))) (q (q (q (w 0xf761bc83a908d5 0xf7e3b980010fc5 0x2dd21f0c395079d 0xf8e13a81d315be) (w 0xf9e3cd80d71055 0xec20d7c10d035d 0xc30b43e986ce 0xfee0018a2887e3)) (q (w 0x18221ffc0031459 0xc35d44018006 0x1016001860c8807 0x1942204c0030c0d) (w 0xc301440b8006 0x106600185fa882f 0x3e220dc00312a5 0xc0cf40f98006))) (q (q (w 0xcd60018334833f 0x109a212c00314f1 0xc03944278006 0x676001819c80e7) (w 0x143217dc00305f5 0xc1b8442b8006 0x6e001801a86e3 0x23ea21ac0030e55)) (q (w 0xc01344478006 0x560018014804f 0x176a001c003012d 0x11264308097856e) (w 0x25dc33c86cd1346 0x217c06885ed097e 0x17b42258580889b 0x1dec226844b8bb6)))))))) (q (q (q (q (q (q (w 0x113616f82f5103e 0x60e5ba81830ad1 0x19e4366874b0881 0x23743cf80d70306) (w 0x11343e08475046e 0x112c2f684bf10be 0x108423b84408307 0x60e0c185da846f)) (q (w 0x112e50189e30515 0x111c036833514ba 0x8f4114822b0c02 0x19dc48c866b0472) (w 0x278443b81d30ce2 0xb8410787c1103e 0x1e7c3bd831712be 0x31406b80d901a2))) (q (q (w 0x15dc43488550e8a 0x1cb4252858b0fc6 0x10ec0c185890b0a 0x3161aa885880db) (w 0x24ec1998095033d 0x24644528a211472 0x15c147829f0ce2 0x25b43688020812b)) (q (w 0x5449d81030ce2 0x1f0416f881f12ee 0x15c434874507c6 0x1f8c03680c508f2) (w 0x25c43081830b16 0x74c55640219002 0x207c2ad81ed10ee 0x257c170844b0f82)))) (q (q (q (w 0x10ec03680210ef6 0x60c2c587e310d2 0x180420040219002 0x840de885e80db) (w 0x1600289c88043 0x3661c486a50805 0xeb20c1c0c907c5 0xc220cfc353056e)) (q (w 0x2441968419028a 0x72c00f82270036 0x2cc11c823d15f2 0x96c307866b1216) (w 0x26cc14786710cee 0x224a00dc1db0b7a 0x7e1a982b702e6 0x754135827307f5))) (q (q (w 0x13c01e817910f6 0x6d4007409183da 0x248c4154145834e 0xd341c085f482e7) (w 0x4fc0a18446834f 0xb7e1408368827f 0x5ca170c3d91185 0x230c18988450652)) (q (w 0x65c0c9807282e7 0xe0c0b989550336 0x8f40e58529044e 0x197433386f10472) (w 0x1d4c1aa88931586 0xc4c42282770afe 0x158418f87ed03ae 0xc343e688bd1182))))) (q (q (q (q (w 0xb843c288c51186 0x17b2039c8c30efe 0xdcc385417386e6 0x248c46142e1824a) (w 0xe0e2ee88c2865b 0x247c3e6801f0bb5 0xbb43c2832d1056 0x9f21c1c8c30706)) (q (w 0xe262ed819f06a6 0x230c196891f0706 0x16240b9407380e6 0x3a1c1c70b065b) (w 0xde423841ad835a 0xde415b846a87c7 0xcde1fb833687f7 0x8e01280230549))) (q (q (w 0x28ca012c24512b5 0x265c30a43f780ae 0x16ca20cc0d5070e 0x3c4156444789ca) (w 0x89c20d40e381c6 0x41c22f40f18456 0xe9453542ad8852 0xd6c0dc89348897)) (q (w 0xc0c05a87f6889b 0x19c405081de8607 0x113e1d284068143 0x11222dc3950761) (w 0x5a22ec1b1072a 0xac200bc373024a 0x234043846784ce 0x11a61198324810f)))) (q (q (q (w 0x17c405380870781 0x3a043c3a904be 0x2332237c1b1034a 0x17c0d444738746) (w 0x4be16e821b025e 0x3a0d4c0df1185 0x11fe08782c1139e 0x4bc14083630595)) (q (w 0x7f423f412f85ba 0xe9409b412f825e 0xd8c11142cb80ca 0x4bc16e803b058e) (w 0x14242aa88568077 0xa8e14782a2825f 0x5820c2c28f0309 0x586164805f05ba))) (q (q (w 0xd8e16e85dd119d 0x32111c2830445 0xa3c5ae400d838a 0x11fe4f583628507) (w 0x17c242c1b1026d 0x62c01f8a6c890f 0x121c4ba800f0596 0xea44ed81fd0402)) (q (w 0x11fc1b1811305ba 0x17242e083088317 0x50c09e841a8403 0xb7419d8818827b) (w 0x129c20586e48287 0xfb60b6836387da 0x3a111c2dd0445 0xb74087827f84fe)))))) (q (q (q (w 0xb4416488ee821f 0xb74111810f026e 0x6c40d2827e821f 0xcea087c2dd021e) (w 0x2bdc477822385a6 0xe4242427f85a6 0xb061608263001e 0xcee1be81250789)) (q (w 0x23bc164805f021d 0xb409c410f8fb2 0xe9416481b107c2 0x115c16e807f0112) (w 0xb602d88ef0316 0xf042f6837d1605 0x1d4411b88e1097e 0x3dc52786d31202))) (w 0xe8c22b8279090e 0x1fe23b84210362 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,255046176605927825665819869190),(2,8117540288163510394982),(5,8634067138275356352716),(6,1017906985415360644),(7,11678236816),(9,3210012722242485723161),(10,844301706370777174356961468422),(11,15705284720),(13,147019264522477417823751486172859942117404),(14,125358554259597),(15,616559731611716874730140409881),(16,9187509978587557429312),(17,169329421623301),(18,136903493345461),(19,3300651863962746514136990435403236947538280452),(20,1026937276964839561),(21,122608030015634),(22,9150490384701695664261),(27,1148520721666203814),(28,905319193217540233),(29,106115154387097),(30,89464311009554755215458329),(31,13423403111),(33,140192094945305),(34,122060287901856),(40,54503702640835042062978554688285376516),(41,9740205143287027277828),(42,10330573032681254363144),(43,974901),(44,7231884871552765927557),(46,119989614136321549866778630),(48,136355348431021),(51,140202431144126),(54,163421989087109479419942584324),(57,14228562004),(58,9887797135016103903245),(59,279253417023684628),(63,2843682608813528289531340264212527781570486292),(64,27808540860944495893979165),(65,4381530368342878032642343640907921),(66,105564995944616),(67,9408839397669856608409),(68,14362927207),(70,140200551833744),(72,49183545469678380495379195807093956631),(74,14457078617451429223563482547464863750),(75,2040023),(77,9408681751889541537939),(78,26599578012717786016718868),(80,765115255892615370460296044594),(81,1053962173263577112),(82,12819243169),(83,122060556402833),(86,7464243680950011142627149562306599),(87,124824616366432827151122451),(89,89464348029142593159110664),(90,1387164214258737197),(92,5050849884961114803738298037739623),(98,136902083149888),(102,1933525),(103,1067472971876597804),(105,1069613443239994649591306444870),(108,262470492258837264976979705860),(109,1116981778567078037),(110,101167217713299),(111,1117009816449130645),(112,11437445232199628939305),(113,959379432719794325),(114,614073876050703118438101033096),(119,8412580083309285474341),(120,1825605051164074658084741137432582),(121,534854781291855219797137703048),(124,1204362756497131427831292435307499367887478790),(125,77078208442868198284910744),(127,136900741070892),(133,12482699315),(135,1116993324512911400),(138,10920981453922304860198),(139,7933050311282644942999),(140,963857191877664914),(141,963870386419851410),(144,279804977465557526442846486548),(145,89464680084046718611824678),(146,1810651),(149,1121522215524966502),(151,13134545706773861965860),(154,130307430506668),(158,2150123604822501389363800002658310),(159,2150123604822501335320604474130436),(161,824257699197952052),(162,12953436321),(163,139652205051969),(164,250090487513794652300986621972),(165,990910129817165977),(167,1121482073484525593),(168,279804977465557526443383431188),(170,12618036868861838139465),(171,89464679944432381115793433),(172,96716463925149483340570637),(174,126033542226579852972163091),(175,954868685662224433),(176,1148518521636151449),(177,27808540860944496162414612),(179,1387164214527172653),(182,108203214796076295335501894),(184,16040419431),(185,1933517),(186,1121501872479477824),(187,267426182052135883570458206230),(188,89464311009550906924777497),(189,13134590743870720811049),(190,34155954726156674259066921),(191,1121522215592435814),(192,117658147291287),(193,34154847867463557793947673),(194,34155954888288459867660308),(196,1148524020201087135),(197,100616656592982),(204,11806492730053185740817),(206,13903864545800483934175238),(207,16711884999),(208,10805829789),(209,108206203191135883687157858),(210,10805829785),(211,17114259615),(212,1116981778298609748),(213,10805813401),(214,95668317438109),(215,614075690251206373215461998694),(216,10805780625),(217,12953329817),(218,12953329809),(219,108203214796074094030086185),(220,1810645),(222,2040021),(223,136355147104460),(224,100067035119783),(225,1004420378876240035),(227,89464347821974261319671843),(228,47283362398233),(229,881503981245039526144649830436),(230,89464680084042320296747013),(231,15369789542),(232,117110136447129),(238,15772442726),(239,124258102853734),(241,130857051668582),(243,14564368585),(247,1071980969417031782),(248,131407344418919),(250,1925349),(251,10847144912193109418018),(252,9150409312211687325828),(253,92919941062758),(255,96218610196582),(256,1414184712981143578),(257,15235047526),(258,16711868600),(259,14647039066893768007684),(260,140203773485158),(262,140203772993638),(263,16711630906),(264,118210990497894),(266,125908377215078),(267,15839567974),(271,14094196838),(272,16711606425),(273,136901480063129),(278,8338820134109770432614),(279,139654688333864),(282,90673421170501635002310673),(283,12544200349122673844244),(285,824251650810118246),(289,855784545454309478),(290,16711885013),(291,125907370295398),(292,532372252379549026161985265815),(293,8191327264457543041126),(294,136901614182512),(296,15369535590),(297,15369650278),(298,13134590746069945851940),(299,1148547110884655206),(300,1116992224263086229),(301,3383611),(303,17114521790),(304,100617461899397),(310,140203504681062),(311,130857252995174),(316,136353804116071),(318,69218825493253562442252390),(319,100617461948569),(320,106114751733918),(321,4169428086949274886189),(322,869295894494847109),(323,139653346279526),(325,69218899334274152320532582),(329,130853226438758),(331,17114521663),(333,1802349),(334,529893348694783285178199670809),(336,15369609318),(337,1387141124380196884),(340,131407545745511),(342,103367511432038939214929939),(343,120407396073604),(344,7084410014100092207265),(347,16711885015),(348,124805442584708),(352,534850852541204912977457954969),(353,108312768168068),(356,1148518521636069520),(357,7416419872882147139734),(360,16711884953),(367,7121298997547499782302),(368,128657693245524),(372,99517144965253),(377,16711688345),(381,14610114065644726231046),(383,2292179710789637620596498720129049),(385,11364261822371054673973),(386,107598567364772951415431209),(389,102266795630643),(390,140199074471961),(391,1148520721598988442),(406,1876173),(410,14610105065593773359110),(411,77077101647232624972185752),(413,140202431086752),(414,995414278663643334),(425,16711885001),(426,2040009),(427,107598567364772951415496749),(429,14564368537),(430,14967087321),(431,1810589),(433,6896281737245131670415812564598804),(437,1603340847951945795),(438,14832803997),(439,14027432137),(440,30529029805961730265759748),(441,1810637),(442,99139628415845147576139784),(443,972894631460708512),(444,17114587351),(446,17114587355),(448,17114587295),(449,1053968221517545556),(452,9187509989582472282214),(453,14967087313),(454,11953940565911115702276),(456,14967087265),(457,990909029500002437),(458,14027399313),(459,1053968221517553861),(460,90673605782061409068417053),(461,954875284611965060),(462,14966988961),(463,14027432081),(466,14564270233),(467,14564384969),(468,14564384921),(469,14564384981),(470,14362935495),(471,14832853205),(472,120960776274080),(477,122060556402896),(478,102762089251004095609864201),(480,122060556402848),(482,122060556337312),(483,14831747100),(485,990906280721260697),(488,17114710231),(492,16711590041),(493,106114550341776),(494,1148536116573946009),(495,864785696656367660),(497,1148536666665304214),(499,7822239228150562594837),(500,990910679237533881),(502,267918462341896254607282741564641295166592598656925716),(503,49849214274198931265674694322282496021),(504,21762362033678585266511876),(507,1396146124611698710),(508,16711491737),(509,1148554808607260870),(510,1031444175731179717),(511,31133492715769044853112836),(512,1783450743219552262),(513,1783483732595408962),(514,1751925545827958790),(515,114912656949392),(516,1841997538375368710),(517,1769972933713297474),(518,15705260236),(521,1337601528479195177),(522,1513254010118275088),(523,1806001730732261442),(524,7221379649562506696173298448048133),(525,262470491963644309505084358662),(526,192420910940190),(530,215421515808933400127878594564),(531,32039744327097051387052036),(533,51509349569727833335590680667038547972),(536,990909029164441747),(538,180759195041015678651917811721),(540,981902380739747986),(547,61151911447828160451754000649919266862),(548,136902083264576),(549,7416419872882147139732),(550,14295441555),(551,977396031795962000),(552,534855084593347405261384892568),(557,990910678767501457),(558,999917878022185105),(560,1022571721747150195846537592854),(563,8818408463377465000097),(564,864793395117391917),(567,11678261401),(569,963831899821252679),(576,15369674957),(595,12544213862120780636180),(600,1022641234502095135462077472788),(601,855785096552505513),(651,125908310098083),(659,1603406818917769252),(661,15772459204),(662,136903694672025),(670,10330573032681254363156),(716,122060489269402),(723,279805582444985181619504750612),(732,1071986469458714794),(734,4538385488073688784932),(742,15790962431127678763058),(748,1387164214124453908),(756,1801507478027583546),(764,207996898847158477818741964804),(766,14499438098204019703812),(768,14647012050793696116740),(770,982954919705807997295122317321),(773,3449141),(775,3481897),(776,3514653),(777,3547417),(781,16643424284),(782,3318025),(788,129660319644891343849947155),(790,127242468005662085500534803),(792,130568489947322884614144026),(794,67103352950434546077606071),(795,3481929),(796,3481959),(797,1387155418165714973),(801,2048741269480400219812491260272662),(802,3514649),(803,2080984),(809,1396149973036736550),(810,3481969),(815,3449129),(816,2531625),(818,3547433),(819,3416365),(821,3481901),(822,3547437),(823,3514697),(829,3547445),(832,2941239),(846,13134568225872584024105),(847,3547457),(850,3252549),(851,17113669727),(854,77077839602563417458041015),(856,3514711),(859,140202632290487),(865,12147228700),(870,3514709),(872,3383639),(877,89464311009550906924777508),(878,12544182333623511719955),(888,3416421),(889,3449189),(893,3383655),(896,255044061096568090691623116841),(901,1053962173800874068),(904,136350314676356),(906,15237560108916392214578),(909,12617996332616766644249),(910,31132238197548901095252000),(912,2398342472200383283220),(914,8412471988114417819676),(919,7221072669752793914039013596741668),(924,2287643992258494275606),(936,102762421305909871135760404),(938,89464237222574612355031048),(946,1031444725688344777),(971,13134568226422339739683),(979,900812292034994279),(991,16711852233),(997,1387164214258737193),(1008,986407079945846932),(1041,14496923692),(1061,990910679707459780),(1064,1523770),(1070,3726625148993387438105),(1079,16711688375),(1083,864785694038827049),(1085,89464347821972611783745544),(1087,15167840403),(1111,13134568225872584286281),(1113,103366957998189880329822233),(1115,3210116308882340356121),(1144,968378385771700377),(1145,108203030288100962167349295),(1147,3416373),(1150,864796144299327633),(1152,3416405),(1155,11437661434119002185778),(1157,3481957),(1158,2924853),(1160,102762421305909871135793181),(1161,1053962173263970376),(1162,17114710079),(1164,3383607),(1167,16711590057),(1168,15168397459),(1169,16711606453),(1172,169328750534676),(1174,841825826218405933858657837069),(1176,1387137825644060713),(1177,125358554259588),(1179,30528587061584316315639828),(1180,2292130184724847454198364400459796),(1181,3210116305033915211784),(1182,999917878962200774),(1184,111228886652535932946546736),(1190,15839486165),(1191,16711868629),(1194,250085953230210760012963512345),(1196,255046175757377598275650396196),(1197,136903694672053),(1199,101716168220736),(1201,101716168220724),(1204,12544240881519320178708),(1211,1387155418165714969),(1212,257522057164172478927826354196),(1217,11806208973589176516640),(1218,1286202),(1221,1679557),(1224,893021),(1230,963853888845930520),(1232,32644797613767974376046633),(1237,1148520721666203798),(1240,196266382737444),(1241,1387164214527172649),(1245,169328750534692),(1248,990912329042010308),(1251,125909249728645),(1259,1396215947962236935),(1260,11437445230550093021225),(1261,968375087236694169),(1262,102762421292397422382063641),(1264,1387141124380270633),(1267,125909249630341),(1274,1387155418031357981),(1276,139654688612505),(1278,126941380519152061321445424),(1279,954846687443263509),(1281,16711753881),(1282,89464347776934416151093256),(1283,107598567396306945705582628),(1285,26599504347338682325344261),(1286,11400511223751936237593),(1287,10920940892388331905032),(1289,16711688373),(1290,564565343267803087557919940633),(1293,16711868617),(1296,11437373172956055093273),(1299,11363649243207575085076),(1303,267426484283635823224025587732),(1314,84628054247692739853574152),(1315,84628054391824420939399176),(1319,103367511405016791560798230),(1322,5756068744873541566485),(1323,1387138925357015081),(1324,1053962173935091798),(1325,257507548283359593711190442004),(1327,116553870049308),(1329,272378244514438206082985115689),(1334,8191327264457341984921),(1336,107605761626497342771732516),(1339,89464348029139843910148101),(1341,1121490869510651948),(1342,75263602129241704745992344),(1344,1148520721598955670),(1347,1482810),(1352,17114579007),(1356,136901480063124),(1358,886442141503232741825787453510),(1359,140203504681135),(1360,4169428086949006385193),(1364,8412706208291128754376),(1369,860287594587676818),(1372,17114194087),(1374,15772459228),(1377,89464679944441726964629529),(1378,119988322805682997972582406),(1380,84931392655893696445202454),(1381,15369650339),(1385,963870386419851413),(1387,4381530368342877992108847482986632),(1388,7969822186295729070103),(1390,812122821726039217393512292360),(1392,2190757759251544686370865824809028),(1395,89464680070535919931039782),(1396,16711606441),(1400,3800421132487614603289),(1402,16711688361),(1404,107598382910851808959569961),(1406,869299193969451174),(1407,7221379650771543236786418746949652),(1409,136355348521178),(1411,84628054328772927114387461),(1414,108203214796077944535818278),(1421,13134590743870720876589),(1425,846828060246132089979331461142),(1428,140203705983159),(1431,224306748145694),(1437,125357748199465),(1440,11437373172956055117849),(1442,1071980970491044006),(1443,1396170314471628838),(1445,495231025565569714135125794841),(1447,15975348768584749072392),(1455,4169428086949006450733),(1458,90673421260580225223573545),(1461,26296534919090384597655577),(1464,11437445230550092947478),(1466,1387137825308483604),(1475,107598567396306946577735716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455115 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc09689ab0649 0x2ec07480db0352 0x2401d88ef05ba 0xcec0df407f8316) (w 0xbc295809f00f2 0x108406b844306f6 0xa4428885cc805f 0x186420585fd0952)) (q (w 0x1b741df80510822 0x1ed402c837b087e 0x222458d88e1005e 0x9e400c87d90ece) (w 0x10842ac83a308ae 0x18e40b682e90286 0x1ac448086f10c6e 0x230c52786d30daa))) (q (q (w 0x4c423a835b01ee 0xb7408e807f0272 0x9e402d87f911de 0x15640c583a308ae) (w 0x1f64087802d113e 0x1f6402d823b0362 0x663ec88ef0592 0xb7404d81f9006d)) (q (w 0x374388402d91de 0x584477402f85ba 0x4340728324806f 0xb7401b8711005e) (w 0xb447782c900be 0x43c3ec80190076 0xb620789fc8033 0x23ba00cc01911d5)))) (q (q (q (w 0x242c57f402f8086 0xde33c86770d9a 0x12028c33f11dd 0xbc3c840058756) (w 0x23ba00cc86b0032 0x6414082d70312 0x6d41b4402f8fb2 0x640288afc80b3)) (q (w 0xf6c1b440518fb2 0x23bc19f805980b2 0x6402881fd05ae 0x1fea00cc7d9005e) (w 0xbd43f18773061a 0xbe3fc85dd15ea 0x2702028c1b91551 0xb442ed405b899a))) (q (q (w 0x1fe3b987f900f3 0x4743fc83df01fd 0x914145409b80fe 0x115c1d98af10bb6) (w 0x544ee409f8416 0x19ec4bb87dc802b 0x22cc3dc86d9123e 0xadc3f7807f15e2)) (q (w 0x9143f683530fd2 0xd4453d87f91046 0x1f7206dc7f90136 0x1fa43f9885d1426) (w 0xbc3dc807f06aa 0x208c12287ed0136 0xb6c13e407f8ff2 0x67c122807f0bba))))) (q (q (q (q (w 0x36c01783551046 0xfda017c7f90136 0xe94160407f83da 0x7600e83d68137) (w 0xad206dc0ed08a9 0xcbc5a340dd8662 0x1bec48c88f303e6 0x3fe0f3876481cb)) (q (w 0x177a086c019106d 0x11bc1d8410f848a 0x50e0d081ac825b 0x58621184c1087d) (w 0x17620c4c24d0bb9 0xc6c017418b8192 0x6a618a802e8343 0x6b6065831d0f31))) (q (q (w 0x242c3dd83050341 0x6b43a886cb15ea 0x1084168877508ea 0x91440682b7101e) (w 0xaf412b41ad8bb6 0x6f440641b184da 0x1e43ba81b58002 0x17d20d6c1ad1002)) (q (w 0xdf41d780a7011a 0x1b445918460814f 0x4a62e981290c7a 0x1eea0dac1b51001) (w 0x7ce1558af5013e 0x205c0f981ad1025 0x203c1a98807036a 0x21bc3fe41ad856e)))) (q (q (q (w 0x6b62ed81b5035a 0x6b60d680790ee9 0x1b4437d8a9d02a9 0x2d1a0dac5d30746) (w 0x150429f8591122a 0x7ce2ea89190df6 0x7e6241842d08a1 0xde449e83c90775)) (q (w 0x20620fec1b91096 0x5d43bd423b835a 0x95e0218770849b 0x1e2a101c2030571) (w 0xd5459d426d8002 0x23aa13ec8e104f3 0x9e613e856104f2 0x6fa13ec19f0bb5))) (q (q (w 0x21a145c12506e6 0x794123408786f2 0x2a441a382a90ca6 0x28c1be85f50be2) (w 0x8dc25f85ed0b12 0xd4c0cf87870f02 0x19e448c86cd012e 0x176c06b863b0ce2)) (q (w 0x247c0d68ae90eee 0xd1403380fa833f 0x1624051819f05ee 0x1e1418883130bda) (w 0xbdc04b80fa80cf 0x3ee1a885dd0626 0x10840cfc0970f0d 0x3ec57487770102)))))) (q (q (q (q (q (w 0x6b425f85db08ea 0x7d42ee80670626 0xc443bd40678f0a 0xba033c76f00ce) (w 0x23dc52b4081863e 0x7b42ad81230cba 0x1dbc4ff812081f7 0xc643ba831d03c2)) (q (w 0xd4c3c0878f0f0a 0x176c12282b70f0e 0x3ec3b841f58342 0xb6c17887770712) (w 0xbc2ed82450f1e 0x1e2c18c87750636 0xc9207dc5dd03ea 0x8cc07d879300ce))) (q (q (w 0x5443c540678532 0x1e3c0a989ff00ce 0x24340b340678876 0xaf447e415186ae) (w 0x73c1e281df080e 0x99c0f881430bba 0x28c1be85f50be2 0x5443c58abd0b12)) (q (w 0xd7c18b85ed0ef2 0x115c1d680670ede 0x3ec3c983b30f1e 0xc841f74067833e) (w 0x1bdc33686cd087e 0x75c18281210df2 0x108423b891f0ee2 0xdfc2bf80970f0e)))) (q (q (q (w 0x3ec3bd82770f16 0x28e03387750f1e 0x50e2ee82d50711 0xe8c38086a714c5) (w 0x61c08b419f88ee 0xde412f83fb08e2 0xca40cf8787056e 0xfc4918777052a)) (q (w 0x1dc43bc85650286 0x1dd4051891f0626 0x1e4c3c783b300ce 0x19e21d80fb0ef6) (w 0x19e03383550f01 0x19e03381bd0f09 0x1102051c63504bd 0x176c23a82b7133a))) (q (q (w 0x1e1449486790d9a 0x17b406689ff097e 0x162c3ba876f0ef2 0xbc18f8323062a) (w 0x19c0d440fb80ce 0xd7c52a8162822f 0xdc4944163897e 0x15dc191876f13fe)) (q (w 0x19c01781630bda 0xdfc23a81170ef2 0x1e3c1a987810abe 0x1e1415b87870842) (w 0xde07d878b048a 0x176a033c0670101 0xde0338775006e 0xde435b40678f22))))) (q (q (q (q (w 0x45e1be86b681f7 0x24ca0b1c57f0035 0x1cc406419f871e 0x4dc058813883eb) (w 0x4de14b89d88163 0x1141e083f3080d 0x624475424785a2 0xa4622783c48313)) (q (w 0x63c1998a0b07e1 0x274009893b032a 0x4e21080cb052a 0x11204ec26703e1) (w 0x304522418f880e 0x180402a84008183 0x7545b8827304d6 0xf4048817910f6))) (q (q (w 0x281202ac1ed009e 0x162c01740498092 0x5e62c6802e8123 0xa220cac2330461) (w 0xc8c01741d58466 0x9ae119858e8463 0x1ea139c587005d 0x8fc017407b8466)) (q (w 0x906120802e847f 0x212144c23310ed 0x18401740858466 0x18611980ee805f) (w 0x4d2077c23302bd 0x6f40a341358466 0x8ce136886482bf 0x9b63d2829d0edd)))) (q (q (q (w 0x1f5a119c2331179 0x108400a42978312 0xb4401b401588f6 0x104c10c40378bb6) (w 0x2aa14ec1d304e2 0x42406e401d803a 0x256068809481bb 0x238c450801511a1)) (q (w 0x2bc445041099072 0x25da15cc8390fb6 0xdec1ba42c1941a 0xc341fc876e8593) (w 0xb7657a879f0f6e 0x9d44f086610ea9 0x1ecc188820f0342 0x1ebc3d282dd0f2a))) (q (q (w 0x1ea404a87aa85d3 0x1dbc39887bf1436 0x2541bc826c812b 0xd443cd82dd0f2a) (w 0xc4410783610bea 0x1edc16e829905ee 0x7e419b83fc812b 0x9b401f8483085a)) (q (w 0x1ecc55087af0f7e 0x2043cd82dd0f2a 0xb9c3cf80010f52 0x1edc3b78095035a) (w 0xe240bf8250812b 0xd8a04ac09505ba 0x95421084790a7a 0x242c3d58b410e36))))))) (q (q (q (q (q (q (w 0x246436886450d9a 0x19c433c86771436 0x1c9442e8a270f4a 0x1e7c17381ad01a2) (w 0x1e6c3b787a10002 0x1ecc04a87af0ac2 0xba2068c2dd0f2a 0x1e543df87a5009e)) (q (w 0x2540d682f705ba 0xb743b780d10f52 0xf1c153845482ff 0x1bc4294837b048a) (w 0x15fc0eb81570cba 0x1e940bf808104ea 0x1dbc06887a90f7e 0x1ecc04a87af0ac2))) (q (q (w 0x1c0a04ac2dd0f2a 0x3460db81eb169e 0xf0c1f580230719 0x198c47b866f15ba) (w 0x2b2409340238cba 0x2b1421280bf0852 0x8c5618a0f03b2 0x66c0c984010d4a)) (q (w 0x13c068847b0002 0x1e7a011c27b00ae 0x1dbc04a82db029e 0x99c237409580f2) (w 0x25604a85dc817f 0x15602780c100a9 0x9fc478809b13b5 0x2543da40c185a6)))) (q (q (q (w 0x23bc08e815e812b 0x53e509886c824f 0x23441d682b9050d 0x4740af814e82ff) (w 0xf643c9414f91de 0x2520a7c8ef029e 0x8c404a415f8642 0x9d40e983988327)) (q (w 0x6de4fc852c8337 0x191c4fc8245028d 0x60c450414791de 0x23b40a7881b06aa) (w 0x764168879283b3 0x21b40d082db0bbe 0x51e41c88ef028e 0x51c04a831d10d9))) (q (q (w 0x20e40db88ee828f 0x6dc0938792836f 0x23bc41c822f028e 0x51e1b68094824f) (w 0x64a0dbc3170129 0x16444a041d981ae 0x21b457a88ee83f3 0x6f4477420f8002)) (q (w 0x424107817e845f 0xb441a988c50f26 0x1dac2ed8097045e 0x49c155814f1036) (w 0x39c04a409791de 0x17c058808281cf 0x2c60d580948107 0x4260ed89b10609))))) (q (q (q (q (w 0xf341ea819f0051 0x1f641768256824f 0x177418c87c1012e 0x1f0412b8096829f) (w 0xfd4135417f85ce 0xa24434419f878a 0x1b6c44e420f84e2 0x8be0e9817d03da)) (q (w 0x9b6092837314b1 0x2a143c125037d 0x4f2144c1b906b6 0x4f61838309044e) (w 0x12c2153c1b905c1 0x15ec29142b98196 0x32440642dd8a16 0x46412140cb8196))) (q (q (w 0xd5444a42438022 0x183c03f803d0206 0x2dd433886771232 0xb7a01ec0c903a6) (w 0xd2c54f407f85e2 0xdbc005870a85bf 0xde404b400b8776 0x2272173c46d05c3)) (q (w 0xba6105855d0f4e 0x8f411c807101e1 0x227c2b288ea80e3 0x62e0c5823a81e3) (w 0x1772038c23500e1 0xd1404b40218042 0x10bc1ad87e085db 0x9ec2b0816285eb)))) (q (q (q (w 0xc2618c886482c7 0xa9218ac0c916e9 0x224a18dc2990196 0x19dc3078ac306aa) (w 0x76c11880950636 0x2040d688c104ae 0x25c08e88c3061a 0x41420d4231917a)) (q (w 0x95e03c88c2820b 0x2612118c2310f0a 0x60c00dc0950036 0x157c12b87850086) (w 0x21d40fa83551126 0x15fc1a880ef012e 0x8c445e88c31182 0x97c47e824681df))) (q (q (w 0x1c2e8843906f2 0x63428a852b0736 0x17b44c18125054e 0x5f448c80910d2a) (w 0x4ac18080e1065a 0x1f3413d8a0306a2 0x88441588c107f2 0x8c60fa809701de)) (q (w 0x8c4428817d0351 0x88409587cd1056 0x7d446080ef07f2 0xaac00f8a7c8463) (w 0x2a0200fc78500e6 0xc3c0f881811572 0x2ca412f81710d5a 0xe0c0774073868a)))))) (q (q (q (q (q (w 0x5c604b85f506fa 0x34c0948665004d 0x13c23d83a30046 0x2c1a013c55b04f6) (w 0x23c01380d30c26 0x138c0b882df001e 0x11ec2f985f50b22 0xd5444983a30046)) (q (w 0x23042ad851d0ea6 0x20ac0d388751172 0xc340fa8043003e 0x3bc04b82310f0a) (w 0x2b1449c402786a2 0x23c52f84010192 0x3f4080808d053a 0x1cc4288129004e))) (q (q (w 0x11ec186801f1056 0x15c13d804f01a2 0xd5444983a30046 0x156c077851d0ea6) (w 0xd440fa80431182 0x22e41188785012e 0x28c2ef402390ea 0x8c01f82b706f2)) (q (w 0x10c186801f1056 0xd54118878506a2 0xdf41c1401f812e 0xe2415e81b10bea) (w 0x73c0ef85dd061a 0x25c077801f04fa 0x230c00fc2310f0a 0xd41fb873e8047)))) (q (q (q (w 0x156c10a40278066 0x17b2019c8eb01e2 0x8dc47084bf1606 0x45c46788eb0242) (w 0x19e4366809701f6 0x640e988510546 0x54c14c846901ae 0x23844ac87d8806b)) (q (w 0x40334073906e 0x9cc066408d8046 0x5e426d85ec8147 0xbda051c0a3081a) (w 0x29e122810f014e 0x24404b835111c2 0xc9c1008b8681a3 0x12f42fa88eb0276))) (q (q (w 0x82c217837d014e 0x19c433b825b1216 0xd4406889b303b6 0x82c05184cd0532) (w 0x15dc03380970086 0x34e0d4885081a3 0x28e051894d01a2 0x3460008023023a)) (q (w 0x23aa077c37d012d 0x3c60008023037a 0x3ee00081bd0045 0x172421281410c51) (w 0x93c06c85f9084e 0xb742918797119e 0x84c5b281cb15f2 0x79c0fe8a770092))))) (q (q (q (q (w 0x227c307866b1216 0xc540c186790cee 0x15dc13881d30192 0x8c06680d11112) (w 0x23842b087670002 0x3c404b804301f6 0x222447085610036 0x34413880f101f6)) (q (w 0x8c06685770086 0xb2200dc0970002 0xf0419d845308ea 0x198c0b4816b0cde) (w 0x13c0c18157012a 0x74c4758033113e 0x166407f842f0372 0x161420680a706fa))) (q (q (w 0x9c4066801b0902 0x25c021820b01a2 0xd4408e80010046 0x4dc239401b8532) (w 0xce0f6891903e6 0x19c431d89310325 0x227441a828d0066 0x6f409582e9003e)) (q (w 0xce11080971406 0x10e14f893103b1 0x6a45ba831707cd 0x7c021828d0616) (w 0x107c1de4043837a 0x12604383dd097e 0x5b4527810507fd 0x11dc1d181b5094e)))) (q (q (q (w 0x11c024882d02aa 0x86441081eb009a 0x74c11781230336 0xfc04b805706a2) (w 0x1bec368827b05d2 0x11e06b8919004e 0xf4423882670491 0x8dc416837904be)) (q (w 0x17b442884bf01c2 0x35c02380910352 0x4ac01f801f06a2 0xb4404b8a03037a) (w 0x1b3433889190066 0x19dc335860f0cf2 0x1032023c2210086 0x6ac55e83c106fa))) (q (q (w 0x34a024c32d06be 0x11c412817d01c2 0x19c448c8049012a 0x88416880330086) (w 0x25c0de812b1406 0x37421083ec8067 0x10e0aa84770746 0xde41f18a91120d)) (q (w 0x1bec36680430f9e 0x19c433c89190da2 0xa3404a80d70c76 0x88416887bd0092) (w 0x1f1c01f801f00ae 0xcc14b87a70f86 0x6f40958a0307f2 0x7e00d8067012e)))))))) (q (q (q (q (q (q (q (w 0x36a019c87f0235 0x16142dc404386b6 0x43c12283e8808f 0x17b41b9840c8093) (w 0x8e011885e809b 0x1172027c2eb02fd 0x175c1564087874a 0x34623b8176814f)) (q (w 0x50a04dc2bd0135 0x175c06e40d3923e 0xe000800281b3 0x4a04fc2ab013d) (w 0x11f402a401388f2 0x36e2f7809680ab 0x25a06ec33f012d 0x83404b40e18672))) (q (q (w 0x3ee1a6809681e3 0x25a07ec34b012d 0xd0c04b40ff8682 0x4161a480968203) (w 0x25a08bc59d012d 0xe0404b411d8412 0x4a62fb80968247 0x25a095c5f3012d)) (q (w 0x17c404b41378bea 0x4ee18e8094812f 0x2520a1c35f0129 0x54c0a6409582de) (w 0x1ee0a9807a829b 0x11a207ac15301e9 0x15fc068415382a6 0x4400480f481a3)))) (q (q (q (w 0x47c1e140098172 0x11f41d185a701a2 0x1bdc337837f0ab2 0x812008c57f115e) (w 0x248c40f40b9809e 0x93442a874500aa 0x184c37789190ab2 0x15fc45786f90cca)) (q (w 0x2164434808110ca 0x219400888610172 0x2164040817510d2 0x2dc5594011849a) (w 0x11c409b895b08d6 0x207a02ac2e1056e 0x154430809f1532 0x207a05bc24d02ea))) (q (q (w 0x2dc430809f0012 0x5d421d86c300aa 0x4401f8859049a 0x27409b40098416) (w 0x247c3e04011812e 0x312004c3550012 0x1f04030820f05fe 0x21a4432857f123e)) (q (w 0x34a01fc24d0102 0x2601f80090876 0xe5405540218042 0x156574881e807f) (w 0x21643a280150891 0x17744af877b06aa 0x2004010886500aa 0x217406240558012))))) (q (q (q (q (w 0x2440080550f82 0x2760d1847080c3 0x171c50389910889 0x19dc4bc86cd1216) (w 0x64c3e580d70cf2 0xd5442c837f0212 0x1584110881f051a 0x2440081db10d2)) (q (w 0x1843bd80550f82 0x7bc17083ac8013 0x1560ee811d012e 0x26004802110c9) (w 0x2600481bd0045 0x1152010c47b148d 0x42030c0e7028e 0x26c457c409f81de))) (q (q (w 0xeac17340b783b6 0xc6411d40b9885a 0xf3401483d4818b 0x34606e81368053) (w 0x3d608080ff001d 0x4aa07fc2e1012d 0x1bcc538411f81fa 0xcf401441478c16)) (q (w 0x55606e83688053 0x23ac470855f113d 0x72413b8b6a82af 0xb8409b4169852e) (w 0x5b6091828082d7 0x23820b7c0dd0255 0x43c11941718446 0x238416a835102e2)))) (q (q (q (w 0x5d61ec88e082e3 0x5c44188b6b150d 0x237c13b81750f16 0x23220b8c15f0102) (w 0x5d41198171129e 0x11520b8c8e106a2 0xc22071c1e701c6 0x3bc068417182e2)) (q (w 0x60c57a87d282eb 0x237c3c583551132 0x204c470813b0342 0x5de47082f302e2) (w 0x5320becb4503dd 0x23820a6c3c1034a 0x5c4409801b006e 0x43a01bc17710ca))) (q (q (w 0x3c4237417185e2 0xb5c259814482ef 0x164407f417f81ba 0x68e14680b68303) (w 0x227a0d3c00910d5 0x16440be41ab8442 0xf0420782e10b66 0x1a7428381430762)) (q (w 0x5f62b081db0a46 0x26ec0d8c1b710a1 0x6c20dac1d70cf6 0x6d437c836b02c6) (w 0x15dc0d141638afe 0x8841bf85ed106a 0x50c0b188eb113a 0x68e0af823a82c7)))))) (q (q (q (q (q (w 0x23aa0bec57f02f9 0x7940be81b186aa 0x183c48586550426 0x6dc42881670cee) (w 0x68c0588163074a 0x58e138803703ae 0x15dc428828f016d 0x1841bd80cd036e)) (q (w 0x9e40b1802306b6 0x69c0d180370326 0x18403c87d880c3 0x58e00d823a80c3) (w 0x69c0afc06702be 0x45c08f406180c2 0xf0405f8136822f 0xf3a05fc2e101fe))) (q (q (w 0x264223417d8112 0x1864382805300fa 0x227c06b814880fb 0x281a04cc23b119e) (w 0x15444a826d0536 0x84c00181e506aa 0x1d5c110827b105a 0x5260ed88cf119a)) (q (w 0xf02067c0cf0099 0x6a404b813708ce 0x154067812501de 0x9ec001821303ca) (w 0x8ec0ed889d104a 0x1c8456c89828007 0x20dc17c81a910a2 0x9ec059804106aa)))) (q (q (q (w 0x9c001860b0d32 0x5244b486711232 0x19e436680d71216 0x76c4fa86770c1e) (w 0x9c00181b10476 0x5244b486711232 0x35c33b860f1216 0x76c4fa86790d9a)) (q (w 0x90405540278476 0x45c2ba800f047e 0xe4414381dd023a 0xbc2f683730716) (w 0x3a067c12301de 0x4dc04380f101f6 0x1cba067c0cf012e 0x10406785090112))) (q (q (w 0x884475827b0166 0x5244b480270356 0x9e433b860f1216 0x27d433c86cd01ae) (w 0x18411d803703b6 0x18142004027834e 0x3640f480b7046a 0x2094067c57f051a)) (q (w 0x19c448c8001113a 0x1b3406b89690cd6 0x2cc01882130cf2 0x27d433b860f04e2) (w 0x33c41b411783b6 0x408b835511d6 0x25a433586711232 0x84c33c86cd01ae))))) (q (q (q (q (w 0x183c13880b30062 0x33e0ed89f50cee 0xe1c32c861d00a5 0x1e5c57c824f03ee) (w 0x2c6c2bf8b65046a 0x33c155822111d6 0x9c13880b30426 0x5244b4866b0002)) (q (w 0x9e433b860f1216 0x27d433c86cd01ae 0x18411d803703b6 0xe9404c4027834e) (w 0xdc013847505a2 0x76c4fa402780c2 0x9e013802280a7 0x26622284bf017d))) (q (q (w 0xea41bf85250b8e 0x76c33c86cd01ae 0x33e02986771216 0xdcc09280551225) (w 0x33c00180bf1636 0x2cc018890b0752 0x183c13d8ae703ca 0xe11d80530cee)) (q (w 0xdfc236841f0131 0xb8400181ab0226 0x19e436680d70752 0x5a001c23b00a6) (w 0x2fc09780ff023a 0x76c1d48003113a 0x8ec02986771216 0x92c2ed80728007)))) (q (q (q (w 0xc9c133800f0222 0x76c1d480ff026e 0x5e1708087006e 0xe8428481810a75) (w 0xb840898a6d0496 0x9ec00b40318752 0x1bec00180310362 0x15c02982790ce2)) (q (w 0x69c03080370476 0x24b2001c023004e 0xdfc210812108ee 0x11bc2078044802f) (w 0x4dc2c882670b66 0x233c17083a901fe 0x1b34386823d002e 0x1be437b86f30cda))) (q (q (w 0x5e2bf81d7060a 0x8f417d806f040d 0x1a7c3368359046a 0x504318402784e2) (w 0x17041c2840b0bfa 0x9545c3852900fa 0x1b3c37c87130832 0x8640e381e9004e)) (q (w 0x9c40eb8001022a 0x10aa013caa10afe 0x2e1c1ac85c90322 0x1bc434c82350832) (w 0x197c48c86671202 0xc9c013865b0cba 0x75c04b812b09c6 0x9e210857f04e2))))))) (q (q (q (q (q (q (w 0x17b41d8836f04d5 0x3c408e846f0516 0x1d9c4448aa1004e 0x23ac00b889f074a) (w 0x72013c03704e2 0x11bc01c800f072a 0x116a00ec3a5023e 0x474237800f0516)) (q (w 0x49a018c3a501e2 0x5ec04486f3005a 0x9fc00e85910062 0xf64475857f04e2) (w 0x761d28081006e 0x246433680d900e1 0xa5413886ef0df2 0x18b43458200805b))) (q (q (w 0x10f4300813f020e 0x2e1c2948403070e 0xa54016879704aa 0x130c18988510652) (w 0x7441b80270982 0x1d9c44488cf0842 0x5c44f857f03ae 0xdc040827111d6)) (q (w 0x2a8408e401d87b2 0x2fc07f88370516 0x227c1d2801d0182 0x23ac0428279002e) (w 0x69c030808104e2 0xc1ec80370046 0x69c011800100ce 0x29c1db84648007)))) (q (q (q (w 0x1bac0578141083a 0x10240618429020e 0x2cc10981e9086a 0x1b4414681db00ae) (w 0xdec05b401781b2 0x2144144828f00b6 0xd6c0d4827302f2 0x56200ec0cd0aee)) (q (w 0x19ec09582a5064e 0x2be414486f90ada 0xd6c22a837b1316 0x7411e86990372) (w 0x76c2b081470cd2 0x9e13d80cd0aee 0x2c6c0f282030019 0x19dc307890b0426))) (q (q (w 0x9c05d80eb0bb2 0x7409a8b65044a 0x3342bb81470cd2 0x18411d81db089a) (w 0x9ec01b85610006 0xafc08d400d834e 0xd640c681330272 0x86409183270082)) (q (w 0x1a7c33280970256 0x14a414486f90ada 0x52c021837b1316 0x15fc0dc844d019a) (w 0x3b404082f503ae 0xdc2b0827b001a 0x36001835b034e 0x246430780171139))))) (q (q (q (q (w 0x19c433b8355046a 0xc0c466828d0cd2 0x9c405f8835028e 0x741108577026a) (w 0x9e447581b9019a 0x69c030803703b6 0x1d8c442800306b6 0xf644754017801a)) (q (w 0x3600680170476 0x190a00bc16300cd 0x14467401d88f6 0xc4c4288b6b0e3a) (w 0x9c40cb88370372 0x5c0338081037a 0x69c001800d00c2 0x109405e815c804f))) (q (q (w 0x8ac2fc813f084e 0x14a40e68229044e 0x1bc432f82390396 0x1a5c34c808f0cce) (w 0x3ec1ac8955001e 0x65c08f812b064e 0x15fc2b0827103ae 0x8e41148424805b)) (q (w 0x24e433380c7046a 0x11ec00e865d0656 0x75c0cb8ac312aa 0x90a00ec57f04e2) (w 0x2c071812301b6 0x262c00e889f03ce 0x233c016856d04d6 0x222421d8037000a)))) (q (q (q (w 0x21440dc80250ece 0x1606681350626 0x222407f802d119d 0x10c408c400b8ece) (w 0x99c170898b059a 0x44135808b04ca 0x14005856d0552 0x6e4012843b006e)) (q (w 0x23ac1898851019a 0x9c0408067004a 0x69c0068003002e 0x1e43b8400380c2) (w 0x1f040a781ad0036 0xe00187d90006 0x6e41ad844d0299 0x2e0c382ca800b))) (q (q (w 0x4dc13382b1069e 0x63a006c2e101fe 0xdcc13382b111fa 0xea405f80ff026e) (w 0x98c1a7401185c2 0x17b200ec12b03c6 0x29410d4025833e 0x82c1fc8018804f)) (q (w 0xe9456b82ca805b 0x774026404180ca 0xc9c15981e503c6 0x3bc018802f0256) (w 0x20dc14680570246 0xf02017c0810476 0xc408e81a50516 0xe941fc802f012e)))))) (q (q (q (q (q (w 0x119405683f6805f 0x1741c28107082a 0x108402b85230a42 0x1112021c5530a12) (w 0x1304257816500ea 0x10c2bc857d0836 0x101420086c50c3e 0x184436881990812)) (q (w 0x195448586790d9a 0x24dc30586990cee 0x39448c80d901ae 0x108428487150aa6) (w 0x18ec3388057051a 0x116439085e88087 0x1694260853b082e 0x148422285790afa))) (q (q (w 0x1b3437d80d70886 0x154c33b890b0cf2 0xa3421085090e2a 0x11631d867100ae) (w 0x10c20484ad165d 0x36430586990332 0x1c542a980e51232 0x15c14684210a12)) (q (w 0xf4a021c63b0ce2 0x224021804506f6 0x227c1d28065005e 0x35c0c488cf126e) (w 0x19c448c87671112 0x8ec1fc88370c76 0x19c01681930102 0x154c04e402f8002)))) (q (q (q (w 0x1dc08e80f70a12 0x2fc2c883270516 0xb841d480ff026e 0x18ec33886fb005e) (w 0x15c0c980d7106e 0x624040802d0476 0xdc000806707f2 0xb600181a70046)) (q (w 0x260c11380930339 0x182c34c81b710a2 0xc2017c037016a 0x10e09b812b0246) (w 0x93c0dd810700d9 0x10c19382b3056a 0x227c017806f00d6 0x36411c823d06ae))) (q (q (w 0x19dc48c866b1216 0x2d7c05a828d0ce2 0x15fc000806703c2 0x1d9c4448277006e) (w 0x3541b8402f8bae 0x5844888521020e 0x240437882b512d2 0x108434a86971232)) (q (w 0x11623b837f0bae 0x1084570815b145d 0x712026c47706fe 0x17c09882590386) (w 0x4740198195001e 0x64091801d01e2 0xa2c012401d8416 0x142400e8097023a))))) (q (q (q (q (w 0x15fc0c6804d0a0e 0xc4c0d18963006e 0x20dc467802f0476 0x82c0c4802d0032) (w 0x19c1fc8157113e 0xc0d380230002 0x740228358803b 0xdc2bf889f02ae)) (q (w 0xa540d1876704ee 0x8ec18988510652 0x62401688cf005e 0xfe41058019106e) (w 0x69c011800100ce 0x694005401d8006 0xfe402180970062 0x10c0ff80268017))) (q (q (w 0x96237806507f2 0x1e00380e901e5 0x1041ce817d0049 0xfe410580190246) (w 0x4da012c065074a 0x2c32013c09704ce 0x7942c882bb0d02 0x3dc0c3821d0252)) (q (w 0x11bc00781d50596 0xb40018189006e 0x8c0008067010e 0x940058027034e) (w 0xe9403280071266 0x214414a8329003a 0xbc11d89630626 0xb40c488cf0bae)))) (q (q (q (w 0xfe41058019106e 0x69c011800100ce 0x3400840078006 0x2d7c11d89630626) (w 0x3fc05f828b023a 0x6441b80070752 0xfe40c4820b006e 0x69c011800100ce)) (q (w 0x43a003c02d0006 0x142cc400d809e 0x8ec051828901de 0x2040d4827302f2) (w 0xf02002c0cd0326 0x39c0db80950056 0xd6c22681b90162 0x3c41fa812c8023))) (q (q (w 0x7ec02a81ef04d6 0x173c1bd845501be 0xeb40ab80510a52 0x140668577006e) (w 0x2fc00183f9034e 0x7600381b906b6 0x1c4414981050061 0x54c00e83930086)) (q (w 0x242c11e80690022 0x2d45af86770cd6 0x6e401b823b03c2 0x1413b80cd0aee) (w 0x1c22681a70312 0xc0e8800307f2 0x5a45434011800e 0x19c0af801b0476))))))))) (q (q (q (q (q (q (w 0x14001820b0022 0x5a002c1a7000e 0x1408683f9001a 0x1c0d380030416) (w 0x1f3447b87ca8007 0x165a088b70cfe 0x233a003cb4b0f79 0x3607b81030172)) (q (w 0xc9c070810b1441 0x6fc1ca83768023 0x48c0778145001e 0x4ac09b80f1023a) (w 0x474095401783ce 0x66c115813c803b 0x16f43458669060e 0x8e2bf81d7028e))) (q (q (w 0x1fc1b482ef0f21 0xbbc04140258502 0xcd402e8524804f 0x12c1dc83b50b8e) (w 0x84053845f08c6 0x862eb810308f6 0x4da015c3610005 0x684001402d8246)) (q (w 0xd6c08488c2805f 0x6fc007839f0762 0xa2c09180ef01e2 0x7409b812b113e) (w 0x15fc14689a10086 0x23ac41b823b04ea 0xbcc01780370fb2 0xac018c0030366)))) (q (q (q (w 0xa5a019c00305ca 0xf6064803d030a 0x288416080211125 0x1242bb8a150a4e) (w 0x3c1b9839f0bda 0xd5400e80f1081a 0x48c271816b007a 0x784064812b01de)) (q (w 0x242c33c86450da2 0x19c448c89d70cee 0xdc09d885102ce 0x6b402b83110616) (w 0x209201ec0030632 0x1ef441a83550306 0x4ec17e81ad007a 0xac01980670632))) (q (q (w 0xac09b802f0006 0x230c01a889e8057 0x22401480338476 0xd7401780dd02d6) (w 0xa600180d10716 0x374014801d0515 0xae2014c1b90006 0x19c433c80f90d9a)) (q (w 0x62c13a857f08f2 0x23ac467823b1186 0xd63ec88890ece 0x60c44f4041806e) (w 0x1163ec88eb0476 0x9ac1fa83b103ce 0xa402080cd0ada 0x4ec188836710a2))))) (q (q (q (q (w 0xb3c0b58067005e 0x37416d82d902de 0x472014c0030056 0xae145823b030a) (w 0x8ec41b88b71185 0xb41404041919e 0x230c00a8012805b 0x1d9c467823b106e)) (q (w 0x19c16b82f105c6 0x82c09d885105de 0x5ac18880370052 0x82009c00306c2) (w 0x242c09b889f09c6 0x19dc00b86d10c8a 0xa0c03b86710cf2 0x20dc00680c902ce))) (q (q (w 0x22243b388cf0476 0x2144009801582d6 0xbc09d831106c2 0xbbc17882d700ce) (w 0xdc014818905c6 0xc2c01140138006 0x1d9c475823b04f2 0xdc42887d91112)) (q (w 0x1e003882a802f 0x19c1a98a15000a 0x43c10282f30bbe 0x3741938013006e) (w 0xc6411d80170006 0xc9c188813b0342 0xc07a808f01ba 0xc18c8031000b)))) (q (q (q (w 0xd4c01e8006802f 0x4c01a85df026e 0xc4409d88510342 0xdc11d800502d6) (w 0xc18c801700ce 0x79c1228044800f 0x177c00a88ea8043 0x5c03380070042)) (q (w 0x4ec42881a10026 0xdc00183110632 0x3c40954007800a 0x35c01583ca802f) (w 0x5bc42888c30066 0x8617988eb0476 0x841ad81b90761 0x55412e800f0152))) (q (q (w 0x344091816f0366 0x1f6413c8a5a8043 0x99402c82690bba 0x19c06482c503ca) (w 0x8ec0f0828f0042 0x4ec42881a10026 0x1401b83110632 0x16001800702de)) (q (w 0x112c09182e115a5 0xd5c44f800b0596 0xa8c0c286771216 0x7841fc818901ae) (w 0x9401380f4800f 0x6e41e0812305c2 0x31400388c306b6 0x6cc0d083f90076)))))) (q (q (q (q (q (w 0x19c188813b10a2 0xdc0018013000a 0x2e0168368800f 0xac44f83a70781) (w 0x230c17080ff02a2 0x62411d85dd0082 0x32c18888510342 0x2c19383190276)) (q (w 0x3440b681548043 0x1c01080368047 0xc00980050046 0x20dc00687388043) (w 0x5c409d83270476 0x4c00280230632 0x2c0018021000e 0x2e00280130006))) (q (q (w 0xdc06581850475 0x340b88014801b 0x5140bf8365002e 0x68418888510016) (w 0x62418c813b000e 0xe01b8003000a 0x1600780390155 0x1e0ee811d03c5)) (q (w 0xa005c011119d 0x14bc001400d8a2a 0x4e2c480028023 0xa00ac5850005) (w 0x145c0014017938e 0x8e58180028043 0xa012c3970005 0x94400140278a62)))) (q (q (q (w 0xae10b80028053 0xa016c2a10005 0x9bc001402f839e 0xd64f380028063) (w 0xa01bc2530005 0x34c00140399596 0xf61c480028077 0xa020c0910005)) (q (w 0x11c001401f803e 0xe601c82c28007 0x6e3c8801b10d5 0x26004801f0359) (w 0x9421789210071 0x5c0158029002a 0x8c0154017805e 0x4c00a840c803f))) (q (q (w 0xa6017822c804b 0xa2018c1ff0061 0x3c40184029843e 0x84421980288063) (w 0x74077840c8053 0x18c01f4039826e 0xda01ac03500f6 0xd8414282af086e)) (q (w 0x840088015081a 0x40407a8281006a 0xc401681450072 0x4ec0d08017005e) (w 0x4e0098172802b 0x47400381c10005 0xf040bb80968007 0xa42010c12501de))))) (q (q (q (q (w 0x23f401080b101de 0x21ac01c808d0046 0x50c09d81b70bda 0x4da016c013002e) (w 0x246407780290016 0xc0228671037e 0x6c0d080150c76 0x20dc00b88c30f22)) (q (w 0xe11d802d0026 0x2e1d28021003d 0xc9c1d680a10c75 0x3bc01081370752) (w 0xb400b88c3005e 0x20dc11d828d00ae 0x42001c0030016 0xe01780030046))) (q (q (w 0x3c4203846f0789 0x3bc09b809711fa 0x2c00f8013024a 0xc4c43580010f22) (w 0x5c46180030632 0x2e1cd80268007 0x1b344678237113d 0x19e407f80fb0136)) (q (w 0x24a408e801d000e 0x17b442884bf0516 0x64c00d80d70352 0xc46180410342) (w 0x8a003c0170476 0x6c1d285ed0042 0x5611d813b0286 0xc01581750045)))) (q (q (q (w 0x10c1768152803f 0xc00a801f0036 0x7e200ac0070476 0x19dc04b83c50caa) (w 0x15dc01189e101de 0x2c40db85ed10a2 0x8ec09d81430036 0x6fa00dc8eb04ea)) (q (w 0xbb400e813701de 0x159400d80330026 0x1c4758015113e 0x1e0018019002e) (w 0x98416981af058d 0xc6443580010f22 0xc00380171186 0x3c1ca8004802b))) (q (q (w 0x4c03d800b08de 0x9fc00a80fd010a 0x1e4404082610c36 0xa6418c886b0002) (w 0x230c00c820b000e 0x600b802f0006 0x400480170075 0x177416d803c8007)) (q (w 0xc00b800115ea 0xe006840c8003 0x600083e5013d 0x401280030021) (w 0x26 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h60 h63 h82 h89 h94 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455115 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4019,(R u1 Z5 1),(R u1 Z5 1)⟩,Z952,(R u37 (R u7 Z1971 7) 37),Z3322⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1213,Z2251,Z3577⟩,⟨Z500,Z1447,(R Z2485 u128 128),Z3791⟩,⟨(R u71 Z742 71),Z1727,Z2769,Z3948⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4036,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1020 u82 82) u116 116),(R u57 Z2067 57),Z3373⟩,⟨⟨(R u71 Z365 71),(R Z4113 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1312 u28 28) u58 58),Z2268,Z3620⟩,⟨Z564,(R u126 (R u94 Z1545 94) 126),(R Z2562 u58 58),Z3861⟩,⟨Z788,Z1765,(R Z2855 u120 120),Z3966⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u94 Z1110 94),(R Z2140 u58 58),Z3434⟩,⟨⟨Z444,(R Z4136 u120 120),Z444,Z444⟩,Z1384,Z2336,Z3690⟩,⟨Z606,Z1588,Z2619,Z3906⟩,⟨(R u65 Z849 65),Z1840,(R u57 Z2923 57),Z3984⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,(R u71 Z1171 71),Z2194,Z3512⟩,⟨⟨Z473,(R Z4155 u60 60),Z473,Z473⟩,Z1430,Z2377,Z3745⟩,⟨(R Z673 u30 30),(R u94 Z1633 94),Z2660,Z3930⟩,⟨Z882,(R u101 Z1892 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,(R u101 (R u71 Z1997 71) 101),Z3330⟩,⟨⟨(R u71 Z328 71),(R Z4097 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1232 u120 120),Z2255,Z3591⟩,⟨Z512,(R Z1470 u30 30),(R u57 Z2490 57),Z3825⟩,⟨(R u71 Z749 71),Z1734,(R u126 Z2796 126),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u57 Z2080 57),Z3385⟩,⟨⟨(R u71 Z370 71),(R Z4118 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),(R u37 Z2284 37),Z3644⟩,⟨(R Z571 u28 28),Z1554,(R Z2567 u58 58),Z3875⟩,⟨Z795,Z1791,Z2870,Z3971⟩⟩,⟨⟨⟨Z158,(R Z4058 u48 48),Z158,Z158⟩,(R u7 Z1132 7),Z2145,Z3443⟩,⟨⟨Z452,Z4141,Z452,Z452⟩,(R (R Z1391 u89 89) u123 123),(R u126 Z2358 126),Z3708⟩,⟨(R Z625 u5 5),Z1595,Z2639,Z3914⟩,⟨Z866,Z1845,(R u57 Z2927 57),Z3988⟩⟩,⟨⟨⟨Z247,(R Z4075 u120 120),Z247,Z247⟩,Z1182,Z2203,Z3530⟩,⟨⟨Z480,(R Z4161 u63 63),Z480,Z480⟩,Z1434,Z2411,Z3756⟩,⟨(R u94 Z681 94),(R Z1657 u128 128),(R u37 Z2710 37),(R Z3934 u60 60)⟩,⟨Z922,Z1905,(R (R Z3129 u62 62) u63 63),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4027 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,Z2023,Z3337⟩,⟨⟨(R u7 Z335 7),Z4103,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1244 57),Z2260,Z3610⟩,⟨Z526,(R u126 (R u94 Z1530 94) 126),(R u57 Z2503 57),Z3830⟩,⟨Z761,Z1752,Z2806,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1073 u69 69),(R u121 Z2100 121),Z3397⟩,⟨⟨(R u65 Z415 65),(R Z4126 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1362 u28 28),Z2299,Z3656⟩,⟨Z593,Z1559,(R (R (R Z2591 u82 82) u116 116) u122 122),Z3897⟩,⟨Z802,Z1817,Z2881,Z3975⟩⟩,⟨⟨⟨Z162,(R Z4062 u60 60),Z162,Z162⟩,(R u7 Z1143 7),(R Z2167 u122 122),Z3456⟩,⟨⟨Z456,(R Z4146 u63 63),Z456,Z456⟩,Z1422,Z2366,Z3716⟩,⟨(R Z651 u69 69),Z1606,(R Z2646 u123 123),Z3920⟩,⟨Z873,(R Z1867 u116 116),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z267,Z4080,Z267,Z267⟩,Z1193,(R Z2221 u123 123),Z3563⟩,⟨Z486,Z1438,Z2427,Z3776⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),(R u101 Z2738 101),Z3940⟩,⟨Z932,(R u37 Z1912 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4010 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4031 u60 60),Z35,Z35⟩,(R Z996 u28 28),Z2052,Z3352⟩,⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1288,Z2264,Z3616⟩,⟨Z541,(R u126 (R u94 Z1539 94) 126),(R u121 Z2525 121),Z3840⟩,⟨Z772,Z1758,(R Z2832 u63 63),Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4049 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1098 u30 30),Z2112,Z3408⟩,⟨⟨(R u65 Z431 65),Z4132,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1366 u28 28),(R u101 Z2317 101),Z3663⟩,⟨Z598,Z1583,Z2613,Z3902⟩,⟨(R u1 Z814 1),Z1828,(R u57 Z2919 57),Z3980⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,(R u71 Z1158 71),Z2179,Z3505⟩,⟨⟨Z460,(R (R Z4150 u48 48) u60 60),Z460,Z460⟩,Z1426,(R u126 Z2371 126),Z3724⟩,⟨Z663,(R (R Z1627 u28 28) u30 30),Z2653,Z3924⟩,⟨Z878,(R u37 Z1873 37),(R (R Z3024 u60 60) u63 63),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z286,Z4087,Z286,Z286⟩,Z1199,Z2227,Z3569⟩,⟨Z494,Z1442,Z2466,Z3783⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1704 65) 101),Z2754,Z3944⟩,⟨Z945,(R u101 Z1937 101),Z3317,(R Z4014 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z3324⟩,⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1220,Z2252,Z3578⟩,⟨Z503,Z1461,(R Z2486 u128 128),Z3792⟩,⟨(R u71 Z745 71),Z1728,Z2772,Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1022 u82 82) u116 116),(R u57 Z2070 57),Z3380⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1313 u30 30) u58 58),Z2269,Z3632⟩,⟨(R Z567 u28 28),(R u126 (R u94 Z1546 94) 126),(R Z2563 u58 58),Z3866⟩,⟨Z790,Z1773,(R Z2856 u120 120),Z3967⟩⟩,⟨⟨⟨Z155,Z4055,Z155,Z155⟩,(R u94 Z1117 94),(R Z2141 u58 58),Z3436⟩,⟨⟨Z446,(R Z4137 u60 60),Z446,Z446⟩,(R Z1388 u89 89),Z2347,Z3694⟩,⟨Z609,Z1589,Z2620,Z3908⟩,⟨(R u65 Z853 65),Z1842,(R u57 Z2924 57),Z3985⟩⟩,⟨⟨⟨Z186,(R Z4072 u48 48),Z186,Z186⟩,(R u71 Z1172 71),Z2195,Z3514⟩,⟨⟨Z476,(R Z4157 u63 63),Z476,Z476⟩,Z1431,Z2382,Z3746⟩,⟨(R Z675 u30 30),(R u94 Z1634 94),Z2663,(R Z3931 u120 120)⟩,⟨Z884,(R u101 Z1898 101),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u101 (R u71 Z1999 71) 101),Z3333⟩,⟨⟨(R u71 Z330 71),(R Z4098 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1234 u120 120),Z2256,Z3593⟩,⟨Z519,(R Z1472 u30 30),(R u57 Z2493 57),Z3827⟩,⟨(R u71 Z751 71),Z1735,(R u126 Z2797 126),Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,(R u57 Z2083 57),Z3386⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,Z1341,(R u37 Z2285 37),Z3645⟩,⟨(R Z572 u28 28),Z1555,Z2573,Z3881⟩,⟨Z797,Z1799,Z2877,Z3972⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,(R u7 Z1135 7),Z2154,Z3445⟩,⟨⟨Z453,Z4142,Z453,Z453⟩,(R Z1392 u123 123),Z2359,Z3712⟩,⟨Z629,Z1597,(R (R Z2641 u116 116) u123 123),Z3915⟩,⟨Z868,Z1846,(R u57 Z2928 57),Z3989⟩⟩,⟨⟨⟨Z261,(R Z4076 u60 60),Z261,Z261⟩,Z1183,(R Z2217 u123 123),Z3531⟩,⟨⟨Z481,(R (R Z4162 u60 60) u120 120),Z481,Z481⟩,Z1435,Z2414,Z3757⟩,⟨(R u94 Z684 94),(R u37 (R u1 Z1666 1) 37),(R u37 Z2719 37),(R Z3937 u63 63)⟩,⟨Z924,(R u37 Z1906 37),(R u126 (R u94 Z3204 94) 126),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z992 u28 28),Z2030,Z3339⟩,⟨⟨(R u7 Z336 7),Z4105,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1245 57),Z2261,Z3613⟩,⟨Z529,(R u126 (R u94 Z1533 94) 126),(R u121 Z2516 121),Z3832⟩,⟨Z764,Z1753,Z2807,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R u121 Z2102 121),Z3401⟩,⟨⟨(R u65 Z418 65),(R Z4127 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1363 u28 28),(R u101 Z2304 101),Z3658⟩,⟨Z594,Z1564,(R (R Z2592 u82 82) u122 122),Z3898⟩,⟨Z803,Z1818,Z2882,(R Z3976 u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4064 u63 63),Z163,Z163⟩,(R u7 Z1146 7),(R Z2168 u122 122),Z3469⟩,⟨⟨Z457,(R Z4147 u48 48),Z457,Z457⟩,Z1423,(R u126 Z2367 126),Z3718⟩,⟨Z652,Z1614,Z2648,Z3921⟩,⟨Z875,(R Z1868 u116 116),(R u57 Z3013 57),Z3993⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4081,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1194,(R Z2222 u123 123),Z3564⟩,⟨Z487,Z1439,Z2462,Z3778⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3941⟩,⟨Z935,(R u101 Z1933 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4033 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1017 u82 82),Z2055,Z3353⟩,⟨⟨Z360,Z4109,Z360,Z360⟩,(R (R Z1309 u28 28) u30 30),Z2265,Z3617⟩,⟨Z545,(R u126 (R u94 Z1541 94) 126),(R u121 Z2529 121),Z3853⟩,⟨Z775,Z1760,Z2843,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4050,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1100 u30 30),Z2117,Z3427⟩,⟨⟨Z440,(R Z4133 u48 48),Z440,Z440⟩,Z1367,(R u101 Z2320 101),Z3665⟩,⟨Z599,Z1584,Z2615,Z3903⟩,⟨(R u1 Z823 1),Z1830,(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨Z181,Z4068,Z181,Z181⟩,(R u71 Z1163 71),Z2191,Z3508⟩,⟨⟨Z467,(R (R Z4152 u48 48) u63 63),Z467,Z467⟩,Z1427,(R u126 Z2372 126),Z3733⟩,⟨Z665,(R (R Z1628 u28 28) u30 30),Z2654,(R Z3925 u48 48)⟩,⟨Z879,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1200,Z2232,Z3570⟩,⟨Z496,Z1443,Z2470,Z3784⟩,⟨(R u7 Z725 7),Z1712,Z2760,Z3945⟩,⟨Z947,(R u101 Z1938 101),Z3318,(R Z4016 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z3327⟩,⟨⟨(R u71 Z321 71),(R Z4095 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,Z2253,Z3579⟩,⟨Z506,(R Z1468 u30 30),(R Z2487 u128 128),Z3820⟩,⟨(R u71 Z746 71),Z1729,(R u126 Z2784 126),Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u57 Z2074 57),Z3382⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2276,Z3635⟩,⟨(R Z569 u28 28),(R u94 Z1547 94),(R Z2565 u58 58),Z3868⟩,⟨Z791,Z1787,Z2861,Z3968⟩⟩,⟨⟨⟨Z156,Z4056,Z156,Z156⟩,(R Z1125 u82 82),(R Z2142 u58 58),Z3437⟩,⟨⟨Z450,(R Z4139 u63 63),Z450,Z450⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2353 u48 48) u62 62),Z3696⟩,⟨Z615,Z1592,Z2632,Z3909⟩,⟨(R (R Z859 u82 82) u89 89),Z1843,(R u57 Z2925 57),Z3986⟩⟩,⟨⟨⟨Z187,Z4073,Z187,Z187⟩,(R u71 Z1174 71),Z2196,Z3515⟩,⟨⟨Z477,(R Z4158 u120 120),Z477,Z477⟩,Z1432,(R (R Z2406 u48 48) u63 63),Z3752⟩,⟨(R Z677 u30 30),(R u94 Z1635 94),Z2666,(R Z3932 u120 120)⟩,⟨Z917,(R u101 Z1901 101),(R u57 Z3123 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z3334⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4101 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1239 57),Z2257,Z3608⟩,⟨Z522,(R u94 Z1476 94),(R u57 Z2497 57),Z3828⟩,⟨Z758,Z1737,(R u126 Z2799 126),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R u121 Z2093 121),Z3388⟩,⟨⟨(R u1 Z398 1),(R Z4124 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1358,(R u37 Z2290 37),Z3651⟩,⟨Z576,Z1556,(R (R Z2588 u116 116) u122 122),Z3895⟩,⟨Z799,Z1813,Z2879,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,(R u7 Z1137 7),(R Z2164 u122 122),Z3446⟩,⟨⟨Z454,(R Z4143 u120 120),Z454,Z454⟩,(R (R Z1393 u89 89) u123 123),(R u126 Z2361 126),Z3713⟩,⟨(R Z646 u69 69),Z1598,(R (R Z2642 u116 116) u123 123),Z3916⟩,⟨Z869,(R Z1865 u116 116),(R (R u57 Z2929 57) u58 58),Z3990⟩⟩,⟨⟨⟨Z263,(R Z4078 u63 63),Z263,Z263⟩,Z1187,(R Z2219 u123 123),Z3534⟩,⟨⟨Z482,(R (R Z4164 u63 63) u120 120),Z482,Z482⟩,Z1436,Z2418,Z3763⟩,⟨(R u94 Z690 94),(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),(R Z3938 u63 63)⟩,⟨Z926,(R u37 Z1910 37),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z994 u28 28),(R Z2033 u48 48),Z3341⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1248 57),Z2262,Z3614⟩,⟨Z535,(R u126 (R u94 Z1535 94) 126),(R u121 Z2519 121),Z3833⟩,⟨Z769,Z1754,Z2810,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1079,(R u121 Z2106 121),Z3403⟩,⟨⟨(R u65 Z424 65),(R Z4130 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1364 u28 28),(R u101 Z2307 101),Z3660⟩,⟨Z596,Z1565,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3899⟩,⟨Z804,Z1822,Z2883,(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z164,Z4065,Z164,Z164⟩,(R u7 Z1148 7),(R Z2169 u122 122),Z3479⟩,⟨⟨Z458,(R Z4148 u48 48),Z458,Z458⟩,Z1424,Z2368,Z3721⟩,⟨Z654,Z1615,Z2650,Z3922⟩,⟨Z876,(R Z1869 u116 116),(R u57 Z3014 57),Z3994⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4085,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1195,Z2223,Z3566⟩,⟨Z488,Z1440,Z2463,Z3780⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R Z2748 u125 125),Z3942⟩,⟨Z940,(R u101 Z1934 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1018 u82 82) u116 116),(R Z2060 u120 120),Z3357⟩,⟨⟨(R u71 Z362 71),(R Z4110 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2266,Z3618⟩,⟨Z546,(R u126 (R u94 Z1542 94) 126),Z2541,Z3854⟩,⟨(R Z780 u48 48),Z1761,Z2847,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1102 u30 30),Z2135,Z3432⟩,⟨⟨Z441,Z4134,Z441,Z441⟩,Z1372,(R Z2325 u125 125),Z3666⟩,⟨Z602,Z1585,Z2616,Z3904⟩,⟨(R u1 Z830 1),Z1833,(R u57 Z2921 57),Z3982⟩⟩,⟨⟨⟨Z183,Z4069,Z183,Z183⟩,(R u71 Z1165 71),Z2192,Z3509⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,Z1428,(R u126 Z2374 126),Z3741⟩,⟨Z667,(R (R Z1629 u28 28) u30 30),Z2657,(R Z3926 u48 48)⟩,⟨Z880,(R u101 Z1890 101),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4089 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1202,Z2238,Z3572⟩,⟨Z497,Z1444,(R Z2482 u128 128),Z3786⟩,⟨(R u71 Z736 71),Z1723,Z2765,Z3946⟩,⟨Z948,(R u101 Z1939 101),Z3319,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,(R u101 (R u71 Z1988 71) 101),Z3328⟩,⟨⟨(R u71 Z327 71),(R Z4096 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1230 u120 120),Z2254,Z3589⟩,⟨Z509,(R Z1469 u30 30),Z2488,Z3823⟩,⟨(R u71 Z748 71),Z1732,(R u126 Z2788 126),Z3952⟩⟩,⟨⟨⟨Z61,Z4039,Z61,Z61⟩,Z1025,(R u57 Z2076 57),Z3384⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1326 94),(R u37 Z2278 37),Z3641⟩,⟨(R Z570 u28 28),Z1553,(R Z2566 u58 58),Z3870⟩,⟨Z794,Z1788,Z2862,Z3970⟩⟩,⟨⟨⟨Z157,Z4057,Z157,Z157⟩,Z1129,(R Z2143 u58 58),Z3439⟩,⟨⟨Z451,(R Z4140 u48 48),Z451,Z451⟩,(R (R Z1390 u89 89) u123 123),Z2356,Z3707⟩,⟨(R Z621 u5 5),Z1594,Z2633,Z3910⟩,⟨Z865,Z1844,(R u57 Z2926 57),Z3987⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,(R u71 Z1175 71),Z2201,Z3528⟩,⟨⟨Z479,(R Z4159 u60 60),Z479,Z479⟩,Z1433,Z2409,Z3753⟩,⟨(R Z678 u30 30),(R u94 Z1644 94),Z2700,(R Z3933 u60 60)⟩,⟨Z919,(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,Z2011,Z3335⟩,⟨⟨Z334,(R Z4102 u63 63),Z334,Z334⟩,(R u57 Z1242 57),Z2259,Z3609⟩,⟨Z525,(R (R Z1499 u89 89) u125 125),(R u57 Z2499 57),Z3829⟩,⟨Z759,Z1751,(R Z2802 u120 120),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4043 u48 48),(R Z87 u82 82),(R Z87 u82 82)⟩,(R Z1072 u69 69),(R u121 Z2096 121),Z3390⟩,⟨⟨Z410,(R Z4125 u120 120),Z410,Z410⟩,Z1361,(R u37 Z2296 37),Z3652⟩,⟨Z577,Z1558,(R (R (R Z2589 u82 82) u116 116) u122 122),Z3896⟩,⟨Z801,Z1814,Z2880,Z3974⟩⟩,⟨⟨⟨Z161,(R Z4061 u120 120),Z161,Z161⟩,(R u7 Z1141 7),(R Z2166 u122 122),Z3452⟩,⟨⟨Z455,(R Z4144 u60 60),Z455,Z455⟩,Z1421,(R u126 Z2365 126),Z3715⟩,⟨(R Z647 u69 69),Z1600,(R (R Z2644 u116 116) u123 123),Z3917⟩,⟨Z871,Z1866,(R u121 Z2942 121),Z3991⟩⟩,⟨⟨⟨Z264,Z4079,Z264,Z264⟩,Z1191,(R Z2220 u123 123),Z3540⟩,⟨⟨Z484,(R (R Z4166 u60 60) u63 63),Z484,Z484⟩,Z1437,Z2420,Z3775⟩,⟨Z700,(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3939⟩,⟨Z930,(R u37 Z1911 37),Z3257,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4030 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z995 u28 28),Z2048,Z3351⟩,⟨⟨(R u7 Z340 7),(R Z4107 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1254 57),Z2263,Z3615⟩,⟨Z540,(R u126 (R u94 Z1536 94) 126),(R u121 Z2523 121),Z3835⟩,⟨Z770,Z1755,Z2813,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4047 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1097 u30 30),(R u121 Z2109 121),Z3405⟩,⟨⟨(R u65 Z428 65),(R Z4131 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1365 u28 28),(R u101 Z2313 101),Z3661⟩,⟨Z597,(R Z1579 u63 63),Z2594,Z3900⟩,⟨Z805,Z1827,Z2885,(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z178,Z4066,Z178,Z178⟩,Z1151,Z2170,Z3500⟩,⟨⟨Z459,(R (R Z4149 u48 48) u120 120),Z459,Z459⟩,Z1425,(R u126 Z2369 126),Z3722⟩,⟨Z661,Z1616,Z2651,Z3923⟩,⟨Z877,(R Z1870 u116 116),(R u57 Z3015 57),(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z284,Z4086,Z284,Z284⟩,Z1197,Z2225,Z3568⟩,⟨Z493,Z1441,Z2465,Z3782⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1703 65) 101),Z2753,Z3943⟩,⟨Z943,(R u101 Z1936 101),(R (R Z3262 u123 123) u128 128),(R Z4013 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1019 u82 82) u116 116),Z2064,Z3372⟩,⟨⟨(R u71 Z364 71),(R Z4111 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2267,Z3619⟩,⟨Z548,(R u126 (R u94 Z1544 94) 126),Z2560,Z3857⟩,⟨(R Z782 u48 48),Z1763,Z2850,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1104 94),(R Z2138 u58 58),Z3433⟩,⟨⟨Z443,Z4135,Z443,Z443⟩,Z1373,Z2329,Z3670⟩,⟨Z605,Z1586,Z2618,Z3905⟩,⟨Z833,Z1839,(R u57 Z2922 57),Z3983⟩⟩,⟨⟨⟨Z184,Z4070,Z184,Z184⟩,(R u71 Z1167 71),Z2193,Z3510⟩,⟨⟨Z470,(R Z4154 u120 120),Z470,Z470⟩,Z1429,(R u126 Z2375 126),Z3743⟩,⟨Z670,(R (R Z1632 u28 28) u30 30),Z2659,Z3928⟩,⟨Z881,(R u101 Z1891 101),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4090 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1209,Z2250,Z3574⟩,⟨Z499,Z1446,(R Z2484 u128 128),Z3789⟩,⟨(R u71 Z739 71),Z1726,Z2766,Z3947⟩,⟨Z950,(R u37 (R u7 Z1962 7) 37),Z3321,Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
