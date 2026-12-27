import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 1333091880732508196) (lf 138552827412566) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (lf 1387141674136010772) (lf 46734814781461) (lf 15906513073)) (node (node (lf 18143619768341) (lf 1105960) (lf 18143619768341) (lf 18143619768341)) (lf 103916399665309) (lf 68725718605901) (lf 17249050817)) (node (node (lf 10671579287) (lf 16643981336) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 70925010329633) (lf 3391779))) (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 15906611405) (lf 7315677227)) (node (node (lf 1450129) (lf 3473791) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 1761367) (lf 3080313)) (node (node (lf 87421711769747) (lf 15033491552) (lf 87421711769747) (lf 87421711769747)) (lf 34638576148511) (lf 139103322218715) (lf 3326211)) (node (node (lf 1008894837821505680) (lf 12886376500) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1630279) (lf 9445746397716005191888) (lf 3260715))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 16040730831) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 327685) (lf 46732801122323) (lf 46732801122323)) (lf 136902151184567) (lf 123709622509781) (lf 70926889492573)) (node (node (lf 4093911069) (lf 12215001142) (lf 4093911069) (lf 4093911069)) (lf 860289795624386718) (lf 9298154428528259072156) (lf 3326221)) (node (node (lf 55528357437477) (lf 126456051843126) (lf 55528357437477) (lf 55528357437477)) (lf 14027382981) (lf 59930162520133) (lf 3473719))) (node (node (node (lf 1417361) (lf 3457387) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 1712333) (lf 7449927759)) (node (node (lf 47830433718291) (lf 15033171973) (lf 47830433718291) (lf 47830433718291)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 8657952831)) (node (node (lf 8117414157133615939732) (lf 15436226662) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9445602264933595545760) (lf 6376054815) (lf 3227927)) (node (node (lf 30239724216359) (lf 15302393956) (lf 30239724216359) (lf 30239724216359)) (lf 5167996995) (lf 1062977070777794724) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3277139) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (lf 6241787981) (lf 15638257893)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (lf 1387141674136010772) (lf 1531270608053633044) (lf 1153052362330144976)) (node (node (lf 10330320810210796666888) (lf 12214919222) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472885) (lf 53332555767837) (lf 141303956119745)) (node (node (lf 14966579351) (lf 12482723880) (lf 14966579351) (lf 14966579351)) (lf 11953868503918561476612) (lf 106390194929471084095471648) (lf 3227941))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (lf 4094009381) (lf 5436465223) (lf 1630363545496207434)) (node (node (lf 1812111379) (lf 3211649) (lf 1812111379) (lf 1812111379)) (lf 170427993604118) (lf 1540282755446358086) (lf 141303956054201)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 4228309039) (lf 121510733455517) (lf 3482023)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 12027736546106338197510) (lf 9445746397715736690848) (lf 3211569))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 14966972615) (lf 15906676909)) (node (node (lf 46732801187861) (lf 12214255621) (lf 46732801187861) (lf 46732801187861)) (lf 136352328261814) (lf 136904298930391) (lf 1711438235534458972)) (node (node (lf 6241624093) (lf 1573009) (lf 6241624093) (lf 6241624093)) (lf 106115691389105) (lf 53332690034767) (lf 3260687)) (node (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15638143175) (lf 1603340847750594628) (lf 3391803))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 6107603027) (lf 131407076245678)) (node (node (lf 47832446984211) (lf 15435874309) (lf 47832446984211) (lf 47832446984211)) (lf 68723570860085) (lf 12765570287405265141786) (lf 210015311740990)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 4765294659) (lf 123710025195679) (lf 3424537)) (node (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (lf 6107521091) (lf 1612349146651181126) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 10994520702001000833058) (lf 136354475212896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7315628109) (lf 16712016101)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716973625493) (lf 121510599237781) (lf 1153052362061512880)) (node (node (lf 1261025489527668744) (lf 1572999) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100905971869) (lf 68725718556701) (lf 3187075)) (node (node (lf 53328528793625) (lf 14630469672) (lf 53328528793625) (lf 53328528793625)) (lf 14295802051) (lf 141302345490653) (lf 3227943))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (lf 97318390292645) (lf 6375989323) (lf 1630363544824922154)) (node (node (lf 10109185061857406386195) (lf 1089543) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 105015642742935) (lf 12617996332616565440534) (lf 136904768684216)) (node (node (lf 981886983818403986) (lf 16912539772) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405487) (lf 139103322218701) (lf 3178761)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 14430101703) (lf 6778806339) (lf 3391797))) (node (node (node (lf 237585) (lf 3408231) (lf 237585) (lf 237585)) (lf 7449468971) (lf 1712209) (lf 139104127590573)) (node (node (lf 117108525670547) (lf 1572869) (lf 117108525670547) (lf 117108525670547)) (lf 34638710399003) (lf 16711885013) (lf 17249050861)) (node (node (lf 12684861595) (lf 14362484822) (lf 12684861595) (lf 12684861595)) (lf 141300197744817) (lf 6510338127) (lf 3522835)) (node (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (lf 15638143185) (lf 1603340847750348836) (lf 3522875))) (node (node (node (lf 385041) (lf 3473779) (lf 385041) (lf 385041)) (lf 26941189365801) (lf 5839151171) (lf 16040960177)) (node (node (lf 100615985488019) (lf 16912449541) (lf 100615985488019) (lf 100615985488019)) (lf 68723570810909) (lf 1810525) (lf 8658067577)) (node (node (lf 6375596059) (lf 12482723864) (lf 6375596059) (lf 6375596059)) (lf 5033746499) (lf 122610245099679) (lf 3162395)) (node (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (lf 120410282221763) (lf 1612349146650951718) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 102266259726498) (lf 138553766936676) (lf 102266259726498) (lf 102266259726498)) (lf 14027432133) (lf 7449976931)) (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (lf 103366442524820) (lf 120960776315028) (lf 2039929)) (node (node (lf 50031738707987) (lf 14362402902) (lf 50031738707987) (lf 50031738707987)) (lf 9298023808194401632412) (lf 105181121517887267174711324) (lf 3252619)) (node (node (lf 106113677910173) (lf 16643981352) (lf 106113677910173) (lf 106113677910173)) (lf 15369609413) (lf 141302345474265) (lf 3424553))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (lf 12685025453) (lf 7449862223) (lf 7315693613)) (node (node (lf 84672462880915) (lf 1089553) (lf 84672462880915) (lf 84672462880915)) (lf 855785096552431766) (lf 122060287959190) (lf 2072763)) (node (node (lf 1946378261) (lf 1187880) (lf 1946378261) (lf 1946378261)) (lf 105015911309471) (lf 9298167940976811344076) (lf 3195149)) (node (node (lf 29139809902627) (lf 117659958689846) (lf 29139809902627) (lf 29139809902627)) (lf 127007486173379) (lf 6913024035) (lf 3522869))) (node (node (node (lf 368645) (lf 3539303) (lf 368645) (lf 368645)) (lf 11879702699) (lf 15101206735) (lf 7449927759)) (node (node (lf 954848892909928580) (lf 14362001413) (lf 954848892909928580) (lf 954848892909928580)) (lf 1414164371881811994) (lf 52233044189259) (lf 141304224653533)) (node (node (lf 14832378013) (lf 15033573472) (lf 14832378013) (lf 14832378013)) (lf 106115288670369) (lf 52232909938719) (lf 3277077)) (node (node (lf 1026919682161262724) (lf 14228652116) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1044953874094915720) (lf 129757943210180) (lf 3211583))) (node (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (lf 12953460909) (lf 102157552558725185994768402) (lf 16040730801)) (node (node (lf 819742003734659206) (lf 1187975) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557187757) (lf 53332555816989) (lf 1729453183732744288)) (node (node (lf 10805829787) (lf 14630469656) (lf 10805829787) (lf 10805829787)) (lf 13356277955) (lf 1008928926440472734) (lf 3522845)) (node (node (lf 1035923583015338118) (lf 123159664394326) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119860459299010) (lf 130857454854342) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 123159932829786) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 6241755211) (lf 130857387475110)) (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (lf 169328817643556) (lf 51132995510293) (lf 17248886993)) (node (node (lf 13745439023113) (lf 12080021511) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021045) (lf 68725718605853) (lf 141304224555201)) (node (node (lf 12819095707) (lf 16912449560) (lf 12819095707) (lf 12819095707)) (lf 46734412128323) (lf 53332555735073) (lf 3457315))) (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 8707854109071898132676) (lf 7315480619)) (node (node (lf 1712273) (lf 3506559) (lf 1712273) (lf 1712273)) (lf 34638307581975) (lf 52232641470535) (lf 25233981561)) (node (node (lf 102815008792731) (lf 15301640199) (lf 102815008792731) (lf 102815008792731)) (lf 4228341815) (lf 123709890977949) (lf 3350935)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (lf 56630687883331) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 13893198023) (lf 13429788191944442740780)) (node (node (lf 29139004497941) (lf 1089576) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184565) (lf 14564384981) (lf 70926889492541)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 106115691421873) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 55528894308389) (lf 136351656640566) (lf 55528894308389) (lf 55528894308389)) (lf 14564253893) (lf 59930162520101) (lf 3506487))) (node (node (node (lf 1679505) (lf 3506539) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 15101206733) (lf 7449927727)) (node (node (lf 30238650343447) (lf 15033475168) (lf 30238650343447) (lf 30238650343447)) (lf 1548349) (lf 12765570287955625000986) (lf 8657821759)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 3277079)) (node (node (lf 56628003282983) (lf 15436611686) (lf 56628003282983) (lf 56628003282983)) (lf 6107537483) (lf 1892455) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 138553095848026) (lf 3959791659) (lf 3959791659)) (lf 7315529805) (lf 16712016103)) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 1387141674136010772) (lf 12544200348022960848916) (lf 1153052362330144944)) (node (node (lf 1261025489527685140) (lf 12482723847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139101174472877) (lf 68725987057741) (lf 17248821441)) (node (node (lf 14966841503) (lf 1572904) (lf 14966841503) (lf 14966841503)) (lf 11953940561512599404548) (lf 12987084341976450596896) (lf 3309861))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (lf 7315234853) (lf 6376005711) (lf 1630363545496207402)) (node (node (lf 5570207763) (lf 3309953) (lf 5570207763) (lf 5570207763)) (lf 1396149973036613654) (lf 1540282755446358038) (lf 140754200363224)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 4228309023) (lf 123709890928845) (lf 3514795)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 13893165251) (lf 9445746396616225063072) (lf 3260721))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 16040714439) (lf 16980484301)) (node (node (lf 83417800140907063963435012) (lf 12214902838) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136352328261812) (lf 16711885015) (lf 1711438235534458940)) (node (node (lf 85837127663781805736280084) (lf 14227767313) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691389089) (lf 6510338139) (lf 3293455)) (node (node (lf 88255274414894044026257412) (lf 117660227125306) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14564335813) (lf 1603340847750594596) (lf 3440955))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 5704933443) (lf 16040960233)) (node (node (lf 47832447049751) (lf 15436128358) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860077) (lf 14967087323) (lf 210015311609918)) (node (node (lf 6375612447) (lf 327704) (lf 6375612447) (lf 6375612447)) (lf 5033730115) (lf 123710025162959) (lf 3473689)) (node (node (lf 88859811120685952419553286) (lf 119860995244116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12175256455500821782594) (lf 1612349146651181094) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 96218878664867) (lf 138553498501216) (lf 96218878664867) (lf 96218878664867)) (lf 100344827939109294114947140) (lf 1908965)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 119311307415701) (lf 1153051262549885104)) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 3195139)) (node (node (lf 53328528777241) (lf 15033172008) (lf 53328528777241) (lf 53328528777241)) (lf 15369543875) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (lf 11611234469) (lf 7449731147) (lf 1941613)) (node (node (lf 10134659219) (lf 1106053) (lf 10134659219) (lf 10134659219)) (lf 104465954168998) (lf 122610110881943) (lf 1153058409375531192)) (node (node (lf 981886983952621714) (lf 196625) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405471) (lf 139103322218653) (lf 3211529)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (lf 15503843527) (lf 6778806307) (lf 3424565))) (node (node (node (lf 368657) (lf 3424615) (lf 368657) (lf 368657)) (lf 4228243495) (lf 1513254010252525584) (lf 1135037413527748780)) (node (node (lf 117110136283283) (lf 1572997) (lf 117110136283283) (lf 117110136283283)) (lf 33539064422427) (lf 16711950553) (lf 16980484317)) (node (node (lf 14832345243) (lf 14630469649) (lf 14832345243) (lf 14832345243)) (lf 106115557171377) (lf 6510338079) (lf 3178773)) (node (node (lf 125906229502117) (lf 126456320278586) (lf 125906229502117) (lf 125906229502117)) (lf 1044953874766020804) (lf 130307766132901) (lf 3178813))) (node (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (lf 1369121227842879504) (lf 5839151123) (lf 17248936169)) (node (node (lf 118208171532435) (lf 16912523388) (lf 118208171532435) (lf 118208171532435)) (lf 11658617006051033448476) (lf 53332555817045) (lf 8658067553)) (node (node (lf 4228112407) (lf 1572888) (lf 4228112407) (lf 4228112407)) (lf 5570617411) (lf 1008928926708973774) (lf 3195163)) (node (node (lf 127005875298467) (lf 136353669906516) (lf 127005875298467) (lf 127005875298467)) (lf 120410416439491) (lf 13208364209366475784230) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 15906513101) (lf 7449976907)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (lf 101167217803412) (lf 118761551593620) (lf 25233981561)) (node (node (lf 10404224882845128286226) (lf 14630469639) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9298010295745849426076) (lf 105181121531399715324264476) (lf 3260675)) (node (node (lf 123708011454623) (lf 16912449576) (lf 123708011454623) (lf 123708011454623)) (lf 15369674949) (lf 123709890961569) (lf 3457321))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (lf 15906250925) (lf 100949364644900102929465414) (lf 8389501005)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 104465886920854) (lf 118761685827734) (lf 1794235)) (node (node (lf 4093878299) (lf 12080021521) (lf 4093878299) (lf 4093878299)) (lf 864796144299327662) (lf 8265136760400524181660) (lf 3244301)) (node (node (lf 55528088969251) (lf 119858981978166) (lf 55528088969251) (lf 55528088969251)) (lf 127008023044291) (lf 811075) (lf 3359031))) (node (node (node (lf 630789) (lf 3359083) (lf 630789) (lf 630789)) (lf 11879702695) (lf 1712335) (lf 7449927727)) (node (node (lf 954862087049461892) (lf 14362386518) (lf 954862087049461892) (lf 954862087049461892)) (lf 11584834534455803985946) (lf 52233044189211) (lf 139104127525053)) (node (node (lf 12684861589) (lf 15301640209) (lf 12684861589) (lf 12684861589)) (lf 141300197695665) (lf 6376087631) (lf 3326229)) (node (node (lf 1368103) (lf 14362869846) (lf 1368103) (lf 1368103)) (lf 1044953874766020744) (lf 129757943210148) (lf 3244351))) (node (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (lf 864788446912544912) (lf 1744981) (lf 17248919785)) (node (node (lf 963857191810515078) (lf 196615) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115557187741) (lf 51133398294605) (lf 17249050873)) (node (node (lf 10805829783) (lf 15033171992) (lf 10805829783) (lf 10805829783)) (lf 13624713411) (lf 1004422578034032798) (lf 3178785)) (node (node (lf 8486322024707295297670) (lf 125358687682646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 119860593516738) (lf 130857454854310) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 155655) (lf 155655)) (node (lf 1333091880732508168) (lf 125358956118106) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 7315497035) (lf 15638257893)) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (lf 169328817643540) (lf 1531274456545771588) (lf 17248886961)) (node (node (lf 18143619768329) (lf 12080701492) (lf 18143619768329) (lf 18143619768329)) (lf 106115557138605) (lf 53332555767885) (lf 17249018081)) (node (node (lf 14966579355) (lf 12080021544) (lf 14966579355) (lf 14966579355)) (lf 55531042021443) (lf 12987084341976450695248) (lf 3522851))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1695823) (lf 7449894987)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 170428463505446) (lf 52232641470487) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (lf 4228341807) (lf 121510733455565) (lf 3416479)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (lf 56630687948871) (lf 9445746397716005191840) (lf 3522861))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 14966972619) (lf 16980484325)) (node (node (lf 46731190542357) (lf 12080021509) (lf 46731190542357) (lf 46731190542357)) (lf 105565532897460) (lf 136903762043093) (lf 70926889361469)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 106115691421857) (lf 1826911) (lf 3211535)) (node (node (lf 55528894341157) (lf 138550679928886) (lf 55528894341157) (lf 55528894341157)) (lf 15637995717) (lf 55531981545509) (lf 3522871))) (node (node (node (lf 1286277) (lf 3342701) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 1843409) (lf 16040911055)) (node (node (lf 47830836387863) (lf 15301640197) (lf 47830836387863) (lf 47830836387863)) (lf 33539064504365) (lf 12765570287955624935450) (lf 7449862207)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 9445602264933327044768) (lf 123710025195735) (lf 3375385)) (node (node (lf 56628540153895) (lf 16644571256) (lf 56628540153895) (lf 56628540153895)) (lf 5302214723) (lf 61029808365639) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 125359358771296) (lf 3959808043) (lf 3959808043)) (lf 6241755205) (lf 1908967)) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 1531274456545656852) (lf 1071986469257216176)) (node (node (lf 1261021641035644936) (lf 12483354682) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472861) (lf 68725987057693) (lf 1157563659344150720)) (node (node (lf 8191210140627843104918) (lf 14227767336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953940565910645915652) (lf 12987084341976316379168) (lf 3162407))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (lf 7315365933) (lf 7449747535) (lf 1630363545496010794)) (node (node (lf 1812127763) (lf 57349) (lf 1812127763) (lf 1812127763)) (lf 105015777091751) (lf 1540278906820018198) (lf 140754200363192)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 11732412989545260630046) (lf 139103322218709) (lf 3547567)) (node (node (lf 10699552938607316860963) (lf 126455917625396) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 14430036163) (lf 6913040483) (lf 3309873))) (node (node (node (lf 9740061023700435124228) (lf 3539301) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3154468903) (lf 16040845519) (lf 16980484269)) (node (node (lf 83418980732527781374738436) (lf 12482723845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1531963) (lf 15101272277) (lf 1711438235534327868)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 141300197744825) (lf 6510338135) (lf 3326223)) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 15638077637) (lf 1603336999258325028) (lf 3473723))) (node (node (node (lf 918828892453732484) (lf 3391859) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 5704933395) (lf 17248936173)) (node (node (lf 84023517438318590189256710) (lf 16643981317) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860061) (lf 14967070875) (lf 210014103650366)) (node (node (lf 2080595991) (lf 12080021528) (lf 2080595991) (lf 2080595991)) (lf 5570601027) (lf 123710025162911) (lf 3490073)) (node (node (lf 88859811120685952352403462) (lf 123159530176596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 113813212455107) (lf 13208364209366475784230) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 126459138850916) (lf 102815948431523) (lf 102815948431523)) (lf 14027432139) (lf 16712016101)) (node (node (lf 139273) (lf 3506557) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 121510330671253) (lf 811091)) (node (node (lf 50031738724379) (lf 14228185172) (lf 50031738724379) (lf 50031738724379)) (lf 9298023808194401697964) (lf 105181121531399715726983196) (lf 3219847)) (node (node (lf 10625473221738958618640) (lf 15301640232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 125908377182403) (lf 123710025179297) (lf 3375401))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 6375989319) (lf 8389501029)) (node (node (lf 10403094675) (lf 139269) (lf 10403094675) (lf 10403094675)) (lf 104465954168982) (lf 122609976533143) (lf 1153058409375531192)) (node (node (lf 1286173) (lf 1187864) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 139103053717709) (lf 3227913)) (node (node (lf 93469629776035) (lf 12886392886) (lf 93469629776035) (lf 93469629776035)) (lf 15503909063) (lf 843875) (lf 3473717))) (node (node (node (lf 630801) (lf 3457383) (lf 630801) (lf 630801)) (lf 7449468967) (lf 1513262256791076880) (lf 1957999)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 34638576050203) (lf 1117015867454570708) (lf 16980484285)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 106115557171361) (lf 52232909938767) (lf 3195157)) (node (node (lf 810742502000967812) (lf 136351925076026) (lf 810742502000967812) (lf 810742502000967812)) (lf 972891882010476680) (lf 128108474179749) (lf 3277117))) (node (node (node (lf 253959) (lf 3539315) (lf 253959) (lf 253959)) (lf 106114751783085) (lf 6107586627) (lf 16040927409)) (node (node (lf 118209782145171) (lf 1187847) (lf 118209782145171) (lf 118209782145171)) (lf 11658900734477227884572) (lf 53332555817037) (lf 8658034785)) (node (node (lf 6375596055) (lf 14227767320) (lf 6375596055) (lf 6375596055)) (lf 6644359235) (lf 1008928926708973726) (lf 3244315)) (node (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (lf 113263389532354) (lf 131407277777063) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 14832738501) (lf 7449976875)) (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 120960574849172) (lf 25233981561)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 123709890978005) (lf 3285391)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (lf 125908377247941) (lf 141302345474257) (lf 3506473))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (lf 12684992677) (lf 14027448519) (lf 8389500973)) (node (node (lf 29138736029715) (lf 196613) (lf 29138736029715) (lf 29138736029715)) (lf 106115288719541) (lf 999917878962077846) (lf 16913219770)) (node (node (lf 6241361947) (lf 12080783412) (lf 6241361947) (lf 6241361947)) (lf 864796144299327646) (lf 9298167940976811344028) (lf 3260685)) (node (node (lf 55528894275619) (lf 123157516910646) (lf 55528894275619) (lf 55528894275619)) (lf 127008023109831) (lf 811043) (lf 3408183))) (node (node (node (lf 9887797121271134814212) (lf 3391851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 15101206735) (lf 909391)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 1414163272302936090) (lf 51133398278171) (lf 1153060608667254972)) (node (node (lf 14832345237) (lf 15302008932) (lf 14832345237) (lf 14832345237)) (lf 7121298999747529801888) (lf 6376087583) (lf 3162391)) (node (node (lf 30239321546787) (lf 14631305306) (lf 30239321546787) (lf 30239321546787)) (lf 1044953874766004360) (lf 127558718357668) (lf 3277119))) (node (node (node (lf 9961593105864873607174) (lf 3424633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 51132995625029) (lf 15906709681)) (node (node (lf 963870385950048390) (lf 1105944) (lf 963870385950048390) (lf 963870385950048390)) (lf 139101174472891) (lf 68725718605909) (lf 141304224751809)) (node (node (lf 12819112095) (lf 15301640216) (lf 12819112095) (lf 12819112095)) (lf 13624729795) (lf 1843297) (lf 3211553)) (node (node (lf 22542605918217) (lf 126458199326806) (lf 22542605918217) (lf 22542605918217)) (lf 1679437) (lf 1071984270166769830) (lf 3457359))))) (node (node (node (node (node (lf 286727) (lf 3227987) (lf 286727) (lf 286727)) (node (lf 1333091880732491784) (lf 126458467762266) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5436448837) (lf 136904835916005)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 169328347742228) (lf 1531274456545771540) (lf 15638077617)) (node (node (lf 18143619751945) (lf 12214255623) (lf 18143619751945) (lf 18143619751945)) (lf 106115557138589) (lf 68725987057749) (lf 17249018049)) (node (node (lf 12819095703) (lf 12214255656) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 12987084341976450695200) (lf 3178789))) (node (node (node (lf 73733) (lf 3440987) (lf 73733) (lf 73733)) (lf 7315267629) (lf 5436465227) (lf 7449894955)) (node (node (lf 1543675923) (lf 3178881) (lf 1543675923) (lf 1543675923)) (lf 170428463505430) (lf 47834326425623) (lf 141303956185273)) (node (node (lf 102814874558611) (lf 15435874311) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 139103053766869) (lf 3449251)) (node (node (lf 2885984291) (lf 119858847760436) (lf 2885984291) (lf 2885984291)) (lf 12027664488512300269574) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 16040714443) (lf 15906676941)) (node (node (lf 46732801155093) (lf 12080685108) (lf 46732801155093) (lf 46732801155093)) (lf 136351858475188) (lf 15101272279) (lf 68726792364093)) (node (node (lf 6241361941) (lf 1572881) (lf 6241361941) (lf 6241361941)) (lf 141300197744829) (lf 53332690034775) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 12886425658) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14564335815) (lf 59930162274341) (lf 3359035))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 5839167571) (lf 16040911023)) (node (node (lf 47832447000599) (lf 15301910628) (lf 47832447000599) (lf 47832447000599)) (lf 33539064504349) (lf 12765561280206010400794) (lf 210015311741022)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 9445602263833815416992) (lf 123710025195727) (lf 3408153)) (node (node (lf 56628540137507) (lf 16913006716) (lf 56628540137507) (lf 56628540137507)) (lf 6107553867) (lf 56631493189671) (lf 3227973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3959775267) (lf 126458870415456) (lf 3959775267) (lf 3959775267)) (lf 7315497029) (lf 16712016103)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 121510599237829) (lf 1153052362329948336)) (node (node (lf 1261025489527685128) (lf 1572871) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100905971885) (lf 68725718556749) (lf 3162371)) (node (node (lf 1318945) (lf 14362001448) (lf 1318945) (lf 1318945)) (lf 13758931139) (lf 123710025212121) (lf 3211559))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (lf 90673421238059478307651620) (lf 5302214727) (lf 1630362445313294378)) (node (node (lf 5570224147) (lf 1105925) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 1540282755446259734) (lf 140754200232120)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405495) (lf 123709890928797) (lf 3383707)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 15503777987) (lf 827491) (lf 3375413))) (node (node (node (lf 79174032212100) (lf 3359079) (lf 79174032212100) (lf 79174032212100)) (lf 4228243499) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 12483338298) (lf 99516339626131) (lf 99516339626131)) (lf 34638710399019) (lf 136904298930389) (lf 1711436585126035516)) (node (node (lf 10537361557) (lf 14362001425) (lf 10537361557) (lf 10537361557)) (lf 106115691323553) (lf 53332690001951) (lf 3391763)) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (lf 15638143173) (lf 13134568224772871192612) (lf 3506491))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (lf 1450033) (lf 6107619411) (lf 16040960209)) (node (node (lf 84023517546408279781031942) (lf 16644087928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723570810925) (lf 999920078253801626) (lf 2105473)) (node (node (lf 4228112411) (lf 12214255640) (lf 4228112411) (lf 4228112411)) (lf 6644342851) (lf 122610245099727) (lf 3522841)) (node (node (lf 100617059360931) (lf 125358553464916) (lf 100617059360931) (lf 100617059360931)) (lf 120410416455883) (lf 1612345298024710182) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 95669055742114) (lf 136354743648356) (lf 95669055742114) (lf 95669055742114)) (lf 13758980293) (lf 2040041)) (node (node (lf 270353) (lf 3539325) (lf 270353) (lf 270353)) (lf 103366442524836) (lf 120960776315076) (lf 24831082578)) (node (node (lf 50031738740763) (lf 14362001415) (lf 50031738740763) (lf 50031738740763)) (lf 9298023808194401697948) (lf 105181121531399715726917660) (lf 3227907)) (node (node (lf 10625756950164884652048) (lf 15435874344) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14295867589) (lf 123710025113761) (lf 3408169))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 7449731143) (lf 7315693645)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 101167352037526) (lf 122060287959238) (lf 2072795)) (node (node (lf 2214830107) (lf 327697) (lf 2214830107) (lf 2214830107)) (lf 106115691372703) (lf 139103053717661) (lf 3178765)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 6913024067) (lf 3506485))) (node (node (node (lf 237573) (lf 3506535) (lf 237573) (lf 237573)) (lf 7449600047) (lf 14027448525) (lf 909415)) (node (node (lf 810733704834072708) (lf 14228168788) (lf 810733704834072708) (lf 810733704834072708)) (lf 1414164371881812010) (lf 1794139) (lf 16980353213)) (node (node (lf 12684894365) (lf 15033171985) (lf 12684894365) (lf 12684894365)) (lf 106115557105825) (lf 6376087639) (lf 3227925)) (node (node (lf 1026915284114751620) (lf 138550948364346) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1044949476048404616) (lf 130307497435301) (lf 3162431))) (node (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (lf 12953460911) (lf 6107586579) (lf 17248936145)) (node (node (lf 118209782210711) (lf 1105937) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187765) (lf 68725987057755) (lf 70926889590881)) (node (node (lf 6375858207) (lf 14362001432) (lf 6375858207) (lf 6375858207)) (lf 6644392003) (lf 1008928926708908190) (lf 3277083)) (node (node (lf 819750800901554310) (lf 119861129461846) (lf 819750800901554310) (lf 819750800901554310)) (lf 119860593524939) (lf 131407143297191) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 4094009387) (lf 138555109113976) (lf 4094009387) (lf 4094009387)) (lf 15906480325) (lf 7315677259)) (node (node (lf 1319057) (lf 3441023) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 990910679573102740) (lf 25233981561)) (node (node (lf 10404369013426501156891) (lf 15033171975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638576148527) (lf 123709890977997) (lf 3293443)) (node (node (lf 864779649745649808) (lf 102266661453876) (lf 864779649745649808) (lf 864779649745649808)) (lf 8412670172895966150788) (lf 123709890896033) (lf 3522857))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (lf 15906218149) (lf 14966989007) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 1089560) (lf 46730922074131) (lf 46730922074131)) (lf 136901614297269) (lf 122060220711062) (lf 2072701)) (node (node (lf 2214830101) (lf 12214255633) (lf 2214830101) (lf 2214830101)) (lf 864796144299262110) (lf 9298167940976811278492) (lf 3293453)) (node (node (lf 29140078370853) (lf 125356540198966) (lf 29140078370853) (lf 29140078370853)) (lf 8486466157489704943750) (lf 1876069) (lf 3424567))) (node (node (node (lf 1286289) (lf 3441003) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 15101206733) (lf 909359)) (node (node (lf 30238247673875) (lf 14630821978) (lf 30238247673875) (lf 30238247673875)) (lf 1414164371814563866) (lf 50033349713947) (lf 8657952863)) (node (node (lf 14832607389) (lf 15435874321) (lf 14832607389) (lf 14832607389)) (lf 9445602264933595545776) (lf 6376054863) (lf 3211543)) (node (node (lf 56627600613411) (lf 15033958496) (lf 56627600613411) (lf 56627600613411)) (lf 1663051) (lf 129757741613220) (lf 3350935))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 33538661720085) (lf 51132995624981) (lf 17248919761)) (node (node (lf 963870386419851398) (lf 327687) (lf 963870386419851398) (lf 963870386419851398)) (lf 103916399665325) (lf 51133398294557) (lf 17249050849)) (node (node (lf 14966595743) (lf 15435874328) (lf 14966595743) (lf 14966595743)) (lf 111063963566275) (lf 53332690051105) (lf 3277089)) (node (node (lf 10920688686960707141640) (lf 136353804124246) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5436448843) (lf 127558852591782) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cae54a828696531c94593c87b0d412c960ff88c0963f00ac0138b1f0f612c8e016802916312c86016802b0052009c15f86af099e23542338489101a2c7e3928797163b080c4604b1b8c221aaa58cc46709112bae15f82b48e331ca43cd46518ca201b2118c719063a037457588d10462232458bc2c1056908c6468831d0006063c0b6811300b2015c45a802b0052009c0008230962b141c246423186460ca4466811b0ee21c443d388c10462231414387b10e4a1e5c13981fe84630b0c17b835d05c20a5c1188259162706c410b4aeb95d623b2588c87b161f223c4464b0d89922c2e38486aa960b2b2c3d7471991b22bac476800302da037402b8001115a2bf446480ef0eba1d7c3b087110e2a1c643bd87a70ee61d1c582811c961313143584b0580b2015c45a802b0052009c4608b0511d223440cb854b1612231414387af0f621cbc39288990f2e1bb40ff824b04e52c2645b88af116a00ac01388ad150e2bb40fa8337012210941de807d0976131446a8aa110162034397872511321e5c376824b03fd2c164608059116a00ac01480270bc62c14470854b11a22c2446282870f5e1ec4397872511321e5c37681ff0cc609ca584c2c1115e00945438aed04ce07e400e81af052e0a6c183834701b22c1e26286ae960b00ac014802709922c1446282870f621c943cb8202960b0afc5824aa1805a00a45504b058e0a1aba581c4c50d552c0630586aa95fb2bf44604aff85861ab257ec02b004e080c3ca8afb8e5e1eec1524af989961aaa57bc70711a12bd61528a310f5d2bce392885095d7000c5754af18dea152c3754aef8a8a12e2576c2bd05692bae4608ae98056009c573ca9704052b962b884be95c71c94570c87b0d3d1ee639687b88007000c4604adf861601b256ec87b111e1ec41434adb8e56204a408c84910d2204256cc28715af204c56ac8410f6d2b4e447880c95a3293c3da4acf89922a12566c8791597226c44c4ac58b5a2b12564c5e9158f29d443c4ac5805a00ac2e68ac394b61a8255fc5ad0b992ae63748ab191321cbc553c8790d3d1e4643b879095471bf4547c2c10d590a0655886ac8007076c06e828101ce232400188ed157e0ada3c6cac11189155616b85498e5e1f1a001c02b004e2ae4123828101ce05b445a88ad1546000c54e824702da016402b88b50002205c2aa811d151e1dc2001c24700050a0614081db02da037402b802b004e0004456878d119203bc3ae875f0e221c543b9811b0a9223b454388c515821ec43928797154e081a560c02b00520a1a55dc2c10d5d2a9e0ed8a87118a2af4553872f15760c7415c8abf8582234255ec26f031e0b8c17488d111e20b0437e8366957709bc0c787c705ae0b8c46882c10e0e0d9a541c3b5153d152601580270a92078c5418ab9840e2a5e54b879a956f184c55ac39b07b9152646c81db0a9223a2558c2c315330a1c46247a18c0e1aaa3c6c0dd03b6079447488d90a9300b401580290f1a0ed443d8a9f0e4a2354406884509121a542e68a988503076c12685491562079414042d389a21aaa140c8c902da1e8416980dd05012ace1d284a9087217a2558c54902da09343d082d303b60374545828111912abe40d887f113d0a060158029004e081c3cb879b0e4a1ca43d8888105012a2e0ed80e715152ab61618a938e0e1ab2545c8d911d200ac01382070f361ca4440878c8fdf21dc3f7478d95022a922a4c16d049a1e8416981db01ba015c0008a8b023a15244648a9311b211bc3c68aa715571cbc4358aa98b6a1a5a2aac46f0aaa0e942544aa7805600a43d7887905030a044628a87154b1a844764a89857a2a323c6c24d0007000c45681ed15121e32549c24d000222b425080ef15121d722a4c05702da000412687a11516047416a81db116a22b407381e5152623b42a48aa380fa2a243a14aa188d2122254fc4c30975152607381e503b603742a44a978e52220435046018c8a1b722a4c8d911d20ed42a48601152e2a763978a9b90f21a8254cc8e50c1217fa54bc8990dd915262a28549097a131c4704a958d42296652c87b09527236454088e8952301f43a18a8f8e221e9c1394a8d86120d9a545c24d0ee22a263888a82950f0afc15b4a858e0a1aaa300c6550c1a1802541c7a700b222d41394a81876a29fe30785fe8f43016402b80030002046c108877710ce1e8253ec2e9050529ee378869c94f3079414385ef14ef1ebc53ac89b109d29ce2d685ca94e30e74249829d060e0c140364a6f898a12e2536c36b08020fac1c587f3110e1f8a535c5dd0bb6107c324806c94c3112c5304a6984d619940484a67901a211424485cd017606dc14e4a658de21ba2531c5af0c6a18a242dc89b10b52986135809094bf16bc3184a5d895625ec07389bc94b7211452cc88f10f5295e07580e903cd29564bd80c71351294e15285eb0f831f0442ac86910a9079e0f381e9145328a40074a51870a1722527c729109129360e189929497039c1534a4983ca0a92522ca45102d291e39287b105092916397880a946f003c0e28a36948722243be4a418e8a28fe02e8a3d8e2a1ce251dc70f001d28e60078a3780ba1c3c4438736946b0a94519c8791463226c3dd4a2f8c9a01b2516c3230dd128ae1da84b6945301f438988890e89289e3a2807c944b1b24511c72711212886435889b10f1) (ReplayFast.packedGroup 6 0x4443b5872911821e6c5bb442d8052009c34f887b11061c9439587b10eda04443c6869f11021ca43cd88790e5e22644688057116a00ac01388ad15da0af418e82b70dd61ba45b381db0abe065c3bd87110e8601f41258b2480b308c447688d900b21c7402b88b50052009c00088ad0eba1c943b3887b02221a7c0b386f508591d763d88ac08e3b00ac0148027050e1ec43db87250e561d9c43d8813022208c4476869f01c6037402d8057116a00b401486f10dea065c3be8715105a2cf44748a83157a235202cc23111da016446488d101ba231446c8aed0052009c38e86ef0de21bd459688f111c204440c78a688e3b08c447680591192234406e88c511b22bb418e8057116a00a40138001115a1a7c43c887b11061cbc392872b113220343b686eb022205d457b842d81de065c3ae88870ef510ae215842c80b308c447688c501c62bf446888d900b2015c45a8029004e2cb408888330dea065c3bf871d0f56230458e8ae903c209cc5454833804e00a411888ed11b2037407188d1165a04440c78057116a1a7c43c887b11021cbc3928729113220343cd8b4b0dd21bac21c8af711c2065c3bd87111066158c55088d509822de25a5c02b004e0c741518323119a0bdc1b1826f16492cb63b3876d0e4a1cac40688830d3e1bc437a88f111c20c245a588d515422cb25a5c8b7004a130429684990dba03545174afd95fa236258ac02d00522c525a0c2f7052d2cf64608b1d83ca2ba257ec8d11696009c014823111da1bbc34f88830e561db408888810e521e6c43d8725101a21e4397889901ba00ac57b86eb05462c7257bc02d005215142bf848d11aa130c25c4abd891a2a8428b474d906e1c8e03e87230e992a6617482d88f8f0a043734231804e00a406e8afd01ce232400188d11532044411888c505822dac466802b0052009c14387af0f621cbc39287c70f2e2cf40ed88c10572081c18e8abd05b108c657e80e71192037457b8b4111a20b043568aed150e0cd41184a99805600a43b3876b0e4a1ca43d8879b16d22a625c5c7b905152d064648abb11a12cee406888f10752bf646c84cb15ee00ac01488d115f62aec46288c915fa0a8c59d4afd957623245a08afc971319843734b87857e1ac25c2c64700d92de645b88af004a2a7c25c84490ada02445bc86f111e2119413b852d0b56125c0ce8397078a01b4326869296f312e43cfc545166d1cb6396879e8f3321fc3cc42819596210a001c00301ba0a040738b7911912e0e016802b157d2e061cd85d896ff192c326815500d92df6325869296f7191c3494b7991a200a401381110ece1dac39287290f621e6c460878d16ef0af40158027056e076c1014b75833a28be3258a2e96e7288c3d94b719446203a5b7c5ad0bd12db62d685ee846308c445780250bc607e400e81af052e0a6c18384d101b12dae19782b496d300ac0138a8703b62c725b3c54d0dd51dce5a987968503000c06e88d905021dcc014802702221d9c3b687250e561ec44418ac1118a234434f86f511c222dc4578aed066a0cdc048856b076212fa5b2c3b50bf12d8e377869e96c31b9c565883896bf00ac014802702220a2c5adcaa50ecd1dce476805702da00044568281054203bc3af87150ee6047446c800316b52d7613380908e4f1c9c41e4b5b805a00a401381110ece1da439287270f62203441e8ac1118a2d6c59f84c9098a238446a84f309192d6e37788d10e121bf447088f10a9613dc2c34b598ab619743764b3f857e1aba140c0031192234414082a3167d2d5e37a855116a3162c216c42d0dcd2cfe0158029004e04443b587290f362c7257dc2c30d5d2a9644787b08503000c014802716a22bec08887670eda1c9439587b111062a9459f802b00520a025aac56509712d4e447884496a3000c0b68029004e1bbc57d81110eca1db4397872b1132220c5a888e100ae22d400088ad0dd61ba42a8854b04aa2c7a5a8c6ef0e121a7c4764afb80062bea5a7c883169b21043b64afb8052009c0888afb0ec92d2e38588e09693185c3554b478cae17ca5a2c397092d2d0e393887c8ee3221c3b84b418d562cfe30588e903ca2302597c6eb08721ba2596c6b711b92c7e03e811d0e8a1f6644487728463182c474400382da0374001823101ce2344464818f163e23843ec831d0a9a2cb44768b2f11e21bcc37588990e5e1e5459ec02b004e2c72597c02b00522cf416086fd0d5a00941848a87052e0d9c0d782370c22075a596c54d0dea2cda3ecc8d111921f6458b88ec8fb3232446888e1165a23c437b869f10f21cbc44c805700022cbc08d87730e2a1f642a686eb0dce095c1964b2f91e2238437b869f10f61c943d8802b14fa2bb44624b2d8e022cc4462802b00520a1c3d8872510f62c8637a869e963f2344464818f00ae22d4000857d032e1dec3888771023604745978557165a23b43848b3f11e200ac58f8b2114fa231259fc02b005229a459ec8c516772c7c1434b2d863a2cb44788b398de22cde34f8acd0dd52cb60c7802b00522cb4534c703116e22bc19a83370122009418482bd06ce0a5c15b8237035e075c0fc864508ba18145348688965f2344464802b00522cbc47682c10e122bac1b088c505c62c7c1454b35895210dc3734b338e5e22643754b2f91a22cbc4644b3186120af41b04b2f805600a45768b2d918a)) (q (ReplayFast.packedGroup 6 0x30b62da85e898571c9c34d4c2981760e0424d4c27838629ca2c7c06300be163c275853a8db3028c05086910db21a32612c6550dcd308e31985c89843028c04e8c1f876a183c26583da983b132c3584c1b818e0a1a607c1e50bd5163e2c78591181e2d244b24af383ca1a5c2f58af310d930661528c17913e1efe43f87be982b227c429c87f10a5304e4518adb0909303e4a68c050aca25542348c0f127a13c449a8c11818e2ec43504c0f8b22303c36b86b912922a26050809f010201fc544834106c52a26050809f1511303e602806300be150c2b28540981b19142ed4c0b903e21043e14c099032223c4364c0783ca24e2602c08300fe13ac2bd4c0388ce028404f887910f61cbc3928817101a22345d98be51282031c49e82bd06ce0b8c18489690de21b3236dc6db06c51c9e393887c8e570a1c3db872b10262f9228dc51b17c930060e1828a97ff0e841ea4bcd979a24f25fec2c112912fee216887897e70d8c4a44bb381ce12aa545c81f15161a82424c80b01ce1cbc40b84aa8e532fcc142406180c2134c4ac40618c2e0a3c2d785bf0a9a2ecc2e588430e5e226439480a30142018c03086ef0df61b9c32986550d191ca62d7828f0c2e15345d985cb10921ca43da88430e5e226405180a1013e1a4432a86ed063a1ab44a482c306c624f45fcc2e305052fde27885a697eb119c2424bf3885a1eba5f8c5cb17db210c435c72f10d61a5a5f5c2c112812ece31a89690df62eca5f4c70712912f96233848697c306442c54bdd967a172a510c69714421a825ebc1f30c052f460f985fe979f16bc2e54bc58cae17a2422c54d0dcd0a3e4a4828f12ca21141618939038624f2422c28f12ca2a4c14789651272070c49e85bf0142027c03180610d4a0d9c18486530c162112511c0e71269211614789650d4a028c050808301022f023b6ca23108d0a3e594828e8e6f0c74191836305fa2512388c6570bd51c3e15e8366851f16bc422888d1272070c49e870f0e221cdc171828f12920c244b486350b922f943674737926a24e40e1893d036e0a745e8896517c224e438886a111061cac3b688790e5e1eec0e1893d01761cdc0738bdc94cf11c451d4737821a07f44a482bd05522502388c939038624f40db829705c624e40e1893d17a225944468bc50e211c5635b857a8e2325a43788be28e1f203449c81c10376070c49e8bd117c221144b2894d17b22fa42d78467036e23d445b809300be22ec38a8969126a2f3c5f6829d14ce03641c280a5001e1c3c388873700ba13fc5f54bcf97b22f5c2438385179d2fb64068845127207040dd81c3127a2f444b28be117d21c545e289688e2b1a84441872b0eda21e43978817129a2f6423385af11ea22dc04986350b920e1449a8bcf090e144402e87370e721c4438a870f0efa003c07084ab021605ac0cb4be9894215f426a4be192a22f444b2888d17d225345f089690c6a131c4ac85070dee1b225f0c845127207040dd895117d2253449a880d00be22ec5f080bb01b202945f684c712b12fbe37f86dc97db2f6447a88b701262fb41c2800f0e1e1c4439b805d0a12121c2348bea97db2f5c2798beb8d6e25525f0c939038624f40db8be097d3130c4a84be78e021b725f2c4f1070212725f1c6350d952f865e2829c97bf07942f74bdd92920af44a04bdb88d611b451c4bd98b5e18dc1c385c897af16bc2e4848d090a18dc2358bce97ab182c37d86ac97a7043c3dd889b0ec92ece05180a117652f4643685af09962544268894d08ce1a5a5e7c8f5116e024c05f80c514712f361618948979719542fc471391121c4a520ca4100f92f2607382a8978f18c4315840507d52f1618489489787030c1424b19818e2c625e0c6690d1d2efe39b805c977b15142d34bbb975e1b32512ca2510f92ee62338bb7818e121a5dac70b129128ee3888a3a97632ec44414bb38c661a4a5d8cadb090d2ebe58e8890975b031c1424bab8416083c27184e1022a04641f483e314712ea656885ca974f031c5d2c1c3050d1fce44387f2862f0dec20b839e862b0c5c033831497471b34445872f113228b25bdc46316f52b7e1868ade8837106c20c85d89743199c0f885fa973f067429985a495c70ef45714b9d824a13ba5cdc3bb173217e425f86670cca03dc0484b9980420eec2fc85ff0cce07da5cbc4cb09a627e25cac41d073d2e4e33386909723027c051895112b213242d44b8f80c2018c05186530d252e3635b854b14112de60bd818706c52dde184829896d30ecc2fc4b4b8ad6168255ecabd0d412cf652d869a965b11941ed4b258d26097c3444b1d96861a6a571c6650bf11ec657187b0960b00ac0148add95ba1a7a57ec6330bb12bde0ed860295d30c8c5b34abd96462a86569887a95171cac4414a6983b617ea521c39b093522d659188d890671cbc40b84a890371b243eecacb11151eae00188bc8f372c14373476b8c2e1ac23aecaaf09511c7643f881a8a372914254442d9136205a118c7070d5d016e53a884280b323a45c188e480af01f4196874910ce1f72001c05901ce232411888ed01ca000c06e88d1085a1bd437888e111e21c74462805711aa2c8c409872b0f6e2b0202bc8f100b6015c45a8029004e11ec35b88dd08de155c56087af0f621cbc39288230ece138c088851b032e290c416471d8052009c5768a69031e) (q (ReplayFast.packedGroup 6 0x2186434886087a70ed426383d2911b223434f4cd795961b9a664cab110891ece43f87b290bb155c4f54745911e217239ccccd0cba01f43a288890e72332431e863b00b933561c9837e911b223443d4cd388de27a2668c0bd0215333e0a386cc8e871d0c03e4ccd8a1a332e17886cc99931b2c36482f105de142c02e4cc784ae09541524cc58656330e2a986ea9983030c1788284997f051c142473f80ba20d439f4cbd8aae32ee23784a8997313dc4f54cb78546042a65ac19d06c532ce2d689ee8e271c4c0074a3d80ba28f43d447e790ee1f9a658c0bb05091f9644487e4995f195437284af074217f2656c45107420f6a655c65519530e842fc4ca789ee1b22652c0e712e9328e5578bb29943007405b821705c12236447888d0d95327e2a58c9d8cae1b9a64dcac70d35326617186ca992f11bc4f54c958e1611943484c9387321762648c1db01ba0ae25c2c64917091fae44387ea991f0c8c16c4c8d945a26d2645c1f305750cf61d985fe86770cf4045833a99131a7c5fd84ae8283224441e850d02821b32643c32b0ac21baa642c5370a6a01b2641c5310a6601b2640c18b067d31fe34e8ac70bdd31f614d829702b6036263dc0350bb931e630889e098ef0794529c5b514a52d760228b5c98eb00c401a849a98df132c5a44b5b96b60a12634c9110121314626284989867070c6198c26987b061c25f4c098d2e30245d94743910e1d0a619cad105052fa61bd83f4979b13445044b918bd2016c2e4487d8d2e30242544817806200d424e47c190f6223c44680628db3121440885cc8a871f04152405f80be205c30b86d880bf16644b4805f0a3a2564379859900be14744ac887d09e2150c5c8861100c301844ae4b9192d22fa42a68c3c8a8721f440b805f0942027630b809c80c718d4364405f8b1e028c04f805f00c6150c38284d30b512e3e4368696956b134455a480f90fe203a40bc60b17d22f0440b484790fe211a40bc6ad12d221f42cc80a109e22e3c6348b9112b214744a6893508ce205c61986c9112221fc4078487018e2f32619c6e312920b04161894118a224f240bc467102e2f325c8c87d12d213c42a686f3187921f62cc86b710f91da643f876890fb21f44b2858f12d231bc61986ef0de62e42637c87d12ca254402f8063098a13242a14c33986625044b4887d12ca16642788c6f127a1aec4a282e91746195c4b08c73929231c63838b0098df21f44b2894918db1c1c57d4c3390fa25942c78c330afa1c145c84c3392a221f44b2805f00c630cc2a14c5d858208c243ec951178221f25f9c4c3145521f64b486f10d3e25a427886f110f6223c44686cd05c621f443f889f17e6317434c859900be018c5da85430e1a31b44b08c6f127a1cbc6334c6f8142027c15e835d063a315a636c4f10de221ec447888d0d9a0b8c2c78c6d128a1cbc49e82bd053212445154c6d8d7616625f9c9690de2028c050809f09e21a7c43d887d111e21fc446889f0d921b3431982e30d1e1954532831d17e531a605180a10c6631a43494c5d928225a462e86f10d3e1664278887b10fa223c43f888d113e1b24633863301460284516865518d71a34634c6050c6a257262ec9410b3231741918c678d7625120a0c1410b0d317e2da8657181d31764b089690de21a7443e887f113e315e32b8a6497831adc2cc47c58fc21f1236dc88f18b916662c780a3013e017c03185990db614ec62b85408db72f044b28c5f0a5a256436d895498cb12a42f48a9d90aa207204ec0a3013a23e404183db07ba0e441df484f953a213a5f5cacd0dcd2f066328c5f0b321b4c05180a10102020c5808bc08db3020404186690db11cde050809f063a1cdc5f583648e6f028404f873698cb1bec62f4c63982a1b9a62fc58f0b32017c0318c5e98c30c741594c5f8146027c29f8bb50b512ad630a8ab498bb22343644ab58146027455a4c5b8d362a842424c598c262e0262bc6ff0b513156308869298a7152c37a8c48988b0e8425b4599988a166456ac4c712a1204e4098ad505092ff61c08484965319a43028692901b2ca44064599988a16642698964902f031c5f286151016226c40b8bb312822ff43564a8d8142027c1618a8c98a3039c0638be5054e28c4405459992aa155c2cc4c4f8c261a4a52bc2a714ae0a923a3c74700f92896512869a95932b2434d4599988a255423784f10b321a7c601c87b10fa223c43f882510da227c27086e70c4a1a5a2ccc59909e21bc44a489690a5a253449a8c030d41313630285d8988b255402f80630a76311429f4c4b8caa312655886e6988b31142688964988f11bc2a38bb2988b256436dc54b0dea2c7437a80a30142027c44f86e70dd6195418e89490e021b6a621c07d0e92219c3bf8194986f195434746db8db61a3a3ddca9d0f7530be519869e907f210441f4c0588de2eca511ca23054d226631985da8e5f0ba436647258c1a184c4b085ad12b9163e602858f185e25a439286ef0de61bc44ac8965099e2d22392cc37185e25a42c7854509e231044b280a301421a7443c887b0e5e1c9444c888d0dce1b2432a86330d1d30f605180a1187931062628b48986f020c03f8c36987f1f743664c3d8d261a44319865518771b2461cc7dd0dcd30de2c88c3589d615da619c4c517fa2fa43574c31961e20ea617c58f010601fc293852d0aed) (ReplayFast.packedGroup 6 0x23646834d1d99f6280c4c88a0b13ee277423381c312aa237c4a9891b11ba341c3cb88191076227425484ab12321bac37380dd13760c9c192843705821c8c15c880303b60804137836506be063c56f858b07fa114a683cad3154a1ff414382830b6216cc06480c105ca28ec5df8d038a0a1cae1c384848a8f27b44f5854713d1109e21389f31422266450b8a0913fe26bc27981c31302031c395442799f6340c4e789c91216250c4cf89cd139613cc234869b18a621ec43c888315a61fec2168acb107e2f9427184e109561bac2c280c90182109a681ccfb0d3e21ec43c888315a62a943fd842d159620fc37586e7064e0c946818ac11a3a264c4ca898d126e23fc4c7899108de341a68ec6e7154a2b4c68e89ef1296244c4f589e912ea070c23784a9050e1ff421b80bd1a0b16c46824d1d9a36031c14381c3141a27ec50284f317c9346e47d893312f6344c4bc4d1985ca28e268bc4e30b0e02a409c80c71476045c68ac77b0329344e23484f30b0a161c215873d0efe065409b813f09c6121c40788269a231bac688883d10761ecc3fd8cfd99fa0a0a688c587031e0d841718d0f850634363d785af10d5109e0b6811b084e095c685c7d9144d342647f88c1126e1bac19383250d36341e279887b11062b4c3fd87fd107e121c27184e10b6216cc2c280a9084e28a2682c5b31451340e4d189a9120624ec4d389a509e611a425484870b0e138c2558437027e02a40808a270eaa032a680c46f095533fe2c38b570a0a290267ec2d109c533ee67b8a0319f3155c4fc4cf78a9615344fb4b8d971a284267aca1109ee2822679c0d5060e0a62678c0e7095d33be31a89be99db05fc0d04ceb970a01b41ce85de83e307c43014ce997c6285a673c6130bb1339630685f899c7011c02184ba98f725c448c896e94bb29744fc4445888a0fea5c7c449077d1c462da8710926324a44e3492d864626d2494c919136924962d786350b9124862d785c8923b00cc63d491986461baa48ac08b0af115d60198031053515ce2ba808d0ae524460c480fa921b0e5c1ea4909937e23dc4ce48fd92f2039c4dd4887910e23f4364453f920a14fc24b49058936057424b490181ea0ad247ec6cb05d226a427b89a69177007445d48f9808e011430144a7894e0aa2444c1b1111123de0e18a7c9177034c459c29b053208f40eb4887910e1b22457c4d11137183c358488f89a21854358488984660752443c9cf09ee273243fc1c114e521de37988448047236c011487591ae21d2439c8d310e521c6465887090df23cc437486991c621a2433c8ef10cd21064638840906b22fc41a482d91d620b2414c8e71051209646188249047233c411481f91be207a048c8bb0121202645d8808900f22e44034041805e010201bc8b1006d1f7e01287de809f00bc027404b812a012a026c0950099012e01c804a809b00e402640919166024200dc01b0121006600c8090802f005c04840239232008a43ac915004521ce488802290e32424011486f9262008a434c9210045219e496802290832414011483591fa008a416c929004520a64928022904b24040114823921a008a40fc91d0045202647c8022900f23dc0114087810e008a042c0850045011e0238022808b011401140418082008a01bc03700451f7e45780228113022401140438086008a02ec7df00b9003e3ef800e8eb71f7c3ad407d906a01f238fc8350e3d1fde41a87f68e7b219c39e472190ce1c8238dc8670e351d3e43b874e8e2f21dc38b478990ee1e223b0c8770ec11d5e43b87568e6b21dc39a4805911220b23fac8890fe91d5644487548ea3221c3a847d7910e1f5a3c0c87f0f011ff64478b8e8e97223c3a540b1911e02c23fdc88f10491f2644787c88fc3226c411422f8fc208ba3a4c7e10e91052e3f0814a8e831f843a047d18fc21f423b7c7e10edd1e9642088288f0b210440f443b90d210ea209c869082506b643481ac8d2f21d434b478390e61a5a3c0c86f0d2d1de6438869688f3202423c4751900a11e23a7c80708f110ee3fe843a88271fec209422f8f4a08ba0d6c78303591d2e3c081ac8e931e140d6414b8ef2052a058c74f01611d063a880b080fb1d2c03e473d8e9201f202ec74100b91cee39d805c8e431cf402e400f8e42003a38fc71f001d1c6e38d800e8e2f1c5c0074a71806a29c25c8c5ad17212e6e00d8b9a9733006c5cc41e7807a079a670c69f142131fe2d68c7e95130c24544409d89a202725a3c5b5168d337e304833c973f1c0c5cf40ed807603b2139c09904e5065604b8194832f025c0cb40cd805203320e5c02b0395071e01581c6839300ac0e440ef807603ba0f5c03d03d507b601e81ec874f00fc1d343a9807e0ea21c5c02d071529b60168a6c871300b41c4438d805a0e32025c0270095114e04d845288ab026c22a404d804e0132065c02901952fa630a8c1c972b0b0c5a04a8d8dfa2a32554c03517290efe02383be81af00c406b40db8062036a06cc03101b109ee050827a833f027c0cf404f8082013a0d0c09f034129860238a6081f3010c07c40fb808603ea07fc04301fd03f602180fc83ef01140fb41fb808a07ea0fcc04503f10e7e01a839e83af00cc0eb41d9806607620eac03303a9105e20b8be8862f00d418b486d911e21b45544cdd8ad616a266dc68b08821a4a66cc6f313d9)))) (q (q (ReplayFast.packedGroup 6 0x26b2654ccfb195227fc5588d3b8dce195c69d89fc995333ec6b18ca90b6a34ec4cb4ca999f6358c6a78ca89ac319142ec4d4f913e2d0c34f85b51a9d357e30285f8995335843fd8aa50d2a1b9c32a8d5f1aca1a7c43c85b5085a281c25486051951359656086eb064a0c9c37386950ea6247c4ab85bb0b7a189432e84e90e8e046438b475395821bac19283270dce1a5434f8879110610b441f84a9095634d401f8375086e1d4a6b1cd63133226442378d5a9ac735843fe846f08e211cc46e891b12a6282434f888110f22b2c37586e7064e0c9432a86570cba281c3a386050e2e17ec0dc820f03b606b26b0c87b113a1a7c6afc6e70cae353e50d8d3b8c8a34de3028b80826f33ec09b89ab13f628142378d37142e353c44f871d0f0227842da8a1512fa2ecc69d89be9a9f246437389bf13c20b0435686570c16285269bc9fb08de28344ad8923132a239434f887b10f2220c55287fb0ffa10b4565883f095212ac37586e7086e0dd40b983250ea71d1c67e81b90e2e189469b4137859a04dc3a98cfb1a9e27fc4c788d9129e245c4d28d5d8d3e070c43d887916a62a9456582830dd61b9c17382e5064e0c942d7865d1aa3172c5138637147d353e6a889af1a9e269a6adc69b1aa71ff443d4d5199f635442d78d5311ba246c4a989911412070c34f887b10f22d4c5528acb0b960a0c37586e70cba18dc31c82e71ab30c9c6abc3251481354e237886b10f2354c6aac69b1331354e237886b10f2070c34f88ed08de1ff444e86eb0f061e943c2886b0f5e20e443e8cfd095535465018a111a9f11bc692c69f1a4621ea3a9c47b19f634944c788d9129e245c4fb89a513f2070c4ed85af1a9a227c45187b30f7e1e0441f847708ea353c4dc8323054a0a9c141828703ba0b9c172871714761cec3a984f5019a04042c34d4f9a62276a6a6c9190dce26e432b8d4b858234e44fe4d2588f6349446e891b1322269c0e189dd0b5e350444f87b30f7e1e0423884731a9626ec19182a5054e0a0c14381dd01ce0b9c066871b0eb1352e4ee86991a8f0b045e686ae947b28f41394d4192321b9c4dd8657058234e45034d338d5e0b044b94d2588de34cc692831d08de3502692c46f1a4a16bc6a38d1116cd352616089a09a8f0c8c4ce89a105821ab46a1889f0e3a12ac6a2c0dd0569350e37386570c1626b269ec119147134962378d3d0b5e1e0c3fe87851a4934f62378d3d1a83109c5b34d3f913a1baa69ec1c308de16bc43587830ffa21f441c87af0f0a1e9444e84ab0f5633f60b98d35007e0c9437384370e8633f427c84f5177e0b941414d3b858234e630586ac9a6f02b42744d358136025c2c54d3393be16bc3fe889d1a6224644de4d3185820ae626886ae826f0ae418e81369a5f255400d80170032207a696c83f0952347e68f85849a0f237448d8953132228240e1869f1a0e21ea007c38b001e1fa268fc3750852121c24280c1080e34b209bcd1f026d34ae34f8a168fe31a7c504413799f6273c4e488cd13a2267c4e689cb09e61bac09b8469113e2b4c3fd871d17ea2f94270838501821fc268fccfb1a3e27bc4f589e90dd611bc2134d1f99f634ac4fd898f13ee26944fc86eb038611a468f889c9a57119c6958a05084e1baa695c4671a5623944918a0d135613cc375889f113a203c38e87810ff612145f284a906ea138420080c11a5d34ae3758467084f348c44e42b98572109a685c7e110b62eac31542b999f60ae44e789c9119a242c4a189d1133e27344e584f308d204dc56987fb090a2f9427184e1070a032406087f10f0a10b445188390dd61b9c2c381690866095c58bcd0b02351fc658b84a8826f27244e789cd08d213cc4a1890b103220ec44e84a9095616142c386eb0dce10a40b382570e461cf44018777026e138c413880f090a0e1c229413782ce02b409b811a857333ec15c89a3135226ac46289031276269c4d284f308d21fc456987fb090a138c2708385022e046458b84a90f0a228c37586e7064a10cc51387fd0b661c4a58bcb170ff9348631c887e962f16b42d98d208fe3268c4d2846910322274255891901ba267458b89a0857333ec15c89ef13d227644f5846f1a4627ac2378819113a12ac48c80dd162e26da15cccfb0fe223944ca892312b628344fd8a0509e611bc15c8ad30ff61ff42428be509c613841b780c70182045c2008d2b095234be2178d2d87161f8c3f58a3b0b720ea2695c785085a228c41c86eb1a530c946894d1d8ec21d1a15cc46f09e6256c4918797103220ec44e84ab0b0e1bac48c80dd031e059c19289bf13c2344c1608365020a0ae413781db04091fc667d8d1d08d21fc44c98937118223fc2798d2915a61ff424285c51a0d34a64c784691032349644e84ab123203744c38b171315346648c8d118ffa22723f8c46919f634443f889df1a46206444e84ab1232037458b89bc8fe311a42798d25103220ec25484ab0b0a161c3d58167013610a401f81c308d234a42d885b30fe2202c40a87e10f72138c2708283022a04641ff8d188fe316cc2d885ad007e2f9406087f09a53026c0e184690f021e0c34b882715b61ee427184e117ca0a0c08a83ff018e0b94693c1950e421dfa692c4691a4716bc3fe4d21807e10bc3f8c3a9001e1fc2688c1c308d227e427989db1a3e227448c89b90582344268fc917129e) (q (ReplayFast.packedGroup 6 0x17a41d084bb01ba2f344c382c1131507ae2a588ff118224dc6a78d7f0542314c34d8d670cbe1e440f5887b0b5e1ff46bd84770e2e06f43a5c20f0e9535fe4c38d7d8d3a2b3448c4d678a96314c34d865f0cba21e43a38acb188b0c9c3754751883604dc3a88a0b1432152c620c9e711e2259c4978d5d143e131458086af143a0b046b347518ea231042a2854b140a28242d781c3098a12dc1d08c2910a22f145808a0698831d44620889d0dce195c6378c45143535ce4af8927148131063a88c41038616bc5a98aa50ffa17341b682870156070c2d78b530b9a00b42e586390c6e18cc55282cd18520a0c26282e305ce23bc4b2892b12c6279436e873b0a6e321438b82790346083c3a581d903ba090c4e1821901160cd4689c1a106c531066208a168ea311ec2508d130a96281446e89530b5e070c34e887b16a62a943fe85cb0b9a0a0c14380ab0c6e18e41b682e70ea22efa689c4c30d3a21ec43c8acb0dce195c68985af038630a2689ca15188b18346b94c2996a62a942e68c29050d106e09b8d1308361514622891f11c2255c4c98a03142226a42ad855d17e635f45074c458836151468981370a9628245f984c3140e195c2da869d1102215462285e89afb1a7432dc87b0cb622026bdc5bb1af311d43fe4d77832a163232dc8550b6a1ff423b84751aea17ac32d87470e2e083c0dc81ac9aeb078c0ef8a288837344c09b841b143e35d450e869d10f22b2c64e4d758c0a2ac4373865516c9353e32b8c528837106c64e889f1686214c34d899914ba270c32b85b50bd20e841cd84c3153e241424d80f501ad106e309841b113e2d0c6a78d7397e62a0c5b2844d031215da6a7c69f1435106e30986e70caa2d9420d4d4d8bba1764696c23f03a934a6322868888371b9c32a88eb12c2278c32286890d1609e4642841b15be1b7268fc2e5037e0a0a68bc207040a06940f64d13826e33f62628b1a995711dc23a8117145125563f98bbe8eb70b8c36e413799f604dc2df89550eb627d45058a13136224bc4b388f11402119c2798b3b0dd624641938325138a279c63d8a1f0d3e21ec4418ad3107e121c0638d1298f718445474b3b88ce227c451880f0e3a34b43c047ab923233f44e2475b8eb633ec3d589e913fe253c48b89f7134a27e423484f30d3e21ec43c888315a61fec565883f090e138c37580c7022e34a23d5c75b19f631ec3d589af15622464373899d0caa195c4d08d1f13591eae67d875b18f632ac23787ab1ada338459d8a0e995727ac50484671ada1a7c5038b3b90f210b456584a919561b9a3d5c5bf08de1eac6b6846f12321b9c32a8d171a8213cc32286890bb211441c0858516761212419c83310f135064db89d91a3f191434585fb0bb609e40f981d49a2f286c6a084f30c8a1a2434f8451110620fc2c24c7b98f626a44d78d4f134d31ee68b846f18f6284434d887b10f21ff42168acb09521b9c2f28605141d345e4f58a0908ce1a6c43d88790ffa10b456584a90dce17943028a0698f716fc23787ab1ada31ea3d5c46f113e228c407871d16861e0441f84a909561a6c01f87ab13e613cc68f4c7b8dd60c9c192860508de286c6a0895f124e1a6c2798883182220fc68948d98f96209c5d582d68eb733ec3ad89e911b2245c4fb89a513f211a42798c7b113e2274451880f0f021fec41f84870b7616f468b4c7b9a9a276a3adc5bf19f6184463d89a31352269c23384f31ae2227c44e88a3101e1c743fd883f090e121425484ab09c2138c2c380a706d20f8c08a81010716032c3ad87e89ae324644ce8a8f134135064f589f108de35b263dccfb1a8211bc63d89ed123e23844ab8d6f113e203c3d9871d0f0212ac2dd85bd12f6031c0708be5050a28ec27f84fb05ca2efa6b7c919137a2a3c4ef4d4193d6119c4bc80c71952227c40787b309120a1c1c081b70bb932a66a089dc98f733ec2378d6d08de33ec1668ca910321e1456988a3123235c45478c7b1a7626da654c5bf195211bc25483a11aca17fc32a82690dce227c4078d6f03ee2a3c6b8c9731a7627626b7c1af181932a623788e91ade1d7401f89f109e632a46b7c91913822a3c4f14aaf955e1b9a69dc0c709e6121a654c89f1146203c3c0883f1a3d255609b8cfb195225545058a0108de34ea6b3ca5d138934ee3088cfd138a246444f871d1766260a67eca8f13cd297648c832303ca30624aaccfb12aa269c4d2846f13421844547899d1232227c38e8bb312d9255667d8955140627e423789df1ada283c3038a8f137a24645578a5c92ab33ec4aa898f1a76227c4ed87bf19fa184454789b91ac70c8c5244cfd9ace27f24aaccfd13ba350444f87bf0e3a214c6b7869512aa281c30386ad058226ec47e8bcd86460a9a4aac6570c2a17a44aa869907422f346b14d6f9ada12ac50386070d5a0b0447e4d6d8b6a195c6b5c7fd1ad322743734cfd99fa359e30382d299fb33f42da88eb12c2278c32286110bb20e743558adf091e1b726b1c39b009e0f6267ec46f10fa1ff44358783103220ec44e87af0f4a12ac37587ab19fa06dc6b14d658c0e17e26b1c6450c22176a654c13719f632a45058a131362287c500899b08de1a7c43d8879154a1fec3fe8acb0ea532a665489a9135e269c4d088c7127a353c32285db0bb20e7456f86dd18a6321432a82370d15353e62986570c0a) (ReplayFast.packedGroup 6 0x2a9468f874511e20b9c16882cf147e029414380bd1b2e16ec65440a584fe28b44e2874511e223cc4b3892f1b2e1a542dd85b51952287405280b101ba12fc64583bb008d365e31584050c61364e5f98a1c9abb266c50f8d5d1b262862696c5dd0bb206bc6964d9393361a7c43c8acb0dd60c9419386e710f62a9468f88810e32365448c8d93138936564cd81b70caa259c49786570cba28743a186050f4e17ec13981db0401364e37389f51b1e363632a88f30cae363450e80d10c0a17ec2ee81f3072a01126c7c9f51b1e36461cd849c9b1f14a46c6c96911e6195c50e8b851b0f18142ed4d5d943e23c44b3892f1ab935462d786370c551e460e185ad184e198c3c84c418b5e197c6a84c03838614663d8828284e3070c2e8422f826e135c35b89f5133609c42a2854d140213145818a6f01ba08bc3088a18845f1abc0e189e70582271419182a70f7a30a42d6822e84e309c450c85190f5718443d5451993ea227c3df8cfd1402279c3088a8f138a0c8c15380e7130509c64cd89f5188228044f3827115d234c44e242719336279c0e1889f11461e643d987bf107e0a0c14382e305ce0b9428c818f04e20c74191836105822712138c99b04e2260a28cc8f112ce161c2c5840900ba20c428c4271831e041c08082a7138a0b041b3826f040d08be3058a1c83d7094458f4137826e07ac11789b104e226bc34d89a31352269c27984690a96300a138c9a31352269c279846904e226ac6c389a9134e152c6a14d87913e203c24283810c2235826a1cd431ae135de3ff845284e3152c1388919133a35be4d084278582132c357427188d2109a117c1eb045e09c450887b113da280c2348d6f1aee361c5d8cbb10d3d361e501855d0ab627b423480c11b0d362e2ae855b1af632a26c3c95711c2247c34f887b10f22b4c3fe8acb090a0dbc654c5bd0e2632a26bbc9ed1406264c6b78d1f12ae238448f8d77050a0b9c6ab4d7793da280c4c98d6f1a3e255c470891f0192355e234869f10f621e456987fb1596121427184e10dd61b9c08b84010866355a6b7c9931a3e255c470891f09f613fc51f869f10f235bc565855b0aba32a66548a269adf255c48f887915961bac684c6e7064e0c9432e8a269a0f13ec395427183d608bc4f68a0308d2264c50982711a0e28344bd80c71a121ebc3db886b15b612241c085b5141e181c6b04d0988d20a1c0db8d09090e202c43585b5141e181c6064d09850a0b9c2ae855b09f6136c4ab88e1123e0a1c0df8a3f144e0c94106865f05be1ba43e888a49a0f264c68681c3050e106e063897a84e3284c1388a0d12f6031c683889f101e1ecc24384f10835341e3088d6e88370a14171860084e316bc6b68781141e227c3058d6e845f07ac09b841b045e09c42a585530aa227ac46e891b12a6282c6838a050d3e21ec440887911062b4c55287450e322b2c41f8ca9144e1d1c3a1877b0f4e342468f8d29176e121424380c9147e101c6bb4d298a12141451f4d098e6a27ac4a9891b11ba1a54235846d0e2e06e414382830192031c23f82e5032a28fc2c6845107fe012c139861303fe34a40d586550c6109c620d82710d3e21ec43c8acb0dce34246838a050caa195c6c28a069a0f1a7c43d8aa516a61a640e18d071a830a1c68dc69509021732684c6e70ff611a42798d090ff909c620d89f50d3e21e456589190dce346c13889ee9a37195432b89f10c0a3502138c913129623546ae422f845e09c42a58c6f141132a6192865f0dd109c61388ca9141109c6375827113e62b644c042718dce1bac192832704e211a42798ad91a3620f441d87810ff6342631284e095b313cc23480c7176e202c40a87e10f72138c168828494bb031c56c8bb684e31b9c48c89d9136e2a3c32b8d08845f22743fd889f14ba27cc476892b12c6282423484f30a961e0427184e1022a046408b8377113a1fec4528bab0b7a0f8c1f3861f0e2628ec5df8a2705ca06fc138822e94bb29742a58d8694bb29746c3c9eb1b0e281458dc4cb16353626235846d1475361e2d781c3113e22743fe87b3108e1734240828694bb361c44f880f09961aac3578a5d08d213cc6b68bb712fa181c4bf4a5d93de276430382c113e229744db4d87913a16bc3fe84690996276435586af058226dc52e8d098c1627c220dc98d132211a42a5841b13322ac437386551a1226546b689971b0b18145b24d098a9611a4684441b9322152c4c684f308d2106a6bfc0c712d5106e47f88c1126e35b44cb841b113e22743c087c90ff635ec2de8bab09c6138408a8119022e0f8c1f387170e761d1c172832505ad106e48c89870c162a3c4c541eb826e106c0f58993141a26a40e18d7f14221a7443d85af1b07130c6144d7f898a1abc2628993038616bc61487bd113a277c16089bd12320c8c153854501ba29ba0f5c41b026e07ac4d589a70a9626146bf89af0d3616bc49d8903118a11ec43d887916a62b2c37586e7064e0c9432e87470fce360c00681bb0b96173431b83889b0735ec3fe8d8188ee1c5a6bfc54b098a1abc5818d43113e1efc4d08d678582267419182a503ca2c044d64d4f838616b46138b890f231734513840f147d1d46552828701761fec24c8c2909e21a5427141eb883604dc3a889951322152c0f58999098a1abc3c88b01132d1e4626285af0cae1b9c44f87bf10a6))) (q (ReplayFast.packedGroup 6 0x2d0c6c8c2e9050a02ec47b869f13e6364450b4df585d2258c4a58c0312b61a7c43d8aa5050a02ec6c84ddb9bb637d4014802700062b043db8b4d021937d66ed889f0f961cbc28582e90d96333419384d71bea00ec01c892b0d3e21ec4418aa5169a379408782dd0afe18743734df5913e0ba4365872f0a16333419283271bde0c941938551144e37ce31e8a3e9be3227c397850b199a0c941938d1f147e289c2a88def8e721b9a6edc72f0a1633344c088fb117a0c941938dda9bdb0e6c24b4deb8506347c6f4c1b91471379e23980ad0955376e34f887b154a347c51f8a270aa2376a6f2cd1f050a1c840548777023932c665884989bb7227c41e877d1bb6289a6f0c7b11a3d376e21581950b1535fe0b485868d6704dc3598d7f1bb60ba46f086eb1bba227a6f0c2e902e20b643e58ddd8f66106e20d82849bb737744c984d71bc2255c47082e91132376c374489985d2198c1288a0f05ae182c3e587d10f66225c14188f70d9606dc44c8a0c9bc3264c4ab88e1123e135c6f04de398f628326f0c2e91bbe2cbc6edc89f113a1ecc58787c904fe347c39782d90a1e376c3b88bbe9bbf0ba439e87430eee377c39786cb0a1e14445df85559a3e08842aa87ae9bbf224444587b30a92376c16c4ddd85d2338443d8879161e1f2456586cb1baf0b5c30e86e89aff141c397888b15961bac2a885530dd20ba42a482d704a20b6444a883f11221ecc40784d7162a37446bf893711fe1cf45138777023a03241448487034e37026bfc80f1ba21bac2a986e904a21ecc141827f1a3e0a140dc8dd69aab154c283872f11222d0c6bf8d549bb709fc14280c10239374623680c1090d35fe283872f1122203c58a8895107e222c5658b430f660ba434f828304fe347c142892b12c606e40608da28d6704dc1918dd11afe1acc4de4dd990aa1de2359c2e912f6031c14287af0f6e1ee456d88970d9618cc359846710d612241c085c1141a18542ec46b393be0b045cb86b2966b157c59a475d8abe1d745c44d7f85d2141c39788910f6637646bf82848d67185c3594dd98a0e1cbc44a883f11162b2c44887b3101e0c9419382e915820a0c13f8d1f050a06e40608dd7818e375a699cd3312dd375e49988fb1b4537466e88993133237562838dd3975e1cba6e8cdc7123e23844ab8dcf9422373634f8dcb85d221ec43c8b0f154a1cbc3658d1f050609fc14284110372030423f873b0e2e16ec4354dc78a0e1cbc44a883f11162b2c4488b430f66203c192832705d20a0c13f8d1f15820a140dc80c10d3e24ac4b18da3845e0e0e2a88da2845f1d0c1c18a26826f04dc1178dc69b9318345b24dc78d6e26c26e2c743144e34a46e18dc11761370e06280bf07072efc1c187129b7721ac6d5c5b30b621c4a651c54d1b3908be09b822f0d6e284a3d5c657141d109e2068488845f04dc1178dbb1336260c4f38dab143e031c4788967125e109c14287af0f6e15245658adb1946070c0dc81bf14321eac2a985511b86289c19282d704a21ba26e1cd29176e3706235846d0e25328e06384d71b56287c21382850f6e2d343d78acb0a92259c4978ca305b20b5c5b386eb0dd205c41288a010a8a154451387d91b82042c06e84cb097137060b881930afe04742368a5c9b5b02b40774ca38646271458dc617151d109e21381c3143236b463d89c5163628042a6846719462d9a58dc1c3163628626dfc657143936b61918c7b1389109e06382870f6e2d3456d87af159628c43da871905ca0b9c17188f112ce24bc6d68b670dd61ba450085530aa2109c4e282a7054a331c06f81dd0e86289c3a38717177e34a41c14dad863a0c8c4e282c106be0d84137818f040232440854dab818e23c44b3892f09ae1a7c43d8aa504fe347c14381b90e3636b419383250cba36aa577c7bd113a0a9c37580dd15dd36f634f887b154a347c13f8883107e21e456581b90e3636b419383250dca1e9a6ddc6b7026d36e61c08c5a9a1b34341434da599fe07cc25f856f1ab933fe0f983bd1ab91e9e6d2819519fd06ae34f887b154a0a1c06380c11a3e09fc56088791596220438c87c90dd21bac2a9855104aa36ac3a18a270e621e9c3ec811d05be06ac025827303fd36de04a8099040d09561258255040136d61288a409b571a7c43d8ad31b551c6e34f887915961bac2a885530dd221ec552827f0f922b4c0dc802b0e3606fc0158d291b67197c513471b9a3a1c6c23584851b630dbc3fe471b8e361c5c3bb8747023a094416f4daf8e86289c5df8d29070e12326d6c69f10f62a9413f887915962b4c37386e90aa615441928dab8e861d1c5138bbf1a520e0c68e87169b530a1c06389729a3b11b40608bb0870711ac1c1848481db0a9c6638d1d01d9369e1c085de9b4b1dec3be87431a52368e21585849b43132c5804d9f88d616ec3c04d9d88ce12aa6cdc4670f0109fe17380c9050908be09b822f0d6e09fa6ccc17f06c5357600d8017008909fe6ae80a58a9a15442a9854504fe02926cbc28502720b6213fca0113ea195c6c940a59336287c34f887b154a347c441883f10f22b2c44088550e321d144788967125e1ba45168325144e1d0c03e87a70f26260c0528283050a06e405e80c30e2628fc1f085bb0ffa18a41b98411081617a4139858d03da041c10240a59402260c4b3892f0dd20c94513831d1336) (q (ReplayFast.packedGroup 6 0x2b2c560828304fe347c14281b9163e152c23486e709c2368e3128780963f0304283872f112a20fc4458acb1122203c19283271236254c6d148999b8e27ac4f9837789ee374a0b6c43306ee28a208ec16d015a0472359c2490409155605480ab05ba18843fe40098d66135c09b8009132637bc4ab88e1123e0ba46998a110aaa224444587b30a922b2c14282d90dd21bac5978139015222640b88b1e8aab0ba439786cb082215546da813d028e0b6414287b30f9537be4ef8323137a27b46998d31142136d62898721105d34ce5d782e912ae238439786cb0eee051c5afc7b105091dde20885131062017468f81958f72221453d40098d66135c09b819500121ddc4c64b5b803220923bbc8c1126e0ba46cb87770dd6227c44e87b3161e1f24141872f05ae08740d3850b0e761e245f181c88eef365c47f893705d2154c2a887771122222c3d9854915960a1416c82d70dd202a40f547778a9a263c2a885530a8a365c47f88c1126e0ba439786cb09e2142c3a7869f13321dd62628b03092e1d5e1e284b68e9f21ec43c8aa50f922b2c14182d70dd208ac6da41658032219a004cdef09ae0ba46cb8de5000a224444587b30a922b2c560828511ee0b6416b8b670dd21bac0548553023a1dd43ab80cd0cae189c3c0874f0012352c4a7895b12be181c58140059b2e0ba439786cb0a16155400286eb113e227445187b30f9220fc56082d91a6a0592002c72f0afe15342a284f105d22d7c0028095129e31445378933017603745ad810e800b1cbc2bf855305d21b2c2aa850b1b2e34cc3908005007600e43bb811d11f60b6408787690f95365e1748d969bcb135c1748de51122222c3d98b430a922b2c560828505b20b5c5b386e90dd602a42a9811d0eea1d5c06686270f021d3c0048df71a95379626b82e90e5e1b2c278850b0aaa37d46f986eb113e227445187b30f9220fc56082d902cb28fc6f2880100f205946fcc4530b1537ce39782e90afe37cc5afcb5f117937ce5a88d330d3e24aa6f7ccd105d237bc4db8df31b2f3334448888b0f6615246cb4df39296235426b82e91be61bac44f889d0f661efc58787c9054e1cbc16c816d0a1637926f9c9131296235426b8d4b12e937be489894b11aa135c4ba8cc11a961bac44f87b313b217b647b85ec998333345b98cc09a9715442a982e91a66224444587b30a922b2c14282d905ae1ba405e81ea9a6715442a982e90e5e1b2c2858555147e289c32f86e9113e22743d987c91bca0b62668c94b11aa135c4f9869f16a30ba443d8879161e2a943e48acb0e5e333416c86eb0a16154c6f241958d6604dc1918195131a261c4c58b511a6226625a8c4d70f2723fc4608937064a0c9c17487930d3e21ec43c8883161e1f245658b4d0e5e3334365850b19a237ba3c9c8ff118224dc174869f10f621e44418b0f154a2b2c41f872f199a1b2c141850b04561e4a0cac6b3032a04da452c0a708e612aa3c9ca3f1bf2289a2f6cc7b13dd10ee13c869287c3195c50d41959b220c8c18e8195012e025404c8947129624fc16086af098a24cc4a7854d1a6a20f43b48799021e3244102419586460c7426b8df30ed21e640ca8107007600e401e890f120e043c160818f06ca09bc102410785d21ecc14280bd19820a0c0dc8d1f15821e6419283270876224c445889510c22b2c41f83e10dce041c5df85838cba1d0a083c6e7064a0c8c193850b0706161c03e81070f261eb46fd43e1864a0c9c2a886e50e8e289c38b8a3f07c218ec2dd862888770ba43d98285017a330405d88f71a3e0a0c560832506460c9c39786cb0a1637945df8deb0e86154421d82dd0fa222946f7443b8f662b04660850b177e1d0c2a887210ec613c442987690c421e0439c862308e20dcc37380ef114210ec2c1810f03fa17b45a88c511a9626e25a8c9b713b227bc4f482c117d106563d982e9050a0c8c26b8195112a20fc47d8b510a1a04fc2c3854d12ea34cc262897696a3065444a883f11162b2c3d98d1f15820c94191832716a237e62a883830856142c693858a96a30ba43d9828303720a1468f87990e7a01f43a387590f261eb439a80cd01561e042da8273009637e20cac2e90f660a1468f8ac1064a0c9c3978ccd0d96142c6f28bbf147e1c843be8759032a033400280ab0e861e042a8862105ba1f3c3e8883f114a2d426f9c4d70f96224444f872f09e2376c3d787b7085a2d346f98dfd007e00ec01c8913021a043c05d857f18a212bc48b4dfd9c021cbc28582e90d96333426b8cd11bf938060148027000604326fecdfd0dcd37fe2628b030d5e0b0463c4d4b9a96276a668c32506460c9c2a8854d0afe1cf45138b5f0eee1d8c51f822105ba04746d68cd09be723ec448872f0a160ba43658ccd113e37cc37388bd1bfb0c9419387389be70c941938551144e22f46f94ddb91221cbc28584f105d21b2c666889f0f960c9c56082851be2379405d891305ba314448b861d10ed36466ed8891168636446fbc69f12c536466ed88910f66225441f888b1596224c4308b430f321a7c6c88cc11301364634f82e9050606e41428d1f158237dc2788d909bef0c8c4958325064e0e0c39e807d0e8e289c3bf87930f5a28fc31d8df70b0e1b9c0ca81071bf7195c1398df983da08126fbc92b0dca260405e87170b760f843144ddb8e5e13c46fa8ddb0f66) (ReplayFast.packedGroup 6 0xf964d489a70a9613dc49d8903118a0b3448c86eb0dce35c44ce8327064a26841608c7b0d5e26ac26289a508de1d8444386cd1bba0bb46a542b9935e2ac44d78baf1352269c2a589af09ee24ec48188c50d9a0bb453d872717d108be00481370296268c49d8903118a26a44c284d709b608bc44f889d11461efc58787c90e8a20fc3ba850b0a1a0ae44ce83231a0a28fc5df877112da0a9c15280e301be04740ee81e105b228ec51386c70b7619741f286288573268c6a482b89a630c9c1928a268eeb2c3c36682e3134236b44b68775134a161c0c78d431a62292c4ce4d43863a0c8c1b082c113391dd64d084c51ace1aba117c009026e052c4d184db135208bc3ba8d429a9724ec48188c50c82352a3bac4f10a8a15343ba89a4845f052c4d189a9045e22443df8dad1a8536be320887e9b5b15142a689a5098a29bc35780dd13420b045e6899c845f052c4d1893b1206231436686c905d60bb44d0822f12321bac6b8899d064e0c946ee8d4b947e289c3058b89135908be4d089a90a9a08bc4d28a2d098a2aec4ce44db8012136c65cc89f1686155634d89ae89b700244d781370296268c49d8903118a26a434f887b11062d0c587883f09b61bac0a08327064a2fa42858de30aa92fa63758325064e1b34364858507060bac2058a4089b71a7c43d87c9161e24ec48188c50a8a154c2a8854d134a136c285850d17d21ba465c8a27147e341617586cb04420b5a5f4c93b12062314192855597d2289a26dc54d134a15442a985450d3e21ec587893b1206231436686c905d60bb42aa86e909b632e63318bf3135915562a885531276240c462855497d328fc400c2eb0c7a1b2a3b0c89111161f8427184e1023210cc68287808bdb0bac366422f8d9a1b2417582ed1971052e4d485ed135e352c11788911116225c5878847101e1da45658b670dd21bac59789a512da26840a5899d09962bba0a5c9a9134a154c2a285071276240c4c282a110021d1c3b08c7b135637d40a589a90aa6141c4c28cb91276240c46282c1100236bc5f489aa90030b043318d39135908be4d489850bda26bc6a585071276240c46286cd0d920b8c17582ed12da08bc375889f1146203c3df883f0b0e16142058bbf1002267415382a5020207746c484869003231449d85070b0a102c51f88010b0e063c4d082c106c20cd419b8d6f084a114a6b7c93d002e006c00c8840845f26a44c285ed135e25b428386cd05da0bac3648d4b1276240c46285530aa235bc4ce8cb90dd2227c40787bf054e0a9406f81dd03c208ba65cc9a90aa2154c49d8903118a32e26b7c9a90a9a35bc4d24d4b8a0e26146f988911116225444b8847101e1da4565883f12da0e0c6a18903064a0c9c49d87470ec22684191899d0a0e15142a689a51a96370c0a5c2ed018a064c0a58dad0215352e6a58df58382190426584b7076a29cc4d64dc3920624ec5138507118a28fc6ee8d4b1b5f289c51f87431b5e0e1c05f8dc31b5606ec2e74df393420c8c4ce82c1064a0c9c18e85071276240c46286cd0d920b8c17582ed06c2063c6ee8a3f144e15442c388391596378e32e86e69bbb18fc6a5cc7b135517b64d485071276240c462869f10f621e44418b0f159620fc36686c907060bac17685ed0dd21bac2a98cb98cbe136a2f6c93b120623141938555864a136e513863b147d041e2838cb88013002409b82e9020e264c49b88c111fe264427b854b163e1cbc1938323064a22444458895130e262c3d9871d16861f84565883f05060a14373869f13320b0426d898d0d5e25ac2628587131e040468044db88d203043c084e1035205b2083c009026e0ba40838a030aaa17b43d787b90a922b2c44b82d90dd6136c39745ed8aaa17b46a589ed05d20a0c68f828511ee06dc0dc80bb141a37744458acb0dd618445818cfa9bbb280c4ab88e1123e0ba416688870e5e18cc20884f10a061cec6288cfb13f21bac237889f113a1e043e482d90bb6046430387170b6e283a6a5ca0305d213f43978ddd112117b65018a110bda0ba4397869f1a8f21ec43c87c915960b6426d86ea8aab280c19189bd13be06541608555057227b22aac9df09fa1cbc44887b311ee378a0caca11032a28442aa85ed91222d0c53d455585d20a145088a0312ae238448f82cd110e1cbc20885030bda15546bd8dea8bdb21ec53d45558f921552083c009026e041c58f88dd12a62d4434f8a09163e254c48d88dd1b2e17b44bc8d4b000b1bac44e8b0f0009041e2f683231be61a6408387b9112e1cbc27b89bb1a8e2772083c5ed1be60c94191832705d22b041418d1f050a23dc0dc810709ee152c39788911116225438e87e1159620fc6fa8cc1017a152c69a85871bde040401f8907095e37fc48b4df58e5e225441f888b159623ec6edcd350706161c68ac743027e3452083c47b1236254c6ed810712f137ce192832705d2377c27b872f1122222c44a87b316861f84565883f15820a0c68f828503721a7c4958963130237c666080bd1bdf152c1c18585144e28fc38983ff08ea13826efca09175e254c48d88dd0f622c746f845ed85d217b458f88dd1236254c4f585070e5e222c2a48acb05ae1ba43758b2f04a2154c6ef4b1f89ee152c39787dd0dd517b61918899163e27ac4db89d909ee1cbc44887b30bd92c7e17485070e5e224444587b30fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x26bc49d8903118a26a44c2855510f621e45698b0f0f9228c456586e9147a26741528cc71a0a07940ee896d135a37145f989a2947b28f45b9c65713592d465588a64900317b465c86ea8bdb26bc4d4832706460c944ce88010a8a15442a686e5134a155443d888115a62c3c42a85ed12d92d3e17586ca8bdb261449d8903118a28f44d685b9169e268c28385ed1b892d3e26184b7074230b251ec93d0c1a0ed45cd8bd1097e03d44204801930a155443c8acb0dce26bc4d4896d0d3a220c41f887b161e2d0c49d8903118a05045f4850b0a0e268c40086611ab20bac36586330c8231644d54801918a24ec34e8883107e240c5a1814110f62c3c5f4850b10f210b444087190caa0c944d6860d10022d5c21b8b4f16ca17ec4d281db095e04141018223147920064008d58969f19545ab843716ca17ec4d281db095e04141024ad9800a00244d08701136116e62dc81df0bd529be39a873a91470a1c24681b71b4d226623484848f270e6c0ca46a7817612720cac4c3092d01de3f38388800b002403b80050e0e277a002c077000a0024383898a800b065403b8009000a0ba438389d90a0e1cbc44887b30aff2eb44b943ff96e60a12002c19500ee00242bf80050a8a152c2a688d3129227744ed84c5096e0ffc27885290e5e22443d988f714fa27840db861114d500164b986a7163e0012353ccc105d20c9c19288d1128e243c35389dd09ee1cbc448888b112a1ecc3f08acb107e0a1453e8d1f017a06e46f746a78d4e1e4c373889f0f6623dc44789e08f2733043c984d10d611e4e487894711a20ba43058c7913c630cc32086610c7e3562353c94911a60ba435486a70f260a1453e88f7017606dc4f084990a5229aa443cc9d13c51e4e3d78cd7121e251c4688325064e1ee444b87388ea700a4015828887ff29bc62880b307fd1d3e23384a88e37132c515457f80ee1c1c004453f9786347c51f41958012065403b44db89a237b21ffc4c518a2125c3b080d706f213bc034837788860fd20cac7070df6279a03bc19500ee28444cc82e906ee14fc4f985070e5e222c2a48acb05ae1ba41ff86ea86ef258c49588ed1422266417484db141233d42a58b1f0e5e0c9c1928891111622543d987e1159620fc53e82851a3e06e46f88dda832b01dc1bb891f11c2255c4c981950afe373c4f6457f88f6135c69943ff84a235521bbcab100ee0ffc2bf8377132115fe47f88c1126e135c3c986eb165e154c34f8d9705d221ec587872f0d96142c3a743ff80ee37541ff853f163e33444f5453f9132371c6c843ff80ee0ffc2a584db1bbe1a7c46e895316a1136e23d8d911b2e11ec6c88de487ff11ec3758d9106ee377a1f2c605181904de27c8136857316bc50b407780ee227c5a182b90d3e287a15cc07700122ac41f2407780ee1c6c5094137822a138a052c4e3080613a203bc00909b604dc4c181371336029403b83ff14161d4c15c8a0087ff266c34f887b154a2f0c44087191bc224644e286eb064a0c9c5528b530dce266c4788967125e11ec0a581ab143236546c742b98d3e21ec5528bc316a637844788967125e1bac1928327057228745c48d4f1a62286451f83fd09860e6c29f42b98d3e21ec5528bc316a637844788967125e1b9c32a86eb064e06ac6c28a18835719742bf414b81760a1c0db81c31b1a286209bc009110e002403b80a5057204dc37583250d3e378443d8883154a1fec41f8ac1178634d40a586b70356228c6988a3f09ea16141ff84e109ca0b4465581b90505228e2b98425171215dc0c48a830e02278a1bac0e10e2611c43fe837509510ae605280770d6e00240d589190dd6228c18e87530572130c63a84b709720ec41d680f701ea338c38089490596006451ac1ef05651d4e34f887b0ff62a9423787530ff91d860a780b501ad029603b847b0ec20292451c70113691dd60f28a350d391d862a580090d6e06aa2bfc1c3188101de00480770afe284a38dc57f001107ae14282d905ae03040b881ea8aff1c044ef4077801201dc38d88a30eea1d843758ad90afe282238dc54b141606ae38089dc80ef002438d8077114606ac3b084db0aff1bac19283270dce1a7c441883f1a6a19746a141ab83561d82117c2e7197d06ae28484db0dd60c941938de10d3e21ec4418aa5107e2b0469a822e80ef01dc35b899a80ef06ac3b0857f018e01dc04a896302222d3c34f407789ae01da0d5c7610ed224cc0d547698d6e287a0d5c55109ae378434f887b154a2b0469481ab1a621c9e35b892e8e370024393871b11461d843758325064e1da426d4d4983720a1a3b4c0c70ed21a7c6a18883107e0e0a38dc8a30e361d825e1c2e717851c6e26b80c70ed201de6a484db018e15442a9869f1a8621ec03b8aa50e360a1a3b4c09b012e02542c681110ed220f26a4c3250aa2154c26d8d43818e1a7c6f0887b11062b4c5528b4d15820a1c0dc8dc5007600e408648a39336221e380898a8eeb1d843ba89630f4f30ac69a477589b61bac19283271bc21abc34f887b11062a9441f8ac1045f08bc3d3476193ea1c044ec4727826e00220d5c69f10f62a94560822f1b7a06aa357c69f14b209fa26dca1f07cb1c044f242b98e02276a117c92f02971c04487413793061c044b94009826e00244c289a90296268c11789a709ee0ae41f2889f113a228c3df883f0ee9) (ReplayFast.packedGroup 6 0x166446b83630ea309e4641414b82961a7c43d8b530dfe1b7435b8633035625f40e18bce83571a7c43d8aa5158221e4565842d0356300c14189ef1246256c502841303721304373837513f506ae34f887b154a2f0c3a28b531bc20b4416781ab0826070c2e887510d4f0a1c32dc3810d4d104e4f78a050982155c4fd41ab8d3e21ec5528bc3158221e4565842d11021c643fd8b531bc20c9c3738413038636dc66b81aa882727bc491895b140a130420989fa82971bfc18e86450dba14b4290859911ae196c6a440cd863a0024066814b11de259450f89e50dfe0e341718adf0a62118c32585a10b5615141ab868f130219543cd8bac871b260406386b7141211a41c68a17038634321c6c9650c261d8a0a5c14b05c636f44c182e31b7a300c1c6897c884f118c2d5438d8dae191417186b7071a277423488a2871b1a7437f86450b1e0b8c43d8879154a2b2c14181b70bbe00d456f84630b4216ac2a28357186e1b9a0a5c14b180636f44c1897d0dfe36f432286dd071a11a421348a395c22a943fe82830b6a06dc6c389e2884f1bfc32286dd09e21a7443d8aa5050606dc6dc85de82970c9419183270afa0b9c17281ed029624bc4788a191306031c34f887b10f2220c5698aa515962d3414381b908aa13c4213475f9ab234c42068dc1091111560638d1d17722ec46e0875e884f0c744c180c7050e06e40db89e70e1625a447980ef1b0e287421386e70a8a11942d0442791e2259c49786611ab234c46e08427114503be38580ef1709052e191832505ca07b40a540ef833a03ba0f6c5bf03861a7443d888110f22d4c552871915820a1c66b80c11a3636ec3fe878f0f5216cc2d681ec82971bfc2c782d105ca0b9c052854502962784472892311ce256c35b8b9f145e281436e84690ab613c46ac83e309ce2c74413414b95c21bfc32286dd09e20b4417282e7154a1fec560814b071a11a42ad84e70ffa24744a3890f08a924762ad8ac105ca0b9c1928327063a1d8c30283e30b6a35ca3b1c6ff0c8a1b7448e8c8304f20d8c2cf8692871b14844bc414b954a2b4c06388a2814b1a7c37f82d105ca0b9c18e887b10f22a943fd8acb15821b9c05284f10a420c34502864502950c3623484e28297277446f8d48814b1b7435b8645140a248c4ad84690cba02946ac40cd86460c7400480cd11de259450f89f31386279437f852d0932052c56f830d08c616ac1aa82b50166035a0a5c6ff0dba052c51740cd801203342a2838d13ea253446b89d90dfe2e7c5178763180627bc32d86d715be201623185a08ec727d417182e705ca0b3c32d89ef0d3a21ec3a2875191aa244c4a586e50d6e27ac2ad8d511ab1196e37f89d911ae253446a891312960c9c18e86b713d61b742ad8c8304f20d8c2cf86930c0a1a7432d89f0871b201418e82e3071a2c143a881c30d3a21ec4408aa50e320a1c6db80bb1982260c05e8aa5050e02ec6a18a0b0ab634c46d58c288ea30b8c2a287630dfe14b467a8cc10b1e16945bf86dc819b0024066896712961bfc29686b712a61d5417182d10dba19144ad81c30ea22b82066c323063a00240668c03156e27d44a688d7136e27644f786ff0c8a35241858adf1906118c2d585a106aa0d5c1598b7b0d1e17d4134844d0cd1352637f86dd190609e41b1859f1897312c3474ab7801220163aa8c030ec728644b4804f0a291d56296849901762d7a317c2790d1d14562328ab686eb11bc25584a906ea10dc69840cd863a0b8c1c68b05163a033222ac3e31ab10e3645888f5125e244c48786ff0a5a1b74517849902970554077c3630d0216aa066c69f01de227c373882705a20b94173887b154a052c32e8d311ab21d54052847708ea03346a48712829721ec5528b5306460b8c0778975113e1b9c17282e7064e370c0d58dc5071a052c4e240ef8d3e227c42f8827059e0b4417282e701de11546ac80a50d2a0f8c317841109c9115644f8de2882711bc25484e909c610dc2018d5881df1b9c17282e7064a0c9c2be8dd51b9e19746988d590e461cf43f2880510061d8c3bf8515032e371c3738323064e15f4077438d8dfe1b7435b8645140903be43d8aa5050e070c4418b4d1102042c22a80ef001602bc1c687fd0c32189420941ed83da09cc100475f8ebe1df40778197021537561738325064e15f46f18d310e7a1dfc0cb8dd5017637146e74dd591062d3443c842d10f62a94143810b03720dd26e7c9f50d6e27aa6e3c0bb1b8b12646e1c52d0a3a282a6dec0c716bd36b60d481c89b4f031c0864d978f96227c6eb4d958e122aea6c8c87b161e1cbc17486cb08222a941178d590ab6372c3bb4d8f89e21cba6c6c5110a1e35626b8c88b1acf1f842704d5595b61e0a6a7c4671319352e6dd8a269a87147424c474d8e9a158a699cad7091134a62b6856b1ab9335e01c803d1246070c10146518c9e19422c7c58f19ad33d6018803511ae14b424f458f813e028c2c785aa99af027c05185a899a31334660c52d093132fe01f803b095932e6398804a848f081c101824704e532ae27484e10232045427d8a3898f31dfc0cb4c3193c62fcc4ed4c2d899a14746f64a2b898e28aa004c009000a155438389a0981b17a434a84a895b3143451ec2ed0d99200638e880f1b3a04045f245ed98621b222aacad9000a26a42f688010a8a154c2a8854d134a)) (q (ReplayFast.packedGroup 6 0x1f0c3c28bb308de32a635b881e98f7130424c4bcf838a2f3a329c06900ce194a630c4ad153a17ba61bc61707b930a61d183a514512dfe187831100d92dd63e28696969711a469d43bf86f20efa523c2a7148e1ef256bc7b305052aee0bf819e956f10041c44a3797da172248ec9590032005c4344897837a28da3f2c6e903b631823cdc2ef0c821b2a3c8c5b30ff91d8e15f82b28eab00fc51f85148ea70ba427e8751850a2b5c24345d3830203e228ac43502ee289a24fc2a704a60aa21bac0bd05090c563838c7a8373174c2ea842283571c2c23281b90356031c18a81c3050e1ebc3db87b915962b6c44286eb0a8a1684278869f090e287c234852114110c56385858f142e2864473869f10f22b2c37586e90a8a19542d08b9f190628bc31741ab88ca1c2c2c7831513ea27cc46b89ef03861a7443d887916a62b2c0d586eb0dd2151432a85a10ea21a3a1b7c39703290c56232870b06de347c5e18375093e070c18a8287125e02ec668449f8e16163c50c88e70a5a1b745ba85aa86eb0b8c14181c3142e1d5450c436f8f5e1ee456588850dd61a7c2a28a1f0a5a168218ac1c308ca2b0414380bb1982259c50f869f10f621e45a98acb0dd61ba459785450b42370c2ab855d14021e446c941b988ca1c2c2c786130a2a0f741c08035073206e450f89f5018e1a7c43d887915a62b2c24686eb09e215142d041b98e16191456f86dd0ea21a4a077c763001203bc0dc831506de285c5a588f686df0ba460188e51246256c6e6849e862b0b3435f83150e160dd41b789808bc3006400d804286df0ba41b784cd13e50dd634f85e1123a0dd22f0c2e90d3e21ec58786cb0c662a943a98879159637842be8dbd08ca133430986891296244c32a8d910dcd06e60dc876305d22aec0dc87630f362ada0dcc1b90bc2260218dc15f063506e600482cd0ec61afc07783150e16163c174804f0fca2eb43dc889703711f9600482cd0ec61afc07783150e16163c02785e10a2a27ca3bbc55b1711178616687630d7e03bc3bb831483730ba40dc800881df1d8c174800901de17845bf8bad0fca2d2a5bfc9810d3e247643d82e9154a1d4c47d89331b951f961748dbd06df031c5d687af0f6e1ee456d88970e5e1b2c2878633159627943858963125616fc23284c70c2627fc34484670caa122443586e706de0e2c2af87e51a611786077876305d2178455d879b85d236f45d687b9112e33a22f0c0ef0bc226043b1879b11a2243c4a38dcc8f371d8c3bbcbaf00121c2c2c782e90e5e1b2c2788633009e1e6a2f0c0ef0ec60ba40048dbd175a25944f287b9009e225c0dcc72f0d9613c448e40ef8ec600240dc80ee893f0ba4266849e837306e41bac4cd12e906e6174857d099a27cc4a5891311aa1a7c6f08d9110f621e45878aa5085a2b2c263872f0d962f0c53e86e713d21ddc0dc837481df1d8c174800901de234c4a489e513b2300c4f08613073637b4278852f0e5e2e1444885e10f6606dc53e40ef81de2ada55dc97d1806260255bc763169623dc55d8ab7142d2d2e17487b9112e221453d8ce895770ba4658849f93e6300c4f740ef8ec603bc4ba898114f621ec5878aa50e5e13c41748cb081df1d8c0778031006a23bc46b849f156f13c46e940ef80121c2c2c7804f0ec603bc3dc88970e5e13c417486cb123b18cc3cd48f38c321b9a46fc45d1695228e20b84ee8f371c2c2c784650c260f6c2d586930d12176c225819b04ee09e400c81d481df0024385858f009e1d8c1748a7d0ea60a140db81b9017a1c2c2c78327063a119430985151296244c2ed8633170a03bc3cd86cb0a4606742788891111627ac2d487810fc22b2c2a285bb09c21b9c2198ca88f37244c4a5870b0b1e0c743198b8501de1b2c291819d111627ac2d48acb08ea15143898d088ec7002406680a48d5f134c6ca4413899e2aea0a5c381092d033626987051691029600480cd014a0b8c0a58a1f099a27d46de898282970b8c0a588ef12ca279456f864b082627cc3578a170d6e282423485af0ebf21ac3d78bad13011abe4f986b7141211a44c08bad018e1ebc3db886b15b616d42448a1b08ab0e0462644138c96130435b89ff141211bc2ab8d6d14360e3450b81c31a1d0e361ce8c4c82970b8c34f8c0310f62a94142838d018e052c4be438d85c61a7c43d8aa5050606e45608879159610b4601814b13de248c4ad84c10d6e27ec4be8a0508260dd4373414b85c61a7c43d8aa5050606dc0a541ed8ab61b9a0a5c6450c26176a052c32506460c9c2be80a5125e259c4788a1f13061a7c6f0887b10f2220c5698aa50e8a2b2c5a68bc3099a27d40638dbd03da0a1c1678a19037211543af814b036e361c50e8b890abe131c500414b8c661aba052c31d014a27940a5838d13e5052e37f84c10a5a1adc4ff86dd141211bc3198645142e070c2d78bf0814b02940a546af8cba1b9c218862c814b3784357869f10f62a94560887915960c7405284f10b36148468e876313ba251c48784691aae362c3fe47638a42166427886ff06c609e464188df08d2304445f40a586460c946f081ed0d5e1a7c43d8aa515822b4c37f86dd0d6e1914502892312b625744be8469018e36f43fe8487014a16f42ad875e835718cc5e7414b8dfe052c4ec852d0d6e25cc36e86330c8a06aa0a5c6ff063a052c296859b0a42) (q (ReplayFast.packedGroup 6 0x236c17a8ca311ad024646987030d4621e45658883169a21ec63a88e70026004400a8de110820474048833703360d841718c031049024600a8011002620d45528ad318ea239c4698de11082024426684c711ae236c23380c7091205b4143409191a61c0c00a8011002620d46f08841023a00c47058091056a037466088d7018e375c40940918e06004c00880151bc2210408e8335012211642d0852d0a42291a705c5451c160c743754e0b823a00d40178011056a0acc07d84b50ad60f54048859704b60d9240bc3610d0a0d7217ac011002600546ff881f05ea1aec41142f5802a004c0088dff103e0bd440b8d8f10dd37fe2378dfe9c13076c1598e07863a381632b86e89c0716bc2e64dff8aae12aa6fec45d0d1137ee06e831d056937de2ab86ea9beb0cbc6f8c8cf0026004400a8005108137be2838bf49bd31bf43564dbb88ce1ff26d5c467095905a60b4816b0dd532de13381f898eb00d401986130bb9047608e88d297b711b43fe4bbd81ce36725d4c18f17792e5e27e86cc972b1bec5804b5588d213f42434b2b8e0a2c0253cc4350bd123ae0df8de8919716c438b48b18dd62cbc3a648138216063c2d246e1818e204c5dc411d802a004c008811d0dc22caa424c4691772155c424474197520a1a370c013002200543a088ef0dc221d42688c748eff185c65846e18e8223bc37088e7006a00cc30885dc8dc3004c0088015006604743a088ef172a2104370884d0f7220940e18def050d1b8645f88cb0026004400a8033023a1d044778b9510821b8447588250c1e22c431a877e916300d401786f311c6134c6d5477f818e070c14387af1462348c3d988910f6e2d3456588b9116200945aa879b14f21b240f082f10a0e143c3908a3f0efe289c0cb8cb7165d2d5600a801300221ebc3d98a3111220aa436480dd01ce141c27e802311c6207c2648b5494f30ffc36546e1918616b40638035005e070c0f28c2714f20a1c320863f07421ed43d787b70f66185c42a8a3110d620fc1ec85eb054a2f6c2338b970cc21b846dd4741823a00c40198741118e0bdc14e4ddb842e373633382610bf51d0608e88cb002a004c00888250e82239c35c886f006a00cc6e588eb0c0a17726e5ca7b110b220442a8c5e8e83005400980111656070c16688b9004a1bc453d887b10f222145a98b0f154a2b2c518879b050e0a0c1788271177e1cec3b887e702ea22fc06380bd02361d0434a85cd06da0e220bac32b054e05d437542718c7e09c46a4c40d0d911d0645880250ffa1e442d88a3b01be02f43a04d238656038c1534d058d3e2fec2564cb1806a00bc23284c707b92cae35c886e948f235c00880150026207c23484f118210bd601a80311b9506a617a87210fa905b62e287fc823b232c467811d02da06a2126c4110ba106a645f801500260044433886f049a21d40d488e30a5a205a126c0110026005443788671bc221041918033018e291c152824d11ce19146c38d491059291e00a801300221ef43e28ad3154a2214142869f05c61bbc37a88e31bae1adc36e881f0c8a11a469188e6849b2cac0e188c283531bd401a8031002a004c008869f10f22b2c48c854b1be105b60088013002a047443788cf11963784420824d11c632c445f8a47004605b443a84c518e905b62a58323117222c401284f308d22edc52e880b159628c43f0886b0dda0a9c27081a9198e038c06f816c996300440098015023a32a6654886e948f233c191854d196109360098011002a233c1918a47049a32a2523c0130022005437e86ab0c1620b441287d98cae31da126c8cf0646005400980110992236c41a85571961047646788cb023a093446387d91bb623ba3ecc8cb049a231c378869f10f62d0c58786f1064600c4019829d05c6365c365424d8afa00540098011049a219c37882e9064622e44588025111a1a7c43d8879161e2a943e48acb0e5e34145328919165e351c117841103d636d2126c2e9064600540098011049a132426788db11ae20d4128c0e7018e291a126c6171615047646788cb064622e445880150026004447186f3049a210458f82e91b9a1cbc5d1889111161ecc3df8acb0a92331459782d905ae094451387d9050a0a9c09c811c849b233c46586f3064622e44588031002a004c01280110066376c14e886705c61a7c43d8879161e1f245658a310d9a2b6468282d7198a2cbc152850b177e09343a14df386d60faa6f8cdcb103d1d4e23487529bdf031c45f4d7f8a9e35fa075c0eb0955379639087d505e51d4e06387529bb700c40198dda9bc71bdc34f4de1806200cc6efc309053937762ba88c69bb70b0c14d4cc3864e330a6ebc015002600442788521103e11a42434409880e10245fa4dd5829205145f24dd385d222326e7c329198e1ba26ddc8b9116200943728257028236ec2c34dcd802a004c00884f10a0e205c43a4dcb8a4e12726e3cb0f1b7a1b225edc695117222c4012850f0a2211f42e485cd0c8206ec5ed4dc589060a1a6decad30ffa17042424dbb82d229026dcc5af15872b0c2e54dab88ca0f726c9c1c317b92bee264870915f536462fc8d8b8bfe199c0fb4d578b6216cc51d472988ce031c3948bb29aa3134c5a44d4983ca2092687c5ef01ca35d2686c387070a28e2684c86b111533d62338ce9976629145db4cb1802a004c00880e7054e) (ReplayFast.packedGroup 6 0x1ae4278836304320684121852d036e074c43a882908d200942d786d89013004436f82bd02661c041848085010e202442086dd145e191435c81d706820a74433c15506c5210600886df057a20240998701061202140438c8302b20d8c417c6b9068105660ac81a082671b7c15e88710586219c35b8701061209e41ac86b90022207c0428047008220244118133105e28bc322864b0cfa1a04369816101aa0e7c1eb482f8022202436e8c8310d220962a586f51af91b7e00888090e020c2404280450086021c36f8279104a1b74642829902ba0362412c64503ae0a5a36fc70106121ae436f835e9027055414c46df856e0d0212ac1d70539042e2a68584805f0e1c1c28896804b00440238041070211941ea8825002220a40178841098e008c266887508ce134c4338085106a022440387df0afa1a8443d8b5315a600941c08aa9073e106420f848917ea01a41fe80bf018a042c2d885c90b9a08ac390882f0c6a21bc28b86ff09ae1b74184857b033e169a012c4c70046134c4338835099a21d441486a110f62b4c5a9802f1082119c40387df004a12245fa80bf018a095408585b10b9217341158721105e18d4008863309e20224404857d10de145c26b86ff0dba2dfc1fd845f0845095628784fb1951042e01b88070fbe00d42e685d10b661c5c31c873a804b133443a8829070a0e1c263802309a6219c41a86a110f210b444088550e3221ec5698b5308ce00dc40387df004a121c05f80c5006a1b7c41685ad04aa042a36fc011008e0104113c4650c1a0f5a0b6c4ad086a12aa085c0c5017e0e141c38467006e201c3ef85ad1566042c018ca7310fe00c2085c0c5017e0e141c38467006e201c3ef85c70216047607285610955042e6ba8a270402089c51f4025899a21d44148385070e131c01184d310ce20d43508883169a21e4216888110aa1c6443d8b5308ce00dc40387df090600941e8860d105a16b4559810b02da18cc2e38255144e04740ef85b90402195413782270d1e28fc37f851110dd04762788037100e1f7c08e87130c82038443786ff028509560f182550bd505b608585ad156600dc40387df14e621fc0dd811d144e05ae0f186630bd5042e07284ab02d6042a0a1c4ab1752042a08ec713147e03840a1810a804b00440238041004900d60e08031837628e2017c83509a6219c2638023099a21d44128011018e119c02380410d4221ec5698aa509120e0423283d7174a184c414402588ca0f5a00ac1bd050d004e073810a8023004c00880151026009401a88670dea238c2328c7511ce00bc41685ad0062128437788250d42220443c8855085a04740b683a1171e17a42d086df0a5a148425488d708d2207a08ec013002200544098025006a219c4398de1108231d447386a110f6070c55286f511c6133446b8c1b106900d601286ef023a00540098011163621ca017c0250dde047401788ef0c1e2a3c469402f8062009463a88e7006a00bc37a88e308ca18341ee84cd11ae236e23388cf8b5e2882463c6b91045230e2698b00917f031c35088b995421222409c8d30022004c00a886f004a047437886f311de1abc471477f89a608c2018c011002a004c011803111c600943bf86f510cd1dfe0098011002a008c01284598dde31ba018c0311185104e07b82b48063005400880130efe219c26380150022004c439883518ea239c01280310de221bc3508de1198221ec42088d7154a2e9a019c7090825009645f8033023a009446382bd11a5009601284591122234c63a88e7023a00cc00a801300220b0443388250d4621ec5528d1f10461ae43cd886e88b300cc08e8015002600445a1887305821a7443342f5830203ea012c01500260044019811d10e60b044338c7511ce2094351887b154a2d4c0e182f51172009414380c308b21a542e585cd081e0db42bac0770e75116600a8013002200cc08e88730582219c351887b0ffa31d42d788e685eb31d44738033023a00540098011018e21cc1608867104a0a560e18adc8497134c35541ab81ba0aea0b6c035005e029623283d48123157437540658abe2e22019c01500260044412806511a631d4473811d0066185c3068867105a1a8c2d6887b110221e45878aa5159615d442088f71b26208c319832f0566076c0fc81ab04d2096c471870b08ca1a3a019c06518ea239c01987b51102029404888ce814b0194469811d002a004c0088b6b0d360374477816d106900ce38c806511a631d4473811d002a004c0088835014a208c1978b6b056603740ed816d10ce1a6c43d8879161e2b2c0198841038606ac10088e304de32c438580fb03360d92019c03100660bdc14a41ab98ea239c38c8a4f117200940e182710f363334100873f0f5a09cc125824914c905b600a8013002215d4118884109a2134c26588d711c6236c2838ca3148a2ee2052c06511a600540098011014a23bc2ba82311082134426984cb05d2235c47188db0a0e1b82052c06518ea239c34f887b154a024647b8ddc80cb234c63a88e7005e0054009801110de378442080651bd2219c34f887b154a20d435c88cf104a00240e180a503560a1c26680c711ad0196032861711dd01964698de1023a1a8c43d8879161e10b404888e302da37d403281a11bc237c417e870106c105b64698013002200546f08841023a0cdc15a80dd01ee)))) (q (q (ReplayFast.packedGroup 6 0x252449a809d12ba027c4b2894d8c222ab204fc05f12b21bdc5d7809f129a017c70d8958926b24d404f894d00be2564283880f1122254637986c8926b25444a28083010201fc6b7809f129a24d40638b5514ed2546041808100fe35bc02f89590de6001249cc6f70a0e2892465c5511711155617486ca818708a41128200813f232c4b2809f12c224e402f89590dee1a6c02f89590126020403f88b7010621ec4408879161e215456586cb0d92142c28684f71a5e1aec4a2871105d616d432b81e30bd21b9c3aa86e8813f232c061805f12b2259437b88f50142027c04988b712a225142aa869b10f621e45878acb0d961b2456c8cc305c60bac2858949147e0af41ae831d0dd22cbc6d9495180be256437b808100fe020c35d8d2f09ee28924a0c6050bf5030e465896500be256437b869d10f62c3c36486cb00fe0204041805f12b213dc697850d0a16259449c89410dee1a7443c8acb198a10b44408719013a257447a8093116e181451186550cbe19745138935147e08a411282011b92030c0ed8951195e2d9a511c941145a319a465c09d156a257239bc1b103ad15d600e81af1081052e010839e818703740738a8312a10276511887b154a020c040807f029635bc04e896500be256437a8093116e24d449c81c30e6e1a546c98e0b05060a1c60d822d081e0db406185748f8318d46c94737916e024c04e89650106020403f814b1ade017c4ac8935144621ec58786f50e6e25a43cd8ccd16a624e4138873b0f22070c55288f5050e1ff405e88ca8e6f02744b28083010201fc0a58d6f00be256437a80051bad0bf617e8be6851f198c53282531931052e04e896500be256437a8ae10e6e25a431a85af0f82253402f8959151213c45a9809d12ca1bd45ee85c9051e052a544cb0f013a259439b896900be256437a806294ef1aec69747c180be1cdc4b489590a0e02744b2805f12b21bd43e08a23813a259402f8b2112b11cde4a486d186121cdc35c86d115111cde5e08be712911bf600f80d6813b1bf44a689490e6e1c1c637809c8e6f1bf44a684d118e51bf602f895911ea024c53b89610dfa25a437986350a0e1b24448888b112a203c565883f184225442a68b6710ee2f942c383831afe095c4008d148dfb29dc4b08949010201fc04186fd151a1cdc6b789390c161ab40e182c1128224d460d87af184228c4511895094ef252453b89690dfa1cdc32b8c070c2e1ab2603c2c11282301c2a18c9894ef195c4a4805f12b2020403f80830a0e1c1c61f82c3058235bc4a08939126a070c6038c1b14ee326261fc05f12b21bcc050809f06ca0d9c18e82e3187e1ba270dc5070d91386607d8d288db7153423385070db612a264cc5ad0bd531ae31a85af17c6172c17181b7052d2ed627b806295ab06bc0eb47159462292a2ccc5451891163e05180a10c6631aa02fcbb515aa166402f894d0e2a25a405180a1013e163c2d384cf0a8a25944a4869b10f621e45878acb0dce1bac32a831d0d1e0d8c3198c9895ab017c4a6871512d21bbc2c784cf15a9166602f894d0a3a166270bc6eb1c2b05cc25546db8db620626a9c46718b51c9628886cc80bf1c544b4805f0e4a2b5637889648e4b017c37784d30b1d01866e3838a80bf2ed42c78ad508ce028c050809f00be169c2a280610dce195434884d31c2e1c946a9406195aa028c04f8bb500be169c2a2858f08ce24d444f871d16862ecc4a08e1700c20c544a4405f976a2b5402f84670e2a25a470a8e178d36259270ac4f10146028443d8b0f0d9218cc34987250ff92cd62168acb1669384e0e8829c9c1f227c44e880f161e36942424afd87022bf25b8cb7116a92b565da8951098e163a38ac6ff0b1e2b54051809f1c1e169c041807f09421c52708c6050cd1383e29085989c1b0a6c05988409c171a6c52d85cc9beb18d42e54ccf954a2c3c1788ccf051537c6270861b0dcd37a652788930d9137863fe8ddd8f7a292a6ebc6b9128936961c08afd0d912c4e5e58bea877f0f6c1df83dc84b30cbc15e80671b02053c0aa82e106ba096458982969b030af414c4d5d98be26ca694c2b7196e0ad2687c01f01b133ae14d829702b633aa17fc2ff060201b267fc29b052e176c2ee815b083e33ae120806c981b29d42168c0d095212bc330869508e211cc6874c0d94ea10b46064ce3898a125a658c42102be01b2654c4751b01321627786bb02f205340964b178cca15ac227413d89d213840b7813d162d320e2348a2098fb1b7463ac49d0bae0a725d4c465099a16823ebc2e905de0cb43eb8bbe974b250400c8017003621c25c2cbf31506062407c4b7f8de2279a57bc4650e1616aa56fc02d0056174256ec5fb0bf20ebc0f980469567170c1414aa1864628b41528a6b8caa2bda41ac9350032006c00b8834948f291415282a703ca039c4bf4a45949227f2008c01116fd28e60088d288bc300442f0465180221942517c01119fd23e60088d5c91df00446d248e7802233aa043c011010d0216008808480870044021408980220222022c0110089238e0088ce2808f004402348d7802223e2469c0111909225e0088b8490d300446414841802231f2417c011145d204e0088ade90130044535406d802201b236fc5570dcd04ce184834b102500960088309010a021c38086b70dbe04cc40f82bd1012019c32686dd105e) (q (ReplayFast.packedGroup 6 0x1adc12e808b062e34ac18e8381066a375c034806b063204b43cf84ee825b04b405a82549baf0f1430186b7062e0e041cf801f079e0f34347870d0f3e32142d1479f8d6e310c3cf8280863301a403583189a57375c451801904c6024c69585d50369228e0c58183114534ae30b826704c606d41e68ea9070209741358ea3036e0c746954ea984d60f140f84ea7932a28544df8e051d4b305462f4ea38dde1a3a750c70b0d1d2cce59988429d0f062c0c184ee9baf1aec74383cf078a0e5c046808f06820cfc18e808d003a126474d8dd71d3a3a842b386171d313a8624c8e9d0c2e3a6474fc70b17513a6635b8e989d3b3a3406a81cd00d9375e5eb8dd7088e13ba74dc14f02593a6672f8e990012275274cc69b001221e44e98acb1c093a5e37989a89d2b318c50e48b991721a6a749c5b50bd53a462da89f09b6736cc4c94e8f98c627c2746ce371d170af414b4e899396119c4e44757879e1d5a743c6130c2e3a1a736ce6d13dd3a1e35d808d003a00841cf8069025a0c5c18e83810c1a1adc27785450ace3a1672f8b3705013a0e34d8a17124a287a73fc34d06921a3a72fce5f1cfe287a72fc6f10dea284a621ce5f18850a0650b8a1b143e381414089249a5739d46958e811c160f82740c657142934ae374889f108e2d0c2e68d2a9cff1bcc5084e7d924a285a73dc70d0d1d39e6500854d142539be73789fa9cef283c2a689fc9ceb16bc2da8a149ce727fc2a68a109ce316bc6c94e6f8a9a2832736c507141939ae2d78e0a9cd31b244ec850713bd30fe28e8ba9099a11943858d43187e168a733ca1d09fa281a64dcc9b1931399618f8321144d109e38584269cc7106420e85aa9cc30cd41b24e5f8de2279220ac38f07ae10541bf4e5d899a395a72dc0f3097d34f608a8d3c9cb3224468a4e578c12241272ac4c31851394e4b485fe9ca309743474e4f866e024c15e833514ae0ada726c6910d1208ec13d4e4b8f121cea724c157033d008e00d80170032008a723c73100993916036839d092d210642080d900ce075a721cb0f194d39062fd81f5014538fe14d8299116606e471b458996c2162271eccf518361ca428385090a0a07140d445838cbe160a71dc6f5000938e62338d048d0b1a1433d82429c6f0c1c182806c9c6b11a42798bb09c671c1c6374e31898a12da55dc5ab15761682717cad111ed318e32b8c630e21351e43d8b0f05d2351c3974e2d809e0f52341c6830b4938ae17d82f900d938a630480a29c4f0f8c5204e2585920a5a658c32f0565017e02f8cb099d7017c6754cff80be33fa008c05f002128e602f8a388bc3017c2f0465180be1942517c05f145d23be02f88ee91cf017c473401980be006200bc05f002d006e02f801a91a7017c469489780be225a434c05f10d12e6e02f8b9a905f017c417481380be204a538c05f14e1202602f880894c3017c530406d80be01b2711c22d1bc938862338d5a9c3f183419e4e1d8b5a1722294c05f0a5214940364df58b5e37d20b2c05f003605926ebc449089a2f5a6d9c9bd03ca283a6bfc70518dd35d65588df685ff017c17f4d73848208fc14f4d158a0e018a660c6f31c352d6e02f801b16b532be02f80110c8a324a511c05f056e17fc51185fa995702cc07c4c73899a1262634c05f0a5614bc0364c67982a326262ac05f0032005c00d882298872dfc50f4409913e20f42a688770de6141c66280650cc616140a086cd0d92289c204822d147d241602f839b1bda17642ee8905084208fc0364ab783022ada33fc5a50cfe168a58bc3bd08ba2c5a61fc155033d30e627e86c898530ec425b4c2184f20d9a603c05f0d161a2413c846310d2204c36e4be781e60212027c05f009d0aae19182aa979f066c2d24bc583ea17ea5e0c32316d31ff444e86ec96bb30e4031437980be185c23284d30b42013c61b83db06f22aa2594cd090d912c7e4e881c3131124264848986956f02dc0964a5780be005c2f04107820e27b427e8a0290fb119c43e8697074a0e8c3e28a5694ef017c00c801b002e21ba511c18714c125a6134808292cb03dc25c408380be020a077c27d01dd25763798b1e800b09f400249598c722f3a29ec05f029e01b229cc53900d214f24a4c46919551f5e17887d6806b00ac01a402f805600ba4a2c03f185124f601e8d7491f3025c62148f591d235ca1c6c647071922de2da8bc48a2b00fc28a482d89823302368c36b156d174e05b85d2887b0f6421e83dc8b1f017c00c8017003620b217ac05f18d1028e5b4809c81430ecc672409f816e0bd204ec05f002e006c00c88d68127017c5ae4083803223e2040c323054901fe00e81d11081017e4a48a2300be1c1c02f809d12ba028c0508c5480bf29dc49e86d112ca017c4ac86f511ea024c040807f116e020c4b4809f0d3621ec43c8b0f159618ec31e858f14ca1b9c2a8854b1a5e1aec4a2896195b235622c7c09f0caa195c2c78960956b152c27b858494ef29dc5118969013a257405180a10102020c3808b290d1d2a365698bf494ef017c4ac89650dee09f4040807f010600144a28a8d04fa259402f89590dee00144a2809f0c6602744ae80a301421a3430289610cae017c4ac808100fe020c53b4a8d8caa29de6298a7681af007406b4a23813a2574319864514452a264208e0d003a34a2511c09f12d124d67078876813f) (ReplayFast.packedGroup 6 0x312c1ac82771d8b295c15a4ea7982a1bb2751c66704ee3a8219dc2bd0675178672f84090a8a04b41c083cf078a183414084eb0a8a0e042f083970932397c19d8ec51cb3279436cc69b10f621e45a98acb1d461b9a2f0ce5f0a8a0e041cf85e106761b6450b8a1f142227cc7538e588db339d434d887915961b9c7408e0b036e2a2415e86d91b7d1786034856f0ae212ec07a85e10086036451a8e5f06760af418c89e513c20a740db8e6a85030a04754c69b10f621e45a98acb1d963aa437544ed93aa270c19184ec9d931a6c43d84ed16a63aa475fc9d706462712754cec706463b22204cea90702102420e83cf1552125475a83c51cbe12dc3068e75067638dc75c8299036e0af41408e0b1cde3afa204cea9025a10243858ecc9d9f3b3c3788e3f13aa27fc4e1898110861c5619187149d9f275c50f89c51402260c599c323166528ce191869b1466292a766c3cf079a1682204c3811cbe102430687571cea0a0434d887b110221e45a98855159628c46ae8ebb1d8e0c8c48c8bcd0ffa12945224ecb93ae28744e2865714593b2649289d09d8f26fc6778920881310241e7839709320cec762caed1d3a034c02144099cbe0e041cf831700d218343ab84ef156e0cec57682810d3621ec4408b4316a62b4c58788551d7610240158e6b11c91026492895b124626fc50a89ef13f610245064ea98702310c6ebc9e50d3a21ec5a98dd713c130fe24c80d3190a3aa461f4ec39d06279a140c9d513860c8c1404ec1838626c275ac51d15513ab600e81d69d53023420b4ea7908e249236cc6d91d33285c4f789fb1cda354a741c06313c1016e02d8c5e9cff16bc4fd412d8d7604b273dcd5313b53946291806c9c3327d42338a00996f1bc44fa834d140129663508a591759212e4fa8d5314011e7e0ae815f05391a16046884a825b184c096434d901a2fd21a3c2e913410d061358e50825b185c096426393ce060e37989de825b060c1e6812d083a0e04293851d04c614a424a860d068e0cec71b834d068202343348e7f05310d3620e831d1d3238dc6c04347863a1c3472f83470d1e08dc11c829d06750d1e32a86e9113e211c1a6433b9cbe32da131c12d030614741e685290a4e0e0430b826304d6386419d83470c1a39d21a3ce5f063a183431782811d4e0d1c3cf86849c33097413583351cf5212e04783408db33a0c527892483071adc0c1467384f23ab22bcc4670db10cfe4f78d53142d09564258a4f15b6220434d89f317ea27fa0c1c12d15520f3418e838104aa062c19f818300350cfe30b825d04d6023c0c5833f0af21644347433f8a8a0c742b28eb484ab0e04096841d062e0f141e68aa9079e095430b8021043212dc278833f143227d45008a1f0b5e119c62d86d90dde310c72f81b70a4616a4036834f068a090a19fc021003e0c743068ea90caa19a4339808d067e0d047608e5f0b520d2c70c4ec195720a02754c44f003605f475486ef0b52397a754c31d05023aa418e8a7b10f22b2c53286351d01095630b82549d5339d436488911116211c56585c91d021ba212ac26b078a099c301825d07020f3418e868f0dde3aa419a870b04aa3a6217fc2ff05393afe34d8e0b10f227444df8acb12313af662884c5016612ea6cbce0513a60ba46cb85549d77271450e8c5f133535764e98d5d131129164dc8a45131d3ae671b829c825b184c0964eb7819e02e2758cc15116d22f670088bc9d0b3a244e58bb312e139f62da8d111c0939c670289e2825b1aec09648a38cae1bb2096c6b702591a9658f899e825b3ac445186a50e1604b41a0826b04ba0f343474d2b938a280450e89830cae292c60b86ec96671eec525412d8d4a3ac409688a31a560c741c08335006639c42a285670036005c53b882902ca1bc45994e71825a3ac474f86a498bb0af445946a59d6204b44518d2b18ba0d04135825d1cfa39c424986a49ce3228c1a0808f0af212641e28391153e02cc0434c5d9d6204b4695831d070239c41e785451d6e31747424eb78a8a182c75ace5f09d939c630b88a3063a39c474d84ef082e0dec04480d31d310ede25c84b714ae03d41db80469d67195c4f14eb191460cfc135825d1cfa0c742a28381079a1a3c37789e713c22cce5998924914702344514e7d811e105c73e84ee9d5f02dc07d4e8391021a6c4f24e7d825a022c74d8e71879e126271fc6f11cf91a961e6868f1cfe1bbc3528347053232de00489d113ae27544c4899f0c6a39c20ecc1d9048504b635d812c89db2ccc375889f069b2d0c74141838c2e3aba096c6b7025a0f341e283171a560d341e7861709da060c74d833f06820c743068cb71d62113c33985a11d320af471f4eb194ae19a473f82b6869b04b418b84ef0c2e062c19f8341079a0c74757809314ae393c15b83cf069a3a663068e989d5f15142b38e5f0dd6227c44e8b43161e1a6c4f98a17143e34545084ead8e021a3a1a6c34d1d593a6e05a8e9a9d5b0d2c2d5412d8c2e04b2755c009138d04b61e2826704d6180c12e83cd063a1a3c0968eab1d423a62755c3810d6e3aa637782810d3a21ec43c8b5315961ba4751ce811baf24944f3412d825a0cec1e2826704d6180c35b825d04aa0f34751425587020c7414082551cea09ac1e68e7f052e3a9c3cfc1b71c15095612e826b1c6e0d1c20c868e825b0f14133826b0c06))) (q (ReplayFast.packedGroup 6 0x24fc4b382bd18d505e635b8613132a195c1a38e75143205e453d8c491102151442a87c11cde1194266851d0b46067e61f849682f327bc50c892312b6239432b8e7514f6312443d888110f2215456588b702d616e428a8e04829b05e40a6819e8faf1194368c4c70b410d1e35b8613068e24bc4b38a1d1432266c6df89b10d3a312464d888110f2078c0f288551596363c45b4347868e184c36887d697471fa41c44b838e161f8e28e8ba88f83312476285e88da339d43e08ba3054211ec73a84d70cae3a645708b53161e1d144928df51706018c5f18a63081a08a40a486d10fc61fa43f9805d00e637ca764c65710a2227445b86e71d8b0e842a28c029d33195c4ad8923132a26ac53d8c49110221e442a8acb116e05ac6c7ce05086a05dc07780568faf39d43eb87c1932e26b43e08a148faf2e8c1508e750d762b845a98b0f0fae363c74c47d79cea2d4c58787d71b1f24946fa80631e1e11f443647d793561f5c4e8870b08ca131c2b28d8f0b413a664f78e2113f51f5e32b88e5132a2834736869b110221e462488551596154c0b587d71c092e8e35d8ba29d27070c6fa4347868e279a601c4c3096d0d1e3098e93068e27844c58c0313413a4e30986a310f62d4c35d89e10d4a37d23ebc6c90d9a018c31d895b0fae26aa73dc8830d411f96448888b10a62b2c3f28e929cb3393c15a4e518cae274a28ac5151b821ff2717cc8d138d375e2db85e890e702144398087057a3b126cbc32303ca1eec152452981aa14a26aec2e905ad1ace0f186b2996f15843764c91863a3242642c4111b692e8e34f887b110221e45a18b0f10aa2b2c6ae8ba3135a267462f8984974732145d18996990b195c6cb8a2d01de261a5efcab11c092e8e0778d969097286c4cc89c313aa150e62f81e50646150a40dc2e917451d5e3a286288db3206c37445298a5212722d2c4090af3169c1e885a482cb005c0b244098a3e39421e7c51d092d0cfe331874284ab22dc50d412d8c1a016e35b8617025a107402d884b073e0f3c3ab86bb0042007c27883810db2095472f852301b20cfc62e8ece84ab0e04425805b025a13c41e7875704a90cfe73a8255196e27cc4cc8a1713fe26bc0e1857884ab102412a8925067e27ea425c6bb07263bea36ccc431cf62792341c59f06c517864c681e5136d016e30b805a897b011c02184bc80b71aec1c8805a89d709e471582428813212c50f43cf89d604b21bdcbdf0d350cee4de8507136d04b630b812d06761adc72f86ef1d990cee77e812d0d6e1aec1c0833b0c260e3c1c887570c1a39d42f08e991bae10240db8e731d1a3bba19dcefd003e0dec0968c85079e0a0634185a2825b1adc35d85451dfa007c09683810502397c62185670aca15a400d827707260f3c1e683910c1a3a844b4891105761b6477442818d76151477e8381072638bc3068e5907020e4c30685e107220e3c2a28021025a38dc204857106760a0462e815519d90a062a28280881339d42048e99036e3a32717cefd0d760e4c2a2801f025a0e042b3856900360f343068e590ad215942b385450e1609dc347896901f60aec14048179596221a276c9b7179225d219dc5451e2a205c19d89d5143e285c4cc84ed0c6a0af44908e2f135d0cee19d8ec89e2b1c2c2b3836304ee006a789c9e51e231bd44ef4f0f9346070c4c64f0d977a25ca21fc43f089a1a3a785cdb30e22283a784c6f10b313b06760899a957b2af446a4efd8d763bf2783c63513c13a6674c85cd1c1609544f98a1f0a0e284274cce9914313b7676e80fa9d57098c7554915811e2452765ce811d953c160fa82b29a573afc6954f0395aa0c6414b4f01930a303c4ce4eff98c6278a77ec61700b53bee308805a9df33b444f84ef791ae2802768ced114393bd625b8ef3874222da73dce7b13b13bc63668347138d3bbe34d888110f221545658d5d1cee195c3888a2d0dce3b7c6d94eed81ce2f32775cc5f182a28b2774c999143627cc4e189ff18be16d42338dd89d673acc3e34ee790da2c9a772c0bb053902de05b804280b7184c02d4e779cee3ad2771cac71ab93b864eb89cf0a0e272276ec1891db93b7e2a689b89dbb06042774edb939e15344e54ed99396235c3974bdf910221545ef486782b6219a76bcd3512ad235e4fc850713d1071e72581c6828f22e40a38c5a83e302740f888d69d0b3a144d94ed58166010a769c2c911653b462838a0e9d97274451689be9d6b274c48c89c09d5328044fa89b11632260a095c12b010938fe3b685549897066c57b45e18bc2229672f80088bc327544e886a513ae17844e9484585d20b722f0c5e114f51f1e4ed884513bd178652d8abe8813397c14041ef856a0acc02181ef14ad016e35b805a86b30c8c4db405b825a0e0420485450bc23ad42b283cf079a18341ac86d9142e266450f89c31436016c49246d99d521bbc2d5818f0db10d6673a85651d6a15141c083590dde16ac0c786d911da24ac4b189d5142e266450f8a1b13fe38fc31a865710862e445658a7507460e9437685b91a621c4c2398a368db339d437889d7143223c44978967143a266c50089830cae1a8443d888110f2220c5a98855159610b46068b4d0b9a326437683a3074a07f4193893d114a04421acc3810a8a0d6450b8a1f1436249432b87c686b30e0475a85690ace151436c870b15ee) (q (ReplayFast.packedGroup 6 0x141c7274a9398d62a4a757cc6b1559053e05a814f01b1393e7168e3f1b323a244cf86a514ba25c271fca011d7e38fa6cdc9d31b36287271fc8f1125e259c50c89c51cf216b443e4e2d93ea36644e44e099aaa12126ecc51d099e125a6d4ced51165145e00b85169b37283c6ccc6f3001136363c287829ae706bc0224d4f9a9e263a0f7ce4f03dd0cfe19f8be89a83195c3e34c6b8c2e00c23f2c7e519821b341718299017618ec660863d0de62b645df8c6b113e203c42984870b723622635c6f3067e327260ac8910d950d661ac89c8981b376462f4b8b94c627825a7c237047a0d8a406c80d17c9212e6cd89fe900b074c2ef467593b236a44d0466b847a054403645a5881a31aa2cac9ab0b5a26b22bcc5e1054a26da294cd6f05d2315228bc019003620a2227ce831cda276468a89de879f06742d343c980ce14a2017c5ad14e600bc2e441fb84c206cc0fd431780ba20c428b426d82aa055c14c42558a3e2012096cd8910d500c635b803080b7062c6cc40318c26165450b80311cbe310c50f805b04aa15a42b381650aca15141718a1b08ca266431a812d13aa09b418b8c33135d0c5e71b8397079d09b632b863513fe16b44b1892b11da27cc23383c918ca217c448889f074a18ac36786ed04163632096c65704ee16b417c8e2b05ee3b1420489af184e210c53a885b0e2218a431581db07be0824136866b025a108a12ac05b0b2a00c46218e5f0c26285c37782e3143e286c3f1899913e618d432b8255169e27fc774831703360d541a283c910be224453186cf07be13c42778eaf05690f2623385ad0f010c5e3f189f305c615e42d284f1060a260437089ae84ab0b8c17b89af0386309c4c0884d018e2e2a02dc0311886397c3098595142e1bbc02d85690ace059413b8a1f1436266431a86bb13aa305442582bd066a0d7a02dc0311cbe016c37787e280b7165450f80311886397c3098a1714361bbc31a805b0aca159c2b4816504ee266435d89d51dd20cd41af82bd1829016e3098595142e287c31a8a1b13321aec4ea8c150b2a00c46218e5f08ca1bbc3098a1f142e1aec4ea8b4f1dd2016c2bc819d033616841e48317057a09541af43178cea09dc13c816500da0fbc22742558062397c23286ef0c2616546218a1f142e1aec4ea8b4f1dd2016c2d083c90af2066c0ce834f066a059412a806d1a820fbc6b94255857a01ac14c8e8d01b202cc0e68d2880b727fc4cc8a170c6a286c278840904f230342cd819b009e305413c846513e60af41af833502ca09541ea805b062e35ce335844e84ab09e41d0844b04aa3a844288d7315a602ec5f24c0d8e1e30525a7c9d51332119450f86351436131c2d4819b182a131c4258901096d165635b8b4f00621bc437786131cbe286450e85ad0a3a259c49788f10fc61194266899b0a8a15942d58a0113061a8443d887916a630343f783a10b292a5654a82828b2b1654716430b8c9a0c2c36e4b4f8d6e2d3a6a0c463025a108c750834107de19a25a7c0310de2184c50c8a1d0b5a27d472f8b4f098e28042338a20923b006c48e4c039c560cc41b14bff96a62a946a087fc9707007406c4b4f88ca287402786a110f622045a988550fde2ffc45b458d8136025c2c649618a2228f23b6c9590eda1e6a4aacc9904a61ba219fc5510aa62b644b08bbf067e1ba21e2c641169d067e36485551dc105e60ae829e80631adc5c1867b02f2184c50b8a1b09ae287c35d89d512aa151401887e31ce600240cf83c5180530564d782e918652e0e35b812d02f2184c50b8a1b09ae287c4aa85450062279435d89d5033e2e0c452419f8a8a067c739819509e2018c5878ec892ab286c32b896311da25543738c1504a900c64f98613142e287c31a89991436279435d89d5006226bc71f8c26806323b44958963143600c44e182bd0f82214444e8e090e2100c631a85ad18be21445a98b0f17b624941a38063070a14440184be180ba28fc4018be08bd319841d285e897c3289c2298be09ddf0af41594ecf88a6161270dcdaf0c82386a762c3310666059274cc63f068e386e3b68e1a96b7005c5ad4df388c2108a6c7c1bb040d17962f284a892030af41d883ad1c9e24040f74d4983c6198c64c4c6b8822172261fcb0f16a618fc6a48e1c8bdf00fc01e85ee9847103c364472585e21c924afc50b0c7e1b221e7c4cd079d1fbe1c08c2300b51cde1198736833f133428e819f05011f562888dd50d990d1e1c3863f0b9105e61a3861302f2265c50a87ef15c230fc474892712be09f45a98b0f1bea24940318be3038210340a48ab10e421f5437386eb0cba356417947ef942a135c34d887b0fde30fe35b8a1c8fdf1514474892712be2d4c58787451bea24940318be3045213c4206814900ba2efc3fc851514c6160c2b0855313fa283c4f184c708ca1c2c2d04515886237ca0bcc3470c26195c0bc85150fde31224aac6e7113a1d14587889f108e2d746fa892517c6298c2068229029210bc4aa8df28fdf1adc49b88c113361a6c43d888110f22d4c5878855159637d4492806317c622dc1478e05045210340a487548a2b39d428a47c196a62c3c63545158d6e1a7443c8acb1c0a220442a88b710f62d4c5878657193607940f18c490fde14540bb843503c61f023f7c94702ee10d43e0c03d06e71d1c3f787fd086a128c1b983a68a2b) (ReplayFast.packedGroup 6 0x391e12f825b0bf513b627689e89c7b37ec0498a610bf538ee02280470bfd355600d80191aa9383672981f09bf717fc4b485f88e53111c22185f884a3179439485650d7609421dfc4d3077d37762da862a9baf276c78689b48e53179435d87289807119c43587af0ce909d613a8c028fcb05541b345e58bca38cc3f2436584ee0cd41b24c55801231526d2c65713e117862f089f09b372394491895b148135560238043097d1f9635d86b70fc934ae0f2898a9a231a4c344825f04f533fe36686cb0c6a39b2657c9d90a0e279a543ca8701262baa652c043008a0ada1b2c36506be055c0d04c1998321ba21ffc3ff0d9931ae6aa8bb69883119c5d98819154a38f22f0c5e118c530fe13186e68a37119c28d4b258c8e324a58dc06703a62022494c3a31bad1cc63988bbf009606fc10345098a12064e0c98586875305b41d445e58d321aec2f24729963609422f2c72913e627fc50d8a1108ce00c47398c3f125216b450b86b7143e141c3af8e0f1032179437349298e5227fc61f8a1113e6119c50d87fd113a299a3afc50715a62c3c6d28dee8e531d7c394892915eb185c5564929933e1adc4d88e9700111d7e4f189c70ebe1ca42d68251122a32044d086b713b227843088929057e2c943b149298b5a2784308826313be2bd44f3475f938e1ca44ec82510d6e245464089a10ebe2bac3b182bf12512c9618c81f8925338343b4c1af03f11d7e2a289db08ce098c68889288e531d7c39489f3143627543b48b250b6a00c44ff8a1b1096217c44886b70ad2159c0b28545143e0ba423387fd113a2144495896311da1c2c13b8465192a1a4c32a86330dda1b3c315850f0a22082c2f48d588ed31ca450d85b50e521da2592c9e50e531d7c3948b1b8ace2b3e30b84d308ca0efe02783be90fb1c1430b846516491ca639486b70b6a09f46cd47298ebe15143948927141e27c447489fd13a6119c3fe87810f0620ec44e889115b6301c35b8ed116ee2872394c75f18821adc2a287291396275c74489c9139e3b843798971176e33d440589b3159610b41608b671bf63672394c27d0d6e151463587290fbb1c1c58d47298e5227e450089b90de63b643ee89188e5321f44bd8a13137a0ba4394487d959e23c44b3892f1d7e21f44e24acf88ce1bcc5674c6b9c9e27d2620c9c7000a1adc131475f84a2286c2da825113aa1adc50f82e913e627fc233875e8ed327cc4ea8769187f1adc72f4b7d88c22df2603c0c90a12121a3b4ca1113fe119c567876896ef1bcc5bb47398cbe1ce23e3c2630f8d2fa63788c3e97c315f471d4bc78c2632ba12cc30104b12dde69a8be883d710e40f54b3b9a6a2f8258ac65d18811ce637987388db71bcc36d475d874a1d720f7c2bd03dd2a4604c8a9089d701ac2754873811221ca0b5c5b502d52ad63798ab4945f1c2c60348ef83ea23ba339c64d0ce514560fa8a2e86171c0418544018802145257cc2bd16ed017e120805e959f141c684872e94cf153464e4a47818e2ec2128c6b704a12916142886b0f5d214e65289e884a331ac1288acf18d61f9442987070d55214e26582509037305c5e647e590361f9415f89c713c6098c429481b89ae279c131881b13b11f9663586ad0e0e279c4ef89c713c631ac35686ef148a276442985070cae23444a3890f0fca262a429c92d0b6a195c702889f136a262c4298c0e948b31ac356870718d61ab437784d713b2279c40dc9e313be141c77888911126222c44a880f10c22b2c41f8b150706221c2a985b50cae271c56586e910d60c944a3890f08d6289c3fa8dc1041e2f1a239c47314cd0c660e88cfe84a331ac57c8aad04a10c5e20e85d884a32be418c831509ae206c2be8a4513ae23c44b389f5140226c44e2898301ce3afc5e682510f7a0b941738ad317723aa42068316948b291c4f489cb137226944bb832305d2031c14287af14622912523ca471286274c4e4890b1d12267c4d9897110da031c07387670f7a20640868d23093e0aa40b6874303ca391a523cb3b148e26b44e0897f05d20c8c1284a479676119c523899d1bba25b2523c46705d2291c4b785b50cd5291e17484670646094443687bd148e25aa59dc9f111aa252c48989a3136e0d6432b897505d2292c3de87bf154a1f24436889f06ea29f46ae84710dda069c106855f0ac228a240dc81b1cf234aa40dc3190b7e206c4e988e9124e27c477c8a0f13fa26b44e0854d0de62cec574481b9036273c4e58e890de615346b6481b9d323bdc4fc89b9134a195c379881a9d33393c23380090de626f44bd8ddd864621b46ee4e4f9b3227b271fc6f300092be657c8c6b1c3538b632485d89c371c141254af993ce2be44f14db390da227257ccc6b063227644ef850704c6276c2338e0f15f12bd628389db136a119c7078ae886f30afc356431986321c141bc4a9388ce19ae43587af17590cfe1918de086332a4c4f189df1526279c18c8a9304c63aac15f89d9138e24b428389e111a2251c48789b5131616b470d81e51d320a943de87c30f7e2c3c41f889f15b20cfa18cca9313be2a4c4f18c6b183a2bd214dc14f05320a6c18c866a9a8308f40364af59526279c5498af51526098c741888b15962be61318d4095eb141c4ec4a9398d61c1c7578a930582366c57c8a13141a273c4d48993137a36cc47b832315e92be657c8e2d1c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab44ef860b155a028c3cf804517aa1ab437788af0536279c13e8947121e23444b989e1136a27641ef85870a122004448889f12a21b345bb863f1c450f7e41c8acb10762c3c3668b6705c60c7414b876315d606bc059429b8542128413e89df1bae0a6c4ee871d0d76227c49843b9904e224444f84e109c62ddc202429b88de279c4b989b519262eca022c79f0146182c55684f110362e1c15f8bd50536131445d83b9108222cc1ef80450caa131447740458bf617e40f9837d008923be3e3889d0e8a2e2c4f348b39dba3a1c575484190360afc3058bd50f3e2ab44ee89df09ee279a1dcc81b057e028c14d88bb0c162e1c26280fb150e0adc33281f30772011214dc79f10360afc5ea8f2b0d76182c5c380a3155a0a6c48a84b30ae223bc15b429b8c161e7c278881b057e2f5479586bb155a0a6c05184ef0e5222cc15b81f31082007c793806b1e0522ce15f80a30c1602cc72981f3030e1d8a059c8b30166210248ac2bf122a32043b18aeb03e636a400f891098a31aec7954b959e66279a40dcca1172a182c55689e71726182c55684f713ba328440d8b9318a2013c580860b155a1e7c5ca86bb195e0e841e3826313b62d9c2a6889f0e3a328c4da4caf8bf219dc1ed4c5189e2328462880d31709206e3058aad0f3e32845ca826313ce277c27b84c512e626d44ed89dd01ce153435d89311036271a651ccf112e52e562688b949943182c5568b9315021adc4ec84f313b91aa63548a8109962e52540c60b0f3e2ab41318b931502279c051860b155a27844ec89dd08d216bc6848d149503182c556879f04c6028c35486bb19422a044488ec29503271c3df89b501e6076c5404ca18c162ab46578b92992f2ab44f346a98d521aec35c879f0c162ab41318cfb04fa2e4c4f389b513b627746eb8c938e3a227c79b46a98146182c55686a8987f0f1c77b4b938c162ab43cf89de95bb27e423389ec8f3f182c70d46b18aae1d3a354c3c713b2276c2338ef686f30de478f89e8878f24b44e342ff99de2712146ca050c6a282a093c8fd13ed028e30580a303a2361c0938d5f0cda1aac26981271abe182c0518319057e00840e88d870cda31bc35586450caa191c79388090c661e7c2ee8aad04c63ce41e3826305fe053c146854509de33da146c28d187d0bfe17f89d91c5e22745878cc113cd0f1e249829d05fe38bc17183c6824f0e843548705024d1aa630580a303a217741e186aa824f028c0e88d870c8a18cc3058319057e20245d08aad0dde1aa4336894103b606cc6c2879f024e035424c43c7913a2c3c36589e6824f38a44ef81270d76048c67d8301063a1bac146c89f0e3a375a093c9d9024e24b414682a513690a363de87bf161e227c6608e791261028e30580a3003e0f1c56e828d014619b479e43c78c16054405143799e3e325a19ec49d00be0a62146c0a30c160de40a8c3af02a1099e4f384fd13b103ce49682a48147182c05183790d56054426884d3078635843058e3b01460de40a883a10d5a1aac0798b1b155a2c9403683c307660f1c2ee85d9051a18cc0b380171c9a195472d80dd030e32844da87c7113e1efc5e68127139d059e7238b9282a3362c6af41279396272436d89d681471c1437d80f30c1638ec58d8aad0146022c09381211cb603740c380f103ee17ec2ff86550cda085c2ec8b8106020f0c4ec86b1136a1f1c44f87bf0e3a2f3465189ca824f182c58d81668147182c71d8b1b024e05440518167912e324c03641518bf60cf43338016824f357c33281668147182c71d80cf0df603cc05182bf01fe02e409381290d79028e2fb80cf0c160a640a880b9014603fc1338f0481e7182c71d8ae3150203cc1da8dfa86030c0417040f3811603cc6c24e5b82423ada079c0f30bee07dc79d8e5a9e7b182c1c985d89e77062c5754f398c162ab44ef46b18d561c1435882c313bd3cde4488827123223444a384f708de138c27084058d921b34202813b1c453cd64de854b13753cce27b86bb13b9338e2788ce29e63074c0364f2f8c8a31625a4c7071691064e27c81929e5b27bc50284f314193cae0838a0b142613cc4fa4f298b7a1ff2793c72907e9298619b8a609e4b0ebc1c983d69e4716b45ee4f2187560f5278fc46908ce27da22bc3b308ae0f5a20ac3af08293c7605e82869e372d4c6fa81bd12b22c3c2d7806317c6169417887fd0e7632a46da4441888211342d4425f9e32176412f83cb0d113c662ec83cb0d253c5e4e68555134d3c5637f8ba89e1b076c2fe4ef7936a278477b89729dfb08ec12083629df718ec31e873a94d329a41524ef98b5e278277bc9db149616bc5ba4dab870212326aac0171aa9127e0d981f682db1cec5df871702da03a424f42338466085a2a7cd0310222f62214c03f007636ac48b416d8e8628ec074816c81d7153c07541678c0e37ea080c50708ce21ec43c888316862b4c216883f02822f943a78d9d197e16142c3842902ce040447c4ef1941a1bdc50c4ee9846e1a325b7ca1916de2872716c6091c593b660e885de881b103420385849da316bc50c437f875e0dfa764c04f07ad3b160e785da9d5f1a6c52d8e1c9d5728644d88d931335086650b8635143d076610c81d885a718541694841908222ca6ebcdd713b10ee61dc85f89d531c1c5474e9983ea17f2729cba10031393e224844d0bf1) (ReplayFast.packedGroup 6 0xfe635f84d70492276c0fb84f104ce13dc4ef84c1092e0e046f68397072227841fc8635094a3abc4f144a595062fcc3068b170969128e0fb86c902ca09244ed81f70d4221ec17a85450a96277c515886d13c50bd643c8acb10f61fec6f8416584920bd44e386b90d76279c4ee846913b2276c0b284a313c630c4541860d1c9e12d2251c65710010cb60fb8c2e85eb09244ed81f7125a1a8443c8acb191a19546e48e70849307dc4da82f513ba1aec4e38249154e2b2c5188919094a2f32124c9b505ea277435d89c7078e09240fb8e7d0ffa278c2d789e10c0a1a7c43c8acb1462323432a8a6885eb11bc12481f7136a251c48788d10aae0bd444f8c870dbe221c02086550cba1d1c3fe8d7b1df216f46af8717074203a468242f583ee2c72124cae103ef26d44b98b7f1e221ae41e386b713ba07c44ed89c70f762f3406e84c7097212ec2a283a1076a278c32b8eb10dd907c60738a4b181637fa0f7c1af03ed07ae0ed8940837f11a4594416588de11a44ed84c313b1027627b8695161e1fec4a8861f09c1020e01d803d008f0aa448340418dce095c37540258dbe26e2011c2c30e121ad200dc27d13c227640e18c028033107c24b40178046163c5ad84bd02ca006400d8017008e010404186f10dea21bc48e82f5004a35bc0df8829038616bc350887b16a617341c08226810712f40b2808314ee1a7c43d8b5316b602747498517037f008c2c780190036005c02386051c1906a631e82ef0d9505ce287863b0d91027625e81650d3e21e456581730046163c3748655013905ce18e80171ade006400d88730046163c023860d1b21029e1438283028a08b40d4408381062d6c25e8165002e006c00c82f5004a35bc34f887915961ba407788c68107195400b801b0032008c2c7804703e100de206848480470bd400c801b002e00dc43788c7097a05945ad801700360064350887914622b2c440885510f6295c0418d6310e216d445b87fd00460c7415d40238cae1bb42518545004500de5ad84bd02ca006c00c80170de21a6c43c8a3103de21d401b882303d6358c4594037897a0594378869b10f22b2c70284bd02ca1bc434d8879159632740df80190036005c0f78875097a05945ad86f10d3621e45188acb1102215443d8ad3100e1f7c01b86e502ee16e4124832d03ca296c60781730be216dc39182a90e2e20dc0538b551762141c2b1432d8036006400b8a57010614a2124c4bd02ca2d6c378869b110221542dc831d037e1f9c00c801b002e07bc43a887b15a61f7c01b8d4903c60ca42f588710d2a16dc43987171ade030468e84890a1e0e2a0dfc0190036005c0f78875097a05945ad86f10d3621e4565888110aa1c6443d8b0f100e1f7c01b8a871ade1c940f582cd150224543738177065a078c12485eb04021a540df88350e76143c608432d8fb61d1c19681e50be1245625e81650de21a6c43c8acb0032006c00b81ef10ea2a1c0f58a81100e00dc52b80830cc2198c3a3832b0a5329fc43841eb897a0594378887b161e35bc3928b5b10f22b2c3e48aa50036006400b8807006e208c29480ef1a8e24540f586ea950f12f40b286f10d3621e4565888110aa006400d8017100e00dc54389150dd62cbc33185450e8e1584011cd5500452a1e5ad801b0032005c4038037063a21cc5d281e506520cac2f88746950312f462b816483df12f40b286f1150207ba2f8cb890cc210d42f84a8196b612f40b288850d3507be00d8017003221c423d84bd02ca2d6c378869b10f61f245528b0f100e1f7c52b808303de35bc53f88230a522f840778d471532347c3978dd316be04e46424a7f865e0aea52dc695181e1b943ba4945899a2cb20b9c8791462079444088550bd60aa415281730b6e17c42dc871901ce03a44a28a3b19721aca48ac4bd16a2059247cc38311f2161a471c4f308d2297240fc6f7176914266ff8557155d12f617a8617097a2ab46b744bd8a121f0c35d8d2f0032006c00b887514b62e94023804111de24742bb883509e6212401184cb09791f0e2688b488a13296c5d2827d0032006c00b8823064624544718023106a292c07387bd0f862a943c28dff103e1adc53b8529050a02ec284891d0de6315248ac0190036005c41189150032006c00b887514b62e941918b5b0b1e09440f28d2f054a11a443687bc94b7006c00c801705ea0b0465248e3898a238a48ac0190036005c023808314fd23be2698617165922ee22f890c916707bc438481b88e2206a44dc419083a169a44ac82f01aa20b225ac4b5031237ea420ce4f1bf6062425d46a985360afc35448018de229ec62488810a8a215477a475988960f6a32cc3e70cb218a2065c6a114b637d2030cb0f15a611a45cb86c9090a08b40a2840f177e1c8402e87590fd201840658801103716ec3fe406180160182400cad31ba23ca451d476395ae3052284c4cf1a85011635f829b057e028c3058aad15022e4c284804513c114262f185450a9a30c2022c29b057e182c55689b505360afc2848b930d7e2a04268804f008a182c55680631122225438e883f12e6276c0858cad19e1142614d82bf0d7e2a04027879f183e2fcc1da8a83170a116c0c48c351d791016623897c853710143cf829b0c162ab44ef854d0c162ab44ed429b8c162ab414d89db080b132c44d43df951a206214dc60b0f3e)) (q (ReplayFast.packedGroup 6 0x6442c18876987b1c2c2518dfd186930ee35d828c8777128c1dd80da986b128c00b82770d1530c6251868c985f18d45064c238c7a18d46cd4c0b894218d47374c098c6a3bc2601c5611c2d2e2631a89fa962318d44f74a798e0e34e2511c335066e005a40ac63513551e8631a897c8edf1c2c71b836106be067413c806c8b8b183422d868883670c8c483418185ee096415e832f16d60acc0c082e104c206cc1198b40830317140c08b7e8b8b02dc0c0801e8b032e243308a788773288c159427b8d362c44392419f8b8a3712009c9c700260ee43058c031392302c5568707133e1e84352897118361edc56d8da11772272a009c0131806132c7448c0b12e227241dc860b138e2ab44cf8bb7102a1ee460440139806132c7448c0b12e2134c4e789c90772182c4e38aad133e2edc4078891102a1dbc405842d018e1c1c4e5801b13ae09ec18a863313663a140cf858100252c2e2678b0a98430afc14d40fb830e03ea595c4cf1655302e6058c0313912c062688b00983f06bc0ea4c0b88f6302c2be801b1dc1302e60589ce91871c244614c0b8f3e0ee61dc89c697df132454243b993a60ee46058251139a272400d89d709fa11a44b8894d0b6a2fba60ac4cf150b18445424c0b8772271c38382d287730ee4601c7c3138d0ee612889cd13a227244b883b918061dfc4e34c0393a611a42d68c0317dd30263528c1a8eff0b0c3bf4bef98d6267a1dcc9cf07721bcc5f743b9939e13cc2a589d308d216b446689431216006c3c089d7107a050463583b8980713f45f7c01b13ad2f560de8b850f212ed65658cc4976314440628bb0975f07cc0214ba58d3e21ec587850f1846354a126c24d090929065f4828f14812e4e2a981690b0d0186569806116a92e2e0608286970b1a545ff4acf898624123f3c3b5098e1f9a2c8c545096d09d62958c690b22164c13a41518042054232cc69901dd03ce15080f2825f16d432c41218f3e2b3a069c52d1e290216069808481eb048404240db81ea021205ac0b50109007e00f812e803b007406d4131803a04c25bfc01d025d03e600e80f881f7007407d40fd803a03f25bac26713b9245648a89f0909313f442441b583a206d25b8ce6713e12d964eb89c514021f944c14b5f8a0e2eda094c1290109033e18c80cf053120ce23388330d3d2d6e2338b3496a31a54364847d0b91040643c810115960102596c22d1a4d20de27b8836964b0c4414c4b1d83862fc258bc18b1c791dae268876a95d7327445b8545074238c253bcedf1379297622d83da8e371c6c5b2415986ce0d7c0be815887770eec2fc431382b608f4149831292bb0c8c4ae491592fe281c5078d3b135924461f38e268037185c00d40d99d5a03623a5c2b50566244400e81f88df7166c53b46ad8a62204a355c1df0e95163e2c789ea87972644234898c80371bec35584d10df61aac35686b90d6e0f2c265837900360afc1618c3e80371bec6a886ab09961ab435c86b7079633ec1bc801b058229743c18adb0f0a3a1448a8aeb134a27a44fb89f9169625da575c783169a22f443587af0ffa22743c28adb095632fc47e8aeb12da25d44b7896b126625ec68f827f01d60c8c6818bbf0b061bb2575cc09133a26f45a589b6922b26ac4f7891513f5297673f80f10b5e27bc48ac9bf12fa3cb467a401b93c216bc4d0898b0036276a451c08d011619a23fbc7af050502e605c808481e316bc4d5404381e2010a247c32311450f2e30886fb0d560f2c3fb86110c8a176c0db85d907021bec35b89150d5a097c16083530dba13c424784cb04f633ec1bc8aeb162e382452e85b513592c5e4f489b71d223022575c97512fe16d470443cb8fee184432285db046e176437d88690dba1ab41a983cb1a211fde32286fb0c221a4c2ec83cb0d55096e134825b0d15097e78c825f0bb51c6e265860f076a1c6c22687de80fb10c410887a30fee01f42ae840086cb022c1b24aaf8c262c92546c64514712a1e31a899495030e542ef4a7f84ee398253bc6d7184221a2534c52d17dd296e16f88c709cd295e3d2886294730c24496c7030db924766d583d68fcb039c5d98c0b179919f6184882f0cfa1f9414c427b8c22361c6268b0107960f0c78c86890bfe08dc43a81d484bf097c11b827a922b19144a686fb0c221aac58d8f1904be09ea432c6ff10d2344436e84630021190e4328642819f033c04248c78f4a1f3a459c4cf150921d6010801d1ae617d42ed487396ea0a92438c6f3140521be4d489f919d225ea41bc6f30a9630ea068c0d1010920d65b88c3884db09b40d048298cc60c94374482389ee35c46534807937a24644e743cf8e160f3a2dbc5b71af10d161a28e4890030eec3f3c4b70ad61f7e25d84b5096d1f6e6348e448dcb176c2ec81d3073a01b235ac0d50a5e12622f8c23f03ad163e2a589ec8ac72b7c47245298666005a044c3b5097d021e0c58c3c810b02140448087002d145e715833306c5128e33384a2897b11942d344a5947212fa251c665002d0fe66988cb7144d0cb624b8499072e092606a806c83ef13346f6416583ee26d40b2824913ba1aec4e383c71cfa278c19680f303b60fe47178655128234944f043f983ee2ac2124c1650492276c0fb89b507f2279c35c83c7094637241da860d0caa17fc0ed8c188947278c6d98e7087f307dc1fc8baf0945) (q (ReplayFast.packedGroup 6 0x1afc34e888110aa39d41ad88791596160443d8ad3150e1e8438586990c66116c58882550a1219e462482ff0c0519e634c863302ee15743748603851a195401886888bef18f464e8e050eaa22da284c35b0c7605ac611425588b62c4435f813500da03145d8846716aa2e2414684c704a9116e6348ba888a70af43b744098a06332a1adc08719190bfe23484fd012618ec56587e10dce1bac020830d09c205bc21985091845024e35f80930de208620bfc46f1441024e1df86f3185d021e35f817f0432021c379879f185d021e3d086bf010e05fc10c860b1e0e2ab440a8093113e1ecc54382ff16222e9c62a42ff8d7e05fc3e1821881270d6c35f808705fe024c32a817f043228b41ddc6bb00250d6e35f808705fe024c25181630caa05fc10c860b0c760a347838aad0e0e20543d0835b1122227c37386e90dbe156c1948b8918462c0c3928b1086b71afc0bf82190e0e182c04382ff0e3a0d6c5958b03185e311c5c4435b8f66203c35f817f0432182c5568815010e2c4462a80c709fa11a460d85c70915024e35f817f0432024c35f817f0432182c319868908a20eec00984090d7e30bc379817f04320d6c3d08c2f0d7e30ec35f817f0432182c04382ff156a20f4407871d1696311c6498b1087770eec61784098d7e05fc3cf821887771afc0bf82190de6321c1adc045102905fe783835b185e1afc22d86f10caa021c17f869f0de21afc43c817f15960a34516845286b71afc04382ff0c1a0d6c22d8a7b03361c2c378865502c618ec31986bf10f621e45698b0f159628b43738a650776151419484710b4e1a4c27882790d9a31a42048b11051a2d542ad8145184511c60cd870b0cf2118c28b445b8c1a18cc22d8c2f0e161194344445b8d7e116c14686f70afa1a7c43c8acb0d7611c222dc6f70d7e021c17f869f02ff152c27b86f710f2220c5a18acb107e05041c1817e86b718340438633094630f435883bb0c06005c3828b890bee205422d85c51c3e1a341ad81ef16811c1630180170c1a2b8a301c4a30c66183461e8c2f0d7e180c1468c0904ee1a342288c2b15691ac635f808705fe18cc3068c3d185e180c1468c090a9635f2301c6330c1a30f435d860288e31afc04382ff07760c8c6048c2f0d3e21ec43c8b0f08e1180e35f808705fe0eec1918c09185e29ec43d8879161e2b2c238ca311b9e11c22fbc6bf05fe30246178c0b03222c1434f887b10f2220c5878a31176a20fc0418d350e7114262818bbb0276186c272417f8c7633140bf44718de22cbc375863b0aa6308c56c83ba88a71aec1ddc63513a10e7e2a8865d18910c6e3058ea885630ac430141f58ad615b400b417f8082308a043c0870143199405040938e0e3c1a043c0930c1a05fc1d78dfb010e30840fa8c8100260ce418d82b483eb013c4774087810e1e820c8c6f11991021e35f83af0c1a17e410c86f1010e2e2432a80930d3e013c43d887915a62b2c43b8a65185e0c74113894507022c4458c8f0715da20520bfc60d02fe06442518e99002d064602787a1010e2e2435f860d032220540fa839f04320eec113894507022c4423388be8777021c31a8c2f17121534229439f91de004c6438c2e83eb1834049808717121afc19c82b50d7617e4146865503ea086418dc2c11e0d07d6378869f159a1b7a0c8c191057a3c1a0c8c6bf1842086404982b5063a1bc434f887915961ba432a8ce482ff0e840438b890d7e2a1c3d0817f185e07d410c8c090d3e21e44418b43159610b45a6883f117a302c4198141095e12a40c88ed7007602bc34a84710c8218fc01a805d1746382a0fac087171230bc610881503ea1f0c78341f5990e004c35f8b110d76119c5af828d101610b4358417f809e18cc35f8465063607d410c887d09a61c145958017186e05fc731839e83eb151423283a10126021c5c486bf0c1a18cc1dd86890dde1a7c43c8acb085a1bac254831d08de0aec14681f50ad2005a18dc465009e1afc3068633063608641dd86890e163c1a1ddc0930caa17dc15d86f1063a2ae218dc46509a61c14595831a8127024c783431b986e2aa42d0409381260ebc1d983a101ba021c5c486bf0c1a18cc18d8219077630f4232870b0336062434485a70d26195413c84090de2142414643bb81ba2e246178c0b0de6322218dca230e0e0b0461a8baf0565024e06e808717121afc306863317a2024c0bd81870312010c02785f90bfe19541578f07063630bc60586f317d6142434f828d043222bc61f431b8c1a1194113870b071e0d8425e86930ede08e4715831a8127128c67240878c1a0ed45e8808701ee0eea043c6bf0c66021c30683b5009e1e8454184bf09762c442a284c7099630bc10c86f70a0e378c43d88831e0e2b4c41f8aed0b0a205422880c71239021e30683b517a2021c25185fd03ea0ab41588093183a12942e2845b0e1a0d443464ca18d16336c3344c9396062e22646c6351429321e13e857d1901321671989e6990336646174c179dda305c5744c558d7e315417f4c578de630fa62ac3bf1cda2c443058aad102a30bc3838da10f422e242a68cf4877f230c02787070c6635fc30b846511de0efc2258688987f0944354858b8d76002400944538d7e302434f8b43185e220c41f88791596064631d863d12b623940a0805d177e200c0c8842b08a506464ad89230b16) (ReplayFast.packedGroup 6 0x3a4c3b98db688ff18146c385dd0c6611fc4b183cb127615fc4b3839b12961bc453d887b0efa250c51284fd0a5d15fe1e5893b08fe258c029807300aa01c4028806f07ca366c0e18555952e36da23fc47f0a7f006c4b3447f879624ec23f89470aaa14fc4ab857f0f86252a2bfc5070bda16322aac53f0de6255a29fc095012e2cac499894b018e04443b38ad30efa2d544a1852f8d76254a23fc07300e201bc02a80510c66308c30385da87970f2c4b1860b155a251a1e5c3cb017624cc23f84dd812a025c088447f969a39ea1e5c3cb12ce377c4a343cb87960a74171888d0c66361c04343cb928e1bc46ef8966874f15344ab43759b7e2dba169c00715c108be2dc81df16da10dc1d3421d80da31a45a241c98a5e2022077c4cd15ed001e01986bf000e09f445240078066001c4c080ef00660ba41ba81c3142e2a945d689f3050a02ec29f40ef80662664003c57d154a2c3c17486f10d9a03bc117877d06ea00ac58782e90d9a1554208821d0ffa08ac2be8aa5050a11fc6da81c9000e244a077c375161e1bc42aa822b05d21b34208802b0efa1f24552865915320a1411780ef08fe0b4a0e4c375161e155411582e90d9a1044015877d0392180a1bacaa514f90b4e26e8db481df2c3c2aa80330f921ff407786211ab9072658782e90d9a140c2aa84110efa1f241e5821d0ff9001e587855508f618f41748be30d9a10442be877d154a2b0453e822f1b6a3bec6bd878905a6001c01c88fb06ea0722169c4110efa1f2417482d307961ff2169c5bd0c7a0b4a267c92b11da28a220dca090dee280a169c7c91af6188416943cb89ba32a40d3884485a734f416e421d8456392c2e140bd9c9e2c5a019c3cb05a600cc05e8c1513c102f60198aa511ee262a019c2d307962cac267877d0f922a94174827d006629f414280bb1a8602f447b8c15140a35ec4918909191e2a9414280a902722b0458788eb0a0218ec36740bd954a0ba41428a7d15821df43e48b0f130e25ac47f89971322323c19180bd0b6e357410e81a71a7a28ec28087870d9e18fc0e442d3954a0ba471f82d3141a293414142d39c7e277c38382d307972a9458782e90afe0f2c20d85070de61cba1e5c57f07962c3c1748cd910e216fc67f4871961e0ba42aa863304a22a944f786070bb606dc141457f8afe0f2c46182508aff276455282e90afd0f2e58782e90d7e0f2c5ba89dd13b2243436743cb961e0ba435f83cb1e5621c4367872f19b2243631a890c8797230c55282e9079627ac5d6897890e31afc795887087970f2c48689d913de27c43088315136e25744f68b0d06f221b2486c2e908d213f44868aa5175a25f2486cb0f05d21b3c3198ad30c222ff42ec43cb961e0ba435f83cb16e218d436743cb85d216b43fe890d13d624741e5487190e21cba48ecaa516a6070c68d8288921b2a94174827d08d23c3c141477d928e1df44a5890d12c6025404b8aa50e0e29f449b81c312b6184418a8b03127e253c49980e717a63bb2486caa500aa0144038807300a601bc4868d9b11ee24da486cb0f0de21554319877d18b2252a3becaa50efa031c499477d85d20a122e1c5c31b5914fe1cd84cd09350dd61748375178609f429f8deb0efa243435080750076220c5a68197021d243634c86bf0afa2292477c36d1b6122fe2818bba8fd72f4c15443a98d3e21ec58781c30d922e146de40f997e62a0c0c480f8838f08a40e38bbf006a1fac07083a91a09194636e8c7d01aa1942457c5b310d517de31d85f690fb08f40ad806c89a718fc6f483468047134c011487788be21be1cc83dc90bb21744f447e390de27b21ecc3a107b11ec63838da08587098c022429b85860a6a3d0c01b04c51d66231852b15751c162698a848d6303940708a2882670d7c1b3817d026606821efc3df0e9d19de2688e568bfb181c2ec42af95060ed41ed82af0cee17f2079c25109a203cc4da81218c2e2e1a079c9e30242227c3df898b03ca03cc1dd41218036094444386ef04c631bc3f1856702410c46188867991a60c3c33c431198b2194406a831118e919e646981d3053a234c0e985370ca212542ef428b8f620a2a301c5030e7510660368c690b42106424b45eb88de37822acc19b002d14264bc80c713d513262648d94889313dc23788230c4a2ca2118c087137e26d41188b2b099e2704027865708ca23bc61b83a107022e42118c7071602261c4de89c109a208c416186f3133a112422dcb531d25112644e885115d6299c4dc43bf96a62c3c2e486c90702338a1b9c7590cd10d6e237855901ca12aa030c4fd00c10bfe2b68964851b112c33440938d8e1212043cf070d7e095410c87c306b61afc12a8219010e09441468b1105fe024c73a865708d235aa17fc6bf04aa086417f83bf185d0bfe35f825504321c1c2a68c6f17110956049869b04aa30bc049835b010e39d443d888110f2215456585ef119618d44ad8c9d0e22381445b855304a60dca12ac633010e1c2c23280930d7e1a7443c8acb009e09542a286990dce195475086890c5e09dc018828d05fe2c4463484cd0b56312c0ce801700da112448642558e161a64049835b010e39d431986bf150e1a7443d888110f22c3c42a8acb0bde1604232825504f218bc34986550062312437485eb181e0a3433c81e30a1201442818a3d00ad095623280870126)))) (q (q (ReplayFast.packedGroup 6 0xec48f86f7040a21e456588810e3221ec5878b43121e00f401c88ad12a21b2c37581410a160b8c47f8cd715ce030c48181b71bca3a2c0d9410d8076247c10281ab10f100ee01f8031124e133472b809903fe00ea04cc047125e243c0118255125500ee47d88ff124608144408719007200f410181c1036e00fc66b8903099a15f44878031124e013c01d8917076a2a0c5f988bb0ada38dc7468cab053900ee028820511062d3443d8b53004624ac023892f007e11ec01c803b115a0264087810d0d2a11bc09f8a250b4a36d2111c05b0b51081601186a1125506ae21681aa83ff011c49780230de224aa023c03f0062249c0238d370c8a011a084c03f122e00c44938609159d011e47f890f008e247c01f852d0d72242c49185af007a00e4084890314720c2431981ff040606dc6ef80d5105d07fe487803d00761e5c3ca8b531462172c15581b71d16241a084c0231256248c01e80390545011e49180471206008c495803d00720a8c47f4047804624ac01c803b11f6042402380bb021a2d344418b20808f243c01e803b15f2011a084c0230f7624aa01fc03f11fd026e13c88688107128c72040758dea2ac4578403f804624ac350891311062d3401f84b1120500fe028803f120e00e401e88810e32080c0db82050446220c5a68913004624ac03a803b115a243c15e83cb125e1bc447d810d021e031405d829f05c638dc5dd83fd0a0e1c8463c403f807a21e451884dc804700fc48f8023085a04240d58916807f00c44938b2b0212008c21684291225008e01889270c1e00e401d8765121e00fc0118b0b120612b4489403f921e00c4493860f007e240c04d8afe807f042448b891f0a9a243c01889270c1e00fc3e189130e9e20843e281ff1546020a0ffc0511226202c084891708ce301c2a68839111601d4456803f125e141c6f786f30db62d7c08586cd0b0e101c59641098062249c04d8da0806316d42f788590e5a12a408481ff120617bc42c83a70062245c297890709962cfa297c7c5007a137601d82a8895321643e2872d0062245c0ff83a70bc600f401c803b0952240c47f8203036e011c15f8b07151112a642b8b4d0952244c258c039007612b66d388fa895307fc1d3803119fa245a0ffc92b007a00fc0ff86a0894b2abc71b447f8986290a1d3c03d007e0e9c0ffc1ff11010e9e04d8b631255026e383890e8063026c018891f007e00ec2a684af007a20740ffc855168d00c63938031125600ec01f86f103fe38e448941ff806224ac378803d007e30b463f8922806300c42f181ff116609420ffc03103fe20843e283a7120e3aa448743a7807a00ec15583ba83ff247c0d5c54d007600fc25740318bc600f401d803f006224ac0ff89230b5a2db4428885716a61e140d58913074e246c3f78dd9123e153425743a7807e00f40ff892316da215c3c2803b08de155c25841ff8062184449541ab894210a2084ccd711fd00c62f186990062026e48d846f007a00ec01f85b518c102663508bfb197d025e028842d1b3a03a45658b5b0082352a04ac4a913ed01ce00d8a0880e328b453b86e680df143c395405580a2009c537804c80a3014449b4053800e2c9a028c06f00e2014c039805100aa026c47a865703fe258c084896714f621e45658a65063a24cc037807100a601cc0288055013623d404c809503fe258c084896714f6220438c820503ca24fc0ed8883169a025c0d5810e8213251c029807300aa01c4028806f074e24ec04d88f50d72250c2a1893f012a025c57c82bd079602ec0db8db70f2a1e7453a8b4d0e22076c15b80dd021224ca1e5c3091d150e9e04c8095074e21ec440887911061c642168b4d107e08140ff89630796255c37a86b712a6152c76b43cb80de01c4029807300a2015404d88f50d6e254c1e5894f1266137405d80c7105a252a1e5c46f197a179c3fe43a783fe1a844b142a383862b9a0ffc94700de01c4029807300a2015404d88f5012a025c30b8e331d5224cc4a7893f01ce07943f541ef8722125a04dc09b03de258a04dc05300aa01bc038807300a2026c6cd83cb036e36dc3cb8b531bea14fa0f7c3cb036e155204dc2a307960e9c30485ff19ca19542518667035e07bc04d894f03b6258c557847f03fe1bbc378894712ce066c19b8b3108a72d3c0ea41ff88fe06dc0ff855712a61aec4a18ab10dd20c7432c894708a624ea0ffc099012a1b9c44f879903fd11fe4ab86f50a9a2d8476b409b92c6025c04d80f715ca129454f808912a6255c4a5854509e61bd42c443a78c121e7c00d86771aca255c4b3894b074e1c6c4a742a3876a253c30483cb0546258c3cf801b0146255c4b3867712960e9c2fd8d2d035e175c1e08ee903a90e9e28384670caa1bcc49a42a385463cbc4b386f105460ed44a78e57099a255c2a687a685470ebc1d983cb155e0fd41da894f074218244a582a312ce19142ec838107820f0c23f84ad00da08dc34986ef0dfe0e9c41944ad876a253c1d983a100ce075472984ad1066354c2a2855709e22e744a944ad80ce1bbc37a8d1112ae06744348af688ff19142ec8381178e1adc4a9855710660f7c37784f10db90a8e1da894f08ce0e841e581b701320254350888110f21c64565842d03fe12b40ed80dd12821954532831d05460aec49f43cb879624ec2bf89670a5e11fc4ad452f8386) (q (ReplayFast.packedGroup 6 0x227c0a085850d921b342aa840b0c1d1e662da82b91abe286a202c64507ca18140e988648003002c00084048977027c1704207898e12ea013c0270056081a25dc3b50c1a2f4440080db09751bf64bc89cd1dda0c8c222cd230e71034e23284cd0dfe14b42d580d3061612640ce86fd00da11143cc48b38c260e6c2668465009e0f72458c6f50d3e21ec441888d03222c3c667883f05de197c32e87b70e2d22261f184fb09c12166441883f10f22b2c5c94823857a118c22e8a230edd1fae2328af70fcb19cc43447e383862b0a3ddc87914622b2c01f887a8e4703344f1843313b21afc13189df04fa00240098b950f76222c5658c9f0e451eee3f987648f6f142c31d89508e471aec42c46a990a222745754611886627622fec0b31cb1170632b85b515e5162e14387af0f6e21ac56d85c1091510ce0668032880b1fac1c5416f880a27ea039cacb0fc21bac373804109c2138c0b7843300ad00ce23d80330b16315c039458b8bfa227c407889d08d2162c0198507090a18442838b0f15fa25422fec0330a9611a426b858b0de611ec35485fd110e253464e89148bfb00cc2c586a908d2141c391863317fa17f2391c54b0de61b9c2348709994e208c44884691b451aa62a584690de6141c405880f0fc222446f889508cef2224170458b8066162c438854b08d2141c33b889111161f8427080871b4620da2c5c47b04a21aa401986f30b151c1658787648cef1bcc3b243bb818e0182083c89f13161efc5244033806638cc4ef4033806611ec128810715ba0eec30b89df0e0e2ab454786768067277c23d803310e22b741dd89f90c2e2ab452a8b55101610b4382403388f62b741dd89f90d761aa400989a9006620644ef87058c2e25ec5d98ea9137919de3f189bc8c8f006c051c9e70c8e19dc35489b10c2e27d40518a1911e21c1c4c18da1140238643cf8a131cf21c1475489c48e0b1f943914677819a185c33b8c97136119de32382511e5627d443884690146286450e85ad18d6260a323c7c313cd10ae21587ba89b719642e6449f8b6a31aa051cc850e0a127c05189b10c8e38644fa84db138a280473c898316ca314467a46478cee127e24f84db862a279a24fc9c5140218544c189e7049639e45a484d104a227d424f8cf5129a26c2125c7090495127e27884db1e550986130849e862f191c18b48ad80da38dc0ae8298877722b41dd8c3f19f522b63e181fe912b030406484ce877707fc44a88ad0dde0eec5478a768777225437788ad15fe3a5c67d86f313f21b8c4bd8a4b0f7a001c1dd48ad8c2e225635f8e5e81331a6c566809887670ecc52e47f18fe221c642c8a0313ba1c246a8485980e627ac3e189dc8d331bcc4af40738d3201cc43889f70afa33ec23d8f2b10b226ec44a89a719ea25e244acaf513b921c671989dc90b3185c75489dc90af319c374484582ba2c9241cc813125912d66e48bf31506183433284b4905b225453448219d4a123a402c64d14d1082e106820b0e611fce268861512091fbe2a284ef19f51fae02e87e88fcf036c694412189a204823e2c7f304a91eee2148d768f4f021424c4405940a10144df479d841e1b6a3ccc5350c960e5c6f94797905e1b74469827902b11e567988e8c8f13017c24e478781aa201403643138626177a3c2cae309462f1400b477d829215fa3b9c637014d1d9604386c88eab1ae472f474f8d922b643a6c63d0c7609523a3c1370e611d0e27484e50c0613e4151403b8de620f401d473f896210e239eccb313e11cee0f28bc8899f12b412a409788520952011c023012d014602884ce838f008c02881c680c3008c02880608d63008c02886b08bef01442fb473980460144458473180a2008c48840578046014402b472f80a2008c520407d8046014403e43f980a2008c1fc472d80a2008c475472b80460144686472780a2008c78d40a780a2029a0b6c02300a205b2391c051188111ce0118472801f008c007472180a21cc2096c023025900be0288023005d1c7e0288de48e37008c548471780462cea389c05100461d32372c0510046399236dc02300a234f232cc0231aad160e01180510b05183e0288e22827b008c028813c8c0f008c0288d0a8c07008c65440358046014401a45ef804601444a445ed80a21d522f3c0231b81175e0118d888b8701440118b148b1b008c0288d308b1301440118d588aff01446da455580462dda29fc0230e3d14be011871289bb014401188d88963008c38b44ad804628ea254c02300a2289a21cc02300a21d1a214c05100461d0a203c02300a21c8a1d3c02300a21cf2155c0510e7d0176028805c8547014439d429f80a228fa12ac051177d0926028893c840b014401187388407008c0288baa83cf01440f340f381e607fe4ef854d13b506ce44b86e4835711342bd414b8c1a1f9a07dc2b701f60aca09fc16513c9043e634824918e5043663484cd065904266348c7a820311bc076c5570fc9030e00d89c4815f2e0c056cd0f1da9026637380991e6a28b44e740998dce314c79a8a2d1399011e0a581d6807f014401187c9145a24641918bcd02ea10e407680af015a1ff431382de807b0b8c17b86cd13ad00ee0118041028223e201cc0511646375471140318dea0402011c10d0046042404c402380a200fc0188927021a245c5f985450212008c4958047125e) (ReplayFast.packedGroup 6 0x281c4c885430e9626ea11fc6450e1609b411f430182060ab43858301066209b42cb868106c50cc6180870b10e2282401c89a70fca1b7431985af0fc62642180c871141200e44d382e313220bce0e18a94855b1c2c15688130a62118c32585a706ae1a3a156c70b04ba09b44178681196909b6231870b145e20e4343868284bb1c2c3f286dd079e20ba0e3c62b0c5a16ec20184310f8a0faa081c039134e21c450481c714161bc4081845d032e0b4c4e6410390e228240e38a0b0de2040c18e80390afa3a843198a7b10f621e45878acb14623c5c532832f137605d41538cc711fa1ce20e3c103063a1c0c2328ea10fca1914325882f140a204c1e78545038e26420cbc3310a51040e081825d0072269c4388a0908ba1a1c3408017145e0ccc0298a0a82070d0c1a8831d0072269c4388a091322040c2a28197065e27340e38a05047e282c37880071a7d08fe3f28600838f21c45048039134e070c59c8a0b0fca1b743198db8832f040c12e818b03ea15ec2a2831d10e228243428b39027f1ae45054103932209e41a7834906a221c45048039134e16a42d386fb09e231a450589eb0de21a7c43d8b0f000e1b244e6863307520cbc3448a051376181409f405380a6273201cc871141208fc3788038812721c43508a08807321c4504823f007226ec53d8883169a21e42168acb1102215438c887b161e2b4c411857d1322069c4f58979009e024c50381c7140a09b44fb8379023a2d6c3ea8613032e040c45c83811de60f5a081c0bb0206360471c8e3707420e647644197855a10a43bd8197022202ec2528d80855b198c35986e884db00e415689ba838f024c503823f007226ec0d38979132221c45048a7b10f210b4440885510f62c3c5698b531b5e3524156815193d621c450488dd13ee0de408e87d501fd024e11f80391376069c4f58979132221c45048a7b10f210b443d8b0f15a62d4c13e85e304da281415689f706f21f545d28df510e2282446e81510376024c0e385b114a109b601c89bb047e21c45048a7b10f22b2c15e8555155e1dba08fc3370edd00e64388a0915621c2c4388a09047e047c32a8a2d139a2644373854514f621ec4408b0f10aa00e41368a25033611c45fb4039932221c4504823f14f6220442a887b15a6047c32a86e70a8a28b4385827d08ca09b40cd85a70b5213c426384cd0d9a27dc4f58ba5007109b6251835c823f0c0419e846510e2282411f8a7b10f215f443d8b0f06ce09b416689791102215438586911d4218cc51286cb023e2814302835d1321047e0a48b5304fa23741e481b704521c7c17985a50fa61a542d985b10ee212b408f80df1dca02c21e4ca730c1a281a1b3c2e31c6e1b2c23186331d410cf64c88871141208fc53d888110aa0cf46e4835d98be281a19ec871141208fc53d88790afa09b4166897908ca26442168a3110f62d4c38589f7067a1a24306873b140d0cf64388a0912f227dc4c88279047e09f446e8633144a22342788149067a01b444b83fd140a1c7c0e08df4867b11940ce83cf01de15141bc8bb2860321c4504823f14f621e45188174847f282c11f83cb067a26ea11fca0b06021c0c184823f0dba370c4348237039a0cf44dd82bd104602cc3398693056e17d4694423f847e0c043698703067a20bc2f88ad51376067415e882314fe03ec0fa83ce867b21c450486b912f227344c88543140e2a6c5188eed029627da180c30103a621a454643018d7227341e589bb1322150c1f28a06855b0ab42638335144607d461442ad840e281c15e887114120acc0c081db139a2a9c250857d159629d41568e05193a2d1c19384350e250ab64148207140d09b65188acb1b9e1bf20e5c87114121a7c5a186bf11ba280c7958140834f21c450481a708361a7c43d8b0f057a072c14b8e8d05c60e5c36586330bbe021a0e5c2bd19e6072c108caaf0f29072e0db88711412032c50241af857a288c1ae826d02f639620d3c2bd19e6069c6c08297009e06bc74e879500da02142f88237099a0e444118ea1014a29843b741af899a14ac5a241a7860a38dc63484cd168906662d685810e5d055e0d3821082a7051438f415190e2282444688dd0c6a08ac155878b039616f4710413f940e22144c840938b8e024a07fc6f10d3e21e459a8ba5012d03f66ed82e080bf182448284d11cba2b3c1cd85dd036e2e043198645112e066402f81d1036206bc07e82c71c3e03fc35d813f1ca615cc09182e102ae063207fc8a51db60d9a02fc1990c122b3c48284d1073635345c0889701aa127402f82990592054c1e486451c5a376c0a880b90d7a03fc1998300833318245c088970c8a0e6c716833d0332353406a83c9093a1af40a98ddb06020ab419c84a3128106663048b81112e2414268839b0bba07440f98ba10596250470f801714460664336867110ce1e241b1460f866a0d8a1b3c9d5133e275c4e58971139e2334458413f99be182471e817d1282223c1cd85dd170239741c688970cda19c4307849d10fa0d9c09f460f82be056409f433d8c120ee41cd8e2d0c1217745c081f3183e013c19e80d5010a10540364555863a0cdc19a86e90caa38a2205cd910bf217fc0e888751d72107c2ee4231910620fc42c838300ad00ee5a188590075030e06182310fe6102a118c433046226da205c9b70866030a0a0c83d1122))) (q (ReplayFast.packedGroup 6 0x69600d80a3034a069c21986bb13b213241608cb10b1e076c53c8e8e834f10cc66c84c913b1069600d80a308661aec16681a50d5e27620d2c0a3086621741bc80391e56336421982a100e6276444583150ec905b62198646827f004c4ea412d87d20f8c26740eb856e15d469440798986126201ec8af025900e64ee813f141600f44d388710072106c50480eb140e05b434f887b10f228c45658b5300f201046e78cfb137626447498a05031718143c280f7011101e601c8a0310e204fc505841b14121a7c43d8b0f007a269c66688dd0f6e06a402e8803053e220c41f88791596062c03c855302d237e20c5c1810aa212a20b6c039027e05b40b1854510e2282c20d803d134e280c46e87f1030321ec43c8b0f15960814373416d82da28144388039027e282c20d803d134e1fc443d8b531d2626420b6c0390aee11340b680eb140e0ef46af416d807215ca075c0eb141604fe35c89cd007a00e4501887114121bd401c800881d700f44d3803910e2106c07589cd000e21ec3f8412784a6015a075c8710072106c3f888711412220442a887915960b340818990812b0104118403d90e2282401c803d13ee09f450188dd012a28140c0869b10f621e45a98b0f146210b409f8a0b0eca2f8c6fa81950266143417181b70e3e3a2c09389bb10360aa40d280ea827f21c45048095140a00e401e81810d36220c41f8879159616bc4fb8a03061204fc1e581b717ba1c0431986dd19f613c45b38587063a063c598413f937621c45048039007a060434d8879159627dc50186b915d2273204ac181027e26ec01c803d04fa280c67b80951416069c0e54095807a00e45018cf713ee21c450487f110f22b2c216818b0dce281c32a86051e5e17e41bc83a1012904fe4388a09007200f44fb8a03027e27340c08ab115d104fe0b6813e81d72b64069825508e603aa0b6c8710072106c3f8887914620a8401e8991024e05b41bc82a900be0794503416d90e200e420d87f110f210b401e8a0313ee25e467b8bb281d703ac56c80d302d9065631e8229111904ce285863b1449034e31e82eb111902662c18a2c807b06044388a09007200f4350887b16a62c3c04c8a0b01a61d941c084f1032a3caa04cc133054226444388a090d4221e4518888110aa06040d580390d72273462f8099010229ac503403d8072280c4388a090dea26440998871141206ac351888110f221545658a31007a282c35c89cd15420d7201ec871141204cc351888110aa26440d586bf06ba21c450482a10d4621e45188acb10f62c3c30980391abe017c20586550cca17fc5508b1b155e3cac29e809904c200f40cb82e0835700e4501887114121bd41d0813310e228241da8a070b6a0dec4c841818072280c43886f5141104ce4dd81810d7a21c45048039140626ec37a81ab1322076c38083cb036e0c2415e80390fe2220438c820104de04ca0d5c9bb057a21c4504803914061bd47778a23063a0adc3f8887915961ba432a8e05140e0ef4158418b8dea299a069ca05010e248201cc03913b9024e0f787a680a7119430986908073014c4388a090072269c2be88dd0e16024c319866f0286282c06984f10316169c1e7819b112e1bc4251869d140a39d44468a0710f62fa43b68eaf0efa11f46ad418b8a8a014c049814314161954438828b1411050e33786710e16192c41788130a6606741b185a704d6062c226801681a721c450486f1012618cc4388a251411024e0a184f101a6282c232870b10e2282401c89a7012621ec5698b0f154a06ac63482790de21b243498613010d0a2e3788c48835727ac4388a09132211944bc804f0a12304424683790702306c26383dd0386184c502414390e22824350828b140e119438580d31416264402982f3028603bc5d4819b0355050e4bc8039134e14240a142f381a6282c4388a0908ca1c2c0298655098e3c242d0414390e228244f58883169a21e4216888110aa21ec5528039134e014c32a88dd13ee0de4494880d0286143c28880e10e5a306a145c0d3141621c450484650e16014c32a84a303361bc42cc85a681a721c45048039134e1c2c14586dd05c625e40698a5913d50a2e4388a091322119438584f10a5a21a44f582790d26184c50286a10072269c0e18871141221ec5c28c1112f1079e5e68d2301be079a11fc17704a61c4a029c0530125054623286130d11014e0a88053140e264411f8a0b0072269c4388a0910f6220443c800710aa09b6565810382d616d4378858118be381464e817700ad014e081805304da08fc505870b0072269c4388a090c0a30f4344868b08c609e403686f105a6273409186771b0d05464388a09047e282c081870b00a609b444b819d06c61bc434082770c6600e44d38a7b144a21ec43c84f115a62c3c565842d0b4e06a42a281f500823274503805f02a225e2136ca05047e282c01c89a71322024c22d887a80a708fc5058039134e014c2318e2b139a001c43d809280a70b8c11f8a0b10e2282401c89a704da0a2c502889705f6014a145c99110e2282401c82f3134d09b6171823f14161c2c4388a090072269c2be88dd0d1226443788a7b17760b4c43d89cd161e2a9471586cb07fa184c50281c30f362acc1458ccf1c16120c2bf423f8e16040c1568301140a191435c8a2f139a181411f881308c61a3c1a9827703ea) (q (ReplayFast.packedGroup 6 0x72a0d0c6ed16d2227423a87c905b21e7416b40d78026056435c813f055e1c042df86dd0a6e234c13c81a1011a022c4518b79194218bc1e683d109360a2c41082510752035c0ec41a18e021b7446982790a6e0c6c15785af09ea06841b1831d1caa2da4237823089eb1c0436e88d30a6e056435c813f055e09e4145882104a2288c689412b8b7e086410080c306361c04319812b0dba234c13c843f00b61322095c5bf04320804061831b02560d4440944ef8c060a8a26fc4df05bd041e31884e1041e11d408344ed8cba197c30d84e5022e135e08a809680e718740398582870b0e8c1c283de89ab19546c240e981d214ba268c5bd0b762b4c3fd8be517ea0f2418680a9001d0bce100823108de155c13784f317ea0f7c704880b07422b2c17986550dd90ee60f983b88063153401841338dee04ca267c4d70af5132e26b86bc8993135c2bb44c589ae1502252c4d70a7504c626b81308907135c5bf401f89ae007a23ec4d70a710fde26b83f687f7135c1fd412b89ae15ca01cc12b007104a6094803887e70fcc01c44738a4a00e2092c125007111c6293803887e30fc401c445f8ae200e222dc569007111662b38038889f159401c44498a4600e2219c521007110c628f80388843147401c43ef8ade00e2117c3ef0071009e0138720801b0034117441b8cf619f20c1c183089d102e034875888071bc45d243e39d5608ca1f0c1831cd10876266821c879311a4444402980522252001c0030d6100ae015872c878f00b4395400f805a003a1dfc69b04650ece30683b287530af472c437b8cca17121bcc6091e490d9e26688ba86bb2c1413543518a6a0dba1a4cef102410d1655e826a867b2b14135416582ca030a0bec17d06890cc6277803886371adc01c43158d1a1a2413b824a86030acc15e80088027004c1f042f380261e6216dc0130ea90b2e0098e728593004c76940518026014215cc013057108660098218858f004c42542c580263c4a161c01311490b060098e24857f004c72f42b18026310a157c01317190aa600982c88537004c165428b80262662137c013142109ae00988ec84c7004c26a426180260b1a128c0131385092e009870c8467004c50f4231802627fa105c01319c1080600989f283df004c4d7416d802626020acc013143504860098a16819b11bc6f387830f4a138a062ce750d3a21ec3a2862a8187004c4f240a388be0f5a022c485090e03143954033861219e4328401b82b21b72009c121008a00cc00980a30c2a092c00d894d02d9028e05187dd0089028e09081ef0186033400d80a30f3e048421989e90066004c0228cd913da2ba444e80070536268a066c0c303de09441bc80330026006c06680a319f610cc66c873d1a3107be02280330026132c00d8c6d019a05b6051800908663362090c7c30089041e36d81ca813b181c42140458066004c02280cd0f420022022c04513c6041c04e8038820f011406680330bca1e843b582bf01860f1c32b8d2b1831027604e812102d9027626b804500660f1c06687a10186027401c854b13c6041c49841cb8e8613d427240f38c56082c3144045819a1e8400d80450145027606689de80e7045c16d403381e6006c051843300661f0c4c6403381e6006c0518433013a00cc3e189f0806701cc061801b014610cc04e803303ca072c35d83791d221ff43de84ec83971f0c079c0f3013a1c8c32340f381e602744f1803313b6072c03980c31316079435d80390aae3bfa079c1cb01e600cc04e807301861dfc4d289ad130a0794631855702dd072e07986ef1aa103ce07987a115ea03cc00d8e97014503ce00d80a3086603cc57a87c3134503ce019809d134203cc01c801b014610cc4ec89df013a278c30b84d10cae08044828086834f06c41194033806638cc4f081cb08b200cc00d80a3010e027473a81a71c6602744f141cb88b200cc00d80a3010e10cc04e80731cea030c35d8da513d623544f8898d13de20dc60789d913da214457d8727134500ce3f986bb013a01cc5f7801b014600cc66c858f0bc105b600d8611014502760b6809d010e191a0b6c16d013b017c04e416d8462027403980c30036182c051816d0dde1bcc35d8b0319f628344bd89f9007216bc07381a482db05b40b7c6bb007105b60f7801b014609843648891108e08c40b6801b014626a44c98e93141905b60f7801b0146098436488910e3a211c26b860b013a01cc06182630e0e2c0c0b781cb1d2605b2131c07303de006c05188370a96182c04e82c5161211244ed42618462006c05184f7013a277c2688c7083df07bc118cb2b013907be14d81ee8403152c7218d6883df1ae416180a2839725ac623898e835730144fc416d934a311c4b6409d82da27643d886bb007201cc061837913d2006c3cf80a313da151c4ba88531766069404e88188033108400c41a588de363425540738d76191c03987c3034901ce0f786bf019a098c0d58039034a0b3403981cb0a9600e435f8263010e390c44e86e71d0200e427b86bf04c6018c40b888a839739d40438a0d034e283a039c03903fe021c35f82630542072c4458acb0dce01cc3d541ef8fe606920d5c1a500be0c6c01c80cd010e1afc13181cb11160a8416681ab03fe277c039c4f713b611bc03941cb994e277a0d5c60b034a013c2628b03055e2c220d3c3bf0d51) (ReplayFast.packedGroup 6 0x4962328c4e822b03243a84099822a08cc31d863d027e0b6c100825104d60c8c04c84fd079a227c16c86c305da28b448c8b2f0e9a197c2ae8428813304541198219018604fc16d8251003618cc11081710c0a30f409c85bb0b7a186431086330c0a30f422d819b02c60c8c31d863d0e160804135813b013228b43e586c1101e0a2405d802903de2c6c2ec889b1c6e01b4224812502c10a261008455091504ee100826b0c66227c44e880f0f920b7c16b813b0d8e17643a68381095a02a4245413982c60c8c13586970f021f4444f80990c3a04e45b4409986460b7c16b813b0d8602643a641398f02227c34b87d110d6202c22d863b0c7a18741068a2d0d861b046478a2b027105c6110813f04a20c8c08a82330c7618f416d801b0afa056400985b51cfa21b45b4886b0d2e1b0c3608851113a202c3e88c8f05ae05c4106813909421c4c21a85f303ca0a2a09cc20104d608c42af83f9053e04e4243422180360b6c10084670462052c0098159027e0944144828a8437049419841d986fa0dda08ac01b027e0b6c1008251022a048415c831b064611a43c0889f0d2e1f4431c86370d7e15f413581d905be0b5c09d811704aa0a7c45486f90131076635f857d0c3a076208ac11502d907663c08b69113e15742ad81d8822b04fc12880c300360c8c31986bf063616fc16d820104d60fbc08a821b045a088443482d714721f2c0f787b317590fbe319801b01860fbc09f825105b6080435f831b08d215f4208840f0516304c191846904d61bb4516855d0ab61be445388ab0852078415288730f7a16ec2de8ad30a7e02fc24543ef8caa004c3028a2e83b318741068a2d0852229c37c411588d2076427f8115079a1f2c41382df0c46139a1f3c5bd00510f362348d9f0f0216f4310861f0db6296a16cc7cb113e0b6416b8117022a187410682550dda156c21443158e1609e43438c6911ce06742d542dd8816004216dc01b0c66133416d82190a5a125c1cb883901850b6e459801a85a313cc122c46918d5035e1c08e088037006c090863301ae0b440f7824503a2361a122c01b01ae0b440f78633024209140e98d86848b006c122820101ae0b440f782db0c66048430285d907020c541e682cb05b90f363028ae3079a0ed41e8cd911bf603dc1d443cd8c0a2b8c2ec824b1a22097c1e087de862b048431986050bb20e0416d82af063611a41e8848485bb08c42338bf51c12202c30f87e107ce138416e42db84de141c279831b04650b5635c823285a309141e6813f04020b4416a41078a8a117c08385850946114418a40d9973203645cd42d584de0b5416d820104de0f9c40583ef04022edc0b643ef8c6613c4283823305fa030a1f3cacb11e621aa1e6c01b0242035c1228201000a0afc16e83e5036e0f321e8ce091016187c6b343cd84de238c0b642dd86360afa06bc0d7027e0b6c06b813f02b20914100826f05a235b416ac54b02dd0b46234816e84930a442ed40d7851605640098245040209bc06b824904a20c6c15f8eea849309bc122820102b2004c14580d706360b4206bc5b504d611a42a584f30f021a5c5b480d7104e0c9c192822b04420c34270811907d20f9c124874900a10b4600d81210c660b0c06182bd0c2617641cc83931c6e033c3ca4289864631da0d8cd870c0a3b140d88e5300da048c1704245803604843198c5883b30174321412b8c0a04aa0e5c38119cd068e2a5814083431184437415d8796074c0e88af9057a19e442288ad1a1e107476a85d90c0a03aa00dc5bf0432006c096c6b9027d04ae62f815881b3041c3338bc4803716fc10c82af0b7e086406c801a820f117c1f7801681b318e42d7826f01b2186c0838781104e0c6c27984e0820f11a418d40d984de09ac18d80d788d213cc3c08b69104e0c94193874709c101ce38083091b020f2c36e831b02ba129403580d8803716fc061820104321c0431980d700e61b74469827909e21ae409f831b055e18e431b85af04de09ac09581ef00360af41288323025a1bb444f889d0f921fec3a281070f02188c26f412d84f21c0431986550c1a1a2a095c5bf0432030c380863300e61b7427882010d7204fc18d82af0c7218dc135812b05ce0954096865d0c3a13b42c185891056045c3e882de825b09ac35c813f05ce0a8c13e87010dba234c13c84f106360abc2d781a1025a1f343e48861113a18c41f385890dd9068618d820f059e180c5b4412d827e04b41f38a5f10c621843d288a109ca0b44376412d84d60a8c12a813f0b7e162416f8119022e10a412281d90346180c0968a5f14ae1382095c7010c661b7427886b9027e0c6c15786390c6e16bc137826b02560a2c0e182830f6a1ebc43085490fc2041c1f38623034104ae32e861d09da231c0d0407384021ae409f831b055e18e431b826f04d60b8c36b830903de04ac32e861d03421f3c3d280730515068616e82d7022a1622039c1c30cba18e431b85af09da13e412a858900e60a243e5412b840218e431b85af04d6068419283270516070c144812b0f96209c0e54289908e1ecc2e6865b051104ae08a82d50e6218c456b885e81af16fc10c820101861ae409f831b055e18e431b85af04de09ac31980130256035c171881303420c9419383cd0f061e043d2885f026e1cc431882d509d10f3623783510461072e16e8623041e))))) (q (q (q (ReplayFast.packedGroup 6 0x162431c898b03822f72144c603087109a600883030c9e0e74189849c821f192c087426582ee3852130c1f301f5095e2a58c48848b023c0288257041e091442842578b720142079c20108d2023c13587790f022da44308827064e18ac07984ff040509261288bc1027d09163a28ddc823b030c0ac816d0d7e15f432b808f0b6a11941458245049219144178143024206741e787eb01de151426382010462119c63283a51ada1ff437c881910a2229c08e8d490851092614586ff14721b7404d81ef05c630cc090424582b2013c23286ff0cae023c2da84330a5a21a435687e5040209e432688a308d2026c09082450b3609243348265048606dc5f68a72849304841008469011e16d422583d5070228da122c20108d211941b1831d0682005c22084c70462155c5b44221966e21e432e825700ae2b2c2168c0284330e441bf421785ee0b84241816e842b18241da8d9083ef210425b41bf89fa06fa0f4c3290cc607a442b41b5906e05ba0bec16f027d00ee43c8acb0a9613dc01d415f884207da09ac0850d6a06d410987da819b35146ff40bd9e0a085a05ac6050105026603580670989023e00d80c2803b18143c2401b80360074100824904d2007605e801b0e16033425e808f0c66006c38580cd0dba086404c819b003a04fc05a8135066a0d3c3098ca0826b11ec13081590b6a05b438586dd04660ba40af8a930461033604780bd00361c2c04c863309e2033421988690a6214cc2348279026a05f42cf816d04ba08541af82bd051607bc06386130242070c2c542158336128c0ac85b502da11ec19a834b048a07bc57c83cb0f2a2e0c3b480b3056d05f600d80cd10d209e42198469013213c4047870b06c61c3c51181ef044205b424f8158826b1c2c3498cdb0b3e0852066c4f1011e006c38580990c66086411980cd0442181461e8a2303360d8c1b08279057a046c0b681ef018e081c118855717721d4c28d880b027e0e843f08bd1061a044c07e411b8862112403640cd82b2086400d870b0c66119430981510d2609dc0af82310cd205b432a863308ca16d4119863b0c7a13c4135842508963b241448381026a11245fa874d053e155c4058771159610b43f086ed06b60334186858d0235057e309870b08ca1a4c13b804f02a2131c1b9408f817a006c3858633011e057c356821908ca184c263869306ae16a20afc099011e006c103815f00361c2c04c863302fa0cd41a18ca082fb057c04c808f00361c2c319817d0d121a2c22e827706a6085e209801682fb18cc00d815f0e16228c10b80bd0132006c3198017003a05f20afc61302bd098638581ef057a208c5448eef016e1da20bec16d02b216d4171870b08ba0f3c2d3817d06aa0d5c15a8ea1156e111c19884690cd607bc18484ca82bf023c05e801b0e16086440984630da1023e05e801b0e1618cc047845d02be09842d3821902fa0d5c4098b7d055a3b34223842282bf18cc00d808f02be0a2430986ad04310a2622e870b19b61a2413c844b00da107476442218036117438586330cca1f9434486050431023e05e801b0c66088415c85b502b2023c0af86051b0e0c5c6a0408f8c0a1c2c0478c3c844308c4144846704410a26100801b04d20926296824884d3080400d80bd1d3d092600d88b30431088605e8099003618cc11081ef0612208c71b82190492098638585a706ae313a124c70b083a31343098b7b0d1209dc334422185c607e643587af175a05b205ec01b013218cc05e8219057207e210aca2306c507e6385821503ea0cd413b81f910721b7423180b70566131c1aa8af6842b05b418d81210e1608c423782151446133c145819b166207bc43581c30f5e0a0c60d82e314d2080210ac70b08ba11343f2828b14721b740f782e310d6070c3fb41f98b261b5c1b1409b8e1611943098aaf0d26026c41c40bd8c260264319801b0e16085405e81f9002e085e13b84650d25085622e844d0d1107e638581899146054205ec70b187a02f40cd818915da322c22985da82571c2c047c19b097900760b7863305fa026410c801b003a38ac231870b011e027c05b81f50da102de13b82690d1d027e7158463065e1c2c65882bb06aa109c25985a6811f38ac385808f04ee184c5bd408f9c56118c385808f0b4e066c1ab809e811f38ac197870b011e0d4c5b5874b031202d63028c3c811f118c5bd868f087e384200ec01b013218cc17e8219065e1c2c00e8363033a066c047848305c20854095408f865e1c2c1b1819b033a027c04786130d15023e047896904ca0aec170801f803e02da04fc70b002e184c66d401d8036026431982fd043202d4197827904ee088400e81d5042e176c6c382e10d0e07e41e782bb03ea027a00ec221033a09dc05a832f0492005c09182e102c2069c00e85db0bbe124c18a42498e1611741e7844d02a1088613c812b955e01b205ac32f0e160af417b825916820d841af829903a607440cd8277042e0b840b7801f0169026604c812b02dd04ee22e84590b4d04e62dd83e68257026416a82db040211a4128801b0c66021c14580c3025604ec0cd8c3d027105c619484288277030c00d825105b602641008469010e0a2c095863302761c2c232869304f230f455783331c5601b41b0812304c2092470980fc82770944234828b027317040ac412b8c0a04ac0ac886d10a1) (q (ReplayFast.packedGroup 6 0x26f44df89b70dea152c27984690d36314c2a788590cba160c3ff82dc81130224797809c81130224096409d8112027410081ef00ce0944137826b0d7204fc1918645063613cc234854b01e60f9462681b70702382424281390b7616f4405889d0a921f8416b86ec813b0224090820103de019c128826f051609ac15c86b9027e0c6c19184f308d2152c70487830f0221cc26e8adb03ba0b9c1728dd1078d02260448f2f013905fe4c989bd139e150c507409d8d72027413f809d0d720c6c37a8be105aa057605389c8813b022432286b90636264c4d489ed139e11a47738a0f189a0e04593846915a62a947948d7b0912121468f817e8113019c35c831b06220224122809d04fd0226033808906361ae4188815d04fe1ae40ae831b013b1afc2a586f517c20b5434f86a50b5e21ec4418e6b17ba2a9441f809c82bb28344c9831513510226044831a827b1bd41cf40a99cea2882044c0890dea002437a869f10f62a9416a86bf014e268c4f7898d02ee3c3c3b98d92814f1bd42a5869f10f22b2c373865d008221ec3fd84f308d238d418684e110b23ca405483e90e7d027620680a680e705544f64067800a1c040338309057a04f435c807304020abc137813f02ba001418d846909e6006c13583cb036e0ae40e58121144602840ac8013013a29ca0e5c005057a0f2c18487011dde0d7c13c8ad480e7019c00282bd027a0c24380807302bb19140ae86dc827b0014184870119e61e5a039c00500ce1c0415e83cb063601cc09e83650ed23bbc18e807480e7001415e83cb00e6106c15d413d863602264f68469119e2832033c2211e5e088418d808900ce08c423782cb0c8a1ae409f826f040213cc0e58c4d07020bcc7048bf507be0c9c19285bb0b7a202c3f0830d027a046402841cb811209bc110831b040213cc033823108de19140ac85b503963822033c2211e5e022413782210636152c35c813f00ce03ce0ac80130b6a03ca044c2210d720224156827f04423cbc1108089055a1ae4126860517c2272c18989c8849b0ab435c824d06350ab600287010c8a0c6c4fc89a908de3b9c5078f2f07ca31344f681b707020ab2044c6b9011209fc04482210d720c6c033824d97c23944629408984423cbc18d89ed08d2019c7738a0e80cf0014380801d07ca0cdc07b8c8b03aa114c0338ced0111088635c812d059204b416889cf00120934506812d1326088418ac6a10b5e070c6c1887a85a31afc37a8be113a223344c486a50d3a16bc43d8d93154a1dca164c9a904ff267c37a8008849b1bd4506899313da070c350887b16a62b4c5528b850f221ff41438d1f04fe2e2c2d883c7049a00a2110c6b9063604b41508221048b283403c89f884431bd42a5800913961a842378221059104b60f78121057209bc18d8315025a152c002801b0516091425a820105a205b2122c1590026309c4218acb14ea216c43586ed1a9204bc23b8475064e091218ac31b046211bc002828b0386006c5f843138a9a1bd4419869f07422c4a0d2c557034906f600282e310260a0c1fe81bd09dd016e5bc805b01110c4650689bf104a2742187c19706c50c0e26683dc85fb343c3f342df872a04a205eca23017906ae4de81ab12f503766be854501b90ace2d78a45056628da058c4690232037c05f80b085af189431385ef05ca0b5a16cc9a308ce2692162c46919a50aee1dc85f0856718cc3ad40338066001210cc1bd0505001600280c2806f141401b40058636086432282bb058a00144ec82d909e61a6c234887b10f22b4c565848508aa0aca10cc21901850a765a9829d0b5e2f542eb87fc85b716bc31c82da85bb220c41f84f31d9d0b6e0e085ca853b2f6414e40dd90f228c45e680dd01110b6615d89de85ab0d7446242bb8186086418d800513b211a415d8ee713c50aee322800507ca313420281b707020c6c4ec89a108d225cc33a80c71a6504e62348ad3154a1fec3fe848905060f241728138855b1a841a6887b09e22a945fc86dc853b256412a426988b219a210cc31b13c200140aa89d8830b19540a8417f89f600a20bbc5af13dd05962ab8d7c82ab11a4467413d8ab610bc270412782ee049a086c44f096d008e2338022802311a46834005800a04341624005821a00444d086b9000a271a098c1bd1c15002e00583710279043629684cd0dfe119455d85ab02aa1262008c0c300220c6c18889e113b601e62d7817e8023004416286ef09820b744164011821a01e4008853504d20ff418180c306361a7c43c888315962d3441f88bd13c225cc4ef89c70b5e2bc42a5825703261974156410d80f20c3c08640db92e2311c4e540b9967a174203cc13119a23cbc03c847111a60594261849b07220a7415d81cd01b62a7c25c80b907620614264416580f211c40988cd101861a7c43c8acb085a05944ed8655197a0acc1d08ce480f304c403c813119a2030c18d8499093a0f0c10c8ce50caa0b2655881658dbe1b9c2a589f88263059409880c3063612d410cc69d10f22b2c1594165905a04c606182c9026211c424a8491009e1a7c43c8acb085a3acc4ed860d07b232f2098c2c90d720594061831b0d3e21e45658eb31596035430680a1009e0b5410c8085026207cc3f78c250bf50b561fd841507ed0b2629684cd100a0cb2159c2b313bd0aee14e81cd05910ace2a58886855b) (ReplayFast.packedGroup 6 0xf1c3608e08813b0004118846702b216b4119826b0eba1ff440c8851113a300c0448429058e21ac44888430f361c941a382548113198c4aa407383860a2a028c05113de00042be88d50112268a037c05d04aa1fa4256838902610146039805100022864378800114321a6c43d800713a22b4c4be80c716aa05ba028c073000a01bc02884c700022874350888110aa16b41ba83a119060432037c09d00a31bc434d887b16a6016434d887b161e1e6c569827b17aa02a434a85ad00de371c028897e81531a6c43d8b0f0f362d4c13d834704aa175c6ad409d8002386450e85ad144101ce0028001135626b44d886f10d3621e4565888110aa0a3c43d8be9161e1654462808716e61d9479186cb0dd21b9c5648511045217b2019c6f1038629ec43d8b53161e2a945ea879b0e4a09c45c58255078e136a015c69f10f210b45658c0301fd0016000802b040208cc15c80050c1a0ed42638465021a0f4c23484fd01ad00ae000809d0066000404e80730152239450c897d137e021c37880c70d3e374c446802b10f621e417782f1161e2a943a28acb14621d940b98c1b02ea373c15582550b061e8c3738157038d02a604e80050152021c37882d50d3e223443d82f1053902a60008ed1144211a404d409d800200144d889a30de21a7c43d8b0f000226c437880871872026e2278a2a811327d4378869f0e4e21ea028c05104a901ce103800480cf0bec18740518d3e21ec5528ad3018e00542eb8489033e2882002c005018627644f088db13b500d600089e6800b00140f782b9040208c42338035024100ae3788834800b0004002802b006727bc4c6817713ea18d43f1402b800200ac0198a1912fa1bc40638dd3106a00f60b789d0806700042d787e31336353c3788d5a80570004232860d0e1618cc043837b1d461a4c50c801704f2055422d819b023612f2002c9ab01e2268c4d282d9000226c4378896d118a1a845d88403019621e40ca803d04a9000601980050002191404d40018066000418d802b0d72014409f816d00ce080408e825108d203b40a58230805700cc000831b0d72014401589ef13a225f404489bf00cf019c0394089932a11a447283230d4221ec43c8f29016235ec5658a3109622d640408d2303c210e2039c0051472050c18583cb057a02242f88ad501f5014600283090a5a29a4185810e80570c6c01586b9063601440aa89c880a300cc0008051063601cc03388cf08d2052c4db854313e101ce019800100a2001418d8a390c66050c04486a1119e21ec43c869508d22d4c51885cb11aa25d44db807303fa0202044c0050612072c411833503ea097203cc9b312e2272c03bc0e71bfd019e299800503962be415e882314462e0c6878da90fca1994694405186360b144674001800201440f78121057200cc296828b0386023c18d806708de08c463d80bb0e81019e34b886b0f72210c143865b0b9d014601980010d72019c4ca89d100ee01444df8543096a285203bc6a1000200140198067135614b435c89d1063627ec23780a90aae25f44ca88e510f621e45528d7b0ffa10b468f8bc30b7a32ec68083a101c212c415183fd1072050c672406780020014019831b0e0614b435c806700ee31ec26080bb092e0e0403c88c1131225ac1598b270b5e2d4c55285c912b22f0c31981bd0db901e60e182870f6a293c701407780ce000418d807700f2263a028c0050a5a1c0c2608051105e1b540ce8b9f0b5607d4340860e80ef070c00280330e0614b42d786a110f62d4c55285cd0b960e04319849d0dba02ec1718c0080cf0004019831b00ce01e44d24067800a14b4028882f033a03ba028c52d000a0d4441c40018002048415c831b040207bc23480358516070c43587af183605b2000c31b00022654015c1551319000601a86b900a226ac4f789d1018e11a460886a109fe13ec43d8ad3154a35ec2448d1f050e000401540518d4221ec552878d00a205544d140518d4221ec5a982db154a16bc0e181550b9a172c4e48637178635ec03b82a2806b25d40aa897c8067022401a800500a21c0401940518636014415c803500ce094414586b9027e05b4191826f0a9617ac1188821096a0562039c32310f6220443c8b530e322b2c51882db16b201ca028c0670d720142039c47508ee01cc15282a703c20774071828880e70c8418f86e50e36363c297405180a201cc2a586f51afa036c250809c81b7272c62986551b923942039c54b0dea23244c389bf136625bc34e85af10f6220c09e807516a620fc16d81930b1218dc20685c880a328344708993137a273c4bd83230d42233c43c8acb14622d640408d2303c207741444035863601cc03386b9027e09bc2a580f304a20c8c01a80890c8a0f9462681d107020854179403580e60ae40908073040209bc145806704a209ac18d86b909e611a42a5813f04921e043bc865f0cba209c1e481370406138427183e90232045c028803503ba06b204eca8b01b501ce039806701121ae418d809d025a1bd42a58d7d119a0572096c0050e020c2432286dd09e21ae418d89ed139e05fc23483e5189a07441c08485042a25ec405871513f1027600287010612191436e84f1063626f44db84690dea314c62d8657070231344e0407380ce1ae418d809d06221a8443c8acb00e61bd42a5807512320d6446680a6813b))) (q (ReplayFast.packedGroup 6 0xcc0148004801b00340ae803303de048406b800502b2023c009828b03863a4c421884d159629d442d842d0f721c4445b8c5f02d604bc6ee8a7d03b60e841288209027e027c118855708de1bb41328056813f0cbc26084b703ea09d404f8168811308d417c8efd0b2602220b4c2e10ec231ea0aec00d03de048406b828b03863a4c42687b914fa05f2039c00d02ba08c400681ef0242023c15c807308de2c741454073801a0484047817d00e607ba0aec005001a00cc090870b005211ec0f7826b0afa035c393889d10a213040ac88b7193a0e842c8407381ae0ba4039876282af0034061410f802606d204cccc5040a1b9c374855102e100ce078800d04de023c04c800d03de048406b80331122211c749828a8067003401980d681330034087813e8003000404c41078002041a0a6c0010995051600084c48287000423e41398002099a09bc0011c3104c60008ed0825b000474a411d800239e208cc0011b7d045e00083be822b000475d411180023b82087c001058503ee0008ebe81e700043e340f180020afa077c001056103b6000865281c7000447840e18002092a06dc0011389035e0008232819300044d840c58002260a060c00113e902e60008a1c8163000450940a98002280203ec001143100f6000899a807300044eb400d800200f401c8a19001a3a0473a808700f9022617085d3097101f63788a7b1892289443d84d90ead00f601c89ab0002286401e8a7a80970134624403d90f6001c01e40398002012c15f803900fa02a404440ab8c7e142c51240a98d3a21ec2d68b53161e01bc006805910f22b2c4408855000a02a466681990aa63272054c69d10f611ec39340898002012c4d4807d001a0afc34e887b16a601645878039011202762868764811300044d485ad057e1a7443d8b53161e01bc43c8acb110221540cc855316e6312203ec039001a012c4d68a0f14f621ec587800713a6207c0b7406f8c821b2c11485ca80cf29ec43c8acb1102215443d86f100ce0bb445f4067961e1bc41e285ad0b022fa43978589012101362a28ba8809700e4006857d000a11ec02586f1010e39d434e8d9310f62304393404b810e00344d6898516e61bc453d8c9b1892031443d887903c6077c5a98b0f0e8a2b2c70e887f0d96298c37482cf00f900e60008ec1001a26c401c800113362874593800111e22d4c5528773184d00e60008a1d133623c459385ad16a62a943fe8c27157e3484141828706da18dc17380ab05461aac258400d8002003401c86f1143100a626680288073003437880011da200044d8800d05620afc002899b00721f8a014c60d08ca00a40248c69048208ec34884a30336088a01cc633009100360258039009a05bc00680558d3e21ec00389c680a310842d1814d06621ca420b8496809b00044f3804b80720034025800114320b4c01e404b8002012c1618039001a0134002869f10f62c3c04386c909e22a9402886a7017101460b78b1e809b000434f887b154a0b0c0068ec1009a16bc1f1404d800223c43b9404b8072001421080288073001401c804b13c2000450c8a2509e213dc0148a0c809700040438a18807300340028039009611ec34e8a2510f613dc5a98adf0e4d012e00080391da20f8a01cc00d000a021c000869d10f62a943c68ec100720b0c3b9403980021a7443d8aa5050e14640a2822d1336220438c863700710126385860d0052119421d8c6880732d4c15585af0f5a17341238381009218342328302805f0674033400d9342000434e887b161e26c401789a904fe0034019cca702dd00be00089b1000a003451284f1005318342668c4b009e128c1d98c95004f09dc00b401580720632002c015040200140f7828b0242070c00082bf046609bc2838121011e0ae43b28891108e1ecc2e78507050e120459440238002284c56582bf198a23c473c80231401005600a800513da27bc00089f513461bdc34f887b161e333434c88d50f360a7c3d482a30e6a09544408719154a2d4c4c68f0f048e012c78e86590b9a23bc03740158002001400a8a19069239b45068de30e0a21ea00ac001000a0afc34f887b154a1e3400a8027010e00cc017402780021a7c43d8aa50f1a220438c8ad31426266c7608bd5052a0a0c5ff8c1b170a2e2c06485b11a0619640138225005100be49c8992802b00044d889a9127200360008815136100160288005040200040ac81ef024208cc017804d002a003432082ef038a0a0c5688a72802b000411982f10a22032414287b31122023c367400d80021bbc26384a108ca16b4119826b015211a422787d70b5205b4278818f018e02245ea80150ece21443da8111149e0d1c14f80550fda0032044c46d0bae0f1c12a848d10220d1a026c00103de08cc3b68001046607bc044804d01850226178851101920ffa026c0010e16131c25084650b5a08cc135808908d211b4235844f0fae16a4278816d031e134c063829f05461ccc3f684b117aa1d9c4288111001a0132044c0010b5a08cc13587fd10d61d9c428889d10861ebc2c08089068e0a7c39984a902d205b40638c1b0222070c026402f800205642d682330462119c04e886b1086202c3d780b1018200bc32080a881830bc42888114815316b4435880b0f5e02c4421802f01521b0c10c40b1818237443628284815316b44358843005e) (q (ReplayFast.packedGroup 6 0x1f401a811901e21a7443c8acb19361ba4048c1db063a0c02045c0f10d3a21ec43c8acb11022154048808a818f01740788a0d012b13dc0d14091825e00145a98059161e03c415e80871cea1d9404886cb142a283417682eb0b02142c0874091800a03c43e0408b81e2278c46889e1138e277c6f1887b110221e4587885515960f14004405d84fa001202bc327012100c64dc8031136d00be2b08c44801713f4364888b0fc2138a004cb0f15b2330c0cc4007875a3352002c05d059a001404a808b000e002406b81ef02da0804118884904a1002600480c70de21b8c05480c1018a036c5458bbc80130b14004869f05aa155c43d88790ff62b2c2168b35180637dc0208dff197a002c02b80e90951001604a808b000e001407780090536030c3518d7510f20c7421680cc80130b1411880a9134a25dc4f484fd148d00160028009005e1c2c05a819b00ba0cdc0468605155e145c715827900da048c07e81f3036219c44a04025804a1b7c51689ca818f1bc405480c503e2036a045c15d01860014004802f000e057404580ef13421a7c43d8883169a22f407781030069022e302838d09822004063808b0ada12e40c3817b17ce03440d381cf18d20424036814d02b605a2068c6051b0e072433f40c78c0a13044008ae30946005c71e8e53029a031c44b864901a20422063c6051b9a391c2fd825b1b0e1a340ea823d0b3a05a2017c02f000e025410081ef02da031c06b8b55101611a4555815882bb00140048007002a01720abc0f706720ad2095c6331449003609586a10542220443c885515960032095c98b1b9626d2081c15713b103261b48b46805f00bc4f1802f006a00bc02e8a7b059a220443c88551596040c4c5402f80ba001c0048005025603244d6815d005d049e09389f082af2b4c1dd8b5482570024003812b000a22cc06084691dce02e200ac0d9002904ae00480051166017400386f102ae0364095815d80120014378870b059a057434f887b161e30e4319818882bb22cc09341578de222cc00a802f025723a44f8812b13f900be00a86f111661c2c16681570d3e21ec4408879161e21545658c390c66061436f8103131d00560278015098e22cc30984650e160f6c43b83b1028a005c13b802e82af0b3409340d983361c2c23280d88257055c34f40d98ada131c2d4405d829a001a02ac6f114f628945dd888110f20bb442a8acb105217da00ac4c708ca1c2c57b85a1033a07d444b82770249001e0b7801503de001402a8009000e035c09f82e90136017c118820100ba13c4370816c80bb116c09580c2800f00540f78005000e0152019c1eb0101001e25180d7027e001c3de86051b0a08c47208032802b05bc02a800900ba005406486f1133e001434f887b10f22b4c587805f085a2b2c06486f101a6269446289a305b2100c5ad87d5180603fc2c4865f14c9005606486f1000a15f4250896d0d3e21e45658a3101b200544d040d981921bc44cf899d0646373c222405d8012015406c80350012017402a40d9800a01ee385860508ca02840b380170336116c2d384490236225c21d405d8de22b8406c86f1013600142df8ad3161e1d14003815d116a1c9474489cb02e606a434f805d005621e43f4807b0cbe2b2c532824f12e205ac58c40d980be001200ac60515c6113c00e8a2301b2066c07b8c8b002905c61b5800e82d729b41c585bb0c61049e060898d024e29ea02ac16f00a900362da85810019015604a8009000a01540f78201027e030c06b82e902b2026411884670b6a07e202ac055012a05ac05c81371dcd05ae3788ae115a62c3c0b588c5134626b44cf89a505b21a7c3ea8879159610b4601882901a603fa02ac171134205c401a80ef00a905c60048099000905ae378869f10f6220443c800710aa2b2c097c9d30206262204cc70b089e1f5c04c8449112d0266385844f0fae049413c811a812b00244598004801302540618009012a05ac100826f01e211a42a580d700361c2441b4009812a03c4004817c812b02540788005013226a405888e1025e05ac4f68171041627e40abc15710f505c634f89ed08d202c427e88e110f621e45878acb146230e4204874d05ea05c42a2818b137905c66e781750b0607b4214412f813203c405889a90d3e21ec003816f139d026604c80e3025e05ac05380c081d33ca4074412f813203c4004816f007102660788099020f00ec34f409982de05ac0788009000a0254302827f13920444466869f1272220c097803b0c66026441f8107031505ae002805f012900ee27b8883169a2d0c2a5803b10b238040c08140813321ec00380991365057606080071391055e56984fd17720182097c9c9007200c44e5410f8b12381204ac095018602540788009027e09bc06b801b021d026643d8879161e2b2c6668098812b03c4004812f019226a44d6899f16e61a7404a85b5158e3c02097c0f1001204bc05880b9007a1a7c440887910aa2b2c4658c5f001904be0ab8a0f025e264a0abc69f0266025443d8879161e2b2c1ae8157193e05ba0abcccd138202660d487b70132095204ac2a10d3e05bc43c8acb012904ce4e98989025f1a74093c88110aa09b443c409f81e202e408e8c9c812b2bc42a584f7012901ce0698133053d00367028c9d024e1c42002c15700e61bbc002800c80670944776816c800b) (ReplayFast.packedGroup 6 0x2d34031802a8133002404c809d813a001438582bd00d20674224876f0276288a04ec005009e184c411870b112e1e54092815108620e6413b80a30846110c33440998012001c04ac06100f3184c131804f034200140278613057a38dc3ca80cf07260f7421e80790bb1001e0a68006810327c41ac8578800f001c04c800880e7001422782bd104603ac544807f0fce074c08d83cf0f2a2adc1f88330800f01cc53d887914622b2c43d8b0f00561bc40048007010223a450789f11d6a270456c8cc3127215446e784290e990206004802b000e29ec4418b4d00c722f453d887915961bc4414887b161e018c0bf4007800a0af43098319009e1f9c1c983ad000e2abc2ec83d707e638dc03cc681035d01ce0a6801080d7001426086b50fb601ac3ca830503a61c2c44b82791502090c0fd8eb9026a1e1c0fa8809092a237c2ac828080cf017404a40118de20044004406395b2330c46580730951018600282bd19e6084201fc0851d7100ae3788132802300141cd879308fe03443c384f10255002600880350022278400889e3002203bc53d8879159616b4440885510f62d4c587806f00b22fa40158067001218d405b402b938e0046008802b007202a401f80db1666031201fc02b00fa02e42d68011007e04dc510403f805601f405c85ad002202a401f80f1018a1a84440887910aa10b42f4804b08de32f46ff88af0746000c6a4803c8097001415e8cf30842133410e8045093201ac74e403f80560044054869d10f22b2c01f81190dbd00fe008802b0d3a21e401f84210e160464025403f9596027a015c6f1005600fc50a89d1137e0c8c3ba8994807f00ac008803f00c2274c4e0816513f90186008802b007e1a7443d887916a610b402c806700f100fe0158011007e274c4e089fd146625fa01fc03f0afa1a7443d8b5317d20164084405780ae26e2022c005099a024a01fc02b0022027434f8879159639dc008869f10f22b2c32b80708057004401f8a1513a227ec472804513de1a7c233887b10f22c3c56589611052034c0154045802200fc02289fb0aae3a046244045802200fc4fd89d1142a011434f887b10f22c3c565882900ca00bc20388311c0e00142be847b057a021c3b78a250d960ff41768512808b00444fd8a0d1d02064201fc005057a29ec3e0887a8023004401f80390d42036c05c88791462358c01e403f8de200fc0088081094202e401c807d0206030406d85ad0afa1a7443d88790ffa11a402b403f80221284031857d008a28544e888e5137e1a7c43d8879159628c401f805786462b2c518805712310116031857d0022020425080ab11d2274c4f8869f10f621e45698b0f017e0f140228060817f274c4e08323159628c475a80579b9e2cbc02b40ab80c629ec43d8be9015615f453d887b16a601645f48122815701745a985ad161e01bc02c80811392021c51286cb0a221c7a045c05d172e054c5aa406380221a7c43c8acb1d961a7c441883f10f228c4565887b161e0044040806313a6283c4e089f1078a141c56c8cc501560e0c06640638d3e21e45188acb1102215443d8b0f16a6004404084a10b5a0cf4147806f0b02018c0748009137a201c02bc1750e250046040808b017e030400880ef0d4221ec03e80b90b5a043423487fc802302fc04080c10072022c01a8005017201f42d6869d1102215443c8acb0b0220a443d8ad316a6038c26380d9021a24042348057002212a402780a50702173470e814704560a7a05fc0bf13c202fc4f180bf01de022c2be869d10f62d4c5f480590246271c05fc08b010202fc4f786f114f621ec58780871872043205fc081011603dc4e986f1017d03de37880f6817f27c434e887b161e0f1434e887b15a621e4474897f021a011623484fd16aa22bc05f804481ef1a7443d8b530116020407b410d800a131c17f8901021903de00282bd01d62a2402780f7036e2afc1c084c712020292091c0670213021c05bc69d10f62d4c2d68b0f00de21e451286cb0efa2d44435406381e21a7443d8b0f0222018c4e840818212020405c8039007a02dc087cd9701b502de01a80198e160062040c6f10101006600284c10d6a0bfc00c8a23066a15ac46f83b7083214ac0e68e8c8033001441182bd09821ad4777876f00d6006420c80b703e90206087869d10f62d4c02c887914622b2c08484a1024604bc02b803f132e270475a87bb01022f342ad8dcf03ba037c2548d7b0a5d048e43c8acb10f62d4c2608421092e0e040918ee2821f0424087815d02b6271a0aec0050212043c34e887b057a04bc0ae87c114290576002869d10f22b2c43d8b5300b2130435a806702ba0c747408a6482bb001415e876f00d60872097c8791596220442a812e821f13042108499021e125a0adc8d113c6019c4f0403f80ce1ddc4df8081007e16dc0f34123810e39d476385c91d0228b2087c44f05fe043474d8331082e08bc0ec41098116040c04e80f10d3a21ec5a9805910f228c4565888110aa042450a89951ac626fa084cb0f01e20f140848a0f13823ad40558ad91986373c2a8809682132c3c1e280091326358c4de410381e202e407d8bde81d303c40338a0f0a963ad2068c47306dd03366e788f4813b03c44e988cd1366273c4e885ad0d3a21ec440887916a62c3c42a8acb00de1604662809d0e5d022e04580390172)))) (q (q (ReplayFast.packedGroup 6 0xd40088031018200e4003802308d2349403e40238182008c04d81311c4202a2011c0c100fa1a7c43d88790092036c06e8022809304c404f8dbb015100c60088007006218cc34e88791596014c058804915e200ec07d40538e1600a2024c01100fa1a7443c8a31159621ec5a9847b0072001c0588cc30076036c07d8ae9179a031459788cf1b9e248406f836d074e11e201dc0050c1a0af425a805504c2013c71b8083014210540514031802200e400380490062036c6be854517e60472018c0050c1a0af425a805504c2013c62e8e37082a0212017c0990009009600282bd056e2bb425f83370a29005e078803b13d900460a68005002e03bc00380310d3e21e456580250552013c00884650c1a026c0178aaf00a20de418c893100da046c09485451e4e0cc2028cb1b000900be04380ef0d3e21ec587802f0d9100c60038011002e00940a6800508ca183426684210d6a011424b821d039a0aa40288397058233ac22d823918610096002801701de004423280070c1a081c012804f0d3e21ec5698b0f00622c6c55783790106028403683f500a60b1409c86c90c6631341c0848513b1014e08d845b043500c600b80ef000e0044012869f10f62c3c10380871d0604e4017c88d02921a7c43d8ad300ae21e45658745138e0bac4ed89d9005e119c07f80410cbe08340e34025899a013c1d9814d099a1194306842100a2011422d8e52802f1bc40028007002200c40a5870b00521194306869f10f621e45878acb00ca2c6c557804f00da0de401286330d9213c41e78545002e13f41ac86ea802f00143068b1b155e01b40ce870b00d204ec251801704ee014a012c0050c1a2c6c557806d1c6e033c0ce870b02a230f46c3865503a20a4407a8161004a046a032c007002200c438580290d3e21ec58788791596220c5a688bd0296021c3b2888d09e20524027806505d601c40b180690a0209542c1802480e318342518c3d192a03b413b827900da005c20f845680d31c2c0cd845b0979019602e89c9139626244e884030196070438f40318022001c02d86f10061016e00282bd016a2abc08f40318e1600a4043888d05c6001430682bd077202cc14b83a90be20dea008c0050062038407880070c1a004402d869f10f621e45878acb07c218cc0c18c4d163634441e080f30caa357a02dc0110062038407880070c1a0ed434f887b161e060c1f0863304be07da008c03101e2001c02f84b50d3e21ec43c8883161e2b2c5a6883f002222f474180870d9605244e382eb13be07fc079850b0082197438b403181e2001c3068065016e1a7c43d887911062c3c5658a31085a2d3445e805b00d2020401880bf01e227e446b80711a46160c3a740bf946600c601889bc80b700140328007016e18341da80bf1b0a2b8c55785ff1bf6364471b88750cda19c402d40bf81e21a7c43d8b0f000e1d9408880dd067502de04f80790157001404f82630c1a0af41dc804f076617f2051c0430751027e002860d01330af41dc83b5000a2b8c1e8406581e2001c306805f00ca12d434f887911062b2c518842d169a22f40348081013228cc003805f01e2019425a869f11062d3445e860d10f22b2c518842d00d20264040883f11021c6443d8b0f0bc626f44df8a77078a01c434c8ad900821c5c14f8b57086e1e3c3d484af04e6041468b8986813303c434f887914622b2c43d8b0f13f227ec4dc83c519861a6456c83231b9e0a7c59784a8810303c44bd896f15d225da034c0f112e23b6c4d989cb0dce2ecc678865507423c34253406580be0154171808711190156002860d057a0ee402f8e8b0142075c11b81ae802303c400384b50d3e220c5a688bd10f22b2c43d8b0f00be25c44be897b12ee00bc1e2869915b206442c18254801301ac05440078012001c01a4009800e278c00880070012271c468813900a900260048011000e03bc32b82571166277a008c00713c602640088a7b10f62b4c02b8a7b10f22b2c440885510f61d145878ad300d215f4008800701de020444380650cae16d43888e050ac227644948253080e05cc3ea87f90bee0fac314409980d215f42508081800e03bc53d888110f2215456588870b6a1c447028581047d01a600389e3002229ec4418b4d117a271c4ef89d90a0e0152008c01102be0022008c00713c6001c07780110d3e21e4565865701e5018e12b80b0800f001c01c80b9007a043c0048007007200ac05c803d01e2045c440887910aa2b2c5188d6301b603c405c81190dd202443884007829a001a02bc8b511a900ae0028823057a184c027802b00d20c1c067876f0726288c1d583d680570014027861310461c2c44b879502a204941cc8277051a0f5a013c0050e160af44118cf3112e1e541ce852b1db21274211808507da177c511829306c20d7c0cd8026800f0024003802b0de229ec43d8879161e2b2c518809900c615f402b803f01020d144b08b5b08ce100c378802f013e034c32f80fe807f001438584210156225c01f8ed903a20e744738a711c6e09e412182130146117400b845b179d028e385862f04d2168201fc0ab0146225c05b8005073a0e542ea803e816f001421085df093a1e1c042846307e206e2055c0050842067418380d502c2127470982de814706cc002409f8de22994069858880c71bc40038a7b10f22b2c04c8e771106) (q (ReplayFast.packedGroup 6 0x8042348011004200e402380490061005600480070002000c0478013106e22cc1374011829a000e0b780070186001c001823102b20a2c00985b5002a0804233801101e2005c0104011800e000c11880150402119c0ac8013011e04fc008826f002e09441918e7c802f02740004015800e004c000828b027e056403082510646079460c803f01e1000e00380c302de001c0ac8001051600540788003027e01cc00b8250802b05bc003800300020a2c0ac813f011e004c008826f00e63bac1284011800e003400485b50402141c66086d91126222c4308acb0c56232c107858d0bce2ca2001c01101e20004030816f000e0a2c128815903ca04fc19180131831000600380c3000e056400a80030516006410080010462155c0b6801f04a2317c54e8bbc803f00e40238049008602bc5b54001802a006400f8007040211a40ac812100020a2a010caf304a1006600381590242005400f8003051616b400c823108de0084128801315e50066003800902b2048414580390e1616b400c84c1011e004c1288c5f10a22d4c3a28df5124a18ac0db83810412011424b8c6909d602240cb834b08ba3372001c007002a04fc011828b004e002400382310aae0564090820108d213f42d6816d070a00a463283a5005a1de40d288550b72000a016c3251d4e3522014c007001200340ac82310aae048427e84690b5a198433182c710d606947048827108603941c3830d1b5e135a013c00705160054011820108d2007c0ac8121000316b40008c0d04a1000602380008047001c09f801f002a056409085ad02da008c118846f00420cfc1284021809e0082011c007003e04fc0ac801904a20c8c3ec828a803f00240038015024209bc07884f70a96001c004801316b900560b78007027e0054128828b000e056400bc1e50646004c5294015800e002409f8017040200540ac81210b5a011c04780130516043411884670046157c3fe8851113a35241fc87f5058e28dc42f840114c5005e0b78007002a0044118816d08421c2c0ac813f00960944026848f113e1efc39d828a802b05bc003801504a204fc078826f02b20a2c0038009001a04840f481e50646292460c87bd0f7e19845a98b0f113e36bc34c8ad91986025a00ac007027e001c00481590242011c078801300ae214444e8c9901223812006c00704d5002606b8007801a002400386a110f210b400a80db018a0304071802900ee029c054814b01610056006806f000f003400f8009000e00d2004c00900be007a004c009001a00d2004c01f001222cc0784009801a007c01e80b90052005406d81e5023204b4031855700110056014800d003e009c08c8062801b1bc4032800d005200b44ec4007800e00e4023804900da01540568b6a801b01940068007003e00a434e8879085a00b400b8051002a0162028c60500a2001c01c8047065e01b402a814f01f9019600f805f001901664f4897500ee26da018c06d00aa0bf2006c031000e0b3400689e28063001c018802d02dd00c600f80070d3a220c5a68879085a22f403f805902de019401888b300f1019600f807f00b2009c04a40598d3a007c03f888110aa01ac0308029020e3c2a018cb4300cd007e018801f018201f40aa8028803f00c401a802900ca00c4098803d003e036c029803100fa031407180f101620164350854b00ea04f443d887911062d4c41f81930101007e0038005003d020616d865f065610e42e181bb0c0621aa032c031006a00a4018811900b20194037c84f0229019602780190043011c01040598062314c05840318de200c200fc0070072011c034832f16d61cdc25d4005807201240238069065e2dac0ab873705c2001400f4031810e00c400382cd0d3a289443d8b53161e158c3658149005214044c5805913c100c600382cd00621a6c43d8b53161e021c3b2888d0ac60524014802d0a0227bc02c898c806300c40298087000e0b3434d888d10f62d0c5a98b0f0ac61d940a4816f0a0201bc063805985b60192018c0290de239d40438007059a1a6c446887b16a62c3c3a280590eca1404281803080ff001c166812680f333e40d5406f80ce264a016c69b10f62c3c27e802d0d9100c6032806f043e28547408ddc805b11a427e8007059a1a6c5dd8c5b10f608b4016840f0061001610b800480e3024c002405d80ba0502036cd81000901a6745800480cb017438f40578f82001202ac07f0009012612c8004808f0af40024045852e0012021c299000900e617b800480632b4c587808a805305bc0034025800a01c4046833707521dbc021838f075e089a00ec005003202f40468665077a15ac00e8bd701660092011c5ad0ffa2064428889d0956326464886ec8043001441184cd004231a429583050ede3a346c08a23039a12547908084804300143858ba9008a00845c783671c6e3a746c04001800a013c00c84c701b2240405280230002107471b8145008e05e2011c005098e0364480804f014a1c2c3eb88df03ea288c51a876f071e1f9a008c44f0e1610843eb4007802200c4054802301e203bc01c80070052016c062807b0202036a014c0110062008c07780f10dde001c03e8029026e233a018c02301e2052c0034023802200d40088023000e00e434f88791596053403d80b10062036c5748a2d09aa02a2018c07b00be027c03c40238022) (ReplayFast.packedGroup 4 0x46003801a801f001c00480010006181400282010a0e05bc017813f011e09441918cc10db2224432a87bf0065000e0038011000608c40078251057205b407381a4800700040a58009000e000c002820100220ae407881be801f001c00780c28023001c061800702da001410080110462119c0078251057205bc19f813e80230044009c14b000100460038009001a0014100826f0a0e03c4007825102da004411882cb177a1c7402e40118012001c078800f000a0804137850700021d944458acb04a20ed4306816f027e2f2c516400f8002011c007801d04c2013c012400f800a02ac00040058002017c00380c3002200340048007001e001412880f104de048404782b902de329c41b8e431122197432f889d108e331421c87810c060a2c0dd8df4800b001c00780c30072011c1978b6b00d205bc39b80050975003e00380c3001e00460298000801f001c061800701e209bc09f816d001e09440088c17046100460038251027e0c8c00080070012094426180f900e22bbc2788704801f00ec0004003800e023a000c007018600240038003002208c42ab808f002620dc13781590b6a00041458015040213f423485bf005609440f2816d177a206440e8ad30ff63ca45ed8855090a0f24064800e8023001c001801302b216d4000828b002a))) (q (ReplayFast.packedGroup 2 0x16c001400d8026002e003800d00120014100826f0a0e0004001860501e2002c11882cb08ce1d7c02e8e0f103220ec40780411806042c01b842a8017001c00480f1000a080413785070002000c00784690286152c00888351982002c72180bb1122044c41d880f0b0e22640c78381189a225c0a682fb02c1) (q (ReplayFast.packedGroup 1 0x3411880010aae001410084fd001e094423380030b7e05b45de881915a61fec2688f2917b62fd41e4817109c10006005800300f60002007c00b0002) (ReplayFast.packedGroup 0 0x1c0618009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h25 h28 h32 h44 h52 h53 h58 h59 h63 h76 h84 h100 h120 h122 h125
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z973 u28 28) u52 52),Z4130,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u6 Z1912 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3862,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1290 u25 25) u28 28),Z2126,(R u120 Z2901 120)⟩,⟨⟨Z528,(R Z3946 u84 84),Z528,Z528⟩,Z1513,Z2337,(R u120 Z3305 120)⟩,⟨⟨(R u71 Z723 71),(R Z4029 u76 76),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1693,Z2445,Z3479⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),(R u70 Z1951 70),(R u53 Z2707 53)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3884,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,Z2170,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z607,Z3964,Z607,Z607⟩,Z1546,Z2358,Z3327⟩,⟨⟨(R Z787 u76 76),(R Z4050 u32 32),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1746,Z2482,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),(R u71 Z1994 71),Z2771⟩,⟨⟨Z431,(R Z3905 u84 84),Z431,Z431⟩,Z1408,Z2250,Z3172⟩,⟨⟨(R u6 Z647 6),Z3986,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1586 u127 127),Z2380,Z3380⟩,⟨⟨Z858,Z4071,Z858,Z858⟩,(R u100 Z1826 100),Z2547,Z3577⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3806,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),(R u120 (R u100 Z2049 100) 120),(R u63 Z2823 63)⟩,⟨⟨Z478,Z3923,Z478,Z478⟩,(R Z1475 u89 89),(R Z2297 u61 61),(R u63 Z3220 63)⟩,⟨⟨Z682,Z4004,Z682,Z682⟩,Z1636,(R u63 Z2401 63),Z3425⟩,⟨⟨Z903,(R Z4095 u32 32),Z903,Z903⟩,(R u53 Z1858 53),(R Z2593 u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3703,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1004,Z4137,Z1004,Z1004⟩,(R u6 Z1920 6),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z310 71),Z3868,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2141 u44 44) u58 58),(R u120 Z2906 120)⟩,⟨⟨(R Z548 u28 28),Z3950,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1520,Z2342,Z3309⟩,⟨⟨(R u71 Z730 71),(R Z4034 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1715 u36 36),Z2459,Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3739,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u7 Z1965 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u1 Z373 1),Z3888,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3097⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,(R u63 Z1552 63),Z2362,Z3335⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1769 u36 36),Z2486,Z3546⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,(R u7 Z1118 7),(R u71 Z2002 71),(R u120 Z2792 120)⟩,⟨⟨Z440,Z3909,Z440,Z440⟩,(R (R Z1426 u76 76) u84 84),Z2255,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u6 Z653 6),(R Z3990 u32 32),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1618,Z2384,Z3386⟩,⟨⟨Z868,Z4079,Z868,Z868⟩,(R u100 Z1833 100),(R (R Z2562 u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u57 Z2070 57),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z490,Z3927,Z490,Z490⟩,Z1488,(R Z2302 u61 61),(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1644 1),Z2412,Z3434⟩,⟨⟨Z916,Z4113,Z916,Z916⟩,(R u53 Z1869 53),(R (R Z2615 u52 52) u59 59),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1025 u5 5),Z4144,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1925 6),(R u120 Z2684 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3876,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1309,Z2156,(R u120 Z2910 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3954 u32 32),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1526,Z2348,Z3318⟩,⟨⟨Z746,(R Z4039 u84 84),Z746,Z746⟩,(R u100 Z1721 100),Z2464,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3749,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1084,(R u7 Z1973 7),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R Z391 u25 25),Z3897,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1365,(R Z2196 u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z631 u69 69),Z3976,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1562,Z2369,Z3351⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u100 Z1777 100),(R u57 Z2496 57),Z3564⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3786,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1126 7),Z2011,Z2797⟩,⟨⟨Z454,(R Z3913 u32 32),Z454,Z454⟩,Z1431,(R u100 Z2263 100),(R u125 Z3186 125)⟩,⟨⟨(R u70 Z667 70),Z3996,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1622,(R u63 Z2390 63),Z3410⟩,⟨⟨Z880,Z4083,Z880,Z880⟩,(R u100 Z1842 100),(R (R Z2567 u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3839,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1164,(R u57 Z2078 57),(R u120 Z2889 120)⟩,⟨⟨Z512,Z3935,Z512,Z512⟩,Z1500,Z2329,(R u63 Z3265 63)⟩,⟨⟨(R u7 Z701 7),(R Z4018 u76 76),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1653 1),Z2421,Z3441⟩,⟨⟨Z937,Z4117,Z937,Z937⟩,Z1883,(R (R Z2619 u52 52) u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4151,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u70 Z1944 70),(R u53 Z2701 53)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3880,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),Z3052⟩,⟨⟨Z599,Z3960,Z599,Z599⟩,Z1531,Z2354,Z3322⟩,⟨⟨Z768,(R Z4045 u84 84),Z768,Z768⟩,(R u100 Z1731 100),Z2473,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R u53 Z2760 53)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1373 u123 123),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u6 Z638 6),(R Z3982 u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1572,Z2376,Z3373⟩,⟨⟨Z847,Z4067,Z847,Z847⟩,Z1784,(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3792,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1139 71),(R u100 Z2042 100),(R u53 Z2818 53)⟩,⟨⟨(R Z469 u76 76),Z3919,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1451 u25 25) u61 61),Z2278,Z3198⟩,⟨⟨(R u70 Z674 70),Z4000,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1630,Z2395,Z3417⟩,⟨⟨(R Z895 u84 84),(R Z4091 u32 32),(R Z895 u84 84),(R Z895 u84 84)⟩,(R u100 Z1849 100),(R (R Z2588 u113 113) u122 122),Z3608⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3858,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u120 Z1204 120),Z2086,(R u120 Z2895 120)⟩,⟨⟨(R Z521 u76 76),Z3942,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1509,Z2333,(R (R Z3290 u32 32) u56 56)⟩,⟨⟨(R u71 Z714 71),(R Z4023 u76 76),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1670 65),(R Z2433 u127 127),Z3458⟩,⟨⟨(R Z947 u84 84),Z4124,(R Z947 u84 84),(R Z947 u84 84)⟩,(R (R Z1903 u69 69) u117 117),(R (R Z2641 u113 113) u123 123),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z975 u28 28) u52 52),Z4132,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3863,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2135,(R u120 Z2902 120)⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,Z1514,Z2339,Z3306⟩,⟨⟨(R u71 Z726 71),(R Z4030 u76 76),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1698,Z2450,Z3483⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),Z1952,(R u53 Z2710 53)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3885,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1339,Z2181,(R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z609,Z3965,Z609,Z609⟩,(R u63 Z1547 63),Z2359,Z3328⟩,⟨⟨Z792,Z4052,Z792,Z792⟩,Z1760,Z2483,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u71 Z1997 71),(R Z2779 u56 56)⟩,⟨⟨Z433,(R Z3906 u84 84),Z433,Z433⟩,Z1414,(R u100 Z2251 100),Z3173⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1615,Z2381,Z3382⟩,⟨⟨Z860,Z4074,Z860,Z860⟩,(R u100 Z1827 100),Z2548,Z3578⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3808,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),(R u120 Z2051 120),(R u63 Z2824 63)⟩,⟨⟨Z480,Z3924,Z480,Z480⟩,Z1481,(R Z2299 u61 61),(R u63 Z3221 63)⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,Z1637,Z2404,Z3427⟩,⟨⟨Z905,(R Z4096 u32 32),Z905,Z905⟩,(R u53 Z1860 53),Z2594,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1013 53),Z4138,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u6 Z1921 6),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z311 71),Z3873,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2142 u58 58),(R u120 Z2907 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3951,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1522,Z2343,(R u120 Z3310 120)⟩,⟨⟨(R u71 Z732 71),(R (R Z4035 u32 32) u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1716 u36 36),(R Z2460 u44 44),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3741,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u7 Z1967 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u1 Z377 1),Z3891,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2193 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z619,Z3973,Z619,Z619⟩,(R u63 Z1553 63),Z2366,Z3337⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u100 Z1773 100),Z2487,Z3548⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3782,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1120 7),(R u71 Z2003 71),(R u120 Z2793 120)⟩,⟨⟨Z442,Z3910,Z442,Z442⟩,(R (R Z1427 u76 76) u84 84),(R u100 Z2257 100),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z656,Z3993,Z656,Z656⟩,Z1619,(R u63 Z2385 63),Z3388⟩,⟨⟨Z870,Z4080,Z870,Z870⟩,(R u100 Z1836 100),(R (R Z2563 u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u57 Z2072 57),(R u120 Z2886 120)⟩,⟨⟨Z493,Z3928,Z493,Z493⟩,Z1490,(R u125 Z2305 125),(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z695 7),(R (R Z4015 u76 76) u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1647 1),Z2413,Z3436⟩,⟨⟨Z923,Z4114,Z923,Z923⟩,(R Z1874 u5 5),(R (R Z2616 u52 52) u59 59),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z4145,Z1031,Z1031⟩,Z1926,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z315,Z3877,Z315,Z315⟩,Z1312,Z2158,(R u120 Z2911 120)⟩,⟨⟨Z580,Z3957,Z580,Z580⟩,Z1528,Z2351,Z3319⟩,⟨⟨Z752,(R Z4040 u84 84),Z752,Z752⟩,(R u100 Z1722 100),Z2465,Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3750,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1974 7),Z2753⟩,⟨⟨(R u65 Z396 65),Z3898,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u89 89) u123 123),Z2203,(R Z3103 u123 123)⟩,⟨⟨(R Z632 u69 69),(R Z3979 u76 76),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1563,Z2371,Z3352⟩,⟨⟨(R u65 Z830 65),Z4063,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u100 Z1778 100),(R u57 Z2497 57),Z3566⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3787,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),(R (R Z2034 u36 36) u56 56),(R Z2804 u117 117)⟩,⟨⟨Z457,(R Z3914 u32 32),Z457,Z457⟩,Z1436,(R u100 Z2266 100),(R u125 Z3192 125)⟩,⟨⟨(R u70 Z668 70),Z3997,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1624,(R u63 Z2392 63),Z3412⟩,⟨⟨Z889,Z4084,Z889,Z889⟩,(R u100 Z1846 100),Z2580,Z3598⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3840,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1187 u32 32) u56 56),(R u57 Z2080 57),(R u120 Z2890 120)⟩,⟨⟨Z513,Z3936,Z513,Z513⟩,(R Z1502 u32 32),Z2330,(R u63 Z3267 63)⟩,⟨⟨(R u7 Z703 7),(R (R Z4019 u32 32) u76 76),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1655 1),(R Z2429 u127 127),Z3443⟩,⟨⟨Z939,Z4120,Z939,Z939⟩,Z1889,(R Z2620 u59 59),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,Z4155,Z1057,Z1057⟩,(R u70 Z1947 70),(R u53 Z2703 53)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3881,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3961,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1532,Z2355,Z3323⟩,⟨⟨Z775,(R Z4046 u84 84),Z775,Z775⟩,(R u100 Z1733 100),Z2474,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),Z1979,(R u53 Z2761 53)⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u6 Z641 6),Z3983,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1582 u127 127),Z2377,Z3375⟩,⟨⟨Z849,Z4068,Z849,Z849⟩,Z1786,(R u57 (R u53 Z2505 53) 57),Z3572⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3801,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1142 71),(R u120 (R u100 Z2043 100) 120),(R u53 Z2819 53)⟩,⟨⟨(R Z471 u76 76),Z3920,(R Z471 u76 76),(R Z471 u76 76)⟩,(R Z1452 u61 61),Z2280,Z3204⟩,⟨⟨(R u70 Z676 70),Z4001,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1631,(R u63 Z2396 63),Z3420⟩,⟨⟨Z898,(R Z4092 u32 32),Z898,Z898⟩,(R u100 Z1850 100),(R (R Z2589 u113 113) u122 122),Z3609⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3859,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1210 u84 84),Z2117,(R u120 Z2896 120)⟩,⟨⟨(R Z522 u76 76),(R Z3943 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,Z1510,Z2334,(R u120 Z3301 120)⟩,⟨⟨(R u71 Z717 71),(R Z4024 u76 76),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1673 65),(R Z2434 u127 127),Z3469⟩,⟨⟨Z950,Z4125,Z950,Z950⟩,(R (R Z1904 u69 69) u117 117),(R (R Z2642 u113 113) u123 123),Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z976 u28 28) u52 52),Z4133,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u6 Z1915 6),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z308 71),Z3864,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R Z2138 u44 44) u58 58),(R u120 Z2903 120)⟩,⟨⟨Z532,Z3948,Z532,Z532⟩,Z1518,Z2340,(R u120 Z3307 120)⟩,⟨⟨(R u71 Z727 71),(R Z4032 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1701,(R Z2456 u44 44),Z3486⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,(R u6 Z1071 6),Z1958,(R u53 Z2712 53)⟩,⟨⟨Z368,Z3886,Z368,Z368⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2183,Z3095⟩,⟨⟨Z610,Z3966,Z610,Z610⟩,(R u63 Z1549 63),Z2360,Z3331⟩,⟨⟨(R u1 Z795 1),Z4053,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1763,Z2484,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u71 Z1999 71),(R u120 Z2790 120)⟩,⟨⟨Z434,Z3907,Z434,Z434⟩,(R (R Z1422 u76 76) u84 84),Z2252,Z3174⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1616,Z2382,Z3384⟩,⟨⟨Z863,Z4075,Z863,Z863⟩,(R u100 Z1828 100),Z2551,Z3579⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3817,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R u120 (R u100 Z2054 100) 120),(R u120 Z2838 120)⟩,⟨⟨Z481,Z3925,Z481,Z481⟩,Z1486,(R Z2300 u61 61),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1638,Z2409,Z3432⟩,⟨⟨Z907,(R Z4099 u32 32),Z907,Z907⟩,(R u53 Z1864 53),Z2606,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1019 53),Z4140,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u6 Z1923 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,(R (R Z2143 u44 44) u58 58),(R u120 Z2908 120)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3952,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1523,Z2345,(R Z3313 u127 127)⟩,⟨⟨Z735,(R Z4037 u84 84),Z735,Z735⟩,(R Z1717 u36 36),(R Z2461 u44 44),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3743,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u7 Z1968 7),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3895,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1353,(R (R Z2194 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1555 u32 32),Z2367,Z3339⟩,⟨⟨(R Z814 u25 25),Z4057,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u100 Z1774 100),(R u57 Z2490 57),Z3550⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3783,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1122 7),(R u71 Z2004 71),(R u120 Z2794 120)⟩,⟨⟨Z443,Z3911,Z443,Z443⟩,Z1428,(R u100 Z2260 100),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1620,(R u63 Z2388 63),Z3390⟩,⟨⟨Z876,Z4081,Z876,Z876⟩,(R u100 Z1837 100),(R (R Z2565 u52 52) u58 58),Z3594⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3835,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,(R u57 Z2074 57),(R u120 Z2887 120)⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,Z1491,(R u125 Z2318 125),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z697 7),(R Z4016 u76 76),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1649 1),Z2415,Z3437⟩,⟨⟨Z924,Z4115,Z924,Z924⟩,Z1879,(R Z2617 u52 52),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z4147,Z1035,Z1035⟩,(R u70 Z1935 70),(R u100 Z2687 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3878,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1316 u89 89),Z2161,(R u57 Z2926 57)⟩,⟨⟨Z590,Z3958,Z590,Z590⟩,Z1529,Z2352,Z3320⟩,⟨⟨(R Z760 u32 32),(R Z4041 u84 84),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1727,Z2468,Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u7 Z1976 7),(R u53 Z2758 53)⟩,⟨⟨(R u65 Z399 65),Z3899,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u89 89) u123 123),Z2214,(R Z3104 u122 122)⟩,⟨⟨Z633,(R Z3980 u76 76),Z633,Z633⟩,Z1565,Z2372,Z3353⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4064 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u100 Z1780 100),(R u57 (R u53 Z2499 53) 57),Z3568⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3789,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R (R Z2036 u36 36) u56 56),Z2806⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,Z1442,(R Z2272 u76 76),(R u125 Z3193 125)⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1625,Z2393,Z3413⟩,⟨⟨(R Z892 u84 84),Z4087,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u100 Z1847 100),Z2583,Z3602⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3841,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1191,(R u57 Z2081 57),(R u120 Z2892 120)⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,(R Z1505 u32 32),Z2331,(R u63 Z3270 63)⟩,⟨⟨(R u7 Z704 7),(R Z4021 u76 76),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1656 1),(R Z2431 u127 127),Z3445⟩,⟨⟨Z942,Z4121,Z942,Z942⟩,(R (R Z1901 u69 69) u117 117),Z2627,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1063 6),Z4156,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1949 70),(R u53 Z2704 53)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3882,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1534,Z2356,Z3324⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,Z1736,Z2475,Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u71 Z1991 71),(R u53 Z2762 53)⟩,⟨⟨Z424,(R Z3903 u76 76),Z424,Z424⟩,Z1402,(R Z2221 u123 123),(R (R u125 (R Z3155 u117 117) 125) u127 127)⟩,⟨⟨(R u6 Z642 6),Z3984,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1583 u127 127),Z2378,Z3376⟩,⟨⟨Z854,Z4069,Z854,Z854⟩,Z1789,(R u57 (R u53 Z2506 53) 57),Z3574⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),(R u120 Z2045 120),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,(R (R Z1453 u25 25) u61 61),Z2283,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4002,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1634,(R u63 Z2398 63),Z3422⟩,⟨⟨Z900,(R Z4093 u32 32),Z900,Z900⟩,(R u100 Z1851 100),(R (R Z2591 u113 113) u122 122),Z3610⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3860,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1269,Z2122,(R u120 Z2898 120)⟩,⟨⟨(R Z524 u76 76),(R Z3944 u76 76),(R Z524 u76 76),(R Z524 u76 76)⟩,Z1511,Z2335,Z3303⟩,⟨⟨(R u71 Z720 71),(R Z4025 u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1679 65),Z2435,Z3470⟩,⟨⟨Z954,Z4126,Z954,Z954⟩,Z1905,(R Z2643 u113 113),Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3701,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z977 u28 28) u52 52),Z4134,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u6 Z1918 6),Z2675⟩,⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R Z2140 u44 44) u58 58),(R u120 Z2904 120)⟩,⟨⟨Z538,Z3949,Z538,Z538⟩,Z1519,Z2341,(R u120 Z3308 120)⟩,⟨⟨(R u71 Z729 71),(R Z4033 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1710,(R Z2458 u44 44),Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3737,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),(R u7 Z1962 7),(R u53 Z2713 53)⟩,⟨⟨(R u1 Z370 1),Z3887,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2185,Z3096⟩,⟨⟨Z612,Z3967,Z612,Z612⟩,(R u63 Z1550 63),Z2361,Z3333⟩,⟨⟨(R u1 Z798 1),Z4054,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1768 u36 36),Z2485,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R u71 Z2000 71),(R u120 Z2791 120)⟩,⟨⟨Z437,Z3908,Z437,Z437⟩,(R (R Z1425 u76 76) u84 84),(R u100 Z2254 100),Z3178⟩,⟨⟨(R u6 Z651 6),(R Z3989 u32 32),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1617,Z2383,Z3385⟩,⟨⟨Z866,(R Z4077 u32 32),Z866,Z866⟩,(R u100 Z1830 100),Z2560,Z3589⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u57 Z2067 57),(R u120 Z2839 120)⟩,⟨⟨Z484,Z3926,Z484,Z484⟩,Z1487,(R Z2301 u61 61),(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1639,Z2410,Z3433⟩,⟨⟨Z913,(R Z4100 u32 32),Z913,Z913⟩,(R u53 Z1866 53),Z2610,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u53 Z1022 53),Z4141,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u6 Z1924 6),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,Z2154,(R u120 Z2909 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3953 u32 32),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1525,Z2346,Z3317⟩,⟨⟨Z739,(R Z4038 u84 84),Z739,Z739⟩,(R u100 Z1720 100),Z2462,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3746,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1079,(R u7 Z1971 7),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u1 Z383 1),Z3896,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1356,(R (R Z2195 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1561,Z2368,Z3341⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u100 Z1775 100),(R u57 (R u53 Z2493 53) 57),Z3563⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3784,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u7 Z1124 7),Z2005,Z2796⟩,⟨⟨Z453,Z3912,Z453,Z453⟩,Z1430,Z2261,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z664 70),Z3995,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1621,Z2389,Z3403⟩,⟨⟨Z878,Z4082,Z878,Z878⟩,(R u100 Z1839 100),(R Z2566 u58 58),Z3595⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3837,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R u57 Z2076 57),(R u120 Z2888 120)⟩,⟨⟨Z500,Z3934,Z500,Z500⟩,Z1499,(R Z2324 u105 105),Z3264⟩,⟨⟨(R u7 Z700 7),(R Z4017 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1650 1),Z2419,Z3439⟩,⟨⟨Z935,Z4116,Z935,Z935⟩,Z1880,(R (R Z2618 u52 52) u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4150,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u70 Z1938 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3879,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z596,Z3959,Z596,Z596⟩,Z1530,Z2353,Z3321⟩,⟨⟨(R Z763 u32 32),(R Z4042 u84 84),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u100 Z1730 100),Z2470,Z3509⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R u53 Z2759 53)⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u6 Z635 6),(R Z3981 u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1566,Z2374,Z3372⟩,⟨⟨Z845,Z4066,Z845,Z845⟩,Z1783,(R u57 Z2502 57),Z3569⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3791,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1130 7),(R u100 Z2038 100),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R Z468 u76 76),Z3918,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1450 u25 25) u61 61),Z2276,(R u125 Z3194 125)⟩,⟨⟨(R u70 Z673 70),Z3999,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1627,(R u63 Z2394 63),Z3415⟩,⟨⟨(R Z894 u84 84),Z4088,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u100 Z1848 100),Z2586,Z3606⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3854,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u120 Z1198 120),(R u57 Z2083 57),(R u120 Z2893 120)⟩,⟨⟨Z519,Z3941,Z519,Z519⟩,Z1508,Z2332,Z3276⟩,⟨⟨(R u7 Z706 7),(R Z4022 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1659 1),(R Z2432 u127 127),Z3446⟩,⟨⟨(R Z945 u84 84),Z4123,(R Z945 u84 84),(R Z945 u84 84)⟩,(R (R Z1902 u69 69) u117 117),Z2639,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1065 6),Z4165,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1950 70),(R u53 Z2706 53)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3883,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),(R Z2169 u122 122),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z604 u5 5),Z3963,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1545,Z2357,Z3325⟩,⟨⟨(R Z786 u76 76),Z4049,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1744,Z2476,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u71 Z1993 71),Z2770⟩,⟨⟨Z425,(R Z3904 u76 76),Z425,Z425⟩,Z1405,(R (R Z2222 u105 105) u123 123),Z3158⟩,⟨⟨(R u6 Z644 6),Z3985,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1584 u127 127),Z2379,Z3378⟩,⟨⟨Z856,Z4070,Z856,Z856⟩,Z1798,Z2541,Z3575⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3805,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),(R u100 Z2048 100),(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨Z477,Z3922,Z477,Z477⟩,(R (R Z1454 u25 25) u61 61),Z2294,(R u63 Z3219 63)⟩,⟨⟨(R u70 Z679 70),Z4003,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1635,(R u63 Z2399 63),Z3424⟩,⟨⟨Z902,(R Z4094 u32 32),Z902,Z902⟩,Z1852,(R (R Z2592 u113 113) u122 122),Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3861,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1286,Z2124,(R u120 Z2899 120)⟩,⟨⟨(R Z525 u76 76),(R Z3945 u84 84),(R Z525 u76 76),(R Z525 u76 76)⟩,Z1512,Z2336,(R u120 Z3304 120)⟩,⟨⟨(R u71 Z721 71),(R Z4026 u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1687 u105 105) u113 113),Z2439,Z3472⟩,⟨⟨(R Z972 u28 28),Z4129,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u6 Z1909 6),(R (R Z2644 u113 113) u123 123),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
